/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.DegreeSeesaw

/-!
# Combinatorial Levi Induction, Langlands Duality, and Exponent Identity

This module formalizes combinatorial Lusztig–Spaltenstein Levi induction for classical nilpotent
orbits in types $B_n$ and $C_n$:
1. Componentwise partition addition `addParts`, even partitions `IsEvenPartition`, and
   combinatorial Levi induction `induceTypeC` / `induceTypeB` with pairwise collapse indices
   `leviCollapseIdxC` / `leviCollapseIdxB` and collapse counts `collapseCountC` / `collapseCountB`.
2. Explicit closed-form entry formulas `induceTypeC_getD` and `induceTypeB_getD` for Levi
   induction from a rigid special partition.
3. Compatibility of rigid-special Levi induction with Springer/Langlands duality
   (`springerDual_induceTypeC`) and the generalized exponent identity / degree seesaw
   `q = a + b + c` (`lusztigQuotientRankC_induceTypeC`, `degree_seesaw_induceTypeC`).
4. Constructive proof that every special partition in type $C_n$ or $B_n$ is combinatorially
   Levi-induced from a rigid special partition (`exists_induceTypeC_of_isSpecialTypeC`,
   `exists_induceTypeB_of_isSpecialTypeB`).
-/

@[expose] public section

namespace Nat.Partition

/-! ### 0. Local helpers -/

private lemma getD_eq_getElem_li {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma getD_eq_zero_of_le_li {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD, not_lt.mpr hi]

private lemma getD_sort_anti_li {n : ℕ} (μ : n.Partition) :
    Antitone (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro a b hab
  dsimp only
  by_cases hb : b < (μ.parts.sort (· ≥ ·)).length
  · have ha : a < (μ.parts.sort (· ≥ ·)).length := lt_of_le_of_lt hab hb
    rw [getD_eq_getElem_li ha, getD_eq_getElem_li hb]
    have hsort : (μ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort a b ha hb hlt
  · rw [getD_eq_zero_of_le_li (not_lt.mp hb)]; exact Nat.zero_le _

private lemma mem_parts_of_getD_pos_li {n : ℕ} (μ : n.Partition) {i : ℕ}
    (hpos : 0 < (μ.parts.sort (· ≥ ·)).getD i 0) :
    (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts := by
  have hi : i < (μ.parts.sort (· ≥ ·)).length := by
    by_contra hge; rw [getD_eq_zero_of_le_li (not_lt.mp hge)] at hpos; omega
  rw [getD_eq_getElem_li hi]
  exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)

private lemma sum_sort_eq_li {n : ℕ} (μ : n.Partition) :
    (μ.parts.sort (· ≥ ·)).sum = n := by
  have h1 : (μ.parts.sort (· ≥ ·)).sum = μ.parts.sum := by
    simpa only [Multiset.sum_coe] using congrArg Multiset.sum (Multiset.sort_eq μ.parts (· ≥ ·))
  rw [h1, μ.parts_sum]

private lemma sum_take_range_li (l : List ℕ) (m : ℕ) :
    (l.take m).sum = ∑ i ∈ Finset.range m, l.getD i 0 := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']; simp [add_comm]

private lemma list_sum_eq_finset_sum_getD_li (l : List ℕ) {M : ℕ} (hM : l.length ≤ M) :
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
  exact getD_eq_zero_of_le_li hi

private lemma list_card_filter_getD_eq_count_li (l : List ℕ) (v : ℕ) :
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

private lemma count_eq_card_filter_getD_li {n : ℕ} (μ : n.Partition) {a M : ℕ}
    (ha : 0 < a) (hM : (μ.parts.sort (· ≥ ·)).length ≤ M) :
    ((Finset.range M).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = a).card =
      μ.parts.count a := by
  set l := μ.parts.sort (· ≥ ·)
  have hEq : (Finset.range M).filter (fun i ↦ l.getD i 0 = a) =
      (Finset.range l.length).filter (fun i ↦ l.getD i 0 = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hget⟩ ↦ ⟨?_, hget⟩, fun ⟨hi, hget⟩ ↦ ⟨lt_of_lt_of_le hi hM, hget⟩⟩
    by_contra hge; rw [getD_eq_zero_of_le_li (not_lt.mp hge)] at hget; omega
  rw [hEq, list_card_filter_getD_eq_count_li]
  simpa only [l, Multiset.coe_count] using
    congrArg (Multiset.count a) (Multiset.sort_eq μ.parts (· ≥ ·))

private lemma ofList_ofFn_getD {n M : ℕ} {f : ℕ → ℕ}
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
    simp only [raw, List.getElem_ofFn]
    exact hanti (le_of_lt hab)
  have hsort_eq : μ.parts.sort (· ≥ ·) = posList :=
    sort_ofList_of_sortedGE_pos posList hpos hsorted _
  have hposList_eq : posList = raw.take posList.length := by
    have hsub : posList.length ≤ raw.length := List.length_filter_le _ _
    have hzero_tail : ∀ j, (hj : j < raw.length) → posList.length ≤ j → raw[j] = 0 := by
      intro j hj hge
      by_contra hne
      have hsub_all : ∀ k, (hk : k ≤ j) → 0 < raw[k]'(by omega) := fun k hk ↦ by
        have hle : raw[j] ≤ raw[k]'(by omega) := by
          simp only [raw, List.getElem_ofFn]; exact hanti hk
        omega
      have hlen_ge : j + 1 ≤ posList.length := by
        have h1 : (raw.take (j + 1)).filter (0 < ·) = raw.take (j + 1) := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          rw [List.length_take] at hk
          rw [List.getElem_take]
          exact decide_eq_true (hsub_all k (by omega))
        have h2 : ((raw.take (j + 1)).filter (0 < ·)).length ≤ posList.length := by
          have : raw = raw.take (j + 1) ++ raw.drop (j + 1) := (List.take_append_drop _ _).symm
          rw [show posList = (raw.take (j + 1) ++ raw.drop (j + 1)).filter (0 < ·) by
            rw [← this], List.filter_append, List.length_append]
          exact Nat.le_add_right _ _
        rw [h1, List.length_take] at h2
        omega
      omega
    have hsplit : raw = raw.take posList.length ++ raw.drop posList.length :=
      (List.take_append_drop _ _).symm
    have hdrop_nil : (raw.drop posList.length).filter (0 < ·) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hk
      rw [List.getElem_drop]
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
      rw [← h1, List.length_take]; omega
    exact h1.trans (List.Sublist.eq_of_length List.filter_sublist hlen)
  rw [hsort_eq]
  by_cases hi : i < posList.length
  · have hiM : i < M := by
      have : posList.length ≤ raw.length := List.length_filter_le _ _
      rw [List.length_ofFn] at this; omega
    rw [getD_eq_getElem_li hi]
    have hEq := congrArg (fun l : List ℕ ↦ l.getD i 0) hposList_eq
    have hlen_take : i < (raw.take posList.length).length := by
      rw [List.length_take, List.length_ofFn]; omega
    rw [getD_eq_getElem_li hi, getD_eq_getElem_li hlen_take, List.getElem_take] at hEq
    simpa [raw] using hEq
  · rw [getD_eq_zero_of_le_li (not_lt.mp hi)]
    by_cases hiM : i < M
    · by_contra hne
      have hfi : 0 < f i := by omega
      have hraw_len : raw.length = M := List.length_ofFn
      have hpos_ge : i + 1 ≤ posList.length := by
        have h1 : (raw.take (i + 1)).filter (0 < ·) = raw.take (i + 1) := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          rw [List.length_take, hraw_len] at hk
          rw [List.getElem_take]
          simp only [raw, List.getElem_ofFn]
          have : f i ≤ f k := hanti (by omega)
          exact decide_eq_true (by omega)
        have h2 : ((raw.take (i + 1)).filter (0 < ·)).length ≤ posList.length := by
          have : raw = raw.take (i + 1) ++ raw.drop (i + 1) := (List.take_append_drop _ _).symm
          rw [show posList = (raw.take (i + 1) ++ raw.drop (i + 1)).filter (0 < ·) by
            rw [← this], List.filter_append, List.length_append]
          exact Nat.le_add_right _ _
        rw [h1, List.length_take, hraw_len] at h2
        omega
      omega
    · exact (hzero i (not_lt.mp hiM)).symm

private lemma eq_of_getD_eq_li {n : ℕ} {μ ν : n.Partition}
    (h : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).getD i 0) : μ = ν := by
  have hsort : μ.parts.sort (· ≥ ·) = ν.parts.sort (· ≥ ·) := by
    apply List.ext_getElem
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hpos : 0 < (ν.parts.sort (· ≥ ·)).getD (μ.parts.sort (· ≥ ·)).length 0 := by
          rw [getD_eq_getElem_li hlt]
          exact ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        rw [← h, getD_eq_zero_of_le_li le_rfl] at hpos; omega
      · have hpos : 0 < (μ.parts.sort (· ≥ ·)).getD (ν.parts.sort (· ≥ ·)).length 0 := by
          rw [getD_eq_getElem_li hlt]
          exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        rw [h, getD_eq_zero_of_le_li le_rfl] at hpos; omega
    · intro i h1 h2
      have hi := h i; rwa [getD_eq_getElem_li h1, getD_eq_getElem_li h2] at hi
  ext1
  have h1 := Multiset.sort_eq μ.parts (· ≥ ·)
  have h2 := Multiset.sort_eq ν.parts (· ≥ ·)
  rw [← h1, ← h2, hsort]

/-! ### 1. Componentwise Partition Addition, Even Partitions, and Levi Induction -/

/-- Componentwise sum `e + t` of two partitions `e : m.Partition` and `t : k.Partition`,
padded with trailing zeros (`def:nilp-levi-induction`). -/
def addParts {m k : ℕ} (e : m.Partition) (t : k.Partition) : (m + k).Partition :=
  let M := max (e.parts.sort (· ≥ ·)).length (t.parts.sort (· ≥ ·)).length
  ofList
    ((List.ofFn fun i : Fin M ↦
      (e.parts.sort (· ≥ ·)).getD i 0 + (t.parts.sort (· ≥ ·)).getD i 0).filter (0 < ·))
    (by
      have hfilt : ∀ l : List ℕ, (l.filter (0 < ·)).sum = l.sum := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.filter_cons, List.sum_cons]
          by_cases ha : 0 < a
          · simp [ha, ih]
          · have ha0 : a = 0 := by omega
            simp [ha0, ih]
      rw [hfilt, List.sum_ofFn,
        Fin.sum_univ_eq_sum_range (fun i ↦
          (e.parts.sort (· ≥ ·)).getD i 0 + (t.parts.sort (· ≥ ·)).getD i 0) M,
        Finset.sum_add_distrib,
        ← list_sum_eq_finset_sum_getD_li (e.parts.sort (· ≥ ·)) (le_max_left _ _),
        ← list_sum_eq_finset_sum_getD_li (t.parts.sort (· ≥ ·)) (le_max_right _ _),
        sum_sort_eq_li e, sum_sort_eq_li t])

theorem addParts_getD {m k : ℕ} (e : m.Partition) (t : k.Partition) (i : ℕ) :
    ((addParts e t).parts.sort (· ≥ ·)).getD i 0 =
      (e.parts.sort (· ≥ ·)).getD i 0 + (t.parts.sort (· ≥ ·)).getD i 0 := by
  let M := max (e.parts.sort (· ≥ ·)).length (t.parts.sort (· ≥ ·)).length
  have hanti : Antitone fun j ↦
      (e.parts.sort (· ≥ ·)).getD j 0 + (t.parts.sort (· ≥ ·)).getD j 0 :=
    fun _ _ hab ↦ Nat.add_le_add (getD_sort_anti_li e hab) (getD_sort_anti_li t hab)
  have hzero : ∀ j ≥ M,
      (e.parts.sort (· ≥ ·)).getD j 0 + (t.parts.sort (· ≥ ·)).getD j 0 = 0 := fun j hj ↦ by
    rw [getD_eq_zero_of_le_li (le_trans (le_max_left _ _) hj),
      getD_eq_zero_of_le_li (le_trans (le_max_right _ _) hj)]
  have hsum : (∑ j ∈ Finset.range M,
      ((e.parts.sort (· ≥ ·)).getD j 0 + (t.parts.sort (· ≥ ·)).getD j 0)) = m + k := by
    rw [Finset.sum_add_distrib,
      ← list_sum_eq_finset_sum_getD_li (e.parts.sort (· ≥ ·)) (le_max_left _ _),
      ← list_sum_eq_finset_sum_getD_li (t.parts.sort (· ≥ ·)) (le_max_right _ _),
      sum_sort_eq_li e, sum_sort_eq_li t]
  exact ofList_ofFn_getD hanti hzero hsum i

/-- A partition `e : m.Partition` is **even** if every part of `e` is even
(`def:nilp-levi-induction`). -/
def IsEvenPartition {m : ℕ} (e : m.Partition) : Prop :=
  ∀ a ∈ e.parts, Even a

theorem isEvenPartition_def {m : ℕ} (e : m.Partition) :
    e.IsEvenPartition ↔ ∀ a ∈ e.parts, Even a := Iff.rfl

theorem isEvenPartition_getD_mod_two {m : ℕ} {e : m.Partition} (he : e.IsEvenPartition) (i : ℕ) :
    (e.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 := by
  rcases Nat.eq_zero_or_pos ((e.parts.sort (· ≥ ·)).getD i 0) with h0 | hpos
  · omega
  · exact Nat.even_iff.mp (he _ (mem_parts_of_getD_pos_li e hpos))

theorem even_sum_of_isEvenPartition {m : ℕ} {e : m.Partition} (he : e.IsEvenPartition) :
    Even m := by
  rw [← e.parts_sum]
  have hrec : ∀ s : Multiset ℕ, (∀ a ∈ s, Even a) → Even s.sum := fun s ↦ by
    induction s using Multiset.induction with
    | empty => intro _; exact Even.zero
    | cons a s ih =>
      intro hs
      rw [Multiset.sum_cons]
      exact (hs a (Multiset.mem_cons_self _ _)).add
        (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
  exact hrec e.parts he

/-- Cast a partition across an equality of natural numbers. -/
def castPartition {a b : ℕ} (h : a = b) (μ : a.Partition) : b.Partition :=
  ofList (μ.parts.sort (· ≥ ·)) (by rw [sum_sort_eq_li μ, h])

@[simp]
theorem castPartition_parts {a b : ℕ} (h : a = b) (μ : a.Partition) :
    (castPartition h μ).parts = μ.parts := by
  have hpos : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
    μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  rw [castPartition, ofList_parts_of_pos _ hpos, Multiset.sort_eq]

theorem castPartition_getD {a b : ℕ} (h : a = b) (μ : a.Partition) (i : ℕ) :
    ((castPartition h μ).parts.sort (· ≥ ·)).getD i 0 = (μ.parts.sort (· ≥ ·)).getD i 0 := by
  rw [castPartition_parts]

/-- Combinatorial Levi induction in type $C$: `Ind_e^{-1}(t) = (e + t)_C`
(`def:nilp-levi-induction`(1)). -/
noncomputable def induceTypeC {m n₀ : ℕ} (e : (2 * m).Partition)
    (t : (2 * n₀).Partition) : (2 * (m + n₀)).Partition :=
  (castPartition (by omega) (addParts e t)).cCollapse (even_two_mul (m + n₀))

/-- Combinatorial Levi induction in type $B$: `Ind_e^{1}(ν) = (e + ν)_B`
(`def:nilp-levi-induction`(1)). -/
noncomputable def induceTypeB {m n₀ : ℕ} (e : (2 * m).Partition)
    (ν : (2 * n₀ + 1).Partition) : (2 * (m + n₀) + 1).Partition :=
  (castPartition (by omega) (addParts e ν)).bCollapse

/-- Pairwise $C$-collapse indices of `e + t`: indices `j` where `(e + t)_{2j}` and `(e + t)_{2j+1}`
are odd and `(e + t)_{2j+1} < (e + t)_{2j}` (`def:nilp-levi-induction`(2)). -/
def leviCollapseIdxC {m n₀ : ℕ} (e : (2 * m).Partition)
    (t : (2 * n₀).Partition) : Finset ℕ :=
  (Finset.range ((addParts e t).parts.sort (· ≥ ·)).length).filter fun j ↦
    ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 ∧
      ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 ∧
      ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
        ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j) 0

@[simp]
theorem mem_leviCollapseIdxC {m n₀ : ℕ} {e : (2 * m).Partition} {t : (2 * n₀).Partition} {j : ℕ} :
    j ∈ leviCollapseIdxC e t ↔
      ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 ∧
        ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 ∧
        ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
          ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j) 0 := by
  simp only [leviCollapseIdxC, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge
  have h0 : ((addParts e t).parts.sort (· ≥ ·)).getD (2 * j) 0 = 0 :=
    getD_eq_zero_of_le_li (by omega)
  omega

/-- Pairwise $B$-collapse indices of `e + ν`: indices `j` where `(e + ν)_{2j+1}` and
`(e + ν)_{2j+2}` are even and `(e + ν)_{2j+2} < (e + ν)_{2j+1}`
(`def:nilp-levi-induction`(2)). -/
def leviCollapseIdxB {m n₀ : ℕ} (e : (2 * m).Partition)
    (ν : (2 * n₀ + 1).Partition) : Finset ℕ :=
  (Finset.range ((addParts e ν).parts.sort (· ≥ ·)).length).filter fun j ↦
    ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 ∧
      ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 0 ∧
      ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
        ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 1) 0

@[simp]
theorem mem_leviCollapseIdxB {m n₀ : ℕ} {e : (2 * m).Partition} {ν : (2 * n₀ + 1).Partition}
    {j : ℕ} :
    j ∈ leviCollapseIdxB e ν ↔
      ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 ∧
        ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 0 ∧
        ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
          ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  simp only [leviCollapseIdxB, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge
  have h0 : ((addParts e ν).parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = 0 :=
    getD_eq_zero_of_le_li (by omega)
  omega

/-- Number of pairwise $C$-collapses `c_{-1}(e, t)` (`def:nilp-levi-induction`(2)). -/
def collapseCountC {m n₀ : ℕ} (e : (2 * m).Partition) (t : (2 * n₀).Partition) : ℕ :=
  (leviCollapseIdxC e t).card

theorem collapseCountC_def {m n₀ : ℕ} (e : (2 * m).Partition) (t : (2 * n₀).Partition) :
    collapseCountC e t = (leviCollapseIdxC e t).card := rfl

/-- Number of pairwise $B$-collapses `c_1(e, ν)` (`def:nilp-levi-induction`(2)). -/
def collapseCountB {m n₀ : ℕ} (e : (2 * m).Partition)
    (ν : (2 * n₀ + 1).Partition) : ℕ :=
  (leviCollapseIdxB e ν).card

theorem collapseCountB_def {m n₀ : ℕ} (e : (2 * m).Partition) (ν : (2 * n₀ + 1).Partition) :
    collapseCountB e ν = (leviCollapseIdxB e ν).card := rfl

/-! ### 2. Entrywise Formulas for Rigid-Special Levi Induction -/

private lemma rigidSpecialC_pair_eq {n₀ : ℕ} {t : (2 * n₀).Partition} (ht : t.IsRigidSpecialTypeC)
    (j : ℕ) :
    (t.parts.sort (· ≥ ·)).getD (2 * j) 0 = (t.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  have hpair := ((isSpecialTypeC_iff_pairedParity t).mp ht.2).2.2 j
  have hstep := ht.1.2.1 (2 * j)
  have hanti : (t.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤ (t.parts.sort (· ≥ ·)).getD (2 * j) 0 :=
    getD_sort_anti_li t (show 2 * j ≤ 2 * j + 1 by omega)
  omega

private lemma rigidSpecialB_pair_eq {n₀ : ℕ} {ν : (2 * n₀ + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) (j : ℕ) :
    (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 := by
  have hpair := ((isSpecialTypeB_iff_pairedParity ν).mp hν.2).2.2 (j + 1) (by omega)
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega] at hpair
  have hstep : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤
      (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 + 1 := by
    simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hν.1.2.1 (2 * j + 1)
  have hanti : (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ≤
      (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 :=
    getD_sort_anti_li ν (show 2 * j + 1 ≤ 2 * j + 2 by omega)
  omega

/-- Explicit closed-form entries of `induceTypeC e t` for an even partition `e` and rigid special
type-$C$ partition `t`: each strictly decreasing odd pair `(2j, 2j+1)` in `e + t` collapses by
`(-1, +1)` and all other entries are unchanged. -/
theorem induceTypeC_getD {m n₀ : ℕ} {e : (2 * m).Partition} {t : (2 * n₀).Partition}
    (he : e.IsEvenPartition) (ht : t.IsRigidSpecialTypeC) (i : ℕ) :
    ((induceTypeC e t).parts.sort (· ≥ ·)).getD i 0 =
      let x := fun k ↦ (e.parts.sort (· ≥ ·)).getD k 0 + (t.parts.sort (· ≥ ·)).getD k 0
      if x (2 * (i / 2)) % 2 = 1 ∧ x (2 * (i / 2) + 1) < x (2 * (i / 2)) then
        if i % 2 = 0 then x i - 1 else x i + 1
      else x i := by
  set x := fun k ↦ (e.parts.sort (· ≥ ·)).getD k 0 + (t.parts.sort (· ≥ ·)).getD k 0
  set f := fun k ↦
    if x (2 * (k / 2)) % 2 = 1 ∧ x (2 * (k / 2) + 1) < x (2 * (k / 2)) then
      if k % 2 = 0 then x k - 1 else x k + 1
    else x k
  have hx_eq : ∀ k, ((castPartition (show 2 * m + 2 * n₀ = 2 * (m + n₀) by omega)
      (addParts e t)).parts.sort (· ≥ ·)).getD k 0 = x k := by
    intro k; rw [castPartition_getD, addParts_getD]
  have hx_anti : Antitone x := fun _ _ hab ↦
    Nat.add_le_add (getD_sort_anti_li e hab) (getD_sort_anti_li t hab)
  have hx_pair_par : ∀ j, x (2 * j) % 2 = x (2 * j + 1) % 2 := fun j ↦ by
    have he0 := isEvenPartition_getD_mod_two he (2 * j)
    have he1 := isEvenPartition_getD_mod_two he (2 * j + 1)
    have ht01 := rigidSpecialC_pair_eq ht j
    dsimp only [x]; omega
  have hf_anti : Antitone f := by
    have hstep : ∀ k, f (k + 1) ≤ f k := by
      intro k
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · set j := k / 2
        have hk_eq : k = 2 * j := by omega
        have hdiv0 : 2 * (k / 2) = 2 * j := by omega
        have hdiv1 : 2 * ((k + 1) / 2) = 2 * j := by omega
        dsimp only [f]
        rw [hdiv0, hdiv1, hk_eq]
        have hle := hx_anti (show 2 * j ≤ 2 * j + 1 by omega)
        have hpar := hx_pair_par j
        split_ifs <;> omega
      · set j := k / 2
        have hk_eq : k = 2 * j + 1 := by omega
        have hdiv0 : 2 * (k / 2) = 2 * j := by omega
        have hdiv1 : 2 * ((k + 1) / 2) = 2 * (j + 1) := by omega
        dsimp only [f]
        rw [hdiv0, hdiv1, hk_eq, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
        have hle := hx_anti (show 2 * j + 1 ≤ 2 * (j + 1) by omega)
        have hpar0 := hx_pair_par j
        have hpar1 := hx_pair_par (j + 1)
        by_cases h1 : x (2 * j) % 2 = 1 ∧ x (2 * j + 1) < x (2 * j)
        · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
          by_cases h2 : x (2 * (j + 1)) % 2 = 1 ∧ x (2 * (j + 1) + 1) < x (2 * (j + 1))
          · rw [ite_eq_left h2, ite_eq_left (by omega : (2 * (j + 1)) % 2 = 0)]; omega
          · rw [ite_eq_right h2]
            by_cases hodd : x (2 * (j + 1)) % 2 = 1
            · omega
            · have : x (2 * j + 1) ≠ x (2 * (j + 1)) := by omega
              omega
        · rw [ite_eq_right h1]
          split_ifs <;> omega
    exact antitone_nat_of_succ_le hstep
  set R := max (e.parts.sort (· ≥ ·)).length (t.parts.sort (· ≥ ·)).length + 1
  set M := 2 * R
  have hx_zero : ∀ k ≥ M, x k = 0 := fun k hk ↦ by
    dsimp only [x]
    rw [getD_eq_zero_of_le_li (by omega), getD_eq_zero_of_le_li (by omega)]
  have hf_zero : ∀ k ≥ M, f k = 0 := fun k hk ↦ by
    dsimp only [f]
    have h0 : x (2 * (k / 2)) = 0 := hx_zero (2 * (k / 2)) (by omega)
    have h1 : x k = 0 := hx_zero k hk
    rw [h0, ite_eq_right (by omega), h1]
  have hpair_sum : ∀ j, f (2 * j) + f (2 * j + 1) = x (2 * j) + x (2 * j + 1) := fun j ↦ by
    dsimp only [f]
    rw [show 2 * (2 * j / 2) = 2 * j by omega, show 2 * ((2 * j + 1) / 2) = 2 * j by omega]
    by_cases h : x (2 * j) % 2 = 1 ∧ x (2 * j + 1) < x (2 * j)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega : (2 * j) % 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
  have hsum_even : ∀ r, (∑ k ∈ Finset.range (2 * r), f k) =
      ∑ k ∈ Finset.range (2 * r), x k := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc, add_assoc, hpair_sum r]
  have hf_sum : (∑ k ∈ Finset.range M, f k) = 2 * (m + n₀) := by
    rw [hsum_even R]
    dsimp only [x]
    rw [Finset.sum_add_distrib,
      ← list_sum_eq_finset_sum_getD_li (e.parts.sort (· ≥ ·)) (by omega),
      ← list_sum_eq_finset_sum_getD_li (t.parts.sort (· ≥ ·)) (by omega),
      sum_sort_eq_li e, sum_sort_eq_li t]
    omega
  set μ := ofList ((List.ofFn fun k : Fin M ↦ f k).filter (0 < ·)) (by
    have h1 : ((List.ofFn fun k : Fin M ↦ f k).filter (0 < ·)).sum =
        (List.ofFn fun k : Fin M ↦ f k).sum := by
      induction (List.ofFn fun k : Fin M ↦ f k) with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.filter_cons, List.sum_cons]
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have ha0 : a = 0 := by omega
          simp [ha0, ih]
    rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hf_sum])
  have hμ_getD : ∀ k, (μ.parts.sort (· ≥ ·)).getD k 0 = f k :=
    ofList_ofFn_getD hf_anti hf_zero hf_sum
  have hμ_odd : μ.IsOddPartEvenMult := by
    intro a ha
    have ha_pos : 0 < a := by obtain ⟨u, rfl⟩ := ha; omega
    have hlen : (μ.parts.sort (· ≥ ·)).length ≤ M := by
      by_contra hlt
      have hpos : 0 < (μ.parts.sort (· ≥ ·)).getD M 0 := by
        rw [getD_eq_getElem_li (by omega)]
        exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)))
      rw [hμ_getD M, hf_zero M le_rfl] at hpos; omega
    rw [← count_eq_card_filter_getD_li μ ha_pos hlen]
    have hpair_a : ∀ j, f (2 * j) = a ↔ f (2 * j + 1) = a := fun j ↦ by
      have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
      have hpar := hx_pair_par j
      have hle := hx_anti (show 2 * j ≤ 2 * j + 1 by omega)
      dsimp only [f]
      rw [show 2 * (2 * j / 2) = 2 * j by omega, show 2 * ((2 * j + 1) / 2) = 2 * j by omega]
      by_cases hc : x (2 * j) % 2 = 1 ∧ x (2 * j + 1) < x (2 * j)
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (by omega : (2 * j) % 2 = 0),
          ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
        omega
      · rw [ite_eq_right hc, ite_eq_right hc]
        by_cases hodd : x (2 * j) % 2 = 1
        · have : x (2 * j) = x (2 * j + 1) := by omega
          rw [this]
        · omega
    have hrec : ∀ r, Even ((Finset.range (2 * r)).filter fun k ↦ f k = a).card := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.range_add_one, Finset.range_add_one,
          Finset.filter_insert, Finset.filter_insert]
        by_cases h0 : f (2 * r) = a
        · have h1 : f (2 * r + 1) = a := (hpair_a r).mp h0
          rw [ite_eq_left h0, ite_eq_left h1, Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp)]
          obtain ⟨u, hu⟩ := ih; exact ⟨u + 1, by omega⟩
        · have h1 : f (2 * r + 1) ≠ a := fun h ↦ h0 ((hpair_a r).mpr h)
          rw [ite_eq_right h0, ite_eq_right h1]; exact ih
    simpa only [hμ_getD] using hrec R
  have hprefix : ∀ r, (∑ k ∈ Finset.range r, f k) =
      (∑ k ∈ Finset.range r, x k) -
        if r % 2 = 1 ∧ x (r - 1) % 2 = 1 ∧ x r < x (r - 1) then 1 else 0 := by
    intro r
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · rw [ite_eq_right (by omega), Nat.sub_zero,
        show r = 2 * (r / 2) by omega, hsum_even (r / 2)]
    · set j := r / 2
      have hr_eq : r = 2 * j + 1 := by omega
      rw [hr_eq, Finset.sum_range_succ, Finset.sum_range_succ, hsum_even j,
        show 2 * j + 1 - 1 = 2 * j by omega]
      dsimp only [f]
      rw [show 2 * (2 * j / 2) = 2 * j by omega]
      by_cases hc : x (2 * j) % 2 = 1 ∧ x (2 * j + 1) < x (2 * j)
      · rw [ite_eq_left hc, ite_eq_left (by omega : (2 * j) % 2 = 0),
          ite_eq_left ⟨by omega, hc.1, hc.2⟩]
        omega
      · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ⟨h.2.1, h.2.2⟩), Nat.sub_zero]
  set σ := castPartition (show 2 * m + 2 * n₀ = 2 * (m + n₀) by omega) (addParts e t)
  have hdom : σ.Dominates μ := by
    rw [dominates_iff]; intro r
    rw [sum_take_range_li, sum_take_range_li]
    have h1 : (∑ k ∈ Finset.range r, (μ.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, f k := Finset.sum_congr rfl fun k _ ↦ hμ_getD k
    have h2 : (∑ k ∈ Finset.range r, (σ.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, x k := Finset.sum_congr rfl fun k _ ↦ hx_eq k
    rw [h1, h2, hprefix r]; omega
  have hmax : ∀ τ : (2 * (m + n₀)).Partition, τ.IsOddPartEvenMult → σ.Dominates τ →
      μ.Dominates τ := by
    intro τ hτ_odd hσ_dom
    rw [dominates_iff] at hσ_dom ⊢
    intro r
    rw [sum_take_range_li, sum_take_range_li]
    have h1 : (∑ k ∈ Finset.range r, (μ.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, f k := Finset.sum_congr rfl fun k _ ↦ hμ_getD k
    have h2 : (∑ k ∈ Finset.range r, (σ.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, x k := Finset.sum_congr rfl fun k _ ↦ hx_eq k
    have hdom_r : (∑ k ∈ Finset.range r, (τ.parts.sort (· ≥ ·)).getD k 0) ≤
        ∑ k ∈ Finset.range r, x k := by
      have := hσ_dom r; rw [sum_take_range_li, sum_take_range_li, h2] at this; exact this
    rw [h1, hprefix r]
    by_cases hc : r % 2 = 1 ∧ x (r - 1) % 2 = 1 ∧ x r < x (r - 1)
    · rw [ite_eq_left hc]
      by_contra hgt
      have heq_sum : (∑ k ∈ Finset.range r, (τ.parts.sort (· ≥ ·)).getD k 0) =
          ∑ k ∈ Finset.range r, x k := by omega
      set lτ := τ.parts.sort (· ≥ ·)
      have hsum_odd : (∑ k ∈ Finset.range r, x k) % 2 = 1 := by
        set j := r / 2
        have hr_eq : r = 2 * j + 1 := by omega
        have hev_pre : ∀ u, (∑ k ∈ Finset.range (2 * u), x k) % 2 = 0 := fun u ↦ by
          induction u with
          | zero => simp
          | succ u ih =>
            rw [show 2 * (u + 1) = 2 * u + 1 + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ]
            have := hx_pair_par u; omega
        rw [hr_eq, Finset.sum_range_succ]
        have := hev_pre j
        have hodd : x (2 * j) % 2 = 1 := by
          have := hc.2.1; rwa [show r - 1 = 2 * j by omega] at this
        omega
      have htau_odd_cnt : ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card % 2 = 1 := by
        have hmod : (∑ k ∈ Finset.range r, lτ.getD k 0) % 2 =
            ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card % 2 := by
          rw [Finset.sum_nat_mod, ← Finset.sum_filter_add_sum_filter_not (Finset.range r)
            (fun k ↦ lτ.getD k 0 % 2 = 1)]
          have h1s : (∑ k ∈ (Finset.range r).filter (fun k ↦ lτ.getD k 0 % 2 = 1),
              lτ.getD k 0 % 2) =
              ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card := by
            rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
              smul_eq_mul, mul_one]
          have h2s : (∑ k ∈ (Finset.range r).filter (fun k ↦ ¬ lτ.getD k 0 % 2 = 1),
              lτ.getD k 0 % 2) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; omega
          rw [h1s, h2s, add_zero]
        rw [← hmod, heq_sum, hsum_odd]
      have htau_eq : lτ.getD (r - 1) 0 = lτ.getD r 0 := by
        by_contra hne
        have hlt_tau : lτ.getD r 0 < lτ.getD (r - 1) 0 :=
          lt_of_le_of_ne (getD_sort_anti_li τ (by omega)) (Ne.symm hne)
        have hS_even : Even ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card := by
          set S := (Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1
          rw [Finset.card_eq_sum_card_fiberwise (f := fun k ↦ lτ.getD k 0) (t := S.image _)
            (fun k hk ↦ Finset.mem_image_of_mem _ hk)]
          refine Finset.sum_induction _ (fun v ↦ Even v) (fun _ _ ha hb ↦ ha.add hb) Even.zero
            fun a ha ↦ ?_
          obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp ha
          have hk₀_mem := Finset.mem_filter.mp hk₀
          have hk₀_lt : k₀ < r := Finset.mem_range.mp hk₀_mem.1
          have ha_odd : Odd (lτ.getD k₀ 0) := Nat.odd_iff.mpr hk₀_mem.2
          have hge_v : lτ.getD (r - 1) 0 ≤ lτ.getD k₀ 0 := getD_sort_anti_li τ (by omega)
          have hEq : S.filter (fun k ↦ lτ.getD k 0 = lτ.getD k₀ 0) =
              (Finset.range (max r lτ.length)).filter (fun k ↦ lτ.getD k 0 = lτ.getD k₀ 0) := by
            ext k; simp only [S, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨⟨hk, _⟩, heq⟩; exact ⟨lt_of_lt_of_le hk (le_max_left _ lτ.length), heq⟩
            · rintro ⟨_, heq⟩
              have hkr : k < r := by
                by_contra hge
                have hanti_k : lτ.getD k 0 ≤ lτ.getD r 0 := getD_sort_anti_li τ (not_lt.mp hge)
                omega
              exact ⟨⟨hkr, by rw [heq]; exact hk₀_mem.2⟩, heq⟩
          rw [hEq, count_eq_card_filter_getD_li τ (by omega) (le_max_right r _)]
          exact hτ_odd _ ha_odd
        obtain ⟨u, hu⟩ := hS_even; omega
      have hdom_prev : (∑ k ∈ Finset.range (r - 1), lτ.getD k 0) ≤
          ∑ k ∈ Finset.range (r - 1), x k := by
        have := hσ_dom (r - 1)
        rw [sum_take_range_li, sum_take_range_li, Finset.sum_congr rfl fun k _ ↦ hx_eq k] at this
        exact this
      have hdom_next : (∑ k ∈ Finset.range (r + 1), lτ.getD k 0) ≤
          ∑ k ∈ Finset.range (r + 1), x k := by
        have := hσ_dom (r + 1)
        rw [sum_take_range_li, sum_take_range_li, Finset.sum_congr rfl fun k _ ↦ hx_eq k] at this
        exact this
      have hsp1 : (∑ k ∈ Finset.range r, lτ.getD k 0) =
          (∑ k ∈ Finset.range (r - 1), lτ.getD k 0) + lτ.getD (r - 1) 0 := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      have hsp2 : (∑ k ∈ Finset.range r, x k) =
          (∑ k ∈ Finset.range (r - 1), x k) + x (r - 1) := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hdom_next
      omega
    · rw [ite_eq_right hc, Nat.sub_zero]; exact hdom_r
  have hEq : induceTypeC e t = μ :=
    (cCollapse_eq_iff σ μ (even_two_mul (m + n₀))).mpr ⟨hμ_odd, hdom, hmax⟩
  rw [hEq, hμ_getD i]

/-- Explicit closed-form entries of `induceTypeB e ν` for an even partition `e` and rigid special
type-$B$ partition `ν`: index `0` is unchanged, each strictly decreasing even pair `(2j+1, 2j+2)`
in `e + ν` collapses by `(-1, +1)`, and all other entries are unchanged. -/
theorem induceTypeB_getD {m n₀ : ℕ} {e : (2 * m).Partition} {ν : (2 * n₀ + 1).Partition}
    (he : e.IsEvenPartition) (hν : ν.IsRigidSpecialTypeB) (i : ℕ) :
    ((induceTypeB e ν).parts.sort (· ≥ ·)).getD i 0 =
      let y := fun k ↦ (e.parts.sort (· ≥ ·)).getD k 0 + (ν.parts.sort (· ≥ ·)).getD k 0
      if i = 0 then y 0
      else if y (2 * ((i - 1) / 2) + 1) % 2 = 0 ∧
          y (2 * ((i - 1) / 2) + 2) < y (2 * ((i - 1) / 2) + 1) then
        if i % 2 = 1 then y i - 1 else y i + 1
      else y i := by
  set y := fun k ↦ (e.parts.sort (· ≥ ·)).getD k 0 + (ν.parts.sort (· ≥ ·)).getD k 0
  set f := fun k ↦
    if k = 0 then y 0
    else if y (2 * ((k - 1) / 2) + 1) % 2 = 0 ∧
        y (2 * ((k - 1) / 2) + 2) < y (2 * ((k - 1) / 2) + 1) then
      if k % 2 = 1 then y k - 1 else y k + 1
    else y k
  have hy_eq : ∀ k, ((castPartition (show 2 * m + (2 * n₀ + 1) = 2 * (m + n₀) + 1 by omega)
      (addParts e ν)).parts.sort (· ≥ ·)).getD k 0 = y k := by
    intro k; rw [castPartition_getD, addParts_getD]
  have hy_anti : Antitone y := fun _ _ hab ↦
    Nat.add_le_add (getD_sort_anti_li e hab) (getD_sort_anti_li ν hab)
  have hy0_odd : y 0 % 2 = 1 := by
    have he0 := isEvenPartition_getD_mod_two he 0
    have hν0 := Nat.odd_iff.mp ((isRigidSpecialTypeB_iff ν).mp hν).1
    dsimp only [y]; omega
  have hy_pair_par : ∀ j, y (2 * j + 1) % 2 = y (2 * j + 2) % 2 := fun j ↦ by
    have he1 := isEvenPartition_getD_mod_two he (2 * j + 1)
    have he2 := isEvenPartition_getD_mod_two he (2 * j + 2)
    have hν12 := rigidSpecialB_pair_eq hν j
    dsimp only [y]; omega
  have hf_anti : Antitone f := by
    have hstep : ∀ k, f (k + 1) ≤ f k := by
      intro k
      rcases k with _ | k'
      · dsimp only [f]
        have h01 : ¬ (0 + 1 : ℕ) = 0 := by omega
        rw [ite_eq_right h01, show (0 + 1 : ℕ) = 1 by omega, ite_eq_left rfl]
        have hle : y 1 ≤ y 0 := hy_anti (show 0 ≤ 1 by omega)
        split_ifs <;> omega
      · rcases Nat.mod_two_eq_zero_or_one k' with hk0 | hk1
        · set j := k' / 2
          have h1 : k' + 1 = 2 * j + 1 := by omega
          dsimp only [f]
          rw [h1, show 2 * j + 1 + 1 = 2 * j + 2 by omega,
            show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
            show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
            show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
            show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega]
          have hle := hy_anti (show 2 * j + 1 ≤ 2 * j + 2 by omega)
          have hpar := hy_pair_par j
          split_ifs <;> omega
        · set j := k' / 2
          have h1 : k' + 1 = 2 * j + 2 := by omega
          dsimp only [f]
          rw [h1, show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega,
            show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
            show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega,
            show 2 * ((2 * (j + 1) + 1 - 1) / 2) + 1 = 2 * (j + 1) + 1 by omega,
            show 2 * ((2 * (j + 1) + 1 - 1) / 2) + 2 = 2 * (j + 1) + 2 by omega,
            ite_eq_right (by omega : ¬ 2 * (j + 1) + 1 = 0),
            ite_eq_right (by omega : ¬ 2 * j + 2 = 0)]
          have hle := hy_anti (show 2 * j + 2 ≤ 2 * (j + 1) + 1 by omega)
          have hpar0 := hy_pair_par j
          have hpar1 := hy_pair_par (j + 1)
          by_cases hc1 : y (2 * j + 1) % 2 = 0 ∧ y (2 * j + 2) < y (2 * j + 1)
          · rw [ite_eq_left hc1, ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
            by_cases hc2 : y (2 * (j + 1) + 1) % 2 = 0 ∧
                y (2 * (j + 1) + 2) < y (2 * (j + 1) + 1)
            · rw [ite_eq_left hc2, ite_eq_left (by omega : (2 * (j + 1) + 1) % 2 = 1)]; omega
            · rw [ite_eq_right hc2]; omega
          · rw [ite_eq_right hc1]
            by_cases hc2 : y (2 * (j + 1) + 1) % 2 = 0 ∧
                y (2 * (j + 1) + 2) < y (2 * (j + 1) + 1)
            · rw [ite_eq_left hc2, ite_eq_left (by omega : (2 * (j + 1) + 1) % 2 = 1)]; omega
            · rw [ite_eq_right hc2]; exact hle
    exact antitone_nat_of_succ_le hstep
  set R := max (e.parts.sort (· ≥ ·)).length (ν.parts.sort (· ≥ ·)).length + 1
  set M := 2 * R + 1
  have hy_zero : ∀ k ≥ M, y k = 0 := fun k hk ↦ by
    dsimp only [y]
    rw [getD_eq_zero_of_le_li (by omega), getD_eq_zero_of_le_li (by omega)]
  have hf_zero : ∀ k ≥ M, f k = 0 := fun k hk ↦ by
    dsimp only [f]
    rw [ite_eq_right (by omega : ¬ k = 0)]
    have h0 : y (2 * ((k - 1) / 2) + 1) = 0 := hy_zero (2 * ((k - 1) / 2) + 1) (by omega)
    have h1 : y (2 * ((k - 1) / 2) + 2) = 0 := hy_zero (2 * ((k - 1) / 2) + 2) (by omega)
    have hk0 : y k = 0 := hy_zero k hk
    rw [h0, h1, ite_eq_right (by omega), hk0]
  have hpair_sum : ∀ j, f (2 * j + 1) + f (2 * j + 2) = y (2 * j + 1) + y (2 * j + 2) := fun j ↦ by
    dsimp only [f]
    rw [ite_eq_right (by omega : ¬ 2 * j + 1 = 0), ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
      show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
      show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
      show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
      show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega]
    by_cases h : y (2 * j + 1) % 2 = 0 ∧ y (2 * j + 2) < y (2 * j + 1)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
  have hsum_odd : ∀ r, (∑ k ∈ Finset.range (2 * r + 1), f k) =
      ∑ k ∈ Finset.range (2 * r + 1), y k := fun r ↦ by
    induction r with
    | zero => simp [f]
    | succ r ih =>
      have h1 : 2 * (r + 1) + 1 = (2 * r + 2) + 1 := by omega
      have h2 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ (f := f), Finset.sum_range_succ (f := y),
        h2, Finset.sum_range_succ (f := f), Finset.sum_range_succ (f := y), ih]
      have hp := hpair_sum r
      rw [h2] at hp
      omega
  have hf_sum : (∑ k ∈ Finset.range M, f k) = 2 * (m + n₀) + 1 := by
    rw [hsum_odd R]
    dsimp only [y]
    rw [Finset.sum_add_distrib,
      ← list_sum_eq_finset_sum_getD_li (e.parts.sort (· ≥ ·)) (by omega),
      ← list_sum_eq_finset_sum_getD_li (ν.parts.sort (· ≥ ·)) (by omega),
      sum_sort_eq_li e, sum_sort_eq_li ν]
    omega
  set τ₀ := ofList ((List.ofFn fun k : Fin M ↦ f k).filter (0 < ·)) (by
    have h1 : ((List.ofFn fun k : Fin M ↦ f k).filter (0 < ·)).sum =
        (List.ofFn fun k : Fin M ↦ f k).sum := by
      induction (List.ofFn fun k : Fin M ↦ f k) with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.filter_cons, List.sum_cons]
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have ha0 : a = 0 := by omega
          simp [ha0, ih]
    rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hf_sum])
  have hτ₀_getD : ∀ k, (τ₀.parts.sort (· ≥ ·)).getD k 0 = f k :=
    ofList_ofFn_getD hf_anti hf_zero hf_sum
  have hτ₀_ev : τ₀.IsEvenPartEvenMult := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      rw [Multiset.count_eq_zero.mpr (fun h ↦ by have := τ₀.parts_pos h; omega)]; exact Even.zero
    · have ha_pos : 0 < a := by omega
      have hlen : (τ₀.parts.sort (· ≥ ·)).length ≤ M := by
        by_contra hlt
        have hpos : 0 < (τ₀.parts.sort (· ≥ ·)).getD M 0 := by
          rw [getD_eq_getElem_li (by omega)]
          exact τ₀.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)))
        rw [hτ₀_getD M, hf_zero M le_rfl] at hpos; omega
      rw [← count_eq_card_filter_getD_li τ₀ ha_pos hlen]
      have hae : a % 2 = 0 := Nat.even_iff.mp ha
      have hpair_a : ∀ j, f (2 * j + 1) = a ↔ f (2 * j + 2) = a := fun j ↦ by
        have hpar := hy_pair_par j
        have hle := hy_anti (show 2 * j + 1 ≤ 2 * j + 2 by omega)
        dsimp only [f]
        rw [ite_eq_right (by omega : ¬ 2 * j + 1 = 0), ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
          show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
          show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
          show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
          show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega]
        by_cases hc : y (2 * j + 1) % 2 = 0 ∧ y (2 * j + 2) < y (2 * j + 1)
        · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
            ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
          omega
        · rw [ite_eq_right hc, ite_eq_right hc]
          by_cases hev : y (2 * j + 1) % 2 = 0
          · have : y (2 * j + 1) = y (2 * j + 2) := by omega
            rw [this]
          · omega
      have hrec : ∀ r, Even ((Finset.range (2 * r + 1)).filter fun k ↦ f k = a).card := fun r ↦ by
        induction r with
        | zero =>
          have hne : f 0 ≠ a := by dsimp only [f]; rw [ite_eq_left rfl]; omega
          have hempty : ((Finset.range 1).filter fun k ↦ f k = a) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hk, hfk⟩; rw [show k = 0 by omega] at hfk; exact hne hfk
          rw [show 2 * 0 + 1 = 1 by omega, hempty, Finset.card_empty]; exact Even.zero
        | succ r ih =>
          rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega, Finset.range_add_one,
            Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
          by_cases h1 : f (2 * r + 1) = a
          · have h2 : f (2 * r + 2) = a := (hpair_a r).mp h1
            rw [ite_eq_left h1, ite_eq_left h2, Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp)]
            obtain ⟨u, hu⟩ := ih; exact ⟨u + 1, by omega⟩
          · have h2 : f (2 * r + 2) ≠ a := fun h ↦ h1 ((hpair_a r).mpr h)
            rw [ite_eq_right h1, ite_eq_right h2]; exact ih
      simpa only [hτ₀_getD] using hrec R
  have hprefix : ∀ r, (∑ k ∈ Finset.range r, f k) =
      (∑ k ∈ Finset.range r, y k) -
        if 2 ≤ r ∧ r % 2 = 0 ∧ y (r - 1) % 2 = 0 ∧ y r < y (r - 1) then 1 else 0 := by
    intro r
    rcases r with _ | r'
    · simp
    · rcases Nat.mod_two_eq_zero_or_one r' with hr0 | hr1
      · rw [ite_eq_right (by omega), Nat.sub_zero,
          show r' + 1 = 2 * (r' / 2) + 1 by omega, hsum_odd (r' / 2)]
      · set j := r' / 2
        have hr_eq : r' + 1 = (2 * j + 1) + 1 := by omega
        rw [hr_eq, Finset.sum_range_succ (f := f), Finset.sum_range_succ (f := y), hsum_odd j,
          show (2 * j + 1) + 1 - 1 = 2 * j + 1 by omega,
          show (2 * j + 1) + 1 = 2 * j + 2 by omega]
        dsimp only [f]
        rw [ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
          show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
          show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega]
        by_cases hc : y (2 * j + 1) % 2 = 0 ∧ y (2 * j + 2) < y (2 * j + 1)
        · rw [ite_eq_left hc, ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
            ite_eq_left ⟨by omega, by omega, hc.1, hc.2⟩]
          omega
        · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ⟨h.2.2.1, h.2.2.2⟩), Nat.sub_zero]
  set σ := castPartition (show 2 * m + (2 * n₀ + 1) = 2 * (m + n₀) + 1 by omega) (addParts e ν)
  have hdom : σ.Dominates τ₀ := by
    rw [dominates_iff]; intro r
    rw [sum_take_range_li, sum_take_range_li]
    have h1 : (∑ k ∈ Finset.range r, (τ₀.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, f k := Finset.sum_congr rfl fun k _ ↦ hτ₀_getD k
    have h2 : (∑ k ∈ Finset.range r, (σ.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, y k := Finset.sum_congr rfl fun k _ ↦ hy_eq k
    rw [h1, h2, hprefix r]; omega
  have hmax : ∀ τ : (2 * (m + n₀) + 1).Partition, τ.IsEvenPartEvenMult → σ.Dominates τ →
      τ₀.Dominates τ := by
    intro τ hτ_ev hσ_dom
    rw [dominates_iff] at hσ_dom ⊢
    intro r
    rw [sum_take_range_li, sum_take_range_li]
    have h1 : (∑ k ∈ Finset.range r, (τ₀.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, f k := Finset.sum_congr rfl fun k _ ↦ hτ₀_getD k
    have h2 : (∑ k ∈ Finset.range r, (σ.parts.sort (· ≥ ·)).getD k 0) =
        ∑ k ∈ Finset.range r, y k := Finset.sum_congr rfl fun k _ ↦ hy_eq k
    have hdom_r : (∑ k ∈ Finset.range r, (τ.parts.sort (· ≥ ·)).getD k 0) ≤
        ∑ k ∈ Finset.range r, y k := by
      have := hσ_dom r; rw [sum_take_range_li, sum_take_range_li, h2] at this; exact this
    rw [h1, hprefix r]
    by_cases hc : 2 ≤ r ∧ r % 2 = 0 ∧ y (r - 1) % 2 = 0 ∧ y r < y (r - 1)
    · rw [ite_eq_left hc]
      by_contra hgt
      have heq_sum : (∑ k ∈ Finset.range r, (τ.parts.sort (· ≥ ·)).getD k 0) =
          ∑ k ∈ Finset.range r, y k := by omega
      set lτ := τ.parts.sort (· ≥ ·)
      have hsum_odd : (∑ k ∈ Finset.range r, y k) % 2 = 1 := by
        set j := (r - 2) / 2
        have hr_eq : r = 2 * j + 2 := by omega
        have hodd_pre : ∀ u, (∑ k ∈ Finset.range (2 * u + 1), y k) % 2 = 1 := fun u ↦ by
          induction u with
          | zero => simp [hy0_odd]
          | succ u ih =>
            rw [show 2 * (u + 1) + 1 = 2 * u + 1 + 1 + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ]
            have := hy_pair_par u; omega
        rw [hr_eq, Finset.sum_range_succ]
        have := hodd_pre j
        have hev : y (2 * j + 1) % 2 = 0 := by
          have := hc.2.2.1; rwa [show r - 1 = 2 * j + 1 by omega] at this
        omega
      have htau_ev_cnt : ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 0).card % 2 = 1 := by
        have hmod : (∑ k ∈ Finset.range r, lτ.getD k 0) % 2 =
            ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card % 2 := by
          rw [Finset.sum_nat_mod, ← Finset.sum_filter_add_sum_filter_not (Finset.range r)
            (fun k ↦ lτ.getD k 0 % 2 = 1)]
          have h1s : (∑ k ∈ (Finset.range r).filter (fun k ↦ lτ.getD k 0 % 2 = 1),
              lτ.getD k 0 % 2) =
              ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card := by
            rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
              smul_eq_mul, mul_one]
          have h2s : (∑ k ∈ (Finset.range r).filter (fun k ↦ ¬ lτ.getD k 0 % 2 = 1),
              lτ.getD k 0 % 2) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; omega
          rw [h1s, h2s, add_zero]
        have hodd_c : ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card % 2 = 1 := by
          rw [← hmod, heq_sum, hsum_odd]
        have htot : ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 0).card +
            ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1).card = r := by
          have hdisj : Disjoint ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 0)
              ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1) := by
            rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
          rw [← Finset.card_union_of_disjoint hdisj]
          have hunion : ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 0) ∪
              ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 1) = Finset.range r := by
            ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ by
              rcases Nat.mod_two_eq_zero_or_one (lτ.getD k 0) with h0 | h1
              · exact Or.inl ⟨hk, h0⟩
              · exact Or.inr ⟨hk, h1⟩⟩
          rw [hunion, Finset.card_range]
        omega
      have htau_eq : lτ.getD (r - 1) 0 = lτ.getD r 0 := by
        by_contra hne
        have hlt_tau : lτ.getD r 0 < lτ.getD (r - 1) 0 :=
          lt_of_le_of_ne (getD_sort_anti_li τ (by omega)) (Ne.symm hne)
        have hS_even : Even ((Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 0).card := by
          set S := (Finset.range r).filter fun k ↦ lτ.getD k 0 % 2 = 0
          rw [Finset.card_eq_sum_card_fiberwise (f := fun k ↦ lτ.getD k 0) (t := S.image _)
            (fun k hk ↦ Finset.mem_image_of_mem _ hk)]
          refine Finset.sum_induction _ (fun v ↦ Even v) (fun _ _ ha hb ↦ ha.add hb) Even.zero
            fun a ha ↦ ?_
          obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp ha
          have hk₀_mem := Finset.mem_filter.mp hk₀
          have hk₀_lt : k₀ < r := Finset.mem_range.mp hk₀_mem.1
          have ha_ev : Even (lτ.getD k₀ 0) := Nat.even_iff.mpr hk₀_mem.2
          have hge_v : lτ.getD (r - 1) 0 ≤ lτ.getD k₀ 0 := getD_sort_anti_li τ (by omega)
          have hEq : S.filter (fun k ↦ lτ.getD k 0 = lτ.getD k₀ 0) =
              (Finset.range (max r lτ.length)).filter (fun k ↦ lτ.getD k 0 = lτ.getD k₀ 0) := by
            ext k; simp only [S, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨⟨hk, _⟩, heq⟩; exact ⟨lt_of_lt_of_le hk (le_max_left _ lτ.length), heq⟩
            · rintro ⟨_, heq⟩
              have hkr : k < r := by
                by_contra hge
                have hanti_k : lτ.getD k 0 ≤ lτ.getD r 0 := getD_sort_anti_li τ (not_lt.mp hge)
                omega
              exact ⟨⟨hkr, by rw [heq]; exact hk₀_mem.2⟩, heq⟩
          rw [hEq, count_eq_card_filter_getD_li τ (by omega) (le_max_right r _)]
          exact hτ_ev _ ha_ev
        obtain ⟨u, hu⟩ := hS_even; omega
      have hdom_prev : (∑ k ∈ Finset.range (r - 1), lτ.getD k 0) ≤
          ∑ k ∈ Finset.range (r - 1), y k := by
        have := hσ_dom (r - 1)
        rw [sum_take_range_li, sum_take_range_li, Finset.sum_congr rfl fun k _ ↦ hy_eq k] at this
        exact this
      have hdom_next : (∑ k ∈ Finset.range (r + 1), lτ.getD k 0) ≤
          ∑ k ∈ Finset.range (r + 1), y k := by
        have := hσ_dom (r + 1)
        rw [sum_take_range_li, sum_take_range_li, Finset.sum_congr rfl fun k _ ↦ hy_eq k] at this
        exact this
      have hsp1 : (∑ k ∈ Finset.range r, lτ.getD k 0) =
          (∑ k ∈ Finset.range (r - 1), lτ.getD k 0) + lτ.getD (r - 1) 0 := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      have hsp2 : (∑ k ∈ Finset.range r, y k) =
          (∑ k ∈ Finset.range (r - 1), y k) + y (r - 1) := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hdom_next
      omega
    · rw [ite_eq_right hc, Nat.sub_zero]; exact hdom_r
  have hEq : induceTypeB e ν = τ₀ :=
    (bCollapse_eq_iff σ τ₀).mpr ⟨hτ₀_ev, hdom, hmax⟩
  rw [hEq, hτ₀_getD i]

/-! ### 3. Springer–Langlands Compatibility (`thm:nilp-induction-langlands-seesaw`(1)) -/

/-- Inducing a rigid special type-$C$ partition by an even partition always produces a special
type-$C$ partition. -/
theorem isSpecialTypeC_induceTypeC {m n₀ : ℕ} {e : (2 * m).Partition} {t : (2 * n₀).Partition}
    (he : e.IsEvenPartition) (ht : t.IsRigidSpecialTypeC) :
    (induceTypeC e t).IsSpecialTypeC := by
  rw [isSpecialTypeC_iff_pairedParity]
  refine ⟨even_two_mul (m + n₀), ?_, fun j ↦ ?_⟩
  · unfold induceTypeC; exact cCollapse_isOddPartEvenMult _ _
  · rw [induceTypeC_getD he ht (2 * j), induceTypeC_getD he ht (2 * j + 1)]
    simp only [show 2 * (2 * j / 2) = 2 * j by omega,
      show 2 * ((2 * j + 1) / 2) = 2 * j by omega]
    have he0 := isEvenPartition_getD_mod_two he (2 * j)
    have he1 := isEvenPartition_getD_mod_two he (2 * j + 1)
    have ht01 := rigidSpecialC_pair_eq ht j
    split_ifs <;> omega

/-- **Springer–Langlands compatibility (`thm:nilp-induction-langlands-seesaw`(1))**:
for every even partition `e` and rigid special type-$C$ partition `t`,
`S((e + t)_C) = (e + S(t))_B`. -/
theorem springerDual_induceTypeC {m n₀ : ℕ} {e : (2 * m).Partition} {t : (2 * n₀).Partition}
    (he : e.IsEvenPartition) (ht : t.IsRigidSpecialTypeC) :
    (induceTypeC e t).springerDual = induceTypeB e t.springerDual := by
  have hsp : (induceTypeC e t).IsSpecialTypeC := isSpecialTypeC_induceTypeC he ht
  have hSt_rigid : t.springerDual.IsRigidSpecialTypeB := springerDual_isRigidSpecialTypeB ht
  apply eq_of_getD_eq_li
  intro i
  rw [springerDual_getD hsp i, induceTypeB_getD he hSt_rigid i]
  set E := fun k ↦ (e.parts.sort (· ≥ ·)).getD k 0
  set T := fun k ↦ (t.parts.sort (· ≥ ·)).getD k 0
  set D := fun k ↦ ((induceTypeC e t).parts.sort (· ≥ ·)).getD k 0
  set S := fun k ↦ (t.springerDual.parts.sort (· ≥ ·)).getD k 0
  have hD : ∀ k, D k =
      if (E (2 * (k / 2)) + T (2 * (k / 2))) % 2 = 1 ∧
          E (2 * (k / 2) + 1) + T (2 * (k / 2) + 1) < E (2 * (k / 2)) + T (2 * (k / 2)) then
        if k % 2 = 0 then E k + T k - 1 else E k + T k + 1
      else E k + T k := fun k ↦ induceTypeC_getD he ht k
  have hS : ∀ k, S k = springerDualFun T k := fun k ↦ springerDual_getD ht.2 k
  have hE_ev : ∀ k, E k % 2 = 0 := fun k ↦ isEvenPartition_getD_mod_two he k
  have hE_anti : Antitone E := getD_sort_anti_li e
  have hT_anti : Antitone T := getD_sort_anti_li t
  have hT_step : ∀ k, T k ≤ T (k + 1) + 1 := ht.1.2.1
  have hT_pair : ∀ j, T (2 * j) = T (2 * j + 1) := rigidSpecialC_pair_eq ht
  change springerDualFun D i =
    if i = 0 then E 0 + S 0
    else if (E (2 * ((i - 1) / 2) + 1) + S (2 * ((i - 1) / 2) + 1)) % 2 = 0 ∧
        E (2 * ((i - 1) / 2) + 2) + S (2 * ((i - 1) / 2) + 2) <
          E (2 * ((i - 1) / 2) + 1) + S (2 * ((i - 1) / 2) + 1) then
      if i % 2 = 1 then E i + S i - 1 else E i + S i + 1
    else E i + S i
  rcases i with _ | i'
  · rw [springerDualFun_def, hD 0, hS 0, springerDualFun_def, ite_eq_left rfl]
    simp only [Nat.zero_div, Nat.mul_zero, zero_add, ↓reduceIte]
    have hE0 := hE_ev 0; have hE1 := hE_ev 1
    have hT01 : T 0 = T 1 := hT_pair 0
    have hle : E 1 ≤ E 0 := hE_anti (show 0 ≤ 1 by omega)
    by_cases hT0 : T 0 % 2 = 1
    · rw [ite_eq_left hT0]
      by_cases hlt : E 1 + T 1 < E 0 + T 0
      · have hcond : (E 0 + T 0) % 2 = 1 ∧ E 1 + T 1 < E 0 + T 0 := ⟨by omega, hlt⟩
        rw [ite_eq_left hcond, ite_eq_right (by omega)]; omega
      · have hnc : ¬ ((E 0 + T 0) % 2 = 1 ∧ E 1 + T 1 < E 0 + T 0) := fun h ↦ hlt h.2
        rw [ite_eq_right hnc, ite_eq_left (by omega)]
    · have hnc : ¬ ((E 0 + T 0) % 2 = 1 ∧ E 1 + T 1 < E 0 + T 0) := by omega
      rw [ite_eq_right hT0, ite_eq_right hnc, ite_eq_right (by omega)]; omega
  · rcases Nat.mod_two_eq_zero_or_one i' with hi0 | hi1
    · set j := i' / 2
      have hi_eq : i' + 1 = 2 * j + 1 := by omega
      rw [hi_eq, ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
        show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
        show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
        ite_eq_left (by omega : (2 * j + 1) % 2 = 1)]
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
        ite_eq_left (by omega : (2 * j + 1) % 2 = 1)]
      have hD1 := hD (2 * j + 1)
      have hD2 := hD (2 * j + 2)
      rw [show 2 * ((2 * j + 1) / 2) = 2 * j by omega] at hD1
      rw [show 2 * ((2 * j + 2) / 2) = 2 * (j + 1) by omega] at hD2
      have hS1 : S (2 * j + 1) = springerDualFun T (2 * j + 1) := hS (2 * j + 1)
      have hS2 : S (2 * j + 2) = springerDualFun T (2 * j + 2) := hS (2 * j + 2)
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
        ite_eq_left (by omega : (2 * j + 1) % 2 = 1)] at hS1
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1),
        show 2 * j + 2 - 1 = 2 * j + 1 by omega] at hS2
      have hE0 := hE_ev (2 * j); have hE1 := hE_ev (2 * j + 1)
      have hE2 := hE_ev (2 * j + 2); have hE3 := hE_ev (2 * j + 3)
      have hT01 := hT_pair j
      have hT23 : T (2 * j + 2) = T (2 * j + 3) := hT_pair (j + 1)
      have hT12_le : T (2 * j + 2) ≤ T (2 * j + 1) := hT_anti (by omega)
      have hT12_step : T (2 * j + 1) ≤ T (2 * j + 2) + 1 := hT_step (2 * j + 1)
      have hE01 : E (2 * j + 1) ≤ E (2 * j) := hE_anti (by omega)
      have hE12 : E (2 * j + 2) ≤ E (2 * j + 1) := hE_anti (by omega)
      have hE23 : E (2 * j + 3) ≤ E (2 * j + 2) := hE_anti (by omega)
      have hD2_le : D (2 * j + 2) ≤ E (2 * j + 2) + T (2 * j + 2) := by
        rw [hD2, ite_eq_left (by omega : (2 * j + 2) % 2 = 0)]
        split_ifs
        · exact Nat.sub_le _ 1
        · exact le_rfl
      by_cases hT1_odd : T (2 * j + 1) % 2 = 1
      · rw [ite_eq_left hT1_odd] at hS1
        rw [hS1, ite_eq_right (by omega : ¬ ((E (2 * j + 1) + T (2 * j + 1)) % 2 = 0 ∧ _))]
        by_cases hlt01 : E (2 * j + 1) + T (2 * j + 1) < E (2 * j) + T (2 * j)
        · rw [ite_eq_left ⟨by omega, hlt01⟩,
            ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)] at hD1
          rw [hD1, show 2 * j + 1 + 1 = 2 * j + 2 by omega, ite_eq_right (by omega),
            ite_eq_right (by omega)]
          omega
        · rw [ite_eq_right (fun h ↦ hlt01 h.2)] at hD1
          rw [hD1, ite_eq_left (by omega)]
      · rw [ite_eq_right hT1_odd] at hS1
        rw [ite_eq_right (by omega : ¬ ((E (2 * j) + T (2 * j)) % 2 = 1 ∧ _))] at hD1
        by_cases hT12_eq : T (2 * j + 1) = T (2 * j + 2)
        · rw [ite_eq_left hT12_eq] at hS1
          rw [ite_eq_right (by omega : ¬ T (2 * j + 2) % 2 = 1), ite_eq_left hT12_eq] at hS2
          rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hD2
          rw [ite_eq_right (by omega : ¬ ((E (2 * j + 2) + T (2 * j + 2)) % 2 = 1 ∧ _))] at hD2
          rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, hD1, hD2, hS1, hS2,
            ite_eq_right (by omega)]
          by_cases hE12_lt : E (2 * j + 2) < E (2 * j + 1)
          · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        · have hT12_diff : T (2 * j + 1) = T (2 * j + 2) + 1 := by omega
          rw [ite_eq_right hT12_eq] at hS1
          rw [ite_eq_left (by omega : T (2 * j + 2) % 2 = 1)] at hS2
          rw [hS1, ite_eq_right (by omega : ¬ ((E (2 * j + 1) + (T (2 * j + 1) - 1)) % 2 = 0 ∧ _))]
          rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, hD1, ite_eq_right (by omega),
            ite_eq_right (by omega)]
          omega
    · set j := i' / 2
      have hi_eq : i' + 1 = 2 * j + 2 := by omega
      rw [hi_eq, ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
        show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
        show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega,
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1),
        show 2 * j + 2 - 1 = 2 * j + 1 by omega]
      have hD1 := hD (2 * j + 1)
      have hD2 := hD (2 * j + 2)
      rw [show 2 * ((2 * j + 1) / 2) = 2 * j by omega] at hD1
      rw [show 2 * ((2 * j + 2) / 2) = 2 * (j + 1) by omega] at hD2
      have hS1 : S (2 * j + 1) = springerDualFun T (2 * j + 1) := hS (2 * j + 1)
      have hS2 : S (2 * j + 2) = springerDualFun T (2 * j + 2) := hS (2 * j + 2)
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 1 = 0),
        ite_eq_left (by omega : (2 * j + 1) % 2 = 1)] at hS1
      rw [springerDualFun_def, ite_eq_right (by omega : ¬ 2 * j + 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1),
        show 2 * j + 2 - 1 = 2 * j + 1 by omega] at hS2
      have hE0 := hE_ev (2 * j); have hE1 := hE_ev (2 * j + 1)
      have hE2 := hE_ev (2 * j + 2); have hE3 := hE_ev (2 * j + 3)
      have hT01 := hT_pair j
      have hT23 : T (2 * j + 2) = T (2 * j + 3) := hT_pair (j + 1)
      have hT12_le : T (2 * j + 2) ≤ T (2 * j + 1) := hT_anti (by omega)
      have hT12_step : T (2 * j + 1) ≤ T (2 * j + 2) + 1 := hT_step (2 * j + 1)
      have hE01 : E (2 * j + 1) ≤ E (2 * j) := hE_anti (by omega)
      have hE12 : E (2 * j + 2) ≤ E (2 * j + 1) := hE_anti (by omega)
      have hE23 : E (2 * j + 3) ≤ E (2 * j + 2) := hE_anti (by omega)
      have hD1_ge : E (2 * j + 1) + T (2 * j + 1) ≤ D (2 * j + 1) := by
        rw [hD1, ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
        split_ifs <;> omega
      by_cases hT2_odd : T (2 * j + 2) % 2 = 1
      · rw [ite_eq_left hT2_odd] at hS2
        have hS1_odd : S (2 * j + 1) % 2 = 1 := by
          rw [hS1]; rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]; split_ifs <;> omega
        rw [hS2, ite_eq_right (by omega : ¬ ((E (2 * j + 1) + S (2 * j + 1)) % 2 = 0 ∧ _))]
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 + 1 = 2 * j + 3 by omega] at hD2
        by_cases hlt23 : E (2 * j + 3) + T (2 * j + 3) < E (2 * j + 2) + T (2 * j + 2)
        · rw [ite_eq_left ⟨by omega, hlt23⟩, ite_eq_left (by omega : (2 * j + 2) % 2 = 0)] at hD2
          rw [hD2, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        · rw [ite_eq_right (fun h ↦ hlt23 h.2)] at hD2
          rw [hD2, ite_eq_left (by omega)]
      · rw [ite_eq_right hT2_odd] at hS2
        rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hD2
        rw [ite_eq_right (by omega : ¬ ((E (2 * j + 2) + T (2 * j + 2)) % 2 = 1 ∧ _))] at hD2
        by_cases hT12_eq : T (2 * j + 1) = T (2 * j + 2)
        · rw [ite_eq_left hT12_eq] at hS2
          rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega,
            ite_eq_right (by omega : ¬ T (2 * j + 1) % 2 = 1), ite_eq_left hT12_eq] at hS1
          rw [ite_eq_right (by omega : ¬ ((E (2 * j) + T (2 * j)) % 2 = 1 ∧ _))] at hD1
          rw [hD1, hD2, hS1, hS2, ite_eq_right (by omega)]
          by_cases hE12_lt : E (2 * j + 2) < E (2 * j + 1)
          · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        · have hT12_diff : T (2 * j + 1) = T (2 * j + 2) + 1 := by omega
          rw [ite_eq_right hT12_eq] at hS2
          rw [ite_eq_left (by omega : T (2 * j + 1) % 2 = 1)] at hS1
          rw [hS1, hS2, ite_eq_right (by omega : ¬ ((E (2 * j + 1) + T (2 * j + 1)) % 2 = 0 ∧ _))]
          rw [hD2, ite_eq_right (by omega), ite_eq_right (by omega)]; omega

end Nat.Partition
