/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.LeviSeesaw

/-!
# Richardson Polarization Footprints and Hirai $R$-Equivalence

This module formalizes the combinatorial footprint of polarization degrees for Richardson nilpotent
orbits in types $C_n$ and $B_n$ (`prop:nilp-richardson-footprint`), computing the minimal
polarization exponents `α` and `β`, the maximal Hirai $R$-equivalence chain length `m = m'`, the
exact characterization of all valid polarization dividing indices, and the resulting contiguous
geometric progression of degree pairs
`{(2^{α + j}, 2^{β + m - j}) | 0 ≤ j ≤ m}` together with `q_C(μ) = α + β + m`.

## Main declarations

- `Nat.Partition.dividingIdxC`, `Nat.Partition.dividingIdxC_zero`
- `Nat.Partition.dividingIdxB`
- `Nat.Partition.footprintAlpha`, `Nat.Partition.footprintAlpha_zero`
- `Nat.Partition.footprintBeta`
- `Nat.Partition.footprintChainLenC`, `Nat.Partition.footprintChainLenC_zero`
- `Nat.Partition.footprintChainLenB`
- `Nat.Partition.exists_polarizationC_at_iff`
- `Nat.Partition.collapseIdxC_card_eq_footprintAlpha_add`
- `Nat.Partition.exists_polarizationB_at_iff`
- `Nat.Partition.collapseIdxB_card_eq_footprintBeta_add`
- `Nat.Partition.footprintChainLenC_eq_footprintChainLenB`
- `Nat.Partition.lusztigQuotientRankC_eq_footprint_sum`
- `Nat.Partition.richardson_footprint_degree_pairs`
-/

@[expose] public section

namespace Nat.Partition

/-! ### Helper lemmas -/

private lemma getD_eq_getElem_fp {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le_fp {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti_fp {n : ℕ} (μ : n.Partition) :
    Antitone (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro i j hij
  dsimp only
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [getD_eq_getElem_fp hi, getD_eq_getElem_fp hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi hj hlt
  · rw [getD_eq_zero_of_le_fp (not_lt.mp hj)]; exact Nat.zero_le _

private lemma sum_sort_eq_fp {n : ℕ} (μ : n.Partition) :
    (μ.parts.sort (· ≥ ·)).sum = n := by
  have h1 : (μ.parts.sort (· ≥ ·)).sum = μ.parts.sum := by
    simpa only [Multiset.sum_coe] using congrArg Multiset.sum (Multiset.sort_eq μ.parts (· ≥ ·))
  rw [h1, μ.parts_sum]

private lemma list_sum_eq_finset_sum_getD_fp (l : List ℕ) {M : ℕ} (hM : l.length ≤ M) :
    l.sum = ∑ i ∈ Finset.range M, l.getD i 0 := by
  have h1 : ∀ xs : List ℕ, xs.sum = ∑ i ∈ Finset.range xs.length, xs.getD i 0 := by
    intro xs; induction xs with
    | nil => simp
    | cons a rest ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
      simp only [List.getD_cons_succ, ← ih, add_comm]
  rw [h1 l]
  refine Finset.sum_subset (Finset.range_mono hM) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  exact getD_eq_zero_of_le_fp hi

private lemma eq_of_getD_eq_fp {n : ℕ} {μ ν : n.Partition}
    (h : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).getD i 0) : μ = ν := by
  have hsort : μ.parts.sort (· ≥ ·) = ν.parts.sort (· ≥ ·) := by
    apply List.ext_getElem
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hpos : 0 < (ν.parts.sort (· ≥ ·)).getD (μ.parts.sort (· ≥ ·)).length 0 := by
          rw [getD_eq_getElem_fp hlt]
          exact ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        rw [← h, getD_eq_zero_of_le_fp le_rfl] at hpos; omega
      · have hpos : 0 < (μ.parts.sort (· ≥ ·)).getD (ν.parts.sort (· ≥ ·)).length 0 := by
          rw [getD_eq_getElem_fp hlt]
          exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
        rw [h, getD_eq_zero_of_le_fp le_rfl] at hpos; omega
    · intro i h1 h2
      have hi := h i; rwa [getD_eq_getElem_fp h1, getD_eq_getElem_fp h2] at hi
  ext1
  have h1 := Multiset.sort_eq μ.parts (· ≥ ·)
  have h2 := Multiset.sort_eq ν.parts (· ≥ ·)
  rw [← h1, ← h2, hsort]

private lemma ofList_ofFn_getD_fp {n M : ℕ} {f : ℕ → ℕ}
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
    rw [getD_eq_getElem_fp hi]
    have hEq := congrArg (fun l : List ℕ ↦ l.getD i 0) hposList_eq
    have hlen_take : i < (raw.take posList.length).length := by
      rw [List.length_take, List.length_ofFn]; omega
    rw [getD_eq_getElem_fp hi, getD_eq_getElem_fp hlen_take, List.getElem_take] at hEq
    simpa [raw] using hEq
  · rw [getD_eq_zero_of_le_fp (not_lt.mp hi)]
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

/-! ### 1. Dividing Indices and Footprint Invariants -/

/-- Minimal dividing index `k` of a type-$C_n$ partition `μ`: the smallest `k` such that
`μ_i` is even for all `i ≥ 2 * k` (`prop:nilp-richardson-footprint`). -/
noncomputable def dividingIdxC {n : ℕ} (μ : (2 * n).Partition) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∀ i ≥ 2 * k, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 from
    ⟨(μ.parts.sort (· ≥ ·)).length, fun i hi ↦ by
      rw [getD_eq_zero_of_le_fp (by omega)]⟩)

@[simp]
theorem dividingIdxC_zero (μ : (2 * 0).Partition) : dividingIdxC μ = 0 := by
  classical
  have h0 : ∀ i ≥ 2 * 0, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 := fun i _ ↦ by
    have hnil : μ.parts.sort (· ≥ ·) = [] := by
      have := sum_sort_eq_fp μ
      cases hs : μ.parts.sort (· ≥ ·) with
      | nil => rfl
      | cons a rest =>
        rw [hs, List.sum_cons] at this
        have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; simp))
        omega
    rw [hnil]; simp
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h0)

/-- Maximal odd-prefix half-length `l` of a type-$B_n$ partition `ν`: the smallest `l` such that
`(ν.parts.sort (· ≥ ·)).getD (2 * l + 1) 0` is even (`prop:nilp-richardson-footprint`, where the
1-based first even index is `2 * (l + 1)`). Thus `ν_i` is odd for all `i ≤ 2 * l` (0-based) and
`ν_{2 * l + 1}` is even (possibly `0`). -/
noncomputable def dividingIdxB {n : ℕ} (ν : (2 * n + 1).Partition) : ℕ := by
  classical
  exact Nat.find (show ∃ l, (ν.parts.sort (· ≥ ·)).getD (2 * l + 1) 0 % 2 = 0 from
    ⟨(ν.parts.sort (· ≥ ·)).length, by
      rw [getD_eq_zero_of_le_fp (by omega)]⟩)

/-- Minimal type-$C$ polarization exponent `α` of `μ`: half the number of even parts to the left of
the dividing index `2 * dividingIdxC μ`, i.e., `#{j < dividingIdxC μ | μ_{2j} is even}`
(`prop:nilp-richardson-footprint`). -/
noncomputable def footprintAlpha {n : ℕ} (μ : (2 * n).Partition) : ℕ :=
  ((Finset.range (dividingIdxC μ)).filter fun j ↦
    (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0).card

@[simp]
theorem footprintAlpha_zero (μ : (2 * 0).Partition) : footprintAlpha μ = 0 := by
  simp [footprintAlpha]

/-- Minimal type-$B$ polarization exponent `β` of `ν`: half the number of odd parts to the right of
the dividing line `2 * dividingIdxB ν + 1`, i.e.,
`#{j | dividingIdxB ν ≤ j ∧ ν_{2j+1} is odd}` (`prop:nilp-richardson-footprint`). -/
noncomputable def footprintBeta {n : ℕ} (ν : (2 * n + 1).Partition) : ℕ :=
  ((Finset.range (ν.parts.sort (· ≥ ·)).length).filter fun j ↦
    dividingIdxB ν ≤ j ∧ (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1).card

/-- Maximal Hirai $R$-equivalence chain length `m` on the type-$C_n$ side: the largest `m` such
that for every `0 ≤ j < m`, `μ_{2k + 2j + 2} < μ_{2k + 2j + 1}` (0-based, `k = dividingIdxC μ`)
(`prop:nilp-richardson-footprint`). -/
noncomputable def footprintChainLenC {n : ℕ} (μ : (2 * n).Partition) : ℕ := by
  classical
  let k := dividingIdxC μ
  let d := fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0
  exact Nat.find (show ∃ m, ¬ (d (2 * k + 2 * m + 2) < d (2 * k + 2 * m + 1)) from
    ⟨(μ.parts.sort (· ≥ ·)).length, by
      dsimp only [d]
      rw [getD_eq_zero_of_le_fp (by omega), getD_eq_zero_of_le_fp (by omega)]
      omega⟩)

@[simp]
theorem footprintChainLenC_zero (μ : (2 * 0).Partition) : footprintChainLenC μ = 0 := by
  classical
  have hnil : μ.parts.sort (· ≥ ·) = [] := by
    have := sum_sort_eq_fp μ
    cases hs : μ.parts.sort (· ≥ ·) with
    | nil => rfl
    | cons a rest =>
      rw [hs, List.sum_cons] at this
      have ha : 0 < a := μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; simp))
      omega
  have h0 : ¬ ((μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * 0 + 2) 0 <
      (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * 0 + 1) 0) := by
    rw [hnil]; simp
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h0)

/-- Maximal Hirai $R$-equivalence chain length `m'` on the type-$B_n$ side: the largest `m' ≤ l`
(where `l = dividingIdxB ν`) such that for every `0 ≤ j < m'`,
`ν_{2(l - j) - 1} < ν_{2(l - j) - 2}` (0-based) (`prop:nilp-richardson-footprint`). -/
noncomputable def footprintChainLenB {n : ℕ} (ν : (2 * n + 1).Partition) : ℕ := by
  classical
  let l := dividingIdxB ν
  let f := fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0
  exact Nat.find (show ∃ m, l ≤ m ∨ ¬ (f (2 * (l - m) - 1) < f (2 * (l - m) - 2)) from
    ⟨l, Or.inl le_rfl⟩)

/-! ### 2. Basic Properties of `dividingIdxC`, `dividingIdxB`, and Chain Lengths -/

/-- Every sorted part of `μ` at index `≥ 2 * dividingIdxC μ` is even. -/
theorem dividingIdxC_spec {n : ℕ} (μ : (2 * n).Partition) :
    ∀ i ≥ 2 * dividingIdxC μ, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 := by
  classical exact Nat.find_spec (p := fun k ↦ ∀ i ≥ 2 * k,
    (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) _

/-- `dividingIdxC μ` is minimal among even-tail dividing indices. -/
theorem dividingIdxC_le_of_even_tail {n : ℕ} (μ : (2 * n).Partition) {u : ℕ}
    (hu : ∀ i ≥ 2 * u, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) :
    dividingIdxC μ ≤ u := by
  classical exact Nat.find_min' (p := fun k ↦ ∀ i ≥ 2 * k,
    (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0) _ hu

private lemma dividingIdxC_last_odd {n : ℕ} {μ : (2 * n).Partition} (hsp : μ.IsSpecialTypeC)
    (hk : 0 < dividingIdxC μ) :
    (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ - 1) 0 % 2 = 1 := by
  classical
  set k := dividingIdxC μ
  have hpair := ((isSpecialTypeC_iff_pairedParity μ).mp hsp).2.2
  have hsuf := dividingIdxC_spec μ
  by_contra hne
  have h1 : (μ.parts.sort (· ≥ ·)).getD (2 * k - 1) 0 % 2 = 0 := by omega
  have h0 : (μ.parts.sort (· ≥ ·)).getD (2 * (k - 1)) 0 % 2 = 0 := by
    have hp := hpair (k - 1)
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hp; omega
  have hle : k ≤ k - 1 := dividingIdxC_le_of_even_tail μ fun i hi ↦ by
    have hsp_i : i = 2 * (k - 1) ∨ i = 2 * k - 1 ∨ 2 * k ≤ i := by omega
    rcases hsp_i with rfl | rfl | hi'
    · exact h0
    · exact h1
    · exact hsuf i hi'
  omega

private lemma footprintChainLenC_lt_spec {n : ℕ} (μ : (2 * n).Partition) {j : ℕ}
    (hj : j < footprintChainLenC μ) :
    (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * j + 2) 0 <
      (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * j + 1) 0 := by
  classical
  have h := Nat.find_min (p := fun m ↦ ¬ ((μ.parts.sort (· ≥ ·)).getD
    (2 * dividingIdxC μ + 2 * m + 2) 0 <
      (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * m + 1) 0)) _ hj
  exact not_not.mp h

private lemma footprintChainLenC_stop {n : ℕ} (μ : (2 * n).Partition) :
    ¬ ((μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * footprintChainLenC μ + 2) 0 <
      (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * footprintChainLenC μ + 1) 0) := by
  classical
  exact Nat.find_spec (p := fun m ↦ ¬ ((μ.parts.sort (· ≥ ·)).getD
    (2 * dividingIdxC μ + 2 * m + 2) 0 <
      (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * m + 1) 0)) _

private lemma dividingIdxB_spec {n : ℕ} (ν : (2 * n + 1).Partition) :
    (ν.parts.sort (· ≥ ·)).getD (2 * dividingIdxB ν + 1) 0 % 2 = 0 := by
  classical
  exact Nat.find_spec (p := fun l ↦ (ν.parts.sort (· ≥ ·)).getD (2 * l + 1) 0 % 2 = 0) _

private lemma dividingIdxB_lt_odd {n : ℕ} (ν : (2 * n + 1).Partition) {j : ℕ}
    (hj : j < dividingIdxB ν) :
    (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 := by
  classical
  have h := Nat.find_min (p := fun l ↦ (ν.parts.sort (· ≥ ·)).getD (2 * l + 1) 0 % 2 = 0) _ hj
  omega

private lemma specialTypeB_pair_parity {n : ℕ} {ν : (2 * n + 1).Partition}
    (hsp : ν.IsSpecialTypeB) :
    (ν.parts.sort (· ≥ ·)).getD 0 0 % 2 = 1 ∧
      ∀ j, (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 =
        (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 := by
  obtain ⟨_, hev_mult, hpair⟩ := (isSpecialTypeB_iff_pairedParity ν).mp hsp
  have hpair' : ∀ j, (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 =
      (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 := fun j ↦ by
    have h := hpair (j + 1) (by omega)
    rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show 2 * (j + 1) = 2 * j + 2 by omega] at h
  refine ⟨?_, hpair'⟩
  set l := ν.parts.sort (· ≥ ·)
  set M := l.length / 2 + 1
  have hsum : (∑ i ∈ Finset.range (2 * M + 1), l.getD i 0) = 2 * n + 1 := by
    rw [← list_sum_eq_finset_sum_getD_fp l (by omega), sum_sort_eq_fp ν]
  have htail_ev : ∀ r, (∑ i ∈ Finset.range (2 * r + 1), l.getD i 0) % 2 = l.getD 0 0 % 2 := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      have h1 : 2 * (r + 1) + 1 = (2 * r + 2) + 1 := by omega
      have h2 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ, h2, Finset.sum_range_succ]
      have hp := hpair' r; rw [h2] at hp; omega
  have hm := htail_ev M
  rw [hsum] at hm; omega

private lemma dividingIdxB_prefix_odd {n : ℕ} {ν : (2 * n + 1).Partition} (hsp : ν.IsSpecialTypeB) :
    ∀ i < 2 * dividingIdxB ν + 1, (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1 := by
  obtain ⟨h0_odd, hpair⟩ := specialTypeB_pair_parity hsp
  intro i hi
  rcases i with _ | i'
  · exact h0_odd
  · set j := i' / 2
    have hj : j < dividingIdxB ν := by omega
    have h1 := dividingIdxB_lt_odd ν hj
    have hp := hpair j
    rcases Nat.mod_two_eq_zero_or_one i' with h0 | h2
    · rw [show i' + 1 = 2 * j + 1 by omega]; exact h1
    · rw [show i' + 1 = 2 * j + 2 by omega]; omega

private lemma dividingIdxB_le_of_even {n : ℕ} (ν : (2 * n + 1).Partition) {u : ℕ}
    (hu : (ν.parts.sort (· ≥ ·)).getD (2 * u + 1) 0 % 2 = 0) :
    dividingIdxB ν ≤ u := by
  classical
  exact Nat.find_min' (p := fun l ↦ (ν.parts.sort (· ≥ ·)).getD (2 * l + 1) 0 % 2 = 0) _ hu

private lemma footprintChainLenB_le {n : ℕ} (ν : (2 * n + 1).Partition) :
    footprintChainLenB ν ≤ dividingIdxB ν := by
  classical
  exact Nat.find_min' (p := fun m ↦ dividingIdxB ν ≤ m ∨
    ¬ ((ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - m) - 1) 0 <
      (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - m) - 2) 0)) _ (Or.inl le_rfl)

private lemma footprintChainLenB_lt_spec {n : ℕ} (ν : (2 * n + 1).Partition) {j : ℕ}
    (hj : j < footprintChainLenB ν) :
    (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - j) - 1) 0 <
      (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - j) - 2) 0 := by
  classical
  have h := Nat.find_min (p := fun m ↦ dividingIdxB ν ≤ m ∨
    ¬ ((ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - m) - 1) 0 <
      (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - m) - 2) 0)) _ hj
  exact not_not.mp (not_or.mp h).2

private lemma footprintChainLenB_stop {n : ℕ} (ν : (2 * n + 1).Partition) :
    dividingIdxB ν ≤ footprintChainLenB ν ∨
      ¬ ((ν.parts.sort (· ≥ ·)).getD
          (2 * (dividingIdxB ν - footprintChainLenB ν) - 1) 0 <
        (ν.parts.sort (· ≥ ·)).getD
          (2 * (dividingIdxB ν - footprintChainLenB ν) - 2) 0) := by
  classical
  exact Nat.find_spec (p := fun m ↦ dividingIdxB ν ≤ m ∨
    ¬ ((ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - m) - 1) 0 <
      (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - m) - 2) 0)) _

/-! ### 3. Type-$C_n$ Polarization Characterization and Collapse Count -/

/-- For any type-$C_n$ pre-collapse polarization `μ'` at dividing index `u` with $C$-collapse `μ`,
the number of $C$-collapses equals `footprintAlpha μ + (u - dividingIdxC μ)`
(`prop:nilp-richardson-footprint`(1), type $C_n$). -/
theorem collapseIdxC_card_eq_footprintAlpha_add {n : ℕ} {μ μ' : (2 * n).Partition} {u : ℕ}
    (hpol : μ'.IsPolarizationC u) (hcol : μ'.cCollapse (even_two_mul n) = μ) :
    dividingIdxC μ ≤ u ∧
      (collapseIdxC μ' u).card = footprintAlpha μ + (u - dividingIdxC μ) := by
  have hget : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 =
      if i < 2 * u ∧ (μ'.parts.sort (· ≥ ·)).getD (2 * (i / 2) + 1) 0 <
          (μ'.parts.sort (· ≥ ·)).getD (2 * (i / 2)) 0 then
        if i % 2 = 0 then (μ'.parts.sort (· ≥ ·)).getD i 0 - 1
        else (μ'.parts.sort (· ≥ ·)).getD i 0 + 1
      else (μ'.parts.sort (· ≥ ·)).getD i 0 := fun i ↦ by
    rw [← hcol]; exact cCollapse_of_isPolarizationC_getD hpol i
  have hku : dividingIdxC μ ≤ u := by
    apply dividingIdxC_le_of_even_tail μ
    intro i hi
    rw [hget i, ite_eq_right (by omega)]
    exact hpol.2 i hi
  refine ⟨hku, ?_⟩
  set k := dividingIdxC μ
  have hmem : ∀ j, j ∈ collapseIdxC μ' u ↔
      j < u ∧ (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0 := fun j ↦ by
    rw [mem_collapseIdxC]
    have h0 := hget (2 * j)
    rw [show 2 * (2 * j / 2) = 2 * j by omega] at h0
    constructor
    · rintro ⟨hj, hlt⟩
      refine ⟨hj, ?_⟩
      have hodd : (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 := hpol.1 (2 * j) (by omega)
      rw [h0, ite_eq_left ⟨by omega, hlt⟩, ite_eq_left (by omega : (2 * j) % 2 = 0)]
      omega
    · rintro ⟨hj, hev⟩
      refine ⟨hj, ?_⟩
      have hodd : (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 := hpol.1 (2 * j) (by omega)
      rw [h0] at hev
      by_contra hnotlt
      rw [ite_eq_right (fun h ↦ hnotlt h.2)] at hev; omega
  have hcol_eq : collapseIdxC μ' u =
      ((Finset.range k).filter fun j ↦ (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0) ∪
      Finset.Ico k u := by
    ext j
    simp only [hmem, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hju, hev⟩
      by_cases hjk : j < k
      · exact Or.inl ⟨hjk, hev⟩
      · exact Or.inr ⟨by omega, hju⟩
    · rintro (⟨hjk, hev⟩ | ⟨hkj, hju⟩)
      · exact ⟨by omega, hev⟩
      · exact ⟨hju, dividingIdxC_spec μ (2 * j) (by omega)⟩
  have hdisj : Disjoint
      ((Finset.range k).filter fun j ↦ (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0)
      (Finset.Ico k u) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_range] at hj1
    simp only [Finset.mem_Ico] at hj2
    omega
  rw [hcol_eq, Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
  rfl

/-- **Exact characterization of valid type-$C_n$ polarization dividing indices
(`prop:nilp-richardson-footprint`(1)–(2))**:
for a Richardson type-$C_n$ partition `μ`, there exists a pre-collapse polarization `μ'` at
dividing index `u` with `(μ')_C = μ` if and only if
`dividingIdxC μ ≤ u ≤ dividingIdxC μ + footprintChainLenC μ`. -/
theorem exists_polarizationC_at_iff {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsRichardsonTypeC)
    (u : ℕ) :
    (∃ μ' : (2 * n).Partition, μ'.IsPolarizationC u ∧ μ'.cCollapse (even_two_mul n) = μ) ↔
      dividingIdxC μ ≤ u ∧ u ≤ dividingIdxC μ + footprintChainLenC μ := by
  have hd_anti : Antitone (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := getD_sort_anti_fp μ
  have hsuf : ∀ i ≥ 2 * dividingIdxC μ, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 :=
    dividingIdxC_spec μ
  have hsp : μ.IsSpecialTypeC := hμ.isSpecialTypeC
  have hpair_all : ∀ j, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
      (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 :=
    ((isSpecialTypeC_iff_pairedParity μ).mp hsp).2.2
  constructor
  · rintro ⟨μ', hpol, hcol⟩
    have hku : dividingIdxC μ ≤ u := (collapseIdxC_card_eq_footprintAlpha_add hpol hcol).1
    refine ⟨hku, ?_⟩
    by_contra hgt
    have hle_m : dividingIdxC μ + footprintChainLenC μ < u := by omega
    have hget : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 =
        if i < 2 * u ∧ (μ'.parts.sort (· ≥ ·)).getD (2 * (i / 2) + 1) 0 <
            (μ'.parts.sort (· ≥ ·)).getD (2 * (i / 2)) 0 then
          if i % 2 = 0 then (μ'.parts.sort (· ≥ ·)).getD i 0 - 1
          else (μ'.parts.sort (· ≥ ·)).getD i 0 + 1
        else (μ'.parts.sort (· ≥ ·)).getD i 0 := fun i ↦ by
      rw [← hcol]; exact cCollapse_of_isPolarizationC_getD hpol i
    have hd'_anti : Antitone (fun i ↦ (μ'.parts.sort (· ≥ ·)).getD i 0) := getD_sort_anti_fp μ'
    let j := dividingIdxC μ + footprintChainLenC μ
    have hodd0 : (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 := hpol.1 (2 * j) (by omega)
    have hodd1 : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 :=
      hpol.1 (2 * j + 1) (by omega)
    have hev0 : (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0 := hsuf (2 * j) (by omega)
    have hev1 : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 := hsuf (2 * j + 1) (by omega)
    have hcol_j : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
        (μ'.parts.sort (· ≥ ·)).getD (2 * j) 0 := by
      have h0 := hget (2 * j)
      rw [show 2 * (2 * j / 2) = 2 * j by omega] at h0
      by_contra hnotlt
      rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h0; omega
    have hd1_eq : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 =
        (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 + 1 := by
      have h1 := hget (2 * j + 1)
      rw [show 2 * ((2 * j + 1) / 2) = 2 * j by omega,
        ite_eq_left ⟨by omega, hcol_j⟩, ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)] at h1
      exact h1
    have hd2_le : (μ.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ≤
        (μ'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 := by
      have h2 := hget (2 * j + 2)
      rw [show 2 * ((2 * j + 2) / 2) = 2 * (j + 1) by omega] at h2
      by_cases hlt2 : 2 * j + 2 < 2 * u
      · have hodd2 : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 1 :=
          hpol.1 (2 * j + 2) hlt2
        have hev2 : (μ.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 0 :=
          hsuf (2 * j + 2) (by omega)
        have hcol2 : (μ'.parts.sort (· ≥ ·)).getD (2 * (j + 1) + 1) 0 <
            (μ'.parts.sort (· ≥ ·)).getD (2 * (j + 1)) 0 := by
          by_contra hnotlt
          rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h2
          rw [show 2 * (j + 1) = 2 * j + 2 by omega] at *; omega
        rw [ite_eq_left ⟨hlt2, hcol2⟩, ite_eq_left (by omega : (2 * j + 2) % 2 = 0)] at h2
        omega
      · rw [ite_eq_right (fun h ↦ hlt2 h.1)] at h2; omega
    have hanti_12 : (μ'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ≤
        (μ'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := hd'_anti (show 2 * j + 1 ≤ 2 * j + 2 by omega)
    have hstop := footprintChainLenC_stop μ
    have : (μ.parts.sort (· ≥ ·)).getD
          (2 * dividingIdxC μ + 2 * footprintChainLenC μ + 2) 0 <
        (μ.parts.sort (· ≥ ·)).getD
          (2 * dividingIdxC μ + 2 * footprintChainLenC μ + 1) 0 := by
      have h1 : 2 * dividingIdxC μ + 2 * footprintChainLenC μ + 2 = 2 * j + 2 := by omega
      have h2 : 2 * dividingIdxC μ + 2 * footprintChainLenC μ + 1 = 2 * j + 1 := by omega
      rw [h1, h2]; omega
    exact hstop this
  · rintro ⟨hku, hum⟩
    obtain ⟨hodd_mult, k₀, hsuf₀, hpair₀, hgap₀⟩ := isRichardsonTypeC_def μ |>.mp hμ
    have hk_le_k₀ : dividingIdxC μ ≤ k₀ := dividingIdxC_le_of_even_tail μ hsuf₀
    let g : ℕ → ℕ := fun i ↦
      if i < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 then
        if i % 2 = 0 then (μ.parts.sort (· ≥ ·)).getD i 0 + 1
        else (μ.parts.sort (· ≥ ·)).getD i 0 - 1
      else (μ.parts.sort (· ≥ ·)).getD i 0
    have hd_pos_ev : ∀ i < 2 * u, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 →
        2 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 := by
      intro i hi hev
      by_cases hik : i < 2 * dividingIdxC μ
      · have hk_pos : 0 < dividingIdxC μ := by omega
        have hodd := dividingIdxC_last_odd hsp hk_pos
        have hle : (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ - 1) 0 ≤
            (μ.parts.sort (· ≥ ·)).getD i 0 := hd_anti (show i ≤ 2 * dividingIdxC μ - 1 by omega)
        omega
      · let t := (i - 2 * dividingIdxC μ) / 2
        have htm : t < footprintChainLenC μ := by omega
        have hlt := footprintChainLenC_lt_spec μ htm
        have hle : (μ.parts.sort (· ≥ ·)).getD (2 * dividingIdxC μ + 2 * t + 1) 0 ≤
            (μ.parts.sort (· ≥ ·)).getD i 0 :=
          hd_anti (show i ≤ 2 * dividingIdxC μ + 2 * t + 1 by omega)
        omega
    have hg_anti : Antitone g := by
      apply antitone_nat_of_succ_le
      intro i
      have hle : (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 :=
        hd_anti (Nat.le_succ i)
      dsimp only [g]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · rw [ite_eq_left hi0, ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
        by_cases hc1 : i < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0
        · rw [ite_eq_left hc1]
          have hp := hpair_all (i / 2)
          rw [show 2 * (i / 2) = i by omega] at hp
          have hc2 : i + 1 < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 0 :=
            ⟨by omega, by omega⟩
          rw [ite_eq_left hc2]; omega
        · rw [ite_eq_right hc1]
          by_cases hc2 : i + 1 < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 0
          · have hp := hpair_all (i / 2)
            rw [show 2 * (i / 2) = i by omega] at hp
            exact absurd ⟨by omega, by omega⟩ hc1
          · rw [ite_eq_right hc2]; exact hle
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0), ite_eq_left (by omega : (i + 1) % 2 = 0)]
        let j := i / 2
        have hi_eq : i = 2 * j + 1 := by omega
        have hi1_eq : i + 1 = 2 * j + 2 := by omega
        by_cases hc1 : i < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0
        · rw [ite_eq_left hc1]
          by_cases hjk : j + 1 < dividingIdxC μ
          · by_cases hc2 : i + 1 < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 0
            · rw [ite_eq_left hc2]
              have hgap := hgap₀ j (by omega) (by rw [← hi_eq]; exact hc1.2)
                (by rw [← hi1_eq]; exact hc2.2)
              rw [← hi_eq, ← hi1_eq] at hgap; omega
            · rw [ite_eq_right hc2]
              have hodd2 : (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 1 := by
                have : i + 1 < 2 * u := by omega
                by_contra h; exact hc2 ⟨this, by omega⟩
              omega
          · by_cases hjeq : j + 1 = dividingIdxC μ
            · have hk_pos : 0 < dividingIdxC μ := by omega
              have hodd := dividingIdxC_last_odd hsp hk_pos
              rw [show 2 * dividingIdxC μ - 1 = i by omega] at hodd
              have := hc1.2; omega
            · let t := j - dividingIdxC μ
              have htm : t < footprintChainLenC μ := by omega
              have hlt := footprintChainLenC_lt_spec μ htm
              rw [show 2 * dividingIdxC μ + 2 * t + 2 = i + 1 by omega,
                show 2 * dividingIdxC μ + 2 * t + 1 = i by omega] at hlt
              have hev2 : (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 0 := hsuf (i + 1) (by omega)
              have hev1 : (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 := hc1.2
              split_ifs <;> omega
        · rw [ite_eq_right hc1]
          by_cases hc2 : i + 1 < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 0
          · rw [ite_eq_left hc2]
            have hodd1 : (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 1 := by
              by_contra h; exact hc1 ⟨by omega, by omega⟩
            have hev2 := hc2.2; omega
          · rw [ite_eq_right hc2]; exact hle
    let M := max (μ.parts.sort (· ≥ ·)).length (2 * u) + 2
    have hd_zero : ∀ i ≥ M, (μ.parts.sort (· ≥ ·)).getD i 0 = 0 :=
      fun i hi ↦ getD_eq_zero_of_le_fp (by omega)
    have hg_zero : ∀ i ≥ M, g i = 0 := fun i hi ↦ by
      dsimp only [g]; rw [ite_eq_right (by omega), hd_zero i hi]
    have hg_pair_sum : ∀ j, g (2 * j) + g (2 * j + 1) =
        (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 + (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 :=
      fun j ↦ by
      dsimp only [g]
      have hp := hpair_all j
      rw [ite_eq_left (by omega : (2 * j) % 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
      by_cases hc : 2 * j < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0
      · have hc1 : 2 * j + 1 < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 :=
          ⟨by omega, by omega⟩
        have hpos1 := hd_pos_ev (2 * j + 1) hc1.1 hc1.2
        rw [ite_eq_left hc, ite_eq_left hc1]; omega
      · have hc1 : ¬ (2 * j + 1 < 2 * u ∧ (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0) :=
          fun h ↦ hc ⟨by omega, by omega⟩
        rw [ite_eq_right hc, ite_eq_right hc1]
    let M' := 2 * (M / 2 + 1)
    have hg_zero' : ∀ i ≥ M', g i = 0 := fun i hi ↦ hg_zero i (by omega)
    have hg_sum : (∑ i ∈ Finset.range M', g i) = 2 * n := by
      have hrec : ∀ r, (∑ i ∈ Finset.range (2 * r), g i) =
          ∑ i ∈ Finset.range (2 * r), (μ.parts.sort (· ≥ ·)).getD i 0 := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
          rw [h1, Finset.sum_range_succ (f := g),
            Finset.sum_range_succ (f := fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0),
            Finset.sum_range_succ (f := g),
            Finset.sum_range_succ (f := fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0), ih]
          have hp := hg_pair_sum r; omega
      rw [hrec (M / 2 + 1), ← list_sum_eq_finset_sum_getD_fp (μ.parts.sort (· ≥ ·)) (by omega),
        sum_sort_eq_fp μ]
    let μ' : (2 * n).Partition :=
      ofList ((List.ofFn fun k : Fin M' ↦ g k).filter (0 < ·)) (by
        have h1 : ((List.ofFn fun k : Fin M' ↦ g k).filter (0 < ·)).sum =
            (List.ofFn fun k : Fin M' ↦ g k).sum := by
          induction (List.ofFn fun k : Fin M' ↦ g k) with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.filter_cons, List.sum_cons]
            by_cases ha : 0 < a
            · simp [ha, ih]
            · have ha0 : a = 0 := by omega
              simp [ha0, ih]
        rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hg_sum])
    have hμ'_getD : ∀ i, (μ'.parts.sort (· ≥ ·)).getD i 0 = g i :=
      ofList_ofFn_getD_fp hg_anti hg_zero' hg_sum
    have hpol : μ'.IsPolarizationC u := by
      rw [isPolarizationC_def]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hμ'_getD i]; dsimp only [g]
        by_cases hev : (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 0
        · rw [ite_eq_left ⟨hi, hev⟩]
          have hpos := hd_pos_ev i hi hev
          split_ifs <;> omega
        · rw [ite_eq_right (fun h ↦ hev h.2)]; omega
      · rw [hμ'_getD i]; dsimp only [g]
        rw [ite_eq_right (by omega)]
        exact hsuf i (by omega)
    refine ⟨μ', hpol, ?_⟩
    apply eq_of_getD_eq_fp
    intro i
    rw [cCollapse_of_isPolarizationC_getD hpol i]
    simp only [hμ'_getD]
    by_cases hiu : i < 2 * u
    · let j := i / 2
      have h2j : 2 * j < 2 * u := by omega
      have h2j1 : 2 * j + 1 < 2 * u := by omega
      have hp := hpair_all j
      by_cases hev : (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0
      · have hev1 : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 := by omega
        have hpos1 := hd_pos_ev (2 * j + 1) h2j1 hev1
        have hg0 : g (2 * j) = (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 + 1 := by
          dsimp only [g]; rw [ite_eq_left ⟨h2j, hev⟩, ite_eq_left (by omega : (2 * j) % 2 = 0)]
        have hg1 : g (2 * j + 1) = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 - 1 := by
          dsimp only [g]
          rw [ite_eq_left ⟨h2j1, hev1⟩, ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
        have hle_j : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤
            (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 := hd_anti (show 2 * j ≤ 2 * j + 1 by omega)
        have hlt_g : g (2 * j + 1) < g (2 * j) := by omega
        rw [ite_eq_left ⟨hiu, hlt_g⟩]
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
        · have hi_eq : i = 2 * j := by omega
          rw [ite_eq_left hi0, hi_eq, hg0]; omega
        · have hi_eq : i = 2 * j + 1 := by omega
          rw [ite_eq_right (by omega : ¬ i % 2 = 0), hi_eq, hg1]; omega
      · have hodd0 : (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 := by omega
        have hodd1 : (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 := by omega
        obtain ⟨k₁, μ₀', hpol₀, hcol₀⟩ := exists_polarizationC_of_isRichardsonTypeC hμ
        have hdeq : (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 =
            (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
          have h0 := cCollapse_of_isPolarizationC_getD hpol₀ (2 * j)
          have h1 := cCollapse_of_isPolarizationC_getD hpol₀ (2 * j + 1)
          rw [hcol₀] at h0 h1
          rw [show 2 * (2 * j / 2) = 2 * j by omega] at h0
          rw [show 2 * ((2 * j + 1) / 2) = 2 * j by omega] at h1
          have hlt0 : 2 * j < 2 * k₁ := by
            by_contra hge
            have := hpol₀.2 (2 * j) (not_lt.mp hge)
            rw [ite_eq_right (by omega)] at h0; omega
          have hp0_odd : (μ₀'.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 := hpol₀.1 (2 * j) hlt0
          have hnotlt : ¬ (μ₀'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 <
              (μ₀'.parts.sort (· ≥ ·)).getD (2 * j) 0 := by
            intro hlt
            rw [ite_eq_left ⟨hlt0, hlt⟩, ite_eq_left (by omega : (2 * j) % 2 = 0)] at h0; omega
          have hle0 : (μ₀'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤
              (μ₀'.parts.sort (· ≥ ·)).getD (2 * j) 0 :=
            getD_sort_anti_fp μ₀' (show 2 * j ≤ 2 * j + 1 by omega)
          rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h0 h1; omega
        have hg0 : g (2 * j) = (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 := by
          dsimp only [g]; rw [ite_eq_right (by omega)]
        have hg1 : g (2 * j + 1) = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
          dsimp only [g]; rw [ite_eq_right (by omega)]
        have hnotlt_g : ¬ (i < 2 * u ∧ g (2 * (i / 2) + 1) < g (2 * (i / 2))) := by
          change ¬ (i < 2 * u ∧ g (2 * j + 1) < g (2 * j))
          rw [hg0, hg1, hdeq]; omega
        rw [ite_eq_right hnotlt_g]
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
        · rw [show i = 2 * j by omega, hg0]
        · rw [show i = 2 * j + 1 by omega, hg1]
    · rw [ite_eq_right (fun h ↦ hiu h.1)]
      dsimp only [g]; rw [ite_eq_right (fun h ↦ hiu h.1)]

/-! ### 4. Type-$B_n$ Polarization Characterization and Collapse Count -/

/-- For any type-$B_n$ pre-collapse polarization `ν'` at dividing index `u` with $B$-collapse `ν`,
we have `u ≤ dividingIdxB ν` and the number of $B$-collapses equals
`footprintBeta ν + (dividingIdxB ν - u)` (`prop:nilp-richardson-footprint`(1), type $B_n$). -/
theorem collapseIdxB_card_eq_footprintBeta_add {n : ℕ} {ν ν' : (2 * n + 1).Partition} {u : ℕ}
    (hpol : ν'.IsPolarizationB u) (hcol : ν'.bCollapse = ν) :
    u ≤ dividingIdxB ν ∧
      (collapseIdxB ν' u).card = footprintBeta ν + (dividingIdxB ν - u) := by
  have hget : ∀ i, (ν.parts.sort (· ≥ ·)).getD i 0 =
      if 2 * u + 1 ≤ i ∧ (ν'.parts.sort (· ≥ ·)).getD (2 * ((i - 1) / 2) + 2) 0 <
          (ν'.parts.sort (· ≥ ·)).getD (2 * ((i - 1) / 2) + 1) 0 then
        if i % 2 = 1 then (ν'.parts.sort (· ≥ ·)).getD i 0 - 1
        else (ν'.parts.sort (· ≥ ·)).getD i 0 + 1
      else (ν'.parts.sort (· ≥ ·)).getD i 0 := fun i ↦ by
    rw [← hcol]; exact bCollapse_of_isPolarizationB_getD hpol i
  have hul : u ≤ dividingIdxB ν := by
    by_contra hgt
    have h1 := dividingIdxB_spec ν
    have h2 := hget (2 * dividingIdxB ν + 1)
    rw [ite_eq_right (by omega)] at h2
    have hodd := hpol.1 (2 * dividingIdxB ν + 1) (by omega)
    omega
  refine ⟨hul, ?_⟩
  set l := dividingIdxB ν
  set L := (ν.parts.sort (· ≥ ·)).length
  have hmem : ∀ j, j ∈ collapseIdxB ν' u ↔
      u ≤ j ∧ j < L ∧ (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 := fun j ↦ by
    rw [mem_collapseIdxB]
    have h1 := hget (2 * j + 1)
    rw [show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
      show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega] at h1
    constructor
    · rintro ⟨huj, hlt⟩
      have hev : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 := hpol.2 (2 * j + 1) (by omega)
      rw [ite_eq_left ⟨by omega, hlt⟩, ite_eq_left (by omega : (2 * j + 1) % 2 = 1)] at h1
      have hodd : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 := by omega
      have hjL : j < L := by
        by_contra hge
        have h0 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = 0 := getD_eq_zero_of_le_fp (by omega)
        omega
      exact ⟨huj, hjL, hodd⟩
    · rintro ⟨huj, _, hodd⟩
      refine ⟨huj, ?_⟩
      have hev : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 := hpol.2 (2 * j + 1) (by omega)
      by_contra hnotlt
      rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h1; omega
  have hcol_eq : collapseIdxB ν' u =
      ((Finset.range L).filter fun j ↦
        l ≤ j ∧ (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1) ∪
      Finset.Ico u l := by
    ext j
    simp only [hmem, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨huj, hjL, hodd⟩
      by_cases hjl : j < l
      · exact Or.inr ⟨huj, hjl⟩
      · exact Or.inl ⟨hjL, by omega, hodd⟩
    · rintro (⟨hjL, hlj, hodd⟩ | ⟨huj, hjl⟩)
      · exact ⟨by omega, hjL, hodd⟩
      · have hodd := dividingIdxB_lt_odd ν hjl
        have hjL : j < L := by
          by_contra hge
          have h0 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 = 0 :=
            getD_eq_zero_of_le_fp (by omega)
          omega
        exact ⟨huj, hjL, hodd⟩
  have hdisj : Disjoint
      ((Finset.range L).filter fun j ↦
        l ≤ j ∧ (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1)
      (Finset.Ico u l) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_range] at hj1
    simp only [Finset.mem_Ico] at hj2
    omega
  rw [hcol_eq, Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
  rfl

/-- **Exact characterization of valid type-$B_n$ polarization dividing indices
(`prop:nilp-richardson-footprint`(1)–(2))**:
for a Richardson type-$B_n$ partition `ν`, there exists a pre-collapse polarization `ν'` at
dividing index `u` with `(ν')_B = ν` if and only if
`dividingIdxB ν - footprintChainLenB ν ≤ u ∧ u ≤ dividingIdxB ν`. -/
theorem exists_polarizationB_at_iff {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsRichardsonTypeB)
    (u : ℕ) :
    (∃ ν' : (2 * n + 1).Partition, ν'.IsPolarizationB u ∧ ν'.bCollapse = ν) ↔
      dividingIdxB ν - footprintChainLenB ν ≤ u ∧ u ≤ dividingIdxB ν := by
  have hf_anti : Antitone (fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0) := getD_sort_anti_fp ν
  have hm'_le : footprintChainLenB ν ≤ dividingIdxB ν := footprintChainLenB_le ν
  have hsp : ν.IsSpecialTypeB := hν.isSpecialTypeB
  obtain ⟨hf0_odd, hf_pair⟩ := specialTypeB_pair_parity hsp
  have hpref_odd : ∀ i < 2 * dividingIdxB ν + 1, (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1 :=
    dividingIdxB_prefix_odd hsp
  constructor
  · rintro ⟨ν', hpol, hcol⟩
    have hul : u ≤ dividingIdxB ν := (collapseIdxB_card_eq_footprintBeta_add hpol hcol).1
    refine ⟨?_, hul⟩
    by_contra hlt
    have hu_lt : u < dividingIdxB ν - footprintChainLenB ν := by omega
    have hm'_lt : footprintChainLenB ν < dividingIdxB ν := by omega
    have hstop : ¬ ((ν.parts.sort (· ≥ ·)).getD
          (2 * (dividingIdxB ν - footprintChainLenB ν) - 1) 0 <
        (ν.parts.sort (· ≥ ·)).getD
          (2 * (dividingIdxB ν - footprintChainLenB ν) - 2) 0) := by
      rcases footprintChainLenB_stop ν with hge | hnot
      · omega
      · exact hnot
    have hf'_anti : Antitone (fun i ↦ (ν'.parts.sort (· ≥ ·)).getD i 0) := getD_sort_anti_fp ν'
    have hget : ∀ i, (ν.parts.sort (· ≥ ·)).getD i 0 =
        if 2 * u + 1 ≤ i ∧ (ν'.parts.sort (· ≥ ·)).getD (2 * ((i - 1) / 2) + 2) 0 <
            (ν'.parts.sort (· ≥ ·)).getD (2 * ((i - 1) / 2) + 1) 0 then
          if i % 2 = 1 then (ν'.parts.sort (· ≥ ·)).getD i 0 - 1
          else (ν'.parts.sort (· ≥ ·)).getD i 0 + 1
        else (ν'.parts.sort (· ≥ ·)).getD i 0 := fun i ↦ by
      rw [← hcol]; exact bCollapse_of_isPolarizationB_getD hpol i
    let j := dividingIdxB ν - footprintChainLenB ν - 1
    have hj_ge : u ≤ j := by omega
    have h2j1 : 2 * j + 1 = 2 * (dividingIdxB ν - footprintChainLenB ν) - 1 := by omega
    have h2j0 : 2 * j = 2 * (dividingIdxB ν - footprintChainLenB ν) - 2 := by omega
    have hodd1 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1 :=
      hpref_odd (2 * j + 1) (by omega)
    have hev1 : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 :=
      hpol.2 (2 * j + 1) (by omega)
    have hcol_j : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
        (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
      have h1 := hget (2 * j + 1)
      rw [show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
        show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega] at h1
      by_contra hnotlt
      rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h1; omega
    have hf1_eq : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 =
        (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 - 1 := by
      have h1 := hget (2 * j + 1)
      rw [show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
        show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
        ite_eq_left ⟨by omega, hcol_j⟩, ite_eq_left (by omega : (2 * j + 1) % 2 = 1)] at h1
      exact h1
    have hf'_le_f0 : (ν'.parts.sort (· ≥ ·)).getD (2 * j) 0 ≤
        (ν.parts.sort (· ≥ ·)).getD (2 * j) 0 := by
      have h0 := hget (2 * j)
      by_cases hju : j = u
      · rw [ite_eq_right (by omega)] at h0; omega
      · have hge0 : 2 * u + 1 ≤ 2 * j := by omega
        have hev0 : (ν'.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 0 := hpol.2 (2 * j) hge0
        have hodd0 : (ν.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 :=
          hpref_odd (2 * j) (by omega)
        have hcol0 : (ν'.parts.sort (· ≥ ·)).getD (2 * ((2 * j - 1) / 2) + 2) 0 <
            (ν'.parts.sort (· ≥ ·)).getD (2 * ((2 * j - 1) / 2) + 1) 0 := by
          by_contra hnotlt
          rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h0; omega
        rw [ite_eq_left ⟨hge0, hcol0⟩, ite_eq_right (by omega : ¬ (2 * j) % 2 = 1)] at h0
        omega
    have hanti01 : (ν'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ≤
        (ν'.parts.sort (· ≥ ·)).getD (2 * j) 0 := hf'_anti (show 2 * j ≤ 2 * j + 1 by omega)
    have : (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - footprintChainLenB ν) - 1) 0 <
        (ν.parts.sort (· ≥ ·)).getD (2 * (dividingIdxB ν - footprintChainLenB ν) - 2) 0 := by
      rw [← h2j1, ← h2j0]; omega
    exact hstop this
  · rintro ⟨hlm, hul⟩
    obtain ⟨hev_mult, l₀, hpref₀, hev_l₀, hpair₀, hgap₀⟩ := isRichardsonTypeB_def ν |>.mp hν
    have hl₀_le_l : l₀ ≤ dividingIdxB ν := by
      by_contra hgt
      have h1 := hpref₀ (2 * dividingIdxB ν + 1) (by omega)
      have h2 := dividingIdxB_spec ν; omega
    let g : ℕ → ℕ := fun i ↦
      if 2 * u + 1 ≤ i ∧ (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1 then
        if i % 2 = 1 then (ν.parts.sort (· ≥ ·)).getD i 0 + 1
        else (ν.parts.sort (· ≥ ·)).getD i 0 - 1
      else (ν.parts.sort (· ≥ ·)).getD i 0
    have hg_anti : Antitone g := by
      apply antitone_nat_of_succ_le
      intro i
      have hle : (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 ≤ (ν.parts.sort (· ≥ ·)).getD i 0 :=
        hf_anti (Nat.le_succ i)
      dsimp only [g]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · rw [ite_eq_right (by omega : ¬ i % 2 = 1), ite_eq_left (by omega : (i + 1) % 2 = 1)]
        let j := i / 2
        have hi_eq : i = 2 * j := by omega
        have hi1_eq : i + 1 = 2 * j + 1 := by omega
        by_cases hc2 : 2 * u + 1 ≤ i + 1 ∧ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 1
        · rw [ite_eq_left hc2]
          by_cases hc1 : 2 * u + 1 ≤ i ∧ (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1
          · rw [ite_eq_left hc1]
            by_cases hjl : j < dividingIdxB ν
            · let t := dividingIdxB ν - 1 - j
              have htm : t < footprintChainLenB ν := by omega
              have hlt := footprintChainLenB_lt_spec ν htm
              rw [show 2 * (dividingIdxB ν - t) - 1 = i + 1 by omega,
                show 2 * (dividingIdxB ν - t) - 2 = i by omega] at hlt
              have h1 := hc1.2; have h2 := hc2.2; omega
            · have hjl₀ : l₀ < j := by
                by_contra hle_l₀
                have hjeq : j = l₀ := by omega
                have h2 := hc2.2
                rw [hi1_eq, hjeq] at h2
                omega
              have hgap : (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 + 2 ≤
                  (ν.parts.sort (· ≥ ·)).getD i 0 := by
                have hg0 := hgap₀ j hjl₀
                  (by rw [← hi_eq]; exact hc1.2)
                  (by rw [← hi1_eq]; exact hc2.2)
                rwa [← hi1_eq, ← hi_eq] at hg0
              omega
          · rw [ite_eq_right hc1]
            by_cases hgei : 2 * u + 1 ≤ i
            · have hevi : (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 0 := by
                by_contra h; exact hc1 ⟨hgei, by omega⟩
              have h2 := hc2.2; omega
            · have hju : j = u := by omega
              have hlt_l : u < dividingIdxB ν := by
                by_contra hge
                have heq : u = dividingIdxB ν := by omega
                have hspec := dividingIdxB_spec ν
                rw [← heq, ← hju, ← hi1_eq] at hspec
                have h2 := hc2.2; omega
              let t := dividingIdxB ν - 1 - u
              have htm : t < footprintChainLenB ν := by omega
              have hlt := footprintChainLenB_lt_spec ν htm
              rw [show 2 * (dividingIdxB ν - t) - 1 = i + 1 by omega,
                show 2 * (dividingIdxB ν - t) - 2 = i by omega] at hlt
              omega
        · rw [ite_eq_right hc2]
          by_cases hc1 : 2 * u + 1 ≤ i ∧ (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1
          · rw [ite_eq_left hc1]
            have hev2 : (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 0 := by
              by_contra h; exact hc2 ⟨by omega, by omega⟩
            have h1 := hc1.2; omega
          · rw [ite_eq_right hc1]; exact hle
      · rw [ite_eq_left hi1, ite_eq_right (by omega : ¬ (i + 1) % 2 = 1)]
        let j := i / 2
        have hp := hf_pair j
        rw [show 2 * j + 1 = i by omega, show 2 * j + 2 = i + 1 by omega] at hp
        by_cases hc1 : 2 * u + 1 ≤ i ∧ (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1
        · have hc2 : 2 * u + 1 ≤ i + 1 ∧ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 1 :=
            ⟨by omega, by omega⟩
          rw [ite_eq_left hc1, ite_eq_left hc2]; omega
        · have hc2 : ¬ (2 * u + 1 ≤ i + 1 ∧ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 % 2 = 1) :=
            fun h ↦ hc1 ⟨by omega, by omega⟩
          rw [ite_eq_right hc1, ite_eq_right hc2]; exact hle
    let M := max (ν.parts.sort (· ≥ ·)).length (2 * u + 1) + 2
    let M' := 2 * (M / 2 + 1) + 1
    have hf_zero : ∀ i ≥ M', (ν.parts.sort (· ≥ ·)).getD i 0 = 0 :=
      fun i hi ↦ getD_eq_zero_of_le_fp (by omega)
    have hg_zero : ∀ i ≥ M', g i = 0 := fun i hi ↦ by
      dsimp only [g]; rw [hf_zero i hi, ite_eq_right (by omega)]
    have hg_pair_sum : ∀ j, g (2 * j + 1) + g (2 * j + 2) =
        (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 + (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 :=
      fun j ↦ by
      dsimp only [g]
      have hp := hf_pair j
      rw [ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
      by_cases hc : 2 * u + 1 ≤ 2 * j + 1 ∧ (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1
      · have hc2 : 2 * u + 1 ≤ 2 * j + 2 ∧ (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 1 :=
          ⟨by omega, by omega⟩
        have h2 := hc2.2
        rw [ite_eq_left hc, ite_eq_left hc2]; omega
      · have hc2 : ¬ (2 * u + 1 ≤ 2 * j + 2 ∧
            (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 1) :=
          fun h ↦ hc ⟨by omega, by omega⟩
        rw [ite_eq_right hc, ite_eq_right hc2]
    have hg_sum : (∑ i ∈ Finset.range M', g i) = 2 * n + 1 := by
      have hrec : ∀ r, (∑ i ∈ Finset.range (2 * r + 1), g i) =
          ∑ i ∈ Finset.range (2 * r + 1), (ν.parts.sort (· ≥ ·)).getD i 0 := by
        intro r; induction r with
        | zero => simp [g]
        | succ r ih =>
          have h1 : 2 * (r + 1) + 1 = (2 * r + 2) + 1 := by omega
          have h2 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
          rw [h1, Finset.sum_range_succ (f := g),
            Finset.sum_range_succ (f := fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0),
            h2, Finset.sum_range_succ (f := g),
            Finset.sum_range_succ (f := fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0), ih]
          have hp := hg_pair_sum r; rw [h2] at hp; omega
      rw [hrec (M / 2 + 1), ← list_sum_eq_finset_sum_getD_fp (ν.parts.sort (· ≥ ·)) (by omega),
        sum_sort_eq_fp ν]
    let ν' : (2 * n + 1).Partition :=
      ofList ((List.ofFn fun k : Fin M' ↦ g k).filter (0 < ·)) (by
        have h1 : ((List.ofFn fun k : Fin M' ↦ g k).filter (0 < ·)).sum =
            (List.ofFn fun k : Fin M' ↦ g k).sum := by
          induction (List.ofFn fun k : Fin M' ↦ g k) with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.filter_cons, List.sum_cons]
            by_cases ha : 0 < a
            · simp [ha, ih]
            · have ha0 : a = 0 := by omega
              simp [ha0, ih]
        rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hg_sum])
    have hν'_getD : ∀ i, (ν'.parts.sort (· ≥ ·)).getD i 0 = g i :=
      ofList_ofFn_getD_fp hg_anti hg_zero hg_sum
    have hpol : ν'.IsPolarizationB u := by
      rw [isPolarizationB_def]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hν'_getD i]; dsimp only [g]
        rw [ite_eq_right (by omega)]
        exact hpref_odd i (by omega)
      · rw [hν'_getD i]; dsimp only [g]
        by_cases hodd : (ν.parts.sort (· ≥ ·)).getD i 0 % 2 = 1
        · rw [ite_eq_left ⟨hi, hodd⟩]; split_ifs <;> omega
        · rw [ite_eq_right (fun h ↦ hodd h.2)]; omega
    refine ⟨ν', hpol, ?_⟩
    apply eq_of_getD_eq_fp
    intro i
    rw [bCollapse_of_isPolarizationB_getD hpol i]
    simp only [hν'_getD]
    by_cases hiu : 2 * u + 1 ≤ i
    · let j := (i - 1) / 2
      have h2j1 : 2 * u + 1 ≤ 2 * j + 1 := by omega
      have h2j2 : 2 * u + 1 ≤ 2 * j + 2 := by omega
      have hp := hf_pair j
      by_cases hodd : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 1
      · have hodd2 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 1 := by omega
        have hg1 : g (2 * j + 1) = (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 + 1 := by
          dsimp only [g]
          rw [ite_eq_left ⟨h2j1, hodd⟩, ite_eq_left (by omega : (2 * j + 1) % 2 = 1)]
        have hg2 : g (2 * j + 2) = (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 - 1 := by
          dsimp only [g]
          rw [ite_eq_left ⟨h2j2, hodd2⟩, ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
        have hle_j : (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ≤
            (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 :=
          hf_anti (show 2 * j + 1 ≤ 2 * j + 2 by omega)
        have hlt_g : g (2 * j + 2) < g (2 * j + 1) := by omega
        rw [ite_eq_left ⟨hiu, hlt_g⟩]
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
        · have hi_eq : i = 2 * j + 2 := by omega
          rw [ite_eq_right (by omega : ¬ i % 2 = 1), hi_eq, hg2]; omega
        · have hi_eq : i = 2 * j + 1 := by omega
          rw [ite_eq_left hi1, hi_eq, hg1]; omega
      · have hev1 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 := by omega
        have hev2 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 = 0 := by omega
        obtain ⟨l₁, ν₀', hpol₀, hcol₀⟩ := exists_polarizationB_of_isRichardsonTypeB hν
        have hfeq : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 =
            (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 := by
          have h1 := bCollapse_of_isPolarizationB_getD hpol₀ (2 * j + 1)
          have h2 := bCollapse_of_isPolarizationB_getD hpol₀ (2 * j + 2)
          rw [hcol₀] at h1 h2
          rw [show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
            show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega] at h1
          rw [show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
            show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega] at h2
          have hge1 : 2 * l₁ + 1 ≤ 2 * j + 1 := by
            by_contra hlt
            have := hpol₀.1 (2 * j + 1) (by omega)
            rw [ite_eq_right (by omega)] at h1; omega
          have hev0 : (ν₀'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 = 0 :=
            hpol₀.2 (2 * j + 1) hge1
          have hnotlt : ¬ (ν₀'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 <
              (ν₀'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
            intro hlt
            rw [ite_eq_left ⟨hge1, hlt⟩, ite_eq_left (by omega : (2 * j + 1) % 2 = 1)] at h1; omega
          have hle0 : (ν₀'.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ≤
              (ν₀'.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 :=
            getD_sort_anti_fp ν₀' (show 2 * j + 1 ≤ 2 * j + 2 by omega)
          rw [ite_eq_right (fun h ↦ hnotlt h.2)] at h1 h2; omega
        have hg1 : g (2 * j + 1) = (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
          dsimp only [g]; rw [ite_eq_right (by omega)]
        have hg2 : g (2 * j + 2) = (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 := by
          dsimp only [g]; rw [ite_eq_right (by omega)]
        have hnotlt_g : ¬ (2 * u + 1 ≤ i ∧
            g (2 * ((i - 1) / 2) + 2) < g (2 * ((i - 1) / 2) + 1)) := by
          change ¬ (2 * u + 1 ≤ i ∧ g (2 * j + 2) < g (2 * j + 1))
          rw [hg1, hg2, hfeq]; omega
        rw [ite_eq_right hnotlt_g]
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
        · rw [show i = 2 * j + 2 by omega, hg2]
        · rw [show i = 2 * j + 1 by omega, hg1]
    · rw [ite_eq_right (fun h ↦ hiu h.1)]
      dsimp only [g]; rw [ite_eq_right (fun h ↦ hiu h.1)]

/-! ### 5. Chain-Length Equality, Quotient-Rank Sum, and Footprint Theorem -/

/-- The dual polarization of a type-$B_n$ polarization `ν'` is the inverse of `dualPolarizationC`:
given `ν'.IsPolarizationB u`, subtracting `1` at index `2 * u` gives a type-$C_n$ polarization
`μ'` with `dualPolarizationC μ' u = ν'`. -/
private lemma exists_preimage_dualPolarizationC {n : ℕ} {ν' : (2 * n + 1).Partition} {u : ℕ}
    (hpol : ν'.IsPolarizationB u) :
    ∃ μ' : (2 * n).Partition, μ'.IsPolarizationC u ∧ dualPolarizationC μ' u = ν' := by
  have hf_anti : Antitone (fun i ↦ (ν'.parts.sort (· ≥ ·)).getD i 0) := getD_sort_anti_fp ν'
  let g : ℕ → ℕ := fun i ↦
    if i = 2 * u then (ν'.parts.sort (· ≥ ·)).getD (2 * u) 0 - 1
    else (ν'.parts.sort (· ≥ ·)).getD i 0
  have hf2u_odd : (ν'.parts.sort (· ≥ ·)).getD (2 * u) 0 % 2 = 1 := hpol.1 (2 * u) (by omega)
  have hf2u1_ev : (ν'.parts.sort (· ≥ ·)).getD (2 * u + 1) 0 % 2 = 0 :=
    hpol.2 (2 * u + 1) (by omega)
  have hg_anti : Antitone g := by
    apply antitone_nat_of_succ_le
    intro i
    have hle : (ν'.parts.sort (· ≥ ·)).getD (i + 1) 0 ≤ (ν'.parts.sort (· ≥ ·)).getD i 0 :=
      hf_anti (Nat.le_succ i)
    dsimp only [g]
    by_cases h1 : i + 1 = 2 * u
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
      have hle' : (ν'.parts.sort (· ≥ ·)).getD (2 * u) 0 ≤ (ν'.parts.sort (· ≥ ·)).getD i 0 := by
        rwa [← h1]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : i = 2 * u
      · rw [ite_eq_left h2]
        have hle' : (ν'.parts.sort (· ≥ ·)).getD (2 * u + 1) 0 ≤
            (ν'.parts.sort (· ≥ ·)).getD (2 * u) 0 :=
          hf_anti (show 2 * u ≤ 2 * u + 1 by omega)
        rw [show i + 1 = 2 * u + 1 by omega]; omega
      · rw [ite_eq_right h2]; exact hle
  let M := max (ν'.parts.sort (· ≥ ·)).length (2 * u + 1) + 1
  have hf_zero : ∀ i ≥ M, (ν'.parts.sort (· ≥ ·)).getD i 0 = 0 :=
    fun i hi ↦ getD_eq_zero_of_le_fp (by omega)
  have hg_zero : ∀ i ≥ M, g i = 0 := fun i hi ↦ by
    dsimp only [g]; rw [ite_eq_right (by omega), hf_zero i hi]
  have hg_sum : (∑ i ∈ Finset.range M, g i) = 2 * n := by
    have hmem : 2 * u ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have h1 := Finset.add_sum_erase (Finset.range M) g hmem
    have h2 := Finset.add_sum_erase (Finset.range M) (fun i ↦ (ν'.parts.sort (· ≥ ·)).getD i 0) hmem
    have her : (∑ i ∈ (Finset.range M).erase (2 * u), g i) =
        ∑ i ∈ (Finset.range M).erase (2 * u), (ν'.parts.sort (· ≥ ·)).getD i 0 := by
      apply Finset.sum_congr rfl; intro i hi
      dsimp only [g]; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
    have hsumf : (∑ i ∈ Finset.range M, (ν'.parts.sort (· ≥ ·)).getD i 0) = 2 * n + 1 := by
      rw [← list_sum_eq_finset_sum_getD_fp (ν'.parts.sort (· ≥ ·)) (by omega), sum_sort_eq_fp ν']
    have hg2u : g (2 * u) = (ν'.parts.sort (· ≥ ·)).getD (2 * u) 0 - 1 := by
      dsimp only [g]; rw [ite_eq_left rfl]
    omega
  let μ' : (2 * n).Partition :=
    ofList ((List.ofFn fun k : Fin M ↦ g k).filter (0 < ·)) (by
      have h1 : ((List.ofFn fun k : Fin M ↦ g k).filter (0 < ·)).sum =
          (List.ofFn fun k : Fin M ↦ g k).sum := by
        induction (List.ofFn fun k : Fin M ↦ g k) with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.filter_cons, List.sum_cons]
          by_cases ha : 0 < a
          · simp [ha, ih]
          · have ha0 : a = 0 := by omega
            simp [ha0, ih]
      rw [h1, List.sum_ofFn, Fin.sum_univ_eq_sum_range, hg_sum])
  have hμ'_getD : ∀ i, (μ'.parts.sort (· ≥ ·)).getD i 0 = g i :=
    ofList_ofFn_getD_fp hg_anti hg_zero hg_sum
  have hpolC : μ'.IsPolarizationC u := by
    rw [isPolarizationC_def]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hμ'_getD i]; dsimp only [g]; rw [ite_eq_right (by omega)]; exact hpol.1 i (by omega)
    · rw [hμ'_getD i]; dsimp only [g]
      by_cases hiu : i = 2 * u
      · rw [ite_eq_left hiu]; omega
      · rw [ite_eq_right hiu]; exact hpol.2 i (by omega)
  refine ⟨μ', hpolC, ?_⟩
  apply eq_of_getD_eq_fp
  intro i
  rw [dualPolarizationC_getD hpolC i]
  by_cases hi : i = 2 * u
  · rw [ite_eq_left hi, hμ'_getD (2 * u), hi]
    dsimp only [g]; rw [ite_eq_left rfl]; omega
  · rw [ite_eq_right hi, hμ'_getD i]
    dsimp only [g]; rw [ite_eq_right hi]

/-- **Equality of Hirai $R$-equivalence chain lengths (`prop:nilp-richardson-footprint`(2))**:
for every Richardson type-$C_n$ partition `μ` with Springer dual `ν = μ.springerDual`,
`dividingIdxC μ = dividingIdxB ν - footprintChainLenB ν`,
`dividingIdxC μ + footprintChainLenC μ = dividingIdxB ν`, and
`footprintChainLenC μ = footprintChainLenB ν`. -/
theorem footprintChainLenC_eq_footprintChainLenB {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRichardsonTypeC) :
    dividingIdxC μ = dividingIdxB μ.springerDual - footprintChainLenB μ.springerDual ∧
      dividingIdxC μ + footprintChainLenC μ = dividingIdxB μ.springerDual ∧
      footprintChainLenC μ = footprintChainLenB μ.springerDual := by
  have hν : μ.springerDual.IsRichardsonTypeB := springerDual_isRichardsonTypeB hμ
  -- `u` admits a type-C polarization of `μ` iff it admits a type-B polarization of `S(μ)`.
  have hiff : ∀ u, (dividingIdxC μ ≤ u ∧ u ≤ dividingIdxC μ + footprintChainLenC μ) ↔
      (dividingIdxB μ.springerDual - footprintChainLenB μ.springerDual ≤ u ∧
        u ≤ dividingIdxB μ.springerDual) := fun u ↦ by
    rw [← exists_polarizationC_at_iff hμ u, ← exists_polarizationB_at_iff hν u]
    constructor
    · rintro ⟨μ', hpol, hcol⟩
      refine ⟨dualPolarizationC μ' u, isPolarizationB_dualPolarizationC hpol, ?_⟩
      rw [← springerDual_cCollapse_of_isPolarizationC hpol, hcol]
    · rintro ⟨ν', hpolB, hcolB⟩
      obtain ⟨μ', hpolC, hdual⟩ := exists_preimage_dualPolarizationC hpolB
      refine ⟨μ', hpolC, ?_⟩
      have hS := springerDual_cCollapse_of_isPolarizationC hpolC
      rw [hdual, hcolB] at hS
      have hsp1 : (μ'.cCollapse (even_two_mul n)).IsSpecialTypeC :=
        (isRichardsonTypeC_cCollapse_of_isPolarizationC hpolC).isSpecialTypeC
      have hsp2 : μ.IsSpecialTypeC := hμ.isSpecialTypeC
      have hinv := congrArg springerDualInv hS
      rwa [springerDual_leftInverse hsp1, springerDual_leftInverse hsp2] at hinv
  have h1 := (hiff (dividingIdxC μ)).mp ⟨le_rfl, Nat.le_add_right _ _⟩
  have h2 := (hiff (dividingIdxC μ + footprintChainLenC μ)).mp ⟨Nat.le_add_right _ _, le_rfl⟩
  have h3 := (hiff (dividingIdxB μ.springerDual - footprintChainLenB μ.springerDual)).mpr
    ⟨le_rfl, Nat.sub_le _ _⟩
  have h4 := (hiff (dividingIdxB μ.springerDual)).mpr ⟨Nat.sub_le _ _, le_rfl⟩
  have hm'_le := footprintChainLenB_le μ.springerDual
  omega

/-- **Quotient-rank footprint sum (`prop:nilp-richardson-footprint`(3))**:
for every Richardson type-$C_n$ partition `μ`,
`q_C(μ) = q_B(S(μ)) = α(μ) + β(S(μ)) + m(μ)`. -/
theorem lusztigQuotientRankC_eq_footprint_sum {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRichardsonTypeC) :
    μ.lusztigQuotientRankC =
      footprintAlpha μ + footprintBeta μ.springerDual + footprintChainLenC μ := by
  obtain ⟨μ', hpol, hcol⟩ := (exists_polarizationC_at_iff hμ (dividingIdxC μ)).mpr
    ⟨le_rfl, Nat.le_add_right _ _⟩
  have hsplit := lusztigQuotientRankC_cCollapse_eq_add_collapseIdx hpol
  rw [hcol] at hsplit
  have hcC := (collapseIdxC_card_eq_footprintAlpha_add hpol hcol).2
  have hpolB := isPolarizationB_dualPolarizationC hpol
  have hcolB : (dualPolarizationC μ' (dividingIdxC μ)).bCollapse = μ.springerDual := by
    rw [← springerDual_cCollapse_of_isPolarizationC hpol, hcol]
  have hcB := (collapseIdxB_card_eq_footprintBeta_add hpolB hcolB).2
  have hchain := footprintChainLenC_eq_footprintChainLenB hμ
  omega

/-- **Richardson polarization footprint theorem (`prop:nilp-richardson-footprint`(3))**:
for every Richardson type-$C_n$ partition `μ`, the set of degree pairs
`(2^{|I_1(μ')|}, 2^{|I_0({}^L μ')|})` as `(u, μ')` ranges over all polarizations of `μ` equals the
contiguous geometric progression
`{(2^{α + j}, 2^{β + m - j}) | 0 ≤ j ≤ m}` (with `α = footprintAlpha μ`,
`β = footprintBeta μ.springerDual`, `m = footprintChainLenC μ`). -/
theorem richardson_footprint_degree_pairs {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRichardsonTypeC) (p : ℕ × ℕ) :
    (∃ (u : ℕ) (μ' : (2 * n).Partition),
        μ'.IsPolarizationC u ∧ μ'.cCollapse (even_two_mul n) = μ ∧
        p = (2 ^ (collapseIdxC μ' u).card,
          2 ^ (collapseIdxB (dualPolarizationC μ' u) u).card)) ↔
      ∃ j ≤ footprintChainLenC μ,
        p = (2 ^ (footprintAlpha μ + j),
          2 ^ (footprintBeta μ.springerDual + (footprintChainLenC μ - j))) := by
  have hchain := footprintChainLenC_eq_footprintChainLenB hμ
  constructor
  · rintro ⟨u, μ', hpol, hcol, rfl⟩
    have hrange := (exists_polarizationC_at_iff hμ u).mp ⟨μ', hpol, hcol⟩
    have hcC := (collapseIdxC_card_eq_footprintAlpha_add hpol hcol).2
    have hpolB := isPolarizationB_dualPolarizationC hpol
    have hcolB : (dualPolarizationC μ' u).bCollapse = μ.springerDual := by
      rw [← springerDual_cCollapse_of_isPolarizationC hpol, hcol]
    have hcB := (collapseIdxB_card_eq_footprintBeta_add hpolB hcolB).2
    refine ⟨u - dividingIdxC μ, by omega, ?_⟩
    rw [hcC, hcB, show dividingIdxB μ.springerDual - u =
      footprintChainLenC μ - (u - dividingIdxC μ) by omega]
  · rintro ⟨j, hj, rfl⟩
    set u := dividingIdxC μ + j
    obtain ⟨μ', hpol, hcol⟩ := (exists_polarizationC_at_iff hμ u).mpr ⟨by omega, by omega⟩
    have hcC := (collapseIdxC_card_eq_footprintAlpha_add hpol hcol).2
    have hpolB := isPolarizationB_dualPolarizationC hpol
    have hcolB : (dualPolarizationC μ' u).bCollapse = μ.springerDual := by
      rw [← springerDual_cCollapse_of_isPolarizationC hpol, hcol]
    have hcB := (collapseIdxB_card_eq_footprintBeta_add hpolB hcolB).2
    refine ⟨u, μ', hpol, hcol, ?_⟩
    rw [hcC, hcB, show u - dividingIdxC μ = j by omega,
      show dividingIdxB μ.springerDual - u = footprintChainLenC μ - j by omega]

end Nat.Partition
