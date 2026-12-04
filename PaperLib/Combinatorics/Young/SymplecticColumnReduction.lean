/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SymplecticRemoval

/-!
# Watanabe's Reduction Map, Symplectic Characterization, and Injectivity

This module defines Watanabe's reduction map (`Young.redCol`, `TauCeti.BoundedSSYT.red`,
`TauCeti.BoundedSSYT.redSigma`) on single-column tableaux over `{1, …, 2n}`, proves that the
reduced column satisfies King's symplectic condition, characterizes fixed points and empty
reductions, bounds the reduced height by `min l (2 * n - l)` with even height drop, and
establishes injectivity of the reduction map. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Young.redCol`: Watanabe's reduction map on a column list `a`, retaining all entries not in
  `Young.remCol a`.
* `TauCeti.BoundedSSYT.red`: the reduced King symplectic tableau associated with a single-column
  bounded semistandard Young tableau `T`.
* `TauCeti.BoundedSSYT.redSigma`: the bundled reduction map into the disjoint union of symplectic
  single-column tableaux of height `t ≤ min l (2 * n - l)` with `Even (l - t)`.

## Main results

* `Young.length_redCol`, `Young.isStrictBoundedColumn_redCol`: length formula and preservation of
  strict bounded columns under `Young.redCol`.
* `Young.redCol_range'_one_even`, `Young.redCol_range'_one_odd`, `Young.redCol_eq_nil_iff`,
  `TauCeti.BoundedSSYT.red_colList_eq_nil_iff`: evaluation on initial intervals and empty-reduction
  characterization.
* `Young.isSymplecticCol_redCol`, `Young.redCol_eq_self_iff_isSymplecticCol`,
  `TauCeti.BoundedSSYT.red_colList_eq_iff`: symplecticness of reduced columns and fixed-point
  characterization.
* `Young.length_redCol_le_min`, `Young.even_sub_length_redCol`: reduced-height upper bound and
  parity of height drop.
* `Young.redCol_injOn`, `Young.redSigma_injective`: injectivity of the reduction map at fixed
  original column height.

## References

* H. Watanabe, *Crystal bases of modified quantum affine algebras of type $C_n$*, J. Comb. Algebra
  (2025), doi:10.4171/JCA/113, Sections 2.5 and 4.3.
* S. Naito, T. Suzuki, and H. Watanabe, *Semi-infinite Lakshmibai–Seshadri paths and symplectic
  tableaux*, J. Algebra 691 (2026), 32–87.
* C. De Concini, *Symplectic standard tableaux*, Adv. Math. 34 (1979), no. 1, 1–27,
  doi:10.1016/0001-8708(79)90061-6.
* A. Nakayashiki and Y. Yamada, *Kostka polynomials and energy functions in solvable lattice
  models*, Selecta Math. 3 (1997), no. 4, 547–599, doi:10.1007/s000290050020.
* W. Fulton, *Young Tableaux*, Cambridge University Press, Cambridge (1997),
  doi:10.1017/cbo9780511626241.
* S. Ariki, *Representations of Quantum Algebras and Combinatorics of Young Tableaux*, American
  Mathematical Society, Providence, RI (2002), doi:10.1090/ulect/026.

## Tags

Young tableaux, symplectic tableaux, King tableaux, column reduction, Watanabe reduction
-/

public section

namespace Young

/-! ### 0. List helpers -/

private theorem take_succ_eq_append {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem range'_one_add (n m : ℕ) :
    List.range' 1 (n + m) = List.range' 1 n ++ List.range' (1 + n) m := by
  rw [← List.range'_append, Nat.one_mul]

private theorem filter_not_le_eq_filter_lt (x : ℕ) (l : List ℕ) :
    l.filter (fun y ↦ !decide (y ≤ x)) = l.filter (fun y ↦ decide (x < y)) :=
  List.filter_congr fun _ _ ↦ by simp only [← decide_not, Nat.not_le]

/-! ### 1. Reduction map on column lists -/

/-- **Watanabe's reduction map** `redCol a` on a column list `a`, retaining all entries of `a`
not belonging to `remCol a`. -/
@[expose] def redCol (a : List ℕ) : List ℕ :=
  a.filter fun x ↦ decide (x ∉ remCol a)

/-- Definitional formula for `Young.redCol`. -/
theorem redCol_def (a : List ℕ) : redCol a = a.filter fun x ↦ decide (x ∉ remCol a) := rfl

/-- Evaluation of `Young.redCol` on the empty list. -/
@[simp]
theorem redCol_nil : redCol [] = [] := rfl

/-- `redCol a` is a sublist of `a`. -/
theorem redCol_sublist (a : List ℕ) : (redCol a).Sublist a := List.filter_sublist

/-- Membership in `redCol a` characterizes elements of `a` not in `remCol a`. -/
@[simp, grind =]
theorem mem_redCol_iff {a : List ℕ} {x : ℕ} : x ∈ redCol a ↔ x ∈ a ∧ x ∉ remCol a := by
  simp [redCol_def]

private theorem filter_mem_eq_of_sublist {s a : List ℕ} (hsub : s.Sublist a) (ha : a.Nodup) :
    a.filter (fun x ↦ decide (x ∈ s)) = s := by
  induction hsub with
  | slnil => simp
  | @cons s a x hsub ih =>
    have hx_not : x ∉ a := (List.nodup_cons.mp ha).1
    have ha' : a.Nodup := (List.nodup_cons.mp ha).2
    have hx_not_s : x ∉ s := fun hx ↦ hx_not (hsub.subset hx)
    simp [hx_not_s, ih ha']
  | @cons_cons s a x hsub ih =>
    have hx_not : x ∉ a := (List.nodup_cons.mp ha).1
    have ha' : a.Nodup := (List.nodup_cons.mp ha).2
    have hcongr : a.filter (fun y ↦ decide (y ∈ x :: s)) = a.filter (fun y ↦ decide (y ∈ s)) := by
      refine List.filter_congr fun y hy ↦ ?_
      have hne : y ≠ x := fun heq ↦ hx_not (heq ▸ hy)
      simp [hne]
    rw [List.filter_cons_of_pos (by simp), hcongr, ih ha']

/-- For a duplicate-free column `a`, `(redCol a).length = a.length - (remCol a).length`. -/
theorem length_redCol {a : List ℕ} (ha : a.Nodup) :
    (redCol a).length = a.length - (remCol a).length := by
  have hfilt : a.filter (fun x ↦ decide (x ∈ remCol a)) = remCol a :=
    filter_mem_eq_of_sublist (remCol_sublist a) ha
  have hsum := List.length_eq_length_filter_add (l := a) (fun x ↦ decide (x ∈ remCol a))
  have hred_eq : redCol a = a.filter (fun x ↦ !decide (x ∈ remCol a)) := by
    rw [redCol_def]
    exact List.filter_congr fun _ _ ↦ by simp
  rw [hfilt, ← hred_eq] at hsum
  omega

/-- Reduction preserves the strict bounded column property `IsStrictBoundedColumn`. -/
theorem isStrictBoundedColumn_redCol {n l : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n l a) :
    IsStrictBoundedColumn n (redCol a).length (redCol a) :=
  ha.sublist (redCol_sublist a)

/-! ### 2. Initial intervals and empty-reduction characterization -/

/-- For even `l`, `redCol (List.range' 1 l) = []`. -/
theorem redCol_range'_one_even {l : ℕ} (hl : Even l) : redCol (List.range' 1 l) = [] := by
  rw [redCol_def, remCol_range'_one_even hl, List.filter_eq_nil_iff]
  intro x hx; simp [hx]

/-- For odd `l`, `redCol (List.range' 1 l) = [l]`. -/
theorem redCol_range'_one_odd {l : ℕ} (hl : ¬ Even l) : redCol (List.range' 1 l) = [l] := by
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact absurd Even.zero hl
    · exact hpos
  have heq : List.range' 1 l = List.range' 1 (l - 1) ++ [l] := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, range'_one_add]
    simp [List.range', show 1 + (l - 1) = l by omega]
  rw [redCol_def, remCol_range'_one_odd hl, heq, List.filter_append]
  have h1 : (List.range' 1 (l - 1)).filter (fun x ↦ decide (x ∉ List.range' 1 (l - 1))) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hx]
  rw [h1, List.nil_append, List.filter_cons_of_pos (by simp; omega), List.filter_nil]

/-- `redCol a = []` if and only if `a` has even length and `a = List.range' 1 a.length`. -/
theorem redCol_eq_nil_iff {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    redCol a = [] ↔ Even a.length ∧ a = List.range' 1 a.length := by
  rw [← remCol_eq_self_iff ha hpos]
  constructor
  · intro hnil
    have hlen : (redCol a).length = 0 := by simp [hnil]
    rw [length_redCol ha.nodup] at hlen
    have hle : a.length ≤ (remCol a).length := by omega
    exact (remCol_sublist a).eq_of_length (le_antisymm (length_remCol_le a) hle)
  · intro heq
    rw [redCol_def, heq, List.filter_eq_nil_iff]; intro x hx; simp [hx]

/-! ### 3. Symplecticness, length bounds, and injectivity -/

private theorem index_add_rem_count_of_mem_redCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    {k : ℕ} (hk : k < (redCol a).length) :
    ∃ (i : ℕ) (hi : i < a.length),
      a[i] = (redCol a)[k] ∧
      i = k + ((a.take i).filter (fun y ↦ decide (y ∈ remCol a))).length := by
  set p : ℕ → Bool := fun y ↦ decide (y ∉ remCol a)
  have hmem_red : (redCol a)[k] ∈ redCol a := List.getElem_mem hk
  have hmem_a : (redCol a)[k] ∈ a := (mem_redCol_iff.mp hmem_red).1
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem hmem_a
  refine ⟨i, hi, hai, ?_⟩
  have ha_split : a = a.take i ++ a[i] :: a.drop (i + 1) := by
    have h1 := (List.take_append_drop i a).symm
    have h2 : a.drop i = a[i] :: a.drop (i + 1) := List.drop_eq_getElem_cons hi
    rwa [h2] at h1
  have hred_split :
      redCol a = (a.take i).filter p ++ (a[i] :: (a.drop (i + 1)).filter p) := by
    have hp_i : p a[i] = true := by simp [p, hai, (mem_redCol_iff.mp hmem_red).2]
    rw [redCol_def]
    conv_lhs => arg 2; rw [ha_split]
    rw [List.filter_append]
    change (a.take i).filter p ++ (a[i] :: a.drop (i + 1)).filter p =
      (a.take i).filter p ++ (a[i] :: (a.drop (i + 1)).filter p)
    rw [List.filter_cons_of_pos hp_i]
  have hlen_lt : ((a.take i).filter p).length < (redCol a).length := by
    rw [hred_split]; simp
  have hget : (redCol a)[((a.take i).filter p).length]'hlen_lt = a[i] := by
    have h1 : (redCol a)[((a.take i).filter p).length]'hlen_lt =
        ((a.take i).filter p ++ (a[i] :: (a.drop (i + 1)).filter p))[
          ((a.take i).filter p).length]'(by simp [← hred_split, hlen_lt]) := by
      simp [hred_split]
    rw [h1, List.getElem_append_right le_rfl]; simp
  have hnodup_red : (redCol a).Nodup := ha.nodup.sublist (redCol_sublist a)
  have hk_eq : k = ((a.take i).filter p).length :=
    (List.Nodup.getElem_inj_iff hnodup_red).mp (hai.symm.trans hget.symm)
  have hsum := List.length_eq_length_filter_add (l := a.take i) p
  have hnotp : (a.take i).filter (fun y ↦ !p y) =
      (a.take i).filter (fun y ↦ decide (y ∈ remCol a)) :=
    List.filter_congr fun _ _ ↦ by simp [p]
  have hlen_take : (a.take i).length = i := List.length_take_of_le hi.le
  rw [← hk_eq, hnotp, hlen_take] at hsum
  exact hsum

private theorem length_remCol_take_le_filter {a : List ℕ} {i : ℕ} (hi : i ≤ a.length) :
    (remCol (a.take i)).length ≤ ((a.take i).filter (fun y ↦ decide (y ∈ remCol a))).length := by
  have hsub2 : ((remCol (a.take i)).filter (fun y ↦ decide (y ∈ remCol a))).Sublist
      ((a.take i).filter (fun y ↦ decide (y ∈ remCol a))) :=
    (remCol_sublist (a.take i)).filter _
  have heq : (remCol (a.take i)).filter (fun y ↦ decide (y ∈ remCol a)) = remCol (a.take i) := by
    rw [List.filter_eq_self]; intro y hy; simp [(remCol_take_sublist a hi).subset hy]
  rw [heq] at hsub2; exact hsub2.length_le

/-- The reduction `redCol a` of any strictly increasing positive column `a` satisfies the King
symplectic column condition. -/
theorem isSymplecticCol_redCol {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    IsSymplecticCol (redCol a) := by
  rw [isSymplecticCol_iff]
  intro k hk
  obtain ⟨i, hi, hai, hi_eq⟩ := index_add_rem_count_of_mem_redCol ha hk
  set m := ((a.take i).filter (fun y ↦ decide (y ∈ remCol a))).length
  have hm_le : (remCol (a.take i)).length ≤ m := length_remCol_take_le_filter hi.le
  rw [← hai]
  by_cases heven : Even a[i]
  · have hnot_mem : a[i] ∉ remCol (a.take (i + 1)) := by
      intro hmem
      have hmem_a : a[i] ∈ remCol a := (remCol_take_sublist a hi).subset hmem
      have hmem_red : a[i] ∈ redCol a := hai ▸ List.getElem_mem hk
      exact (mem_redCol_iff.mp hmem_red).2 hmem_a
    have htake_eq : remCol (a.take (i + 1)) = remCol (a.take i) := by
      rw [take_succ_eq_append hi] at hnot_mem ⊢
      exact remCol_append_singleton_of_not_mem hnot_mem
    have hbound := two_mul_le_add_length_remCol_take_succ_of_even ha hpos hi heven
    rw [htake_eq] at hbound; omega
  · have hbound := two_mul_le_add_length_remCol_take_of_odd ha hpos hi heven
    omega

private theorem remCol_eq_nil_of_isSymplecticCol {a : List ℕ} (ha : IsSymplecticCol a) :
    remCol a = [] := by
  induction hn : a.length using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rcases List.eq_nil_or_concat a with rfl | ⟨pref, y, rfl⟩
    · simp
    · rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, x, rfl⟩
      · simp
      · rw [List.concat_eq_append] at ha hn ⊢
        rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at ha hn ⊢
        have hy_idx : pref₀.length + 1 < (pref₀ ++ [x, y]).length := by simp
        have hsym := (isSymplecticCol_iff.mp ha) (pref₀.length + 1) hy_idx
        have hy_get : (pref₀ ++ [x, y])[pref₀.length + 1]'hy_idx = y := by
          simp [List.getElem_append_right]
        rw [hy_get] at hsym
        have hnot_cond : ¬ (Even y ∧ x + 1 = y ∧
            y < 2 * (pref₀.length + 2) - (remCol pref₀).length - 1) := by
          rintro ⟨_, _, hlt⟩; omega
        rw [remCol_append_pair, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_cond)]
        have hsub : (pref₀ ++ [x]).Sublist (pref₀ ++ [x, y]) :=
          List.Sublist.append_left (by simp) pref₀
        exact ih (pref₀ ++ [x]).length (by simp [← hn]) (ha.sublist hsub) rfl

/-- `redCol a = a` if and only if `a` satisfies the King symplectic column condition. -/
theorem redCol_eq_self_iff_isSymplecticCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) : redCol a = a ↔ IsSymplecticCol a := by
  constructor
  · intro heq; rw [← heq]; exact isSymplecticCol_redCol ha hpos
  · intro hsym; rw [redCol_def, remCol_eq_nil_of_isSymplecticCol hsym]; simp

/-- For a strict bounded column `a` of length `l` in `{1, …, 2n}`,
`(redCol a).length ≤ min l (2 * n - l)`. -/
theorem length_redCol_le_min {n l : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n l a) :
    (redCol a).length ≤ min l (2 * n - l) := by
  rw [isStrictBoundedColumn_iff] at ha
  rcases ha with ⟨hlen, hpair, hbnd⟩
  have hle_l : (redCol a).length ≤ l := by
    simpa [hlen] using (redCol_sublist a).length_le
  refine le_min hle_l ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero hlen
    simp [ha_nil]
  · have hpos : ∀ x ∈ a, 1 ≤ x := fun x hx ↦ (hbnd x hx).1
    have hi : l - 1 < a.length := by omega
    have hlast_le : a[l - 1] ≤ 2 * n := (hbnd a[l - 1] (List.getElem_mem hi)).2
    have hrem_le_l : (remCol a).length ≤ l := by
      simpa [hlen] using length_remCol_le a
    have hred_len : (redCol a).length = l - (remCol a).length := by
      rw [length_redCol hpair.nodup, hlen]
    have h2l : 2 * l ≤ 2 * n + (remCol a).length := by
      by_cases heven : Even a[l - 1]
      · have hbound := two_mul_le_add_length_remCol_take_succ_of_even hpair hpos hi heven
        have htake_full : a.take (l - 1 + 1) = a := by rw [List.take_of_length_le (by omega)]
        rw [htake_full, show l - 1 + 1 = l by omega] at hbound; omega
      · have hbound := two_mul_le_add_length_remCol_take_of_odd hpair hpos hi heven
        have hlast_lt : a[l - 1] < 2 * n := by
          rcases eq_or_lt_of_le hlast_le with heq | hlt
          · exact absurd (heq ▸ even_two_mul n) heven
          · exact hlt
        have hsub : (remCol (a.take (l - 1))).length ≤ (remCol a).length :=
          (remCol_take_sublist a (by omega)).length_le
        rw [show l - 1 + 1 = l by omega] at hbound; omega
    omega

/-- For any duplicate-free column `a`, `a.length - (redCol a).length` is even. -/
theorem even_sub_length_redCol {a : List ℕ} (ha : a.Nodup) :
    Even (a.length - (redCol a).length) := by
  rw [length_redCol ha, Nat.sub_sub_self (length_remCol_le a)]
  exact even_length_remCol a

private theorem eq_of_pairwise_lt_of_mem_iff {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (hmem : ∀ x : ℕ, x ∈ a ↔ x ∈ b) : a = b :=
  ((List.perm_ext_iff_of_nodup ha.nodup hb.nodup).mpr hmem).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ absurd h1 (lt_asymm h2)) ha hb

private theorem filter_gt_eq_of_mem_iff {u v : List ℕ} (hu : u.Pairwise (· < ·))
    (hv : v.Pairwise (· < ·)) {x : ℕ} (hiff : ∀ y : ℕ, x < y → (y ∈ u ↔ y ∈ v)) :
    u.filter (fun y ↦ decide (x < y)) = v.filter (fun y ↦ decide (x < y)) := by
  refine eq_of_pairwise_lt_of_mem_iff (hu.sublist List.filter_sublist)
    (hv.sublist List.filter_sublist) fun y ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hyu, hxy⟩ ↦ ⟨(hiff y hxy).mp hyu, hxy⟩,
    fun ⟨hyv, hxy⟩ ↦ ⟨(hiff y hxy).mpr hyv, hxy⟩⟩

private theorem filter_remCol_le_eq_take_pred_append {a : List ℕ} (ha : a.Pairwise (· < ·))
    {i : ℕ} (hi0 : 0 < i) (hi : i < a.length) (hmem_i : a[i] ∈ remCol a)
    (hmem_prev : a[i - 1]'(by omega) ∈ remCol a) (hsucc : a[i] = a[i - 1]'(by omega) + 1)
    (hodd_prev : ¬ Even (a[i - 1]'(by omega))) :
    (remCol a).filter (fun y ↦ decide (y ≤ a[i])) =
      remCol (a.take (i - 1)) ++ [a[i - 1]'(by omega), a[i]] := by
  refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_remCol ha).sublist List.filter_sublist) ?_ ?_
  · have hrem_pair := pairwise_lt_remCol (ha.take : (a.take (i - 1)).Pairwise (· < ·))
    rw [List.pairwise_append]
    refine ⟨hrem_pair, by simp [hsucc], fun y hy z hz ↦ ?_⟩
    have hy_take : y ∈ a.take (i - 1) := (remCol_sublist (a.take (i - 1))).subset hy
    rw [List.mem_take_iff_getElem] at hy_take
    rcases hy_take with ⟨j, hj, rfl⟩
    have hj' : j < i - 1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hj_prev := (List.pairwise_iff_getElem.mp ha) j (i - 1) (by omega) (by omega) hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> omega
  · intro y
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hy_rem, hy_le⟩
      rcases lt_or_eq_of_le hy_le with hy_lt | rfl
      · have hy_le_prev : y ≤ a[i - 1]'(by omega) := by omega
        rcases lt_or_eq_of_le hy_le_prev with hy_lt_prev | heq_prev
        · left
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((remCol_sublist a).subset hy_rem)
          have hj_lt : j < i - 1 := by
            by_contra hge
            have hcmp : a[i - 1]'(by omega) ≤ a[j] := by
              rcases eq_or_lt_of_le (show i - 1 ≤ j by omega) with heq | hlt
              · simp [heq]
              · exact ((List.pairwise_iff_getElem.mp ha) (i - 1) j (by omega) hj hlt).le
            omega
          have hm2 : a[j] ∈ remCol (a.take (j + 2)) :=
            (mem_remCol_iff_mem_remCol_take_add_two ha hj).mp hy_rem
          rcases lt_or_eq_of_le (show j + 2 ≤ i by omega) with hlt_i | heq_i
          · have hsub := remCol_take_sublist (a.take (i - 1)) (k := j + 2) (by
              rw [List.length_take_of_le (by omega)]; omega)
            rw [List.take_take, Nat.min_eq_left (by omega)] at hsub
            exact hsub.subset hm2
          · have htake_i : a.take (j + 2) = a.take (i - 1) ++ [a[i - 1]'(by omega)] := by
              rw [heq_i, ← take_succ_eq_append (by omega), show i - 1 + 1 = i by omega]
            rw [htake_i, remCol_append_singleton_eq_of_odd hodd_prev] at hm2
            exact hm2
        · right; left; exact heq_prev
      · right; right; rfl
    · rintro (hy_take | rfl | rfl)
      · refine ⟨(remCol_take_sublist a (by omega)).subset hy_take, ?_⟩
        have hy_mem : y ∈ a.take (i - 1) := (remCol_sublist (a.take (i - 1))).subset hy_take
        rw [List.mem_take_iff_getElem] at hy_mem
        rcases hy_mem with ⟨j, hj, rfl⟩
        exact ((List.pairwise_iff_getElem.mp ha) j i (by omega) hi (by omega)).le
      · exact ⟨hmem_prev, by omega⟩
      · exact ⟨hmem_i, le_rfl⟩

private theorem getElem_le_of_filter_gt_eq {a a' : List ℕ} (ha : a.Pairwise (· < ·))
    (ha' : a'.Pairwise (· < ·)) (hlen : a.length = a'.length) {i x : ℕ}
    (hi : i < a.length) (hai : a[i] = x)
    (hgt_eq : a.filter (fun y ↦ decide (x < y)) = a'.filter (fun y ↦ decide (x < y))) :
    a'[i]'(hlen ▸ hi) ≤ x := by
  have hi' : i < a'.length := hlen ▸ hi
  have hfilt_a : a.filter (fun y ↦ decide (x < y)) = a.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) a]
    rw [List.filter_append]
    have h1 : (a.take (i + 1)).filter (fun y ↦ decide (x < y)) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy
      rw [List.mem_take_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hj_le : j ≤ i := by have := lt_of_lt_of_le hj (Nat.min_le_left _ _); omega
      have hle : a[j] ≤ x := by
        rcases eq_or_lt_of_le hj_le with rfl | hlt
        · exact hai.le
        · exact hai ▸ ((List.pairwise_iff_getElem.mp ha) j i (by omega) hi hlt).le
      simp [not_lt.mpr hle]
    have h2 : (a.drop (i + 1)).filter (fun y ↦ decide (x < y)) = a.drop (i + 1) := by
      rw [List.filter_eq_self]; intro y hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hlt_idx : i + 1 + j < a.length := by rw [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      have hlt : x < a[i + 1 + j] :=
        hai ▸ (List.pairwise_iff_getElem.mp ha) i (i + 1 + j) hi hlt_idx (by omega)
      simp [hlt]
    simp [h1, h2]
  by_contra hgt
  have hlt_x : x < a'[i] := by omega
  have hdrop_sub : (a'.drop i).Sublist (a'.filter (fun y ↦ decide (x < y))) := by
    have hsub := (List.drop_sublist i a').filter (fun y ↦ decide (x < y))
    have heq : (a'.drop i).filter (fun y ↦ decide (x < y)) = a'.drop i := by
      rw [List.filter_eq_self]; intro y hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hlt_idx : i + j < a'.length := by rw [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      have hle : a'[i] ≤ a'[i + j] := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp ha') i (i + j) hi' hlt_idx (by omega)).le
      simp [lt_of_lt_of_le hlt_x hle]
    rwa [heq] at hsub
  have hlen_le := hdrop_sub.length_le
  rw [← hgt_eq, hfilt_a, List.length_drop, List.length_drop, ← hlen] at hlen_le
  omega

private theorem mem_iff_mem_redCol_or_remCol (b : List ℕ) (z : ℕ) :
    z ∈ b ↔ z ∈ redCol b ∨ z ∈ remCol b := by
  constructor
  · intro hzb
    by_cases hzr : z ∈ remCol b
    · exact Or.inr hzr
    · exact Or.inl (mem_redCol_iff.mpr ⟨hzb, hzr⟩)
  · rintro (hzred | hzrem)
    · exact (redCol_sublist b).subset hzred
    · exact (remCol_sublist b).subset hzrem

private theorem eq_of_redCol_eq_aux {a a' : List ℕ} (ha : a.Pairwise (· < ·))
    (ha' : a'.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) (hpos' : ∀ x ∈ a', 1 ≤ x)
    (hlen : a.length = a'.length) (hred : redCol a = redCol a') {x : ℕ}
    (hx_in : x ∈ remCol a) (hx_not : x ∉ remCol a')
    (hmax : ∀ y : ℕ, x < y → (y ∈ remCol a ↔ y ∈ remCol a')) : False := by
  -- Step 1: Show `x` is even, `x - 1 ∈ remCol a`, and neither `x` nor `x - 1` lies in `a'`.
  have hx_even : Even x := by
    by_contra hx_odd
    have hx1_in : x + 1 ∈ remCol a := by
      rwa [← Nat.paritySwap_apply_odd hx_odd, ← mem_remCol_iff_paritySwap_mem]
    have hx1_not : x + 1 ∉ remCol a' := by
      rwa [← Nat.paritySwap_apply_odd hx_odd, ← mem_remCol_iff_paritySwap_mem]
    exact hx1_not ((hmax (x + 1) (Nat.lt_succ_self x)).mp hx1_in)
  have hy_mem_iff : ∀ y : ℕ, x < y → (y ∈ a ↔ y ∈ a') := by
    intro y hy
    rw [mem_iff_mem_redCol_or_remCol a y, mem_iff_mem_redCol_or_remCol a' y, hred, hmax y hy]
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ((remCol_sublist a).subset hx_in)
  have hi' : i < a'.length := hlen ▸ hi
  have hgt_eq : a.filter (fun y ↦ decide (x < y)) = a'.filter (fun y ↦ decide (x < y)) :=
    filter_gt_eq_of_mem_iff ha ha' hy_mem_iff
  have ha'_le : a'[i] ≤ x := getElem_le_of_filter_gt_eq ha ha' hlen hi hai hgt_eq
  have hx_not_a' : x ∉ a' := fun hm ↦ by
    by_cases hxr : x ∈ remCol a'
    · exact hx_not hxr
    · exact (mem_redCol_iff.mp (hred ▸ mem_redCol_iff.mpr ⟨hm, hxr⟩)).2 hx_in
  have hx_pos : 1 ≤ x := hpos x ((remCol_sublist a).subset hx_in)
  have hxm1_in : x - 1 ∈ remCol a := by
    rwa [← Nat.paritySwap_apply_even hx_even, ← mem_remCol_iff_paritySwap_mem]
  have hxm1_not_a' : x - 1 ∉ a' := fun hm ↦ by
    by_cases hxr : x - 1 ∈ remCol a'
    · exact hx_not (by
        rwa [← Nat.paritySwap_apply_even hx_even, ← mem_remCol_iff_paritySwap_mem] at hxr)
    · exact (mem_redCol_iff.mp (hred ▸ mem_redCol_iff.mpr ⟨hm, hxr⟩)).2 hxm1_in
  have ha'_le2 : a'[i] + 2 ≤ x := by
    have hne1 : a'[i] ≠ x := fun h ↦ hx_not_a' (h ▸ List.getElem_mem hi')
    have hne2 : a'[i] ≠ x - 1 := fun h ↦ hxm1_not_a' (h ▸ List.getElem_mem hi')
    omega
  -- Step 2: Derive the upper bound `x + (remCol a).length ≤ 2 * (i + 1) + sR` from `a`.
  have hmem_a : a[i] ∈ remCol a := hai.symm ▸ hx_in
  have heven_ai : Even a[i] := hai.symm ▸ hx_even
  rcases (getElem_mem_remCol_iff ha hi).mp hmem_a with ⟨hodd, _⟩ | ⟨_, hi0, hsucc, hlt_a⟩
  · exact absurd heven_ai hodd
  · set sR := ((remCol a).filter (fun y ↦ decide (x < y))).length
    have hsR_eq : ((remCol a').filter (fun y ↦ decide (x < y))).length = sR := by
      rw [← filter_gt_eq_of_mem_iff (pairwise_lt_remCol ha) (pairwise_lt_remCol ha') hmax]
    have hodd_prev : ¬ Even (a[i - 1]'(by omega)) := by
      have h1 : Even (a[i - 1]'(by omega) + 1) := hsucc ▸ heven_ai
      rwa [Nat.even_add_one] at h1
    have hmem_prev : a[i - 1]'(by omega) ∈ remCol a := by
      rw [← hai, hsucc] at hxm1_in
      simpa using hxm1_in
    have hfilt_le := filter_remCol_le_eq_take_pred_append ha hi0 hi hmem_a hmem_prev hsucc hodd_prev
    have hsum_a := List.length_eq_length_filter_add (l := remCol a) (fun y ↦ decide (y ≤ a[i]))
    rw [filter_not_le_eq_filter_lt, hfilt_le, hai, List.length_append] at hsum_a
    simp only [List.length_cons, List.length_nil] at hsum_a
    have hlen_rem_eq : (remCol a').length = (remCol a).length := by
      have h1 := length_redCol ha.nodup
      have h2 := length_redCol ha'.nodup
      have hle1 := length_remCol_le a
      have hle2 := length_remCol_le a'
      rw [hred] at h1
      omega
    have hlen_ra_le : (remCol (a.take (i - 1))).length ≤ i - 1 := by
      have hle := length_remCol_le (a.take (i - 1))
      rwa [List.length_take_of_le (by omega)] at hle
    have ha_upper : x + (remCol a).length ≤ 2 * (i + 1) + sR := by
      rw [← hai]
      omega
    -- Step 3: Relate prefix removal lengths of `a'` to `(remCol a').length - sR`.
    have hsub_a'_le : ∀ k : ℕ, k ≤ i + 1 →
        (remCol (a'.take k)).length + sR ≤ (remCol a').length := by
      intro k hk
      have hfilt_sub : ((remCol (a'.take k)).filter (fun y ↦ decide (y ≤ x))).Sublist
          ((remCol a').filter (fun y ↦ decide (y ≤ x))) :=
        (remCol_take_sublist a' (by omega)).filter _
      have heq_self : (remCol (a'.take k)).filter (fun y ↦ decide (y ≤ x)) =
          remCol (a'.take k) := by
        rw [List.filter_eq_self]
        intro y hy
        have hy_take : y ∈ a'.take k := (remCol_sublist (a'.take k)).subset hy
        rw [List.mem_take_iff_getElem] at hy_take
        rcases hy_take with ⟨j, hj, rfl⟩
        have hj_le : j ≤ i := by
          have hj_lt := lt_of_lt_of_le hj (Nat.min_le_left _ _)
          omega
        have hle_i : a'[j] ≤ a'[i] := by
          rcases eq_or_lt_of_le hj_le with rfl | hlt
          · exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp ha') j i (by omega) hi' hlt).le
        simp [le_trans hle_i ha'_le]
      rw [heq_self] at hfilt_sub
      have hsum_a' := List.length_eq_length_filter_add (l := remCol a') (fun y ↦ decide (y ≤ x))
      rw [filter_not_le_eq_filter_lt, hsR_eq] at hsum_a'
      have hlen_f := hfilt_sub.length_le
      omega
    -- Step 4: Derive the contradicting lower bound from `a'` at index `i`.
    by_cases heven' : Even a'[i]
    · have hbound := two_mul_le_add_length_remCol_take_succ_of_even ha' hpos' hi' heven'
      have hle_k := hsub_a'_le (i + 1) le_rfl
      omega
    · have hbound := two_mul_le_add_length_remCol_take_of_odd ha' hpos' hi' heven'
      have hle_k := hsub_a'_le i (Nat.le_succ i)
      have ha'_le3 : a'[i] + 3 ≤ x := by
        rcases hx_even with ⟨k, hk⟩
        rcases Nat.even_or_odd a'[i] with h | ⟨m, hm⟩
        · exact absurd h heven'
        · omega
      omega

/-- **Injectivity of `redCol`** on strict bounded columns of equal length `l` in `{1, …, 2n}`. -/
theorem redCol_injOn {n l : ℕ} {a a' : List ℕ} (ha : IsStrictBoundedColumn n l a)
    (ha' : IsStrictBoundedColumn n l a') (hred : redCol a = redCol a') : a = a' := by
  classical
  rw [isStrictBoundedColumn_iff] at ha ha'
  rcases ha with ⟨hlen, hpair, hbnd⟩
  rcases ha' with ⟨hlen', hpair', hbnd'⟩
  have hpos : ∀ x ∈ a, 1 ≤ x := fun x hx ↦ (hbnd x hx).1
  have hpos' : ∀ x ∈ a', 1 ≤ x := fun x hx ↦ (hbnd' x hx).1
  by_contra hne
  let S : Finset ℕ :=
    ((remCol a).toFinset \ (remCol a').toFinset) ∪
      ((remCol a').toFinset \ (remCol a).toFinset)
  have hS : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hrem_iff : ∀ x : ℕ, x ∈ remCol a ↔ x ∈ remCol a' := by
      intro x
      have hx_not : x ∉ S := by simp [hS_empty]
      simp only [S, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, not_or, not_and,
        not_not] at hx_not
      exact ⟨fun hx ↦ hx_not.1 hx, fun hx ↦ hx_not.2 hx⟩
    have ha_iff : ∀ x : ℕ, x ∈ a ↔ x ∈ a' := by
      intro x
      rw [mem_iff_mem_redCol_or_remCol a x, mem_iff_mem_redCol_or_remCol a' x, hred, hrem_iff x]
    exact hne (eq_of_pairwise_lt_of_mem_iff hpair hpair' ha_iff)
  set x := S.max' hS
  have hx_mem : x ∈ S := Finset.max'_mem S hS
  have hmax : ∀ y : ℕ, x < y → (y ∈ remCol a ↔ y ∈ remCol a') := by
    intro y hy
    have hy_not : y ∉ S := fun hyS ↦ (not_le_of_gt hy) (Finset.le_max' S y hyS)
    simp only [S, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, not_or, not_and,
      not_not] at hy_not
    exact ⟨fun hya ↦ hy_not.1 hya, fun hya' ↦ hy_not.2 hya'⟩
  simp only [S, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hx_mem
  rcases hx_mem with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact eq_of_redCol_eq_aux hpair hpair' hpos hpos' (hlen.trans hlen'.symm) hred hx1 hx2 hmax
  · exact eq_of_redCol_eq_aux hpair' hpair hpos' hpos (hlen'.trans hlen.symm) hred.symm hx1 hx2
      (fun y hy ↦ (hmax y hy).symm)

/-! ### 4. Concrete witnesses for `Young.redCol` -/

/-- Non-symplectic column `[1, 2]` reduces completely to `[]`. -/
theorem redCol_witness_one_two : redCol [1, 2] = [] := by
  simp [redCol_def, remCol_def, remColRev_cons_cons]

/-- Partial reduction witness: `redCol [1, 3, 4] = [1]` removes `[3, 4]` and leaves `[1]`. -/
theorem redCol_witness_partial : redCol [1, 3, 4] = [1] := by
  simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff]

end Young

/-! ### 5. Reduction maps on `TauCeti.BoundedSSYT` and `Young.SymplecticTableau` -/

namespace TauCeti.BoundedSSYT

open Young

/-- Watanabe's reduced symplectic tableau `T.red` of shape
`YoungDiagram.vertical (l - T.rem.length)` associated with
`T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)`. -/
@[expose] def red {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    SymplecticTableau n (YoungDiagram.vertical (l - T.rem.length)) :=
  have hcol := T.isStrictBoundedColumn_colList
  have hlen : (redCol T.colList).length = l - T.rem.length := by
    rw [length_redCol T.pairwise_lt_colList.nodup, T.length_colList, rem_def]
  have hcol_red : IsStrictBoundedColumn n (l - T.rem.length) (redCol T.colList) := by
    simpa [hlen] using isStrictBoundedColumn_redCol hcol
  have hsym_red : IsSymplecticCol (redCol T.colList) :=
    isSymplecticCol_redCol T.pairwise_lt_colList fun x hx ↦ (T.mem_colList_bounds x hx).1
  (SymplecticTableau.colEquiv n (l - T.rem.length)).symm ⟨redCol T.colList, hcol_red, hsym_red⟩

/-- The 1-based column entries of `T.red` equal `redCol T.colList`. -/
@[simp]
theorem colList_red {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.colList = redCol T.colList := by
  simp [red]

/-- `T.red.1.colList = T.colList` if and only if `T` is symplectic. -/
theorem red_colList_eq_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.colList = T.colList ↔ T.IsKingSymplectic := by
  rw [colList_red, redCol_eq_self_iff_isSymplecticCol T.pairwise_lt_colList
      fun x hx ↦ (T.mem_colList_bounds x hx).1,
    ← isKingSymplectic_iff_isSymplecticCol]

/-- `T.red.1.colList = []` if and only if `l` is even and `T.colList = List.range' 1 l`. -/
theorem red_colList_eq_nil_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.1.colList = [] ↔ Even l ∧ T.colList = List.range' 1 l := by
  rw [colList_red, redCol_eq_nil_iff T.pairwise_lt_colList
      fun x hx ↦ (T.mem_colList_bounds x hx).1,
    T.length_colList]

/-- Watanabe's bundled reduction map `redSigma` from `BoundedSSYT (2 * n) (YoungDiagram.vertical l)`
into the disjoint union of `SymplecticTableau n (YoungDiagram.vertical t)` over
`t ≤ min l (2 * n - l)` with `Even (l - t)`. -/
@[expose] def redSigma {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.1) :=
  have hlen : (redCol T.colList).length = l - T.rem.length := by
    rw [length_redCol T.pairwise_lt_colList.nodup, T.length_colList, rem_def]
  have hmin : l - T.rem.length ≤ min l (2 * n - l) := by
    rw [← hlen]; exact length_redCol_le_min T.isStrictBoundedColumn_colList
  have heven : Even (l - (l - T.rem.length)) := by
    have hrem_le : T.rem.length ≤ l := by
      rw [rem_def]; simpa [T.length_colList] using length_remCol_le T.colList
    rw [Nat.sub_sub_self hrem_le, rem_def]; exact even_length_remCol T.colList
  ⟨⟨l - T.rem.length, hmin, heven⟩, T.red⟩

/-- The target column height of `T.redSigma` is `l - T.rem.length`. -/
@[simp]
theorem redSigma_fst_val {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.redSigma.1.1 = l - T.rem.length := rfl

/-- The symplectic tableau component of `T.redSigma` is `T.red`. -/
@[simp]
theorem redSigma_snd {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.redSigma.2 = T.red := rfl

/-- The 1-based column entries of `T.redSigma.2` equal `redCol T.colList`. -/
theorem colList_redSigma_snd {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.redSigma.2.1.colList = redCol T.colList :=
  colList_red T

end TauCeti.BoundedSSYT

namespace Young

open TauCeti

/-- **Injectivity of the reduction map** `TauCeti.BoundedSSYT.redSigma`. -/
theorem redSigma_injective {n l : ℕ} :
    Function.Injective (BoundedSSYT.redSigma (n := n) (l := l)) := by
  intro T T' h
  have hcol : T.redSigma.2.1.colList = T'.redSigma.2.1.colList :=
    congrArg (fun p : Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.1) ↦ p.2.1.colList) h
  rw [BoundedSSYT.colList_redSigma_snd, BoundedSSYT.colList_redSigma_snd] at hcol
  have heq_entries : T.colList = T'.colList :=
    redCol_injOn T.isStrictBoundedColumn_colList T'.isStrictBoundedColumn_colList hcol
  exact (boundedSSYTColEquiv n l).injective (Subtype.ext heq_entries)

/-- On the non-symplectic tableau `(1, 2)` in `BoundedSSYT 4 (vertical 2)`, reduction yields the
empty symplectic column. -/
theorem colList_red_ofColList_one_two :
    (ofColList (n := 2) (l := 2) (a := [1, 2]) (by decide)).red.1.colList = [] := by
  rw [BoundedSSYT.colList_red, colList_ofColList]
  exact redCol_witness_one_two

end Young

namespace Young.SymplecticTableau

open TauCeti

/-- On the symplectic witness `(1, 3)` in `SymplecticTableau 2 (vertical 2)`, reduction fixes its
column entries. -/
theorem colList_red_witnessOneThree : witnessOneThree.1.red.1.colList = [1, 3] := by
  rw [(BoundedSSYT.red_colList_eq_iff witnessOneThree.1).mpr witnessOneThree.2]
  simp

end Young.SymplecticTableau
