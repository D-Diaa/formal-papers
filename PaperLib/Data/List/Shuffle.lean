/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# Index-Based Word and Tuple Shuffling

This module defines the $I$-shuffling operation `PaperLib.List.indexShuffle` on finite lists
(representing finite tuples) and its lift `PaperLib.Set.indexShuffle` to sets of tuples. Given two
lists `a, b : List α` of lengths `n` and `m` and a finite subset `I : Finset ℕ` of 1-based output
positions (`I ⊆ Finset.Icc 1 (n + m)` with `I.card = n`), `PaperLib.List.indexShuffle I a b`
produces the merged list of length `n + m` whose `(k + 1)`-st element (`k < n + m`) is drawn in
order from `a` if `k + 1 ∈ I` and from `b` if `k + 1 ∉ I`. All results are proved under standard
Lean axioms.

## Main definitions

- `PaperLib.List.indexShuffleAux`, `PaperLib.List.indexShuffle`: computable 1-based index-guided
  shuffling of two lists.
- `PaperLib.Set.indexShuffle`: pointwise lift of `I`-shuffling to sets of tuples.

## Main results

- `PaperLib.List.length_indexShuffle`, `PaperLib.List.indexShuffle_perm_append`,
  `PaperLib.List.mem_indexShuffle_iff`, `PaperLib.List.indexShuffle_map`,
  `PaperLib.List.indexShuffle_inj`: unconditional length, permutation, membership, `List.map`
  naturality, and fixed-length injectivity properties.
- `PaperLib.List.getElem_indexShuffle_of_mem`, `PaperLib.List.getElem_indexShuffle_of_notMem`,
  `PaperLib.List.getElem_indexShuffle`, `PaperLib.List.card_Icc_succ_inter_sub_one`,
  `PaperLib.List.card_Icc_succ_sdiff_sub_one`: exact 0-based and 1-based positional
  characterizations under `I ⊆ Finset.Icc 1 (a.length + b.length)` and `I.card = a.length`.
- `PaperLib.Set.mem_indexShuffle_iff`: membership characterization for `PaperLib.Set.indexShuffle`.

## References

- M. Lothaire, *Combinatorics on Words*, Cambridge Mathematical Library, Cambridge University
  Press, 1997, `doi:10.1017/cbo9780511566097`, `ISBN 978-0-521-59924-5`.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, `ISBN 978-1-107-60262-5`.
-/

public section

namespace PaperLib.List

section IndexShuffle

variable {α β : Type*}

/-- Recursive worker for `PaperLib.List.indexShuffle` scanning 1-based output position `pos`. At
each step, if both lists are nonempty, the next element is taken from the first list when `pos ∈ I`
and from the second list when `pos ∉ I`. -/
@[expose]
def indexShuffleAux (pos : ℕ) (I : Finset ℕ) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys =>
    if pos ∈ I then x :: indexShuffleAux (pos + 1) I xs (y :: ys)
    else y :: indexShuffleAux (pos + 1) I (x :: xs) ys

/-- The `I`-shuffling of two lists `a` and `b` with respect to 1-based index set `I : Finset ℕ`.
When `I ⊆ Finset.Icc 1 (a.length + b.length)` and `I.card = a.length`, the `(k + 1)`-st entry
comes from `a` (in order) if `k + 1 ∈ I`, and from `b` (in order) if `k + 1 ∉ I`. -/
@[expose]
def indexShuffle (I : Finset ℕ) (a b : List α) : List α :=
  indexShuffleAux 1 I a b

/-- Definitional equation unfolding `PaperLib.List.indexShuffle`. -/
theorem indexShuffle_def (I : Finset ℕ) (a b : List α) :
    indexShuffle I a b = indexShuffleAux 1 I a b := rfl

@[simp, grind =]
theorem indexShuffleAux_nil_left (pos : ℕ) (I : Finset ℕ) (b : List α) :
    indexShuffleAux pos I [] b = b := by
  rw [indexShuffleAux]

@[simp, grind =]
theorem indexShuffleAux_nil_right (pos : ℕ) (I : Finset ℕ) (a : List α) :
    indexShuffleAux pos I a [] = a := by
  cases a <;> simp [indexShuffleAux]

@[simp, grind =]
theorem indexShuffleAux_cons_cons (pos : ℕ) (I : Finset ℕ) (x : α) (xs : List α) (y : α)
    (ys : List α) :
    indexShuffleAux pos I (x :: xs) (y :: ys) =
      if pos ∈ I then x :: indexShuffleAux (pos + 1) I xs (y :: ys)
      else y :: indexShuffleAux (pos + 1) I (x :: xs) ys := by
  rw [indexShuffleAux]

@[simp, grind =]
theorem indexShuffle_nil_left (I : Finset ℕ) (b : List α) :
    indexShuffle I ([] : List α) b = b := by
  rw [indexShuffle, indexShuffleAux]

@[simp, grind =]
theorem indexShuffle_nil_right (I : Finset ℕ) (a : List α) :
    indexShuffle I a [] = a := by
  cases a <;> simp [indexShuffle]

/-- `indexShuffleAux` produces a permutation of `a ++ b` for arbitrary `pos` and `I`. -/
theorem indexShuffleAux_perm_append (pos : ℕ) (I : Finset ℕ) :
    ∀ a b : List α, (indexShuffleAux pos I a b).Perm (a ++ b)
  | [], b => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    rw [indexShuffleAux_cons_cons]
    split_ifs
    · exact (indexShuffleAux_perm_append (pos + 1) I xs (y :: ys)).cons x
    · have ih := indexShuffleAux_perm_append (pos + 1) I (x :: xs) ys
      refine (ih.cons y).trans ?_
      exact List.perm_middle.symm

/-- `PaperLib.List.indexShuffle I a b` is always a permutation of `a ++ b`. -/
theorem indexShuffle_perm_append (I : Finset ℕ) (a b : List α) :
    (indexShuffle I a b).Perm (a ++ b) :=
  indexShuffleAux_perm_append 1 I a b

/-- The length of `indexShuffle I a b` equals `a.length + b.length`. -/
@[simp, grind =]
theorem length_indexShuffle (I : Finset ℕ) (a b : List α) :
    (indexShuffle I a b).length = a.length + b.length := by
  simpa [List.length_append] using (indexShuffle_perm_append I a b).length_eq

/-- Membership in `indexShuffle I a b` coincides with membership in `a` or `b`. -/
@[simp, grind =]
theorem mem_indexShuffle_iff {I : Finset ℕ} {a b : List α} {x : α} :
    x ∈ indexShuffle I a b ↔ x ∈ a ∨ x ∈ b := by
  rw [(indexShuffle_perm_append I a b).mem_iff, List.mem_append]

/-- Mapping a function over lists commutes with `PaperLib.List.indexShuffleAux`. -/
theorem indexShuffleAux_map (f : α → β) (pos : ℕ) (I : Finset ℕ) :
    ∀ a b : List α, indexShuffleAux pos I (a.map f) (b.map f) = (indexShuffleAux pos I a b).map f
  | [], b => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    simp only [List.map_cons, indexShuffleAux_cons_cons]
    split_ifs
    · simp only [List.map_cons]
      exact congrArg (f x :: ·) (indexShuffleAux_map f (pos + 1) I xs (y :: ys))
    · simp only [List.map_cons]
      exact congrArg (f y :: ·) (indexShuffleAux_map f (pos + 1) I (x :: xs) ys)

/-- Mapping a function commutes with `PaperLib.List.indexShuffle`. -/
@[simp]
theorem indexShuffle_map (f : α → β) (I : Finset ℕ) (a b : List α) :
    indexShuffle I (a.map f) (b.map f) = (indexShuffle I a b).map f :=
  indexShuffleAux_map f 1 I a b

private lemma card_filter_succ_mem {pos : ℕ} {I : Finset ℕ} (hpos : pos ∈ I) :
    (I.filter (pos + 1 ≤ ·)).card + 1 = (I.filter (pos ≤ ·)).card := by
  have heq : I.filter (pos ≤ ·) = insert pos (I.filter (pos + 1 ≤ ·)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj, hle⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hj, hlt⟩
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨hpos, le_rfl⟩
      · exact ⟨hj, Nat.le_of_succ_le hlt⟩
  rw [heq, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter]
  omega

private lemma card_filter_succ_notMem {pos : ℕ} {I : Finset ℕ} (hpos : pos ∉ I) :
    (I.filter (pos + 1 ≤ ·)).card = (I.filter (pos ≤ ·)).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hj, hle⟩
    exact ⟨hj, Nat.le_of_succ_le hle⟩
  · rintro ⟨hj, hle⟩
    have hjne : j ≠ pos := fun h ↦ hpos (h ▸ hj)
    exact ⟨hj, by omega⟩

private lemma card_Ico_inter_eq_sub (pos k : ℕ) (I : Finset ℕ) :
    (Finset.Ico pos (pos + k) ∩ I).card =
      (I.filter (pos ≤ ·)).card - (I.filter (pos + k ≤ ·)).card := by
  have hdisj :
      _root_.Disjoint (Finset.Ico pos (pos + k) ∩ I) (I.filter (pos + k ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_inter, Finset.mem_Ico] at hj1
    rw [Finset.mem_filter] at hj2
    omega
  have hunion :
      (Finset.Ico pos (pos + k) ∩ I) ∪ I.filter (pos + k ≤ ·) = I.filter (pos ≤ ·) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Ico, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hle, _⟩, hj⟩ | ⟨hj, hle⟩)
      · exact ⟨hj, hle⟩
      · exact ⟨hj, by omega⟩
    · rintro ⟨hj, hle⟩
      by_cases hlt : j < pos + k
      · exact Or.inl ⟨⟨hle, hlt⟩, hj⟩
      · exact Or.inr ⟨hj, Nat.le_of_not_lt hlt⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

private lemma card_Ico_inter_lt_of_mem {pos k lenA : ℕ} {I : Finset ℕ}
    (hcard : (I.filter (pos ≤ ·)).card = lenA) (hmem : pos + k ∈ I) :
    (Finset.Ico pos (pos + k) ∩ I).card < lenA := by
  have hmem_filt : pos + k ∈ I.filter (pos + k ≤ ·) :=
    Finset.mem_filter.mpr ⟨hmem, le_rfl⟩
  have hposk : 0 < (I.filter (pos + k ≤ ·)).card :=
    Finset.card_pos.mpr ⟨pos + k, hmem_filt⟩
  have hsub_le : I.filter (pos + k ≤ ·) ⊆ I.filter (pos ≤ ·) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩
  have hle_a := Finset.card_le_card hsub_le
  rw [hcard] at hle_a
  rw [card_Ico_inter_eq_sub pos k I, hcard]
  omega

private lemma card_Ico_sdiff_lt_of_notMem {pos k lenA lenB : ℕ} {I : Finset ℕ}
    (hsub : ∀ j ∈ I, pos ≤ j ∧ j < pos + (lenA + lenB))
    (hcard : (I.filter (pos ≤ ·)).card = lenA) (hk : k < lenA + lenB)
    (hnot : pos + k ∉ I) :
    (Finset.Ico pos (pos + k) \ I).card < lenB := by
  have hdisj : _root_.Disjoint (Finset.Ico pos (pos + k) ∩ I)
      (Finset.Ico pos (pos + k) \ I) :=
    disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
  have hunion :
      (Finset.Ico pos (pos + k) ∩ I) ∪ (Finset.Ico pos (pos + k) \ I) =
        Finset.Ico pos (pos + k) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hc : (Finset.Ico pos (pos + k) ∩ I).card +
      (Finset.Ico pos (pos + k) \ I).card = k := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico] at this
    omega
  have hsub3 :
      I.filter (pos + k ≤ ·) ⊆ Finset.Ico (pos + k + 1) (pos + (lenA + lenB)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjne : j ≠ pos + k := fun h ↦ hnot (h ▸ hj.1)
    rw [Finset.mem_Ico]
    have := (hsub j hj.1).2
    omega
  have hle_rem2 := Finset.card_le_card hsub3
  rw [Nat.card_Ico] at hle_rem2
  rw [card_Ico_inter_eq_sub pos k I, hcard] at hc
  omega

private lemma indexShuffleAux_erase_of_lt {pos : ℕ} {I : Finset ℕ} :
    ∀ {p : ℕ}, pos < p → ∀ (u v : List α),
      indexShuffleAux p (I.erase pos) u v = indexShuffleAux p I u v := by
  intro p hp u v
  induction u generalizing p v with
  | nil => simp
  | cons u0 us ihu =>
    induction v generalizing p with
    | nil => simp
    | cons v0 vs ihv =>
      rw [indexShuffleAux_cons_cons, indexShuffleAux_cons_cons]
      have hmem : p ∈ I.erase pos ↔ p ∈ I := by
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.ne_of_gt hp, h⟩⟩
      simp only [hmem]
      split_ifs
      · exact congrArg (u0 :: ·) (ihu (Nat.lt_succ_of_lt hp) (v0 :: vs))
      · exact congrArg (v0 :: ·) (ihv (Nat.lt_succ_of_lt hp))

private lemma Ico_succ_inter_erase (pos k : ℕ) (I : Finset ℕ) :
    Finset.Ico (pos + 1) (pos + (k + 1)) ∩ (I.erase pos) =
      (Finset.Ico pos (pos + (k + 1)) ∩ I).erase pos := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, hj⟩
    exact ⟨by omega, ⟨⟨by omega, by omega⟩, hj⟩⟩
  · rintro ⟨hne, ⟨h1, h2⟩, hj⟩
    exact ⟨⟨by omega, by omega⟩, ⟨hne, hj⟩⟩

private lemma Ico_succ_sdiff_erase {pos : ℕ} (k : ℕ) {I : Finset ℕ} (hpos : pos ∈ I) :
    Finset.Ico (pos + 1) (pos + (k + 1)) \ (I.erase pos) =
      Finset.Ico pos (pos + (k + 1)) \ I := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, by omega⟩, fun hj ↦ h3 ⟨by omega, hj⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt1
    · exact False.elim (h3 hpos)
    · exact ⟨⟨hlt1, by omega⟩, fun hj ↦ h3 hj.2⟩

private lemma Ico_succ_inter_of_notMem {pos : ℕ} (k : ℕ) {I : Finset ℕ} (hpos : pos ∉ I) :
    Finset.Ico (pos + 1) (pos + (k + 1)) ∩ I = Finset.Ico pos (pos + (k + 1)) ∩ I := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hj⟩; exact ⟨⟨by omega, by omega⟩, hj⟩
  · rintro ⟨⟨h1, h2⟩, hj⟩
    have hjne : j ≠ pos := fun h ↦ hpos (h ▸ hj)
    exact ⟨⟨by omega, by omega⟩, hj⟩

private lemma Ico_succ_sdiff_of_notMem (pos k : ℕ) (I : Finset ℕ) :
    Finset.Ico (pos + 1) (pos + (k + 1)) \ I =
      (Finset.Ico pos (pos + (k + 1)) \ I).erase pos := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, hj⟩
    exact ⟨by omega, ⟨⟨by omega, by omega⟩, hj⟩⟩
  · rintro ⟨hne, ⟨h1, h2⟩, hj⟩
    exact ⟨⟨by omega, by omega⟩, hj⟩

private lemma indexShuffleAux_getElem {pos : ℕ} {I : Finset ℕ} :
    ∀ {a b : List α} {k : ℕ}
      (hsub : ∀ j ∈ I, pos ≤ j ∧ j < pos + (a.length + b.length))
      (hcard : (I.filter (pos ≤ ·)).card = a.length)
      (hk : k < a.length + b.length),
      ∃ hlt : k < (indexShuffleAux pos I a b).length,
        (indexShuffleAux pos I a b)[k]'hlt =
          if hmem_if : pos + k ∈ I then
            a[(Finset.Ico pos (pos + k) ∩ I).card]'(card_Ico_inter_lt_of_mem hcard hmem_if)
          else
            b[(Finset.Ico pos (pos + k) \ I).card]'(
              card_Ico_sdiff_lt_of_notMem hsub hcard hk hmem_if)
  | [], b, k, hsub, hcard, hk => by
    -- Step 1: Left list is empty, forcing `I = ∅` and output equal to `b`.
    have hlt : k < (indexShuffleAux pos I ([] : List α) b).length := by simpa using hk
    have hIempty : I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hjpos : pos ≤ j := (hsub j hj).1
      have hpos_card : 0 < (I.filter (pos ≤ ·)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjpos⟩⟩
      rw [hcard] at hpos_card
      simp only [List.length_nil] at hpos_card
      omega
    subst hIempty
    exact ⟨hlt, by simp [Finset.sdiff_empty, Nat.card_Ico]⟩
  | x :: xs, [], k, hsub, hcard, hk => by
    -- Step 2: Right list is empty, forcing `I = Finset.Ico pos (pos + (x :: xs).length)`.
    have hlt : k < (indexShuffleAux pos I (x :: xs) ([] : List α)).length := by simpa using hk
    have hIeq : I = Finset.Ico pos (pos + (x :: xs).length) := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        rw [Finset.mem_Ico]
        have := hsub j hj
        omega
      · have hle := Finset.card_le_card (Finset.filter_subset (pos ≤ ·) I)
        rw [hcard] at hle
        rw [Nat.card_Ico]
        omega
    have hmem : pos + k ∈ I := by
      rw [hIeq, Finset.mem_Ico]
      simp only [List.length_cons, List.length_nil] at hk ⊢
      omega
    have hinter : Finset.Ico pos (pos + k) ∩ I = Finset.Ico pos (pos + k) := by
      rw [hIeq, Finset.inter_eq_left]
      intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      simp only [List.length_cons, List.length_nil] at hk ⊢
      omega
    exact ⟨hlt, by simp [hmem, hinter, Nat.card_Ico]⟩
  | x :: xs, y :: ys, 0, hsub, hcard, hk => by
    -- Step 3: Base case `k = 0` checks whether `pos ∈ I` selects `x` or `y`.
    have hlen : 0 < (indexShuffleAux pos I (x :: xs) (y :: ys)).length := by
      rw [indexShuffleAux_cons_cons]
      split_ifs <;> simp
    refine ⟨hlen, ?_⟩
    by_cases hpos : pos ∈ I
    · have hcoll : indexShuffleAux pos I (x :: xs) (y :: ys) =
          x :: indexShuffleAux (pos + 1) I xs (y :: ys) := by
        rw [indexShuffleAux_cons_cons]
        split_ifs
        rfl
      simp only [hcoll, hpos, ↓reduceDIte, Nat.add_zero, Finset.Ico_self,
        Finset.empty_inter, Finset.card_empty, List.getElem_cons_zero]
    · have hcoll : indexShuffleAux pos I (x :: xs) (y :: ys) =
          y :: indexShuffleAux (pos + 1) I (x :: xs) ys := by
        rw [indexShuffleAux_cons_cons]
        split_ifs
        rfl
      simp only [hcoll, hpos, ↓reduceDIte, Nat.add_zero, Finset.Ico_self,
        Finset.empty_sdiff, Finset.card_empty, List.getElem_cons_zero]
  | x :: xs, y :: ys, k + 1, hsub, hcard, hk => by
    -- Step 4: Inductive step `k + 1` branches on `pos ∈ I` vs `pos ∉ I`.
    by_cases hpos : pos ∈ I
    · have hsub' :
          ∀ j ∈ I.erase pos,
            pos + 1 ≤ j ∧ j < (pos + 1) + (xs.length + (y :: ys).length) := by
        intro j hj
        rw [Finset.mem_erase] at hj
        have hj' := hsub j hj.2
        simp only [List.length_cons] at hj' ⊢
        omega
      have hcard' : ((I.erase pos).filter (pos + 1 ≤ ·)).card = xs.length := by
        have heq : (I.erase pos).filter (pos + 1 ≤ ·) = I.filter (pos + 1 ≤ ·) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hj⟩, hle⟩; exact ⟨hj, hle⟩
          · rintro ⟨hj, hle⟩; exact ⟨⟨by omega, hj⟩, hle⟩
        rw [heq]
        have hsucc := card_filter_succ_mem hpos
        rw [hcard] at hsucc
        simp only [List.length_cons] at hsucc
        omega
      have hk' : k < xs.length + (y :: ys).length := by
        simp only [List.length_cons] at hk ⊢
        omega
      have haux_eq : indexShuffleAux (pos + 1) (I.erase pos) xs (y :: ys) =
          indexShuffleAux (pos + 1) I xs (y :: ys) :=
        indexShuffleAux_erase_of_lt (Nat.lt_succ_self pos) xs (y :: ys)
      obtain ⟨hlt', heq'⟩ := indexShuffleAux_getElem hsub' hcard' hk'
      have hcoll : indexShuffleAux pos I (x :: xs) (y :: ys) =
          x :: indexShuffleAux (pos + 1) (I.erase pos) xs (y :: ys) := by
        rw [indexShuffleAux_cons_cons, haux_eq]
        split_ifs
        rfl
      have hlt_main : k + 1 < (indexShuffleAux pos I (x :: xs) (y :: ys)).length := by
        rw [hcoll, List.length_cons]
        exact Nat.succ_lt_succ hlt'
      refine ⟨hlt_main, ?_⟩
      have hmem_iff : pos + (k + 1) ∈ I.erase pos ↔ pos + (k + 1) ∈ I := by
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
      have hposk_eq : pos + 1 + k = pos + (k + 1) := by omega
      have hcast :
          (indexShuffleAux pos I (x :: xs) (y :: ys))[k + 1]'hlt_main =
            (indexShuffleAux (pos + 1) (I.erase pos) xs (y :: ys))[k]'hlt' := by
        simp only [hcoll, List.getElem_cons_succ]
      rw [hcast, heq']
      simp only [hposk_eq, hmem_iff]
      split_ifs with hmem
      · have hmem_pos : pos ∈ Finset.Ico pos (pos + (k + 1)) ∩ I := by
          rw [Finset.mem_inter, Finset.mem_Ico]
          exact ⟨⟨le_rfl, by omega⟩, hpos⟩
        have hc_eq : (Finset.Ico (pos + 1) (pos + (k + 1)) ∩ I.erase pos).card + 1 =
            (Finset.Ico pos (pos + (k + 1)) ∩ I).card := by
          rw [Ico_succ_inter_erase, Finset.card_erase_add_one hmem_pos]
        simp only [← hc_eq, List.getElem_cons_succ]
      · simp only [Ico_succ_sdiff_erase k hpos]
    · have hsub' :
          ∀ j ∈ I, pos + 1 ≤ j ∧ j < (pos + 1) + ((x :: xs).length + ys.length) := by
        intro j hj
        have hj' := hsub j hj
        have hjne : j ≠ pos := fun h ↦ hpos (h ▸ hj)
        simp only [List.length_cons] at hj' ⊢
        omega
      have hcard' : (I.filter (pos + 1 ≤ ·)).card = (x :: xs).length := by
        rw [card_filter_succ_notMem hpos, hcard]
      have hk' : k < (x :: xs).length + ys.length := by
        simp only [List.length_cons] at hk ⊢
        omega
      obtain ⟨hlt', heq'⟩ := indexShuffleAux_getElem hsub' hcard' hk'
      have hcoll : indexShuffleAux pos I (x :: xs) (y :: ys) =
          y :: indexShuffleAux (pos + 1) I (x :: xs) ys := by
        rw [indexShuffleAux_cons_cons]
        split_ifs
        rfl
      have hlt_main : k + 1 < (indexShuffleAux pos I (x :: xs) (y :: ys)).length := by
        rw [hcoll, List.length_cons]
        exact Nat.succ_lt_succ hlt'
      refine ⟨hlt_main, ?_⟩
      have hposk_eq : pos + 1 + k = pos + (k + 1) := by omega
      have hcast :
          (indexShuffleAux pos I (x :: xs) (y :: ys))[k + 1]'hlt_main =
            (indexShuffleAux (pos + 1) I (x :: xs) ys)[k]'hlt' := by
        simp only [hcoll, List.getElem_cons_succ]
      rw [hcast, heq']
      simp only [hposk_eq]
      split_ifs with hmem
      · simp only [Ico_succ_inter_of_notMem k hpos]
      · have hmem_pos : pos ∈ Finset.Ico pos (pos + (k + 1)) \ I := by
          rw [Finset.mem_sdiff, Finset.mem_Ico]
          exact ⟨⟨le_rfl, by omega⟩, hpos⟩
        have hc_eq : (Finset.Ico (pos + 1) (pos + (k + 1)) \ I).card + 1 =
            (Finset.Ico pos (pos + (k + 1)) \ I).card := by
          rw [Ico_succ_sdiff_of_notMem, Finset.card_erase_add_one hmem_pos]
        simp only [← hc_eq, List.getElem_cons_succ]

private lemma card_Ico_one_eq_Icc (k : ℕ) (I : Finset ℕ) :
    (Finset.Ico 1 (1 + k) ∩ I).card = (Finset.Icc 1 k ∩ I).card := by
  congr 1
  ext j
  simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, hj⟩ <;> exact ⟨⟨h1, by omega⟩, hj⟩

private lemma card_Ico_one_sdiff_eq_Icc (k : ℕ) (I : Finset ℕ) :
    (Finset.Ico 1 (1 + k) \ I).card = (Finset.Icc 1 k \ I).card := by
  congr 1
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, hj⟩ <;> exact ⟨⟨h1, by omega⟩, hj⟩

private lemma filter_one_le_of_subset_Icc {I : Finset ℕ} {n lenA : ℕ}
    (hsub : I ⊆ Finset.Icc 1 n) (hcard : I.card = lenA) :
    (∀ j ∈ I, 1 ≤ j ∧ j < 1 + n) ∧ (I.filter (1 ≤ ·)).card = lenA := by
  have hsub' : ∀ j ∈ I, 1 ≤ j ∧ j < 1 + n := by
    intro j hj
    have := Finset.mem_Icc.mp (hsub hj)
    omega
  refine ⟨hsub', ?_⟩
  have heq : I.filter (1 ≤ ·) = I := Finset.filter_true_of_mem fun j hj ↦ (hsub' j hj).1
  rwa [heq]

/-- Positional formula for `indexShuffle I a b` at index `k < a.length + b.length` when
`I ⊆ Finset.Icc 1 (a.length + b.length)` and `I.card = a.length` and `k + 1 ∈ I`. -/
theorem getElem_indexShuffle_of_mem {I : Finset ℕ} {a b : List α}
    (hsub : I ⊆ Finset.Icc 1 (a.length + b.length)) (hcard : I.card = a.length)
    {k : ℕ} (hk : k < a.length + b.length) (hmem : k + 1 ∈ I) :
    ∃ hidx : (Finset.Icc 1 k ∩ I).card < a.length,
      (indexShuffle I a b)[k]'(by simp [hk]) = a[(Finset.Icc 1 k ∩ I).card]'hidx := by
  obtain ⟨hsub', hcard'⟩ := filter_one_le_of_subset_Icc hsub hcard
  obtain ⟨hlt_aux, heq⟩ := indexShuffleAux_getElem hsub' hcard' hk
  have hsub_ssub : Finset.Icc 1 k ∩ I ⊂ I := by
    rw [Finset.ssubset_iff_of_subset Finset.inter_subset_right]
    refine ⟨k + 1, hmem, ?_⟩
    simp only [Finset.mem_inter, Finset.mem_Icc, not_and]
    omega
  have hidx : (Finset.Icc 1 k ∩ I).card < a.length := by
    rw [← hcard]
    exact Finset.card_lt_card hsub_ssub
  refine ⟨hidx, ?_⟩
  have hcast : (indexShuffle I a b)[k]'(by simp [hk]) = (indexShuffleAux 1 I a b)[k]'hlt_aux := by
    congr 1
  rw [hcast, heq]
  split_ifs with h1k
  · simp [card_Ico_one_eq_Icc]
  · exfalso
    exact absurd hmem (by rw [Nat.add_comm] at h1k; exact h1k)

/-- Positional formula for `indexShuffle I a b` at index `k < a.length + b.length` when
`I ⊆ Finset.Icc 1 (a.length + b.length)` and `I.card = a.length` and `k + 1 ∉ I`. -/
theorem getElem_indexShuffle_of_notMem {I : Finset ℕ} {a b : List α}
    (hsub : I ⊆ Finset.Icc 1 (a.length + b.length)) (hcard : I.card = a.length)
    {k : ℕ} (hk : k < a.length + b.length) (hnot : k + 1 ∉ I) :
    ∃ hidx : (Finset.Icc 1 k \ I).card < b.length,
      (indexShuffle I a b)[k]'(by simp [hk]) = b[(Finset.Icc 1 k \ I).card]'hidx := by
  obtain ⟨hsub', hcard'⟩ := filter_one_le_of_subset_Icc hsub hcard
  obtain ⟨hlt_aux, heq⟩ := indexShuffleAux_getElem hsub' hcard' hk
  have hdisj : _root_.Disjoint (Finset.Icc 1 k ∩ I) (Finset.Icc 1 k \ I) :=
    disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
  have hunion : (Finset.Icc 1 k ∩ I) ∪ (Finset.Icc 1 k \ I) = Finset.Icc 1 k := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hck : (Finset.Icc 1 k ∩ I).card + (Finset.Icc 1 k \ I).card = k := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at this
    omega
  have hrest_sub : I \ Finset.Icc 1 k ⊆ Finset.Icc (k + 2) (a.length + b.length) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
    have := hsub' j hj.1
    have hjne : j ≠ k + 1 := fun h ↦ hnot (h ▸ hj.1)
    rw [Finset.mem_Icc]
    omega
  have hrest_card := Finset.card_le_card hrest_sub
  rw [Nat.card_Icc] at hrest_card
  have hpart : (Finset.Icc 1 k ∩ I).card + (I \ Finset.Icc 1 k).card = a.length := by
    have hdisj2 : _root_.Disjoint (Finset.Icc 1 k ∩ I) (I \ Finset.Icc 1 k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_inter] at hj1
      rw [Finset.mem_sdiff] at hj2
      exact hj2.2 hj1.1
    have hunion2 : (Finset.Icc 1 k ∩ I) ∪ (I \ Finset.Icc 1 k) = I := by
      ext j
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have := congrArg Finset.card hunion2
    rw [Finset.card_union_of_disjoint hdisj2, hcard] at this
    exact this
  have hidx : (Finset.Icc 1 k \ I).card < b.length := by omega
  refine ⟨hidx, ?_⟩
  have hcast : (indexShuffle I a b)[k]'(by simp [hk]) = (indexShuffleAux 1 I a b)[k]'hlt_aux := by
    congr 1
  rw [hcast, heq]
  split_ifs with h1k
  · exfalso
    exact absurd (by rw [Nat.add_comm]; exact h1k) hnot
  · simp [card_Ico_one_sdiff_eq_Icc]

/-- Closed-form 1-based cardinality identity: `(Finset.Icc 1 (k + 1) ∩ I).card - 1` equals
`(Finset.Icc 1 k ∩ I).card` when `k + 1 ∈ I`. -/
theorem card_Icc_succ_inter_sub_one {k : ℕ} {I : Finset ℕ} (hmem : k + 1 ∈ I) :
    (Finset.Icc 1 (k + 1) ∩ I).card - 1 = (Finset.Icc 1 k ∩ I).card := by
  have heq : Finset.Icc 1 (k + 1) ∩ I = insert (k + 1) (Finset.Icc 1 k ∩ I) := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hle⟩, hj⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, Nat.le_of_lt_succ hlt⟩, hj⟩
    · rintro (rfl | ⟨⟨h1, hle⟩, hj⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hmem⟩
      · exact ⟨⟨h1, Nat.le_succ_of_le hle⟩, hj⟩
  rw [heq, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_inter, Finset.mem_Icc]
    omega

/-- Closed-form 1-based cardinality identity: `(Finset.Icc 1 (k + 1) \ I).card - 1` equals
`(Finset.Icc 1 k \ I).card` when `k + 1 ∉ I`. -/
theorem card_Icc_succ_sdiff_sub_one {k : ℕ} {I : Finset ℕ} (hnot : k + 1 ∉ I) :
    (Finset.Icc 1 (k + 1) \ I).card - 1 = (Finset.Icc 1 k \ I).card := by
  have heq : Finset.Icc 1 (k + 1) \ I = insert (k + 1) (Finset.Icc 1 k \ I) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hle⟩, hj⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, Nat.le_of_lt_succ hlt⟩, hj⟩
    · rintro (rfl | ⟨⟨h1, hle⟩, hj⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hnot⟩
      · exact ⟨⟨h1, Nat.le_succ_of_le hle⟩, hj⟩
  rw [heq, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_sdiff, Finset.mem_Icc]
    omega

/-- Unified `if`-form positional characterization of `PaperLib.List.indexShuffle`. -/
theorem getElem_indexShuffle {I : Finset ℕ} {a b : List α}
    (hsub : I ⊆ Finset.Icc 1 (a.length + b.length)) (hcard : I.card = a.length)
    {k : ℕ} (hk : k < a.length + b.length) :
    (indexShuffle I a b)[k]'(by simp [hk]) =
      if hmem : k + 1 ∈ I then
        a[(Finset.Icc 1 k ∩ I).card]'(getElem_indexShuffle_of_mem hsub hcard hk hmem).1
      else
        b[(Finset.Icc 1 k \ I).card]'(getElem_indexShuffle_of_notMem hsub hcard hk hmem).1 := by
  split_ifs with hmem
  · exact (getElem_indexShuffle_of_mem hsub hcard hk hmem).2
  · exact (getElem_indexShuffle_of_notMem hsub hcard hk hmem).2

private lemma indexShuffleAux_inj (n : ℕ) :
    ∀ (p : ℕ) (I : Finset ℕ) (u u' v v' : List α),
      u.length + v.length = n → u.length = u'.length → v.length = v'.length →
      indexShuffleAux p I u v = indexShuffleAux p I u' v' →
      u = u' ∧ v = v' := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p I u u' v v' hn hu hv heq
    cases u with
    | nil =>
      have hu' : u' = [] := List.eq_nil_of_length_eq_zero hu.symm
      subst hu'
      simp only [indexShuffleAux] at heq
      exact ⟨rfl, heq⟩
    | cons x xs =>
      cases u' with
      | nil => simp at hu
      | cons x' xs' =>
        cases v with
        | nil =>
          have hv' : v' = [] := List.eq_nil_of_length_eq_zero hv.symm
          subst hv'
          simpa using heq
        | cons y ys =>
          cases v' with
          | nil => simp at hv
          | cons y' ys' =>
            simp only [indexShuffleAux_cons_cons] at heq
            split_ifs at heq with hp
            · obtain ⟨rfl, htail⟩ := List.cons.inj heq
              have hlt : xs.length + (y :: ys).length < n := by
                simp only [List.length_cons] at hn ⊢
                omega
              have hxs : xs.length = xs'.length := by simp_all
              obtain ⟨h1, h2⟩ :=
                ih _ hlt (p + 1) I xs xs' (y :: ys) (y' :: ys') rfl hxs hv htail
              exact ⟨congrArg (x :: ·) h1, h2⟩
            · obtain ⟨rfl, htail⟩ := List.cons.inj heq
              have hlt : (x :: xs).length + ys.length < n := by
                simp only [List.length_cons] at hn ⊢
                omega
              have hys : ys.length = ys'.length := by simp_all
              obtain ⟨h1, h2⟩ :=
                ih _ hlt (p + 1) I (x :: xs) (x' :: xs') ys ys' rfl hu hys htail
              exact ⟨h1, congrArg (y :: ·) h2⟩

/-- Fixed-length injectivity of `PaperLib.List.indexShuffle`: equal-length pairs yielding the same
`I`-shuffle are componentwise equal. -/
theorem indexShuffle_inj {I : Finset ℕ} {a a' b b' : List α}
    (ha : a.length = a'.length) (hb : b.length = b'.length)
    (heq : indexShuffle I a b = indexShuffle I a' b') : a = a' ∧ b = b' :=
  indexShuffleAux_inj (a.length + b.length) 1 I a a' b b' rfl ha hb heq

/-- Symbolic witness: `[a₁, a₂]` shuffled at positions `{2, 5}` with `[b₁, b₂, b₃]` yields
`[b₁, a₁, b₂, b₃, a₂]`. -/
theorem indexShuffle_example_two_five (a₁ a₂ b₁ b₂ b₃ : α) :
    indexShuffle ({2, 5} : Finset ℕ) [a₁, a₂] [b₁, b₂, b₃] = [b₁, a₁, b₂, b₃, a₂] := by
  simp [indexShuffle]

/-- Concrete `ℕ`-valued non-vacuity witness for `PaperLib.List.indexShuffle`. -/
theorem indexShuffle_example_two_five_nat :
    indexShuffle ({2, 5} : Finset ℕ) ([10, 20] : List ℕ) [1, 2, 3] = [1, 10, 2, 3, 20] :=
  indexShuffle_example_two_five 10 20 1 2 3

end IndexShuffle

end PaperLib.List

namespace PaperLib.Set

section IndexShuffle

variable {α : Type*}

/-- Pointwise `I`-shuffling of two sets of tuples (represented as lists). -/
@[expose]
def indexShuffle (I : Finset ℕ) (A B : Set (List α)) : Set (List α) :=
  {c | ∃ a ∈ A, ∃ b ∈ B, c = PaperLib.List.indexShuffle I a b}

/-- Definitional equation unfolding `PaperLib.Set.indexShuffle`. -/
theorem indexShuffle_def (I : Finset ℕ) (A B : Set (List α)) :
    indexShuffle I A B = {c | ∃ a ∈ A, ∃ b ∈ B, c = PaperLib.List.indexShuffle I a b} := by rfl

/-- Membership characterization for `PaperLib.Set.indexShuffle`. -/
@[grind =]
theorem mem_indexShuffle_iff {I : Finset ℕ} {A B : Set (List α)} {c : List α} :
    c ∈ indexShuffle I A B ↔ ∃ a ∈ A, ∃ b ∈ B, c = PaperLib.List.indexShuffle I a b := by rfl

end IndexShuffle

end PaperLib.Set
