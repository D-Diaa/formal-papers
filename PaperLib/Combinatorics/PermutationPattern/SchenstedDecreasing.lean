module

public import PaperLib.Combinatorics.Plactic.Knuth
public import TauCeti.Combinatorics.Young.LongestSubsequence

/-!
# Schensted's Decreasing-Subsequence Theorem via Knuth Equivalence

Establishes **Schensted's decreasing-subsequence theorem** for arbitrary words over a
`[LinearOrder α]` (without requiring duplicate-freeness) by showing that elementary Knuth moves
(`Plactic.KnuthStep`) and Knuth equivalence (`Plactic.KnuthEquiv`) preserve the existence of a
strictly decreasing subsequence of any given length `n`. Applying this invariance to
`Plactic.knuthEquiv_rowReadingWord_insertionTableau` reduces any word `w` to the row reading word
of `Plactic.insertionTableau w`, where weakly increasing rows allow at most one entry per row in
any strictly decreasing subsequence while the first entries of the rows (read from bottom to top)
form a strictly decreasing subsequence whose length equals `(Plactic.insertionTableau w).length`.

## Main declarations

- `Plactic.KnuthStep.exists_sublist_pairwise_gt_iff`: an elementary Knuth step preserves the
  existence of a strictly decreasing subsequence of length `n`.
- `Plactic.KnuthEquiv.exists_sublist_pairwise_gt_iff`: Knuth equivalence preserves the existence
  of a strictly decreasing subsequence of length `n`.
- `Plactic.exists_sortedGT_sublist_length_iff_le_length_insertionTableau`: a word `w` has a
  strictly decreasing subsequence of length `n` iff `n ≤ (Plactic.insertionTableau w).length`.
- `List.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst`: word-level
  formulation in terms of `(TauCeti.robinsonSchensted w).1.length`.
- `Plactic.schensted_decreasing_witness_three_one_two`,
  `Plactic.schensted_decreasing_witness_two_three_one_zero`, and
  `Plactic.schensted_decreasing_witness_repeated`: concrete non-vacuity and extremal witnesses on
  `List ℕ` (including words with repeated letters).

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961),
  179--191.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1 and Section 4.1.
-/

public section

namespace Plactic

open scoped List

section KnuthInvariance

private lemma sublist_triple_cases {α : Type*} {a b c : α} {s : List α} (hs : s <+ [a, b, c]) :
    s = [] ∨ s = [a] ∨ s = [b] ∨ s = [c] ∨
      s = [a, b] ∨ s = [a, c] ∨ s = [b, c] ∨ s = [a, b, c] := by
  rcases List.sublist_cons_iff.mp hs with h1 | ⟨s₁, rfl, h1⟩ <;>
    rcases List.sublist_cons_iff.mp h1 with h2 | ⟨s₂, rfl, h2⟩ <;>
    (rcases List.sublist_singleton.mp h2 with rfl | rfl <;> simp)

private lemma sublist_three_decomp {α : Type*} {u m v s : List α} (hs : s <+ u ++ m ++ v) :
    ∃ s₁ s₂ s₃, s = s₁ ++ s₂ ++ s₃ ∧ s₁ <+ u ∧ s₂ <+ m ∧ s₃ <+ v := by
  rw [List.append_assoc] at hs
  obtain ⟨s₁, s₂₃, rfl, hs₁, hs₂₃⟩ := List.sublist_append_iff.mp hs
  obtain ⟨s₂, s₃, rfl, hs₂, hs₃⟩ := List.sublist_append_iff.mp hs₂₃
  exact ⟨s₁, s₂, s₃, (List.append_assoc s₁ s₂ s₃).symm, hs₁, hs₂, hs₃⟩

private lemma knuthStep_acb_cab_iff {α : Type*} [LinearOrder α] {x y : List α} {a b c : α}
    (hab : a ≤ b) (hbc : b < c) (n : ℕ) :
    (∃ s, s <+ x ++ [a, c, b] ++ y ∧ s.Pairwise (· > ·) ∧ s.length = n) ↔
      (∃ s, s <+ x ++ [c, a, b] ++ y ∧ s.Pairwise (· > ·) ∧ s.length = n) := by
  have hac : a < c := hab.trans_lt hbc
  constructor
  · rintro ⟨s, hs, hpw, rfl⟩
    obtain ⟨s₁, s₂, s₃, rfl, hs₁, hs₂, hs₃⟩ := sublist_three_decomp hs
    have hpw2 : s₂.Pairwise (· > ·) :=
      (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.1
    rcases sublist_triple_cases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨s₁ ++ [] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · exact ⟨s₁ ++ [a] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · exact ⟨s₁ ++ [c] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · exact ⟨s₁ ++ [b] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, gt_iff_lt] at hpw2
      exact absurd hpw2.1 hac.asymm
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, gt_iff_lt] at hpw2
      exact absurd hpw2.1 (not_lt.mpr hab)
    · exact ⟨s₁ ++ [c, b] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · simp only [List.pairwise_cons, List.mem_cons] at hpw2
      exact absurd (hpw2.1 c (Or.inl rfl)) hac.asymm
  · rintro ⟨s, hs, hpw, rfl⟩
    obtain ⟨s₁, s₂, s₃, rfl, hs₁, hs₂, hs₃⟩ := sublist_three_decomp hs
    have h12 := List.pairwise_append.mp hpw
    have h1 := List.pairwise_append.mp h12.1
    have hpw2 : s₂.Pairwise (· > ·) := h1.2.1
    rcases sublist_triple_cases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨s₁ ++ [] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · exact ⟨s₁ ++ [c] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · exact ⟨s₁ ++ [a] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · exact ⟨s₁ ++ [b] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · refine ⟨s₁ ++ [c, b] ++ s₃, (hs₁.append (by simp)).append hs₃, ?_, by simp⟩
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨h1.1, by simpa using hbc, fun u hu v hv ↦ ?_⟩, h12.2.1, fun v hv w hw ↦ ?_⟩
      · rcases List.mem_cons.mp hv with hvc | hv'
        · exact hvc ▸ h1.2.2 u hu c (by simp)
        · rw [List.mem_singleton.mp hv']
          exact hbc.trans (h1.2.2 u hu c (by simp))
      · rcases List.mem_append.mp hv with hv_left | hv'
        · exact h12.2.2 v (List.mem_append_left [c, a] hv_left) w hw
        · rcases List.mem_cons.mp hv' with hvc | hv''
          · exact hvc ▸ h12.2.2 c (List.mem_append_right s₁ (by simp)) w hw
          · rw [List.mem_singleton.mp hv'']
            exact (h12.2.2 a (List.mem_append_right s₁ (by simp)) w hw).trans_le hab
    · exact ⟨s₁ ++ [c, b] ++ s₃, (hs₁.append (by simp)).append hs₃, hpw, rfl⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, gt_iff_lt] at hpw2
      exact absurd hpw2.1 (not_lt.mpr hab)
    · simp only [List.pairwise_cons, List.mem_cons] at hpw2
      exact absurd (hpw2.2.1 b (Or.inl rfl)) (not_lt.mpr hab)

private lemma exists_sublist_revDual_iff {α : Type*} [LinearOrder α] (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.Pairwise (· > ·) ∧ s.length = n) ↔
      (∃ s : List αᵒᵈ, s <+ (w.map OrderDual.toDual).reverse ∧
        s.Pairwise (· > ·) ∧ s.length = n) := by
  constructor
  · rintro ⟨s, hs, hpw, rfl⟩
    refine ⟨(s.map OrderDual.toDual).reverse, List.reverse_sublist.mpr (hs.map _), ?_, by simp⟩
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hpw.imp fun h ↦ h
  · rintro ⟨s, hs, hpw, rfl⟩
    refine ⟨s.reverse.map OrderDual.ofDual, ?_, ?_, by simp⟩
    · have hs' : s.reverse <+ w.map OrderDual.toDual :=
        List.reverse_sublist.mp (by simpa only [List.reverse_reverse] using hs)
      simpa [Function.comp_def] using hs'.map OrderDual.ofDual
    · rw [List.pairwise_map, List.pairwise_reverse]
      exact hpw.imp fun h ↦ h

/-- An elementary Knuth step preserves the existence of a strictly decreasing subsequence of
length `n`. -/
theorem KnuthStep.exists_sublist_pairwise_gt_iff {α : Type*} [LinearOrder α] {w₁ w₂ : List α}
    (h : KnuthStep w₁ w₂) (n : ℕ) :
    (∃ s, s <+ w₁ ∧ s.Pairwise (· > ·) ∧ s.length = n) ↔
      (∃ s, s <+ w₂ ∧ s.Pairwise (· > ·) ∧ s.length = n) := by
  cases h with
  | acb_cab _ _ hab hbc => exact knuthStep_acb_cab_iff hab hbc n
  | @bac_bca x y a b c hab hbc =>
    rw [exists_sublist_revDual_iff (x ++ [b, a, c] ++ y),
      exists_sublist_revDual_iff (x ++ [b, c, a] ++ y)]
    have h1 : ((x ++ [b, a, c] ++ y).map OrderDual.toDual).reverse =
        (y.map OrderDual.toDual).reverse ++
          [OrderDual.toDual c, OrderDual.toDual a, OrderDual.toDual b] ++
          (x.map OrderDual.toDual).reverse := by simp [List.append_assoc]
    have h2 : ((x ++ [b, c, a] ++ y).map OrderDual.toDual).reverse =
        (y.map OrderDual.toDual).reverse ++
          [OrderDual.toDual a, OrderDual.toDual c, OrderDual.toDual b] ++
          (x.map OrderDual.toDual).reverse := by simp [List.append_assoc]
    rw [h1, h2]
    exact knuthStep_acb_cab_iff (α := αᵒᵈ)
      (show OrderDual.toDual c ≤ OrderDual.toDual b from hbc)
      (show OrderDual.toDual b < OrderDual.toDual a from hab) n

/-- Knuth equivalence preserves the existence of a strictly decreasing subsequence of length
`n`. -/
theorem KnuthEquiv.exists_sublist_pairwise_gt_iff {α : Type*} [LinearOrder α] {w₁ w₂ : List α}
    (h : KnuthEquiv w₁ w₂) (n : ℕ) :
    (∃ s, s <+ w₁ ∧ s.Pairwise (· > ·) ∧ s.length = n) ↔
      (∃ s, s <+ w₂ ∧ s.Pairwise (· > ·) ∧ s.length = n) :=
  h.rec (fun _ _ hs ↦ hs.exists_sublist_pairwise_gt_iff n) (fun _ ↦ Iff.rfl)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

end KnuthInvariance

section SchenstedDecreasing

private lemma length_le_of_sublist_pairwise_gt_flatten {α : Type*} [LinearOrder α]
    {L : List (List α)} (hL : ∀ r ∈ L, r.SortedLE) :
    ∀ {s : List α}, s <+ L.flatten → s.Pairwise (· > ·) → s.length ≤ L.length := by
  induction L with
  | nil => intro s hs _; simp [List.sublist_nil.mp (by simpa using hs)]
  | cons r rs ih =>
    intro s hs hpw
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp (List.flatten_cons ▸ hs)
    rw [List.pairwise_append] at hpw
    have hs₁_le : s₁.Pairwise (· ≤ ·) := (hL r List.mem_cons_self).pairwise.sublist hs₁
    have hs₁_len : s₁.length ≤ 1 := by
      rcases s₁ with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> [simp; simp; skip]
      exact absurd ((List.pairwise_cons.mp hpw.1).1 b List.mem_cons_self)
        (not_lt.mpr ((List.pairwise_cons.mp hs₁_le).1 b List.mem_cons_self))
    have hs₂_len := ih (fun r' hr' ↦ hL r' (List.mem_cons_of_mem r hr')) hs₂ hpw.2.1
    simp only [List.length_append, List.length_cons]
    omega

private lemma exists_sublist_pairwise_gt_of_isTableauRows_rowReadingWord
    {α : Type*} [LinearOrder α] :
    ∀ {T : List (List α)}, T.IsTableauRows →
      ∃ s, s <+ rowReadingWord T ∧ s.Pairwise (· > ·) ∧ s.length = T.length
  | [], _ => ⟨[], List.Sublist.refl _, List.Pairwise.nil, rfl⟩
  | row :: rows, hT => by
    obtain ⟨hne, hrow_le, _, hrows⟩ := List.isTableauRows_cons.mp hT
    obtain ⟨s, hs_sub, hs_pw, hs_len⟩ :=
      exists_sublist_pairwise_gt_of_isTableauRows_rowReadingWord hrows
    obtain ⟨a, _, hrow_eq⟩ := List.exists_cons_of_ne_nil hne
    have hsub : s ++ [a] <+ rowReadingWord (row :: rows) := by
      rw [rowReadingWord_cons]
      exact hs_sub.append (hrow_eq ▸ List.singleton_sublist.mpr (by simp))
    have hgt : ∀ b ∈ s, b > a := fun b hb ↦ by
      have hb_row : b ∈ rowReadingWord rows := hs_sub.subset hb
      obtain ⟨r, hr, hbr⟩ := mem_rowReadingWord_iff.mp hb_row
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbr
      have hrel : row.IsRowAbove rows[i] :=
        (List.pairwise_iff_getElem.mp hT.isChain.pairwise) 0 (i + 1) (by simp) (by simp [hi])
          (Nat.zero_lt_succ _)
      have hj_row : j < row.length := hj.trans_le hrel.length_le
      have ha0 : a = row[0]'(List.length_pos_iff.mpr hne) := by simp [hrow_eq]
      exact ha0 ▸ (hrow_le.getElem_le_getElem_of_le (Nat.zero_le j)).trans_lt
        (hrel.getElem_lt j hj_row hj)
    exact ⟨s ++ [a], hsub, List.pairwise_append.mpr ⟨hs_pw, List.pairwise_singleton _ _,
      fun b hb _ h ↦ (List.mem_singleton.mp h) ▸ hgt b hb⟩, by simp [hs_len]⟩

/-- **Schensted's decreasing-subsequence theorem** (for `Plactic.insertionTableau`): an arbitrary
word `w` over `[LinearOrder α]` has a strictly decreasing subsequence of length `n` if and only if
`n` is at most the number of rows `(Plactic.insertionTableau w).length`. -/
theorem exists_sortedGT_sublist_length_iff_le_length_insertionTableau
    {α : Type*} [LinearOrder α] (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.Pairwise (· > ·) ∧ s.length = n) ↔
      n ≤ (insertionTableau w).length := by
  rw [(knuthEquiv_rowReadingWord_insertionTableau w).exists_sublist_pairwise_gt_iff n]
  have hT := isTableauRows_insertionTableau w
  refine ⟨fun ⟨s, hs, hpw, hlen⟩ ↦ hlen ▸ ?_, fun hn ↦ ?_⟩
  · rw [rowReadingWord_def] at hs
    simpa only [List.length_reverse] using length_le_of_sublist_pairwise_gt_flatten
      (fun r hr ↦ hT.sortedLE r (List.mem_reverse.mp hr)) hs hpw
  · obtain ⟨s, hs, hpw, hlen⟩ := exists_sublist_pairwise_gt_of_isTableauRows_rowReadingWord hT
    exact ⟨s.take n, (List.take_sublist n s).trans hs, hpw.sublist (List.take_sublist n s),
      by rw [List.length_take, hlen, min_eq_left hn]⟩

end SchenstedDecreasing

section Witnesses

private lemma rowInsert_cons_eq {α : Type*} [LinearOrder α] (x : α) (row : List α)
    (rows : List (List α)) :
    TauCeti.rowInsert x (row :: rows) =
      (TauCeti.rowBump x row).1 ::
        (TauCeti.rowBump x row).2.elim rows (TauCeti.rowInsert · rows) := by
  cases h : (TauCeti.rowBump x row).2 with
  | none => simp [TauCeti.rowInsert_cons_of_eq_none _ h]
  | some y => simp [TauCeti.rowInsert_cons_of_eq_some _ h]

/-- Concrete witness for `[3, 1, 2]`: its insertion tableau is `[[1, 2], [3]]` (having `2` rows),
`[3, 1]` is a strictly decreasing subsequence of length `2`, and none has length `3`. -/
theorem schensted_decreasing_witness_three_one_two :
    insertionTableau ([3, 1, 2] : List ℕ) = [[1, 2], [3]] ∧
      (∃ s, s <+ ([3, 1, 2] : List ℕ) ∧ s.Pairwise (· > ·) ∧ s.length = 2) ∧
      ¬ ∃ s, s <+ ([3, 1, 2] : List ℕ) ∧ s.Pairwise (· > ·) ∧ s.length = 3 := by
  have htab : insertionTableau ([3, 1, 2] : List ℕ) = [[1, 2], [3]] := by
    rw [insertionTableau_eq_foldl]
    simp [rowInsert_cons_eq, TauCeti.rowBump_cons]
  have hlen : (insertionTableau ([3, 1, 2] : List ℕ)).length = 2 := by simp [htab]
  refine ⟨htab, ?_, ?_⟩
  · exact (exists_sortedGT_sublist_length_iff_le_length_insertionTableau
      ([3, 1, 2] : List ℕ) 2).mpr (by omega)
  · rw [exists_sortedGT_sublist_length_iff_le_length_insertionTableau, hlen]
    omega

/-- Concrete extremal witness for `[2, 3, 1, 0]`: its insertion tableau `[[0, 3], [1], [2]]` has
`3` rows and first-row length `2`, matching a longest strictly decreasing subsequence of length
`3` and a longest weakly increasing subsequence of length `2`. -/
theorem schensted_decreasing_witness_two_three_one_zero :
    insertionTableau ([2, 3, 1, 0] : List ℕ) = [[0, 3], [1], [2]] ∧
      (∃ s, s <+ ([2, 3, 1, 0] : List ℕ) ∧ s.Pairwise (· > ·) ∧ s.length = 3) ∧
      (¬ ∃ s, s <+ ([2, 3, 1, 0] : List ℕ) ∧ s.Pairwise (· > ·) ∧ s.length = 4) ∧
      (∃ s, s <+ ([2, 3, 1, 0] : List ℕ) ∧ s.SortedLE ∧ s.length = 2) ∧
      ¬ ∃ s, s <+ ([2, 3, 1, 0] : List ℕ) ∧ s.SortedLE ∧ s.length = 3 := by
  have htab : insertionTableau ([2, 3, 1, 0] : List ℕ) = [[0, 3], [1], [2]] := by
    rw [insertionTableau_eq_foldl]
    simp [rowInsert_cons_eq, TauCeti.rowBump_cons]
  have hrows : (insertionTableau ([2, 3, 1, 0] : List ℕ)).length = 3 := by simp [htab]
  have hcols : ((TauCeti.robinsonSchensted ([2, 3, 1, 0] : List ℕ)).1.headD []).length = 2 := by
    rw [← insertionTableau_def, htab]; simp
  refine ⟨htab, ?_, ?_, ?_, ?_⟩
  · exact (exists_sortedGT_sublist_length_iff_le_length_insertionTableau
      ([2, 3, 1, 0] : List ℕ) 3).mpr (by omega)
  · rw [exists_sortedGT_sublist_length_iff_le_length_insertionTableau, hrows]
    omega
  · exact (TauCeti.exists_sortedLE_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      ([2, 3, 1, 0] : List ℕ) 2).mpr (by omega)
  · rw [TauCeti.exists_sortedLE_sublist_length_iff_le_length_headD_robinsonSchensted_fst, hcols]
    omega

/-- Concrete witness with repeated entries `[2, 2, 1]`: no `Nodup` hypothesis is needed, as its
insertion tableau `[[1, 2], [2]]` has `2` rows and `[2, 1]` is a longest strictly decreasing
subsequence. -/
theorem schensted_decreasing_witness_repeated :
    insertionTableau ([2, 2, 1] : List ℕ) = [[1, 2], [2]] ∧
      (∃ s, s <+ ([2, 2, 1] : List ℕ) ∧ s.Pairwise (· > ·) ∧ s.length = 2) ∧
      ¬ ∃ s, s <+ ([2, 2, 1] : List ℕ) ∧ s.Pairwise (· > ·) ∧ s.length = 3 := by
  have htab : insertionTableau ([2, 2, 1] : List ℕ) = [[1, 2], [2]] := by
    rw [insertionTableau_eq_foldl]
    simp [rowInsert_cons_eq]
  have hlen : (insertionTableau ([2, 2, 1] : List ℕ)).length = 2 := by simp [htab]
  refine ⟨htab, ?_, ?_⟩
  · exact (exists_sortedGT_sublist_length_iff_le_length_insertionTableau
      ([2, 2, 1] : List ℕ) 2).mpr (by omega)
  · rw [exists_sortedGT_sublist_length_iff_le_length_insertionTableau, hlen]
    omega

end Witnesses

end Plactic

namespace List

/-- **Schensted's decreasing-subsequence theorem** (word form): an arbitrary word `w` over
`[LinearOrder α]` has a strictly decreasing subsequence of length `n` iff `n` is at most the
number of rows `(TauCeti.robinsonSchensted w).1.length` of its insertion tableau. -/
theorem exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst
    {α : Type*} [LinearOrder α] (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.Pairwise (· > ·) ∧ s.length = n) ↔
      n ≤ (TauCeti.robinsonSchensted w).1.length := by
  rw [← Plactic.insertionTableau_def]
  exact Plactic.exists_sortedGT_sublist_length_iff_le_length_insertionTableau w n

end List
