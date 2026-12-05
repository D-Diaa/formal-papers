/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.ColumnSweep
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Schensted Column Insertion and the Combinatorial Pieri Rule

This module builds on `PaperLib.Combinatorics.Young.ColumnSweep` to establish iterated
Schensted column Pieri insertion and reverse Pieri extraction along vertical strips, first-column
concatenation, multi-column two-sweep column Pieri row-index dominance over an arbitrary linearly
ordered alphabet, and bridges to `SemistandardYoungTableau` and `TauCeti.BoundedSSYT`. All results
hold under standard Lean axioms.

## Main declarations

- `Schensted.colPieri`, `Schensted.colPieriRows`, `Schensted.reverseColPieri`: iterated column
  Pieri insertion, added row-index sequence, and reverse Pieri extraction.
- `Schensted.isVerticalStrip_colShape_colPieri`, `Schensted.colPieri_eq_cons_of_le`,
  `Schensted.reverseColPieri_colPieri`, `Schensted.colPieri_reverseColPieri`: combinatorial column
  Pieri bijection and first-column concatenation.
- `Schensted.colPieriRows_le_iff`: two-sweep column Pieri row-index dominance theorem.
- `SemistandardYoungTableau.toCols`, `SemistandardYoungTableau.ofCols`,
  `SemistandardYoungTableau.colEquiv`, `SemistandardYoungTableau.colPieriTableau`,
  `SemistandardYoungTableau.reverseColPieriTableau`: bridges to `SemistandardYoungTableau` and
  `TauCeti.BoundedSSYT`.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press, 1997, Sections 1.1, 2.2, and
  Appendix A.2.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203, 2001.
-/

public section

namespace Schensted
open Plactic
variable {α : Type*} [LinearOrder α]

/-- Column Pieri insertion: fold `Plactic.colInsertCols` from left to right along a word `col`. -/
@[expose] def colPieri (col : List α) (cols : List (List α)) : List (List α) :=
  col.foldl (fun acc x ↦ colInsertCols x acc) cols

/-- Definitional unfolding of `Schensted.colPieri`. -/
theorem colPieri_def (col : List α) (cols : List (List α)) :
    colPieri col cols = col.foldl (fun acc x ↦ colInsertCols x acc) cols := rfl

/-- The sequence of `0`-indexed row positions lengthened at each step of `Schensted.colPieri`. -/
def colPieriRows : List α → List (List α) → List ℕ
  | [], _ => []
  | x :: xs, cols => colInsertRow x cols :: colPieriRows xs (colInsertCols x cols)

/-- Definitional unfolding of `Schensted.colPieriRows`. -/
theorem colPieriRows_def (col : List α) (cols : List (List α)) :
    colPieriRows col cols = match col with
      | [] => []
      | x :: xs => colInsertRow x cols :: colPieriRows xs (colInsertCols x cols) := by
  cases col <;> rfl

@[simp] theorem colPieri_nil (cols : List (List α)) : colPieri [] cols = cols := (rfl)

@[simp] theorem colPieri_cons_left (x : α) (xs : List α) (cols : List (List α)) :
    colPieri (x :: xs) cols = colPieri xs (colInsertCols x cols) := (rfl)

theorem colPieri_append (xs₁ xs₂ : List α) (cols : List (List α)) :
    colPieri (xs₁ ++ xs₂) cols = colPieri xs₂ (colPieri xs₁ cols) := by simp [colPieri]

@[simp] theorem colPieriRows_nil (cols : List (List α)) : colPieriRows ([] : List α) cols = [] :=
  (rfl)

@[simp] theorem colPieriRows_cons (x : α) (xs : List α) (cols : List (List α)) :
    colPieriRows (x :: xs) cols = colInsertRow x cols :: colPieriRows xs (colInsertCols x cols) :=
  (rfl)

@[simp] theorem length_colPieriRows (col : List α) (cols : List (List α)) :
    (colPieriRows col cols).length = col.length := by
  induction col generalizing cols with | nil => simp | cons _ _ ih => simp [ih]

theorem colPieriRows_append (xs₁ xs₂ : List α) (cols : List (List α)) :
    colPieriRows (xs₁ ++ xs₂) cols =
      colPieriRows xs₁ cols ++ colPieriRows xs₂ (colPieri xs₁ cols) := by
  induction xs₁ generalizing cols with | nil => simp | cons _ _ ih => simp [ih]

theorem colPieri_cons (xs : List α) (col0 : List α) (cols : List (List α)) :
    colPieri xs (col0 :: cols) = (colSweep xs col0).1 :: colPieri (colSweep xs col0).2 cols := by
  induction xs generalizing col0 cols with
  | nil => simp
  | cons x xs ih =>
    cases hb : (colBump x col0).2
    · simp [colInsertCols_cons_of_eq_none cols hb, colSweep_cons, hb, ih]
    · simp [colInsertCols_cons_of_eq_some cols hb, colSweep_cons, hb, ih]

theorem flatten_colPieri_perm (col : List α) (cols : List (List α)) :
    (colPieri col cols).flatten.Perm (col ++ cols.flatten) := by
  induction col generalizing cols with
  | nil => simp
  | cons x xs ih =>
    exact (ih (colInsertCols x cols)).trans
      ((List.Perm.append_left xs (flatten_colInsertCols_perm x cols)).trans List.perm_middle)

end Schensted

namespace List
/-- Column Pieri insertion preserves `List.IsTableauCols` for any incoming word. -/
theorem IsTableauCols.colPieri {α : Type*} [LinearOrder α] {cols : List (List α)}
    (h : cols.IsTableauCols) (col : List α) : (Schensted.colPieri col cols).IsTableauCols := by
  induction col generalizing cols with
  | nil => exact h
  | cons x _ ih => exact ih (h.colInsertCols x)
end List

namespace Schensted
open Plactic
variable {α : Type*} [LinearOrder α]

theorem sortedLT_colPieriRows {col : List α} {cols : List (List α)} (hcol : col.SortedLT)
    (hcols : cols.IsTableauCols) : (colPieriRows col cols).SortedLT := by
  induction col generalizing cols with
  | nil => exact List.sortedLT_nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _)
    | cons y ys =>
      rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hcol
      have hs_tail := ih hcol.2.sortedLT (hcols.colInsertCols x)
      have hlt0 := colInsertRow_lt_of_lt hcols (hcol.1 y List.mem_cons_self)
      rw [colPieriRows_cons, colPieriRows_cons]
      rw [colPieriRows_cons, List.sortedLT_iff_pairwise, List.pairwise_cons] at hs_tail
      refine List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
        List.pairwise_cons.mpr hs_tail⟩)
      exact (List.mem_cons.mp hr).elim (fun h ↦ h ▸ hlt0) fun h ↦ hlt0.trans (hs_tail.1 r h)

theorem countP_lt_length_colPieri {col : List α} {cols : List (List α)} (hcol : col.SortedLT)
    (hcols : cols.IsTableauCols) (i : ℕ) :
    (colPieri col cols).countP (fun c ↦ i < c.length) =
      cols.countP (fun c ↦ i < c.length) + if i ∈ colPieriRows col cols then 1 else 0 := by
  induction col generalizing cols with
  | nil => simp
  | cons x xs ih =>
    have hs_rows := sortedLT_colPieriRows hcol hcols
    rw [colPieriRows_cons, List.sortedLT_iff_pairwise, List.pairwise_cons] at hs_rows
    rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hcol
    rw [colPieri_cons_left, ih hcol.2.sortedLT (hcols.colInsertCols x),
      countP_lt_length_colInsert x cols i, colPieriRows_cons]
    have hnotmem : colInsertRow x cols ∉ colPieriRows xs (colInsertCols x cols) :=
      fun hm ↦ lt_irrefl _ (hs_rows.1 _ hm)
    by_cases hi : i = colInsertRow x cols
    · subst hi; simp [hnotmem]
    · simp [hi]

/-- Column Pieri insertion of a strictly increasing word adds a vertical strip to the tableau
shape. -/
theorem isVerticalStrip_colShape_colPieri {col : List α} {cols : List (List α)}
    (hcol : col.SortedLT) (hcols : cols.IsTableauCols) :
    (hcols.colPieri col).colShape.IsVerticalStrip hcols.colShape := by
  rw [YoungDiagram.isVerticalStrip_iff]; intro i
  rw [(hcols.colPieri col).rowLen_colShape, hcols.rowLen_colShape,
    countP_lt_length_colPieri hcol hcols i]; split_ifs <;> omega

theorem sublist_headD_colPieri {col : List α} (hcol : col.SortedLT) (cols : List (List α)) :
    List.Sublist col ((colPieri col cols).headD []) := by
  cases cols with
  | nil =>
    cases col with
    | nil => simp
    | cons x xs =>
      rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hcol
      rw [colPieri_cons_left, colInsertCols_nil, colPieri_cons,
        colSweep_of_forall_lt hcol.2.sortedLT
          (fun w hw z hz ↦ (List.mem_singleton.mp hz) ▸ hcol.1 w hw)]; simp
  | cons col0 _ => rw [colPieri_cons]; exact sublist_colSweep_fst hcol col0

theorem mem_headD_colPieri {col : List α} (hcol : col.SortedLT) (cols : List (List α))
    {x : α} (hx : x ∈ col) : x ∈ (colPieri col cols).headD [] :=
  (sublist_headD_colPieri hcol cols).subset hx

private theorem colSweep_eq_of_isColLeft {col col₁ : List α} (hcol : col.SortedLT)
    (hle_len : col₁.length ≤ col.length)
    (hle : ∀ (r : ℕ) (hr : r < col₁.length), col[r]'(hr.trans_le hle_len) ≤ col₁[r]) :
    colSweep col col₁ = (col, col₁) := by
  induction col₁ generalizing col with
  | nil => exact colSweep_of_forall_lt hcol (by simp)
  | cons y ys ih =>
    cases col with
    | nil => simp at hle_len
    | cons x xs =>
      have hxy : x ≤ y := hle 0 (by simp)
      have hcol' := hcol; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hcol'
      rw [colSweep_cons, colBump_cons_of_le ys hxy,
        show x :: ys = [x] ++ ys by simp,
        colSweep_prefix_lt (fun w hw z hz ↦ (List.mem_singleton.mp hz) ▸ hcol'.1 w hw),
        ih hcol'.2.sortedLT (Nat.le_of_succ_le_succ hle_len)
          (fun r hr ↦ hle (r + 1) (Nat.succ_lt_succ hr))]; simp

/-- **First-Column Concatenation**: when a nonempty strictly increasing column `col` sits weakly
to the left of the first column of a tableau `cols`, `colPieri col cols` prepends `col` as the new
leftmost column `col :: cols`. -/
theorem colPieri_eq_cons_of_le {col : List α} {cols : List (List α)} (hne : col ≠ [])
    (hcol : col.SortedLT) (hcols : cols.IsTableauCols)
    (hlen : (cols.headD []).length ≤ col.length)
    (hle : ∀ (r : ℕ) (hr : r < (cols.headD []).length),
      col[r]'(hr.trans_le hlen) ≤ (cols.headD [])[r]) :
    colPieri col cols = col :: cols := by
  induction cols generalizing col with
  | nil =>
    cases col with
    | nil => exact absurd rfl hne
    | cons x xs =>
      rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hcol
      rw [colPieri_cons_left, colInsertCols_nil, colPieri_cons,
        colSweep_of_forall_lt hcol.2.sortedLT
          (fun w hw z hz ↦ (List.mem_singleton.mp hz) ▸ hcol.1 w hw)]; simp
  | cons col₁ cols₁ ih =>
    obtain ⟨hne₁, hs₁, hleft₁, hcols₁⟩ := List.isTableauCols_cons.mp hcols
    simp only [List.headD_cons] at hlen hle
    rw [colPieri_cons, colSweep_eq_of_isColLeft hcol hlen hle,
      ih hne₁ hs₁ hcols₁ hleft₁.length_le (fun r hr ↦ hleft₁.getElem_le r _ hr)]

/-- Reverse column Pieri extraction along a list of row indices `rs`, extracting from the tail of
`rs` upward and collecting ejected letters from top to bottom. -/
def reverseColPieri : List ℕ → List (List α) → List α × List (List α)
  | [], cols => ([], cols)
  | r :: rs, cols =>
    let rest := reverseColPieri rs cols
    let step := reverseColInsert r rest.2
    (step.2.elim rest.1 (· :: rest.1), step.1)

/-- Definitional unfolding of `Schensted.reverseColPieri`. -/
theorem reverseColPieri_def (rs : List ℕ) (cols : List (List α)) :
    reverseColPieri rs cols = match rs with
      | [] => ([], cols)
      | r :: rs =>
        let rest := reverseColPieri rs cols
        let step := reverseColInsert r rest.2
        (step.2.elim rest.1 (· :: rest.1), step.1) := by
  cases rs <;> rfl

@[simp] theorem reverseColPieri_nil (cols : List (List α)) :
    reverseColPieri ([] : List ℕ) cols = ([], cols) := (rfl)

@[simp] theorem reverseColPieri_cons (r : ℕ) (rs : List ℕ) (cols : List (List α)) :
    reverseColPieri (r :: rs) cols =
      let rest := reverseColPieri rs cols
      let step := reverseColInsert r rest.2
      (step.2.elim rest.1 (· :: rest.1), step.1) := (rfl)

/-- Reverse column Pieri extraction undoes forward column Pieri insertion on any tableau. -/
theorem reverseColPieri_colPieri (col : List α) {cols : List (List α)}
    (hcols : cols.IsTableauCols) :
    reverseColPieri (colPieriRows col cols) (colPieri col cols) = (col, cols) := by
  induction col generalizing cols with
  | nil => simp
  | cons x _ ih =>
    simp [reverseColPieri_cons, ih (hcols.colInsertCols x), reverseColInsert_colInsert x hcols]

theorem sublist_getElem_ge_index {β : Type*} {sub full : List β} (h : List.Sublist sub full)
    (m : ℕ) (hm : m < sub.length) :
    ∃ (r : ℕ) (hr : r < full.length), m ≤ r ∧ sub[m] = full[r] := by
  induction h generalizing m with
  | slnil => simp at hm
  | cons _ _ ih =>
    obtain ⟨r, hr, hmr, heq⟩ := ih m hm
    exact ⟨r + 1, Nat.succ_lt_succ hr, hmr.trans (Nat.le_succ r), heq⟩
  | cons_cons _ _ ih =>
    cases m with
    | zero => exact ⟨0, by simp, le_rfl, rfl⟩
    | succ m =>
      obtain ⟨r, hr, hmr, heq⟩ := ih m (Nat.lt_of_succ_lt_succ hm)
      exact ⟨r + 1, Nat.succ_lt_succ hr, Nat.succ_le_succ hmr, heq⟩

/-- **Combinatorial Column Pieri Right Inverse**: for any strictly increasing list `rs` of row
indices representing a vertical strip removal `hcols.colShape / inner`, `reverseColPieri rs cols`
produces `(B, cols')` where `B` is strictly increasing of length `rs.length`, `cols'` is a tableau
of shape `inner`, `colPieri B cols' = cols`, `colPieriRows B cols' = rs`, and `B` is a sublist of
`cols.headD []`. -/
theorem colPieri_reverseColPieri {rs : List ℕ} {cols : List (List α)} (hcols : cols.IsTableauCols)
    (hrs : rs.SortedLT) {inner : YoungDiagram}
    (hstrip : ∀ i, inner.rowLen i + (if i ∈ rs then 1 else 0) = hcols.colShape.rowLen i) :
    let res := reverseColPieri rs cols
    res.1.SortedLT ∧ res.1.length = rs.length ∧
      ∃ (hcols' : res.2.IsTableauCols),
        hcols'.colShape = inner ∧ colPieri res.1 res.2 = cols ∧
        colPieriRows res.1 res.2 = rs ∧ List.Sublist res.1 (cols.headD []) := by
  induction rs generalizing inner with
  | nil =>
    exact ⟨List.sortedLT_nil, rfl, hcols,
      YoungDiagram.rowLen_injective (funext fun i ↦ by simpa using (hstrip i).symm),
      rfl, rfl, List.nil_sublist _⟩
  | cons r rs' ih =>
    have hrs' := hrs; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hrs'
    let N := hcols.colShape.colLen 0
    have hrN : r < N := by
      by_contra! hge
      have h0 : hcols.colShape.rowLen r = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hge
      have hs := hstrip r; simp [h0] at hs
    have hanti : Antitone fun j : Fin N ↦ inner.rowLen j + if (j : ℕ) = r then 1 else 0 := by
      intro a b hab; dsimp only
      by_cases hbr : (b : ℕ) ≤ r
      · have ha_not : (a : ℕ) ∉ rs' :=
          fun hm ↦ not_lt_of_ge ((Fin.le_def.mp hab).trans hbr) (hrs'.1 _ hm)
        have hb_not : (b : ℕ) ∉ rs' := fun hm ↦ not_lt_of_ge hbr (hrs'.1 _ hm)
        have ha_eq : inner.rowLen a + (if (a : ℕ) = r then 1 else 0) =
            hcols.colShape.rowLen a := by simpa [List.mem_cons, ha_not] using hstrip a
        have hb_eq : inner.rowLen b + (if (b : ℕ) = r then 1 else 0) =
            hcols.colShape.rowLen b := by simpa [List.mem_cons, hb_not] using hstrip b
        rw [ha_eq, hb_eq]; exact hcols.colShape.rowLen_anti a b (Fin.le_def.mp hab)
      · simp only [show (b : ℕ) ≠ r by omega, ↓reduceIte, Nat.add_zero]
        exact (inner.rowLen_anti a b (Fin.le_def.mp hab)).trans (Nat.le_add_right _ _)
    let mid := YoungDiagram.ofRowLensFin _ hanti
    have hmid_row : ∀ i, mid.rowLen i = inner.rowLen i + if i = r then 1 else 0 := fun i ↦ by
      by_cases hi : i < N
      · simpa [mid] using YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨i, hi⟩
      · have h0_out : hcols.colShape.rowLen i = 0 :=
          YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hi)
        have h0_in : inner.rowLen i = 0 := by have := hstrip i; omega
        rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hanti (not_lt.mp hi), h0_in]
        simp [show i ≠ r by omega]
    have hstrip_mid : ∀ i, mid.rowLen i + (if i ∈ rs' then 1 else 0) = hcols.colShape.rowLen i :=
      fun i ↦ by
        rw [hmid_row i, ← hstrip i]
        rcases eq_or_ne i r with rfl | hir
        · have hnot : i ∉ rs' := fun hm ↦ lt_irrefl _ (hrs'.1 _ hm)
          simp [hnot]
        · simp [hir]
    set rest := reverseColPieri rs' cols
    obtain ⟨hB'_sort, hB'_len, hmid_tab, hmid_shape, hpieri_mid, hrows_mid, -⟩ :=
      ih hrs'.2.sortedLT hstrip_mid
    have hcorner : rest.2.countP (fun c ↦ r + 1 < c.length) <
        rest.2.countP (fun c ↦ r < c.length) := by
      rw [← hmid_tab.rowLen_colShape, ← hmid_tab.rowLen_colShape, hmid_shape, hmid_row (r + 1),
        hmid_row r]; have := inner.rowLen_anti r (r + 1) (Nat.le_succ r); simp; omega
    obtain ⟨b, hb_some, htab', hins_b, hrow_b, -⟩ := colInsert_reverseColInsert hmid_tab hcorner
    have hshape' : htab'.colShape = inner := YoungDiagram.rowLen_injective (funext fun i ↦ by
      have hcnt := countP_lt_length_colInsert b (reverseColInsert r rest.2).1 i
      rw [hins_b, hrow_b, ← hmid_tab.rowLen_colShape, hmid_shape, hmid_row i] at hcnt
      rw [htab'.rowLen_colShape]; omega)
    have hB_sort : (b :: rest.1).SortedLT := by
      cases hrest1 : rest.1 with
      | nil => exact List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ b)
      | cons b₁ bs₁ =>
        rcases hrs'_eq : rs' with _ | ⟨r₁, rs₁⟩
        · simp [hrs'_eq, hrest1] at hB'_len
        · have hrr₁ : r < r₁ := hrs'.1 r₁ (by simp [hrs'_eq])
          have hr₁_eq : colInsertRow b₁ rest.2 = r₁ := by
            simpa [hrest1, hrs'_eq] using congrArg List.head? hrows_mid
          have hbb₁ : b < b₁ := (colInsertRow_lt_iff htab' b b₁).mp
            (by rwa [hrow_b, hins_b, hr₁_eq])
          rw [hrest1, List.sortedLT_iff_pairwise, List.pairwise_cons] at hB'_sort
          refine List.sortedLT_iff_pairwise.mpr (List.pairwise_cons.mpr ⟨fun z hz ↦ ?_,
            List.pairwise_cons.mpr hB'_sort⟩)
          exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hbb₁) fun h ↦ hbb₁.trans (hB'_sort.1 z h)
    have hpieri_full : colPieri (b :: rest.1) (reverseColInsert r rest.2).1 = cols := by
      rw [colPieri_cons_left, hins_b, hpieri_mid]
    have hrows_full : colPieriRows (b :: rest.1) (reverseColInsert r rest.2).1 = r :: rs' := by
      rw [colPieriRows_cons, hrow_b, hins_b, hrows_mid]
    have hres_eq : reverseColPieri (r :: rs') cols =
        (b :: rest.1, (reverseColInsert r rest.2).1) := by
      dsimp only [rest] at hb_some; simp [reverseColPieri_cons, hb_some, rest]
    dsimp only; rw [hres_eq]
    exact ⟨hB_sort, by simp [hB'_len], htab', hshape', hpieri_full, hrows_full,
      hpieri_full ▸ sublist_headD_colPieri hB_sort _⟩

/-- Symplectic-column and upper-bound preservation under `reverseColPieri`. -/
theorem reverseColPieri_symplectic_and_lt {rs : List ℕ} {cols : List (List ℕ)}
    (hcols : cols.IsTableauCols) (hrs : rs.SortedLT) {inner : YoungDiagram}
    (hstrip : ∀ i, inner.rowLen i + (if i ∈ rs then 1 else 0) = hcols.colShape.rowLen i)
    {k : ℕ} (hk : ∀ x ∈ cols.headD [], x < k)
    (hsymp : ∀ (r : ℕ) (hr : r < (cols.headD []).length), 2 * r ≤ (cols.headD [])[r]) :
    (∀ x ∈ (reverseColPieri rs cols).1, x < k) ∧
      ∀ (m : ℕ) (hm : m < (reverseColPieri rs cols).1.length),
        2 * m ≤ (reverseColPieri rs cols).1[m] := by
  obtain ⟨-, -, -, -, -, -, hsub⟩ := colPieri_reverseColPieri hcols hrs hstrip
  refine ⟨fun x hx ↦ hk x (hsub.subset hx), fun m hm ↦ ?_⟩
  obtain ⟨r, hr, hmr, heq⟩ := sublist_getElem_ge_index hsub m hm; have := hsymp r hr; omega

private theorem forall_mem_append_singleton_lt' {x : α} {xs col : List α}
    (hxs : ∀ w ∈ xs, x < w) (hcol : ∀ z ∈ col, z < x) :
    ∀ w ∈ xs, ∀ z ∈ col ++ [x], z < w := fun w hw z hz ↦
  (List.mem_append.mp hz).elim (fun h ↦ (hcol z h).trans (hxs w hw))
    fun h ↦ (List.mem_singleton.mp h) ▸ hxs w hw

private theorem colPieriRows_cons_of_sortedLT {xs : List α} (hxs : xs.SortedLT)
    (col0 : List α) (cols : List (List α)) :
    colPieriRows xs (col0 :: cols) =
      colPieriRows (colSweep xs col0).2 cols ++
        (List.range (xs.length - (colSweep xs col0).2.length)).map (col0.length + ·) := by
  induction xs generalizing col0 cols with
  | nil => simp
  | cons x xs ih =>
    have hxs' := hxs; rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hxs'
    cases hb : (colBump x col0).2 with
    | none =>
      have hlt := (colBump_snd_eq_none_iff x col0).mp hb
      have hall := forall_mem_append_singleton_lt' hxs'.1 hlt
      have hsweep := colSweep_cons_of_none hxs hb
      have hsweep_tail : (colSweep xs (col0 ++ [x])).2 = [] := by
        rw [colSweep_of_forall_lt hxs'.2.sortedLT hall]
      rw [colPieriRows_cons, colInsertRow_cons_of_eq_none cols hb,
        colInsertCols_cons_of_eq_none cols hb, colBump_of_forall_lt x col0 hlt,
        ih hxs'.2.sortedLT (col0 ++ [x]) cols, hsweep_tail, hsweep]
      simp [List.range_succ_eq_map, List.map_map, Function.comp_def,
        Nat.add_assoc, Nat.add_comm 1]
    | some y =>
      obtain ⟨before, after, rfl, hout, hpre, -⟩ :=
        (colBump_eq_some_iff x y col0 (colBump x col0).1).mp (Prod.ext rfl hb)
      have hsweep := congrArg Prod.snd (colSweep_cons_of_some hxs hb hout hpre)
      have hsweep_b1 : (colSweep xs (colBump x (before ++ y :: after)).1).2 =
          (colSweep xs after).2 := by
        rw [hout, show before ++ x :: after = (before ++ [x]) ++ after by simp,
          colSweep_prefix_lt (forall_mem_append_singleton_lt' hxs'.1 hpre)]
      have hlen_b1 : (colBump x (before ++ y :: after)).1.length =
          (before ++ y :: after).length := by rw [hout]; simp
      rw [colPieriRows_cons, colInsertRow_cons_of_eq_some cols hb,
        colInsertCols_cons_of_eq_some cols hb, ih hxs'.2.sortedLT _ (colInsertCols y cols),
        hsweep_b1, hsweep, hlen_b1]; simp

private theorem mem_colPieriRows_lt_headD {xs : List α} {cols : List (List α)}
    (hcols : cols.IsTableauCols) {r : ℕ} (hr : r ∈ colPieriRows xs cols) :
    r < ((colPieri xs cols).headD []).length := by
  induction xs generalizing cols with
  | nil => simp at hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · have htab1 : (colInsertCols x cols).IsTableauCols := hcols.colInsertCols x
      have hpos : 0 < (colInsertCols x cols).countP (fun c ↦ colInsertRow x cols < c.length) := by
        rw [countP_lt_length_colInsert, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; omega
      obtain ⟨c, hc_mem, hc_lt⟩ := List.countP_pos_iff.mp hpos
      have h1 : colInsertRow x cols < ((colInsertCols x cols).headD []).length :=
        (decide_eq_true_eq.mp hc_lt).trans_le (htab1.length_le_headD_of_mem hc_mem)
      cases hcx : colInsertCols x cols with
      | nil => simp [hcx] at h1
      | cons c0 cs =>
        rw [colPieri_cons_left]; rw [hcx] at h1 ⊢; rw [colPieri_cons]
        have := length_colSweep xs c0; have := length_colSweep_snd_le xs c0
        simp only [List.headD_cons] at h1 ⊢; omega
    · exact ih (hcols.colInsertCols x) hr

private theorem sortedLT_nat_getElem_bound {s : List ℕ} (hs : s.SortedLT) {M : ℕ}
    (hM : ∀ r ∈ s, r < M) {j : ℕ} (hj : j < s.length) :
    s[j] + (s.length - 1 - j) < M := by
  have hstep : ∀ d i (hi : i + d < s.length), s[i]'(by omega) + d ≤ s[i + d] := by
    intro d; induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hi; have h1 := ih i (by omega)
      have hi' : i + d + 1 < s.length := by omega
      have h2 : s[i + d]'(by omega) < s[i + d + 1]'hi' :=
        hs.getElem_lt_getElem_of_lt (Nat.lt_succ_self (i + d))
      simp only [← Nat.add_assoc] at hi ⊢; omega
  have hle := hstep (s.length - 1 - j) j (by omega)
  have hlast_lt : s[j + (s.length - 1 - j)]'(by omega) < M := hM _ (List.getElem_mem _)
  omega

private theorem getElem_colPieriRows_nil {Z : List α} (hZ : Z.SortedLT) (j : ℕ)
    (hj : j < Z.length) : (colPieriRows Z [])[j]'(by rw [length_colPieriRows]; exact hj) = j := by
  cases Z with
  | nil => simp at hj
  | cons z₀ zs =>
    have hZ_pieri : colPieri (z₀ :: zs) [] = [z₀ :: zs] :=
      colPieri_eq_cons_of_le (by simp) hZ List.isTableauCols_nil (by simp) (by simp)
    have hs := sortedLT_colPieriRows hZ List.isTableauCols_nil
    have hlt_all : ∀ r ∈ colPieriRows (z₀ :: zs) [], r < (z₀ :: zs).length :=
      fun r hr ↦ by simpa [hZ_pieri] using mem_colPieriRows_lt_headD List.isTableauCols_nil hr
    have hlb : j ≤ (colPieriRows (z₀ :: zs) [])[j]'(by rw [length_colPieriRows]; exact hj) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt := hs.getElem_lt_getElem_of_lt
          (hi := by rw [length_colPieriRows]; exact Nat.lt_of_succ_lt hj)
          (hj := by rw [length_colPieriRows]; exact hj) (Nat.lt_succ_self j)
        exact (Nat.succ_le_succ (ih (Nat.lt_of_succ_lt hj))).trans (Nat.succ_le_of_lt hlt)
    have hub := sortedLT_nat_getElem_bound hs hlt_all (by rw [length_colPieriRows]; exact hj)
    simp only [length_colPieriRows] at hub; omega

/-- **Two-Sweep Column Pieri Row-Index Dominance Theorem**: for any semistandard tableau `cols`
and strictly increasing words `Y` and `B` with `Y.length ≤ B.length`, the first `Y.length`
lengthened rows of the second Pieri sweep `colPieri B (colPieri Y cols)` are entrywise at most
those of `colPieri Y cols` if and only if `B` is entrywise at most `Y` on the first `Y.length`
positions. -/
theorem colPieriRows_le_iff {cols : List (List α)} (hcols : cols.IsTableauCols)
    {Y B : List α} (hY : Y.SortedLT) (hB : B.SortedLT) (hYB : Y.length ≤ B.length) :
    (∀ (j : ℕ) (hj : j < Y.length),
      (colPieriRows B (colPieri Y cols))[j]'(by simp; omega) ≤
        (colPieriRows Y cols)[j]'(by simp; omega)) ↔
      ∀ (j : ℕ) (hj : j < Y.length), B[j]'(hj.trans_le hYB) ≤ Y[j] := by
  induction cols generalizing Y B with
  | nil =>
    cases Y with
    | nil => simp
    | cons y₀ ys =>
      have hY_pieri : colPieri (y₀ :: ys) [] = [y₀ :: ys] :=
        colPieri_eq_cons_of_le (by simp) hY List.isTableauCols_nil (by simp) (by simp)
      have hB_rows_eq := colPieriRows_cons_of_sortedLT hB (y₀ :: ys) []
      set B' := (colSweep B (y₀ :: ys)).2
      have hB'_sort : B'.SortedLT := sortedLT_colSweep_snd hB hY
      have hlhs_iff : (∀ (j : ℕ) (hj : j < (y₀ :: ys).length),
          (colPieriRows B (colPieri (y₀ :: ys) []))[j]'(by rw [length_colPieriRows]; omega) ≤
            (colPieriRows (y₀ :: ys) [])[j]'(by rw [length_colPieriRows]; exact hj)) ↔
          (y₀ :: ys).length ≤ B'.length := by
        constructor
        · intro h; by_contra! hlt
          have h1 := h B'.length hlt
          rw [getElem_colPieriRows_nil hY B'.length hlt] at h1
          simp only [hY_pieri, hB_rows_eq] at h1
          rw [List.getElem_append_right (by simp)] at h1
          simp only [length_colPieriRows, Nat.sub_self, List.getElem_map, List.getElem_range,
            List.length_cons] at hlt h1; omega
        · intro hlen_le j hj
          rw [getElem_colPieriRows_nil hY j hj]; simp only [hY_pieri, hB_rows_eq]
          rw [List.getElem_append_left (by rw [length_colPieriRows]; exact hj.trans_le hlen_le),
            getElem_colPieriRows_nil hB'_sort j (hj.trans_le hlen_le)]
      have hsweep_iff := colSweep_le_iff (col0 := []) List.sortedLT_nil hY hB hYB
      have hY_sweep : colSweep (y₀ :: ys) [] = (y₀ :: ys, []) :=
        colSweep_of_forall_lt hY (by simp)
      rw [hlhs_iff, ← hsweep_iff]; simp [hY_sweep, B']
  | cons col0 cols₁ ih =>
    obtain ⟨-, hcol0_sort, -, hcols₁⟩ := List.isTableauCols_cons.mp hcols
    set col1 := (colSweep Y col0).1; set Y' := (colSweep Y col0).2; set B' := (colSweep B col1).2
    have hcol1_sort : col1.SortedLT := sortedLT_colSweep_fst Y hcol0_sort
    have hY'_sort : Y'.SortedLT := sortedLT_colSweep_snd hY hcol0_sort
    have hB'_sort : B'.SortedLT := sortedLT_colSweep_snd hB hcol1_sort
    have hY'_le_Y : Y'.length ≤ Y.length := length_colSweep_snd_le Y col0
    have hcol1_len : col1.length = col0.length + (Y.length - Y'.length) := by
      have hcs : col1.length + Y'.length = Y.length + col0.length := length_colSweep Y col0
      omega
    have hrY_eq : colPieriRows Y (col0 :: cols₁) =
        colPieriRows Y' cols₁ ++ (List.range (Y.length - Y'.length)).map (col0.length + ·) :=
      colPieriRows_cons_of_sortedLT hY col0 cols₁
    have hrB_eq : colPieriRows B (colPieri Y (col0 :: cols₁)) =
        colPieriRows B' (colPieri Y' cols₁) ++
          (List.range (B.length - B'.length)).map (col1.length + ·) := by
      rw [colPieri_cons]; exact colPieriRows_cons_of_sortedLT hB col1 (colPieri Y' cols₁)
    have hrY_lt_col1 : ∀ (j : ℕ) (hj : j < Y.length),
        (colPieriRows Y (col0 :: cols₁))[j]'(by rw [length_colPieriRows]; exact hj) <
          col1.length := fun j hj ↦ by
      have hlt := mem_colPieriRows_lt_headD hcols
        (List.getElem_mem (by rw [length_colPieriRows]; exact hj))
      rwa [colPieri_cons, List.headD_cons] at hlt
    have hlhs_decomp :
        (∀ (j : ℕ) (hj : j < Y.length),
          (colPieriRows B (colPieri Y (col0 :: cols₁)))[j]'(by simp; omega) ≤
            (colPieriRows Y (col0 :: cols₁))[j]'(by simp; omega)) ↔
        (∃ (hlen_le : Y.length ≤ B'.length),
          ∀ (j : ℕ) (hj : j < Y'.length),
            (colPieriRows B' (colPieri Y' cols₁))[j]'(by
              rw [length_colPieriRows]; exact hj.trans_le (hY'_le_Y.trans hlen_le)) ≤
              (colPieriRows Y' cols₁)[j]'(by rw [length_colPieriRows]; exact hj)) := by
      constructor
      · intro h
        have hlen_le : Y.length ≤ B'.length := by
          by_contra! hlt
          have h1 := h B'.length hlt; have hlt_col1 := hrY_lt_col1 B'.length hlt
          have hrB_at :
              (colPieriRows B (colPieri Y (col0 :: cols₁)))[B'.length]'(by simp; omega) =
                col1.length := by
            simp only [hrB_eq]; rw [List.getElem_append_right (by simp)]; simp
          omega
        refine ⟨hlen_le, fun j hj ↦ ?_⟩
        have h1 := h j (hj.trans_le hY'_le_Y); simp only [hrY_eq, hrB_eq] at h1
        rwa [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp [hj])] at h1
      · rintro ⟨hlen_le, hle_Y'⟩ j hj
        by_cases hjY' : j < Y'.length
        · simp only [hrY_eq, hrB_eq]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp [hjY'])]
          exact hle_Y' j hjY'
        · let B₀ := B.take Y.length
          have hB_split : B = B₀ ++ B.drop Y.length := (List.take_append_drop Y.length B).symm
          have hB₀_sort : B₀.SortedLT :=
            List.sortedLT_iff_pairwise.mpr (hB.pairwise.sublist (List.take_sublist _ _))
          have hB₀_len : B₀.length = Y.length := List.length_take_of_le hYB
          have hB₀_snd_len : (colSweep B₀ col1).2.length = Y.length := by
            apply le_antisymm (hB₀_len ▸ length_colSweep_snd_le B₀ col1)
            by_contra! hlt
            have hdrop_nil : (colSweep (B.drop Y.length) (colSweep B₀ col1).1).2 = [] := by
              have haux : ∀ (u₁ u₂ c : List α), (u₁ ++ u₂).SortedLT →
                  (colSweep u₁ c).2.length < u₁.length →
                  (colSweep u₂ (colSweep u₁ c).1).2 = [] := by
                intro u₁; induction u₁ with
                | nil => intro _ _ _ h; simp at h
                | cons a u₁ ih_u =>
                  intro u₂ c hu hlt_u
                  rw [List.cons_append, List.sortedLT_iff_pairwise, List.pairwise_cons] at hu
                  cases hb_a : (colBump a c).2 with
                  | none =>
                    have hlt_a := (colBump_snd_eq_none_iff a c).mp hb_a
                    have h12 := colSweep_of_forall_lt hu.2.sortedLT
                      (forall_mem_append_singleton_lt' hu.1 hlt_a)
                    rw [colSweep_append_left] at h12
                    have h1 := congrArg Prod.snd h12; simp only [List.append_eq_nil_iff] at h1
                    simpa [colSweep_cons, hb_a, colBump_of_forall_lt a c hlt_a] using h1.2
                  | some _ =>
                    simp only [colSweep_cons, hb_a, Option.elim_some, List.length_cons] at hlt_u ⊢
                    exact ih_u u₂ (colBump a c).1 hu.2.sortedLT (Nat.lt_of_succ_lt_succ hlt_u)
              exact haux B₀ (B.drop Y.length) col1 (hB_split ▸ hB) (hB₀_len.symm ▸ hlt)
            have hs := congrArg Prod.snd (colSweep_append_left B₀ (B.drop Y.length) col1)
            rw [← hB_split] at hs
            have hB'_len : B'.length = (colSweep B₀ col1).2.length := by simp [B', hs, hdrop_nil]
            omega
          have hB₀_fst_len : (colSweep B₀ col1).1.length = col1.length := by
            have hcs : (colSweep B₀ col1).1.length + (colSweep B₀ col1).2.length =
              B₀.length + col1.length := length_colSweep B₀ col1
            omega
          have hB'_prefix : B' = (colSweep B₀ col1).2 ++
              (colSweep (B.drop Y.length) (colSweep B₀ col1).1).2 := by
            simpa [B', ← hB_split] using
              congrArg Prod.snd (colSweep_append_left B₀ (B.drop Y.length) col1)
          let s := colPieriRows (colSweep B₀ col1).2 (colPieri Y' cols₁)
          have hs_sort : s.SortedLT :=
            sortedLT_colPieriRows (sortedLT_colSweep_snd hB₀_sort hcol1_sort) (hcols₁.colPieri Y')
          have hs_lt : ∀ r ∈ s, r < col1.length := fun r hr ↦ by
            have htab_Y : (col1 :: colPieri Y' cols₁).IsTableauCols := by
              simpa [col1, Y', ← colPieri_cons] using hcols.colPieri Y
            have hr_in : r ∈ colPieriRows B₀ (col1 :: colPieri Y' cols₁) := by
              rw [colPieriRows_cons_of_sortedLT hB₀_sort col1 (colPieri Y' cols₁)]
              exact List.mem_append_left _ hr
            have hlt := mem_colPieriRows_lt_headD htab_Y hr_in
            rwa [colPieri_cons, List.headD_cons, hB₀_fst_len] at hlt
          have hub := sortedLT_nat_getElem_bound hs_sort hs_lt
            (j := j) (by simp [s, hB₀_snd_len, hj])
          simp only [s, length_colPieriRows, hB₀_snd_len, hcol1_len] at hub
          simp only [hrB_eq, hrY_eq]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          have hget_eq : (colPieriRows B' (colPieri Y' cols₁))[j]'(by simp; omega) =
              (colPieriRows (colSweep B₀ col1).2 (colPieri Y' cols₁))[j]'(by
                simp [hB₀_snd_len, hj]) := by
            simp only [hB'_prefix, colPieriRows_append]
            rw [List.getElem_append_left (by simp [hB₀_snd_len, hj])]
          rw [hget_eq]; simp only [length_colPieriRows, List.getElem_map, List.getElem_range]
          omega
    rw [hlhs_decomp]
    exact ⟨fun ⟨hlen_le, hle_Y'⟩ ↦
      (colSweep_le_iff hcol0_sort hY hB hYB).mp ⟨hlen_le, fun j hj _ ↦
        (ih hcols₁ hY'_sort hB'_sort (hY'_le_Y.trans hlen_le)).mp hle_Y' j hj⟩,
      fun hBY ↦
        let ⟨hlen_le, hB'Y'⟩ := (colSweep_le_iff hcol0_sort hY hB hYB).mpr hBY
        ⟨hlen_le, (ih hcols₁ hY'_sort hB'_sort (hY'_le_Y.trans hlen_le)).mpr fun j hj ↦
          hB'Y' j hj (hj.trans_le (hY'_le_Y.trans hlen_le))⟩⟩

/-- Concrete Pieri witness: inserting the strictly increasing column `[0, 3]` into `[[1, 2], [2]]`
produces `[[0, 2, 3], [1], [2]]` along vertical-strip rows `[0, 2]`, inverted by
`reverseColPieri`. -/
theorem colPieri_witness :
    colPieri [0, 3] [[1, 2], [2]] = [[0, 2, 3], [1], [2]] ∧
      colPieriRows [0, 3] [[1, 2], [2]] = [0, 2] ∧
      reverseColPieri [0, 2] [[0, 2, 3], [1], [2]] = ([0, 3], [[1, 2], [2]]) := by
  have htab : ([[1, 2], [2]] : List (List ℕ)).IsTableauCols :=
    List.isTableauCols_cons.mpr ⟨by simp, by decide, ⟨by simp, fun r _ hr ↦ by
      obtain rfl : r = 0 := by simpa using hr
      simp⟩, List.isTableauCols_cons.mpr ⟨by simp, by decide, List.isColLeft_nil _,
        List.isTableauCols_nil⟩⟩
  have hp : colPieri [0, 3] [[1, 2], [2]] = [[0, 2, 3], [1], [2]] := by simp [colInsertCols_def]
  have hr : colPieriRows [0, 3] [[1, 2], [2]] = [0, 2] := by
    simp [colInsertCols_def, colInsertRow_cons]
  exact ⟨hp, hr, hp ▸ hr ▸ reverseColPieri_colPieri [0, 3] htab⟩

/-- Sharpness of strict column increase: the unsorted word `[2, 1]` lengthens row `0` twice
(`colPieriRows [2, 1] [] = [0, 0]`), failing to add a vertical strip. -/
theorem colPieriRows_unsorted_counterexample :
    colPieri [2, 1] [] = [[1], [2]] ∧ colPieriRows [2, 1] [] = [0, 0] := by
  simp [colInsertCols_def, colInsertRow_cons]

end Schensted

namespace SemistandardYoungTableau

/-- Read the columns of a semistandard Young tableau from left to right as a list of strictly
increasing lists. -/
def toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : List (List ℕ) :=
  (List.range (μ.rowLen 0)).map fun j ↦ (List.range (μ.colLen j)).map fun i ↦ T i j

theorem toCols_def {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.toCols =
      (List.range (μ.rowLen 0)).map fun j ↦ (List.range (μ.colLen j)).map fun i ↦ T i j := (rfl)

@[simp] theorem length_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.toCols.length = μ.rowLen 0 := by simp [toCols]

theorem getD_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (j : ℕ) :
    T.toCols.getD j [] = (List.range (μ.colLen j)).map fun i ↦ T i j := by
  by_cases hj : j < μ.rowLen 0
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp [toCols]
  · have h0 : μ.colLen j = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
      hj (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos))
    rw [List.getD_eq_default _ _ (by simpa using not_lt.mp hj), h0]; rfl

theorem length_getD_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (j : ℕ) :
    (T.toCols.getD j []).length = μ.colLen j := by rw [getD_toCols]; simp

theorem isTableauCols_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.toCols.IsTableauCols where
  nil_notMem hmem := by
    simp only [toCols, List.mem_map, List.mem_range, List.map_eq_nil_iff,
      List.range_eq_nil] at hmem
    obtain ⟨j, hj, h0⟩ := hmem
    exact absurd (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
      (by simp [h0])
  sortedLT col hmem := by
    simp only [toCols, List.mem_map, List.mem_range] at hmem
    obtain ⟨j, -, rfl⟩ := hmem
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun {i₁ i₂} _ hi₂ hlt ↦
      T.col_strict hlt (YoungDiagram.mem_iff_lt_colLen.mpr (List.mem_range.mp hi₂))
  isChain := List.isChain_iff_getElem.mpr fun j hj ↦ by
    have hj0 : j < T.toCols.length := Nat.lt_of_succ_lt hj
    rw [← List.getD_eq_getElem _ [] hj0, ← List.getD_eq_getElem _ [] hj, getD_toCols, getD_toCols]
    refine ⟨by simpa using μ.colLen_anti j (j + 1) (Nat.le_succ j), fun r _ hr ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hr; simp only [List.getElem_map,
      List.getElem_range]
    exact T.row_weak (Nat.lt_succ_self j) (YoungDiagram.mem_iff_lt_colLen.mpr hr)

@[simp] theorem colShape_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.isTableauCols_toCols.colShape = μ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, List.IsTableauCols.mem_colShape,
    length_getD_toCols, YoungDiagram.mem_iff_lt_colLen]

/-- Construct a `SemistandardYoungTableau μ` from a semistandard column list `cols` whose column
lengths match `μ.colLen`. -/
def ofCols {μ : YoungDiagram} (cols : List (List ℕ)) (h : cols.IsTableauCols)
    (hsh : ∀ j, (cols.getD j []).length = μ.colLen j) : SemistandardYoungTableau μ where
  entry i j := (cols.getD j []).getD i 0
  row_weak' {i j₁ j₂} hj hc := by
    have hi₂ : i < (cols.getD j₂ []).length :=
      (hsh j₂).symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
    have hleft := h.isColLeft_getD_of_le hj.le
    have hi₁ : i < (cols.getD j₁ []).length := hi₂.trans_le hleft.length_le
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]
    exact hleft.getElem_le i hi₁ hi₂
  col_strict' {i₁ i₂ j} hi hc := by
    have hi₂ : i₂ < (cols.getD j []).length := (hsh j).symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
    have hi₁ : i₁ < (cols.getD j []).length := hi.trans hi₂
    have hj : j < cols.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hi₂; simp at hi₂
    have hs : (cols.getD j []).SortedLT :=
      List.getD_eq_getElem cols [] hj ▸ h.sortedLT _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]
    exact hs.getElem_lt_getElem_of_lt hi
  zeros' {i j} hc := List.getD_eq_default _ _
    (not_lt.mp fun hlt ↦ hc (YoungDiagram.mem_iff_lt_colLen.mpr (hsh j ▸ hlt)))

@[simp] theorem ofCols_apply {μ : YoungDiagram} (cols : List (List ℕ)) (h : cols.IsTableauCols)
    (hsh : ∀ j, (cols.getD j []).length = μ.colLen j) (i j : ℕ) :
    ofCols cols h hsh i j = (cols.getD j []).getD i 0 := (rfl)

@[simp] theorem ofCols_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ofCols T.toCols T.isTableauCols_toCols T.length_getD_toCols = T := by
  ext i j; simp only [ofCols_apply, getD_toCols]
  by_cases hij : (i, j) ∈ μ
  · have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  · have hi : μ.colLen j ≤ i := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hij)
    rw [List.getD_eq_default _ _ (by simpa using hi), T.zeros hij]

@[simp] theorem toCols_ofCols {μ : YoungDiagram} (cols : List (List ℕ)) (h : cols.IsTableauCols)
    (hsh : ∀ j, (cols.getD j []).length = μ.colLen j) :
    (ofCols cols h hsh).toCols = cols := by
  have hlen : cols.length = μ.rowLen 0 := by
    refine le_antisymm ?_ ?_
    · by_cases hne : cols = []
      · simp [hne]
      · have hj : cols.length - 1 < cols.length :=
          Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
        have hc_ne : cols[cols.length - 1] ≠ [] :=
          fun h0 ↦ h.nil_notMem (h0 ▸ List.getElem_mem hj)
        have hpos : 0 < μ.colLen (cols.length - 1) := by
          rw [← hsh, List.getD_eq_getElem _ _ hj]; exact List.length_pos_iff.mpr hc_ne
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos)
        omega
    · by_contra! hlt
      have hpos : 0 < μ.colLen cols.length :=
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
      have := hsh cols.length; simp at this; omega
  refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
  rw [← List.getD_eq_getElem _ [] hj₁, getD_toCols]
  have hj_eq := List.getD_eq_getElem cols [] hj₂
  refine List.ext_getElem (by rw [List.length_map, List.length_range, ← hsh, hj_eq])
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, ofCols_apply, hj_eq,
    List.getD_eq_getElem _ _ hi₂]

/-- Bijection between `SemistandardYoungTableau μ` and semistandard column lists of shape `μ`. -/
def colEquiv (μ : YoungDiagram) :
    SemistandardYoungTableau μ ≃
      {cols : List (List ℕ) //
        cols.IsTableauCols ∧ ∀ j, (cols.getD j []).length = μ.colLen j} where
  toFun T := ⟨T.toCols, T.isTableauCols_toCols, T.length_getD_toCols⟩
  invFun c := ofCols c.1 c.2.1 c.2.2
  left_inv T := ofCols_toCols T
  right_inv c := Subtype.ext (toCols_ofCols c.1 c.2.1 c.2.2)

@[simp] theorem colEquiv_apply_coe {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (colEquiv μ T : List (List ℕ)) = T.toCols := (rfl)

@[simp] theorem colEquiv_symm_apply {μ : YoungDiagram}
    (c : {cols : List (List ℕ) // cols.IsTableauCols ∧
      ∀ j, (cols.getD j []).length = μ.colLen j}) :
    (colEquiv μ).symm c = ofCols c.1 c.2.1 c.2.2 := (rfl)

theorem mem_flatten_toCols_iff {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (x : ℕ) :
    x ∈ T.toCols.flatten ↔ ∃ i j, (i, j) ∈ μ ∧ T i j = x := by
  simp only [toCols, List.mem_flatten, List.mem_map, List.mem_range, exists_exists_and_eq_and]
  constructor
  · rintro ⟨j, -, i, hi, rfl⟩
    exact ⟨i, j, YoungDiagram.mem_iff_lt_colLen.mpr hi, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hij),
      i, YoungDiagram.mem_iff_lt_colLen.mp hij, rfl⟩

theorem bounded_iff_forall_mem_flatten_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (n : ℕ) : (∀ i j, (i, j) ∈ μ → T i j < n) ↔ ∀ x ∈ T.toCols.flatten, x < n := by
  constructor
  · intro h x hx; obtain ⟨i, j, hij, rfl⟩ := (T.mem_flatten_toCols_iff x).mp hx; exact h i j hij
  · intro h i j hij; exact h (T i j) ((T.mem_flatten_toCols_iff _).mpr ⟨i, j, hij, rfl⟩)

private theorem count_flatten_map_range (N : ℕ) (g : ℕ → List ℕ) (a : ℕ) :
    ((List.range N).map g).flatten.count a = ∑ j ∈ Finset.range N, (g j).count a := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, Finset.sum_range_succ, ih, Nat.add_comm]

private theorem count_map_range_eq_card_filter (m : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    ((List.range m).map f).count a = ((Finset.range m).filter fun i ↦ f i = a).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : f m = a <;> simp [h, Nat.add_comm]

/-- Tableau content agrees with entry multiplicity in `T.toCols.flatten`. -/
theorem content_apply_eq_count_flatten_toCols {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (a : ℕ) : T.content a = T.toCols.flatten.count a := by
  rw [T.content_apply, toCols_def, count_flatten_map_range]
  have hswap : (μ.cells.filter fun c ↦ T c.1 c.2 = a).card =
      (μ.transpose.cells.filter fun c ↦ T c.2 c.1 = a).card :=
    Finset.card_nbij Prod.swap
      (fun c hc ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
        exact ⟨YoungDiagram.mem_transpose.mpr hc.1, hc.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun c hc ↦ ⟨c.swap, by
        simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
        exact ⟨YoungDiagram.mem_transpose.mp hc.1, hc.2⟩, Prod.swap_swap c⟩)
  rw [hswap, μ.transpose.card_filter_cells (fun c ↦ T c.2 c.1 = a)
    (N := μ.rowLen 0) (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [YoungDiagram.rowLen_transpose, count_map_range_eq_card_filter]

theorem content_ofCols {μ : YoungDiagram} (cols : List (List ℕ)) (h : cols.IsTableauCols)
    (hsh : ∀ j, (cols.getD j []).length = μ.colLen j) (a : ℕ) :
    (ofCols cols h hsh).content a = cols.flatten.count a := by
  rw [content_apply_eq_count_flatten_toCols, toCols_ofCols]

/-- Outer Young diagram produced by column Pieri insertion of `col` into `T`. -/
@[expose] def colPieriShape {ν : YoungDiagram} (col : List ℕ) (T : SemistandardYoungTableau ν) :
    YoungDiagram := (T.isTableauCols_toCols.colPieri col).colShape

/-- Definitional unfolding of `SemistandardYoungTableau.colPieriShape`. -/
theorem colPieriShape_def {ν : YoungDiagram} (col : List ℕ) (T : SemistandardYoungTableau ν) :
    T.colPieriShape col = (T.isTableauCols_toCols.colPieri col).colShape := rfl

/-- Column Pieri insertion on `SemistandardYoungTableau`. -/
def colPieriTableau {ν : YoungDiagram} (col : List ℕ) (T : SemistandardYoungTableau ν) :
    SemistandardYoungTableau (T.colPieriShape col) :=
  ofCols (Schensted.colPieri col T.toCols) (T.isTableauCols_toCols.colPieri col)
    fun j ↦ ((T.isTableauCols_toCols.colPieri col).colLen_colShape j).symm

@[simp] theorem toCols_colPieriTableau {ν : YoungDiagram} (col : List ℕ)
    (T : SemistandardYoungTableau ν) :
    (T.colPieriTableau col).toCols = Schensted.colPieri col T.toCols :=
  toCols_ofCols _ _ _

theorem isVerticalStrip_colPieriShape {ν : YoungDiagram} {col : List ℕ} (hcol : col.SortedLT)
    (T : SemistandardYoungTableau ν) : (T.colPieriShape col).IsVerticalStrip ν := by
  simpa [colPieriShape] using
    Schensted.isVerticalStrip_colShape_colPieri hcol T.isTableauCols_toCols

theorem content_colPieriTableau {ν : YoungDiagram} (col : List ℕ) (T : SemistandardYoungTableau ν)
    (a : ℕ) : (T.colPieriTableau col).content a = col.count a + T.content a := by
  rw [content_apply_eq_count_flatten_toCols, toCols_colPieriTableau,
    (Schensted.flatten_colPieri_perm col T.toCols).count_eq, List.count_append,
    ← content_apply_eq_count_flatten_toCols]

/-- Column Pieri insertion preserves alphabet bounds `< n` on `TauCeti.BoundedSSYT`. -/
def colPieriBounded {n : ℕ} {ν : YoungDiagram} (col : List ℕ) (hcol_lt : ∀ x ∈ col, x < n)
    (T : TauCeti.BoundedSSYT n ν) : TauCeti.BoundedSSYT n (T.1.colPieriShape col) :=
  ⟨T.1.colPieriTableau col, (bounded_iff_forall_mem_flatten_toCols _ n).mpr fun x hx ↦ by
    rw [toCols_colPieriTableau] at hx
    rcases List.mem_append.mp ((Schensted.flatten_colPieri_perm col T.1.toCols).mem_iff.mp hx)
      with hx | hx
    · exact hcol_lt x hx
    · exact (bounded_iff_forall_mem_flatten_toCols T.1 n).mp T.2 x hx⟩

/-- Reverse column Pieri extraction on `SemistandardYoungTableau` along a vertical strip removal
`μ / ν` specified by strictly increasing row indices `rs`. -/
def reverseColPieriTableau {μ ν : YoungDiagram} (rs : List ℕ) (hrs : rs.SortedLT)
    (T : SemistandardYoungTableau μ)
    (hstrip : ∀ i, ν.rowLen i + (if i ∈ rs then 1 else 0) = μ.rowLen i) :
    List ℕ × SemistandardYoungTableau ν :=
  let hrev := Schensted.colPieri_reverseColPieri T.isTableauCols_toCols hrs
    (by simpa using hstrip)
  ((Schensted.reverseColPieri rs T.toCols).1,
    ofCols (Schensted.reverseColPieri rs T.toCols).2
      (hrev.2.2.elim fun hcols' _ ↦ hcols')
      (fun j ↦ hrev.2.2.elim fun hcols' hrest ↦ by
        rw [← hcols'.colLen_colShape, hrest.1]))

@[simp] theorem reverseColPieriTableau_fst {μ ν : YoungDiagram} (rs : List ℕ) (hrs : rs.SortedLT)
    (T : SemistandardYoungTableau μ)
    (hstrip : ∀ i, ν.rowLen i + (if i ∈ rs then 1 else 0) = μ.rowLen i) :
    (T.reverseColPieriTableau rs hrs hstrip).1 =
      (Schensted.reverseColPieri rs T.toCols).1 := (rfl)

@[simp] theorem toCols_reverseColPieriTableau_snd {μ ν : YoungDiagram} (rs : List ℕ)
    (hrs : rs.SortedLT) (T : SemistandardYoungTableau μ)
    (hstrip : ∀ i, ν.rowLen i + (if i ∈ rs then 1 else 0) = μ.rowLen i) :
    (T.reverseColPieriTableau rs hrs hstrip).2.toCols =
      (Schensted.reverseColPieri rs T.toCols).2 := by
  dsimp only [reverseColPieriTableau]; exact toCols_ofCols _ _ _

theorem colPieriTableau_reverseColPieriTableau {μ ν : YoungDiagram} (rs : List ℕ)
    (hrs : rs.SortedLT) (T : SemistandardYoungTableau μ)
    (hstrip : ∀ i, ν.rowLen i + (if i ∈ rs then 1 else 0) = μ.rowLen i) :
    let res := T.reverseColPieriTableau rs hrs hstrip
    res.1.SortedLT ∧ res.1.length = rs.length ∧ res.2.colPieriShape res.1 = μ ∧
      (res.2.colPieriTableau res.1).toCols = T.toCols ∧
      Schensted.colPieriRows res.1 res.2.toCols = rs := by
  obtain ⟨hB, hlen, hcols', hsh', hpieri, hrows, -⟩ :=
    Schensted.colPieri_reverseColPieri T.isTableauCols_toCols hrs (by simpa using hstrip)
  refine ⟨hB, hlen, ?_, ?_, ?_⟩
  · simp only [colPieriShape, reverseColPieriTableau_fst, toCols_reverseColPieriTableau_snd]
    ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      List.IsTableauCols.mem_colShape, hpieri, length_getD_toCols, YoungDiagram.mem_iff_lt_colLen]
  · simp [hpieri]
  · simp [hrows]

/-- Reverse column Pieri extraction preserves alphabet bounds `< n` on `TauCeti.BoundedSSYT`. -/
def reverseColPieriBounded {n : ℕ} {μ ν : YoungDiagram} (rs : List ℕ) (hrs : rs.SortedLT)
    (T : TauCeti.BoundedSSYT n μ)
    (hstrip : ∀ i, ν.rowLen i + (if i ∈ rs then 1 else 0) = μ.rowLen i) :
    {B : List ℕ // B.SortedLT ∧ B.length = rs.length ∧ ∀ x ∈ B, x < n} ×
      TauCeti.BoundedSSYT n ν := by
  let res := T.1.reverseColPieriTableau rs hrs hstrip
  have hprops := T.1.colPieriTableau_reverseColPieriTableau rs hrs hstrip
  have hperm : (res.1 ++ res.2.toCols.flatten).Perm T.1.toCols.flatten := by
    have hp := Schensted.flatten_colPieri_perm res.1 res.2.toCols
    have heq : Schensted.colPieri res.1 res.2.toCols = T.1.toCols := by
      simpa [res] using hprops.2.2.2.1
    exact heq ▸ hp.symm
  have hT_lt := (bounded_iff_forall_mem_flatten_toCols T.1 n).mp T.2
  exact (⟨res.1, hprops.1, hprops.2.1,
      fun x hx ↦ hT_lt x (hperm.subset (List.mem_append_left _ hx))⟩,
    ⟨res.2, (bounded_iff_forall_mem_flatten_toCols res.2 n).mpr
      fun x hx ↦ hT_lt x (hperm.subset (List.mem_append_right _ hx))⟩)

end SemistandardYoungTableau
