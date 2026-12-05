/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Plactic.ColumnInsertion
public import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Chain
import TauCeti.Combinatorics.Young.VerticalStrip
import TauCeti.Data.List.GetD

/-!
# Schensted Column Bumping, Multi-Column Insertion, and Bumping Route Comparison

This module develops column-shape extensions for `List.IsTableauCols` (imported from
`PaperLib.Combinatorics.Plactic.ColumnInsertion`), reverse single-column bumping on top of
`Plactic.colBump`, added row indices and reverse column insertion at removable corners on top of
`Plactic.colInsertCols`, and the column-insertion bumping route comparison lemmas over an arbitrary
linearly ordered alphabet. All results hold under standard Lean axioms.

## Main declarations

- `YoungDiagram.addFirstCol`: prepends a new leftmost column to a Young diagram.
- `List.IsTableauCols.colShape`, `List.IsTableauCols.length_getD_succ_le`,
  `List.IsTableauCols.isColLeft_getD_of_le`, `List.IsTableauCols.length_le_headD_of_mem`:
  column-shape Young diagram and column-order extension API for `List.IsTableauCols`.
- `Plactic.colBump_append_of_snd_eq_some`, `Schensted.reverseColBump`: right-append lemma for
  `Plactic.colBump` and reverse single-column bumping.
- `Schensted.colInsertRow`, `Schensted.reverseColInsert`: added row index for
  `Plactic.colInsertCols` and reverse column insertion at removable corners.
- `Schensted.colInsertRow_lt_of_lt`, `Schensted.colInsertRow_le_of_ge`,
  `Schensted.colInsertRow_lt_iff`: column-insertion bumping route comparison lemmas.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press, 1997, Sections 1.1, 2.2, and
  Appendix A.2.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203, 2001.
-/

public section

namespace YoungDiagram

private theorem eq_of_forall_lt_iff {a b : ℕ} (h : ∀ i, i < a ↔ i < b) : a = b :=
  le_antisymm (not_lt.mp fun hlt ↦ lt_irrefl b ((h b).mp hlt))
    (not_lt.mp fun hlt ↦ lt_irrefl a ((h a).mpr hlt))

/-- Prepend a new column `0` of height `max l (μ.colLen 0)` to the left of `μ`, shifting all
existing cells `(i, j) ∈ μ` one column to the right to `(i, j + 1)`. When `μ.colLen 0 ≤ l`,
column `0` has exact height `l`. -/
@[expose] def addFirstCol (μ : YoungDiagram) (l : ℕ) : YoungDiagram where
  cells := Finset.range (max l (μ.colLen 0)) ×ˢ {0} ∪
    μ.cells.map ⟨fun c ↦ (c.1, c.2 + 1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2⟩
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
    simp only [Finset.coe_union, Finset.coe_product, Finset.coe_range, Finset.coe_singleton,
      Finset.coe_map, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_singleton_iff,
      Set.mem_image, Finset.mem_coe, mem_cells] at hcell ⊢
    rcases hcell with ⟨hi₂, rfl⟩ | ⟨⟨a, b⟩, hab, hEq⟩
    · obtain rfl : j₁ = 0 := Nat.eq_zero_of_le_zero hj; exact Or.inl ⟨hi.trans_lt hi₂, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; cases j₁ with
      | zero =>
        exact Or.inl ⟨(mem_iff_lt_colLen.mp (μ.up_left_mem hi (Nat.zero_le b) hab)).trans_le
          (le_max_right l (μ.colLen 0)), rfl⟩
      | succ k => exact Or.inr ⟨(i₁, k), μ.up_left_mem hi (Nat.le_of_succ_le_succ hj) hab, rfl⟩

/-- Definitional cell characterization of `YoungDiagram.addFirstCol`. -/
theorem addFirstCol_def (μ : YoungDiagram) (l : ℕ) :
    (μ.addFirstCol l).cells =
      Finset.range (max l (μ.colLen 0)) ×ˢ {0} ∪
        μ.cells.map ⟨fun c ↦ (c.1, c.2 + 1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
          simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2⟩ := rfl

theorem mem_addFirstCol {μ : YoungDiagram} {l i j : ℕ} :
    (i, j) ∈ μ.addFirstCol l ↔
      (j = 0 ∧ i < max l (μ.colLen 0)) ∨ ∃ k, j = k + 1 ∧ (i, k) ∈ μ := by
  simp only [← mem_cells, addFirstCol, Finset.mem_union, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton, Finset.mem_map, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro (⟨hi, rfl⟩ | ⟨a, b, hab, hEq⟩)
    · exact Or.inl ⟨rfl, hi⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact Or.inr ⟨b, rfl, hab⟩
  · rintro (⟨rfl, hi⟩ | ⟨k, rfl, hik⟩)
    · exact Or.inl ⟨hi, rfl⟩
    · exact Or.inr ⟨i, k, hik, rfl⟩

@[simp] theorem mem_addFirstCol_zero {μ : YoungDiagram} {l i : ℕ} :
    (i, 0) ∈ μ.addFirstCol l ↔ i < max l (μ.colLen 0) := by simp [mem_addFirstCol]

@[simp] theorem mem_addFirstCol_succ {μ : YoungDiagram} {l i j : ℕ} :
    (i, j + 1) ∈ μ.addFirstCol l ↔ (i, j) ∈ μ := by simp [mem_addFirstCol]

private theorem rowLen_addFirstCol_max (μ : YoungDiagram) (l i : ℕ) :
    (μ.addFirstCol l).rowLen i = μ.rowLen i + if i < max l (μ.colLen 0) then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_; rw [← mem_iff_lt_rowLen]
  by_cases hi : i < max l (μ.colLen 0)
  · cases j with
    | zero => simp [hi]
    | succ k => rw [mem_addFirstCol_succ, mem_iff_lt_rowLen]; simp [hi]
  · have h0 : μ.rowLen i = 0 :=
      rowLen_eq_zero_of_colLen_le ((le_max_right l (μ.colLen 0)).trans (not_lt.mp hi))
    cases j with
    | zero => simp [hi, h0]
    | succ k => rw [mem_addFirstCol_succ, mem_iff_lt_rowLen]; simp [hi, h0]

@[simp] theorem rowLen_addFirstCol {μ : YoungDiagram} {l : ℕ} (hl : μ.colLen 0 ≤ l) (i : ℕ) :
    (μ.addFirstCol l).rowLen i = μ.rowLen i + if i < l then 1 else 0 := by
  rw [rowLen_addFirstCol_max, max_eq_left hl]

@[simp] theorem colLen_zero_addFirstCol {μ : YoungDiagram} {l : ℕ} (hl : μ.colLen 0 ≤ l) :
    (μ.addFirstCol l).colLen 0 = l :=
  eq_of_forall_lt_iff fun i ↦ by rw [← mem_iff_lt_colLen, mem_addFirstCol_zero, max_eq_left hl]

@[simp] theorem colLen_succ_addFirstCol (μ : YoungDiagram) (l j : ℕ) :
    (μ.addFirstCol l).colLen (j + 1) = μ.colLen j :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_addFirstCol_succ, mem_iff_lt_colLen]

@[simp] theorem card_addFirstCol {μ : YoungDiagram} {l : ℕ} (hl : μ.colLen 0 ≤ l) :
    (μ.addFirstCol l).card = μ.card + l := by
  have hdisj : Disjoint (Finset.range (max l (μ.colLen 0)) ×ˢ ({0} : Finset ℕ))
      (μ.cells.map ⟨fun c ↦ (c.1, c.2 + 1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2⟩) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_singleton] at h₁
    simp only [Finset.mem_map, Prod.exists] at h₂
    obtain ⟨_, _, _, hEq⟩ := h₂; obtain ⟨_, hEq2⟩ := Prod.mk.inj hEq; omega
  change ((μ.addFirstCol l).cells).card = μ.cells.card + l; dsimp only [addFirstCol]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_range,
    Finset.card_singleton, Finset.card_map, max_eq_left hl, mul_one, add_comm]

end YoungDiagram

namespace List
variable {α : Type*}

section TableauCols
variable [Preorder α]

/-- Each column of a column tableau is at most as long as the column immediately to its left. -/
theorem IsTableauCols.length_getD_succ_le {cols : List (List α)} (h : IsTableauCols cols)
    (j : ℕ) : (cols.getD (j + 1) []).length ≤ (cols.getD j []).length :=
  (h.isColLeft_getD j).length_le

/-- Any column of a column tableau sits weakly to the left of every column further right. -/
theorem IsTableauCols.isColLeft_getD_of_le {cols : List (List α)} (h : IsTableauCols cols)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) : (cols.getD j₁ []).IsColLeft (cols.getD j₂ []) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  induction d with
  | zero => exact ⟨le_rfl, fun _ _ _ ↦ le_rfl⟩
  | succ d ih => exact ih.trans (h.isColLeft_getD (j₁ + d))

/-- Every column in a column tableau has length at most that of the leftmost column. -/
theorem IsTableauCols.length_le_headD_of_mem {cols : List (List α)} (h : IsTableauCols cols)
    {c : List α} (hc : c ∈ cols) : c.length ≤ (cols.headD []).length := by
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem hc
  have hlen := (h.isColLeft_getD_of_le (Nat.zero_le j)).length_le
  rw [getD_eq_getElem _ _ hj] at hlen
  cases cols with | nil => simp at hj | cons _ _ => exact hlen

/-- The Young diagram determined by a list of tableau columns, obtained as the transpose of the
diagram whose row lengths are the column lengths of `cols`. -/
@[expose] def IsTableauCols.colShape {cols : List (List α)} (h : IsTableauCols cols) :
    YoungDiagram :=
  (YoungDiagram.ofRowLens (cols.map List.length) h.sortedGE_map_length).transpose

/-- Definitional unfolding of `List.IsTableauCols.colShape`. -/
theorem IsTableauCols.colShape_def {cols : List (List α)} (h : IsTableauCols cols) :
    h.colShape =
      (YoungDiagram.ofRowLens (cols.map List.length) h.sortedGE_map_length).transpose := rfl

@[simp] theorem IsTableauCols.mem_colShape {cols : List (List α)} (h : IsTableauCols cols)
    {i j : ℕ} : (i, j) ∈ h.colShape ↔ i < (cols.getD j []).length := by
  simp only [colShape, YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_ofRowLens,
    length_map, getElem_map]; by_cases hj : j < cols.length <;> simp [hj]

@[simp] theorem IsTableauCols.colLen_colShape {cols : List (List α)} (h : IsTableauCols cols)
    (j : ℕ) : h.colShape.colLen j = (cols.getD j []).length :=
  le_antisymm
    (not_lt.mp fun hlt ↦ lt_irrefl _ (h.mem_colShape.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)))
    (not_lt.mp fun hlt ↦ lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (h.mem_colShape.mpr hlt)))

@[simp] theorem IsTableauCols.colShape_nil : (isTableauCols_nil (α := α)).colShape = ⊥ := by
  ext ⟨i, j⟩; simp

private theorem IsTableauCols.colLen_zero_tail_le {col : List α} {cols : List (List α)}
    (h : IsTableauCols (col :: cols)) : h.tail.colShape.colLen 0 ≤ col.length := by
  obtain ⟨-, -, hleft, hcols⟩ := isTableauCols_cons.mp h; rw [hcols.colLen_colShape]
  cases cols with | nil => simp | cons _ _ => exact hleft.length_le

theorem IsTableauCols.colShape_cons {col : List α} {cols : List (List α)}
    (h : IsTableauCols (col :: cols)) : h.colShape = h.tail.colShape.addFirstCol col.length := by
  ext ⟨i, j⟩; cases j with
  | zero =>
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, h.mem_colShape,
      YoungDiagram.mem_addFirstCol_zero, max_eq_left h.colLen_zero_tail_le]; simp
  | succ j => simp [YoungDiagram.mem_addFirstCol_succ]

@[simp] theorem IsTableauCols.rowLen_colShape {cols : List (List α)} (h : IsTableauCols cols)
    (i : ℕ) : h.colShape.rowLen i = cols.countP (fun c ↦ i < c.length) := by
  induction cols with
  | nil => simp
  | cons _ _ ih =>
    rw [h.colShape_cons, YoungDiagram.rowLen_addFirstCol h.colLen_zero_tail_le, ih h.tail,
      countP_cons]; simp

@[simp] theorem IsTableauCols.card_colShape {cols : List (List α)} (h : IsTableauCols cols) :
    h.colShape.card = cols.flatten.length := by
  induction cols with
  | nil => simp
  | cons _ _ ih =>
    rw [h.colShape_cons, YoungDiagram.card_addFirstCol h.colLen_zero_tail_le, ih h.tail,
      flatten_cons, length_append, add_comm]
end TableauCols
end List

namespace Plactic
variable {α : Type*} [LinearOrder α]

/-- If `Plactic.colBump x col` bumps `y`, appending `after` at the bottom of `col` does not
affect the bumped entry and appends `after` to the updated column. -/
theorem colBump_append_of_snd_eq_some {x y : α} {col : List α} (h : (colBump x col).2 = some y)
    (after : List α) : colBump x (col ++ after) = ((colBump x col).1 ++ after, some y) := by
  induction col with
  | nil => simp at h
  | cons z _ _ => rcases le_or_gt x z with _ | _ <;> simp_all

end Plactic

namespace Schensted
open Plactic
variable {α : Type*} [LinearOrder α]

/-- Reverse single-column bump: replace the last entry `x ≤ y` in `col` by `y` and return
`some x`, or prepend `y` and return `none` when every entry of `col` is strictly greater than
`y`. -/
@[expose] def reverseColBump (y : α) (col : List α) : List α × Option α :=
  let res := colBump (α := OrderDual α) (OrderDual.toDual y) (col.reverse.map OrderDual.toDual)
  ((res.1.map OrderDual.ofDual).reverse, res.2.map OrderDual.ofDual)

/-- Definitional unfolding of `Schensted.reverseColBump`. -/
theorem reverseColBump_def (y : α) (col : List α) :
    reverseColBump y col =
      let res := colBump (α := OrderDual α) (OrderDual.toDual y) (col.reverse.map OrderDual.toDual)
      ((res.1.map OrderDual.ofDual).reverse, res.2.map OrderDual.ofDual) := rfl

@[simp] theorem reverseColBump_nil (y : α) : reverseColBump y [] = ([y], none) := by
  simp [reverseColBump]

@[simp] theorem reverseColBump_snd_eq_none_iff (y : α) (col : List α) :
    (reverseColBump y col).2 = none ↔ ∀ z ∈ col, y < z := by
  simp [reverseColBump, colBump_snd_eq_none_iff]

theorem reverseColBump_of_forall_gt (y : α) (col : List α) (h : ∀ z ∈ col, y < z) :
    reverseColBump y col = (y :: col, none) := by
  have hd : ∀ z ∈ col.reverse.map OrderDual.toDual, z < OrderDual.toDual y := by simpa using h
  dsimp only [reverseColBump]; rw [colBump_of_forall_lt _ _ hd]; simp [List.map_reverse]

theorem reverseColBump_eq_some_iff (x y : α) (col result : List α) :
    reverseColBump y col = (result, some x) ↔
      ∃ before after, col = before ++ x :: after ∧ result = before ++ y :: after ∧
        (∀ z ∈ after, y < z) ∧ x ≤ y := by
  constructor
  · intro h
    have hs : (colBump (OrderDual.toDual y) (col.reverse.map OrderDual.toDual)).2 =
        some (OrderDual.toDual x) := by simpa [reverseColBump] using congrArg Prod.snd h
    obtain ⟨after, before, hr, hout, hlt, hxy⟩ :=
      (colBump_eq_some_iff (α := OrderDual α) (OrderDual.toDual y)
        (OrderDual.toDual x) _ _).mp (Prod.ext rfl hs)
    refine ⟨before.reverse.map OrderDual.ofDual, after.reverse.map OrderDual.ofDual,
      ?_, ?_, by simpa using hlt, hxy⟩
    · simpa [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]
        using congrArg (fun l ↦ (l.map OrderDual.ofDual).reverse) hr
    · have hf := congrArg Prod.fst h; dsimp only [reverseColBump] at hf
      have he := congrArg (fun l : List (OrderDual α) ↦ (l.map OrderDual.ofDual).reverse) hout
      simpa [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]
        using hf.symm.trans he
  · rintro ⟨before, after, rfl, rfl, hlt, hxy⟩
    have hd : ∀ z ∈ after.reverse.map OrderDual.toDual, z < OrderDual.toDual y := by
      simpa using hlt
    simp only [reverseColBump, List.reverse_append, List.reverse_cons, List.map_append,
      List.map_cons, List.singleton_append, List.append_assoc]
    rw [colBump_append _ _ _ hd, colBump_cons_of_le (α := OrderDual α)
      (x := OrderDual.toDual y) (y := OrderDual.toDual x) _ hxy]
    simp [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]

theorem reverseColBump_append_singleton_of_le {y z : α} (col : List α) (h : z ≤ y) :
    reverseColBump y (col ++ [z]) = (col ++ [y], some z) :=
  (reverseColBump_eq_some_iff z y (col ++ [z]) (col ++ [y])).mpr ⟨col, [], rfl, rfl, by simp, h⟩

theorem reverseColBump_append_singleton_of_gt {y z : α} (col : List α) (h : y < z) :
    reverseColBump y (col ++ [z]) =
      ((reverseColBump y col).1 ++ [z], (reverseColBump y col).2) := by
  cases hs : (reverseColBump y col).2 with
  | none =>
    have hgt := (reverseColBump_snd_eq_none_iff y col).mp hs
    rw [reverseColBump_of_forall_gt y col hgt,
      reverseColBump_of_forall_gt y (col ++ [z]) (fun w hw ↦
        (List.mem_append.mp hw).elim (hgt w) fun hw' ↦ (List.mem_singleton.mp hw') ▸ h)]
    simp
  | some x =>
    obtain ⟨before, after, rfl, hout, hgt, hxy⟩ :=
      (reverseColBump_eq_some_iff x y col (reverseColBump y col).1).mp (Prod.ext rfl hs)
    rw [hout, List.append_assoc, List.cons_append]
    simpa [List.append_assoc] using
      (reverseColBump_eq_some_iff x y (before ++ x :: (after ++ [z]))
        (before ++ y :: (after ++ [z]))).mpr ⟨before, after ++ [z], rfl, rfl,
          fun w hw ↦ (List.mem_append.mp hw).elim (hgt w) fun hw' ↦
            (List.mem_singleton.mp hw') ▸ h, hxy⟩

theorem exists_set_of_reverseColBump_snd_eq_some {x y : α} {col : List α}
    (h : (reverseColBump y col).2 = some x) :
    ∃ d, ∃ hd : d < col.length, (reverseColBump y col).1 = col.set d y ∧ col[d] = x ∧
      (∀ (i : ℕ) (hi : i < col.length), d < i → y < col[i]) ∧ x ≤ y := by
  obtain ⟨before, after, hcol, hres, hgt, hxy⟩ :=
    (reverseColBump_eq_some_iff x y col (reverseColBump y col).1).mp (Prod.ext rfl h)
  rw [hres]; subst hcol
  refine ⟨before.length, by simp, by simp, by simp, fun i _ hdi ↦ ?_, hxy⟩
  rw [List.getElem_append_right hdi.le]
  simp only [List.getElem_cons, show i - before.length ≠ 0 by omega, ↓reduceDIte]
  exact hgt _ (List.getElem_mem _)

theorem reverseColBump_perm (y : α) (col : List α) :
    ((reverseColBump y col).1 ++ (reverseColBump y col).2.toList).Perm (y :: col) := by
  dsimp only [reverseColBump]
  refine ((List.reverse_perm _).append_right _).trans
    (List.Perm.trans ?_ ((List.reverse_perm col).cons y))
  simpa [Option.toList_map] using
    (colBump_perm (OrderDual.toDual y) (col.reverse.map OrderDual.toDual)).map OrderDual.ofDual

theorem length_reverseColBump (y : α) (col : List α) :
    (reverseColBump y col).1.length + (reverseColBump y col).2.toList.length =
      col.length + 1 := by simpa using (reverseColBump_perm y col).length_eq

theorem sortedLT_reverseColBump (y : α) {col : List α} (hcol : col.SortedLT) :
    (reverseColBump y col).1.SortedLT := by
  cases hs : (reverseColBump y col).2 with
  | none =>
    rw [reverseColBump_of_forall_gt y col ((reverseColBump_snd_eq_none_iff y col).mp hs)]
    rw [List.sortedLT_iff_pairwise] at hcol ⊢
    exact List.pairwise_cons.mpr ⟨(reverseColBump_snd_eq_none_iff y col).mp hs, hcol⟩
  | some x =>
    obtain ⟨before, after, rfl, hout, hgt, hxy⟩ :=
      (reverseColBump_eq_some_iff x y _ (reverseColBump y _).1).mp (Prod.ext rfl hs)
    rw [hout]; rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hcol ⊢
    exact ⟨hcol.1, ⟨hgt, hcol.2.1.2⟩, fun z hz w hw ↦
      (List.mem_cons.mp hw).elim
        (fun h ↦ h ▸ lt_of_lt_of_le (hcol.2.2 z hz x List.mem_cons_self) hxy)
        fun hw' ↦ lt_trans (lt_of_lt_of_le (hcol.2.2 z hz x List.mem_cons_self) hxy) (hgt w hw')⟩

/-- `reverseColBump` undoes a forward `Plactic.colBump` on any strictly increasing column. -/
theorem reverseColBump_colBump {x y : α} {col : List α} (hcol : col.SortedLT)
    (hb : (colBump x col).2 = some y) :
    reverseColBump y (colBump x col).1 = (col, some x) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (colBump_eq_some_iff x y _ (colBump x _).1).mp (Prod.ext rfl hb)
  rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hcol
  exact (reverseColBump_eq_some_iff x y _ _).mpr ⟨before, after, hout, rfl, hcol.2.1.1, hxy⟩

/-- `Plactic.colBump` undoes a `reverseColBump` on any strictly increasing column. -/
theorem colBump_reverseColBump {x y : α} {col : List α} (hcol : col.SortedLT)
    (hb : (reverseColBump y col).2 = some x) :
    colBump x (reverseColBump y col).1 = (col, some y) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (reverseColBump_eq_some_iff x y _ (reverseColBump y _).1).mp (Prod.ext rfl hb)
  rw [List.sortedLT_iff_pairwise, List.pairwise_append] at hcol
  exact (colBump_eq_some_iff x y _ _).mpr
    ⟨before, after, hout, rfl, fun z hz ↦ hcol.2.2 z hz x (by simp), hxy⟩

/-- The `0`-indexed row in which `Plactic.colInsertCols x cols` adds its new cell. -/
def colInsertRow (x : α) : List (List α) → ℕ
  | [] => 0
  | col :: cols => (colBump x col).2.elim col.length (colInsertRow · cols)

/-- Definitional unfolding of `Schensted.colInsertRow`. -/
theorem colInsertRow_def (x : α) (cols : List (List α)) :
    colInsertRow x cols = match cols with
      | [] => 0
      | col :: cols => (colBump x col).2.elim col.length (colInsertRow · cols) := by
  cases cols <;> rfl

@[simp] theorem colInsertRow_nil (x : α) : colInsertRow x [] = 0 := (rfl)

theorem colInsertRow_cons (x : α) (col : List α) (cols : List (List α)) :
    colInsertRow x (col :: cols) =
      (colBump x col).2.elim col.length (colInsertRow · cols) := (rfl)

theorem colInsertRow_cons_of_eq_none {x : α} {col : List α} (cols : List (List α))
    (h : (colBump x col).2 = none) :
    colInsertRow x (col :: cols) = col.length := by simp [colInsertRow, h]

theorem colInsertRow_cons_of_eq_some {x y : α} {col : List α} (cols : List (List α))
    (h : (colBump x col).2 = some y) :
    colInsertRow x (col :: cols) = colInsertRow y cols := by simp [colInsertRow, h]

/-- Row `colInsertRow x cols` grows by one cell under `Plactic.colInsertCols x cols`, while every
other row keeps its length. -/
theorem countP_lt_length_colInsert (x : α) (cols : List (List α)) (i : ℕ) :
    (colInsertCols x cols).countP (fun c ↦ i < c.length) =
      cols.countP (fun c ↦ i < c.length) + if i = colInsertRow x cols then 1 else 0 := by
  induction cols generalizing x with
  | nil =>
    simp only [colInsertCols_nil, colInsertRow_nil, List.countP_cons, List.countP_nil,
      List.length_singleton, Nat.zero_add]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, show ¬ i < 1 by omega]
  | cons col cols ih =>
    have hl := length_colBump x col
    cases h : (colBump x col).2 with
    | none =>
      rw [h] at hl; simp only [Option.toList_none, List.length_nil, Nat.add_zero] at hl
      rw [colInsertCols_cons_of_eq_none cols h, colInsertRow_cons_of_eq_none cols h,
        List.countP_cons, List.countP_cons, hl]
      rcases lt_trichotomy i col.length with hlt | rfl | hgt
      · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne]
      · simp
      · simp [not_lt_of_gt hgt, show ¬ col.length + 1 > i by omega, hgt.ne']
    | some y =>
      rw [h] at hl; simp only [Option.toList_some, List.length_singleton, add_left_inj] at hl
      rw [colInsertCols_cons_of_eq_some cols h, colInsertRow_cons_of_eq_some cols h,
        List.countP_cons, List.countP_cons, hl, ih y]; omega

private theorem colInsertRow_le_of_colLeft_bump {y : α} {col : List α} {cols : List (List α)}
    (hcols : cols.IsTableauCols) (hleft : col.IsColLeft (cols.headD []))
    {idx : ℕ} (hidx : idx < col.length) (hy : col[idx] = y) : colInsertRow y cols ≤ idx := by
  induction cols generalizing col y idx with
  | nil => simp
  | cons col₁ cols₁ ih =>
    obtain ⟨-, -, hleft₁, hcols₁⟩ := List.isTableauCols_cons.mp hcols
    simp only [List.headD_cons] at hleft
    cases hb₁ : (colBump y col₁).2 with
    | none =>
      rw [colInsertRow_cons_of_eq_none cols₁ hb₁]
      have hlt := (colBump_snd_eq_none_iff y col₁).mp hb₁
      by_contra! hcon
      exact absurd (hlt _ (List.getElem_mem hcon))
        (not_lt.mpr (hy ▸ hleft.getElem_le idx hidx hcon))
    | some w =>
      obtain ⟨idx', hidx', -, hcol₁_idx', hpre', -⟩ := exists_set_of_colBump_snd_eq_some hb₁
      have hle_idx : idx' ≤ idx := by
        by_contra! hcon
        exact absurd (hpre' idx hcon)
          (not_lt.mpr (hy ▸ hleft.getElem_le idx hidx (hcon.trans hidx')))
      rw [colInsertRow_cons_of_eq_some cols₁ hb₁]
      exact (ih hcols₁ hleft₁ hidx' hcol₁_idx').trans hle_idx

/-- **Bumping route direction**: if `Plactic.colBump x col` bumps `y = col[idx]` out of the first
column of a tableau `col :: cols`, then `colInsertRow x (col :: cols) ≤ idx`. -/
theorem colInsertRow_cons_le_of_colBump_eq_some {x y : α} {col : List α} {cols : List (List α)}
    (h : (col :: cols).IsTableauCols) (hb : (colBump x col).2 = some y) {idx : ℕ}
    (hidx : idx < col.length) (hy : col[idx] = y) : colInsertRow x (col :: cols) ≤ idx := by
  obtain ⟨-, -, hleft, hcols⟩ := List.isTableauCols_cons.mp h
  rw [colInsertRow_cons_of_eq_some cols hb]
  exact colInsertRow_le_of_colLeft_bump hcols hleft hidx hy

/-- Reverse column insertion from the rightmost cell of row `r`: if row `r` extends into the
columns to the right of the first column, recursively reverse-insert in `cols` and reverse-bump
the ejected letter through `col`; otherwise remove the bottom entry of `col` when `col` ends at
row `r`. -/
def reverseColInsert (r : ℕ) : List (List α) → List (List α) × Option α
  | [] => ([], none)
  | col :: cols =>
    if r < (cols.headD []).length then
      let res := reverseColInsert r cols
      res.2.elim (col :: res.1, none) fun y ↦
        let b := reverseColBump y col; (b.1 :: res.1, b.2)
    else if col.length = r + 1 then
      (if col.dropLast = [] then cols else col.dropLast :: cols, col.getLast?)
    else (col :: cols, none)

/-- Definitional unfolding of `Schensted.reverseColInsert`. -/
theorem reverseColInsert_def (r : ℕ) (cols : List (List α)) :
    reverseColInsert r cols = match cols with
      | [] => ([], none)
      | col :: cols =>
        if r < (cols.headD []).length then
          let res := reverseColInsert r cols
          res.2.elim (col :: res.1, none) fun y ↦
            let b := reverseColBump y col; (b.1 :: res.1, b.2)
        else if col.length = r + 1 then
          (if col.dropLast = [] then cols else col.dropLast :: cols, col.getLast?)
        else (col :: cols, none) := by
  cases cols <;> rfl

@[simp] theorem reverseColInsert_nil (r : ℕ) :
    reverseColInsert r ([] : List (List α)) = ([], none) := (rfl)

theorem reverseColInsert_cons (r : ℕ) (col : List α) (cols : List (List α)) :
    reverseColInsert r (col :: cols) =
      if r < (cols.headD []).length then
        let res := reverseColInsert r cols
        res.2.elim (col :: res.1, none) fun y ↦
          let b := reverseColBump y col; (b.1 :: res.1, b.2)
      else if col.length = r + 1 then
        (if col.dropLast = [] then cols else col.dropLast :: cols, col.getLast?)
      else (col :: cols, none) := (rfl)

/-- Reverse column insertion undoes forward `Plactic.colInsertCols` on any `List.IsTableauCols`. -/
theorem reverseColInsert_colInsert (x : α) {cols : List (List α)} (h : cols.IsTableauCols) :
    reverseColInsert (colInsertRow x cols) (colInsertCols x cols) = (cols, some x) := by
  induction cols generalizing x with
  | nil => simp [reverseColInsert]
  | cons col cols ih =>
    obtain ⟨hne, hs, hleft, hcols⟩ := List.isTableauCols_cons.mp h
    cases hb : (colBump x col).2 with
    | none =>
      have hlt := (colBump_snd_eq_none_iff x col).mp hb
      have hnotlt : ¬ col.length < (cols.headD []).length := not_lt.mpr hleft.length_le
      rw [colInsertCols_cons_of_eq_none cols hb, colInsertRow_cons_of_eq_none cols hb,
        colBump_of_forall_lt x col hlt]
      simp only [reverseColInsert, hnotlt, ↓reduceIte]; simp [hne]
    | some y =>
      have htab' : (colInsertCols y cols).IsTableauCols := hcols.colInsertCols y
      have hpos : 0 < (colInsertCols y cols).countP (fun c ↦ colInsertRow y cols < c.length) := by
        rw [countP_lt_length_colInsert, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; omega
      obtain ⟨c, hc_mem, hc_lt⟩ := List.countP_pos_iff.mp hpos
      have hr_lt : colInsertRow y cols < ((colInsertCols y cols).headD []).length :=
        (decide_eq_true_eq.mp hc_lt).trans_le (htab'.length_le_headD_of_mem hc_mem)
      rw [colInsertCols_cons_of_eq_some cols hb, colInsertRow_cons_of_eq_some cols hb]
      simp only [reverseColInsert, hr_lt, ↓reduceIte, ih y hcols, Option.elim_some]
      simp [reverseColBump_colBump hs hb]

private structure ColReverseStep (L L' : List α) (c : ℕ) (hc : c < L.length) : Prop where
  length_le : L'.length ≤ L.length
  getElem_le : ∀ (i : ℕ) (h₁ : i < L.length) (h₂ : i < L'.length), L[i] ≤ L'[i]
  getElem_ge_of_le : ∀ (j : ℕ) (h₂ : j < L'.length), c ≤ j → L[c] ≤ L'[j]

private theorem colReverseStep_reverseColBump {L R R' : List α} {c : ℕ} {hc : c < R.length}
    (hLR : L.IsColLeft R) (hstep : ColReverseStep R R' c hc) :
    ∃ d, ∃ hd : d < L.length, c ≤ d ∧ (reverseColBump R[c] L).2 = some L[d] ∧
      (reverseColBump R[c] L).1.IsColLeft R' ∧
      ColReverseStep L (reverseColBump R[c] L).1 d hd := by
  have hcL : c < L.length := hc.trans_le hLR.length_le
  have hsome : (reverseColBump R[c] L).2 ≠ none := by
    rw [ne_eq, reverseColBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall _ (List.getElem_mem hcL)) (not_lt.mpr (hLR.getElem_le c hcL hc))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨d, hd, hL', hLd, hpost, hxy⟩ := exists_set_of_reverseColBump_snd_eq_some hx
  have hcd : c ≤ d := by
    by_contra! hcon; exact absurd (hpost c hcL hcon) (not_lt.mpr (hLR.getElem_le c hcL hc))
  refine ⟨d, hd, hcd, by rw [hx, hLd], ?_, ?_⟩
  · rw [hL']; refine ⟨by simpa using hstep.length_le.trans hLR.length_le, fun i hl hr ↦ ?_⟩
    simp only [List.length_set] at hl; rw [List.getElem_set]; split_ifs with hdi
    · subst hdi; exact hstep.getElem_ge_of_le d hr hcd
    · exact (hLR.getElem_le i hl (hr.trans_le hstep.length_le)).trans
        (hstep.getElem_le i (hr.trans_le hstep.length_le) hr)
  · rw [hL']; refine ⟨by simp, fun i _ _ ↦ ?_, fun j h₂ _ ↦ ?_⟩
    · rw [List.getElem_set]; split_ifs with hdi
      · subst hdi; exact hLd ▸ hxy
      · exact le_rfl
    · simp only [List.length_set] at h₂; rw [List.getElem_set]; split_ifs
      · exact hLd ▸ hxy
      · exact hLd ▸ hxy.trans (hpost j h₂ (by omega)).le

private theorem exists_reverseColInsert_of_isTableauCols {r : ℕ} {cols : List (List α)}
    (h : cols.IsTableauCols)
    (hk : cols.countP (fun c ↦ r + 1 < c.length) < cols.countP (fun c ↦ r < c.length)) :
    ∃ d, ∃ hd : d < (cols.headD []).length, r ≤ d ∧
      (reverseColInsert r cols).2 = some (cols.headD [])[d] ∧
      (reverseColInsert r cols).1.IsTableauCols ∧
      ColReverseStep (cols.headD []) ((reverseColInsert r cols).1.headD []) d hd ∧
      colInsertCols (cols.headD [])[d] (reverseColInsert r cols).1 = cols ∧
      colInsertRow (cols.headD [])[d] (reverseColInsert r cols).1 = r := by
  induction cols with
  | nil => simp at hk
  | cons col cols ih =>
    obtain ⟨hne, hs, hleft, hcols⟩ := List.isTableauCols_cons.mp h; simp only [List.headD_cons]
    by_cases hr : r < (cols.headD []).length
    · have hk' : cols.countP (fun c ↦ r + 1 < c.length) < cols.countP (fun c ↦ r < c.length) := by
        cases cols with
        | nil => simp at hr
        | cons col₁ cols₁ =>
          simp only [List.headD_cons] at hr hleft; simp only [List.countP_cons] at hk ⊢
          have hmono : cols₁.countP (fun c ↦ r + 1 < c.length) ≤
              cols₁.countP (fun c ↦ r < c.length) :=
            List.countP_mono_left fun c _ hc ↦ by simp only [decide_eq_true_eq] at hc ⊢; omega
          by_cases hr1 : r + 1 < col₁.length
          · have hrcol1 : r + 1 < col.length := hr1.trans_le hleft.length_le
            have hrcol : r < col.length := by omega
            simp only [decide_eq_true_eq, hrcol1, ↓reduceIte, hrcol, hr1, hr] at hk ⊢; omega
          · simp only [decide_eq_true_eq, hr1, ↓reduceIte, hr]; omega
      obtain ⟨c, hc, hrc, hret, htab, hstep, hins, hidx⟩ := ih hcols hk'
      obtain ⟨d, hd, hcd, hx, hL', hstep'⟩ := colReverseStep_reverseColBump hleft hstep
      have hb := colBump_reverseColBump hs hx
      have hne' : (reverseColBump (cols.headD [])[c] col).1 ≠ [] := by
        intro h0; have hl := length_reverseColBump (cols.headD [])[c] col; rw [h0, hx] at hl
        simp only [List.length_nil, Option.toList_some, List.length_singleton, Nat.zero_add] at hl
        exact hne (List.length_eq_zero_iff.mp (by omega))
      simp only [reverseColInsert, hr, ↓reduceIte, hret, Option.elim_some]
      exact ⟨d, hd, hrc.trans hcd, hx,
        List.isTableauCols_cons.mpr ⟨hne', sortedLT_reverseColBump _ hs, hL', htab⟩, hstep',
        by rw [colInsertCols_cons_of_eq_some _ (by rw [hb]), hb, hins],
        by rw [colInsertRow_cons_of_eq_some _ (by rw [hb]), hidx]⟩
    · have hcols_zero : cols.countP (fun c ↦ r < c.length) = 0 :=
        List.countP_eq_zero.mpr fun c hc ↦ by
          simp [not_lt.mpr ((hcols.length_le_headD_of_mem hc).trans (not_lt.mp hr))]
      have hcols_zero1 : cols.countP (fun c ↦ r + 1 < c.length) = 0 :=
        List.countP_eq_zero.mpr fun c hc ↦ by
          simp [not_lt.mpr (((hcols.length_le_headD_of_mem hc).trans (not_lt.mp hr)).trans
            (Nat.le_succ r))]
      simp only [List.countP_cons, hcols_zero, hcols_zero1, Nat.zero_add,
        decide_eq_true_eq] at hk
      have hlen_eq : col.length = r + 1 := by split_ifs at hk <;> omega
      have hlast : col.dropLast ++ [col[r]'(by omega)] = col := by
        simpa [hlen_eq, List.getLast_eq_getElem] using List.dropLast_concat_getLast hne
      have hlt_all : ∀ z ∈ col.dropLast, z < col[r]'(by omega) := by
        have hs' := hs; rw [← hlast, List.sortedLT_iff_pairwise, List.pairwise_append] at hs'
        exact fun z hz ↦ hs'.2.2 z hz _ List.mem_cons_self
      simp only [reverseColInsert, hr, ↓reduceIte, hlen_eq]
      refine ⟨r, by omega, le_rfl, by simp [List.getLast?_eq_getElem?, hlen_eq], ?_⟩
      by_cases hd : col.dropLast = []
      · have hr0 : r = 0 := by
          have := congrArg List.length hd
          rw [List.length_dropLast, List.length_nil, hlen_eq] at this; omega
        have hcols_nil : cols = [] := by
          cases cols with
          | nil => rfl
          | cons _ _ =>
            simp only [List.headD_cons, hr0, not_lt, Nat.le_zero, List.length_eq_zero_iff] at hr
            exact absurd (hr ▸ List.mem_cons_self) hcols.nil_notMem
        subst hr0 hcols_nil
        refine ⟨by simp [hd], ?_, by simpa [hd] using congrArg (fun l ↦ [l]) hlast, by simp [hd]⟩
        simp only [hd, ↓reduceIte, List.headD_nil]
        exact ⟨by simp, fun _ _ h₂ ↦ absurd h₂ (by simp), fun _ h₂ _ ↦ absurd h₂ (by simp)⟩
      · simp only [hd, ↓reduceIte]
        have hleft' : col.dropLast.IsColLeft (cols.headD []) :=
          ⟨by rw [List.length_dropLast, hlen_eq]; omega, fun i hl hr' ↦ by
            rw [List.getElem_dropLast]
            exact hleft.getElem_le i (by rw [List.length_dropLast] at hl; omega) hr'⟩
        have hs_drop : col.dropLast.SortedLT := by
          rw [List.sortedLT_iff_pairwise] at hs ⊢; exact hs.sublist (List.dropLast_sublist _)
        have hnone : (colBump (col[r]'(by omega)) col.dropLast).2 = none :=
          (colBump_snd_eq_none_iff _ _).mpr hlt_all
        refine ⟨List.isTableauCols_cons.mpr ⟨hd, hs_drop, hleft', hcols⟩,
          ⟨by simp, fun i _ _ ↦ by simp [List.getElem_dropLast], fun j h₂ _ ↦ by
            simp only [List.headD_cons, List.length_dropLast, hlen_eq] at h₂; omega⟩,
          by rw [colInsertCols_cons_of_eq_none cols hnone, colBump_of_forall_lt _ _ hlt_all, hlast],
          by rw [colInsertRow_cons_of_eq_none cols hnone, List.length_dropLast, hlen_eq]; omega⟩

/-- **Forward column insertion undoes reverse column insertion at a removable corner**: if row `r`
is strictly longer than row `r + 1` in a tableau `cols`, then `reverseColInsert r cols` ejects an
entry `b = (cols.headD [])[r']` at some row `r' ≥ r` of the first column and leaves a tableau
`cols'` whose insertion with `b` recovers `cols` at row `r`. -/
theorem colInsert_reverseColInsert {r : ℕ} {cols : List (List α)} (h : cols.IsTableauCols)
    (hk : cols.countP (fun c ↦ r + 1 < c.length) < cols.countP (fun c ↦ r < c.length)) :
    ∃ b, (reverseColInsert r cols).2 = some b ∧ (reverseColInsert r cols).1.IsTableauCols ∧
      colInsertCols b (reverseColInsert r cols).1 = cols ∧
      colInsertRow b (reverseColInsert r cols).1 = r ∧
      ∃ (r' : ℕ) (hr' : r' < (cols.headD []).length), r ≤ r' ∧ (cols.headD [])[r'] = b := by
  obtain ⟨d, hd, hrd, hret, htab, -, hins, hidx⟩ := exists_reverseColInsert_of_isTableauCols h hk
  exact ⟨(cols.headD [])[d], hret, htab, hins, hidx, d, hd, hrd, rfl⟩

/-- Inserting two strictly increasing letters `x < y` successively into a tableau places the
second added cell strictly lower than the first. -/
theorem colInsertRow_lt_of_lt {cols : List (List α)} (h : cols.IsTableauCols) {x y : α}
    (hxy : x < y) : colInsertRow x cols < colInsertRow y (colInsertCols x cols) := by
  induction cols generalizing x y with
  | nil =>
    have hy : (colBump y [x]).2 = none := (colBump_snd_eq_none_iff y [x]).mpr (by simpa using hxy)
    simp [colInsertRow_cons_of_eq_none [] hy]
  | cons col cols ih =>
    obtain ⟨-, hs, -, hcols⟩ := List.isTableauCols_cons.mp h
    cases hx : (colBump x col).2 with
    | none =>
      have hlt := (colBump_snd_eq_none_iff x col).mp hx
      have hy : (colBump y (colBump x col).1).2 = none := by
        rw [colBump_of_forall_lt x col hlt, colBump_snd_eq_none_iff]
        exact fun z hz ↦ (List.mem_append.mp hz).elim (fun h ↦ (hlt z h).trans hxy)
          fun h ↦ (List.mem_singleton.mp h) ▸ hxy
      rw [colInsertCols_cons_of_eq_none cols hx, colInsertRow_cons_of_eq_none cols hx,
        colInsertRow_cons_of_eq_none cols hy, colBump_of_forall_lt x col hlt]; simp
    | some x' =>
      obtain ⟨before, after, hcol_eq, hout, hpre, -⟩ :=
        (colBump_eq_some_iff x x' col (colBump x col).1).mp (Prod.ext rfl hx)
      have hidx_lt : before.length < col.length := by rw [hcol_eq]; simp
      have hrow_le : colInsertRow x (col :: cols) ≤ before.length :=
        colInsertRow_cons_le_of_colBump_eq_some h hx hidx_lt (by subst hcol_eq; simp)
      have hbump_y : colBump y (colBump x col).1 =
          (before ++ x :: (colBump y after).1, (colBump y after).2) := by
        rw [hout, show before ++ x :: after = (before ++ [x]) ++ after by simp,
          colBump_append y (before ++ [x]) after]
        · simp
        · exact fun z hz ↦ (List.mem_append.mp hz).elim (fun h ↦ (hpre z h).trans hxy)
            fun h ↦ (List.mem_singleton.mp h) ▸ hxy
      rw [colInsertCols_cons_of_eq_some cols hx]
      cases hya : (colBump y after).2 with
      | none =>
        have hy_none : (colBump y (colBump x col).1).2 = none := by rw [hbump_y, hya]
        have hlen_eq : (colBump x col).1.length = col.length := by rw [hout, hcol_eq]; simp
        rw [colInsertRow_cons_of_eq_none _ hy_none, hlen_eq]; exact hrow_le.trans_lt hidx_lt
      | some y' =>
        have hy_some : (colBump y (colBump x col).1).2 = some y' := by rw [hbump_y, hya]
        rw [hcol_eq, List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hs
        rw [colInsertRow_cons_of_eq_some cols hx, colInsertRow_cons_of_eq_some _ hy_some]
        exact ih hcols (hs.2.1.1 y' (mem_of_colBump_snd_eq_some hya))

/-- Inserting `x` and then `y ≤ x` into a tableau places the second added cell weakly above the
first. -/
theorem colInsertRow_le_of_ge {cols : List (List α)} (h : cols.IsTableauCols) {x y : α}
    (hyx : y ≤ x) : colInsertRow y (colInsertCols x cols) ≤ colInsertRow x cols := by
  induction cols generalizing x y with
  | nil =>
    have hy : (colBump y [x]).2 = some x := by simp [colBump_cons_of_le [] hyx]
    simp [colInsertRow_cons_of_eq_some [] hy]
  | cons col cols ih =>
    obtain ⟨-, -, -, hcols⟩ := List.isTableauCols_cons.mp h
    cases hx : (colBump x col).2 with
    | none =>
      have hlt := (colBump_snd_eq_none_iff x col).mp hx
      have htab' : (colInsertCols x (col :: cols)).IsTableauCols := h.colInsertCols x
      rw [colInsertCols_cons_of_eq_none cols hx, colBump_of_forall_lt x col hlt] at htab' ⊢
      rw [colInsertRow_cons_of_eq_none cols hx]
      have hne_none : (colBump y (col ++ [x])).2 ≠ none := by
        rw [ne_eq, colBump_snd_eq_none_iff]; exact fun hall ↦ not_lt_of_ge hyx (hall x (by simp))
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hne_none
      obtain ⟨idx, hidx, -, hget, -, -⟩ := exists_set_of_colBump_snd_eq_some hy'
      have hle := colInsertRow_cons_le_of_colBump_eq_some htab' hy' hidx hget
      simp only [List.length_append, List.length_singleton] at hidx; omega
    | some x' =>
      obtain ⟨before, after, rfl, hout, hpre, hxx'⟩ :=
        (colBump_eq_some_iff x x' col (colBump x col).1).mp (Prod.ext rfl hx)
      have hne_none : (colBump y (before ++ [x])).2 ≠ none := by
        rw [ne_eq, colBump_snd_eq_none_iff]; exact fun hall ↦ not_lt_of_ge hyx (hall x (by simp))
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hne_none
      have hy'x' : y' ≤ x' :=
        (List.mem_append.mp (mem_of_colBump_snd_eq_some hy')).elim
          (fun hz ↦ (hpre y' hz).le.trans hxx') fun hz ↦ (List.mem_singleton.mp hz) ▸ hxx'
      have hy_full : (colBump y (colBump x (before ++ x' :: after)).1).2 = some y' := by
        rw [hout, show before ++ x :: after = (before ++ [x]) ++ after by simp,
          colBump_append_of_snd_eq_some hy' after]
      rw [colInsertCols_cons_of_eq_some cols hx, colInsertRow_cons_of_eq_some cols hx,
        colInsertRow_cons_of_eq_some _ hy_full]
      exact ih hcols hy'x'

/-- Two successive column insertions place the second cell strictly below the first if and only if
the second incoming letter is strictly larger than the first. -/
theorem colInsertRow_lt_iff {cols : List (List α)} (h : cols.IsTableauCols) (x y : α) :
    colInsertRow x cols < colInsertRow y (colInsertCols x cols) ↔ x < y :=
  ⟨fun hlt ↦ by_contra fun hge ↦ not_lt_of_ge (colInsertRow_le_of_ge h (not_lt.mp hge)) hlt,
    colInsertRow_lt_of_lt h⟩

/-- Concrete witness: inserting `0` into `[[1, 2], [2]]` bumps `1` and `2` along row `0` to
produce `[[0, 2], [1], [2]]`, and reverse column insertion at row `0` recovers the original
tableau and ejected letter `0`. -/
theorem colInsert_witness :
    colInsertCols 0 [[1, 2], [2]] = [[0, 2], [1], [2]] ∧ colInsertRow 0 [[1, 2], [2]] = 0 ∧
      reverseColInsert 0 [[0, 2], [1], [2]] = ([[1, 2], [2]], some 0) := by
  have htab : ([[1, 2], [2]] : List (List ℕ)).IsTableauCols :=
    List.isTableauCols_cons.mpr ⟨by simp, by decide, ⟨by simp, fun r _ hr ↦ by
      obtain rfl : r = 0 := by simpa using hr
      simp⟩, List.isTableauCols_cons.mpr ⟨by simp, by decide, List.isColLeft_nil _,
        List.isTableauCols_nil⟩⟩
  have hins : colInsertCols 0 [[1, 2], [2]] = [[0, 2], [1], [2]] := by simp [colInsertCols_def]
  have hrow : colInsertRow 0 [[1, 2], [2]] = 0 := by simp [colInsertRow_cons]
  exact ⟨hins, hrow, hins ▸ hrow ▸ reverseColInsert_colInsert 0 htab⟩
end Schensted
namespace List
/-- Reverse column insertion at a removable corner preserves `List.IsTableauCols`. -/
theorem IsTableauCols.reverseColInsert {α : Type*} [LinearOrder α] {r : ℕ} {cols : List (List α)}
    (h : cols.IsTableauCols)
    (hk : cols.countP (fun c ↦ r + 1 < c.length) < cols.countP (fun c ↦ r < c.length)) :
    (Schensted.reverseColInsert r cols).1.IsTableauCols :=
  (Schensted.colInsert_reverseColInsert h hk).choose_spec.2.1
end List
