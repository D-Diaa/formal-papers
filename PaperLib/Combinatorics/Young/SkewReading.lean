module

public import PaperLib.Combinatorics.Young.Greene
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.Combinatorics.Young.StandardTableau.Rows
public import TauCeti.Combinatorics.Young.Diagram

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Bottom-Up Reading Words and Corners of Skew Young Tableaux

This module develops bottom-up reading words of skew and straight standard Young tableaux together
with inner and outer corners of Young diagrams and single-cell corner erasure.

1. **Reading words (`Young.skewRow`, `Young.skewRows`, `Young.bottomUpReadingWord`,
   `Young.straightBottomUpReadingWord`)**: row-by-row enumeration from bottom to top and left to
   right, proving `Nodup`, length `outer.card - inner.card`, permutation equivalence with
   `List.finRange`, and agreement with `TauCeti.StandardYoungTableau.toRows` via `botEquiv`.
2. **Inner and outer corners (`Young.IsInnerCorner`, `Young.IsOuterCorner`,
   `Young.eraseInnerCorner`, `Young.eraseOuterCorner`, `Young.exists_isInnerCorner_of_ne_bot`)**:
   corner predicates, single-cell erasure preserving Young diagrams, and corner existence.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.2 and 2.1.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.11 and Appendix A1.2.
-/

public section

namespace Young

open List TauCeti

/-! ### Reading Words of Skew Standard Young Tableaux -/

section ReadingWords

/-- The entries in row `i` of a skew standard Young tableau `S`, listed from left to right. -/
def skewRow {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) (i : ℕ) :
    List (Fin (outer.card - inner.card)) :=
  List.ofFn fun k : Fin (outer.rowLen i - inner.rowLen i) =>
    S ⟨(i, inner.rowLen i + k.1), Finset.mem_sdiff.mpr
      ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by have := YoungDiagram.rowLen_le_of_le S.le i; omega),
        fun h => absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)⟩⟩

/-- Defining characterization of `Young.skewRow`. -/
theorem skewRow_def {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (i : ℕ) : skewRow S i = List.ofFn fun k : Fin (outer.rowLen i - inner.rowLen i) =>
      S ⟨(i, inner.rowLen i + k.1), Finset.mem_sdiff.mpr
        ⟨YoungDiagram.mem_iff_lt_rowLen.mpr
            (by have := YoungDiagram.rowLen_le_of_le S.le i; omega),
          fun h => absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)⟩⟩ := by rfl

/-- The length of row `i` of a skew standard Young tableau is
`outer.rowLen i - inner.rowLen i`. -/
@[simp] theorem skewRow_length {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (i : ℕ) :
    (skewRow S i).length = outer.rowLen i - inner.rowLen i := by simp [skewRow_def]

/-- Indexing into `Young.skewRow` recovers the corresponding entry of the skew tableau. -/
@[simp] theorem getElem_skewRow {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (i k : ℕ) (hk : k < (skewRow S i).length) :
    (skewRow S i)[k] = S ⟨(i, inner.rowLen i + k), Finset.mem_sdiff.mpr
      ⟨YoungDiagram.mem_iff_lt_rowLen.mpr
          (by have := skewRow_length S i; have := YoungDiagram.rowLen_le_of_le S.le i; omega),
        fun h => absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)⟩⟩ := by simp [skewRow_def]

/-- Rows beyond the first column length of `outer` are empty. -/
theorem skewRow_eq_nil_of_colLen_le {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) {i : ℕ} (hi : outer.colLen 0 ≤ i) :
    skewRow S i = [] := by
  rw [List.eq_nil_iff_length_eq_zero, skewRow_length,
    YoungDiagram.rowLen_eq_zero_of_colLen_le hi, Nat.zero_sub]

/-- Membership in `Young.skewRow S i` is membership in row `i` of the skew shape. -/
theorem mem_skewRow_iff {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (i : ℕ) (x : Fin (outer.card - inner.card)) :
    x ∈ skewRow S i ↔
      ∃ j : ℕ, ∃ hj : (i, j) ∈ outer.cells \ inner.cells, S ⟨(i, j), hj⟩ = x := by
  rw [skewRow_def, List.mem_ofFn]; constructor
  · rintro ⟨⟨k, _⟩, hk⟩; exact ⟨_, _, hk⟩
  · rintro ⟨j, hj, rfl⟩; obtain ⟨ho, hni⟩ := Finset.mem_sdiff.mp hj
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp ho)
    have hle : inner.rowLen i ≤ j :=
      not_lt.mp fun h => hni ((YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr h))
    exact ⟨⟨j - inner.rowLen i, by omega⟩,
      congrArg S (Subtype.ext (Prod.ext rfl (by dsimp only; omega)))⟩

/-- Each row of a skew standard Young tableau is strictly increasing. -/
theorem skewRow_sortedLT {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (i : ℕ) : (skewRow S i).SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro a b ha hb hab; rw [getElem_skewRow S i a ha, getElem_skewRow S i b hb]
  exact S.row_strict _ _ rfl (by dsimp only; omega)

/-- Each row of a skew standard Young tableau is weakly increasing. -/
theorem skewRow_sortedLE {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (i : ℕ) : (skewRow S i).SortedLE := (skewRow_sortedLT S i).sortedLE

/-- Each row of a skew standard Young tableau has no duplicate entries. -/
theorem skewRow_nodup {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (i : ℕ) : (skewRow S i).Nodup := (skewRow_sortedLT S i).nodup

/-- The list of rows of a skew standard Young tableau, from top to bottom. -/
def skewRows {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) :
    List (List (Fin (outer.card - inner.card))) := (List.range (outer.colLen 0)).map (skewRow S)

/-- Defining characterization of `Young.skewRows`. -/
theorem skewRows_def {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) :
    skewRows S = (List.range (outer.colLen 0)).map (skewRow S) := by rfl

/-- The number of rows listed in `Young.skewRows S` is `outer.colLen 0`. -/
@[simp] theorem skewRows_length {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) : (skewRows S).length = outer.colLen 0 := by
  simp [skewRows_def]

/-- Indexing into `Young.skewRows` returns `Young.skewRow`. -/
@[simp] theorem getElem_skewRows {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (i : ℕ) (hi : i < (skewRows S).length) :
    (skewRows S)[i] = skewRow S i := by simp [skewRows_def]

/-- Reading row `i` from `Young.skewRows` with default `[]` always equals `Young.skewRow S i`. -/
theorem getD_skewRows {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer)
    (i : ℕ) : (skewRows S).getD i [] = skewRow S i := by
  by_cases hi : i < (skewRows S).length
  · rw [List.getD_eq_getElem _ _ hi, getElem_skewRows]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi),
      skewRow_eq_nil_of_colLen_le S (by simpa [skewRows_length] using Nat.le_of_not_lt hi)]

/-- The bottom-up row reading word of a skew standard Young tableau `S`, reading rows from bottom
to top and entries within each row from left to right. -/
def bottomUpReadingWord {inner outer : YoungDiagram} (S : SkewStandardYoungTableau inner outer) :
    List (Fin (outer.card - inner.card)) := (skewRows S).reverse.flatten

/-- Defining characterization of `Young.bottomUpReadingWord`. -/
theorem bottomUpReadingWord_def {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    bottomUpReadingWord S = (skewRows S).reverse.flatten := by rfl

/-- `Young.bottomUpReadingWord S` equals `List.rowWordOfRows (Young.skewRows S)`. -/
theorem bottomUpReadingWord_eq_rowWord {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    bottomUpReadingWord S = rowWordOfRows (skewRows S) := by
  rw [bottomUpReadingWord_def, rowWordOfRows_def]

/-- The bottom-up reading word of a skew standard Young tableau contains no duplicate entries. -/
theorem bottomUpReadingWord_nodup {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) : (bottomUpReadingWord S).Nodup := by
  rw [bottomUpReadingWord_def, List.nodup_flatten]
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [List.mem_reverse, skewRows_def, List.mem_map] at hr; obtain ⟨i, _, rfl⟩ := hr
    exact skewRow_nodup S i
  · rw [skewRows_def, ← List.map_reverse, List.pairwise_map]
    refine (List.pairwise_reverse.mpr List.pairwise_lt_range).imp fun {i₁ i₂} hlt => ?_
    rw [List.disjoint_iff_ne]; rintro x hx y hy rfl; rw [mem_skewRow_iff] at hx hy
    obtain ⟨j₁, _, rfl⟩ := hx; obtain ⟨j₂, _, heq⟩ := hy
    exact absurd (congrArg (fun d : ↥(outer.cells \ inner.cells) => d.1.1)
      (S.bijective.injective heq)).symm (ne_of_gt hlt)

/-- The bottom-up reading word of a skew standard Young tableau has length
`outer.card - inner.card`. -/
theorem bottomUpReadingWord_length {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    (bottomUpReadingWord S).length = outer.card - inner.card := by
  rw [bottomUpReadingWord_def, List.length_flatten, skewRows_def, List.map_reverse,
    List.sum_reverse, List.map_map, Function.comp_def]
  have hsum : ∀ n, ((List.range n).map fun i => outer.rowLen i - inner.rowLen i).sum =
      ∑ i ∈ Finset.range n, (outer.rowLen i - inner.rowLen i) := fun n => by
    induction n <;> simp [List.range_succ, Finset.sum_range_succ, *]
  have hadd : ∑ i ∈ Finset.range (outer.colLen 0), (outer.rowLen i - inner.rowLen i) +
      ∑ i ∈ Finset.range (outer.colLen 0), inner.rowLen i =
      ∑ i ∈ Finset.range (outer.colLen 0), outer.rowLen i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (YoungDiagram.rowLen_le_of_le S.le i)
  simp only [skewRow_length]; rw [hsum]
  rw [← YoungDiagram.card_eq_sum_range_rowLen outer le_rfl,
    ← YoungDiagram.card_eq_sum_range_rowLen inner (YoungDiagram.colLen_le_of_le S.le 0)] at hadd
  omega

/-- Every label in `Fin (outer.card - inner.card)` appears in `Young.bottomUpReadingWord S`. -/
theorem mem_bottomUpReadingWord {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) (x : Fin (outer.card - inner.card)) :
    x ∈ bottomUpReadingWord S := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := S.bijective.surjective x
  rw [bottomUpReadingWord_def, List.mem_flatten]
  refine ⟨skewRow S i, ?_, (mem_skewRow_iff S i _).mpr ⟨j, hij, rfl⟩⟩
  rw [List.mem_reverse, skewRows_def, List.mem_map]
  exact ⟨i, List.mem_range.mpr (YoungDiagram.lt_colLen_zero_of_mem
    ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hij).1)), rfl⟩

/-- The bottom-up reading word of a skew standard Young tableau is a permutation of
`List.finRange (outer.card - inner.card)`. -/
theorem bottomUpReadingWord_perm_finRange {inner outer : YoungDiagram}
    (S : SkewStandardYoungTableau inner outer) :
    (bottomUpReadingWord S).Perm (List.finRange (outer.card - inner.card)) :=
  ((List.subperm_of_subset (List.nodup_finRange _) fun x _ =>
    mem_bottomUpReadingWord S x).perm_of_length_le (by simp [bottomUpReadingWord_length])).symm

/-- The bottom-up row reading word of a straight standard Young tableau `R`. -/
def straightBottomUpReadingWord {μ : YoungDiagram} (R : StandardYoungTableau μ) :
    List (Fin μ.card) := R.toRows.reverse.flatten

/-- Defining characterization of `Young.straightBottomUpReadingWord`. -/
theorem straightBottomUpReadingWord_def {μ : YoungDiagram} (R : StandardYoungTableau μ) :
    straightBottomUpReadingWord R = R.toRows.reverse.flatten := by rfl

/-- `Young.straightBottomUpReadingWord R` equals `List.rowWordOfRows R.toRows`. -/
theorem straightBottomUpReadingWord_eq_rowWord {μ : YoungDiagram} (R : StandardYoungTableau μ) :
    straightBottomUpReadingWord R = rowWordOfRows R.toRows := by
  rw [straightBottomUpReadingWord_def, rowWordOfRows_def]

/-- Viewing a straight tableau `R` as a skew tableau of shape `μ / ⊥` via `botEquiv.symm`
preserves the numeric bottom-up reading word. -/
theorem bottomUpReadingWord_botEquiv_symm_map_val {μ : YoungDiagram}
    (R : StandardYoungTableau μ) :
    (bottomUpReadingWord ((SkewStandardYoungTableau.botEquiv μ).symm R)).map Fin.val =
      (straightBottomUpReadingWord R).map Fin.val := by
  have hrows : (skewRows ((SkewStandardYoungTableau.botEquiv μ).symm R)).map (List.map Fin.val) =
      R.toRows.map (List.map Fin.val) := by
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hi : i < μ.colLen 0 := by simpa using hi₁
    rw [List.getElem_map, List.getElem_map, getElem_skewRows,
      R.getElem_toRows i (by simpa using hi)]
    refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
    rw [List.getElem_map, List.getElem_map, getElem_skewRow, List.getElem_ofFn,
      SkewStandardYoungTableau.botEquiv_symm_apply_val]
    simp [YoungDiagram.rowLen_bot]
  rw [bottomUpReadingWord_def, straightBottomUpReadingWord_def, List.map_flatten,
    List.map_reverse, hrows, ← List.map_reverse, ← List.map_flatten]

/-- Viewing a straight tableau `R` as a skew tableau of shape `μ / ⊥` matches
`Young.straightBottomUpReadingWord R` up to `Fin.cast`. -/
theorem bottomUpReadingWord_botEquiv_symm_eq_map_cast {μ : YoungDiagram}
    (R : StandardYoungTableau μ) :
    bottomUpReadingWord ((SkewStandardYoungTableau.botEquiv μ).symm R) =
      (straightBottomUpReadingWord R).map
        (Fin.cast (by simp [YoungDiagram.card] : μ.card = μ.card - (⊥ : YoungDiagram).card)) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  simpa [List.map_map, Function.comp_def] using bottomUpReadingWord_botEquiv_symm_map_val R

/-- Converting a skew tableau of shape `μ / ⊥` to a straight tableau via `botEquiv` preserves
the numeric bottom-up reading word. -/
theorem straightBottomUpReadingWord_botEquiv {μ : YoungDiagram}
    (S : SkewStandardYoungTableau ⊥ μ) :
    (straightBottomUpReadingWord (SkewStandardYoungTableau.botEquiv μ S)).map Fin.val =
      (bottomUpReadingWord S).map Fin.val := by
  simpa using
    (bottomUpReadingWord_botEquiv_symm_map_val (SkewStandardYoungTableau.botEquiv μ S)).symm

end ReadingWords

/-! ### Inner and Outer Corners -/

section Corners

/-- A cell `c` is an inner corner of `inner` if `c ∈ inner.cells` and neither `(c.1 + 1, c.2)`
nor `(c.1, c.2 + 1)` belongs to `inner.cells`. -/
def IsInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ inner.cells ∧ (c.1 + 1, c.2) ∉ inner.cells ∧ (c.1, c.2 + 1) ∉ inner.cells

/-- Defining characterization of `Young.IsInnerCorner`. -/
theorem isInnerCorner_def (inner : YoungDiagram) (c : ℕ × ℕ) :
    IsInnerCorner inner c ↔
      c ∈ inner.cells ∧ (c.1 + 1, c.2) ∉ inner.cells ∧ (c.1, c.2 + 1) ∉ inner.cells := Iff.rfl

instance instDecidableIsInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsInnerCorner inner c) := decidable_of_iff _ (isInnerCorner_def inner c).symm

/-- A cell `c` is an outer corner of `outer` if `c ∈ outer.cells` and neither `(c.1 + 1, c.2)`
nor `(c.1, c.2 + 1)` belongs to `outer.cells`. -/
def IsOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ outer.cells ∧ (c.1 + 1, c.2) ∉ outer.cells ∧ (c.1, c.2 + 1) ∉ outer.cells

/-- Defining characterization of `Young.IsOuterCorner`. -/
theorem isOuterCorner_def (outer : YoungDiagram) (c : ℕ × ℕ) :
    IsOuterCorner outer c ↔
      c ∈ outer.cells ∧ (c.1 + 1, c.2) ∉ outer.cells ∧ (c.1, c.2 + 1) ∉ outer.cells := Iff.rfl

instance instDecidableIsOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsOuterCorner outer c) := decidable_of_iff _ (isOuterCorner_def outer c).symm

/-- `Young.IsOuterCorner` and `Young.IsInnerCorner` define the same corner condition on a
Young diagram. -/
theorem isOuterCorner_iff_isInnerCorner (μ : YoungDiagram) (c : ℕ × ℕ) :
    IsOuterCorner μ c ↔ IsInnerCorner μ c := by rw [isOuterCorner_def, isInnerCorner_def]

/-- An inner corner `c` of `inner` belongs to `inner`. -/
theorem IsInnerCorner.mem {inner : YoungDiagram} {c : ℕ × ℕ} (hc : IsInnerCorner inner c) :
    c ∈ inner := (YoungDiagram.mem_cells c).mp hc.1

/-- The cell immediately below an inner corner `c` of `inner` does not belong to `inner`. -/
theorem IsInnerCorner.below_notMem {inner : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsInnerCorner inner c) : (c.1 + 1, c.2) ∉ inner :=
  fun h => hc.2.1 ((YoungDiagram.mem_cells _).mpr h)

/-- The cell immediately to the right of an inner corner `c` of `inner` does not belong to
`inner`. -/
theorem IsInnerCorner.right_notMem {inner : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsInnerCorner inner c) : (c.1, c.2 + 1) ∉ inner :=
  fun h => hc.2.2 ((YoungDiagram.mem_cells _).mpr h)

/-- An inner corner `c` of `inner` is maximal among all cells of `inner`. -/
theorem IsInnerCorner.eq_of_le {inner : YoungDiagram} {c d : ℕ × ℕ}
    (hc : IsInnerCorner inner c) (hd : d ∈ inner) (hcd : c ≤ d) : d = c :=
  Prod.ext (le_antisymm hcd.1 (le_of_not_gt fun h =>
      hc.below_notMem (inner.up_left_mem h hcd.2 hd))).symm
    (le_antisymm hcd.2 (le_of_not_gt fun h =>
      hc.right_notMem (inner.up_left_mem hcd.1 h hd))).symm

/-- Row `c.1` of `inner` has length `c.2 + 1` at an inner corner `c`. -/
theorem IsInnerCorner.rowLen_eq {inner : YoungDiagram} {c : ℕ × ℕ} (hc : IsInnerCorner inner c) :
    inner.rowLen c.1 = c.2 + 1 := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hc.mem
  have h2 := YoungDiagram.mem_iff_lt_rowLen.not.mp hc.right_notMem; omega

/-- Column `c.2` of `inner` has length `c.1 + 1` at an inner corner `c`. -/
theorem IsInnerCorner.colLen_eq {inner : YoungDiagram} {c : ℕ × ℕ} (hc : IsInnerCorner inner c) :
    inner.colLen c.2 = c.1 + 1 := by
  have h1 := YoungDiagram.mem_iff_lt_colLen.mp hc.mem
  have h2 := YoungDiagram.mem_iff_lt_colLen.not.mp hc.below_notMem; omega

/-- An outer corner `c` of `outer` belongs to `outer`. -/
theorem IsOuterCorner.mem {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsOuterCorner outer c) : c ∈ outer := IsInnerCorner.mem hc

/-- The cell immediately below an outer corner `c` of `outer` does not belong to `outer`. -/
theorem IsOuterCorner.below_notMem {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsOuterCorner outer c) : (c.1 + 1, c.2) ∉ outer := IsInnerCorner.below_notMem hc

/-- The cell immediately to the right of an outer corner `c` of `outer` does not belong to
`outer`. -/
theorem IsOuterCorner.right_notMem {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsOuterCorner outer c) : (c.1, c.2 + 1) ∉ outer := IsInnerCorner.right_notMem hc

/-- An outer corner `c` of `outer` is maximal among all cells of `outer`. -/
theorem IsOuterCorner.eq_of_le {outer : YoungDiagram} {c d : ℕ × ℕ}
    (hc : IsOuterCorner outer c) (hd : d ∈ outer) (hcd : c ≤ d) : d = c :=
  IsInnerCorner.eq_of_le hc hd hcd

/-- Row `c.1` of `outer` has length `c.2 + 1` at an outer corner `c`. -/
theorem IsOuterCorner.rowLen_eq {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsOuterCorner outer c) : outer.rowLen c.1 = c.2 + 1 := IsInnerCorner.rowLen_eq hc

/-- Column `c.2` of `outer` has length `c.1 + 1` at an outer corner `c`. -/
theorem IsOuterCorner.colLen_eq {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsOuterCorner outer c) : outer.colLen c.2 = c.1 + 1 := IsInnerCorner.colLen_eq hc

/-- Remove an inner corner `c` from `inner`, yielding a Young diagram with one fewer cell. -/
def eraseInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    YoungDiagram where
  cells := inner.cells.erase c
  isLowerSet a b hba hb := by
    simp only [Finset.mem_coe, Finset.mem_erase] at hb ⊢
    have hb2 := (YoungDiagram.mem_cells _).mp hb.2
    exact ⟨fun heq => hb.1 (hc.eq_of_le hb2 (heq ▸ hba)),
      (YoungDiagram.mem_cells _).mpr (inner.up_left_mem hba.1 hba.2 hb2)⟩

/-- The underlying cell finset of `Young.eraseInnerCorner` is `inner.cells.erase c`. -/
@[simp] theorem cells_eraseInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsInnerCorner inner c) :
    (eraseInnerCorner inner c hc).cells = inner.cells.erase c := by rfl

/-- Membership in `Young.eraseInnerCorner inner c hc` is membership in `inner` distinct from
`c`. -/
@[simp] theorem mem_eraseInnerCorner_iff (inner : YoungDiagram) (c d : ℕ × ℕ)
    (hc : IsInnerCorner inner c) : d ∈ eraseInnerCorner inner c hc ↔ d ∈ inner ∧ d ≠ c := by
  simp only [← YoungDiagram.mem_cells, cells_eraseInnerCorner, Finset.mem_erase, and_comm]

/-- Erasing an inner corner produces a subdiagram of `inner`. -/
theorem eraseInnerCorner_le (inner : YoungDiagram) (c : ℕ × ℕ) (hc : IsInnerCorner inner c) :
    eraseInnerCorner inner c hc ≤ inner := fun d hd =>
  ((mem_eraseInnerCorner_iff inner c d hc).mp hd).1

/-- Adding `1` to the cardinality of `Young.eraseInnerCorner inner c hc` recovers `inner.card`. -/
theorem card_eraseInnerCorner_add_one (inner : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsInnerCorner inner c) : (eraseInnerCorner inner c hc).card + 1 = inner.card := by
  rw [YoungDiagram.card, cells_eraseInnerCorner, Finset.card_erase_of_mem hc.1]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨c, hc.1⟩)

/-- The cardinality of `Young.eraseInnerCorner inner c hc` is `inner.card - 1`. -/
@[simp] theorem card_eraseInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsInnerCorner inner c) : (eraseInnerCorner inner c hc).card = inner.card - 1 := by
  have := card_eraseInnerCorner_add_one inner c hc; omega

/-- Row lengths of `Young.eraseInnerCorner inner c hc` decrease by `1` in row `c.1` and stay
unchanged elsewhere. -/
@[simp] theorem rowLen_eraseInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsInnerCorner inner c) (i : ℕ) : (eraseInnerCorner inner c hc).rowLen i =
      if c.1 = i then inner.rowLen i - 1 else inner.rowLen i := by
  rw [(eraseInnerCorner inner c hc).rowLen_eq_card, inner.rowLen_eq_card,
    show (eraseInnerCorner inner c hc).row i = (inner.row i).erase c from by
      ext d; simp [YoungDiagram.mem_row_iff, mem_eraseInnerCorner_iff]; tauto,
    Finset.card_erase_eq_ite]; simp [YoungDiagram.mem_row_iff, hc.mem]

/-- Column lengths of `Young.eraseInnerCorner inner c hc` decrease by `1` in column `c.2` and stay
unchanged elsewhere. -/
@[simp] theorem colLen_eraseInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsInnerCorner inner c) (j : ℕ) : (eraseInnerCorner inner c hc).colLen j =
      if c.2 = j then inner.colLen j - 1 else inner.colLen j := by
  rw [(eraseInnerCorner inner c hc).colLen_eq_card, inner.colLen_eq_card,
    show (eraseInnerCorner inner c hc).col j = (inner.col j).erase c from by
      ext d; simp [YoungDiagram.mem_col_iff, mem_eraseInnerCorner_iff]; tauto,
    Finset.card_erase_eq_ite]; simp [YoungDiagram.mem_col_iff, hc.mem]

/-- Remove an outer corner `c` from `outer`, yielding a Young diagram with one fewer cell. -/
def eraseOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ) (hc : IsOuterCorner outer c) :
    YoungDiagram := eraseInnerCorner outer c hc

/-- The underlying cell finset of `Young.eraseOuterCorner` is `outer.cells.erase c`. -/
@[simp] theorem cells_eraseOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsOuterCorner outer c) :
    (eraseOuterCorner outer c hc).cells = outer.cells.erase c := by rfl

/-- Membership in `Young.eraseOuterCorner outer c hc` is membership in `outer` distinct from
`c`. -/
@[simp] theorem mem_eraseOuterCorner_iff (outer : YoungDiagram) (c d : ℕ × ℕ)
    (hc : IsOuterCorner outer c) : d ∈ eraseOuterCorner outer c hc ↔ d ∈ outer ∧ d ≠ c :=
  mem_eraseInnerCorner_iff outer c d hc

/-- Erasing an outer corner produces a subdiagram of `outer`. -/
theorem eraseOuterCorner_le (outer : YoungDiagram) (c : ℕ × ℕ) (hc : IsOuterCorner outer c) :
    eraseOuterCorner outer c hc ≤ outer := eraseInnerCorner_le outer c hc

/-- Adding `1` to the cardinality of `Young.eraseOuterCorner outer c hc` recovers `outer.card`. -/
theorem card_eraseOuterCorner_add_one (outer : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsOuterCorner outer c) : (eraseOuterCorner outer c hc).card + 1 = outer.card :=
  card_eraseInnerCorner_add_one outer c hc

/-- The cardinality of `Young.eraseOuterCorner outer c hc` is `outer.card - 1`. -/
@[simp] theorem card_eraseOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsOuterCorner outer c) : (eraseOuterCorner outer c hc).card = outer.card - 1 :=
  card_eraseInnerCorner outer c hc

/-- Row lengths of `Young.eraseOuterCorner outer c hc` decrease by `1` in row `c.1` and stay
unchanged elsewhere. -/
@[simp] theorem rowLen_eraseOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsOuterCorner outer c) (i : ℕ) : (eraseOuterCorner outer c hc).rowLen i =
      if c.1 = i then outer.rowLen i - 1 else outer.rowLen i :=
  rowLen_eraseInnerCorner outer c hc i

/-- Column lengths of `Young.eraseOuterCorner outer c hc` decrease by `1` in column `c.2` and stay
unchanged elsewhere. -/
@[simp] theorem colLen_eraseOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ)
    (hc : IsOuterCorner outer c) (j : ℕ) : (eraseOuterCorner outer c hc).colLen j =
      if c.2 = j then outer.colLen j - 1 else outer.colLen j :=
  colLen_eraseInnerCorner outer c hc j

/-- Every nonempty Young diagram has an inner corner (constructed via maximal coordinate sum). -/
theorem exists_isInnerCorner_of_card_pos {inner : YoungDiagram} (h : 0 < inner.card) :
    ∃ c, IsInnerCorner inner c := by
  obtain ⟨c, hc, hmax⟩ := inner.cells.exists_max_image (fun d => d.1 + d.2) (Finset.card_pos.mp h)
  exact ⟨c, hc, fun hm => by have := hmax _ hm; omega, fun hm => by have := hmax _ hm; omega⟩

/-- Every Young diagram distinct from `⊥` has an inner corner. -/
theorem exists_isInnerCorner_of_ne_bot {inner : YoungDiagram} (h : inner ≠ ⊥) :
    ∃ c, IsInnerCorner inner c := exists_isInnerCorner_of_card_pos (by
  rw [YoungDiagram.card, Finset.card_pos, Finset.nonempty_iff_ne_empty]
  exact fun he => h (YoungDiagram.ext (by simpa [YoungDiagram.cells_bot] using he)))

end Corners

end Young
