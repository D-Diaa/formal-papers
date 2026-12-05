module

public import PaperLib.Combinatorics.Enumerative.FerrersRook.Basic
public import PaperLib.Combinatorics.Enumerative.PQAnalogue

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Goldman--Haglund $s$-Row-Creation Rook Theory and $(p, q)$-Rook Numbers

This module develops Goldman--Haglund $s$-row-creation rook placements (`s : ℕ`) on finite
column-height skyline boards `PaperLib.RookBoard.columnBoard b` (`b : List ℕ`) and their
bivariate $(p, q)$-weights and $(p, q)$-deformed $s$-rook numbers
`PaperLib.RookBoard.qSRookNumber` over arbitrary semirings and commutative semirings.

Under the right-to-left column, top-to-bottom row convention of `PaperLib.RookBoard`, placing a
rook in column `j` creates `s` additional cells in every column `i > j` to its left. This realizes
a placement-dependent board `PaperLib.RookBoard.realizedBoard s b φ` whose $s = 0$ specialization
recovers `PaperLib.RookBoard.columnBoard b` (and Garsia--Remmel $q$-rook numbers at `p = 1`) and
whose `s = 1` specialization on Ferrers boards recovers file placements and $q$-file numbers at
`p = 1`. We prove the Goldman--Haglund equivalence between $s$-row-creation rook numbers and
unrestricted $(s - 1)$-row-creation file numbers on Ferrers boards, establish the 5-class box
partition into rooks, $t$-boxes, $l$-boxes, cancelled cells, and rook-uncancelled cells, and
derive the column-extension recurrences and full-rook product formulas under standard Lean
axioms.

## Main declarations

- **Realized boards and $s$-row-creation placements**: `PaperLib.RookBoard.realizedCols`,
  `PaperLib.RookBoard.realizedBoard`, `PaperLib.RookBoard.IsSRookPlacement`,
  `PaperLib.RookBoard.sRookPlacements`, `PaperLib.RookBoard.sRookPlacementsOfCard`,
  `PaperLib.RookBoard.sRookNumber`.
- **Unrestricted $(s - 1)$-row-creation file equivalence**:
  `PaperLib.RookBoard.IsSFilePlacement`, `PaperLib.RookBoard.sFilePlacements`,
  `PaperLib.RookBoard.sFilePlacementsOfCard`, `PaperLib.RookBoard.sFileNumber`,
  `PaperLib.RookBoard.sFileNumber_concat_succ`,
  `PaperLib.RookBoard.sRookNumber_eq_sFileNumber_sub`,
  `PaperLib.RookBoard.sRookNumber_one_eq_fileNumber`.
- **5-class box partition and $(p, q)$-weights**: `PaperLib.RookBoard.tBoxes`,
  `PaperLib.RookBoard.lBoxes`, `PaperLib.RookBoard.pBoxes`,
  `PaperLib.RookBoard.cancelledBoxes`, `PaperLib.RookBoard.box_partition_union`,
  `PaperLib.RookBoard.mem_pBoxes_iff_exists_witness_of_isRookPlacement`,
  `PaperLib.RookBoard.pqPlacementWeight`, `PaperLib.RookBoard.qSRookNumber`.
- **Identities and column-extension recurrences**:
  `PaperLib.RookBoard.qSRookNumber_zero_one_p`,
  `PaperLib.RookBoard.qSRookNumber_one_p_one_of_pairwise`,
  `PaperLib.RookBoard.qSRookNumber_zero_concat_succ`,
  `PaperLib.RookBoard.qSRookNumber_succ_concat_succ`,
  `PaperLib.RookBoard.sRookNumber_succ_concat_succ`,
  `PaperLib.RookBoard.qSRookNumber_succ_length`.

## References

- J. Goldman and J. Haglund, *Generalized Rook Polynomials*,
  *Journal of Combinatorial Theory, Series A* (2000), DOI `10.1006/jcta.2000.3113`.
- A. M. Garsia and J. B. Remmel, *Q-counting rook configurations and a formula of Frobenius*,
  *Journal of Combinatorial Theory, Series A* (1986), DOI `10.1016/0097-3165(86)90083-x`.
- T. Mansour and M. Schork, *Commutation Relations, Normal Ordering, and Stirling Numbers*,
  Chapman and Hall/CRC, Boca Raton, FL, 2015, DOI `10.1201/b18869`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.RookBoard

open Finset PaperLib

/-! ### 1. Realized boards and $s$-row-creation rook placements -/

section RealizedBoards

/-- The realized column-height list of `b` under `s`-row creation by placement `φ`: each rook at
column `r.1 < i` adds `s` cells to column `i`. -/
def realizedCols (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) : List ℕ :=
  List.ofFn fun i : Fin b.length ↦ b[i] + s * #(φ.filter fun r ↦ r.1 < (i : ℕ))

lemma realizedCols_def (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedCols s b φ =
      List.ofFn fun i : Fin b.length ↦ b[i] + s * #(φ.filter fun r ↦ r.1 < (i : ℕ)) := by rfl

@[simp, grind =] lemma length_realizedCols (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    (realizedCols s b φ).length = b.length := by simp [realizedCols_def]

@[simp, grind =] lemma realizedCols_zero (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedCols 0 b φ = b := by simp [realizedCols_def]

@[simp, grind =] lemma realizedCols_nil (s : ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedCols s [] φ = [] := by simp [realizedCols_def]

@[simp, grind =] lemma realizedCols_empty (s : ℕ) (b : List ℕ) :
    realizedCols s b ∅ = b := by simp [realizedCols_def]

lemma getElem_realizedCols {s : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} {i : ℕ}
    (hi : i < b.length) :
    (realizedCols s b φ)[i]'(by simpa using hi) =
      b[i] + s * #(φ.filter fun r ↦ r.1 < i) := by simp [realizedCols_def]

private lemma realizedCols_concat (s : ℕ) (b : List ℕ) (m : ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedCols s (b ++ [m]) φ =
      realizedCols s b (φ.filter fun r ↦ r.1 < b.length) ++
        [m + s * #(φ.filter fun r ↦ r.1 < b.length)] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi : i < b.length + 1 := by simpa using hi₁
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · have hfilt : φ.filter (fun r ↦ r.1 < i) =
        (φ.filter fun r ↦ r.1 < b.length).filter fun r ↦ r.1 < i := by
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h, h1⟩ ↦ ⟨⟨h, h1.trans hlt⟩, h1⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [getElem_realizedCols (by simp; omega), List.getElem_append_left hlt,
      List.getElem_append_left (by simpa using hlt), getElem_realizedCols hlt, hfilt]
  · simp [getElem_realizedCols]

/-- The finite board `realizedBoard s b φ` realized by `s`-row creation on `b` with placement
`φ`. -/
def realizedBoard (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  columnBoard (realizedCols s b φ)

lemma realizedBoard_def (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedBoard s b φ = columnBoard (realizedCols s b φ) := by rfl

@[simp, grind =] lemma realizedBoard_zero (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedBoard 0 b φ = columnBoard b := by rw [realizedBoard_def, realizedCols_zero]

@[simp, grind =] lemma realizedBoard_nil (s : ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedBoard s [] φ = ∅ := by rw [realizedBoard_def, realizedCols_nil, columnBoard_nil]

@[simp, grind =] lemma realizedBoard_empty (s : ℕ) (b : List ℕ) :
    realizedBoard s b ∅ = columnBoard b := by rw [realizedBoard_def, realizedCols_empty]

lemma mem_realizedBoard {s : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ realizedBoard s b φ ↔
      ∃ hi : c.1 < b.length, c.2 < b[c.1] + s * #(φ.filter fun r ↦ r.1 < c.1) := by
  rw [realizedBoard_def, mem_columnBoard]
  exact ⟨fun ⟨hi, hj⟩ ↦ ⟨by simpa using hi,
      by rwa [getElem_realizedCols (by simpa using hi)] at hj⟩,
    fun ⟨hi, hj⟩ ↦ ⟨by simpa using hi, by rwa [getElem_realizedCols hi]⟩⟩

private lemma realizedBoard_concat (s : ℕ) (b : List ℕ) (m : ℕ) (φ : Finset (ℕ × ℕ)) :
    realizedBoard s (b ++ [m]) φ =
      realizedBoard s b (φ.filter fun r ↦ r.1 < b.length) ∪
        (Finset.range (m + s * #(φ.filter fun r ↦ r.1 < b.length))).image fun j ↦
          (b.length, j) := by
  rw [realizedBoard_def, realizedCols_concat, columnBoard_concat, length_realizedCols,
    realizedBoard_def]

private lemma mem_le_foldr_max {b : List ℕ} {x : ℕ} (hx : x ∈ b) : x ≤ b.foldr max 0 := by
  induction b with
  | nil => simp at hx
  | cons _ _ ih => rcases List.mem_cons.mp hx with rfl | hm <;>
      [exact le_max_left _ _; exact (ih hm).trans (le_max_right _ _)]

private lemma card_le_length_of_isSFilePlacement {m : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)}
    (hφ : IsFilePlacement (realizedBoard m b φ) φ) : #φ ≤ b.length := by
  have ⟨hsubφ, hcolφ⟩ := isFilePlacement_iff.mp hφ
  have hsub : φ.image Prod.fst ⊆ Finset.range b.length := fun i hi ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (mem_realizedBoard.mp (hsubφ hr)).1
  calc #φ = #(φ.image Prod.fst) :=
        (Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ hf ↦ hcolφ c₁ hc₁ c₂ hc₂ hf).symm
    _ ≤ #(Finset.range b.length) := Finset.card_le_card hsub
    _ = b.length := Finset.card_range b.length

private lemma mem_realizedBoard_box_of_isFilePlacement {s : ℕ} {b : List ℕ}
    {φ : Finset (ℕ × ℕ)} (hφ : IsFilePlacement (realizedBoard s b φ) φ) {c : ℕ × ℕ}
    (hc : c ∈ realizedBoard s b φ) :
    c ∈ Finset.range b.length ×ˢ Finset.range (b.foldr max 0 + s * b.length) := by
  obtain ⟨hi, hj⟩ := mem_realizedBoard.mp hc
  have hfilt : #(φ.filter fun r ↦ r.1 < c.1) ≤ b.length :=
    (Finset.card_filter_le _ _).trans (card_le_length_of_isSFilePlacement hφ)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr
    (lt_of_lt_of_le hj (Nat.add_le_add (mem_le_foldr_max (List.getElem_mem hi))
      (Nat.mul_le_mul_left s hfilt)))⟩

/-- A placement `φ` is an **`s`-row-creation rook placement** on `b` if `φ` is a non-attacking
rook placement on its realized board `realizedBoard s b φ`. -/
def IsSRookPlacement (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) : Prop :=
  IsRookPlacement (realizedBoard s b φ) φ

lemma isSRookPlacement_def (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    IsSRookPlacement s b φ ↔ IsRookPlacement (realizedBoard s b φ) φ := Iff.rfl

@[simp, grind =] lemma isSRookPlacement_iff {s : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} :
    IsSRookPlacement s b φ ↔ IsRookPlacement (realizedBoard s b φ) φ := Iff.rfl

/-- Decidability of `PaperLib.RookBoard.IsSRookPlacement`. -/
instance instDecidableIsSRookPlacement (s : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    Decidable (IsSRookPlacement s b φ) := decidable_of_iff' _ (isSRookPlacement_def s b φ)

lemma isSRookPlacement_zero (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    IsSRookPlacement 0 b φ ↔ IsRookPlacement (columnBoard b) φ := by simp

lemma isSRookPlacement_empty (s : ℕ) (b : List ℕ) : IsSRookPlacement s b ∅ := by simp

/-- The finite set of all `s`-row-creation rook placements on `b`. -/
def sRookPlacements (s : ℕ) (b : List ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range b.length ×ˢ Finset.range (b.foldr max 0 + s * b.length)).powerset.filter
    (IsSRookPlacement s b)

lemma sRookPlacements_def (s : ℕ) (b : List ℕ) :
    sRookPlacements s b =
      (Finset.range b.length ×ˢ Finset.range (b.foldr max 0 + s * b.length)).powerset.filter
        (IsSRookPlacement s b) := by rfl

@[simp, grind =] lemma mem_sRookPlacements {s : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} :
    φ ∈ sRookPlacements s b ↔ IsSRookPlacement s b φ := by
  rw [sRookPlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ hc ↦
    mem_realizedBoard_box_of_isFilePlacement h.isFilePlacement ((isRookPlacement_iff.mp h).1 hc),
      h⟩⟩

@[simp] lemma sRookPlacements_zero (b : List ℕ) :
    sRookPlacements 0 b = rookPlacements (columnBoard b) := by ext φ; simp

/-- The finite set of all `k`-rook `s`-row-creation placements on `b`. -/
def sRookPlacementsOfCard (s : ℕ) (b : List ℕ) (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (sRookPlacements s b).filter fun φ ↦ #φ = k

lemma sRookPlacementsOfCard_def (s : ℕ) (b : List ℕ) (k : ℕ) :
    sRookPlacementsOfCard s b k = (sRookPlacements s b).filter fun φ ↦ #φ = k := by rfl

@[grind =] lemma mem_sRookPlacementsOfCard {s : ℕ} {b : List ℕ} {k : ℕ}
    {φ : Finset (ℕ × ℕ)} :
    φ ∈ sRookPlacementsOfCard s b k ↔ IsSRookPlacement s b φ ∧ #φ = k := by
  rw [sRookPlacementsOfCard_def, Finset.mem_filter, mem_sRookPlacements]

@[simp] lemma sRookPlacementsOfCard_zero (s : ℕ) (b : List ℕ) :
    sRookPlacementsOfCard s b 0 = {∅} := by
  ext φ; simp only [mem_sRookPlacementsOfCard, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isSRookPlacement_empty s b, h⟩⟩

@[simp] lemma sRookPlacementsOfCard_zero_param (b : List ℕ) (k : ℕ) :
    sRookPlacementsOfCard 0 b k = rookPlacementsOfCard (columnBoard b) k := by
  ext φ; simp [mem_sRookPlacementsOfCard, mem_rookPlacementsOfCard]

@[simp] lemma sRookPlacementsOfCard_nil_succ (s k : ℕ) :
    sRookPlacementsOfCard s [] (k + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro φ hφ
  have hsub : φ = ∅ := Finset.subset_empty.mp
    (by simpa using (isRookPlacement_iff.mp (mem_sRookPlacementsOfCard.mp hφ).1).1)
  have := (mem_sRookPlacementsOfCard.mp hφ).2; simp [hsub] at this

/-- The `k`-th **$s$-row-creation rook number** of `b`. -/
def sRookNumber (s : ℕ) (b : List ℕ) (k : ℕ) : ℕ := #(sRookPlacementsOfCard s b k)

lemma sRookNumber_def (s : ℕ) (b : List ℕ) (k : ℕ) :
    sRookNumber s b k = #(sRookPlacementsOfCard s b k) := by rfl

@[simp] lemma sRookNumber_zero_param (b : List ℕ) (k : ℕ) :
    sRookNumber 0 b k = rookNumber (columnBoard b) k := by
  rw [sRookNumber_def, sRookPlacementsOfCard_zero_param, rookNumber_def]

@[simp] lemma sRookNumber_zero_card (s : ℕ) (b : List ℕ) : sRookNumber s b 0 = 1 := by
  rw [sRookNumber_def, sRookPlacementsOfCard_zero, Finset.card_singleton]

@[simp] lemma sRookNumber_nil_succ (s k : ℕ) : sRookNumber s [] (k + 1) = 0 := by
  rw [sRookNumber_def, sRookPlacementsOfCard_nil_succ, Finset.card_empty]

/-- If `b.length < k`, no `k`-rook `s`-row-creation placement exists on `b`. -/
lemma sRookNumber_eq_zero_of_length_lt {s : ℕ} {b : List ℕ} {k : ℕ} (hk : b.length < k) :
    sRookNumber s b k = 0 := by
  rw [sRookNumber_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro φ hφ
  have := card_le_length_of_isSFilePlacement (mem_sRookPlacementsOfCard.mp hφ).1.isFilePlacement
  have := (mem_sRookPlacementsOfCard.mp hφ).2; omega

/-- At `s = 0`, if every column of `b` has height at most `h < k`, then `sRookNumber 0 b k = 0`. -/
lemma sRookNumber_zero_eq_zero_of_lt {b : List ℕ} {h k : ℕ} (hb : ∀ x ∈ b, x ≤ h)
    (hk : h < k) : sRookNumber 0 b k = 0 := by
  rw [sRookNumber_zero_param]; exact rookNumber_columnBoard_eq_zero_of_lt hb hk

end RealizedBoards

/-! ### 2. Unrestricted $(s - 1)$-row-creation file equivalence -/

section SFilePlacements

/-- A placement `φ` is an **`m`-row-creation file placement** on `b` if `φ` is a file placement
on `realizedBoard m b φ`. -/
def IsSFilePlacement (m : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) : Prop :=
  IsFilePlacement (realizedBoard m b φ) φ

lemma isSFilePlacement_def (m : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    IsSFilePlacement m b φ ↔ IsFilePlacement (realizedBoard m b φ) φ := Iff.rfl

@[simp, grind =] lemma isSFilePlacement_iff {m : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} :
    IsSFilePlacement m b φ ↔ IsFilePlacement (realizedBoard m b φ) φ := Iff.rfl

/-- Decidability of `PaperLib.RookBoard.IsSFilePlacement`. -/
instance instDecidableIsSFilePlacement (m : ℕ) (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    Decidable (IsSFilePlacement m b φ) := decidable_of_iff' _ (isSFilePlacement_def m b φ)

lemma isSFilePlacement_zero (b : List ℕ) (φ : Finset (ℕ × ℕ)) :
    IsSFilePlacement 0 b φ ↔ IsFilePlacement (columnBoard b) φ := by simp

lemma isSFilePlacement_empty (m : ℕ) (b : List ℕ) : IsSFilePlacement m b ∅ := by simp

/-- The finite set of all `m`-row-creation file placements on `b`. -/
def sFilePlacements (m : ℕ) (b : List ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range b.length ×ˢ Finset.range (b.foldr max 0 + m * b.length)).powerset.filter
    (IsSFilePlacement m b)

lemma sFilePlacements_def (m : ℕ) (b : List ℕ) :
    sFilePlacements m b =
      (Finset.range b.length ×ˢ Finset.range (b.foldr max 0 + m * b.length)).powerset.filter
        (IsSFilePlacement m b) := by rfl

@[simp, grind =] lemma mem_sFilePlacements {m : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} :
    φ ∈ sFilePlacements m b ↔ IsSFilePlacement m b φ := by
  rw [sFilePlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨fun _ hc ↦ mem_realizedBoard_box_of_isFilePlacement h ((isFilePlacement_iff.mp h).1 hc), h⟩⟩

/-- The finite set of all `k`-rook `m`-row-creation file placements on `b`. -/
def sFilePlacementsOfCard (m : ℕ) (b : List ℕ) (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (sFilePlacements m b).filter fun φ ↦ #φ = k

lemma sFilePlacementsOfCard_def (m : ℕ) (b : List ℕ) (k : ℕ) :
    sFilePlacementsOfCard m b k = (sFilePlacements m b).filter fun φ ↦ #φ = k := by rfl

@[grind =] lemma mem_sFilePlacementsOfCard {m : ℕ} {b : List ℕ} {k : ℕ}
    {φ : Finset (ℕ × ℕ)} :
    φ ∈ sFilePlacementsOfCard m b k ↔ IsSFilePlacement m b φ ∧ #φ = k := by
  rw [sFilePlacementsOfCard_def, Finset.mem_filter, mem_sFilePlacements]

@[simp] lemma sFilePlacementsOfCard_zero (m : ℕ) (b : List ℕ) :
    sFilePlacementsOfCard m b 0 = {∅} := by
  ext φ; simp only [mem_sFilePlacementsOfCard, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isSFilePlacement_empty m b, h⟩⟩

@[simp] lemma sFilePlacementsOfCard_zero_param (b : List ℕ) (k : ℕ) :
    sFilePlacementsOfCard 0 b k = filePlacementsOfCard (columnBoard b) k := by
  ext φ; simp [mem_sFilePlacementsOfCard, mem_filePlacementsOfCard]

/-- The `k`-th **$m$-row-creation file number** of `b`. -/
def sFileNumber (m : ℕ) (b : List ℕ) (k : ℕ) : ℕ := #(sFilePlacementsOfCard m b k)

lemma sFileNumber_def (m : ℕ) (b : List ℕ) (k : ℕ) :
    sFileNumber m b k = #(sFilePlacementsOfCard m b k) := by rfl

@[simp] lemma sFileNumber_zero_param (b : List ℕ) (k : ℕ) :
    sFileNumber 0 b k = fileNumber (columnBoard b) k := by
  rw [sFileNumber_def, sFilePlacementsOfCard_zero_param, fileNumber_def]

@[simp] lemma sFileNumber_zero_card (m : ℕ) (b : List ℕ) : sFileNumber m b 0 = 1 := by
  rw [sFileNumber_def, sFilePlacementsOfCard_zero, Finset.card_singleton]

/-- If `b.length < k`, no `k`-rook `m`-row-creation file placement exists on `b`. -/
lemma sFileNumber_eq_zero_of_length_lt {m : ℕ} {b : List ℕ} {k : ℕ} (hk : b.length < k) :
    sFileNumber m b k = 0 := by
  rw [sFileNumber_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro φ hφ
  have := card_le_length_of_isSFilePlacement (mem_sFilePlacementsOfCard.mp hφ).1
  have := (mem_sFilePlacementsOfCard.mp hφ).2; omega

@[simp] lemma sFileNumber_nil_succ (m k : ℕ) : sFileNumber m [] (k + 1) = 0 :=
  sFileNumber_eq_zero_of_length_lt (Nat.zero_lt_succ k)

private lemma filter_fst_lt_of_forall_lt {b : List ℕ} {φ : Finset (ℕ × ℕ)}
    (h : ∀ c ∈ φ, c.1 < b.length) : (φ.filter fun r ↦ r.1 < b.length) = φ := by
  ext c; exact ⟨fun hc ↦ (Finset.mem_filter.mp hc).1, fun hc ↦ Finset.mem_filter.mpr ⟨hc, h c hc⟩⟩

private lemma filter_fst_lt_insert_length {b : List ℕ} {φ₀ : Finset (ℕ × ℕ)}
    (h : ∀ c ∈ φ₀, c.1 < b.length) (j : ℕ) :
    ((insert (b.length, j) φ₀).filter fun r ↦ r.1 < b.length) = φ₀ := by
  ext c; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h1, hlt⟩ ↦ h1.resolve_left fun heq ↦ by
      rw [heq] at hlt; exact (Nat.lt_irrefl _) hlt,
    fun hc ↦ ⟨Or.inr hc, h c hc⟩⟩

private lemma insert_length_injOn {b : List ℕ} {φ₀ : Finset (ℕ × ℕ)}
    (h : ∀ c ∈ φ₀, c.1 < b.length) (S : Finset ℕ) :
    Set.InjOn (fun j ↦ insert (b.length, j) φ₀) S := fun j₁ _ j₂ _ heq ↦ by
  dsimp only at heq
  rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self (b.length, j₁) φ₀) with h' | h'
  · exact (Prod.mk.inj h').2
  · exact False.elim ((Nat.lt_irrefl b.length) (h _ h'))

private lemma fiber_length_disjoint {b : List ℕ} {P : Finset (Finset (ℕ × ℕ))}
    (hsubP : ∀ φ ∈ P, ∀ c ∈ φ, c.1 < b.length) (S : Finset (ℕ × ℕ) → Finset ℕ) :
    Set.PairwiseDisjoint (P : Set (Finset (ℕ × ℕ)))
      (fun φ₀ ↦ (S φ₀).image fun j ↦ insert (b.length, j) φ₀) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro φ h1 h2
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
  have hfl := congrArg (fun τ : Finset (ℕ × ℕ) ↦ τ.filter fun c ↦ c.1 < b.length) heq
  rw [filter_fst_lt_insert_length (hsubP φ₂ hφ₂) j₂,
    filter_fst_lt_insert_length (hsubP φ₁ hφ₁) j₁] at hfl
  exact hne hfl.symm

private lemma split_realized_concat (s : ℕ) (b : List ℕ) (m : ℕ)
    (P : Finset (Finset (ℕ × ℕ))) (hsubP : ∀ φ ∈ P, φ ⊆ realizedBoard s (b ++ [m]) φ) :
    P = P.filter (fun φ ↦ ∀ c ∈ φ, c.1 < b.length) ∪
        P.filter (fun φ ↦ ∃ c ∈ φ, c.1 = b.length) ∧
      Disjoint (P.filter fun φ ↦ ∀ c ∈ φ, c.1 < b.length)
        (P.filter fun φ ↦ ∃ c ∈ φ, c.1 = b.length) := by
  refine ⟨?_, Finset.disjoint_filter.mpr fun φ _ ha ⟨c, hc, heq⟩ ↦
    (Nat.lt_irrefl _) (heq ▸ ha c hc)⟩
  ext φ; simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ hφ.elim (fun x ↦ x.1) (fun x ↦ x.1)⟩
  by_cases hall : ∀ c ∈ φ, c.1 < b.length
  · exact Or.inl ⟨hφ, hall⟩
  · push Not at hall; obtain ⟨c, hc, hge⟩ := hall
    have hlt : c.1 < b.length + 1 := by simpa using (mem_realizedBoard.mp (hsubP φ hφ hc)).1
    exact Or.inr ⟨hφ, c, hc, by omega⟩

private lemma isFilePlacement_realizedBoard_forall_lt {m : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)}
    (hφ : IsFilePlacement (realizedBoard m b φ) φ) : ∀ c ∈ φ, c.1 < b.length :=
  fun _ hc ↦ (mem_realizedBoard.mp ((isFilePlacement_iff.mp hφ).1 hc)).1

private lemma subset_realizedBoard_concat_avoid_iff {s : ℕ} {b : List ℕ} {m : ℕ}
    {φ : Finset (ℕ × ℕ)} :
    (φ ⊆ realizedBoard s (b ++ [m]) φ ∧ ∀ c ∈ φ, c.1 < b.length) ↔
      φ ⊆ realizedBoard s b φ := by
  constructor
  · rintro ⟨hsub, hall⟩ c hc
    have hmem := hsub hc
    rw [realizedBoard_concat, filter_fst_lt_of_forall_lt hall, Finset.mem_union,
      Finset.mem_image] at hmem
    exact hmem.elim id fun ⟨_, _, heq⟩ ↦ by
      have h := hall c hc; rw [← heq] at h; exact False.elim ((Nat.lt_irrefl _) h)
  · intro hsub
    have hall : ∀ c ∈ φ, c.1 < b.length := fun c hc ↦ (mem_realizedBoard.mp (hsub hc)).1
    refine ⟨fun c hc ↦ ?_, hall⟩
    rw [realizedBoard_concat, filter_fst_lt_of_forall_lt hall, Finset.mem_union]
    exact Or.inl (hsub hc)

private lemma realizedBoard_concat_hit_erase {s : ℕ} {b : List ℕ} {m k j : ℕ}
    {φ : Finset (ℕ × ℕ)} (hsub : φ ⊆ realizedBoard s (b ++ [m]) φ) (hcard : #φ = k + 1)
    (hj : (b.length, j) ∈ φ) (hcol : ∀ r ∈ φ, r ≠ (b.length, j) → r.1 ≠ b.length) :
    φ.erase (b.length, j) ⊆ realizedBoard s b (φ.erase (b.length, j)) ∧
      #(φ.erase (b.length, j)) = k ∧ j < m + s * k := by
  let φ₀ := φ.erase (b.length, j)
  have hall₀ : ∀ r ∈ φ₀, r.1 < b.length := fun r hr ↦ by
    have hlt : r.1 < b.length + 1 := by
      simpa using (mem_realizedBoard.mp (hsub (Finset.mem_of_mem_erase hr))).1
    have hne := hcol r (Finset.mem_of_mem_erase hr) (Finset.mem_erase.mp hr).1; omega
  have hfilt : (φ.filter fun r ↦ r.1 < b.length) = φ₀ := by
    ext r; simp only [Finset.mem_filter, φ₀, Finset.mem_erase]
    exact ⟨fun ⟨hr, hlt⟩ ↦ ⟨fun heq ↦ by rw [heq] at hlt; exact (Nat.lt_irrefl _) hlt, hr⟩,
      fun ⟨hne, hr⟩ ↦ ⟨hr, hall₀ r (Finset.mem_erase.mpr ⟨hne, hr⟩)⟩⟩
  have hsub₀ : φ₀ ⊆ realizedBoard s b φ₀ := fun r hr ↦ by
    have hmem := hsub (Finset.mem_of_mem_erase hr)
    rw [realizedBoard_concat, hfilt, Finset.mem_union, Finset.mem_image] at hmem
    exact hmem.elim id fun ⟨_, _, heq⟩ ↦ by
      have h := hall₀ r hr; rw [← heq] at h; exact False.elim ((Nat.lt_irrefl _) h)
  have hcard₀ : #φ₀ = k := by
    have h1 := Finset.card_erase_add_one hj; change #φ₀ + 1 = #φ at h1; omega
  have hj_lt : j < m + s * k := by
    have hmem := hsub hj
    rw [realizedBoard_concat, hfilt, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with hb | ⟨j', hj', heq⟩
    · exact False.elim ((Nat.lt_irrefl b.length) (mem_realizedBoard.mp hb).1)
    · rw [← (Prod.mk.inj heq).2, ← hcard₀]; exact Finset.mem_range.mp hj'
  exact ⟨hsub₀, hcard₀, hj_lt⟩

private lemma realizedBoard_concat_hit_insert {s : ℕ} {b : List ℕ} {m k j : ℕ}
    {φ₀ : Finset (ℕ × ℕ)} (hsub₀ : φ₀ ⊆ realizedBoard s b φ₀) (hcard₀ : #φ₀ = k)
    (hj : j < m + s * k) :
    insert (b.length, j) φ₀ ⊆ realizedBoard s (b ++ [m]) (insert (b.length, j) φ₀) ∧
      #(insert (b.length, j) φ₀) = k + 1 := by
  have hall₀ : ∀ r ∈ φ₀, r.1 < b.length := fun r hr ↦ (mem_realizedBoard.mp (hsub₀ hr)).1
  have hj_not : (b.length, j) ∉ φ₀ := fun hm ↦ (Nat.lt_irrefl b.length) (hall₀ _ hm)
  refine ⟨fun c hc ↦ ?_, by rw [Finset.card_insert_of_notMem hj_not, hcard₀]⟩
  rw [realizedBoard_concat, filter_fst_lt_insert_length hall₀ j, Finset.mem_union, Finset.mem_image]
  rcases Finset.mem_insert.mp hc with rfl | hc₀
  · exact Or.inr ⟨j, Finset.mem_range.mpr (by simpa [hcard₀] using hj), rfl⟩
  · exact Or.inl (hsub₀ hc₀)

private lemma isSFilePlacement_concat_avoid_iff {m : ℕ} {b : List ℕ} {h : ℕ}
    {φ : Finset (ℕ × ℕ)} :
    (IsSFilePlacement m (b ++ [h]) φ ∧ ∀ c ∈ φ, c.1 < b.length) ↔ IsSFilePlacement m b φ := by
  simp only [isSFilePlacement_iff, isFilePlacement_iff]
  exact ⟨fun ⟨⟨hs, hc⟩, ha⟩ ↦ ⟨subset_realizedBoard_concat_avoid_iff.mp ⟨hs, ha⟩, hc⟩,
    fun ⟨hs, hc⟩ ↦ let ⟨hs', ha⟩ := subset_realizedBoard_concat_avoid_iff.mpr hs
      ⟨⟨hs', hc⟩, ha⟩⟩

/-- Column-extension recurrence for `sFileNumber`:
`sFileNumber m (b ++ [h]) (k + 1) = sFileNumber m b (k + 1) + (h + k * m) * sFileNumber m b k`. -/
theorem sFileNumber_concat_succ (m : ℕ) (b : List ℕ) (h k : ℕ) :
    sFileNumber m (b ++ [h]) (k + 1) =
      sFileNumber m b (k + 1) + (h + k * m) * sFileNumber m b k := by
  let P := sFilePlacementsOfCard m (b ++ [h]) (k + 1)
  obtain ⟨hsplit, hdisj⟩ := split_realized_concat m b h P
    (fun φ hφ ↦ (isFilePlacement_iff.mp (mem_sFilePlacementsOfCard.mp hφ).1).1)
  have havoid : P.filter (fun φ ↦ ∀ c ∈ φ, c.1 < b.length) = sFilePlacementsOfCard m b (k + 1) := by
    ext φ; simp only [Finset.mem_filter, P, mem_sFilePlacementsOfCard]
    exact ⟨fun ⟨⟨hf, hc⟩, ha⟩ ↦ ⟨isSFilePlacement_concat_avoid_iff.mp ⟨hf, ha⟩, hc⟩,
      fun ⟨hf, hc⟩ ↦ let ⟨hf', ha⟩ := isSFilePlacement_concat_avoid_iff.mpr hf; ⟨⟨hf', hc⟩, ha⟩⟩
  let fiber : Finset (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)) := fun φ₀ ↦
    (Finset.range (h + k * m)).image fun j ↦ insert (b.length, j) φ₀
  have hhit : P.filter (fun φ ↦ ∃ c ∈ φ, c.1 = b.length) =
      (sFilePlacementsOfCard m b k).biUnion fiber := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_biUnion, P, mem_sFilePlacementsOfCard, fiber,
      Finset.mem_image, Finset.mem_range, isSFilePlacement_iff, isFilePlacement_iff]
    constructor
    · rintro ⟨⟨⟨hsub, hcol⟩, hcard⟩, c, hc, hcfst⟩
      have hc_mem : (b.length, c.2) ∈ φ := (Prod.ext hcfst rfl : c = (b.length, c.2)) ▸ hc
      obtain ⟨hsub₀, hcard₀, hj_lt⟩ := realizedBoard_concat_hit_erase hsub hcard hc_mem
        (fun r hr hne hf ↦ hne (hcol r hr _ hc_mem hf))
      exact ⟨φ.erase (b.length, c.2), ⟨⟨hsub₀, fun r₁ hr₁ r₂ hr₂ ↦ hcol r₁
        (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂)⟩, hcard₀⟩,
        c.2, by simpa [mul_comm] using hj_lt, Finset.insert_erase hc_mem⟩
    · rintro ⟨φ₀, ⟨⟨hsub₀, hcol₀⟩, hcard₀⟩, j, hj, rfl⟩
      have hall₀ : ∀ r ∈ φ₀, r.1 < b.length := fun r hr ↦ (mem_realizedBoard.mp (hsub₀ hr)).1
      obtain ⟨hsub, hcard⟩ := realizedBoard_concat_hit_insert hsub₀ hcard₀
        (by simpa [mul_comm] using hj)
      refine ⟨⟨⟨hsub, fun c₁ hc₁ c₂ hc₂ hfst ↦ ?_⟩, hcard⟩,
        (b.length, j), Finset.mem_insert_self _ _, rfl⟩
      rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hc₂ with rfl | h2
      · rfl
      · have := hall₀ c₂ h2; dsimp at hfst; omega
      · have := hall₀ c₁ h1; dsimp at hfst; omega
      · exact hcol₀ c₁ h1 c₂ h2 hfst
  have hlt : ∀ φ₀ ∈ sFilePlacementsOfCard m b k, ∀ c ∈ φ₀, c.1 < b.length := fun _ hφ₀ ↦
    isFilePlacement_realizedBoard_forall_lt (mem_sFilePlacementsOfCard.mp hφ₀).1
  rw [sFileNumber_def, show sFilePlacementsOfCard m (b ++ [h]) (k + 1) = P from rfl,
    hsplit, Finset.card_union_of_disjoint hdisj, havoid, hhit,
    Finset.card_biUnion (fiber_length_disjoint hlt _),
    Finset.sum_congr rfl fun φ₀ hφ₀ ↦ by
      rw [Finset.card_image_of_injOn (insert_length_injOn (hlt φ₀ hφ₀) _), Finset.card_range],
    Finset.sum_const, smul_eq_mul, mul_comm, sFileNumber_def, sFileNumber_def]

end SFilePlacements

/-! ### 3. 5-class box partition and $(p, q)$-placement weights -/

section BoxPartition

/-- The $t$-boxes of `φ` on `B`: non-rook cells lying strictly above some rook in their column
and not to the left of any rook in their row. -/
def tBoxes (B φ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (B \ φ).filter fun c ↦
    (∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∧ (∀ r ∈ φ, r.2 = c.2 → c.1 ≤ r.1)

lemma tBoxes_def (B φ : Finset (ℕ × ℕ)) :
    tBoxes B φ = (B \ φ).filter fun c ↦
      (∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∧ (∀ r ∈ φ, r.2 = c.2 → c.1 ≤ r.1) := by rfl

@[grind =] lemma mem_tBoxes {B φ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ tBoxes B φ ↔ c ∈ B \ φ ∧
      (∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∧ (∀ r ∈ φ, r.2 = c.2 → c.1 ≤ r.1) := by
  rw [tBoxes_def, Finset.mem_filter]

@[simp] lemma tBoxes_empty (B : Finset (ℕ × ℕ)) : tBoxes B ∅ = ∅ := by
  ext c; simp [mem_tBoxes]

/-- The $l$-boxes of `φ` on `B`: non-rook cells lying strictly to the left of some rook in their
row and in a column containing no rook. -/
def lBoxes (B φ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (B \ φ).filter fun c ↦
    (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1) ∧ (∀ r ∈ φ, r.1 ≠ c.1)

lemma lBoxes_def (B φ : Finset (ℕ × ℕ)) :
    lBoxes B φ = (B \ φ).filter fun c ↦
      (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1) ∧ (∀ r ∈ φ, r.1 ≠ c.1) := by rfl

@[grind =] lemma mem_lBoxes {B φ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ lBoxes B φ ↔ c ∈ B \ φ ∧
      (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1) ∧ (∀ r ∈ φ, r.1 ≠ c.1) := by
  rw [lBoxes_def, Finset.mem_filter]

@[simp] lemma lBoxes_empty (B : Finset (ℕ × ℕ)) : lBoxes B ∅ = ∅ := by
  ext c; simp [mem_lBoxes]

/-- The $p$-weighted cells of `φ` on `B`, defined as `tBoxes B φ ∪ lBoxes B φ`. -/
def pBoxes (B φ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := tBoxes B φ ∪ lBoxes B φ

lemma pBoxes_def (B φ : Finset (ℕ × ℕ)) : pBoxes B φ = tBoxes B φ ∪ lBoxes B φ := by rfl

@[grind =] lemma mem_pBoxes {B φ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ pBoxes B φ ↔ c ∈ tBoxes B φ ∨ c ∈ lBoxes B φ := by rw [pBoxes_def, Finset.mem_union]

@[simp] lemma pBoxes_empty (B : Finset (ℕ × ℕ)) : pBoxes B ∅ = ∅ := by
  rw [pBoxes_def, tBoxes_empty, lBoxes_empty, Finset.empty_union]

/-- The doubly or otherwise cancelled non-`pBoxes` cells of `φ` on `B`. -/
def cancelledBoxes (B φ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (B \ φ).filter fun c ↦
    ((∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∨ (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1)) ∧ c ∉ pBoxes B φ

lemma cancelledBoxes_def (B φ : Finset (ℕ × ℕ)) :
    cancelledBoxes B φ = (B \ φ).filter fun c ↦
      ((∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∨ (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1)) ∧
        c ∉ pBoxes B φ := by rfl

@[grind =] lemma mem_cancelledBoxes {B φ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ cancelledBoxes B φ ↔ c ∈ B \ φ ∧
      ((∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∨ (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1)) ∧
      c ∉ pBoxes B φ := by rw [cancelledBoxes_def, Finset.mem_filter]

@[simp] lemma cancelledBoxes_empty (B : Finset (ℕ × ℕ)) : cancelledBoxes B ∅ = ∅ := by
  ext c; simp [mem_cancelledBoxes]

lemma tBoxes_disjoint_lBoxes (B φ : Finset (ℕ × ℕ)) : Disjoint (tBoxes B φ) (lBoxes B φ) :=
  Finset.disjoint_left.mpr fun _ htc hlc ↦
    let ⟨_, ⟨r, hr, hrc, _⟩, _⟩ := mem_tBoxes.mp htc; (mem_lBoxes.mp hlc).2.2 r hr hrc

lemma card_pBoxes (B φ : Finset (ℕ × ℕ)) : #(pBoxes B φ) = #(tBoxes B φ) + #(lBoxes B φ) := by
  rw [pBoxes_def, Finset.card_union_of_disjoint (tBoxes_disjoint_lBoxes B φ)]

lemma pBoxes_disjoint_rookUncancelled (B φ : Finset (ℕ × ℕ)) :
    Disjoint (pBoxes B φ) (rookUncancelled B φ) := by
  rw [Finset.disjoint_left]; intro c hpc huc
  obtain ⟨_, hcol, hrow⟩ := mem_rookUncancelled.mp huc
  rcases mem_pBoxes.mp hpc with htc | hlc
  · obtain ⟨_, ⟨r, hr, hrfst, _⟩, _⟩ := mem_tBoxes.mp htc; have := hcol r hr hrfst; omega
  · obtain ⟨_, ⟨r, hr, hrsnd, _⟩, _⟩ := mem_lBoxes.mp hlc; have := hrow r hr hrsnd; omega

lemma cancelledBoxes_disjoint_pBoxes (B φ : Finset (ℕ × ℕ)) :
    Disjoint (cancelledBoxes B φ) (pBoxes B φ) :=
  Finset.disjoint_left.mpr fun _ hc ↦ (mem_cancelledBoxes.mp hc).2.2

lemma cancelledBoxes_disjoint_rookUncancelled (B φ : Finset (ℕ × ℕ)) :
    Disjoint (cancelledBoxes B φ) (rookUncancelled B φ) := by
  rw [Finset.disjoint_left]; intro c hcc huc
  obtain ⟨_, hcol, hrow⟩ := mem_rookUncancelled.mp huc
  rcases (mem_cancelledBoxes.mp hcc).2.1 with ⟨r, hr, hrfst, _⟩ | ⟨r, hr, hrsnd, _⟩
  · have := hcol r hr hrfst; omega
  · have := hrow r hr hrsnd; omega

/-- Every cell of `B` containing a subset `φ ⊆ B` partitions disjointly into `φ`,
`tBoxes B φ`, `lBoxes B φ`, `cancelledBoxes B φ`, and `rookUncancelled B φ`. -/
theorem box_partition_union {B φ : Finset (ℕ × ℕ)} (hsub : φ ⊆ B) :
    φ ∪ pBoxes B φ ∪ cancelledBoxes B φ ∪ rookUncancelled B φ = B := by
  ext c; simp only [Finset.mem_union]
  constructor
  · rintro (((hc | hpc) | hcc) | huc)
    · exact hsub hc
    · exact (mem_pBoxes.mp hpc).elim
        (fun h ↦ (Finset.mem_sdiff.mp (mem_tBoxes.mp h).1).1)
        (fun h ↦ (Finset.mem_sdiff.mp (mem_lBoxes.mp h).1).1)
    · exact (Finset.mem_sdiff.mp (mem_cancelledBoxes.mp hcc).1).1
    · exact (mem_rookUncancelled.mp huc).1
  · intro hcB
    by_cases hcφ : c ∈ φ
    · exact Or.inl (Or.inl (Or.inl hcφ))
    · by_cases hpc : c ∈ pBoxes B φ
      · exact Or.inl (Or.inl (Or.inr hpc))
      · by_cases hcan :
            (∃ r ∈ φ, r.1 = c.1 ∧ c.2 < r.2) ∨ (∃ r ∈ φ, r.2 = c.2 ∧ r.1 < c.1)
        · exact Or.inl (Or.inr (mem_cancelledBoxes.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hcB, hcφ⟩, hcan, hpc⟩))
        · refine Or.inr (mem_rookUncancelled.mpr ⟨hcB, fun r hr hfst ↦ ?_, fun r hr hsnd ↦ ?_⟩)
          · by_contra hle; exact hcan (Or.inl ⟨r, hr, hfst,
              lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hcφ ((Prod.ext hfst h.symm) ▸ hr)⟩)
          · by_contra hle; exact hcan (Or.inr ⟨r, hr, hsnd,
              lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hcφ ((Prod.ext h hsnd) ▸ hr)⟩)

/-- For a non-attacking rook placement `φ` on `B`, `c ∈ pBoxes B φ` iff `c` is a non-rook cell
lying above or to the left of some rook `r ∈ φ`, not to the left of any `r' ≠ r`, and not in the
column of any `r' ≠ r`. -/
theorem mem_pBoxes_iff_exists_witness_of_isRookPlacement {B φ : Finset (ℕ × ℕ)}
    (hφ : IsRookPlacement B φ) {c : ℕ × ℕ} :
    c ∈ pBoxes B φ ↔ c ∈ B \ φ ∧ ∃ r ∈ φ,
      ((r.1 = c.1 ∧ c.2 < r.2) ∨ (r.2 = c.2 ∧ r.1 < c.1)) ∧
      (∀ r' ∈ φ, r' ≠ r → ¬ (r'.2 = c.2 ∧ r'.1 < c.1)) ∧
      (∀ r' ∈ φ, r' ≠ r → r'.1 ≠ c.1) := by
  constructor
  · intro hpc; rcases mem_pBoxes.mp hpc with htc | hlc
    · obtain ⟨hcs, ⟨r, hr, hrfst, hlt⟩, hrow⟩ := mem_tBoxes.mp htc
      exact ⟨hcs, r, hr, Or.inl ⟨hrfst, hlt⟩,
        fun r' hr' _ ⟨hs, hf⟩ ↦ absurd hf (not_lt.mpr (hrow r' hr' hs)),
        fun r' hr' hne hfst ↦ ((isRookPlacement_iff.mp hφ).2 r' hr' r hr hne).1
          (hfst.trans hrfst.symm)⟩
    · obtain ⟨hcs, ⟨r, hr, hrsnd, hlt⟩, hcol⟩ := mem_lBoxes.mp hlc
      exact ⟨hcs, r, hr, Or.inr ⟨hrsnd, hlt⟩,
        fun r' hr' hne ⟨hs, _⟩ ↦ ((isRookPlacement_iff.mp hφ).2 r' hr' r hr hne).2
          (hs.trans hrsnd.symm),
        fun r' hr' _ ↦ hcol r' hr'⟩
  · rintro ⟨hcs, r, hr, (⟨hrfst, hlt⟩ | ⟨hrsnd, hlt⟩), hnotleft, hnotcol⟩
    · refine mem_pBoxes.mpr (Or.inl (mem_tBoxes.mpr
        ⟨hcs, ⟨r, hr, hrfst, hlt⟩, fun r' hr' hs ↦ ?_⟩))
      by_contra hlt'
      exact hnotleft r' hr' (fun heq ↦ by rw [heq] at hs; omega) ⟨hs, not_le.mp hlt'⟩
    · exact mem_pBoxes.mpr (Or.inr (mem_lBoxes.mpr ⟨hcs, ⟨r, hr, hrsnd, hlt⟩, fun r' hr' ↦
        if hne : r' = r then by subst hne; omega else hnotcol r' hr' hne⟩))

/-- The $(h, p, q)$-weight of `φ` on `B`: `h ^ #φ * p ^ #(pBoxes B φ) * q ^ rookWeight B φ`. -/
def pqPlacementWeight {R : Type*} [Semiring R] (h p q : R) (B φ : Finset (ℕ × ℕ)) : R :=
  h ^ #φ * p ^ #(pBoxes B φ) * q ^ rookWeight B φ

lemma pqPlacementWeight_def {R : Type*} [Semiring R] (h p q : R) (B φ : Finset (ℕ × ℕ)) :
    pqPlacementWeight h p q B φ = h ^ #φ * p ^ #(pBoxes B φ) * q ^ rookWeight B φ := by rfl

@[simp] lemma pqPlacementWeight_empty {R : Type*} [Semiring R] (h p q : R)
    (B : Finset (ℕ × ℕ)) : pqPlacementWeight h p q B ∅ = q ^ #B := by simp [pqPlacementWeight_def]

lemma map_pqPlacementWeight {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (h p q : R) (B φ : Finset (ℕ × ℕ)) :
    f (pqPlacementWeight h p q B φ) = pqPlacementWeight (f h) (f p) (f q) B φ := by
  simp [pqPlacementWeight_def]

/-- The $k$-th $(p, q)$-deformed $s$-row-creation rook number of `b` over a semiring `R`. -/
def qSRookNumber {R : Type*} [Semiring R] (s : ℕ) (h p q : R) (b : List ℕ) (k : ℕ) : R :=
  ∑ φ ∈ sRookPlacementsOfCard s b k, pqPlacementWeight h p q (realizedBoard s b φ) φ

lemma qSRookNumber_def {R : Type*} [Semiring R] (s : ℕ) (h p q : R) (b : List ℕ) (k : ℕ) :
    qSRookNumber s h p q b k =
      ∑ φ ∈ sRookPlacementsOfCard s b k, pqPlacementWeight h p q (realizedBoard s b φ) φ := by rfl

end BoxPartition

/-! ### 4. Identities and column-extension recurrences for `qSRookNumber` -/

section QSRookIdentities

/-- For `k = 0`, `qSRookNumber s h p q b 0 = q ^ b.sum` over any semiring `R`. -/
@[simp] lemma qSRookNumber_zero_card {R : Type*} [Semiring R] (s : ℕ) (h p q : R)
    (b : List ℕ) : qSRookNumber s h p q b 0 = q ^ b.sum := by
  rw [qSRookNumber_def, sRookPlacementsOfCard_zero, Finset.sum_singleton, realizedBoard_empty,
    pqPlacementWeight_empty, card_columnBoard]

/-- On the empty column list, `qSRookNumber s h p q [] (k + 1) = 0`. -/
@[simp] lemma qSRookNumber_nil_succ {R : Type*} [Semiring R] (s : ℕ) (h p q : R) (k : ℕ) :
    qSRookNumber s h p q [] (k + 1) = 0 := by
  rw [qSRookNumber_def, sRookPlacementsOfCard_nil_succ, Finset.sum_empty]

/-- If `b.length < k`, then `qSRookNumber s h p q b k = 0`. -/
lemma qSRookNumber_eq_zero_of_length_lt {R : Type*} [Semiring R] (s : ℕ) (h p q : R)
    {b : List ℕ} {k : ℕ} (hk : b.length < k) : qSRookNumber s h p q b k = 0 := by
  have h0 := sRookNumber_eq_zero_of_length_lt (s := s) hk
  rw [sRookNumber_def, Finset.card_eq_zero] at h0; rw [qSRookNumber_def, h0, Finset.sum_empty]

/-- At `s = 0`, if every column of `b` has height at most `m < k`, then
`qSRookNumber 0 h p q b k = 0`. -/
lemma qSRookNumber_zero_eq_zero_of_lt {R : Type*} [Semiring R] (h p q : R)
    {b : List ℕ} {m k : ℕ} (hb : ∀ x ∈ b, x ≤ m) (hk : m < k) :
    qSRookNumber 0 h p q b k = 0 := by
  have h0 := sRookNumber_zero_eq_zero_of_lt hb hk
  rw [sRookNumber_def, Finset.card_eq_zero] at h0; rw [qSRookNumber_def, h0, Finset.sum_empty]

/-- Factoring the rook-count parameter:
`qSRookNumber s h p q b k = h ^ k * qSRookNumber s 1 p q b k`. -/
lemma qSRookNumber_factor_h {R : Type*} [Semiring R] (s : ℕ) (h p q : R) (b : List ℕ)
    (k : ℕ) : qSRookNumber s h p q b k = h ^ k * qSRookNumber s 1 p q b k := by
  rw [qSRookNumber_def, qSRookNumber_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  simp [pqPlacementWeight_def, (mem_sRookPlacementsOfCard.mp hφ).2, mul_assoc]

/-- Specializing `h = p = q = 1` recovers `(sRookNumber s b k : R)`. -/
@[simp] lemma qSRookNumber_one_one {R : Type*} [Semiring R] (s : ℕ) (b : List ℕ) (k : ℕ) :
    qSRookNumber s (1 : R) 1 1 b k = (sRookNumber s b k : R) := by
  simp [qSRookNumber_def, pqPlacementWeight_def, sRookNumber_def]

/-- At `s = 0` and `p = 1`, `qSRookNumber 0 h 1 q b k = h ^ k * qRookNumber q (columnBoard b) k`. -/
lemma qSRookNumber_zero_one_p {R : Type*} [Semiring R] (h q : R) (b : List ℕ) (k : ℕ) :
    qSRookNumber 0 h 1 q b k = h ^ k * qRookNumber q (columnBoard b) k := by
  rw [qSRookNumber_factor_h, qSRookNumber_def, qRookNumber_def, sRookPlacementsOfCard_zero_param]
  congr 1; exact Finset.sum_congr rfl fun φ _ ↦ by simp [pqPlacementWeight_def]

/-- Every semiring homomorphism preserves `PaperLib.RookBoard.qSRookNumber`. -/
lemma map_qSRookNumber {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s : ℕ) (h p q : R) (b : List ℕ) (k : ℕ) :
    f (qSRookNumber s h p q b k) = qSRookNumber s (f h) (f p) (f q) b k := by
  simp [qSRookNumber_def, map_sum, map_pqPlacementWeight]

private lemma sum_pow_p_q_card_filter {R : Type*} [Semiring R] (p q : R) (S : Finset ℕ) :
    ∑ j ∈ S, p ^ #(S.filter fun j' ↦ j' < j) * q ^ #(S.filter fun j' ↦ j < j') =
      PQAnalogue.pqInt p q #S := by
  induction hn : #S generalizing S with
  | zero => rw [Finset.card_eq_zero.mp hn, Finset.sum_empty, PQAnalogue.pqInt_zero]
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hne; let S' := S.erase a
    have ha : a ∈ S := S.min'_mem hne
    have hS' : #S' = n := by dsimp [S']; have := Finset.card_erase_add_one ha; omega
    have ha_lt : S.filter (fun j' ↦ j' < a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j' hj' ↦ not_lt.mpr (S.min'_le j' hj')
    have ha_gt : S.filter (fun j' ↦ a < j') = S' := by
      ext j'; simp only [Finset.mem_filter, S', Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.2.ne', h.1⟩, fun h ↦ ⟨h.2, lt_of_le_of_ne (S.min'_le j' h.2) h.1.symm⟩⟩
    have hterm : ∀ j ∈ S',
        p ^ #(S.filter fun j' ↦ j' < j) * q ^ #(S.filter fun j' ↦ j < j') =
          p * (p ^ #(S'.filter fun j' ↦ j' < j) * q ^ #(S'.filter fun j' ↦ j < j')) := by
      intro j hj
      have haj := lt_of_le_of_ne (S.min'_le j (Finset.mem_erase.mp hj).2)
        (Finset.mem_erase.mp hj).1.symm
      have hins : S.filter (fun j' ↦ j' < j) = insert a (S'.filter fun j' ↦ j' < j) := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ ↦ if h : j' = a then Or.inl h else Or.inr ⟨⟨h, h1⟩, h2⟩,
          fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨ha, haj⟩) fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      have hgt : S.filter (fun j' ↦ j < j') = S'.filter (fun j' ↦ j < j') := by
        ext j'; simp only [Finset.mem_filter, S', Finset.mem_erase]
        exact ⟨fun h ↦ ⟨⟨fun heq ↦ by rw [heq] at h; omega, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
      rw [hins, Finset.card_insert_of_notMem (by simp [S']), pow_succ', hgt, mul_assoc]
    rw [← Finset.add_sum_erase S _ ha, ha_lt, ha_gt, Finset.card_empty, pow_zero, one_mul, hS',
      Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih S' hS', add_comm,
      ← PQAnalogue.pqInt_succ_left]

private lemma mem_snd_lt_of_isSRookPlacement {s : ℕ} {b : List ℕ} {m : ℕ}
    (hb : ∀ x ∈ b, x ≤ m) {φ : Finset (ℕ × ℕ)} (hφ : IsSRookPlacement s b φ) :
    φ.image Prod.snd ⊆ Finset.range (m + s * #φ) := by
  intro j hj; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hi, hcj⟩ := mem_realizedBoard.mp ((isRookPlacement_iff.mp hφ).1 hc)
  exact Finset.mem_range.mpr (lt_of_lt_of_le hcj (Nat.add_le_add
    (hb b[c.1] (List.getElem_mem hi)) (Nat.mul_le_mul_left s (Finset.card_filter_le _ _))))

private lemma isSRookPlacement_concat_avoid_iff {s : ℕ} {b : List ℕ} {m : ℕ}
    {φ : Finset (ℕ × ℕ)} :
    (IsSRookPlacement s (b ++ [m]) φ ∧ ∀ c ∈ φ, c.1 < b.length) ↔ IsSRookPlacement s b φ := by
  simp only [isSRookPlacement_iff, isRookPlacement_iff]
  exact ⟨fun ⟨⟨hs, hna⟩, ha⟩ ↦ ⟨subset_realizedBoard_concat_avoid_iff.mp ⟨hs, ha⟩, hna⟩,
    fun ⟨hs, hna⟩ ↦ let ⟨hs', ha⟩ := subset_realizedBoard_concat_avoid_iff.mpr hs; ⟨⟨hs', hna⟩, ha⟩⟩

private lemma disjoint_realizedBoard_newCol {s : ℕ} {b : List ℕ} {φ : Finset (ℕ × ℕ)} (N : ℕ) :
    Disjoint (realizedBoard s b φ) ((Finset.range N).image fun j ↦ (b.length, j)) := by
  rw [Finset.disjoint_left]; intro c hc hnew
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hnew
  exact (Nat.lt_irrefl b.length) (mem_realizedBoard.mp hc).1

private lemma card_avail_filter_notMem {s : ℕ} {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m)
    {φ : Finset (ℕ × ℕ)} (hφ : IsSRookPlacement s b φ) :
    #((Finset.range (m + s * #φ)).filter fun j ↦ j ∉ φ.image Prod.snd) = m + s * #φ - #φ := by
  rw [show ((Finset.range (m + s * #φ)).filter fun j ↦ j ∉ φ.image Prod.snd) =
      Finset.range (m + s * #φ) \ φ.image Prod.snd from by ext j; simp [Finset.mem_sdiff],
    Finset.card_sdiff_of_subset (mem_snd_lt_of_isSRookPlacement hb hφ), Finset.card_range,
    Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ hrow ↦
      by_contra fun hne ↦ ((isRookPlacement_iff.mp hφ).2 c₁ hc₁ c₂ hc₂ hne).2 hrow]

private lemma pBoxes_subset (B φ : Finset (ℕ × ℕ)) : pBoxes B φ ⊆ B := fun _ hc ↦
  (mem_pBoxes.mp hc).elim (fun h ↦ (Finset.mem_sdiff.mp (mem_tBoxes.mp h).1).1)
    (fun h ↦ (Finset.mem_sdiff.mp (mem_lBoxes.mp h).1).1)

private lemma rookUncancelled_subset (B φ : Finset (ℕ × ℕ)) : rookUncancelled B φ ⊆ B :=
  fun _ hc ↦ (mem_rookUncancelled.mp hc).1

private lemma card_pBoxes_concat_avoid {s : ℕ} {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m)
    {φ : Finset (ℕ × ℕ)} (hφ : IsSRookPlacement s b φ) :
    #(pBoxes (realizedBoard s (b ++ [m]) φ) φ) = #(pBoxes (realizedBoard s b φ) φ) + #φ := by
  have hall : ∀ c ∈ φ, c.1 < b.length :=
    fun c hc ↦ (mem_realizedBoard.mp ((isRookPlacement_iff.mp hφ).1 hc)).1
  have hpeq : pBoxes (realizedBoard s (b ++ [m]) φ) φ =
      pBoxes (realizedBoard s b φ) φ ∪ (φ.image Prod.snd).image fun j ↦ (b.length, j) := by
    rw [realizedBoard_concat, filter_fst_lt_of_forall_lt hall]; ext c
    simp only [mem_pBoxes, mem_tBoxes, mem_lBoxes, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨⟨hcB | ⟨_, _, rfl⟩, hcnot⟩, ⟨r, hr, hrfst, _⟩, hrow⟩ |
          ⟨⟨hcB | ⟨j, _, rfl⟩, hcnot⟩, ⟨r, hr, hrsnd, _⟩, hcol⟩)
      · exact Or.inl (Or.inl ⟨⟨hcB, hcnot⟩, ⟨r, hr, hrfst, ‹_›⟩, hrow⟩)
      · have := hall r hr; dsimp at hrfst; omega
      · exact Or.inl (Or.inr ⟨⟨hcB, hcnot⟩, ⟨r, hr, hrsnd, ‹_›⟩, hcol⟩)
      · exact Or.inr ⟨j, ⟨r, hr, hrsnd⟩, rfl⟩
    · rintro ((⟨⟨hcB, hcnot⟩, hcond⟩ | ⟨⟨hcB, hcnot⟩, hcond⟩) | ⟨j, ⟨r, hr, hrsnd⟩, rfl⟩)
      · exact Or.inl ⟨⟨Or.inl hcB, hcnot⟩, hcond⟩
      · exact Or.inr ⟨⟨Or.inl hcB, hcnot⟩, hcond⟩
      · have hj := Finset.mem_range.mp
          (mem_snd_lt_of_isSRookPlacement hb hφ (Finset.mem_image.mpr ⟨r, hr, hrsnd⟩))
        refine Or.inr ⟨⟨Or.inr ⟨j, hj, rfl⟩, fun hm ↦ (Nat.lt_irrefl b.length) (hall _ hm)⟩,
          ⟨r, hr, hrsnd, hall r hr⟩, fun r' hr' heq ↦ by have := hall r' hr'; dsimp at heq; omega⟩
  rw [hpeq, Finset.card_union_of_disjoint ((disjoint_realizedBoard_newCol (m + s * #φ)).mono
      (pBoxes_subset _ _) (Finset.image_subset_image (mem_snd_lt_of_isSRookPlacement hb hφ))),
    Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
    Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ hrow ↦
      by_contra fun hne ↦ ((isRookPlacement_iff.mp hφ).2 c₁ hc₁ c₂ hc₂ hne).2 hrow]

private lemma rookWeight_concat_avoid {s : ℕ} {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m)
    {φ : Finset (ℕ × ℕ)} (hφ : IsSRookPlacement s b φ) :
    rookWeight (realizedBoard s (b ++ [m]) φ) φ =
      rookWeight (realizedBoard s b φ) φ + (m + s * #φ - #φ) := by
  have hall : ∀ c ∈ φ, c.1 < b.length :=
    fun c hc ↦ (mem_realizedBoard.mp ((isRookPlacement_iff.mp hφ).1 hc)).1
  let newCol := ((Finset.range (m + s * #φ)).filter fun j ↦ j ∉ φ.image Prod.snd).image
    fun j ↦ (b.length, j)
  have hueq : rookUncancelled (realizedBoard s (b ++ [m]) φ) φ =
      rookUncancelled (realizedBoard s b φ) φ ∪ newCol := by
    rw [realizedBoard_concat, filter_fst_lt_of_forall_lt hall]; ext c
    simp only [mem_rookUncancelled, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, newCol]
    constructor
    · rintro ⟨hcB | ⟨j, hj, rfl⟩, hcol, hrow⟩
      · exact Or.inl ⟨hcB, hcol, hrow⟩
      · exact Or.inr ⟨j, ⟨hj, fun ⟨r, hr, hrsnd⟩ ↦
          (Nat.lt_irrefl b.length) (lt_trans (hrow r hr hrsnd) (hall r hr))⟩, rfl⟩
    · rintro (⟨hcB, hcol, hrow⟩ | ⟨j, ⟨hj, hnot⟩, rfl⟩)
      · exact ⟨Or.inl hcB, hcol, hrow⟩
      · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun r hr hf ↦ by have := hall r hr; dsimp at hf; omega,
          fun r hr hs ↦ False.elim (hnot ⟨r, hr, hs⟩)⟩
  rw [rookWeight_def, hueq, Finset.card_union_of_disjoint
      ((disjoint_realizedBoard_newCol (m + s * #φ)).mono (rookUncancelled_subset _ _)
        (Finset.image_subset_image (Finset.filter_subset _ _))),
    Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
    card_avail_filter_notMem hb hφ, ← rookWeight_def]

private lemma card_pBoxes_concat_hit {s : ℕ} {b : List ℕ} {m : ℕ} {φ₀ : Finset (ℕ × ℕ)}
    (hφ₀ : IsSRookPlacement s b φ₀) {j : ℕ} :
    #(pBoxes (realizedBoard s (b ++ [m]) (insert (b.length, j) φ₀)) (insert (b.length, j) φ₀)) =
      #(pBoxes (realizedBoard s b φ₀) φ₀) +
        #(((Finset.range (m + s * #φ₀)).filter fun j' ↦ j' ∉ φ₀.image Prod.snd).filter
          fun j' ↦ j' < j) := by
  have hall₀ : ∀ r ∈ φ₀, r.1 < b.length :=
    fun r hr ↦ (mem_realizedBoard.mp ((isRookPlacement_iff.mp hφ₀).1 hr)).1
  let newCol := (((Finset.range (m + s * #φ₀)).filter fun j' ↦ j' ∉ φ₀.image Prod.snd).filter
    fun j' ↦ j' < j).image fun j' ↦ (b.length, j')
  have hpeq : pBoxes (realizedBoard s (b ++ [m]) (insert (b.length, j) φ₀))
      (insert (b.length, j) φ₀) = pBoxes (realizedBoard s b φ₀) φ₀ ∪ newCol := by
    rw [realizedBoard_concat, filter_fst_lt_insert_length hall₀ j]; ext c
    simp only [mem_pBoxes, mem_tBoxes, mem_lBoxes, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, newCol]
    constructor
    · rintro (⟨⟨hcB | ⟨j', hj', rfl⟩, hcnot⟩, ⟨r, hr, hrfst, hlt⟩, hrow⟩ |
          ⟨⟨hcB | ⟨j', _hj', rfl⟩, hcnot⟩, ⟨r, hr, hrsnd, hlt⟩, hcol⟩)
      · rcases hr with rfl | hr₀
        · dsimp at hrfst; have := (mem_realizedBoard.mp hcB).1; omega
        · exact Or.inl (Or.inl ⟨⟨hcB, fun hm ↦ hcnot (Or.inr hm)⟩,
            ⟨r, hr₀, hrfst, hlt⟩, fun r' hr' ↦ hrow r' (Or.inr hr')⟩)
      · refine Or.inr ⟨j', ⟨⟨hj', fun ⟨r', hr', hs⟩ ↦ by
            have := hrow r' (Or.inr hr') hs; have := hall₀ r' hr'; omega⟩, ?_⟩, rfl⟩
        rcases hr with rfl | hr₀
        · exact hlt
        · have := hall₀ r hr₀; dsimp at hrfst; omega
      · rcases hr with rfl | hr₀
        · dsimp at hlt; have := (mem_realizedBoard.mp hcB).1; omega
        · exact Or.inl (Or.inr ⟨⟨hcB, fun hm ↦ hcnot (Or.inr hm)⟩,
            ⟨r, hr₀, hrsnd, hlt⟩, fun r' hr' ↦ hcol r' (Or.inr hr')⟩)
      · exact False.elim (hcol (b.length, j) (Or.inl rfl) rfl)
    · rintro ((⟨⟨hcB, hcnot⟩, ⟨r, hr, hrfst, hlt⟩, hrow⟩ |
          ⟨⟨hcB, hcnot⟩, ⟨r, hr, hrsnd, hlt⟩, hcol⟩) | ⟨j', ⟨⟨hj', hnot⟩, hj'j⟩, rfl⟩)
      · have hclt := (mem_realizedBoard.mp hcB).1
        exact Or.inl ⟨⟨Or.inl hcB, fun hm ↦ hm.elim (fun h ↦ by rw [h] at hclt; omega) hcnot⟩,
          ⟨r, Or.inr hr, hrfst, hlt⟩, fun r' hr' hs ↦
            hr'.elim (fun h ↦ h ▸ hclt.le) (fun hr₀ ↦ hrow r' hr₀ hs)⟩
      · have hclt := (mem_realizedBoard.mp hcB).1
        exact Or.inr ⟨⟨Or.inl hcB, fun hm ↦ hm.elim (fun h ↦ by rw [h] at hclt; omega) hcnot⟩,
          ⟨r, Or.inr hr, hrsnd, hlt⟩, fun r' hr' heq ↦
            hr'.elim (fun h ↦ by rw [h] at heq; dsimp at heq; omega) (fun hr₀ ↦ hcol r' hr₀ heq)⟩
      · refine Or.inl ⟨⟨Or.inr ⟨j', hj', rfl⟩, fun hm ↦ hm.elim
            (fun heq ↦ by have := (Prod.mk.inj heq).2; omega)
            (fun hm₀ ↦ (Nat.lt_irrefl b.length) (hall₀ _ hm₀))⟩,
          ⟨(b.length, j), Or.inl rfl, rfl, hj'j⟩, fun r' hr' hs ↦
            hr'.elim (fun h ↦ h ▸ le_rfl) (fun hr₀ ↦ False.elim (hnot ⟨r', hr₀, hs⟩))⟩
  rw [hpeq, Finset.card_union_of_disjoint ((disjoint_realizedBoard_newCol (m + s * #φ₀)).mono
      (pBoxes_subset _ _)
      (Finset.image_subset_image ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))),
    Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2)]

private lemma rookWeight_concat_hit {s : ℕ} {b : List ℕ} {m : ℕ} {φ₀ : Finset (ℕ × ℕ)}
    (hφ₀ : IsSRookPlacement s b φ₀) {j : ℕ} :
    rookWeight (realizedBoard s (b ++ [m]) (insert (b.length, j) φ₀)) (insert (b.length, j) φ₀) =
      rookWeight (realizedBoard s b φ₀) φ₀ +
        #(((Finset.range (m + s * #φ₀)).filter fun j' ↦ j' ∉ φ₀.image Prod.snd).filter
          fun j' ↦ j < j') := by
  have hall₀ : ∀ r ∈ φ₀, r.1 < b.length :=
    fun r hr ↦ (mem_realizedBoard.mp ((isRookPlacement_iff.mp hφ₀).1 hr)).1
  let newCol := (((Finset.range (m + s * #φ₀)).filter fun j' ↦ j' ∉ φ₀.image Prod.snd).filter
    fun j' ↦ j < j').image fun j' ↦ (b.length, j')
  have hueq : rookUncancelled (realizedBoard s (b ++ [m]) (insert (b.length, j) φ₀))
      (insert (b.length, j) φ₀) = rookUncancelled (realizedBoard s b φ₀) φ₀ ∪ newCol := by
    rw [realizedBoard_concat, filter_fst_lt_insert_length hall₀ j]; ext c
    simp only [mem_rookUncancelled, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Finset.mem_insert, newCol]
    constructor
    · rintro ⟨hcB | ⟨j', hj', rfl⟩, hcol, hrow⟩
      · exact Or.inl ⟨hcB, fun r hr hf ↦ hcol r (Or.inr hr) hf,
          fun r hr hs ↦ hrow r (Or.inr hr) hs⟩
      · exact Or.inr ⟨j', ⟨⟨hj', fun ⟨r, hr, hs⟩ ↦ (Nat.lt_irrefl b.length)
          (lt_trans (hrow r (Or.inr hr) hs) (hall₀ r hr))⟩,
          hcol (b.length, j) (Or.inl rfl) rfl⟩, rfl⟩
    · rintro (⟨hcB, hcol, hrow⟩ | ⟨j', ⟨⟨hj', hnot⟩, hjj'⟩, rfl⟩)
      · have hclt := (mem_realizedBoard.mp hcB).1
        refine ⟨Or.inl hcB, fun r hr hf ↦ hr.elim
            (fun h ↦ by rw [h] at hf; dsimp at hf; omega) (fun hr₀ ↦ hcol r hr₀ hf),
          fun r hr hs ↦ hr.elim (fun h ↦ h ▸ hclt) (fun hr₀ ↦ hrow r hr₀ hs)⟩
      · refine ⟨Or.inr ⟨j', hj', rfl⟩,
          fun r hr hf ↦ hr.elim (fun h ↦ h ▸ hjj') fun hr₀ ↦ by
            have := hall₀ r hr₀; dsimp at hf; omega,
          fun r hr hs ↦ hr.elim
            (fun h ↦ by rw [h] at hs; dsimp at hs; exact False.elim (hjj'.ne hs))
            fun hr₀ ↦ False.elim (hnot ⟨r, hr₀, hs⟩)⟩
  rw [rookWeight_def, hueq, Finset.card_union_of_disjoint
      ((disjoint_realizedBoard_newCol (m + s * #φ₀)).mono (rookUncancelled_subset _ _)
        (Finset.image_subset_image ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))),
    Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2), ← rookWeight_def]

private lemma sRookPlacements_concat_avoid_eq (s : ℕ) (b : List ℕ) (m k : ℕ) :
    (sRookPlacementsOfCard s (b ++ [m]) (k + 1)).filter (fun φ ↦ ∀ c ∈ φ, c.1 < b.length) =
      sRookPlacementsOfCard s b (k + 1) := by
  ext φ; simp only [Finset.mem_filter, mem_sRookPlacementsOfCard]
  exact ⟨fun ⟨⟨hr, hc⟩, ha⟩ ↦ ⟨isSRookPlacement_concat_avoid_iff.mp ⟨hr, ha⟩, hc⟩,
    fun ⟨hr, hc⟩ ↦ let ⟨hr', ha⟩ := isSRookPlacement_concat_avoid_iff.mpr hr; ⟨⟨hr', hc⟩, ha⟩⟩

private lemma sRookPlacements_concat_hit_eq (s : ℕ) (b : List ℕ) (m k : ℕ) :
    (sRookPlacementsOfCard s (b ++ [m]) (k + 1)).filter (fun φ ↦ ∃ c ∈ φ, c.1 = b.length) =
      (sRookPlacementsOfCard s b k).biUnion fun φ₀ ↦
        ((Finset.range (m + s * k)).filter fun j ↦ j ∉ φ₀.image Prod.snd).image
          fun j ↦ insert (b.length, j) φ₀ := by
  ext φ; simp only [Finset.mem_filter, Finset.mem_biUnion, mem_sRookPlacementsOfCard,
    Finset.mem_image, Finset.mem_range, isSRookPlacement_iff, isRookPlacement_iff]
  constructor
  · rintro ⟨⟨⟨hsub, hna⟩, hcard⟩, c, hc, hcfst⟩
    have hc_mem : (b.length, c.2) ∈ φ := (Prod.ext hcfst rfl : c = (b.length, c.2)) ▸ hc
    obtain ⟨hsub₀, hcard₀, hj_lt⟩ := realizedBoard_concat_hit_erase hsub hcard hc_mem
      (fun r hr hne ↦ (hna r hr _ hc_mem hne).1)
    exact ⟨φ.erase (b.length, c.2), ⟨⟨hsub₀, fun r₁ hr₁ r₂ hr₂ ↦ hna r₁
      (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂)⟩, hcard₀⟩,
      c.2, ⟨hj_lt, fun ⟨r, hr, hrsnd⟩ ↦ (hna r (Finset.mem_of_mem_erase hr) _ hc_mem
        (Finset.mem_erase.mp hr).1).2 hrsnd⟩, Finset.insert_erase hc_mem⟩
  · rintro ⟨φ₀, ⟨⟨hsub₀, hna₀⟩, hcard₀⟩, j, ⟨hj, hnot⟩, rfl⟩
    have hall₀ : ∀ r ∈ φ₀, r.1 < b.length := fun r hr ↦ (mem_realizedBoard.mp (hsub₀ hr)).1
    obtain ⟨hsub, hcard⟩ := realizedBoard_concat_hit_insert hsub₀ hcard₀ hj
    refine ⟨⟨⟨hsub, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, hcard⟩,
      (b.length, j), Finset.mem_insert_self _ _, rfl⟩
    rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hc₂ with rfl | h2
    · exact False.elim (hne rfl)
    · have := hall₀ c₂ h2; exact ⟨fun hf ↦ by dsimp at hf; omega, fun hs ↦ hnot ⟨c₂, h2, hs.symm⟩⟩
    · have := hall₀ c₁ h1; exact ⟨fun hf ↦ by dsimp at hf; omega, fun hs ↦ hnot ⟨c₁, h1, hs⟩⟩
    · exact hna₀ c₁ h1 c₂ h2 hne

private lemma sum_sRookPlacementsOfCard_concat {R : Type*} [AddCommMonoid R]
    (s : ℕ) (b : List ℕ) (m k : ℕ) (w : Finset (ℕ × ℕ) → R) :
    ∑ φ ∈ sRookPlacementsOfCard s (b ++ [m]) (k + 1), w φ =
      (∑ φ ∈ sRookPlacementsOfCard s b (k + 1), w φ) +
        ∑ φ₀ ∈ sRookPlacementsOfCard s b k,
          ∑ j ∈ (Finset.range (m + s * k)).filter (fun j ↦ j ∉ φ₀.image Prod.snd),
            w (insert (b.length, j) φ₀) := by
  let P := sRookPlacementsOfCard s (b ++ [m]) (k + 1)
  obtain ⟨hsplit, hdisj⟩ := split_realized_concat s b m P
    (fun φ hφ ↦ (isRookPlacement_iff.mp (mem_sRookPlacementsOfCard.mp hφ).1).1)
  have hlt : ∀ φ₀ ∈ sRookPlacementsOfCard s b k, ∀ c ∈ φ₀, c.1 < b.length := fun _ hφ₀ ↦
    isFilePlacement_realizedBoard_forall_lt (mem_sRookPlacementsOfCard.mp hφ₀).1.isFilePlacement
  rw [show sRookPlacementsOfCard s (b ++ [m]) (k + 1) = P from rfl, hsplit, Finset.sum_union hdisj,
    sRookPlacements_concat_avoid_eq, sRookPlacements_concat_hit_eq,
    Finset.sum_biUnion (fiber_length_disjoint hlt _)]
  congr 1; exact Finset.sum_congr rfl fun φ₀ hφ₀ ↦ Finset.sum_image fun j₁ hj₁ j₂ hj₂ ↦
    insert_length_injOn (hlt φ₀ hφ₀) _ hj₁ hj₂

private lemma qSRookNumber_concat_succ_comm {R : Type*} [CommSemiring R] (s : ℕ) (h p q : R)
    {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m) (k : ℕ) :
    qSRookNumber s h p q (b ++ [m]) (k + 1) =
      p ^ (k + 1) * q ^ (m + s * (k + 1) - (k + 1)) * qSRookNumber s h p q b (k + 1) +
        h * PQAnalogue.pqInt p q (m + s * k - k) * qSRookNumber s h p q b k := by
  rw [qSRookNumber_def, sum_sRookPlacementsOfCard_concat]; congr 1
  · rw [qSRookNumber_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    obtain ⟨hrook, hcard⟩ := mem_sRookPlacementsOfCard.mp hφ
    rw [pqPlacementWeight_def, pqPlacementWeight_def, card_pBoxes_concat_avoid hb hrook,
      rookWeight_concat_avoid hb hrook, hcard, pow_add, pow_add]; ring
  · rw [qSRookNumber_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ₀ hφ₀ ↦ ?_
    obtain ⟨hrook₀, hcard₀⟩ := mem_sRookPlacementsOfCard.mp hφ₀
    let avail := (Finset.range (m + s * #φ₀)).filter fun j ↦ j ∉ φ₀.image Prod.snd
    have hterm : ∀ j ∈ avail,
        pqPlacementWeight h p q (realizedBoard s (b ++ [m]) (insert (b.length, j) φ₀))
            (insert (b.length, j) φ₀) =
          h * (p ^ #(avail.filter fun j' ↦ j' < j) * q ^ #(avail.filter fun j' ↦ j < j')) *
            pqPlacementWeight h p q (realizedBoard s b φ₀) φ₀ := fun j _ ↦ by
      have hj_not : (b.length, j) ∉ φ₀ := fun hm ↦
        (Nat.lt_irrefl b.length) (mem_realizedBoard.mp ((isRookPlacement_iff.mp hrook₀).1 hm)).1
      rw [pqPlacementWeight_def, pqPlacementWeight_def, Finset.card_insert_of_notMem hj_not,
        card_pBoxes_concat_hit hrook₀, rookWeight_concat_hit hrook₀, pow_succ', pow_add, pow_add]
      ring
    rw [show (Finset.range (m + s * k)).filter (fun j ↦ j ∉ φ₀.image Prod.snd) = avail from
        by simp [avail, hcard₀],
      Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_pow_p_q_card_filter p q avail, card_avail_filter_notMem hb hrook₀, hcard₀]

/-- Column-extension recurrence for `qSRookNumber` at `s = 0` over a commutative semiring `R`. -/
theorem qSRookNumber_zero_concat_succ {R : Type*} [CommSemiring R] (h p q : R) {b : List ℕ}
    {m : ℕ} (hb : ∀ x ∈ b, x ≤ m) (k : ℕ) :
    qSRookNumber 0 h p q (b ++ [m]) (k + 1) =
      p ^ (k + 1) * q ^ (m - (k + 1)) * qSRookNumber 0 h p q b (k + 1) +
        h * PQAnalogue.pqInt p q (m - k) * qSRookNumber 0 h p q b k := by
  simpa using qSRookNumber_concat_succ_comm 0 h p q hb k

/-- Column-extension recurrence for `qSRookNumber` at `s + 1 ≥ 1` over a commutative semiring
`R`. -/
theorem qSRookNumber_succ_concat_succ {R : Type*} [CommSemiring R] (s : ℕ) (h p q : R)
    {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m) (k : ℕ) :
    qSRookNumber (s + 1) h p q (b ++ [m]) (k + 1) =
      p ^ (k + 1) * q ^ (m + (k + 1) * s) * qSRookNumber (s + 1) h p q b (k + 1) +
        h * PQAnalogue.pqInt p q (m + k * s) * qSRookNumber (s + 1) h p q b k := by
  have hq := qSRookNumber_concat_succ_comm (s + 1) h p q hb k
  rwa [show m + (s + 1) * (k + 1) - (k + 1) = m + (k + 1) * s by
      rw [Nat.succ_mul, mul_comm s]; omega,
    show m + (s + 1) * k - k = m + k * s by rw [Nat.succ_mul, mul_comm s]; omega] at hq

/-- Column-extension recurrence for `sRookNumber` at `s + 1 ≥ 1`:
`sRookNumber (s + 1) (b ++ [m]) (k + 1) =
  sRookNumber (s + 1) b (k + 1) + (m + k * s) * sRookNumber (s + 1) b k`. -/
theorem sRookNumber_succ_concat_succ (s : ℕ) {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m)
    (k : ℕ) :
    sRookNumber (s + 1) (b ++ [m]) (k + 1) =
      sRookNumber (s + 1) b (k + 1) + (m + k * s) * sRookNumber (s + 1) b k := by
  simpa [qSRookNumber_one_one, PQAnalogue.pqInt_one_one] using
    qSRookNumber_succ_concat_succ s (1 : ℕ) 1 1 hb k

/-- **Goldman--Haglund equivalence**: for `s ≥ 1` and a Ferrers list `b.Pairwise (· ≤ ·)`,
`sRookNumber s b k = sFileNumber (s - 1) b k`. -/
theorem sRookNumber_eq_sFileNumber_sub {s : ℕ} (hs : 1 ≤ s) {b : List ℕ}
    (hb : b.Pairwise (· ≤ ·)) (k : ℕ) : sRookNumber s b k = sFileNumber (s - 1) b k := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs; rw [Nat.add_sub_cancel]
  induction b using List.reverseRecOn generalizing k with
  | nil => cases k <;> simp
  | append_singleton b m ih =>
    obtain ⟨hb', _, hle⟩ := List.pairwise_append.mp hb
    have hm : ∀ x ∈ b, x ≤ m := fun x hx ↦ hle x hx m (List.mem_singleton.mpr rfl)
    cases k with
    | zero => simp
    | succ k =>
      rw [sRookNumber_succ_concat_succ s' hm k, sFileNumber_concat_succ, ih hb', ih hb']

/-- On a Ferrers board `b.Pairwise (· ≤ ·)`, `sRookNumber 1 b k = fileNumber (columnBoard b) k`. -/
theorem sRookNumber_one_eq_fileNumber {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) (k : ℕ) :
    sRookNumber 1 b k = fileNumber (columnBoard b) k := by
  simpa using sRookNumber_eq_sFileNumber_sub le_rfl hb k

private lemma qSRookNumber_one_concat_succ_one_one {R : Type*} [Semiring R] (q : R)
    {b : List ℕ} {m : ℕ} (hb : ∀ x ∈ b, x ≤ m) (k : ℕ) :
    qSRookNumber 1 (1 : R) 1 q (b ++ [m]) (k + 1) =
      q ^ m * qSRookNumber 1 (1 : R) 1 q b (k + 1) +
        QAnalogue.qInt q m * qSRookNumber 1 (1 : R) 1 q b k := by
  rw [qSRookNumber_def, sum_sRookPlacementsOfCard_concat]; congr 1
  · rw [qSRookNumber_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hu : rookWeight (realizedBoard 1 (b ++ [m]) φ) φ =
        rookWeight (realizedBoard 1 b φ) φ + m := by
      rw [rookWeight_concat_avoid hb (mem_sRookPlacementsOfCard.mp hφ).1]; omega
    simp [pqPlacementWeight_def, hu, ← pow_add, add_comm]
  · rw [qSRookNumber_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ₀ hφ₀ ↦ ?_
    obtain ⟨hrook₀, hcard₀⟩ := mem_sRookPlacementsOfCard.mp hφ₀
    let avail := (Finset.range (m + #φ₀)).filter fun j ↦ j ∉ φ₀.image Prod.snd
    have hterm : ∀ j ∈ avail,
        pqPlacementWeight (1 : R) 1 q (realizedBoard 1 (b ++ [m]) (insert (b.length, j) φ₀))
            (insert (b.length, j) φ₀) =
          q ^ #(avail.filter fun j' ↦ j < j') *
            pqPlacementWeight (1 : R) 1 q (realizedBoard 1 b φ₀) φ₀ := fun j _ ↦ by
      simp [pqPlacementWeight_def, rookWeight_concat_hit hrook₀, ← pow_add, add_comm, avail]
    have hcard_av : #avail = m := by simpa [avail] using card_avail_filter_notMem hb hrook₀
    rw [show (Finset.range (m + 1 * k)).filter (fun j ↦ j ∉ φ₀.image Prod.snd) = avail from
        by simp [avail, hcard₀], Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1; simpa [hcard_av] using sum_pow_p_q_card_filter (1 : R) q avail

/-- On a Ferrers board `b.Pairwise (· ≤ ·)` over any semiring `R`,
`qSRookNumber 1 h 1 q b k = h ^ k * qFileNumber q (columnBoard b) k`. -/
theorem qSRookNumber_one_p_one_of_pairwise {R : Type*} [Semiring R] (h q : R)
    {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) (k : ℕ) :
    qSRookNumber 1 h 1 q b k = h ^ k * qFileNumber q (columnBoard b) k := by
  rw [qSRookNumber_factor_h]; congr 1
  induction b using List.reverseRecOn generalizing k with
  | nil => cases k <;> simp
  | append_singleton b m ih =>
    obtain ⟨hb', _, hle⟩ := List.pairwise_append.mp hb
    have hm : ∀ x ∈ b, x ≤ m := fun x hx ↦ hle x hx m (List.mem_singleton.mpr rfl)
    cases k with
    | zero => simp [card_columnBoard]
    | succ k =>
      rw [qSRookNumber_one_concat_succ_one_one q hm k, qFileNumber_columnBoard_concat_succ,
        ih hb', ih hb']

/-- **Full-rook boundary formula**: for `s ≥ 1` (written `s + 1`) and a Ferrers list
`b.Pairwise (· ≤ ·)` over a commutative semiring `R`,
`qSRookNumber (s + 1) h p q b b.length =
  h ^ b.length * ∏ j : Fin b.length, pqInt p q (b[j] + j * s)`. -/
theorem qSRookNumber_succ_length {R : Type*} [CommSemiring R] (s : ℕ) (h p q : R)
    {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    qSRookNumber (s + 1) h p q b b.length =
      h ^ b.length * ∏ j : Fin b.length, PQAnalogue.pqInt p q (b[j] + (j : ℕ) * s) := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b m ih =>
    obtain ⟨hb', _, hle⟩ := List.pairwise_append.mp hb
    have hm : ∀ x ∈ b, x ≤ m := fun x hx ↦ hle x hx m (List.mem_singleton.mpr rfl)
    have hlen : (b ++ [m]).length = b.length + 1 := by simp
    rw [show qSRookNumber (s + 1) h p q (b ++ [m]) (b ++ [m]).length =
        qSRookNumber (s + 1) h p q (b ++ [m]) (b.length + 1) from by rw [hlen],
      qSRookNumber_succ_concat_succ s h p q hm b.length,
      qSRookNumber_eq_zero_of_length_lt (s + 1) h p q (Nat.lt_succ_self b.length),
      mul_zero, zero_add, ih hb']
    have hprod :
        (∏ j : Fin (b ++ [m]).length, PQAnalogue.pqInt p q ((b ++ [m])[j] + (j : ℕ) * s)) =
          (∏ j : Fin b.length, PQAnalogue.pqInt p q (b[j] + (j : ℕ) * s)) *
            PQAnalogue.pqInt p q (m + b.length * s) := by
      rw [← Equiv.prod_comp (finCongr hlen.symm), Fin.prod_univ_castSucc]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ ↦ by simp [List.getElem_append_left j.isLt]) (by simp)
    rw [hprod, show h ^ (b ++ [m]).length = h ^ (b.length + 1) from by rw [hlen], pow_succ']; ring

-- Concrete non-vacuity witness over `ℕ` and `ℤ` on `[1, 2]` for `s = 1`, `s = 2`, and `s = 0`.
example :
    sRookNumber 1 [1, 2] 2 = 2 ∧
      fileNumber (columnBoard [1, 2]) 2 = 2 ∧
      qSRookNumber 2 (2 : ℤ) 3 5 [1, 2] 2 = 196 ∧
      qSRookNumber 0 (1 : ℤ) 1 5 [1, 2] 1 = 35 := by
  have h11 : fileNumber (columnBoard [1]) 1 = 1 := by
    simpa using fileNumber_columnBoard_concat_succ [] 1 0
  have h0 : fileNumber (columnBoard [1]) 2 = 0 := by
    simpa using fileNumber_columnBoard_concat_succ [] 1 1
  have hfile : fileNumber (columnBoard [1, 2]) 2 = 2 := by
    have := fileNumber_columnBoard_concat_succ [1] 2 1; rw [h0, h11] at this; exact this
  have hp3 : PQAnalogue.pqInt (3 : ℤ) 5 3 = 49 := by
    rw [PQAnalogue.pqInt_succ_left, PQAnalogue.pqInt_two_right]; norm_num
  have h10 : qRookNumber (5 : ℤ) (columnBoard [1]) 0 = 5 := by
    simpa using qRookNumber_columnBoard_concat_zero (5 : ℤ) [] 1
  have hq11 : qRookNumber (5 : ℤ) (columnBoard [1]) 1 = 1 := by
    simpa using qRookNumber_columnBoard_concat_succ (5 : ℤ)
      (by simp : ∀ x ∈ ([] : List ℕ), x ≤ 1) 0
  have hs0 : qSRookNumber 0 (1 : ℤ) 1 5 [1, 2] 1 = 35 := by
    have hrec := qRookNumber_columnBoard_concat_succ (5 : ℤ)
      (by decide : ∀ x ∈ ([1] : List ℕ), x ≤ 2) 0
    rw [qSRookNumber_zero_one_p, one_pow, one_mul, show ([1, 2] : List ℕ) = [1] ++ [2] from rfl]
    nth_rw 2 [← Nat.zero_add 1]
    rw [hrec, hq11, h10, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero]; norm_num
  exact ⟨by rw [sRookNumber_one_eq_fileNumber (by decide), hfile], hfile, by
    simpa [Fin.prod_univ_two, hp3] using
      qSRookNumber_succ_length 1 (2 : ℤ) 3 5 (by decide : ([1, 2] : List ℕ).Pairwise (· ≤ ·)),
    hs0⟩

end QSRookIdentities

end PaperLib.RookBoard
