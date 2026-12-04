module

public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Row-Length Constructors and Conjugate Multiplicities

This module extends `TauCeti.Combinatorics.Young.OfRowLens` (`YoungDiagram.ofRowLensFin`) with cell
membership, explicit column-length formulas, trailing-zero stability under `Fin.snoc`, and exact
conjugate/transpose row-length multiplicity counts:

1. **Trailing-zero stability**: `Antitone.snoc_zero` shows that appending `0` preserves
   antitonicity on `Fin`, yielding `YoungDiagram.ofRowLensFin_snoc_zero` and
   `YoungDiagram.colLen_ofRowLensFin_snoc_zero`.
2. **Membership and column lengths**: `YoungDiagram.mem_ofRowLensFin_iff`,
   `YoungDiagram.lt_colLen_ofRowLensFin_iff`, `YoungDiagram.colLen_ofRowLensFin_le`,
   `YoungDiagram.colLen_ofRowLensFin`, and `YoungDiagram.transpose_rowLen_ofRowLensFin` compute
   cell membership, column bounds, and transpose row lengths directly from `f : Fin n → ℕ`.
3. **Conjugate row-length multiplicities**:
   `YoungDiagram.count_transpose_rowLens_ofRowLensFin`,
   `YoungDiagram.count_transpose_rowLens_ofRowLensFin_eq`,
   `YoungDiagram.card_filter_colLen_ofRowLensFin_eq_top`,
   `YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_lt`,
   `YoungDiagram.card_filter_colLen_ofRowLensFin_eq_of_lt`, and
   `YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_gt` express the multiplicity of each part
   height `h` in `(ofRowLensFin f hf).transpose.rowLens` as consecutive differences of `f` (or `0`
   above `n`).
4. **Concrete witnesses**: `YoungDiagram.ofRowLensFin_fourTwoOne_eq_trailingZeros` and
   `YoungDiagram.count_transpose_rowLens_fourTwoOne` verify trailing-zero invariance and the
   conjugate multiplicities of `(4, 2, 1)` (whose transpose is `(3, 2, 1, 1)`).

## Main declarations

- `Antitone.snoc_zero`: appending `0` to an antitone `Fin n → ℕ` preserves antitonicity.
- `YoungDiagram.mem_ofRowLensFin_iff`, `YoungDiagram.lt_colLen_ofRowLensFin_iff`,
  `YoungDiagram.colLen_ofRowLensFin_le`, `YoungDiagram.colLen_ofRowLensFin`,
  `YoungDiagram.ofRowLensFin_snoc_zero`, `YoungDiagram.colLen_ofRowLensFin_snoc_zero`,
  `YoungDiagram.transpose_rowLen_ofRowLensFin`:
  cell membership, column-length formulas, trailing-zero invariance, and transpose row lengths for
  `YoungDiagram.ofRowLensFin`.
- `YoungDiagram.count_transpose_rowLens_ofRowLensFin`,
  `YoungDiagram.count_transpose_rowLens_ofRowLensFin_eq`,
  `YoungDiagram.card_filter_colLen_ofRowLensFin_eq_top`,
  `YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_lt`,
  `YoungDiagram.card_filter_colLen_ofRowLensFin_eq_of_lt`,
  `YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_gt`:
  multiplicities of parts in `(ofRowLensFin f hf).transpose.rowLens` and filtered column counts.
- `YoungDiagram.ofRowLensFin_fourTwoOne_eq_trailingZeros`,
  `YoungDiagram.count_transpose_rowLens_fourTwoOne`:
  concrete nontrivial witnesses on `![4, 2, 1]` and `![4, 2, 1, 0, 0]`.
-/

@[expose] public section

/-- Appending `0` to the end of a weakly decreasing tuple `f : Fin n → ℕ` preserves
antitonicity. -/
theorem Antitone.snoc_zero {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) :
    Antitone (Fin.snoc f 0) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact le_rfl
    | cast j => exact absurd hij (Fin.not_le.mpr (Fin.castSucc_lt_last j))
  | cast i =>
    cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.snoc_castSucc, zero_le]
    | cast j => simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_le_castSucc_iff.mp hij)

namespace YoungDiagram

/-- Cell membership in `ofRowLensFin f hf`: `(i, j)` lies in the diagram iff `i < n` and
`j < f ⟨i, hi⟩`. -/
@[simp]
theorem mem_ofRowLensFin_iff {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) {i j : ℕ} :
    (i, j) ∈ ofRowLensFin f hf ↔ ∃ hi : i < n, j < f ⟨i, hi⟩ := by
  rw [mem_iff_lt_rowLen]
  by_cases hi : i < n
  · simp only [rowLen_ofRowLensFin f hf ⟨i, hi⟩, hi, exists_true_left]
  · simp only [rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.not_lt.mp hi), not_lt_zero, hi,
      IsEmpty.exists_iff]

/-- A row index `i : Fin n` lies strictly above the end of column `j` in `ofRowLensFin f hf`
if and only if `j < f i`. -/
theorem lt_colLen_ofRowLensFin_iff {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) {i : Fin n}
    {j : ℕ} :
    (i : ℕ) < (ofRowLensFin f hf).colLen j ↔ j < f i := by
  rw [← mem_iff_lt_colLen, mem_ofRowLensFin_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨i.isLt, h⟩⟩

/-- Every column of `ofRowLensFin f hf` has length at most `n`. -/
theorem colLen_ofRowLensFin_le {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (j : ℕ) :
    (ofRowLensFin f hf).colLen j ≤ n :=
  ((ofRowLensFin f hf).colLen_anti 0 j j.zero_le).trans (colLen_zero_ofRowLensFin_le f hf)

/-- The `j`-th column length of `ofRowLensFin f hf` equals the number of row indices `i : Fin n`
with `j < f i`. -/
theorem colLen_ofRowLensFin {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (j : ℕ) :
    (ofRowLensFin f hf).colLen j = (Finset.univ.filter fun i : Fin n ↦ j < f i).card := by
  have hle : (ofRowLensFin f hf).colLen j ≤ n := colLen_ofRowLensFin_le f hf j
  rw [← Finset.card_range ((ofRowLensFin f hf).colLen j)]
  refine (Finset.card_nbij (fun i : Fin n ↦ (i : ℕ)) (fun i hi ↦ ?_)
    Fin.val_injective.injOn (fun a ha ↦ ?_)).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.coe_range, Set.mem_Iio] at hi ⊢
    exact (lt_colLen_ofRowLensFin_iff f hf).mpr hi
  · simp only [Finset.coe_range, Set.mem_Iio] at ha
    refine ⟨⟨a, ha.trans_le hle⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (lt_colLen_ofRowLensFin_iff f hf).mp ha

/-- Appending a trailing `0` to `f` leaves `ofRowLensFin` unchanged. -/
theorem ofRowLensFin_snoc_zero {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) :
    ofRowLensFin (Fin.snoc f 0) hf.snoc_zero = ofRowLensFin f hf := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases lt_trichotomy i n with hi | rfl | hi
  · have hi' : i < n + 1 := hi.trans (Nat.lt_succ_self n)
    rw [rowLen_ofRowLensFin _ _ ⟨i, hi'⟩, rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) 0 f ⟨i, hi⟩
  · have hlast := rowLen_ofRowLensFin (Fin.snoc f 0) hf.snoc_zero (Fin.last i)
    simp only [Fin.val_last, Fin.snoc_last] at hlast
    rw [hlast, rowLen_ofRowLensFin_eq_zero_of_le f hf le_rfl]
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hi,
      rowLen_ofRowLensFin_eq_zero_of_le _ _ hi.le]

/-- Column lengths of `ofRowLensFin` are invariant under appending a trailing `0` to `f`. -/
@[simp]
theorem colLen_ofRowLensFin_snoc_zero {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (j : ℕ) :
    (ofRowLensFin (Fin.snoc f 0) hf.snoc_zero).colLen j = (ofRowLensFin f hf).colLen j := by
  rw [ofRowLensFin_snoc_zero]

/-- The `j`-th row length of the transpose `(ofRowLensFin f hf).transpose` counts the row
indices `i : Fin n` with `j < f i`. -/
theorem transpose_rowLen_ofRowLensFin {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (j : ℕ) :
    (ofRowLensFin f hf).transpose.rowLen j =
      (Finset.univ.filter fun i : Fin n ↦ j < f i).card := by
  rw [rowLen_transpose, colLen_ofRowLensFin]

/-- For `0 < n`, the multiplicity of `h` in `(ofRowLensFin f hf).transpose.rowLens` equals the
number of columns `j < f ⟨0, hn⟩` of `ofRowLensFin f hf` having height `h`. -/
theorem count_transpose_rowLens_ofRowLensFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (hf : Antitone f) (h : ℕ) :
    ((ofRowLensFin f hf).transpose.rowLens : Multiset ℕ).count h =
      ((Finset.range (f ⟨0, hn⟩)).filter fun j ↦ (ofRowLensFin f hf).colLen j = h).card := by
  rw [Multiset.count_eq_card_filter_eq, card_filter_coe_rowLens, colLen_transpose]
  change ((Finset.range ((ofRowLensFin f hf).rowLen (⟨0, hn⟩ : Fin n))).filter
      fun j ↦ h = (ofRowLensFin f hf).transpose.rowLen j).card = _
  rw [rowLen_ofRowLensFin f hf ⟨0, hn⟩]
  congr 1
  ext j
  simp only [rowLen_transpose, Finset.mem_filter, Finset.mem_range, eq_comm]

/-- For `0 < n`, the number of columns `j < f ⟨0, hn⟩` of `ofRowLensFin f hf` of maximal height
`n` equals `f ⟨n - 1, _⟩`. -/
theorem card_filter_colLen_ofRowLensFin_eq_top {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (hf : Antitone f) :
    ((Finset.range (f ⟨0, hn⟩)).filter fun j ↦ (ofRowLensFin f hf).colLen j = n).card =
      f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have hset : (Finset.range (f ⟨0, hn⟩)).filter (fun j ↦ (ofRowLensFin f hf).colLen j = n) =
      Finset.range (f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hj⟩
      have hlt : ((⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) : ℕ) <
          (ofRowLensFin f hf).colLen j := by dsimp; omega
      exact (lt_colLen_ofRowLensFin_iff f hf).mp hlt
    · intro hj
      refine ⟨hj.trans_le (hf (Fin.le_def.mpr (Nat.zero_le _))),
        le_antisymm (colLen_ofRowLensFin_le f hf j) ?_⟩
      have hlt : ((⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) : ℕ) <
          (ofRowLensFin f hf).colLen j := (lt_colLen_ofRowLensFin_iff f hf).mpr hj
      rw [Fin.val_mk] at hlt
      omega
  rw [hset, Finset.card_range]

/-- For `0 < n`, the multiplicity of `n` in `(ofRowLensFin f hf).transpose.rowLens` equals
`f ⟨n - 1, _⟩`. -/
theorem count_transpose_rowLens_ofRowLensFin_eq {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (hf : Antitone f) :
    ((ofRowLensFin f hf).transpose.rowLens : Multiset ℕ).count n =
      f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  rw [count_transpose_rowLens_ofRowLensFin hn f hf, card_filter_colLen_ofRowLensFin_eq_top hn f hf]

/-- For `0 < h < n`, the number of columns `j < f ⟨0, _⟩` of `ofRowLensFin f hf` of height `h`
equals `f ⟨h - 1, _⟩ - f ⟨h, hhn⟩`. -/
theorem card_filter_colLen_ofRowLensFin_eq_of_lt {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    {h : ℕ} (hh0 : 0 < h) (hhn : h < n) :
    ((Finset.range (f ⟨0, hh0.trans hhn⟩)).filter
        fun j ↦ (ofRowLensFin f hf).colLen j = h).card =
      f ⟨h - 1, (Nat.sub_lt hh0 Nat.one_pos).trans hhn⟩ - f ⟨h, hhn⟩ := by
  have hsub : h - 1 < n := (Nat.sub_lt hh0 Nat.one_pos).trans hhn
  have hset : (Finset.range (f ⟨0, hh0.trans hhn⟩)).filter
        (fun j ↦ (ofRowLensFin f hf).colLen j = h) =
      Finset.Ico (f ⟨h, hhn⟩) (f ⟨h - 1, hsub⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hj⟩
      have hlo : ¬ (j < f ⟨h, hhn⟩) := by
        intro hlt
        have hcol : ((⟨h, hhn⟩ : Fin n) : ℕ) < (ofRowLensFin f hf).colLen j :=
          (lt_colLen_ofRowLensFin_iff f hf).mpr hlt
        rw [Fin.val_mk] at hcol
        omega
      have hlt : ((⟨h - 1, hsub⟩ : Fin n) : ℕ) < (ofRowLensFin f hf).colLen j := by
        dsimp
        omega
      exact ⟨Nat.le_of_not_lt hlo, (lt_colLen_ofRowLensFin_iff f hf).mp hlt⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨hhi.trans_le (hf (Fin.le_def.mpr (Nat.zero_le _))), ?_⟩
      have h1 : ((⟨h - 1, hsub⟩ : Fin n) : ℕ) < (ofRowLensFin f hf).colLen j :=
        (lt_colLen_ofRowLensFin_iff f hf).mpr hhi
      have h2 : ¬ (((⟨h, hhn⟩ : Fin n) : ℕ) < (ofRowLensFin f hf).colLen j) := by
        intro hlt
        have := (lt_colLen_ofRowLensFin_iff f hf).mp hlt
        omega
      rw [Fin.val_mk] at h1 h2
      omega
  rw [hset, Nat.card_Ico]

/-- For `0 < h < n`, the multiplicity of `h` in `(ofRowLensFin f hf).transpose.rowLens` equals
`f ⟨h - 1, _⟩ - f ⟨h, hhn⟩`. -/
theorem count_transpose_rowLens_ofRowLensFin_of_lt {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    {h : ℕ} (hh0 : 0 < h) (hhn : h < n) :
    ((ofRowLensFin f hf).transpose.rowLens : Multiset ℕ).count h =
      f ⟨h - 1, (Nat.sub_lt hh0 Nat.one_pos).trans hhn⟩ - f ⟨h, hhn⟩ := by
  rw [count_transpose_rowLens_ofRowLensFin (hh0.trans hhn) f hf,
    card_filter_colLen_ofRowLensFin_eq_of_lt f hf hh0 hhn]

/-- Every entry of `(ofRowLensFin f hf).transpose.rowLens` is at most `n`, so any `h > n` has
multiplicity `0`. -/
theorem count_transpose_rowLens_ofRowLensFin_of_gt {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    {h : ℕ} (hh : n < h) :
    ((ofRowLensFin f hf).transpose.rowLens : Multiset ℕ).count h = 0 := by
  refine Multiset.count_eq_zero_of_notMem fun hmem ↦ ?_
  rw [coe_rowLens, Multiset.mem_map] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  rw [rowLen_transpose] at hj
  exact (hj ▸ colLen_ofRowLensFin_le f hf j).not_gt hh

/-- Witness of trailing-zero invariance: padding `![4, 2, 1]` with two trailing zeros to
`![4, 2, 1, 0, 0]` builds the exact same `YoungDiagram`. -/
theorem ofRowLensFin_fourTwoOne_eq_trailingZeros :
    ofRowLensFin ![4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) =
      ofRowLensFin ![4, 2, 1, 0, 0] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  have h1 : Fin.snoc (Fin.snoc ![4, 2, 1] 0) 0 = ![4, 2, 1, 0, 0] := by
    rw [funext_iff]
    decide
  have h2 := (ofRowLensFin_snoc_zero ![4, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide))).symm
  have h3 := (ofRowLensFin_snoc_zero (Fin.snoc ![4, 2, 1] 0)
    (Fin.antitone_iff_succ_le.mpr (by decide)).snoc_zero).symm
  rw [h2, h3]
  congr 1

/-- Concrete conjugate multiplicity witness on `(4, 2, 1)` (whose transpose is `(3, 2, 1, 1)`):
`count 3 = 1`, `count 2 = 1`, `count 1 = 2`, and `count 4 = 0`. -/
theorem count_transpose_rowLens_fourTwoOne :
    ((ofRowLensFin ![4, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide))).transpose.rowLens : Multiset ℕ).count 3 =
        1 ∧
      ((ofRowLensFin ![4, 2, 1]
          (Fin.antitone_iff_succ_le.mpr (by decide))).transpose.rowLens : Multiset ℕ).count 2 =
          1 ∧
      ((ofRowLensFin ![4, 2, 1]
          (Fin.antitone_iff_succ_le.mpr (by decide))).transpose.rowLens : Multiset ℕ).count 1 =
          2 ∧
      ((ofRowLensFin ![4, 2, 1]
          (Fin.antitone_iff_succ_le.mpr (by decide))).transpose.rowLens : Multiset ℕ).count 4 =
          0 := by
  have h3 := count_transpose_rowLens_ofRowLensFin_eq (by decide : 0 < 3) ![4, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide))
  have h2 := count_transpose_rowLens_ofRowLensFin_of_lt ![4, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide)) (h := 2) (by decide) (by decide)
  have h1 := count_transpose_rowLens_ofRowLensFin_of_lt ![4, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide)) (h := 1) (by decide) (by decide)
  have h4 := count_transpose_rowLens_ofRowLensFin_of_gt ![4, 2, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide)) (h := 4) (by decide)
  exact ⟨h3, h2, h1, h4⟩

end YoungDiagram
