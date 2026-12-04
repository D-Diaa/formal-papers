module

public import PaperLib.Combinatorics.OrderedGraph.BinaryMatrix
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Data.Finset.Sort

/-!
# Bipartite and Binary Matrix Saturation Dichotomy

Interval duplication, the Fulek–Keszegh `O(1)`-vs-`Θ(n)` saturation dichotomy for binary (`0`–`1`)
matrices and ordered bipartite simple graphs, and exact saturation benchmarks on $1 \times 1$ and
$1 \times 2$ patterns:

1. **Zero-row and zero-column interval duplication (`HasConsecutiveZeroRows`,
   `HasConsecutiveZeroCols`, `insertFalseRow`, `insertFalseCol`)**: duplicating a row or column
   inside an all-`false` interval of length `L ≥ max (max k l) 2` preserves `P`-saturation and
   Hamming weight (`isBinarySaturated_insertFalseRow`, `isBinarySaturated_insertFalseCol`), while a
   gap pigeonhole injection (`rows_le_of_not_hasConsecutiveZeroRows`,
   `cols_le_of_not_hasConsecutiveZeroCols`) forces linear weight `min m n ≤ L * wt(A) + L - 1`
   whenever either fails.
2. **Fulek–Keszegh dichotomy (`Matrix.fulek_keszegh_dichotomy`,
   `Matrix.fulek_keszegh_balanced_dichotomy`,
   `SimpleGraph.fulek_keszegh_orderedBipartite_dichotomy`,
   `SimpleGraph.fulek_keszegh_orderedBipartite_balanced_dichotomy`)**: lexicographic prefix-matrix
   threshold extraction proves `sat₀₁(m, n, P) ≤ 2 * (k + l) * (m + n)` whenever `m ≥ 2k`,
   `n ≥ 2l`, and `P` has a `true` entry (`binaryMatrixSat_le_linear`), establishing the complete
   $O(1)$-or-$\Theta(n)$ dichotomy for both square `sat₀₁(n, P)` and balanced bipartite
   `sat_bip(n, P)`, together with regime equivalence
   `isBigO_one_squareBinaryMatrixSat_iff_balanced`.
3. **Exact benchmarks (`singleTrueMatrix`, `horizontalPairMatrix`)**:
   `sat₀₁(m, n, [1]) = 0` (`O(1)`) and `sat₀₁(m, n, [1, 1]) = m` for `n ≥ 2` (`sat₀₁(n, [1, 1]) = n`
   and `sat_bip(n, [1, 1]) = ⌊n / 2⌋`, both `Θ(n)`).

## Main declarations

- `Matrix.HasConsecutiveZeroRows`, `Matrix.HasConsecutiveZeroCols`, `Matrix.insertFalseRow`,
  `Matrix.insertFalseCol`, `Matrix.submatrix_succAbove_insertFalseRow`,
  `Matrix.isBinarySaturated_insertFalseRow`, `Matrix.isBinarySaturated_insertFalseCol`,
  `Matrix.binaryMatrixSat_le_of_hasConsecutiveZeroRows_Cols`,
  `Matrix.rows_le_of_not_hasConsecutiveZeroRows`, `Matrix.cols_le_of_not_hasConsecutiveZeroCols`
- `Matrix.prefixMatrix`, `Matrix.binaryMatrixSat_le_linear`, `Matrix.fulek_keszegh_dichotomy`,
  `Matrix.fulek_keszegh_balanced_dichotomy`, `Matrix.isBigO_one_squareBinaryMatrixSat_iff_balanced`,
  `Matrix.fulek_keszegh_dichotomy_of_exists_true`
- `Matrix.singleTrueMatrix`, `Matrix.horizontalPairMatrix`, `Matrix.binaryMatrixSat_singleTrue`,
  `Matrix.squareBinaryMatrixSat_singleTrue`, `Matrix.balancedBinaryMatrixSat_singleTrue`,
  `Matrix.binaryMatrixSat_horizontalPair`, `Matrix.squareBinaryMatrixSat_horizontalPair`,
  `Matrix.isTheta_squareBinaryMatrixSat_horizontalPair`,
  `Matrix.balancedBinaryMatrixSat_horizontalPair`,
  `Matrix.isTheta_balancedBinaryMatrixSat_horizontalPair`
- `SimpleGraph.fulek_keszegh_orderedBipartite_dichotomy`,
  `SimpleGraph.fulek_keszegh_orderedBipartite_balanced_dichotomy`,
  `SimpleGraph.fulek_keszegh_orderedBipartite_dichotomy_of_ne_bot`
-/

public section

open Asymptotics Filter Finset Function
open scoped Matrix.BinaryMatrix

namespace Matrix

/-! ### 1. Zero-row and zero-column interval duplication -/

section IntervalDuplication

/-- `HasConsecutiveZeroRows L A` holds when `A : Matrix (Fin m) (Fin n) Bool` contains `L`
consecutive all-`false` rows `{r₀, ..., r₀ + L - 1}`. -/
@[expose]
def HasConsecutiveZeroRows {m n : ℕ} (L : ℕ) (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∃ r₀ : ℕ, r₀ + L ≤ m ∧ ∀ (i : Fin m) (j : Fin n), r₀ ≤ i.1 → i.1 < r₀ + L → A i j = false

/-- Definitional expansion of `Matrix.HasConsecutiveZeroRows`. -/
theorem hasConsecutiveZeroRows_def {m n : ℕ} (L : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    HasConsecutiveZeroRows L A =
      (∃ r₀ : ℕ, r₀ + L ≤ m ∧
        ∀ (i : Fin m) (j : Fin n), r₀ ≤ i.1 → i.1 < r₀ + L → A i j = false) := rfl

theorem hasConsecutiveZeroRows_iff {m n L : ℕ} {A : Matrix (Fin m) (Fin n) Bool} :
    HasConsecutiveZeroRows L A ↔
      ∃ r₀ : ℕ, r₀ + L ≤ m ∧
        ∀ (i : Fin m) (j : Fin n), r₀ ≤ i.1 → i.1 < r₀ + L → A i j = false := Iff.rfl

/-- `HasConsecutiveZeroCols L A` holds when `A : Matrix (Fin m) (Fin n) Bool` contains `L`
consecutive all-`false` columns `{c₀, ..., c₀ + L - 1}`. -/
@[expose]
def HasConsecutiveZeroCols {m n : ℕ} (L : ℕ) (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∃ c₀ : ℕ, c₀ + L ≤ n ∧ ∀ (i : Fin m) (j : Fin n), c₀ ≤ j.1 → j.1 < c₀ + L → A i j = false

/-- Definitional expansion of `Matrix.HasConsecutiveZeroCols`. -/
theorem hasConsecutiveZeroCols_def {m n : ℕ} (L : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    HasConsecutiveZeroCols L A =
      (∃ c₀ : ℕ, c₀ + L ≤ n ∧
        ∀ (i : Fin m) (j : Fin n), c₀ ≤ j.1 → j.1 < c₀ + L → A i j = false) := rfl

theorem hasConsecutiveZeroCols_iff {m n L : ℕ} {A : Matrix (Fin m) (Fin n) Bool} :
    HasConsecutiveZeroCols L A ↔
      ∃ c₀ : ℕ, c₀ + L ≤ n ∧
        ∀ (i : Fin m) (j : Fin n), c₀ ≤ j.1 → j.1 < c₀ + L → A i j = false := Iff.rfl

/-- Transpose duality between `HasConsecutiveZeroCols` and `HasConsecutiveZeroRows`. -/
theorem hasConsecutiveZeroCols_iff_transpose {m n L : ℕ} {A : Matrix (Fin m) (Fin n) Bool} :
    HasConsecutiveZeroCols L A ↔ HasConsecutiveZeroRows L A.transpose :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Insert an all-`false` row at index `r₀ : Fin (m₀ + 1)` into `A : Matrix (Fin m₀) (Fin n₀) Bool`,
shifting rows `≥ r₀` down by `1`. -/
@[expose]
def insertFalseRow {m₀ n₀ : ℕ} (r₀ : Fin (m₀ + 1)) (A : Matrix (Fin m₀) (Fin n₀) Bool) :
    Matrix (Fin (m₀ + 1)) (Fin n₀) Bool :=
  Matrix.of fun i j ↦
    if hlt : i.1 < r₀.1 then A ⟨i.1, by omega⟩ j
    else if hgt : r₀.1 < i.1 then A ⟨i.1 - 1, by omega⟩ j
    else false

/-- Definitional expansion of `Matrix.insertFalseRow`. -/
theorem insertFalseRow_def {m₀ n₀ : ℕ} (r₀ : Fin (m₀ + 1)) (A : Matrix (Fin m₀) (Fin n₀) Bool) :
    insertFalseRow r₀ A =
      Matrix.of fun i j ↦
        if hlt : i.1 < r₀.1 then A ⟨i.1, by omega⟩ j
        else if hgt : r₀.1 < i.1 then A ⟨i.1 - 1, by omega⟩ j
        else false := rfl

/-- Insert an all-`false` column at index `c₀ : Fin (n₀ + 1)` into `A`, shifting columns `≥ c₀`
right by `1`. -/
@[expose]
def insertFalseCol {m₀ n₀ : ℕ} (c₀ : Fin (n₀ + 1)) (A : Matrix (Fin m₀) (Fin n₀) Bool) :
    Matrix (Fin m₀) (Fin (n₀ + 1)) Bool :=
  (insertFalseRow c₀ A.transpose).transpose

/-- Definitional expansion of `Matrix.insertFalseCol`. -/
theorem insertFalseCol_def {m₀ n₀ : ℕ} (c₀ : Fin (n₀ + 1)) (A : Matrix (Fin m₀) (Fin n₀) Bool) :
    insertFalseCol c₀ A = (insertFalseRow c₀ A.transpose).transpose := rfl

@[simp] theorem insertFalseRow_same {m₀ n₀ : ℕ} (r₀ : Fin (m₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) (j : Fin n₀) : insertFalseRow r₀ A r₀ j = false := by
  simp [insertFalseRow]

/-- Entry evaluation of `insertFalseRow r₀ A` above the inserted row `r₀`. -/
theorem insertFalseRow_apply_of_lt {m₀ n₀ : ℕ} (r₀ : Fin (m₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) {i : Fin (m₀ + 1)} (hi : i.1 < r₀.1) (j : Fin n₀) :
    insertFalseRow r₀ A i j = A ⟨i.1, by omega⟩ j := by
  dsimp [insertFalseRow]; split_ifs; rfl

/-- Entry evaluation of `insertFalseRow r₀ A` below the inserted row `r₀`. -/
theorem insertFalseRow_apply_of_gt {m₀ n₀ : ℕ} (r₀ : Fin (m₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) {i : Fin (m₀ + 1)} (hi : r₀.1 < i.1) (j : Fin n₀) :
    insertFalseRow r₀ A i j = A ⟨i.1 - 1, by omega⟩ j := by
  dsimp [insertFalseRow]; split_ifs <;> first | rfl | omega

@[simp] theorem insertFalseCol_same {m₀ n₀ : ℕ} (c₀ : Fin (n₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) (i : Fin m₀) : insertFalseCol c₀ A i c₀ = false := by
  simp [insertFalseCol]

/-- Entry evaluation of `insertFalseCol c₀ A` left of the inserted column `c₀`. -/
theorem insertFalseCol_apply_of_lt {m₀ n₀ : ℕ} (c₀ : Fin (n₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) (i : Fin m₀) {j : Fin (n₀ + 1)} (hj : j.1 < c₀.1) :
    insertFalseCol c₀ A i j = A i ⟨j.1, by omega⟩ := by
  rw [insertFalseCol_def, Matrix.transpose_apply, insertFalseRow_apply_of_lt c₀ A.transpose hj i,
    Matrix.transpose_apply]

/-- Entry evaluation of `insertFalseCol c₀ A` right of the inserted column `c₀`. -/
theorem insertFalseCol_apply_of_gt {m₀ n₀ : ℕ} (c₀ : Fin (n₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) (i : Fin m₀) {j : Fin (n₀ + 1)} (hj : c₀.1 < j.1) :
    insertFalseCol c₀ A i j = A i ⟨j.1 - 1, by omega⟩ := by
  rw [insertFalseCol_def, Matrix.transpose_apply, insertFalseRow_apply_of_gt c₀ A.transpose hj i,
    Matrix.transpose_apply]

/-- Deleting any row `z ∈ [r₀, r₀ + L]` via `z.succAbove` from `insertFalseRow r₀ A` recovers `A`
whenever rows `[r₀, r₀ + L)` of `A` are all-`false`. -/
theorem submatrix_succAbove_insertFalseRow {m₀ n₀ L : ℕ} {r₀ : Fin (m₀ + 1)}
    {A : Matrix (Fin m₀) (Fin n₀) Bool}
    (hzA : ∀ (i : Fin m₀) (j : Fin n₀), r₀.1 ≤ i.1 → i.1 < r₀.1 + L → A i j = false)
    {z : Fin (m₀ + 1)} (hz₁ : r₀.1 ≤ z.1) (hz₂ : z.1 ≤ r₀.1 + L) :
    (insertFalseRow r₀ A).submatrix z.succAbove _root_.id = A := by
  ext i j; change insertFalseRow r₀ A (z.succAbove i) j = A i j
  by_cases hiz : i.1 < z.1
  · have hsucc : (z.succAbove i).1 = i.1 := by
      rw [Fin.succAbove_of_castSucc_lt z i (show i.castSucc < z from hiz)]; rfl
    dsimp [insertFalseRow]; split_ifs with h₁ h₂
    · congr
    · rw [hzA ⟨(z.succAbove i).1 - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega),
        hzA i j (by omega) (by omega)]
    · symm; exact hzA i j (by omega) (by omega)
  · have hsucc : (z.succAbove i).1 = i.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc z i (show z ≤ i.castSucc from not_lt.mp hiz)]; rfl
    dsimp [insertFalseRow]; split_ifs with h₁ h₂
    · omega
    · congr; omega
    · omega

/-- Inserting an all-`false` row preserves `binaryWeight`. -/
@[simp] theorem binaryWeight_insertFalseRow {m₀ n₀ : ℕ} (r₀ : Fin (m₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) :
    (insertFalseRow r₀ A).binaryWeight = A.binaryWeight := by
  have hsub : (insertFalseRow r₀ A).submatrix r₀.succAbove _root_.id = A :=
    submatrix_succAbove_insertFalseRow (L := 0) (fun _ _ h₁ h₂ ↦ by omega) le_rfl (by omega)
  have hrow : ∀ (i : Fin m₀) (j : Fin n₀), insertFalseRow r₀ A (r₀.succAbove i) j = A i j :=
    fun i j ↦ congrFun (congrFun hsub i) j
  calc (insertFalseRow r₀ A).binaryWeight
      = ∑ i : Fin (m₀ + 1), #(Finset.univ.filter fun j : Fin n₀ ↦ insertFalseRow r₀ A i j = true) :=
        binaryWeight_eq_sum_rows _
    _ = #(Finset.univ.filter fun j : Fin n₀ ↦ insertFalseRow r₀ A r₀ j = true) +
          ∑ i : Fin m₀, #(Finset.univ.filter fun j : Fin n₀ ↦
            insertFalseRow r₀ A (r₀.succAbove i) j = true) := Fin.sum_univ_succAbove _ r₀
    _ = A.binaryWeight := by simp_rw [insertFalseRow_same, hrow]; simp [binaryWeight_eq_sum_rows]

/-- If rows `[r₀, r₀ + L)` of `A` are all-`false`, then rows `[r₀, r₀ + L + 1)` of
`insertFalseRow r₀ A` are all-`false`. -/
theorem zeroRows_insertFalseRow {m₀ n₀ L : ℕ} {r₀ : Fin (m₀ + 1)}
    {A : Matrix (Fin m₀) (Fin n₀) Bool} (hrL : r₀.1 + L ≤ m₀)
    (hzA : ∀ (i : Fin m₀) (j : Fin n₀), r₀.1 ≤ i.1 → i.1 < r₀.1 + L → A i j = false) :
    r₀.1 + (L + 1) ≤ m₀ + 1 ∧ ∀ (i : Fin (m₀ + 1)) (j : Fin n₀),
      r₀.1 ≤ i.1 → i.1 < r₀.1 + (L + 1) → insertFalseRow r₀ A i j = false := by
  refine ⟨by omega, fun i j hi₁ hi₂ ↦ ?_⟩
  dsimp [insertFalseRow]; split_ifs with h₁ h₂
  · omega
  · exact hzA ⟨i.1 - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
  · rfl

/-- `insertFalseRow` extends `L` consecutive zero rows to `L + 1` consecutive zero rows. -/
theorem hasConsecutiveZeroRows_insertFalseRow {m₀ n₀ L : ℕ} {r₀ : Fin (m₀ + 1)}
    {A : Matrix (Fin m₀) (Fin n₀) Bool} (hrL : r₀.1 + L ≤ m₀)
    (hzA : ∀ (i : Fin m₀) (j : Fin n₀), r₀.1 ≤ i.1 → i.1 < r₀.1 + L → A i j = false) :
    HasConsecutiveZeroRows (L + 1) (insertFalseRow r₀ A) := ⟨r₀.1, zeroRows_insertFalseRow hrL hzA⟩

/-- `insertFalseRow` preserves consecutive all-`false` columns. -/
theorem hasConsecutiveZeroCols_of_insertFalseRow {m₀ n₀ Lc : ℕ} (r₀ : Fin (m₀ + 1))
    {A : Matrix (Fin m₀) (Fin n₀) Bool} (hc : HasConsecutiveZeroCols Lc A) :
    HasConsecutiveZeroCols Lc (insertFalseRow r₀ A) := by
  obtain ⟨c₀, hcL, hcA⟩ := hc
  refine ⟨c₀, hcL, fun i j hj₁ hj₂ ↦ ?_⟩
  dsimp [insertFalseRow]; split_ifs
  · exact hcA _ j hj₁ hj₂
  · exact hcA _ j hj₁ hj₂
  · rfl

/-- **Zero-row interval duplication**: if `A` is `P`-saturated and has `L` consecutive all-`false`
rows starting at `r₀` with `max (max k l) 2 ≤ L`, then `insertFalseRow r₀ A` is `P`-saturated. -/
theorem isBinarySaturated_insertFalseRow {k l m₀ n₀ L : ℕ} {P : Matrix (Fin k) (Fin l) Bool}
    {A : Matrix (Fin m₀) (Fin n₀) Bool} {r₀ : Fin (m₀ + 1)}
    (hL : max (max k l) 2 ≤ L) (hrL : r₀.1 + L ≤ m₀)
    (hzA : ∀ (i : Fin m₀) (j : Fin n₀), r₀.1 ≤ i.1 → i.1 < r₀.1 + L → A i j = false)
    (hSat : IsBinarySaturated P A) :
    IsBinarySaturated P (insertFalseRow r₀ A) := by
  have hkL : k ≤ L := (le_max_left k l).trans ((le_max_left _ 2).trans hL)
  have h2L : 2 ≤ L := (le_max_right _ 2).trans hL
  set A' := insertFalseRow r₀ A
  refine ⟨fun ⟨f⟩ ↦ ?_, fun r c hrc ↦ ?_⟩
  · let Z : Finset (Fin (m₀ + 1)) := (Finset.univ : Finset (Fin (L + 1))).map
      ⟨fun t : Fin (L + 1) ↦ ⟨r₀.1 + t.1, by omega⟩, fun t₁ t₂ h ↦ Fin.ext
        (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hcardZ : #(Finset.univ.image f.rowMap) < #Z := by
      have hle : #(Finset.univ.image f.rowMap) ≤ k := Finset.card_image_le.trans_eq (by simp)
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨z₀, hzZ, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardZ
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hzZ
    have hnot_eq : ∀ i : Fin k, f.rowMap i ≠ ⟨r₀.1 + t.1, by omega⟩ := fun i hEq ↦
      hz_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq⟩)
    let z : Fin (m₀ + 1) := ⟨r₀.1 + t.1, by omega⟩
    have hrange : ∀ i : Fin k, ∃ i' : Fin m₀, z.succAbove i' = f.rowMap i := fun i ↦ by
      simpa [Fin.range_succAbove] using hnot_eq i
    let r' : Fin k → Fin m₀ := fun i ↦ (hrange i).choose
    have hr'_spec : ∀ i : Fin k, z.succAbove (r' i) = f.rowMap i := fun i ↦ (hrange i).choose_spec
    have hsub := submatrix_succAbove_insertFalseRow hzA (z := z) (by dsimp [z]; omega)
      (by dsimp [z]; omega)
    have hrow : ∀ (i' : Fin m₀) (j' : Fin n₀), A' (z.succAbove i') j' = A i' j' :=
      fun i' j' ↦ congrFun (congrFun hsub i') j'
    exact hSat.1 ⟨⟨r', f.colMap, fun i₁ i₂ h ↦ (Fin.strictMono_succAbove z).lt_iff_lt.mp
        (by rw [hr'_spec, hr'_spec]; exact f.strictMono_row h),
      f.strictMono_col, fun i j hij ↦ by rw [← hrow, hr'_spec]; exact f.map_true hij⟩⟩
  · let z₁ : Fin (m₀ + 1) := r₀
    let z₂ : Fin (m₀ + 1) := ⟨r₀.1 + 1, by omega⟩
    obtain ⟨z, hz_ne, hz₁, hz₂⟩ : ∃ z : Fin (m₀ + 1), z ≠ r ∧ r₀.1 ≤ z.1 ∧ z.1 ≤ r₀.1 + L := by
      by_cases h : r = z₁
      · exact ⟨z₂, fun hEq ↦ by
            have := congrArg Fin.val (hEq.trans h); dsimp [z₁, z₂] at this; omega,
          by dsimp [z₂]; omega, by dsimp [z₂]; omega⟩
      · exact ⟨z₁, Ne.symm h, le_rfl, by dsimp [z₁]; omega⟩
    obtain ⟨r', hr'⟩ : ∃ r' : Fin m₀, z.succAbove r' = r := by
      simpa [Fin.range_succAbove] using hz_ne.symm
    have hsub := submatrix_succAbove_insertFalseRow hzA hz₁ hz₂
    have hrow : ∀ (i' : Fin m₀) (j' : Fin n₀), A' (z.succAbove i') j' = A i' j' :=
      fun i' j' ↦ congrFun (congrFun hsub i') j'
    have hAr' : A r' c = false := by rw [← hrow, hr']; exact hrc
    obtain ⟨f⟩ := hSat.2 r' c hAr'
    exact ⟨⟨z.succAbove ∘ f.rowMap, f.colMap, (Fin.strictMono_succAbove z).comp f.strictMono_row,
      f.strictMono_col, fun i j hij ↦ by
        rcases setTrue_eq_true_iff.mp (f.map_true hij) with ⟨h₁, h₂⟩ | hA
        · exact setTrue_eq_true_iff.mpr (.inl ⟨by dsimp; rw [h₁, hr'], h₂⟩)
        · exact setTrue_eq_true_iff.mpr (.inr (by dsimp; rwa [hrow]))⟩⟩

/-- Inserting an all-`false` column preserves `binaryWeight`. -/
@[simp] theorem binaryWeight_insertFalseCol {m₀ n₀ : ℕ} (c₀ : Fin (n₀ + 1))
    (A : Matrix (Fin m₀) (Fin n₀) Bool) :
    (insertFalseCol c₀ A).binaryWeight = A.binaryWeight := by
  rw [insertFalseCol, binaryWeight_transpose, binaryWeight_insertFalseRow, binaryWeight_transpose]

/-- `insertFalseCol` extends `L` consecutive zero columns to `L + 1` consecutive zero columns. -/
theorem hasConsecutiveZeroCols_insertFalseCol {m₀ n₀ L : ℕ} {c₀ : Fin (n₀ + 1)}
    {A : Matrix (Fin m₀) (Fin n₀) Bool} (hcL : c₀.1 + L ≤ n₀)
    (hzA : ∀ (i : Fin m₀) (j : Fin n₀), c₀.1 ≤ j.1 → j.1 < c₀.1 + L → A i j = false) :
    HasConsecutiveZeroCols (L + 1) (insertFalseCol c₀ A) := by
  rw [insertFalseCol, hasConsecutiveZeroCols_iff_transpose, transpose_transpose]
  exact hasConsecutiveZeroRows_insertFalseRow hcL fun i j ↦ hzA j i

/-- **Zero-column interval duplication**: symmetric counterpart of
`isBinarySaturated_insertFalseRow`. -/
theorem isBinarySaturated_insertFalseCol {k l m₀ n₀ L : ℕ} {P : Matrix (Fin k) (Fin l) Bool}
    {A : Matrix (Fin m₀) (Fin n₀) Bool} {c₀ : Fin (n₀ + 1)}
    (hL : max (max k l) 2 ≤ L) (hcL : c₀.1 + L ≤ n₀)
    (hzA : ∀ (i : Fin m₀) (j : Fin n₀), c₀.1 ≤ j.1 → j.1 < c₀.1 + L → A i j = false)
    (hSat : IsBinarySaturated P A) :
    IsBinarySaturated P (insertFalseCol c₀ A) := by
  rw [insertFalseCol, ← isBinarySaturated_transpose_iff, transpose_transpose]
  refine isBinarySaturated_insertFalseRow ?_ hcL (fun i j ↦ hzA j i)
    (isBinarySaturated_transpose_iff.mpr hSat)
  rw [max_comm l k]; exact hL

private theorem exists_isBinarySaturated_rows_ge {k l m₀ n₀ L : ℕ}
    {P : Matrix (Fin k) (Fin l) Bool} {A : Matrix (Fin m₀) (Fin n₀) Bool}
    (hL : max (max k l) 2 ≤ L) (hSat : IsBinarySaturated P A) (hr : HasConsecutiveZeroRows L A) :
    ∀ d : ℕ, ∃ B : Matrix (Fin (m₀ + d)) (Fin n₀) Bool,
      IsBinarySaturated P B ∧ B.binaryWeight = A.binaryWeight ∧ HasConsecutiveZeroRows L B ∧
        (∀ Lc, HasConsecutiveZeroCols Lc A → HasConsecutiveZeroCols Lc B)
  | 0 => ⟨A, hSat, rfl, hr, fun _ h ↦ h⟩
  | d + 1 => by
    obtain ⟨B, hBSat, hBw, ⟨r₀, hrL, hzB⟩, hBc⟩ :=
      exists_isBinarySaturated_rows_ge hL hSat hr d
    let r₀' : Fin (m₀ + d + 1) := ⟨r₀, by omega⟩
    have hSat' := isBinarySaturated_insertFalseRow hL (r₀ := r₀') hrL hzB hBSat
    obtain ⟨_, hz'⟩ := zeroRows_insertFalseRow (r₀ := r₀') hrL hzB
    exact ⟨insertFalseRow r₀' B, hSat', (binaryWeight_insertFalseRow r₀' B).trans hBw,
      ⟨r₀, by omega, fun i j h₁ h₂ ↦ hz' i j h₁ (by dsimp [r₀']; omega)⟩,
      fun Lc hAc ↦ hasConsecutiveZeroCols_of_insertFalseRow r₀' (hBc Lc hAc)⟩

/-- If a `P`-saturated matrix `A` on `Fin m₀ × Fin n₀` has both `L` consecutive all-`false` rows
and `L` consecutive all-`false` columns (`L ≥ max (max k l) 2`), then
`binaryMatrixSat m n P ≤ A.binaryWeight` for all `m ≥ m₀` and `n ≥ n₀`. -/
theorem binaryMatrixSat_le_of_hasConsecutiveZeroRows_Cols {k l m₀ n₀ m n L : ℕ}
    {P : Matrix (Fin k) (Fin l) Bool} {A : Matrix (Fin m₀) (Fin n₀) Bool}
    (hL : max (max k l) 2 ≤ L) (hSat : IsBinarySaturated P A)
    (hr : HasConsecutiveZeroRows L A) (hc : HasConsecutiveZeroCols L A)
    (hm : m₀ ≤ m) (hn : n₀ ≤ n) :
    binaryMatrixSat m n P ≤ A.binaryWeight := by
  obtain ⟨B₁, hB₁Sat, hB₁w, -, hB₁c⟩ := exists_isBinarySaturated_rows_ge hL hSat hr (m - m₀)
  have hL' : max (max l k) 2 ≤ L := by rwa [max_comm l k]
  obtain ⟨B₂, hB₂Sat, hB₂w, -, -⟩ :=
    exists_isBinarySaturated_rows_ge hL' (isBinarySaturated_transpose_iff.mpr hB₁Sat)
      (hasConsecutiveZeroCols_iff_transpose.mp (hB₁c L hc)) (n - n₀)
  let eR : Fin m ≃o Fin (m₀ + (m - m₀)) := Fin.castOrderIso (by omega)
  let eC : Fin n ≃o Fin (n₀ + (n - n₀)) := Fin.castOrderIso (by omega)
  let B : Matrix (Fin m) (Fin n) Bool := B₂.transpose.submatrix eR eC
  have hBSat : IsBinarySaturated P B :=
    (isBinarySaturated_submatrix_orderIso_right eR eC).mpr
      (isBinarySaturated_transpose_iff.mp (by simpa using hB₂Sat))
  have hBw : B.binaryWeight = A.binaryWeight := by
    change (B₂.transpose.submatrix eR.toEquiv eC.toEquiv).binaryWeight = A.binaryWeight
    rw [binaryWeight_submatrix_equiv, binaryWeight_transpose, hB₂w, binaryWeight_transpose, hB₁w]
  exact (binaryMatrixSat_le_of_isBinarySaturated hBSat).trans_eq hBw

/-- **Gap pigeonhole row bound**: any `A : Matrix (Fin m) (Fin n) Bool` with no `L` consecutive
all-`false` rows satisfies `m ≤ L * A.binaryWeight + L - 1`. -/
theorem rows_le_of_not_hasConsecutiveZeroRows {m n L : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hno : ¬ HasConsecutiveZeroRows L A) :
    m ≤ L * A.binaryWeight + L - 1 := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact (hno ⟨0, Nat.zero_le m, fun _ _ h₁ h₂ ↦ by omega⟩).elim
  let Rnz : Finset (Fin m) := Finset.univ.filter fun i ↦ ∃ j : Fin n, A i j = true
  have hRnz_le : #Rnz ≤ A.binaryWeight := by
    calc #Rnz = ∑ i ∈ Rnz, 1 := by simp
      _ ≤ ∑ i ∈ Rnz, #(Finset.univ.filter fun j : Fin n ↦ A i j = true) :=
          Finset.sum_le_sum fun i hi ↦ Finset.card_pos.mpr <|
            let ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2; ⟨j, by simp [hj]⟩
      _ ≤ ∑ i : Fin m, #(Finset.univ.filter fun j : Fin n ↦ A i j = true) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = A.binaryWeight := (binaryWeight_eq_sum_rows A).symm
  let S : Fin m → Finset (Fin m) := fun i ↦ Rnz.filter (· ≤ i)
  have hgap_none : ∀ i : Fin m, ¬ (S i).Nonempty → i.1 < L - 1 := fun i hne ↦ by
    by_contra hge
    refine hno ⟨0, by omega, fun x j _ hx ↦ ?_⟩
    by_contra htrue
    exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, j, Bool.eq_true_of_not_eq_false htrue⟩, by change x.1 ≤ i.1; omega⟩⟩
  have hgap_some : ∀ (i : Fin m) (h : (S i).Nonempty), i.1 - ((S i).max' h).1 < L := fun i h ↦ by
    set r := (S i).max' h
    by_contra hge
    refine hno ⟨r.1 + 1, by have := i.isLt; omega, fun x j hx₁ hx₂ ↦ ?_⟩
    by_contra htrue
    have hxS : x ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, j, Bool.eq_true_of_not_eq_false htrue⟩, by change x.1 ≤ i.1; omega⟩
    have hle : x.1 ≤ r.1 := Finset.le_max' (S i) x hxS
    omega
  let bad : Option {r // r ∈ Rnz} × Fin L := (none, ⟨L - 1, by omega⟩)
  let T : Finset (Option {r // r ∈ Rnz} × Fin L) := Finset.univ.erase bad
  let φ : Fin m → {p // p ∈ T} := fun i ↦
    if h : (S i).Nonempty then
      ⟨(some ⟨(S i).max' h, (Finset.mem_filter.mp ((S i).max'_mem h)).1⟩,
        ⟨i.1 - ((S i).max' h).1, hgap_some i h⟩),
        Finset.mem_erase.mpr ⟨fun hEq ↦ by simp [bad] at hEq, Finset.mem_univ _⟩⟩
    else
      ⟨(none, ⟨i.1, by have := hgap_none i h; omega⟩), Finset.mem_erase.mpr ⟨fun hEq ↦ by
        have := congrArg (fun p ↦ p.2.1) hEq; dsimp [bad] at this
        have := hgap_none i h; omega, Finset.mem_univ _⟩⟩
  have hinj : Injective φ := fun i₁ i₂ hEq ↦ by
    have hval := congrArg Subtype.val hEq
    by_cases h₁ : (S i₁).Nonempty <;> by_cases h₂ : (S i₂).Nonempty <;>
      simp only [φ, h₁, h₂, ↓reduceDIte] at hval
    · rcases Prod.mk.inj hval with ⟨hr, hd⟩
      have hr' : (S i₁).max' h₁ = (S i₂).max' h₂ := congrArg Subtype.val (Option.some.inj hr)
      have hd' : i₁.1 - ((S i₁).max' h₁).1 = i₂.1 - ((S i₂).max' h₂).1 := congrArg Fin.val hd
      have hle₁ : ((S i₁).max' h₁).1 ≤ i₁.1 := (Finset.mem_filter.mp ((S i₁).max'_mem h₁)).2
      have hle₂ : ((S i₂).max' h₂).1 ≤ i₂.1 := (Finset.mem_filter.mp ((S i₂).max'_mem h₂)).2
      rw [hr'] at hle₁ hd'; exact Fin.ext (by omega)
    · nomatch (Prod.mk.inj hval).1
    · nomatch (Prod.mk.inj hval).1
    · exact Fin.ext (congrArg (fun p ↦ p.2.1) hval)
  have hcard := Fintype.card_le_of_injective φ hinj
  have hcod : Fintype.card {p // p ∈ T} = (#Rnz + 1) * L - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ,
      Fintype.card_prod, Fintype.card_option, Fintype.card_coe, Fintype.card_fin]
  rw [Fintype.card_fin, hcod] at hcard
  have hmul : (#Rnz + 1) * L ≤ L * A.binaryWeight + L := by
    calc (#Rnz + 1) * L = L * #Rnz + L := by ring
      _ ≤ L * A.binaryWeight + L := Nat.add_le_add_right (Nat.mul_le_mul_left L hRnz_le) L
  omega

/-- **Gap pigeonhole column bound**: any `A : Matrix (Fin m) (Fin n) Bool` with no `L` consecutive
all-`false` columns satisfies `n ≤ L * A.binaryWeight + L - 1`. -/
theorem cols_le_of_not_hasConsecutiveZeroCols {m n L : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hno : ¬ HasConsecutiveZeroCols L A) :
    n ≤ L * A.binaryWeight + L - 1 := by
  rw [← binaryWeight_transpose A]
  exact rows_le_of_not_hasConsecutiveZeroRows
    fun hr ↦ hno (hasConsecutiveZeroCols_iff_transpose.mpr hr)

end IntervalDuplication

/-! ### 2. The Fulek–Keszegh saturation dichotomy -/

section FulekKeszegh

/-- Lexicographic prefix matrix on `Fin m × Fin n` with `true` at the first `t` entries under
`(i, j) ↦ i.1 * n + j.1`. -/
@[expose]
def prefixMatrix (m n t : ℕ) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide (i.1 * n + j.1 < t)

/-- Definitional expansion of `Matrix.prefixMatrix`. -/
theorem prefixMatrix_def (m n t : ℕ) :
    prefixMatrix m n t = Matrix.of fun (i : Fin m) (j : Fin n) ↦ decide (i.1 * n + j.1 < t) := rfl

@[simp] theorem prefixMatrix_apply_eq_true (m n t : ℕ) (i : Fin m) (j : Fin n) :
    prefixMatrix m n t i j = true ↔ i.1 * n + j.1 < t := by simp [prefixMatrix]

@[simp] theorem prefixMatrix_zero (m n : ℕ) : prefixMatrix m n 0 = ⊥ := by
  ext i j; simp [prefixMatrix]

private theorem prefixMatrix_succ_eq_setTrue {m n t : ℕ} (hn : 0 < n) (ht : t < m * n) :
    prefixMatrix m n (t + 1) =
      (prefixMatrix m n t).setTrue ⟨t / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        ⟨t % n, Nat.mod_lt t hn⟩ := by
  set x : Fin m := ⟨t / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  set y : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
  have hxy : x.1 * n + y.1 = t := by dsimp [x, y]; have := Nat.div_add_mod t n; nlinarith
  ext i j
  rw [Bool.eq_iff_iff, prefixMatrix_apply_eq_true, setTrue_eq_true_iff, prefixMatrix_apply_eq_true]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | hlt <;> omega⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | hEq
  · exact .inr h
  · have hi : i.1 = x.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h₁ | h₁
      · have := Nat.mul_le_mul_right n h₁; have := j.isLt; nlinarith
      · have := Nat.mul_le_mul_right n h₁; have := y.isLt; nlinarith
    exact .inl ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

private theorem card_filter_lt_fin (m k : ℕ) :
    #(Finset.univ.filter fun i : Fin m ↦ i.1 < k) ≤ k := by
  let S := Finset.univ.filter fun i : Fin m ↦ i.1 < k
  rw [← Fintype.card_coe]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : S ↦ (⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩ : Fin k))
    fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))

private theorem card_filter_not_add_le_fin (m k : ℕ) :
    #(Finset.univ.filter fun i : Fin m ↦ ¬ i.1 + k ≤ m) ≤ k := by
  let S := Finset.univ.filter fun i : Fin m ↦ ¬ i.1 + k ≤ m
  rw [← Fintype.card_coe]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : S ↦ (⟨m - 1 - i.1.1, by
      have := (Finset.mem_filter.mp i.2).2; have := i.1.isLt; omega⟩ : Fin k))
    fun i₁ i₂ h ↦ Subtype.ext <| Fin.ext <| by
      have := (Finset.mem_filter.mp i₁.2).2; have := (Finset.mem_filter.mp i₂.2).2
      have := i₁.1.isLt; have := i₂.1.isLt; have hv := congrArg Fin.val h; dsimp at hv; omega

private theorem binaryMatrixSat_le_linear_fin {k l m n : ℕ} {P : Matrix (Fin k) (Fin l) Bool}
    (hP : ∃ i j, P i j = true) (hm : 2 * k ≤ m) (hn : 2 * l ≤ n) :
    binaryMatrixSat m n P ≤ 2 * (k + l) * (m + n) := by
  classical
  rcases hP with ⟨i₀, j₀, hi₀j₀⟩
  have hP' : ∃ i j, P i j = true := ⟨i₀, j₀, hi₀j₀⟩
  have hk : 0 < k := i₀.pos
  have hl : 0 < l := j₀.pos
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have hkn : HasBinarySubmatrix P (prefixMatrix m n (k * n)) :=
    ⟨Fin.castLE (by omega), Fin.castLE (by omega), Fin.strictMono_castLE _,
      Fin.strictMono_castLE _, fun i j _ ↦ by
        rw [prefixMatrix_apply_eq_true]
        have := Nat.mul_le_mul_right n i.isLt; have := j.isLt; dsimp; nlinarith⟩
  have hex : ∃ t, HasBinarySubmatrix P (prefixMatrix m n t) := ⟨k * n, hkn⟩
  set t₀ := Nat.find hex with ht₀_def
  have ht₀_kn : t₀ ≤ k * n := Nat.find_min' hex hkn
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    have hspec := Nat.find_spec hex; rw [← ht₀_def, h0, prefixMatrix_zero] at hspec
    exact binaryMatrixFree_bot hP' hspec
  let t := t₀ - 1
  have ht_kn : t < k * n := by omega
  have ht_mn : t < m * n := lt_of_lt_of_le ht_kn (Nat.mul_le_mul_right n (by omega))
  let x : Fin m := ⟨t / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let y : Fin n := ⟨t % n, Nat.mod_lt t hn_pos⟩
  have hxy : x.1 * n + y.1 = t := by dsimp [x, y]; have := Nat.div_add_mod t n; nlinarith
  have hx_lt_k : x.1 < k := by
    by_contra hge; have := Nat.mul_le_mul_right n (not_lt.mp hge); omega
  let A₀ := prefixMatrix m n t
  have hA₀_free : BinaryMatrixFree P A₀ := Nat.find_min hex (by omega)
  have hcov : HasBinarySubmatrix P (A₀.setTrue x y) := by
    have hspec := Nat.find_spec hex
    rw [← ht₀_def, show t₀ = t + 1 by omega, prefixMatrix_succ_eq_setTrue hn_pos ht_mn] at hspec
    exact hspec
  obtain ⟨f⟩ := hcov
  obtain ⟨a, b, -, hfa, hfb⟩ : ∃ a b, P a b = true ∧ f.rowMap a = x ∧ f.colMap b = y := by
    by_contra hnone; push Not at hnone
    exact hA₀_free ⟨f.rowMap, f.colMap, f.strictMono_row, f.strictMono_col, fun i j hij ↦ by
      rcases setTrue_eq_true_iff.mp (f.map_true hij) with ⟨h₁, h₂⟩ | hA
      · exact False.elim (hnone i j hij h₁ h₂)
      · exact hA⟩
  have hfa_val : (f.rowMap a).1 = x.1 := congrArg Fin.val hfa
  have hfb_val : (f.colMap b).1 = y.1 := congrArg Fin.val hfb
  have hpos_le : ∀ i j, P i j = true → i < a ∨ (i = a ∧ j ≤ b) := fun i j hij ↦ by
    have hle_t : (f.rowMap i).1 * n + (f.colMap j).1 ≤ x.1 * n + y.1 := by
      rcases setTrue_eq_true_iff.mp (f.map_true hij) with ⟨h₁, h₂⟩ | hA
      · rw [h₁, h₂]
      · rw [prefixMatrix_apply_eq_true] at hA; omega
    rcases lt_trichotomy i a with hlt | rfl | hgt
    · exact .inl hlt
    · refine .inr ⟨rfl, f.strictMono_col.le_iff_le.mp ?_⟩
      rw [hfa_val] at hle_t; exact Fin.le_def.mpr (by omega)
    · exfalso
      have hfx : x.1 + 1 ≤ (f.rowMap i).1 := by rw [← hfa_val]; exact f.strictMono_row hgt
      have := Nat.mul_le_mul_right n hfx; have := y.isLt; nlinarith
  obtain ⟨A, hA₀A, hASat⟩ := exists_isBinarySaturated_ge hA₀_free
  have hA_top : ∀ i < a, ∀ c : Fin n, A (f.rowMap i) c = true := fun i hi c ↦ by
    apply le_iff_bool.mp hA₀A; rw [prefixMatrix_apply_eq_true]
    have hfx : (f.rowMap i).1 + 1 ≤ x.1 := by rw [← hfa_val]; exact f.strictMono_row hi
    have := Nat.mul_le_mul_right n hfx; have := c.isLt; nlinarith
  have hmid_row : ∀ i' : Fin m, x.1 ≤ i'.1 → i'.1 + k ≤ m →
      #(Finset.univ.filter fun c : Fin n ↦ c.1 + l ≤ n ∧ A i' c = true) ≤ b.1 := by
    intro i' hi'₁ hi'₂; by_contra hgt
    let S := Finset.univ.filter fun c : Fin n ↦ c.1 + l ≤ n ∧ A i' c = true
    have hbS : b.1 + 1 ≤ #S := not_le.mp hgt
    let cs := S.orderIsoOfFin rfl
    have hcb_le : (cs ⟨b.1, hbS⟩).1.1 + l ≤ n := (Finset.mem_filter.mp (cs ⟨b.1, hbS⟩).2).2.1
    let rMap : Fin k → Fin m := fun i ↦
      if i < a then f.rowMap i else ⟨i'.1 + (i.1 - a.1), by omega⟩
    let cMap : Fin l → Fin n := fun j ↦
      if hj : j ≤ b then (cs ⟨j.1, by omega⟩).1
      else ⟨(cs ⟨b.1, hbS⟩).1.1 + (j.1 - b.1), by omega⟩
    refine hASat.1 ⟨⟨rMap, cMap, fun i₁ i₂ h ↦ ?_, fun j₁ j₂ h ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · by_cases h₁ : i₁ < a <;> by_cases h₂ : i₂ < a <;> simp only [rMap, h₁, h₂, ↓reduceIte]
      · exact f.strictMono_row h
      · have : (f.rowMap i₁).1 < x.1 := by rw [← hfa_val]; exact f.strictMono_row h₁
        change (f.rowMap i₁).1 < i'.1 + (i₂.1 - a.1); omega
      · omega
      · change i'.1 + (i₁.1 - a.1) < i'.1 + (i₂.1 - a.1); omega
    · by_cases h₁ : j₁ ≤ b <;> by_cases h₂ : j₂ ≤ b <;> simp only [cMap, h₁, h₂, ↓reduceDIte]
      · exact cs.strictMono h
      · have hle : (cs ⟨j₁.1, by omega⟩).1.1 ≤ (cs ⟨b.1, hbS⟩).1.1 :=
          cs.monotone (Fin.le_def.mpr h₁)
        change (cs ⟨j₁.1, _⟩).1.1 < (cs ⟨b.1, hbS⟩).1.1 + (j₂.1 - b.1); omega
      · omega
      · change (cs ⟨b.1, hbS⟩).1.1 + (j₁.1 - b.1) < (cs ⟨b.1, hbS⟩).1.1 + (j₂.1 - b.1); omega
    · rcases hpos_le i j hij with hia | ⟨rfl, hjb⟩
      · simp only [rMap, hia, ↓reduceIte]; exact hA_top i hia (cMap j)
      · simp only [rMap, lt_irrefl, ↓reduceIte, Nat.sub_self, add_zero, Fin.eta, cMap, hjb,
          ↓reduceDIte]
        exact (Finset.mem_filter.mp (cs ⟨j.1, by omega⟩).2).2.2
  have hmid_full : ∀ i' : Fin m, x.1 ≤ i'.1 → i'.1 + k ≤ m →
      #(Finset.univ.filter fun c : Fin n ↦ A i' c = true) ≤ 2 * l := fun i' h₁ h₂ ↦ by
    have hsub : (Finset.univ.filter fun c : Fin n ↦ A i' c = true) ⊆
        (Finset.univ.filter fun c : Fin n ↦ c.1 + l ≤ n ∧ A i' c = true) ∪
          (Finset.univ.filter fun c : Fin n ↦ ¬ c.1 + l ≤ n) := fun c hc ↦ by
      have hAc := (Finset.mem_filter.mp hc).2
      by_cases hcl : c.1 + l ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl, hAc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩)
    calc #(Finset.univ.filter fun c : Fin n ↦ A i' c = true)
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ b.1 + l := Nat.add_le_add (hmid_row i' h₁ h₂) (card_filter_not_add_le_fin n l)
      _ ≤ 2 * l := by have := b.isLt; omega
  let Bad : Finset (Fin m) := Finset.univ.filter fun i' : Fin m ↦ ¬ (x.1 ≤ i'.1 ∧ i'.1 + k ≤ m)
  have hBad_card : #Bad ≤ 2 * k := by
    have hsub : Bad ⊆ (Finset.univ.filter fun i' : Fin m ↦ i'.1 < k) ∪
        (Finset.univ.filter fun i' : Fin m ↦ ¬ i'.1 + k ≤ m) := fun i' hi' ↦ by
      have h := (Finset.mem_filter.mp hi').2
      by_cases h₁ : i'.1 < k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by have := card_filter_lt_fin m k; have := card_filter_not_add_le_fin m k; omega))
  let rowWt : Fin m → ℕ := fun i' ↦ #(Finset.univ.filter fun c : Fin n ↦ A i' c = true)
  have hwt : A.binaryWeight ≤ 2 * k * n + m * (2 * l) := by
    calc A.binaryWeight
        = ∑ i' : Fin m, rowWt i' := binaryWeight_eq_sum_rows A
      _ = ∑ i' ∈ Bad, rowWt i' + ∑ i' ∈ Badᶜ, rowWt i' :=
          (Finset.sum_add_sum_compl Bad rowWt).symm
      _ ≤ ∑ _ ∈ Bad, n + ∑ _ ∈ Badᶜ, (2 * l) := by
          refine Nat.add_le_add (Finset.sum_le_sum fun i' _ ↦ ?_)
            (Finset.sum_le_sum fun i' hi' ↦ ?_)
          · exact (Finset.card_filter_le _ _).trans_eq (by simp)
          · have hgood : x.1 ≤ i'.1 ∧ i'.1 + k ≤ m := by simpa [Bad] using hi'
            exact hmid_full i' hgood.1 hgood.2
      _ = #Bad * n + #Badᶜ * (2 * l) := by simp
      _ ≤ 2 * k * n + m * (2 * l) := Nat.add_le_add (Nat.mul_le_mul_right n hBad_card)
          (Nat.mul_le_mul_right (2 * l) ((Finset.card_le_univ _).trans_eq (by simp)))
  exact (binaryMatrixSat_le_of_isBinarySaturated hASat).trans (by nlinarith)

/-- **Fulek–Keszegh linear upper bound**: for any Boolean matrix `P` on finite linearly ordered
types `R, C` with at least one `true` entry and all `m ≥ 2 * Fintype.card R`,
`n ≥ 2 * Fintype.card C`, `binaryMatrixSat m n P ≤ 2 * (Fintype.card R + Fintype.card C) * (m + n)`.
-/
theorem binaryMatrixSat_le_linear {R C : Type*} [Fintype R] [LinearOrder R] [Fintype C]
    [LinearOrder C] {m n : ℕ} {P : Matrix R C Bool} (hP : ∃ i j, P i j = true)
    (hm : 2 * Fintype.card R ≤ m) (hn : 2 * Fintype.card C ≤ n) :
    binaryMatrixSat m n P ≤ 2 * (Fintype.card R + Fintype.card C) * (m + n) := by
  let eR : Fin (Fintype.card R) ≃o R := Fintype.orderIsoFinOfCardEq R rfl
  let eC : Fin (Fintype.card C) ≃o C := Fintype.orderIsoFinOfCardEq C rfl
  rw [← binaryMatrixSat_congr m n P eR eC]
  obtain ⟨i, j, hij⟩ := hP
  exact binaryMatrixSat_le_linear_fin ⟨eR.symm i, eC.symm j, by simpa using hij⟩ hm hn

private theorem isBigO_const_one_nat_iff {f : ℕ → ℕ} :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ C : ℕ, ∀ᶠ n in atTop, f n ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ isBigO_iff.mpr ⟨(C : ℝ), hC.mono fun n hn ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := isBigO_iff.mp h; refine ⟨Nat.ceil c, hc.mono fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
    exact_mod_cast hn.trans (Nat.le_ceil c)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
    exact_mod_cast hn

private theorem isTheta_nat_iff {f : ℕ → ℕ} :
    (fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
        c₁ * (n : ℝ) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ c₂ * (n : ℝ) := by
  constructor
  · rintro ⟨hfg, hgf⟩
    obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp hfg; obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp hgf
    refine ⟨(max C₁ 1)⁻¹, by positivity, max C₂ 1, by positivity, ?_⟩
    filter_upwards [hC₁, hC₂] with n h1 h2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1 h2
    exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩
  · rintro ⟨c₁, hc₁, c₂, _, h⟩
    refine ⟨isBigO_iff.mpr ⟨c₂, h.mono fun n hn ↦ ?_⟩,
      isBigO_iff.mpr ⟨c₁⁻¹, h.mono fun n hn ↦ ?_⟩⟩
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hn.2
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (le_inv_mul_iff₀ hc₁).mpr hn.1

private theorem fulek_keszegh_fin {k l : ℕ} (P : Matrix (Fin k) (Fin l) Bool) :
    ((fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ((fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ((fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  by_cases hP : ∃ i j, P i j = true
  · let L := max (max k l) 2
    have hL_pos : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right _ 2)
    let CondA : Prop := ∃ m₀ n₀, ∃ A : Matrix (Fin m₀) (Fin n₀) Bool,
      IsBinarySaturated P A ∧ HasConsecutiveZeroRows L A ∧ HasConsecutiveZeroCols L A
    have hsqO : CondA ↔
        (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine ⟨fun ⟨m₀, n₀, A, hSat, hr, hc⟩ ↦ isBigO_const_one_nat_iff.mpr ⟨A.binaryWeight,
        eventually_atTop.mpr ⟨max m₀ n₀, fun n hn ↦
          binaryMatrixSat_le_of_hasConsecutiveZeroRows_Cols le_rfl hSat hr hc
            ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)⟩⟩, fun hO ↦ ?_⟩
      obtain ⟨C, hC⟩ := isBigO_const_one_nat_iff.mp hO
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
      let n₀ := max N₀ (L * C + L)
      obtain ⟨A, hSat, hw⟩ :=
        exists_isBinarySaturated_binaryWeight (binaryMatrixSatSet_nonempty_of_exists_true hP)
          (m := n₀) (n := n₀)
      have hwC : A.binaryWeight ≤ C := hw.trans_le (hN₀ n₀ (le_max_left _ _))
      have hgt : L * A.binaryWeight + L - 1 < n₀ := by
        have := Nat.mul_le_mul_left L hwC; have : L * C + L ≤ n₀ := le_max_right _ _; omega
      exact ⟨n₀, n₀, A, hSat,
        by_contra fun hr ↦ not_le_of_gt hgt (rows_le_of_not_hasConsecutiveZeroRows hr),
        by_contra fun hc ↦ not_le_of_gt hgt (cols_le_of_not_hasConsecutiveZeroCols hc)⟩
    have hbalO : CondA ↔
        (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine ⟨fun ⟨m₀, n₀, A, hSat, hr, hc⟩ ↦ isBigO_const_one_nat_iff.mpr ⟨A.binaryWeight,
        eventually_atTop.mpr ⟨2 * max m₀ n₀, fun n hn ↦
          binaryMatrixSat_le_of_hasConsecutiveZeroRows_Cols le_rfl hSat hr hc
            (by have := le_max_left m₀ n₀; omega) (by have := le_max_right m₀ n₀; omega)⟩⟩,
        fun hO ↦ ?_⟩
      obtain ⟨C, hC⟩ := isBigO_const_one_nat_iff.mp hO
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
      let n₁ := max N₀ (2 * (L * C + L))
      obtain ⟨A, hSat, hw⟩ :=
        exists_isBinarySaturated_binaryWeight (binaryMatrixSatSet_nonempty_of_exists_true hP)
          (m := n₁ / 2) (n := n₁ - n₁ / 2)
      have hwC : A.binaryWeight ≤ C := hw.trans_le (hN₀ n₁ (le_max_left _ _))
      have hmul : L * A.binaryWeight ≤ L * C := Nat.mul_le_mul_left L hwC
      have hn₁ : 2 * (L * C + L) ≤ n₁ := le_max_right _ _
      exact ⟨n₁ / 2, n₁ - n₁ / 2, A, hSat,
        by_contra fun hr ↦ by have := rows_le_of_not_hasConsecutiveZeroRows hr; omega,
        by_contra fun hc ↦ by have := cols_le_of_not_hasConsecutiveZeroCols hc; omega⟩
    by_cases hcond : CondA
    · exact ⟨.inl (hsqO.mp hcond), .inl (hbalO.mp hcond), hsqO.symm.trans hbalO⟩
    · refine ⟨.inr ?_, .inr ?_, hsqO.symm.trans hbalO⟩
      · refine isTheta_nat_iff.mpr ⟨(2 * (L : ℝ))⁻¹, by positivity, 4 * ((k + l : ℕ) : ℝ) + 1,
          by positivity,
          eventually_atTop.mpr ⟨max (2 * k) (max (2 * l) (2 * L)), fun n hn ↦ ⟨?_, ?_⟩⟩⟩
        · obtain ⟨A, hSat, hw⟩ :=
            exists_isBinarySaturated_binaryWeight (binaryMatrixSatSet_nonempty_of_exists_true hP)
              (m := n) (n := n)
          have hmin : n ≤ L * A.binaryWeight + L - 1 := by
            by_cases hr : HasConsecutiveZeroRows L A
            · exact cols_le_of_not_hasConsecutiveZeroCols fun hc ↦ hcond ⟨n, n, A, hSat, hr, hc⟩
            · exact rows_le_of_not_hasConsecutiveZeroRows hr
          have hnL : 2 * L ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
          have hnat : n ≤ 2 * L * squareBinaryMatrixSat n P := by
            rw [squareBinaryMatrixSat_def, ← hw]
            have : n + 2 * L ≤ 2 * (L * A.binaryWeight + L) := by omega
            nlinarith
          rw [inv_mul_le_iff₀ (by positivity)]; exact_mod_cast hnat
        · have hlin := binaryMatrixSat_le_linear_fin hP ((le_max_left _ _).trans hn)
            ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
          have hnat : squareBinaryMatrixSat n P ≤ (4 * (k + l) + 1) * n := by
            rw [squareBinaryMatrixSat_def]; nlinarith
          exact_mod_cast hnat
      · refine isTheta_nat_iff.mpr ⟨(6 * (L : ℝ))⁻¹, by positivity, 2 * ((k + l : ℕ) : ℝ) + 1,
          by positivity,
          eventually_atTop.mpr ⟨max (4 * k + 2) (max (4 * l + 2) (6 * L)), fun n hn ↦ ⟨?_, ?_⟩⟩⟩
        · obtain ⟨A, hSat, hw⟩ :=
            exists_isBinarySaturated_binaryWeight (binaryMatrixSatSet_nonempty_of_exists_true hP)
              (m := n / 2) (n := n - n / 2)
          have hmin : n / 2 ≤ L * A.binaryWeight + L - 1 := by
            by_cases hr : HasConsecutiveZeroRows L A
            · have hc := cols_le_of_not_hasConsecutiveZeroCols fun hc ↦
                hcond ⟨n / 2, n - n / 2, A, hSat, hr, hc⟩
              omega
            · exact rows_le_of_not_hasConsecutiveZeroRows hr
          have hnL : 6 * L ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
          have hnat : n ≤ 6 * L * balancedBinaryMatrixSat n P := by
            rw [balancedBinaryMatrixSat_def, ← hw]
            have : n + 6 * L ≤ 6 * (L * A.binaryWeight + L) := by omega
            nlinarith
          rw [inv_mul_le_iff₀ (by positivity)]; exact_mod_cast hnat
        · have hk_le : 2 * k ≤ n / 2 := by have := (le_max_left _ _).trans hn; omega
          have hl_le : 2 * l ≤ n - n / 2 := by
            have := (le_max_left _ _).trans ((le_max_right _ _).trans hn); omega
          have hlin := binaryMatrixSat_le_linear_fin hP hk_le hl_le
          have hsum : n / 2 + (n - n / 2) = n := by omega
          have hnat : balancedBinaryMatrixSat n P ≤ (2 * (k + l) + 1) * n := by
            rw [balancedBinaryMatrixSat_def]; rw [hsum] at hlin; nlinarith
          exact_mod_cast hnat
  · push Not at hP
    have hfalse : ∀ i j, P i j = false := fun i j ↦ Bool.eq_false_iff.mpr (hP i j)
    have hsq : (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine isBigO_const_one_nat_iff.mpr ⟨0, eventually_atTop.mpr ⟨max k l, fun n hn ↦ ?_⟩⟩
      rw [squareBinaryMatrixSat_def, binaryMatrixSat_eq_zero_of_forall_false hfalse
        ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)]
    have hbal : (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine isBigO_const_one_nat_iff.mpr ⟨0, eventually_atTop.mpr ⟨2 * max k l, fun n hn ↦ ?_⟩⟩
      rw [balancedBinaryMatrixSat_def, binaryMatrixSat_eq_zero_of_forall_false hfalse
        (by have := le_max_left k l; omega) (by have := le_max_right k l; omega)]
    exact ⟨.inl hsq, .inl hbal, ⟨fun _ ↦ hbal, fun _ ↦ hsq⟩⟩

/-- **Fulek–Keszegh square binary matrix saturation dichotomy**: for every Boolean matrix `P` on
finite linearly ordered types `R, C`, `squareBinaryMatrixSat · P` is either `O(1)` or `Θ(n)`. -/
theorem fulek_keszegh_dichotomy {R C : Type*} [Finite R] [LinearOrder R] [Finite C]
    [LinearOrder C] (P : Matrix R C Bool) :
    (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have : Fintype R := Fintype.ofFinite R; have : Fintype C := Fintype.ofFinite C
  let eR : Fin (Fintype.card R) ≃o R := Fintype.orderIsoFinOfCardEq R rfl
  let eC : Fin (Fintype.card C) ≃o C := Fintype.orderIsoFinOfCardEq C rfl
  have hEq : (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =
      fun n : ℕ ↦ (squareBinaryMatrixSat n (P.submatrix eR eC) : ℝ) := by
    funext n; simp [squareBinaryMatrixSat_def, binaryMatrixSat_congr]
  rw [hEq]; exact (fulek_keszegh_fin (P.submatrix eR eC)).1

/-- **Fulek–Keszegh balanced binary matrix saturation dichotomy**: `balancedBinaryMatrixSat · P`
is either `O(1)` or `Θ(n)`. -/
theorem fulek_keszegh_balanced_dichotomy {R C : Type*} [Finite R] [LinearOrder R] [Finite C]
    [LinearOrder C] (P : Matrix R C Bool) :
    (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have : Fintype R := Fintype.ofFinite R; have : Fintype C := Fintype.ofFinite C
  let eR : Fin (Fintype.card R) ≃o R := Fintype.orderIsoFinOfCardEq R rfl
  let eC : Fin (Fintype.card C) ≃o C := Fintype.orderIsoFinOfCardEq C rfl
  have hEq : (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =
      fun n : ℕ ↦ (balancedBinaryMatrixSat n (P.submatrix eR eC) : ℝ) := by
    funext n; simp [balancedBinaryMatrixSat_def, binaryMatrixSat_congr]
  rw [hEq]; exact (fulek_keszegh_fin (P.submatrix eR eC)).2.1

/-- Square and balanced binary matrix saturation numbers share the same `O(1)` regime. -/
theorem isBigO_one_squareBinaryMatrixSat_iff_balanced {R C : Type*} [Finite R] [LinearOrder R]
    [Finite C] [LinearOrder C] (P : Matrix R C Bool) :
    (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have : Fintype R := Fintype.ofFinite R; have : Fintype C := Fintype.ofFinite C
  let eR : Fin (Fintype.card R) ≃o R := Fintype.orderIsoFinOfCardEq R rfl
  let eC : Fin (Fintype.card C) ≃o C := Fintype.orderIsoFinOfCardEq C rfl
  have hsq : (fun n : ℕ ↦ (squareBinaryMatrixSat n P : ℝ)) =
      fun n : ℕ ↦ (squareBinaryMatrixSat n (P.submatrix eR eC) : ℝ) := by
    funext n; simp [squareBinaryMatrixSat_def, binaryMatrixSat_congr]
  have hbal : (fun n : ℕ ↦ (balancedBinaryMatrixSat n P : ℝ)) =
      fun n : ℕ ↦ (balancedBinaryMatrixSat n (P.submatrix eR eC) : ℝ) := by
    funext n; simp [balancedBinaryMatrixSat_def, binaryMatrixSat_congr]
  rw [hsq, hbal]; exact (fulek_keszegh_fin (P.submatrix eR eC)).2.2

/-- Explicit positive-constant form of the Fulek–Keszegh dichotomy when `P` has at least one `true`
entry (guaranteeing `binaryMatrixSatSet n n P` is nonempty for all `n`). -/
theorem fulek_keszegh_dichotomy_of_exists_true {R C : Type*} [Finite R] [LinearOrder R]
    [Finite C] [LinearOrder C] {P : Matrix R C Bool} (hP : ∃ i j, P i j = true) :
    (∃ C₀ : ℕ, ∀ n : ℕ, (binaryMatrixSatSet n n P).Nonempty ∧ squareBinaryMatrixSat n P ≤ C₀) ∨
      (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
        c₁ * (n : ℝ) ≤ (squareBinaryMatrixSat n P : ℝ) ∧
          (squareBinaryMatrixSat n P : ℝ) ≤ c₂ * (n : ℝ)) := by
  rcases fulek_keszegh_dichotomy P with hO | hTheta
  · obtain ⟨C₀, hC₀⟩ := isBigO_const_one_nat_iff.mp hO
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
    refine .inl ⟨max C₀ (N₀ * N₀), fun n ↦ ⟨binaryMatrixSatSet_nonempty_of_exists_true hP, ?_⟩⟩
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (le_max_left _ _)
    · exact (binaryMatrixSat_le_mul n n P).trans
        ((Nat.mul_le_mul (by omega) (by omega)).trans (le_max_right _ _))
  · exact .inr (isTheta_nat_iff.mp hTheta)

end FulekKeszegh

/-! ### 3. Exact binary matrix saturation benchmarks -/

section Benchmarks

/-- The `1 × 1` single-`true` Boolean matrix `[true]`. -/
@[expose]
def singleTrueMatrix : Matrix (Fin 1) (Fin 1) Bool := Matrix.of fun _ _ ↦ true

/-- Definitional expansion of `Matrix.singleTrueMatrix`. -/
theorem singleTrueMatrix_def :
    singleTrueMatrix = Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ true := rfl

@[simp] theorem singleTrueMatrix_apply (i j : Fin 1) : singleTrueMatrix i j = true := rfl

/-- The `1 × 2` horizontal pair Boolean matrix `[true, true]`. -/
@[expose]
def horizontalPairMatrix : Matrix (Fin 1) (Fin 2) Bool := Matrix.of fun _ _ ↦ true

/-- Definitional expansion of `Matrix.horizontalPairMatrix`. -/
theorem horizontalPairMatrix_def :
    horizontalPairMatrix = Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ true := rfl

@[simp] theorem horizontalPairMatrix_apply (i : Fin 1) (j : Fin 2) :
    horizontalPairMatrix i j = true := rfl

/-- `sat₀₁(m, n, [1]) = 0` for all `m, n : ℕ`. -/
@[simp] theorem binaryMatrixSat_singleTrue (m n : ℕ) :
    binaryMatrixSat m n singleTrueMatrix = 0 := by
  have hSat : IsBinarySaturated singleTrueMatrix (⊥ : Matrix (Fin m) (Fin n) Bool) :=
    ⟨binaryMatrixFree_bot ⟨0, 0, rfl⟩, fun r c _ ↦
      ⟨⟨fun _ ↦ r, fun _ ↦ c, fun i₁ i₂ h ↦ (lt_irrefl _ (Subsingleton.elim i₁ i₂ ▸ h)).elim,
        fun j₁ j₂ h ↦ (lt_irrefl _ (Subsingleton.elim j₁ j₂ ▸ h)).elim,
        fun _ _ _ ↦ setTrue_same _ r c⟩⟩⟩
  exact Nat.eq_zero_of_le_zero
    ((binaryMatrixSat_le_of_isBinarySaturated hSat).trans_eq binaryWeight_bot)

/-- Square saturation evaluation `sat₀₁(n, [1]) = 0` for all `n : ℕ`. -/
@[simp] theorem squareBinaryMatrixSat_singleTrue (n : ℕ) :
    squareBinaryMatrixSat n singleTrueMatrix = 0 := binaryMatrixSat_singleTrue n n

/-- Balanced bipartite saturation evaluation `sat_bip(n, [1]) = 0` for all `n : ℕ`. -/
@[simp] theorem balancedBinaryMatrixSat_singleTrue (n : ℕ) :
    balancedBinaryMatrixSat n singleTrueMatrix = 0 := binaryMatrixSat_singleTrue _ _

private theorem hasBinarySubmatrix_horizontalPair_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool} :
    HasBinarySubmatrix horizontalPairMatrix A ↔
      ∃ (r : Fin m) (c₁ c₂ : Fin n), c₁ < c₂ ∧ A r c₁ = true ∧ A r c₂ = true := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f.rowMap 0, f.colMap 0, f.colMap 1, f.strictMono_col (by decide),
      f.map_true rfl, f.map_true rfl⟩, fun ⟨r, c₁, c₂, hlt, hc₁, hc₂⟩ ↦ ?_⟩
  exact ⟨⟨fun _ ↦ r, fun j ↦ if j.1 = 0 then c₁ else c₂,
    fun i₁ i₂ h ↦ (lt_irrefl _ (Subsingleton.elim i₁ i₂ ▸ h)).elim,
    fun j₁ j₂ h ↦ by
      have : j₁.1 = 0 ∧ j₂.1 = 1 := by omega
      simp [this.1, this.2, hlt],
    fun _ j _ ↦ by by_cases hj : j.1 = 0 <;> simp [hj, hc₁, hc₂]⟩⟩

/-- `sat₀₁(m, n, [1, 1]) = m` for all `m : ℕ` and `n ≥ 2`. -/
theorem binaryMatrixSat_horizontalPair (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    binaryMatrixSat m n horizontalPairMatrix = m := by
  let c₀ : Fin n := ⟨0, by omega⟩
  let A₀ : Matrix (Fin m) (Fin n) Bool := Matrix.of fun _ j ↦ decide (j = c₀)
  have hA₀_sat : IsBinarySaturated horizontalPairMatrix A₀ := by
    refine ⟨fun h ↦ ?_, fun r c hrc ↦ hasBinarySubmatrix_horizontalPair_iff.mpr ?_⟩
    · obtain ⟨_, c₁, c₂, hlt, h₁, h₂⟩ := hasBinarySubmatrix_horizontalPair_iff.mp h
      simp only [A₀, Matrix.of_apply, decide_eq_true_eq] at h₁ h₂
      exact absurd (h₁.trans h₂.symm) (ne_of_lt hlt)
    · have hne : c ≠ c₀ := by simpa [A₀] using hrc
      exact ⟨r, c₀, c, Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0),
        setTrue_eq_true_iff.mpr (.inr (by simp [A₀])), setTrue_same _ r c⟩
  have hA₀_wt : A₀.binaryWeight = m := by
    rw [binaryWeight_eq_sum_rows]
    have hrow : ∀ i : Fin m, #(Finset.univ.filter fun j : Fin n ↦ A₀ i j = true) = 1 := fun i ↦ by
      have hEq : (Finset.univ.filter fun j : Fin n ↦ A₀ i j = true) = {c₀} := by
        ext j; simp [A₀]
      rw [hEq, Finset.card_singleton]
    simp [hrow]
  apply le_antisymm ((binaryMatrixSat_le_of_isBinarySaturated hA₀_sat).trans_eq hA₀_wt)
  rw [le_binaryMatrixSat_iff (binaryMatrixSatSet_nonempty_of_exists_true ⟨0, 0, rfl⟩)]
  intro A hSat
  have hrow_ne : ∀ r : Fin m, ∃ c : Fin n, A r c = true := fun r ↦ by
    by_contra hnone; push Not at hnone
    have hz : ∀ c : Fin n, A r c = false := fun c ↦ Bool.eq_false_iff.mpr (hnone c)
    obtain ⟨r', c₁, c₂, hlt, h₁, h₂⟩ :=
      hasBinarySubmatrix_horizontalPair_iff.mp (hSat.2 r c₀ (hz c₀))
    by_cases hr' : r' = r
    · subst hr'
      have hc₁ : c₁ = c₀ :=
        ((setTrue_eq_true_iff.mp h₁).resolve_right
          fun h ↦ Bool.false_ne_true ((hz c₁).symm.trans h)).2
      have hc₂ : c₂ = c₀ :=
        ((setTrue_eq_true_iff.mp h₂).resolve_right
          fun h ↦ Bool.false_ne_true ((hz c₂).symm.trans h)).2
      exact absurd (hc₁.trans hc₂.symm) (ne_of_lt hlt)
    · exact hSat.1 (hasBinarySubmatrix_horizontalPair_iff.mpr ⟨r', c₁, c₂, hlt,
        (setTrue_eq_true_iff.mp h₁).resolve_left fun h ↦ hr' h.1,
        (setTrue_eq_true_iff.mp h₂).resolve_left fun h ↦ hr' h.1⟩)
  calc m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ r : Fin m, #(Finset.univ.filter fun c : Fin n ↦ A r c = true) :=
        Finset.sum_le_sum fun r _ ↦ Finset.card_pos.mpr <|
          let ⟨c, hc⟩ := hrow_ne r; ⟨c, by simp [hc]⟩
    _ = A.binaryWeight := (binaryWeight_eq_sum_rows A).symm

/-- `sat₀₁(n, [1, 1]) = n` for all `n ≥ 2`. -/
theorem squareBinaryMatrixSat_horizontalPair {n : ℕ} (hn : 2 ≤ n) :
    squareBinaryMatrixSat n horizontalPairMatrix = n := binaryMatrixSat_horizontalPair n hn

/-- `sat₀₁(·, [1, 1]) = Θ(n)`. -/
theorem isTheta_squareBinaryMatrixSat_horizontalPair :
    (fun n : ℕ ↦ (squareBinaryMatrixSat n horizontalPairMatrix : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
  isTheta_nat_iff.mpr ⟨1, one_pos, 1, one_pos, eventually_atTop.mpr ⟨2, fun n hn ↦ by
    rw [squareBinaryMatrixSat_horizontalPair hn, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩⟩

/-- `sat_bip(n, [1, 1]) = ⌊n / 2⌋` for all `n ≥ 3`. -/
theorem balancedBinaryMatrixSat_horizontalPair {n : ℕ} (hn : 3 ≤ n) :
    balancedBinaryMatrixSat n horizontalPairMatrix = n / 2 :=
  binaryMatrixSat_horizontalPair (n / 2) (by omega)

/-- `sat_bip(·, [1, 1]) = Θ(n)`. -/
theorem isTheta_balancedBinaryMatrixSat_horizontalPair :
    (fun n : ℕ ↦ (balancedBinaryMatrixSat n horizontalPairMatrix : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine isTheta_nat_iff.mpr ⟨3⁻¹, by positivity, 1, one_pos,
    eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  rw [balancedBinaryMatrixSat_horizontalPair hn, one_mul, inv_mul_le_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast (show n ≤ 3 * (n / 2) by omega),
    by exact_mod_cast Nat.div_le_self n 2⟩

end Benchmarks

end Matrix

namespace SimpleGraph

section OrderedBipartiteDichotomy

/-- **Fulek–Keszegh square ordered bipartite saturation dichotomy**: for any spanning subgraph
`G ≤ orderedBipartiteCompleteGraph k l`, `squareOrderedBipartiteSat · k l G` is `O(1)` or `Θ(n)`. -/
theorem fulek_keszegh_orderedBipartite_dichotomy {k l : ℕ} {G : SimpleGraph (Fin (k + l))}
    (hG : G ≤ orderedBipartiteCompleteGraph k l) :
    (fun n : ℕ ↦ (squareOrderedBipartiteSat n k l G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (squareOrderedBipartiteSat n k l G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hEq : (fun n : ℕ ↦ (squareOrderedBipartiteSat n k l G : ℝ)) =
      fun n : ℕ ↦ (Matrix.squareBinaryMatrixSat n
        ((orderedBipartiteGraphOrderIso k l).symm ⟨G, hG⟩) : ℝ) := by
    funext n
    rw [squareOrderedBipartiteSat_def, Matrix.squareBinaryMatrixSat_def,
      orderedBipartiteSat_eq_binaryMatrixSat hG]
  rw [hEq]; exact Matrix.fulek_keszegh_dichotomy _

/-- **Fulek–Keszegh balanced ordered bipartite saturation dichotomy**: for any spanning subgraph
`G ≤ orderedBipartiteCompleteGraph k l`, `balancedOrderedBipartiteSat · k l G` is `O(1)` or `Θ(n)`.
-/
theorem fulek_keszegh_orderedBipartite_balanced_dichotomy {k l : ℕ}
    {G : SimpleGraph (Fin (k + l))} (hG : G ≤ orderedBipartiteCompleteGraph k l) :
    (fun n : ℕ ↦ (balancedOrderedBipartiteSat n k l G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (balancedOrderedBipartiteSat n k l G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hEq : (fun n : ℕ ↦ (balancedOrderedBipartiteSat n k l G : ℝ)) =
      fun n : ℕ ↦ (Matrix.balancedBinaryMatrixSat n
        ((orderedBipartiteGraphOrderIso k l).symm ⟨G, hG⟩) : ℝ) := by
    funext n
    rw [balancedOrderedBipartiteSat_def, Matrix.balancedBinaryMatrixSat_def,
      orderedBipartiteSat_eq_binaryMatrixSat hG]
  rw [hEq]; exact Matrix.fulek_keszegh_balanced_dichotomy _

/-- Explicit positive-constant form of the ordered bipartite saturation dichotomy for `G ≠ ⊥`. -/
theorem fulek_keszegh_orderedBipartite_dichotomy_of_ne_bot {k l : ℕ}
    {G : SimpleGraph (Fin (k + l))} (hG : G ≤ orderedBipartiteCompleteGraph k l) (hne : G ≠ ⊥) :
    (∃ C₀ : ℕ, ∀ n : ℕ, (orderedBipartiteSatSet n n k l G).Nonempty ∧
        squareOrderedBipartiteSat n k l G ≤ C₀) ∨
      (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
        c₁ * (n : ℝ) ≤ (squareOrderedBipartiteSat n k l G : ℝ) ∧
          (squareOrderedBipartiteSat n k l G : ℝ) ≤ c₂ * (n : ℝ)) := by
  set P := (orderedBipartiteGraphOrderIso k l).symm ⟨G, hG⟩
  have hP : ∃ i j, P i j = true := by
    by_contra hnone; push Not at hnone
    have hPbot : P = ⊥ := by ext i j; exact Bool.eq_false_iff.mpr (hnone i j)
    have hGbot : G = ⊥ := by
      have hval : (orderedBipartiteGraphOrderIso k l P).1 = G :=
        congrArg Subtype.val ((orderedBipartiteGraphOrderIso k l).apply_symm_apply ⟨G, hG⟩)
      rw [← hval, hPbot]; exact orderedBipartiteGraph_bot k l
    exact hne hGbot
  have hSet : ∀ n, orderedBipartiteSatSet n n k l G = Matrix.binaryMatrixSatSet n n P :=
    fun _ ↦ orderedBipartiteSatSet_eq_binaryMatrixSatSet hG
  have hEq : ∀ n, squareOrderedBipartiteSat n k l G = Matrix.squareBinaryMatrixSat n P := fun n ↦ by
    rw [squareOrderedBipartiteSat_def, Matrix.squareBinaryMatrixSat_def,
      orderedBipartiteSat_eq_binaryMatrixSat hG]
  simp_rw [hSet, hEq]
  exact Matrix.fulek_keszegh_dichotomy_of_exists_true hP

end OrderedBipartiteDichotomy

end SimpleGraph
