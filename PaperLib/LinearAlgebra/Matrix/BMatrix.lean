module

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# B-Matrices, Peña's Z-Matrix Decomposition, and Inverse Row-Sum Positivity

This module develops the theory of B-matrices (`Matrix.IsBMatrix`)—finite square matrices whose
row sums are strictly positive and whose off-diagonal entries are strictly bounded above by the
corresponding row means—following Peña (2001) and Christensen (2019):

1. **Definition and elementary properties**: `Matrix.IsBMatrix`, `Matrix.isBMatrix_def`,
   `Matrix.isBMatrix_iff`, row-sum positivity (`Matrix.IsBMatrix.rowSum_pos`), reindexing
   invariance (`Matrix.IsBMatrix.submatrix_equiv`, `Matrix.isBMatrix_submatrix_equiv_iff`),
   diagonal and identity criteria (`Matrix.isBMatrix_diagonal_iff`, `Matrix.isBMatrix_one`),
   and ordered-field characterizations (`Matrix.isBMatrix_iff_div`,
   `Matrix.isBMatrix_iff_rowMean_gt_max`, `Matrix.IsBMatrix.offDiag_lt_rowMean`,
   `Matrix.IsBMatrix.rowMean_le_diag`, `Matrix.IsBMatrix.offDiag_lt_diag`,
   `Matrix.IsBMatrix.diag_pos`).
2. **Peña's Z-matrix decomposition and M-matrix inverse-positivity**: the nonnegative row upper
   bound `Matrix.bMatrixRowBound`, the strictly row diagonally dominant Z-matrix part
   `Matrix.bMatrixZPart`, and inverse-monotonicity / entrywise inverse-positivity for real
   strictly row diagonally dominant Z-matrices with positive diagonal
   (`Matrix.nonneg_of_mulVec_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos`,
   `Matrix.inv_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos`,
   `Matrix.inv_mulVec_ones_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos`,
   `Matrix.transpose_inv_mulVec_ones_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos`).
3. **Main theorems**:
   - Every real B-matrix is a P-matrix (`Matrix.IsBMatrix.isPMatrix`, Peña 2001), hence has
     strictly positive determinant (`Matrix.IsBMatrix.det_pos`), nonzero determinant
     (`Matrix.IsBMatrix.det_ne_zero`), and is invertible (`Matrix.IsBMatrix.isUnit`).
   - Every symmetric real P-matrix is positive definite (`Matrix.IsPMatrix.posDef_of_isSymm`),
     and in particular every symmetric real B-matrix is positive definite
     (`Matrix.IsBMatrix.posDef_of_isSymm`, Peña 2001).
   - If `Aᵀ` is a real B-matrix, then `A⁻¹ *ᵥ 1` is strictly entrywise positive
     (`Matrix.IsBMatrix.inv_mulVec_ones_pos_of_transpose`,
     `Matrix.IsBMatrix.inv_mulVec_ones_nonneg_of_transpose`, Christensen 2019).
4. **Non-inclusion witnesses**: explicit `3 × 3` real matrices showing that B-matrices and
   strictly row diagonally dominant matrices with positive diagonal are mutually incomparable
   (`Matrix.exists_isBMatrix_not_isRowDiagDominant`,
   `Matrix.exists_isStrictlyRowDiagDominant_not_isBMatrix`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Matrix

/-! ### Definition and elementary properties -/

section Definition

variable {ι R : Type*} [Fintype ι] [CommRing R] [PartialOrder R]

/-- A finite square matrix `A : Matrix ι ι R` is a **B-matrix** if every row has strictly
positive sum and every off-diagonal entry satisfies `|ι| * A i j < ∑ k, A i k` (equivalently,
over an ordered field, every off-diagonal entry is strictly less than the row mean). -/
def IsBMatrix (A : Matrix ι ι R) : Prop :=
  ∀ i : ι, 0 < ∑ k : ι, A i k ∧ ∀ j : ι, j ≠ i → (Fintype.card ι : R) * A i j < ∑ k : ι, A i k

/-- Definitional expansion of `Matrix.IsBMatrix`. -/
theorem isBMatrix_def (A : Matrix ι ι R) :
    A.IsBMatrix ↔
      ∀ i : ι, 0 < ∑ k : ι, A i k ∧
        ∀ j : ι, j ≠ i → (Fintype.card ι : R) * A i j < ∑ k : ι, A i k :=
  Iff.rfl

/-- `A.IsBMatrix` holds if and only if every row has positive sum and every off-diagonal entry
times the dimension is strictly less than the row sum. -/
@[simp, grind =]
theorem isBMatrix_iff {A : Matrix ι ι R} :
    A.IsBMatrix ↔
      ∀ i : ι, 0 < ∑ k : ι, A i k ∧
        ∀ j : ι, j ≠ i → (Fintype.card ι : R) * A i j < ∑ k : ι, A i k :=
  Iff.rfl

/-- Every row of a B-matrix has strictly positive sum. -/
theorem IsBMatrix.rowSum_pos {A : Matrix ι ι R} (hA : A.IsBMatrix) (i : ι) :
    0 < ∑ k : ι, A i k :=
  (hA i).1

/-- Every off-diagonal entry of a B-matrix satisfies `|ι| * A i j < ∑ k, A i k`. -/
theorem IsBMatrix.card_mul_offDiag_lt_rowSum {A : Matrix ι ι R} (hA : A.IsBMatrix) {i j : ι}
    (hji : j ≠ i) : (Fintype.card ι : R) * A i j < ∑ k : ι, A i k :=
  (hA i).2 j hji

/-- Simultaneous row and column reindexing along an equivalence preserves `Matrix.IsBMatrix`. -/
theorem IsBMatrix.submatrix_equiv {κ : Type*} [Fintype κ] {A : Matrix ι ι R} (hA : A.IsBMatrix)
    (e : κ ≃ ι) : (A.submatrix e e).IsBMatrix := by
  intro i
  have hsum : (∑ k : κ, A.submatrix e e i k) = ∑ k : ι, A (e i) k :=
    Equiv.sum_comp e (fun k ↦ A (e i) k)
  rw [hsum, Fintype.card_congr e]
  refine ⟨hA.rowSum_pos (e i), fun j hji ↦ ?_⟩
  exact hA.card_mul_offDiag_lt_rowSum (e.injective.ne hji)

/-- Simultaneous row and column reindexing along an equivalence preserves and reflects
`Matrix.IsBMatrix`. -/
theorem isBMatrix_submatrix_equiv_iff {κ : Type*} [Fintype κ] (A : Matrix ι ι R) (e : κ ≃ ι) :
    (A.submatrix e e).IsBMatrix ↔ A.IsBMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix_equiv e⟩
  simpa [submatrix_submatrix] using h.submatrix_equiv e.symm

/-- A diagonal matrix is a B-matrix if and only if all of its diagonal entries are positive. -/
theorem isBMatrix_diagonal_iff [DecidableEq ι] {d : ι → R} :
    (diagonal d).IsBMatrix ↔ ∀ i : ι, 0 < d i := by
  constructor
  · intro h i
    simpa [diagonal_apply] using h.rowSum_pos i
  · intro hd i
    have hsum : (∑ k : ι, diagonal d i k) = d i := by
      simp [diagonal_apply]
    rw [hsum]
    refine ⟨hd i, fun j hji ↦ ?_⟩
    simp [diagonal_apply_ne' d hji, hd i]

/-- The identity matrix over a partially ordered commutative ring with `0 < 1` is a B-matrix. -/
theorem isBMatrix_one [DecidableEq ι] [ZeroLEOneClass R] [NeZero (1 : R)] :
    (1 : Matrix ι ι R).IsBMatrix := by
  rw [← diagonal_one, isBMatrix_diagonal_iff]
  intro _
  exact zero_lt_one

end Definition

/-! ### Ordered-field characterizations and entrywise inequalities -/

section OrderedField

variable {ι R : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem card_cast_pos_of_mem (i : ι) : (0 : R) < Fintype.card ι :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)

/-- Over an ordered field, `A` is a B-matrix if and only if every row has positive sum and every
off-diagonal entry is strictly less than the row mean. -/
theorem isBMatrix_iff_div {A : Matrix ι ι R} :
    A.IsBMatrix ↔
      ∀ i : ι, 0 < ∑ k : ι, A i k ∧
        ∀ j : ι, j ≠ i → A i j < (∑ k : ι, A i k) / Fintype.card ι := by
  rw [isBMatrix_iff]
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  have hcard : (0 : R) < Fintype.card ι := card_cast_pos_of_mem i
  rw [lt_div_iff₀ hcard, mul_comm]

/-- Every row mean of a B-matrix over an ordered field is strictly positive. -/
theorem IsBMatrix.rowMean_pos {A : Matrix ι ι R} (hA : A.IsBMatrix) (i : ι) :
    0 < (∑ k : ι, A i k) / Fintype.card ι :=
  div_pos (hA.rowSum_pos i) (card_cast_pos_of_mem i)

/-- Every off-diagonal entry of a B-matrix over an ordered field is strictly less than the
corresponding row mean. -/
theorem IsBMatrix.offDiag_lt_rowMean {A : Matrix ι ι R} (hA : A.IsBMatrix) {i j : ι}
    (hji : j ≠ i) : A i j < (∑ k : ι, A i k) / Fintype.card ι :=
  ((isBMatrix_iff_div.mp hA) i).2 j hji

/-- Peña's row-mean characterization: over an ordered field, `A` is a B-matrix if and only if
every row mean is strictly greater than `0` and strictly greater than every off-diagonal entry
in that row. -/
theorem isBMatrix_iff_rowMean_gt_max {A : Matrix ι ι R} :
    A.IsBMatrix ↔
      ∀ i : ι, 0 < (∑ k : ι, A i k) / Fintype.card ι ∧
        ∀ j : ι, j ≠ i → A i j < (∑ k : ι, A i k) / Fintype.card ι := by
  rw [isBMatrix_iff_div]
  refine forall_congr' fun i ↦ and_congr_left fun _ ↦ ?_
  have hcard : (0 : R) < Fintype.card ι := card_cast_pos_of_mem i
  exact (div_pos_iff_of_pos_right hcard).symm

/-- Every diagonal entry of a B-matrix over an ordered field is at least the row mean. -/
theorem IsBMatrix.rowMean_le_diag {A : Matrix ι ι R} (hA : A.IsBMatrix) (i : ι) :
    (∑ k : ι, A i k) / Fintype.card ι ≤ A i i := by
  classical
  set m : R := (∑ k : ι, A i k) / Fintype.card ι
  have hcard_pos : (0 : R) < Fintype.card ι := card_cast_pos_of_mem i
  have hcard_ne : (Fintype.card ι : R) ≠ 0 := hcard_pos.ne'
  have hsum : ∑ k : ι, A i k = (Fintype.card ι : R) * m := by
    simp [m, mul_div_cancel₀ _ hcard_ne]
  have hsplit : A i i + ∑ k ∈ Finset.univ.erase i, A i k = ∑ k : ι, A i k :=
    Finset.add_sum_erase Finset.univ (fun k ↦ A i k) (Finset.mem_univ i)
  have hoff : ∑ k ∈ Finset.univ.erase i, A i k ≤ ∑ _k ∈ Finset.univ.erase i, m := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact (hA.offDiag_lt_rowMean (Finset.ne_of_mem_erase hk)).le
  have hcard_erase : ((Finset.univ.erase i).card : R) = (Fintype.card ι : R) - 1 := by
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub h1,
      Nat.cast_one]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hoff
  linarith

/-- Every off-diagonal entry of a B-matrix over an ordered field is strictly less than the
diagonal entry in the same row. -/
theorem IsBMatrix.offDiag_lt_diag {A : Matrix ι ι R} (hA : A.IsBMatrix) {i j : ι}
    (hji : j ≠ i) : A i j < A i i :=
  (hA.offDiag_lt_rowMean hji).trans_le (hA.rowMean_le_diag i)

/-- Every diagonal entry of a B-matrix over an ordered field is strictly positive. -/
theorem IsBMatrix.diag_pos {A : Matrix ι ι R} (hA : A.IsBMatrix) (i : ι) : 0 < A i i :=
  (hA.rowMean_pos i).trans_le (hA.rowMean_le_diag i)

end OrderedField

/-! ### Peña's Z-matrix decomposition -/

section ZDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For row `i` of a real square matrix `A`, the nonnegative upper bound
`rᵢ = max(0, max_{j ≠ i} A i j)` used in Peña's Z-matrix decomposition. -/
noncomputable def bMatrixRowBound (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (Finset.univ.erase i).fold max (0 : ℝ) (fun j ↦ A i j)

/-- Definitional expansion of `Matrix.bMatrixRowBound`. -/
theorem bMatrixRowBound_def (A : Matrix ι ι ℝ) (i : ι) :
    A.bMatrixRowBound i = (Finset.univ.erase i).fold max (0 : ℝ) (fun j ↦ A i j) := by
  rfl

private theorem fold_max_lt_iff {α : Type*} (s : Finset α) (b c : ℝ) (f : α → ℝ) :
    s.fold max b f < c ↔ b < c ∧ ∀ x ∈ s, f x < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha, max_lt_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

/-- `A.bMatrixRowBound i ≤ c` if and only if `0 ≤ c` and every off-diagonal entry in row `i` is
at most `c`. -/
theorem bMatrixRowBound_le_iff (A : Matrix ι ι ℝ) (i : ι) (c : ℝ) :
    A.bMatrixRowBound i ≤ c ↔ 0 ≤ c ∧ ∀ j : ι, j ≠ i → A i j ≤ c := by
  rw [bMatrixRowBound_def, Finset.fold_max_le]
  simp [Finset.mem_erase]

/-- `A.bMatrixRowBound i < c` if and only if `0 < c` and every off-diagonal entry in row `i` is
strictly less than `c`. -/
theorem bMatrixRowBound_lt_iff (A : Matrix ι ι ℝ) (i : ι) (c : ℝ) :
    A.bMatrixRowBound i < c ↔ 0 < c ∧ ∀ j : ι, j ≠ i → A i j < c := by
  rw [bMatrixRowBound_def, fold_max_lt_iff]
  simp [Finset.mem_erase]

/-- Peña's row bound `A.bMatrixRowBound i` is always nonnegative. -/
theorem bMatrixRowBound_nonneg (A : Matrix ι ι ℝ) (i : ι) : 0 ≤ A.bMatrixRowBound i :=
  ((bMatrixRowBound_le_iff A i (A.bMatrixRowBound i)).mp le_rfl).1

/-- Every off-diagonal entry in row `i` is bounded above by `A.bMatrixRowBound i`. -/
theorem le_bMatrixRowBound_of_ne (A : Matrix ι ι ℝ) {i j : ι} (hji : j ≠ i) :
    A i j ≤ A.bMatrixRowBound i :=
  ((bMatrixRowBound_le_iff A i (A.bMatrixRowBound i)).mp le_rfl).2 j hji

/-- For a real B-matrix, Peña's row bound is strictly less than the row mean. -/
theorem bMatrixRowBound_lt_rowMean {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) (i : ι) :
    A.bMatrixRowBound i < (∑ k : ι, A i k) / Fintype.card ι :=
  (bMatrixRowBound_lt_iff A i _).mpr ⟨hA.rowMean_pos i, fun _ hji ↦ hA.offDiag_lt_rowMean hji⟩

/-- Peña's Z-matrix part of a real square matrix `A`, obtained by subtracting
`A.bMatrixRowBound i` from every entry of row `i`. -/
noncomputable def bMatrixZPart (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j - A.bMatrixRowBound i

/-- Definitional expansion of `Matrix.bMatrixZPart`. -/
theorem bMatrixZPart_def (A : Matrix ι ι ℝ) :
    A.bMatrixZPart = Matrix.of fun i j ↦ A i j - A.bMatrixRowBound i := by
  rfl

/-- Entrywise evaluation of `Matrix.bMatrixZPart`. -/
@[simp, grind =]
theorem bMatrixZPart_apply (A : Matrix ι ι ℝ) (i j : ι) :
    A.bMatrixZPart i j = A i j - A.bMatrixRowBound i := by
  rfl

/-- Peña's additive decomposition of `A` into its Z-matrix part and a nonnegative rank-1 matrix
whose `i`-th row is constantly `A.bMatrixRowBound i`. -/
theorem bMatrixZPart_add_rankOne (A : Matrix ι ι ℝ) :
    A = A.bMatrixZPart + Matrix.of fun i _ ↦ A.bMatrixRowBound i := by
  ext i j
  simp [bMatrixZPart_apply]

/-- Every off-diagonal entry of `A.bMatrixZPart` is nonpositive. -/
theorem bMatrixZPart_offDiag_nonpos (A : Matrix ι ι ℝ) {i j : ι} (hji : j ≠ i) :
    A.bMatrixZPart i j ≤ 0 := by
  rw [bMatrixZPart_apply]
  exact sub_nonpos.mpr (le_bMatrixRowBound_of_ne A hji)

private theorem bMatrixZPart_rowSum_pos {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) (i : ι) :
    0 < ∑ j : ι, A.bMatrixZPart i j := by
  have hcard : (0 : ℝ) < Fintype.card ι := card_cast_pos_of_mem i
  have hlt : (Fintype.card ι : ℝ) * A.bMatrixRowBound i < ∑ k : ι, A i k := by
    have := (lt_div_iff₀ hcard).mp (bMatrixRowBound_lt_rowMean hA i)
    linarith
  have hsum :
      ∑ j : ι, A.bMatrixZPart i j =
        (∑ j : ι, A i j) - (Fintype.card ι : ℝ) * A.bMatrixRowBound i := by
    simp [bMatrixZPart_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Every diagonal entry of `A.bMatrixZPart` is strictly positive when `A` is a real B-matrix. -/
theorem bMatrixZPart_diag_pos {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) (i : ι) :
    0 < A.bMatrixZPart i i := by
  have hrow : 0 < ∑ j : ι, A.bMatrixZPart i j := bMatrixZPart_rowSum_pos hA i
  have hsplit :
      A.bMatrixZPart i i + ∑ j ∈ Finset.univ.erase i, A.bMatrixZPart i j =
        ∑ j : ι, A.bMatrixZPart i j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ A.bMatrixZPart i j) (Finset.mem_univ i)
  have hoff : ∑ j ∈ Finset.univ.erase i, A.bMatrixZPart i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ bMatrixZPart_offDiag_nonpos A (Finset.ne_of_mem_erase hj)
  linarith

/-- When `A` is a real B-matrix, `A.bMatrixZPart` is strictly row diagonally dominant. -/
theorem bMatrixZPart_isStrictlyRowDiagDominant {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) :
    A.bMatrixZPart.IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff]
  intro i
  have hdiag : 0 < A.bMatrixZPart i i := bMatrixZPart_diag_pos hA i
  have hrow : 0 < ∑ j : ι, A.bMatrixZPart i j := bMatrixZPart_rowSum_pos hA i
  have hsplit :
      A.bMatrixZPart i i + ∑ j ∈ Finset.univ.erase i, A.bMatrixZPart i j =
        ∑ j : ι, A.bMatrixZPart i j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ A.bMatrixZPart i j) (Finset.mem_univ i)
  have hoff :
      A.bMatrixZPart.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, A.bMatrixZPart i j := by
    rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (bMatrixZPart_offDiag_nonpos A (Finset.ne_of_mem_erase hj))]
  rw [hoff, Real.norm_eq_abs, abs_of_pos hdiag]
  linarith

end ZDecomposition

/-! ### Inverse-positivity of strictly row diagonally dominant Z-matrices -/

section MMatrixInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rowSum_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos {B : Matrix ι ι ℝ}
    (hdom : B.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < B i i)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (i : ι) : 0 < ∑ j : ι, B i j := by
  have hlt : B.offDiagRowSum i < ‖B i i‖ := (isStrictlyRowDiagDominant_iff.mp hdom) i
  have hsum_off : B.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, B i j := by
    rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)]
  have hsplit : B i i + ∑ j ∈ Finset.univ.erase i, B i j = ∑ j : ι, B i j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ i)
  rw [hsum_off, Real.norm_eq_abs, abs_of_pos (hdiag i)] at hlt
  linarith

/-- Inverse-monotonicity of strictly row diagonally dominant real Z-matrices with positive
diagonal: if `B *ᵥ x` is entrywise nonnegative, then `x` is entrywise nonnegative. -/
theorem nonneg_of_mulVec_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos {B : Matrix ι ι ℝ}
    (hdom : B.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < B i i)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) {x : ι → ℝ} (hx : ∀ i, 0 ≤ (B *ᵥ x) i) (i : ι) :
    0 ≤ x i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hx0 : x i₀ < 0 := lt_of_le_of_lt (hmin i (Finset.mem_univ i)) hneg
  have hrow_pos : 0 < ∑ j : ι, B i₀ j :=
    rowSum_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos hdom hdiag hoff i₀
  have hmul : (B *ᵥ x) i₀ ≤ (∑ j : ι, B i₀ j) * x i₀ := by
    rw [mulVec, dotProduct, Finset.sum_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    refine add_le_add_right (Finset.sum_le_sum fun j hj ↦ ?_) _
    have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact mul_le_mul_of_nonpos_left (hmin j (Finset.mem_univ j)) (hoff i₀ j hne)
  have hlt0 : (∑ j : ι, B i₀ j) * x i₀ < 0 := mul_neg_of_pos_of_neg hrow_pos hx0
  linarith [hx i₀]

/-- Every strictly row diagonally dominant real Z-matrix with positive diagonal has entrywise
nonnegative inverse. -/
theorem inv_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos {B : Matrix ι ι ℝ}
    (hdom : B.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < B i i)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (i j : ι) : 0 ≤ B⁻¹ i j := by
  have hunit : IsUnit B.det := hdom.det_ne_zero.isUnit
  have hmul : B *ᵥ (B⁻¹ *ᵥ Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    rw [mulVec_mulVec, mul_nonsing_inv B hunit, one_mulVec]
  have hnonneg : ∀ k, 0 ≤ (B *ᵥ (B⁻¹ *ᵥ Pi.single j (1 : ℝ))) k := by
    intro k
    rw [hmul]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  have hi := nonneg_of_mulVec_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos
    hdom hdiag hoff hnonneg i
  simpa [mulVec_single] using hi

/-- Every strictly row diagonally dominant real Z-matrix with positive diagonal satisfies
`0 < (B⁻¹ *ᵥ 1) i` for every index `i`. -/
theorem inv_mulVec_ones_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos {B : Matrix ι ι ℝ}
    (hdom : B.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < B i i)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (i : ι) :
    0 < (B⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i := by
  set y : ι → ℝ := B⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hunit : IsUnit B.det := hdom.det_ne_zero.isUnit
  have hBy : B *ᵥ y = fun _ ↦ (1 : ℝ) := by
    rw [mulVec_mulVec, mul_nonsing_inv B hunit, one_mulVec]
  have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦
    nonneg_of_mulVec_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos
      hdom hdiag hoff (by intro m; rw [hBy]; norm_num) k
  have h1 : (B *ᵥ y) i = 1 := congr_fun hBy i
  have hsplit :
      B i i * y i + ∑ j ∈ Finset.univ.erase i, B i j * y j = (B *ᵥ y) i := by
    rw [mulVec, dotProduct]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ B i j * y j) (Finset.mem_univ i)
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, B i j * y j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg (hoff i j (Finset.ne_of_mem_erase hj).symm) (hy_nonneg j)
  have hprod : 0 < B i i * y i := by linarith
  exact pos_of_mul_pos_right hprod (hdiag i).le

/-- The transpose of a strictly row diagonally dominant real Z-matrix with positive diagonal also
satisfies `0 < ((Bᵀ)⁻¹ *ᵥ 1) i` for every index `i`. -/
theorem transpose_inv_mulVec_ones_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos
    {B : Matrix ι ι ℝ} (hdom : B.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < B i i)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (i : ι) :
    0 < ((Bᵀ)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i := by
  set y : ι → ℝ := (Bᵀ)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hunit : IsUnit Bᵀ.det := by
    rw [det_transpose]
    exact hdom.det_ne_zero.isUnit
  have hBty : Bᵀ *ᵥ y = fun _ ↦ (1 : ℝ) := by
    rw [mulVec_mulVec, mul_nonsing_inv Bᵀ hunit, one_mulVec]
  have hy_nonneg : ∀ k, 0 ≤ y k := by
    intro k
    change 0 ≤ ((Bᵀ)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) k
    rw [mulVec, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [mul_one, ← transpose_nonsing_inv]
    exact inv_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos hdom hdiag hoff j k
  have h1 : (Bᵀ *ᵥ y) i = 1 := congr_fun hBty i
  have hsplit :
      B i i * y i + ∑ j ∈ Finset.univ.erase i, Bᵀ i j * y j = (Bᵀ *ᵥ y) i := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ Bᵀ i j * y j)
      (Finset.mem_univ i)]
    rfl
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, Bᵀ i j * y j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg (hoff j i (Finset.ne_of_mem_erase hj)) (hy_nonneg j)
  have hprod : 0 < B i i * y i := by linarith
  exact pos_of_mul_pos_right hprod (hdiag i).le

end MMatrixInverse

/-! ### Main theorems: P-matrix inclusion and inverse row-sum positivity -/

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem submatrix_bMatrixZPart_isStrictlyRowDiagDominant {A : Matrix ι ι ℝ}
    (hA : A.IsBMatrix) (s : Finset ι) :
    (A.bMatrixZPart.submatrix (Subtype.val : s → ι) Subtype.val).IsStrictlyRowDiagDominant := by
  have hdom := bMatrixZPart_isStrictlyRowDiagDominant hA
  rw [isStrictlyRowDiagDominant_iff] at hdom ⊢
  intro i
  have hle :
      (A.bMatrixZPart.submatrix (Subtype.val : s → ι) Subtype.val).offDiagRowSum i ≤
        A.bMatrixZPart.offDiagRowSum i.1 := by
    rw [offDiagRowSum_def, offDiagRowSum_def]
    have hmap :
        ∑ j ∈ Finset.univ.erase i, ‖A.bMatrixZPart i.1 j.1‖ =
          ∑ k ∈ (Finset.univ.erase i).map ⟨Subtype.val, Subtype.val_injective⟩,
            ‖A.bMatrixZPart i.1 k‖ := by
      rw [Finset.sum_map]
      rfl
    rw [show (∑ j ∈ Finset.univ.erase i,
        ‖(A.bMatrixZPart.submatrix (Subtype.val : s → ι) Subtype.val) i j‖) =
        ∑ j ∈ Finset.univ.erase i, ‖A.bMatrixZPart i.1 j.1‖ from rfl, hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hj (Subtype.ext h), Finset.mem_univ _⟩
  exact lt_of_le_of_lt hle (hdom i.1)

/-- **Peña's Theorem**: every real B-matrix is a P-matrix. -/
theorem IsBMatrix.isPMatrix {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) : A.IsPMatrix := by
  rw [isPMatrix_iff]
  intro s hs
  rw [principalMinor_def]
  let B_s : Matrix s s ℝ := A.bMatrixZPart.submatrix Subtype.val Subtype.val
  let r_s : s → ℝ := fun i ↦ A.bMatrixRowBound i.1
  let R_s : Matrix s s ℝ := Matrix.of fun i _ ↦ r_s i
  let M : ℝ → Matrix s s ℝ := fun t ↦ B_s + t • R_s
  have hB_dom : B_s.IsStrictlyRowDiagDominant :=
    submatrix_bMatrixZPart_isStrictlyRowDiagDominant hA s
  have hB_diag : ∀ i : s, 0 < B_s i i := fun i ↦ bMatrixZPart_diag_pos hA i.1
  have hB_off : ∀ i j : s, i ≠ j → B_s i j ≤ 0 := fun i j hij ↦
    bMatrixZPart_offDiag_nonpos A (fun h ↦ hij (Subtype.ext h.symm))
  have hB_det_pos : 0 < (M 0).det := by
    have hM0 : M 0 = B_s := by simp [M]
    rw [hM0]
    exact (isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hB_dom hB_diag).det_pos
  have hM1 : M 1 = A.submatrix Subtype.val Subtype.val := by
    ext i j
    simp [M, B_s, R_s, r_s, bMatrixZPart_apply]
  have hdet_ne : ∀ t : ℝ, 0 ≤ t → (M t).det ≠ 0 := by
    intro t ht hdet0
    obtain ⟨x, hx_ne, hx0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
    set S : ℝ := ∑ j : s, x j
    have hBx : ∀ i : s, (B_s *ᵥ x) i = -(t * S) * r_s i := by
      intro i
      have hi : ((B_s + t • R_s) *ᵥ x) i = 0 := congr_fun hx0 i
      have hRx : (R_s *ᵥ x) i = r_s i * S := by
        simp [R_s, mulVec, dotProduct, S, Finset.mul_sum]
      rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRx] at hi
      linarith
    rcases lt_trichotomy S 0 with hS_neg | hS_zero | hS_pos
    · have hnonneg : ∀ i : s, 0 ≤ (B_s *ᵥ x) i := by
        intro i
        rw [hBx i]
        exact mul_nonneg (by nlinarith) (bMatrixRowBound_nonneg A i.1)
      have hx_nonneg : ∀ i : s, 0 ≤ x i :=
        nonneg_of_mulVec_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos
          hB_dom hB_diag hB_off hnonneg
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hx_nonneg j
      linarith
    · have hBx0 : B_s *ᵥ x = 0 := by
        ext i
        rw [hBx i, hS_zero]
        simp
      have hx_zero : x = 0 := hB_dom.mulVec_injective (by simpa using hBx0)
      exact hx_ne hx_zero
    · have hnonneg : ∀ i : s, 0 ≤ (B_s *ᵥ (-x)) i := by
        intro i
        rw [mulVec_neg, Pi.neg_apply, hBx i]
        have : -(-(t * S) * r_s i) = (t * S) * r_s i := by ring
        rw [this]
        exact mul_nonneg (mul_nonneg ht hS_pos.le) (bMatrixRowBound_nonneg A i.1)
      have hnx_nonneg : ∀ i : s, 0 ≤ (-x) i :=
        nonneg_of_mulVec_nonneg_of_isStrictlyRowDiagDominant_of_offDiag_nonpos
          hB_dom hB_diag hB_off hnonneg
      have hS_nonpos : S ≤ 0 := by
        refine Finset.sum_nonpos fun j _ ↦ ?_
        have := hnx_nonneg j
        simp only [Pi.neg_apply] at this
        linarith
      linarith
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  rw [← hM1]
  by_contra hle
  push Not at hle
  have hlt : (M 1).det < 0 := lt_of_le_of_ne hle (hdet_ne 1 zero_le_one)
  have hmem : (0 : ℝ) ∈ Set.Icc (M 1).det (M 0).det := ⟨hlt.le, hB_det_pos.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
  exact hdet_ne t ht.1 hft

/-- Every real B-matrix has strictly positive determinant. -/
theorem IsBMatrix.det_pos {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) : 0 < A.det :=
  hA.isPMatrix.det_pos

/-- Every real B-matrix has nonzero determinant. -/
theorem IsBMatrix.det_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) : A.det ≠ 0 :=
  hA.isPMatrix.det_ne_zero

/-- Every real B-matrix is invertible. -/
theorem IsBMatrix.isUnit {A : Matrix ι ι ℝ} (hA : A.IsBMatrix) : IsUnit A :=
  hA.isPMatrix.isUnit

/-- **Christensen's Lemma**: if `Aᵀ` is a real B-matrix, then every entry of `A⁻¹ *ᵥ 1` is
strictly positive. -/
theorem IsBMatrix.inv_mulVec_ones_pos_of_transpose {A : Matrix ι ι ℝ} (hA : Aᵀ.IsBMatrix)
    (i : ι) : 0 < (A⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i := by
  set B : Matrix ι ι ℝ := Aᵀ.bMatrixZPart
  set r : ι → ℝ := Aᵀ.bMatrixRowBound
  set x : ι → ℝ := A⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hB_dom : B.IsStrictlyRowDiagDominant := bMatrixZPart_isStrictlyRowDiagDominant hA
  have hB_diag : ∀ k, 0 < B k k := bMatrixZPart_diag_pos hA
  have hB_off : ∀ p q, p ≠ q → B p q ≤ 0 := fun p q hpq ↦
    bMatrixZPart_offDiag_nonpos Aᵀ hpq.symm
  have hA_unit : IsUnit A.det := by
    rw [← det_transpose]
    exact hA.det_ne_zero.isUnit
  have hAx : A *ᵥ x = fun _ ↦ (1 : ℝ) := by
    rw [mulVec_mulVec, mul_nonsing_inv A hA_unit, one_mulVec]
  have hA_eq : ∀ p q : ι, A p q = Bᵀ p q + r q := by
    intro p q
    simp [B, r, bMatrixZPart_apply]
  set c : ℝ := 1 - ∑ j : ι, r j * x j
  have hBtx : Bᵀ *ᵥ x = c • fun _ ↦ (1 : ℝ) := by
    ext p
    have hp : (A *ᵥ x) p = 1 := congr_fun hAx p
    have hsum : (A *ᵥ x) p = (Bᵀ *ᵥ x) p + ∑ j : ι, r j * x j := by
      simp only [mulVec, dotProduct, hA_eq, add_mul, Finset.sum_add_distrib]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, c]
    linarith
  set y : ι → ℝ := (Bᵀ)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hBt_unit : IsUnit Bᵀ.det := by
    rw [det_transpose]
    exact hB_dom.det_ne_zero.isUnit
  have hx_eq : x = c • y := by
    calc
      x = 1 *ᵥ x := (one_mulVec x).symm
      _ = ((Bᵀ)⁻¹ * Bᵀ) *ᵥ x := by rw [nonsing_inv_mul Bᵀ hBt_unit]
      _ = (Bᵀ)⁻¹ *ᵥ (Bᵀ *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = (Bᵀ)⁻¹ *ᵥ (c • fun _ ↦ (1 : ℝ)) := by rw [hBtx]
      _ = c • y := mulVec_smul _ _ _
  have hy_pos : ∀ j : ι, 0 < y j :=
    transpose_inv_mulVec_ones_pos_of_isStrictlyRowDiagDominant_of_offDiag_nonpos
      hB_dom hB_diag hB_off
  have hsum_nonneg : 0 ≤ ∑ j : ι, r j * y j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (bMatrixRowBound_nonneg Aᵀ j) (hy_pos j).le
  have hc_eq : c * (1 + ∑ j : ι, r j * y j) = 1 := by
    have hrx : ∑ j : ι, r j * x j = c * ∑ j : ι, r j * y j := by
      rw [hx_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    linarith [show c = 1 - ∑ j : ι, r j * x j from rfl]
  have hc_pos : 0 < c := by
    have hden : 0 < 1 + ∑ j : ι, r j * y j := by linarith
    have hprod : 0 < c * (1 + ∑ j : ι, r j * y j) := by linarith
    exact pos_of_mul_pos_left hprod hden.le
  change 0 < x i
  rw [hx_eq, Pi.smul_apply, smul_eq_mul]
  exact mul_pos hc_pos (hy_pos i)

/-- If `Aᵀ` is a real B-matrix, then every entry of `A⁻¹ *ᵥ 1` is nonnegative. -/
theorem IsBMatrix.inv_mulVec_ones_nonneg_of_transpose {A : Matrix ι ι ℝ} (hA : Aᵀ.IsBMatrix)
    (i : ι) : 0 ≤ (A⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i :=
  (hA.inv_mulVec_ones_pos_of_transpose i).le

end MainTheorems

/-! ### Symmetric P-matrices and B-matrices are positive definite -/

section SymmetricPosDef

/-- Every symmetric real P-matrix on a finite index type is positive definite. -/
theorem IsPMatrix.posDef_of_isSymm {ι : Type*} [Finite ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hP : A.IsPMatrix) (hS : A.IsSymm) : A.PosDef := by
  have := Fintype.ofFinite ι
  have hH : A.IsHermitian := by
    ext i j
    simpa [conjTranspose_apply] using congr_fun (congr_fun hS i) j
  rw [hH.posDef_iff_eigenvalues_pos]
  intro k
  let v : ι → ℝ := hH.eigenvectorBasis k
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : hH.eigenvectorBasis k = 0 := by
      ext i
      exact congr_fun hv0 i
    exact hH.eigenvectorBasis.orthonormal.ne_zero k h0
  obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hv_ne
  have heig : A *ᵥ v = (hH.eigenvalues k) • v := hH.mulVec_eigenvectorBasis k
  rw [heig, Pi.smul_apply, smul_eq_mul] at hi
  have hsq : 0 < hH.eigenvalues k * (v i) ^ 2 := by linarith
  exact pos_of_mul_pos_left hsq (sq_nonneg (v i))

/-- **Peña's Corollary**: every symmetric real B-matrix is positive definite. -/
theorem IsBMatrix.posDef_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsBMatrix)
    (hS : A.IsSymm) : A.PosDef := by
  classical
  exact hA.isPMatrix.posDef_of_isSymm hS

end SymmetricPosDef

/-! ### Non-inclusion witnesses -/

section Witnesses

/-- There exists a `3 × 3` real B-matrix that is not even weakly row diagonally dominant. -/
theorem exists_isBMatrix_not_isRowDiagDominant :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsBMatrix ∧ ¬ A.IsRowDiagDominant := by
  refine ⟨Matrix.of ![![10, 8, 8], ![8, 10, 8], ![8, 8, 10]], ?_, ?_⟩
  · rw [isBMatrix_iff]
    intro i
    fin_cases i <;>
      refine ⟨by norm_num [Fin.sum_univ_three], fun j hji ↦ ?_⟩ <;>
      fin_cases j <;>
      simp_all [Fin.sum_univ_three] <;>
      norm_num
  · rw [isRowDiagDominant_iff]
    push Not
    refine ⟨0, ?_⟩
    rw [offDiagRowSum_def]
    norm_num [Fin.sum_univ_three, Finset.sum_erase_eq_sub]

/-- There exists a `3 × 3` strictly row diagonally dominant real matrix with positive diagonal
entries that is not a B-matrix. -/
theorem exists_isStrictlyRowDiagDominant_not_isBMatrix :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsStrictlyRowDiagDominant ∧ (∀ i, 0 < A i i) ∧ ¬ A.IsBMatrix := by
  refine ⟨Matrix.of ![![5, 1, 1], ![1, 5, 3], ![1, 3, 5]], ?_, ?_, ?_⟩
  · rw [isStrictlyRowDiagDominant_iff]
    intro i
    rw [offDiagRowSum_def]
    fin_cases i <;> norm_num [Fin.sum_univ_three, Finset.sum_erase_eq_sub]
  · intro i
    fin_cases i <;> norm_num
  · rw [isBMatrix_iff]
    push Not
    refine ⟨1, fun _ ↦ ⟨2, by decide, ?_⟩⟩
    norm_num [Fin.sum_univ_three]

end Witnesses

end Matrix
