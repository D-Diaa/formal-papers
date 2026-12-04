module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Finset.Max
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Interpolative Decomposition and Skeleton Submatrix Transfer

This module develops deterministic and norm-bounded **Interpolative Decomposition (ID)** theory on
canonical `Matrix` types inside `namespace Matrix`, building directly on
`PaperLib.LinearAlgebra.Matrix.SubmatrixCramer` and
`PaperLib.LinearAlgebra.Matrix.CrossApproximation`:

1. **Exact row- and column-interpolative decompositions (`Matrix.rowInterpFactor`,
   `Matrix.colInterpFactor`, `Matrix.IsRowID`, `Matrix.IsColID`)**:
   - Construction of the exact row-interpolation matrix
     `rowInterpFactor A S T = A.submatrix id T * (A.submatrix S T)⁻¹` and its column dual
     `colInterpFactor A S T = (A.submatrix S T)⁻¹ * A.submatrix S id`.
   - `IsRowID A S U := U.submatrix S id = 1 ∧ U * A.submatrix S id = A` and its dual `IsColID`,
     Cramer entry evaluation, transpose duality, exactness from any nonsingular `A.rank × A.rank`
     minor, and rank/skeleton-cardinality bounds (`A.rank ≤ Fintype.card r`,
     `(A.submatrix S id).rank = A.rank`).
2. **Maximum-volume bounded-entry row-ID existence (`Matrix.exists_rowID_abs_le_one`)**:
   - Over any strictly linearly ordered field `K`, every finite matrix `A : Matrix m n K` admits a
     row skeleton `S : Fin A.rank ↪ m` and interpolation matrix `U : Matrix m (Fin A.rank) K`
     satisfying `IsRowID A S U` and uniform entry bound `∀ i k, |U i k| ≤ 1`.
3. **Approximate row-ID (`Matrix.IsApproxRowID`) and column-submatrix transfer**:
   - Approximate row-ID predicate combining skeleton identity `U.submatrix S id = 1`, entry bound
     `∀ i k, ‖U i k‖ ≤ C`, and Frobenius approximation bound `‖A - U * A.submatrix S id‖_F ≤ ε`.
   - Exact algebraic residual splitting for transferring a row-ID on a reduced column submatrix
     `M.submatrix id J` to the full matrix `M`, yielding both the Frobenius-norm transfer
     inequality and exact column-span recovery when `(M.submatrix id J).rank = M.rank`.
4. **Nontrivial `[Nontrivial]` witnesses over strictly linearly ordered fields and `ℝ`**:
   - Positive `3 × 2` rank-`2` maxvol witness achieving `IsRowID` with `|U i k| ≤ 1`, paired with
     sharpness witnesses showing that a non-maxvol basis violates `|U i k| ≤ 1` and a rank-`1`
     row skeleton cannot recover a rank-`2` matrix.

## Main declarations

- `Matrix.rowInterpFactor`, `Matrix.colInterpFactor`, `Matrix.IsRowID`, `Matrix.IsColID`.
- `Matrix.isRowID_rowInterpFactor`, `Matrix.isColID_colInterpFactor`,
  `Matrix.isRowID_transpose_iff`, `Matrix.IsRowID.rank_le_card`,
  `Matrix.IsRowID.rank_submatrix_eq`.
- `Matrix.exists_rowID_abs_le_one`: unconditional maxvol bounded-entry row-ID existence.
- `Matrix.IsApproxRowID`, `Matrix.sub_mul_submatrix_eq_add`,
  `Matrix.frobenius_norm_sub_mul_submatrix_le`, `Matrix.IsRowID.of_rank_submatrix_col_eq`.
- `Matrix.exists_rowID_abs_le_one_fin_three_two`,
  `Matrix.exists_nonMaxvol_rowID_abs_gt_one_fin_three_two`,
  `Matrix.exists_rank_deficient_not_isRowID_fin_two`.
-/

public section

namespace Matrix

open scoped Matrix.Norms.Frobenius

/-! ### 1. Exact row and column interpolative decompositions -/

section ExactID

variable {m n r K : Type*}

/-- Left row-interpolation matrix `A[:, T] * A[S, T]⁻¹` associated with row selector `S` and
column selector `T`. -/
noncomputable def rowInterpFactor [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) : Matrix m r K :=
  A.submatrix id T * (A.submatrix S T)⁻¹

/-- Definitional expansion of `Matrix.rowInterpFactor`. -/
theorem rowInterpFactor_def [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    rowInterpFactor A S T = A.submatrix id T * (A.submatrix S T)⁻¹ := by
  rw [rowInterpFactor]

/-- The row-interpolation factor of the zero matrix vanishes. -/
@[simp, grind =]
theorem rowInterpFactor_zero_left [CommRing K] [Fintype r] [DecidableEq r]
    (S : r → m) (T : r → n) : rowInterpFactor (0 : Matrix m n K) S T = 0 := by
  simp [rowInterpFactor_def]

/-- Right column-interpolation matrix `A[S, T]⁻¹ * A[S, :]` associated with row selector `S` and
column selector `T`. -/
noncomputable def colInterpFactor [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) : Matrix r n K :=
  (A.submatrix S T)⁻¹ * A.submatrix S id

/-- Definitional expansion of `Matrix.colInterpFactor`. -/
theorem colInterpFactor_def [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    colInterpFactor A S T = (A.submatrix S T)⁻¹ * A.submatrix S id := by
  rw [colInterpFactor]

/-- The column-interpolation factor of the zero matrix vanishes. -/
@[simp, grind =]
theorem colInterpFactor_zero_left [CommRing K] [Fintype r] [DecidableEq r]
    (S : r → m) (T : r → n) : colInterpFactor (0 : Matrix m n K) S T = 0 := by
  simp [colInterpFactor_def]

/-- Transpose duality between `rowInterpFactor` and `colInterpFactor`. -/
theorem rowInterpFactor_transpose [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    (rowInterpFactor A S T)ᵀ = colInterpFactor Aᵀ T S := by
  rw [rowInterpFactor_def, colInterpFactor_def, transpose_mul, transpose_nonsing_inv]
  rfl

/-- Transpose duality from `colInterpFactor` to `rowInterpFactor`. -/
theorem colInterpFactor_transpose [CommRing K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (T : r → n) :
    (colInterpFactor A S T)ᵀ = rowInterpFactor Aᵀ T S := by
  rw [colInterpFactor_def, rowInterpFactor_def, transpose_mul, transpose_nonsing_inv]
  rfl

/-- Cramer's row-swap determinant formula for the entries of `rowInterpFactor`. -/
theorem rowInterpFactor_apply [Field K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (i : m) (k : r) :
    rowInterpFactor A S T i k =
      (A.submatrix (Function.update S k i) T).det / (A.submatrix S T).det := by
  rw [rowInterpFactor_def]
  exact submatrix_mul_inv_apply hdet i k

/-- On the selected rows `S`, `rowInterpFactor A S T` restricts to the identity matrix whenever
`A.submatrix S T` is nonsingular. -/
@[simp]
theorem submatrix_rowInterpFactor_self [CommRing K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n} (hdet : IsUnit (A.submatrix S T).det) :
    (rowInterpFactor A S T).submatrix S id = 1 := by
  rw [rowInterpFactor_def]
  have hmul : (A.submatrix id T * (A.submatrix S T)⁻¹).submatrix S id =
      A.submatrix S T * (A.submatrix S T)⁻¹ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, (A.submatrix S T).mul_nonsing_inv hdet]

/-- On the selected columns `T`, `colInterpFactor A S T` restricts to the identity matrix whenever
`A.submatrix S T` is nonsingular. -/
@[simp]
theorem submatrix_colInterpFactor_self [CommRing K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n} (hdet : IsUnit (A.submatrix S T).det) :
    (colInterpFactor A S T).submatrix id T = 1 := by
  rw [colInterpFactor_def]
  have hmul : ((A.submatrix S T)⁻¹ * A.submatrix S id).submatrix id T =
      (A.submatrix S T)⁻¹ * A.submatrix S T := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, (A.submatrix S T).nonsing_inv_mul hdet]

/-- Exact **row interpolative decomposition** predicate: `U.submatrix S id = 1` and
`U * A.submatrix S id = A`. -/
def IsRowID [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (U : Matrix m r K) : Prop :=
  U.submatrix S id = 1 ∧ U * A.submatrix S id = A

/-- Definitional unfolding of `Matrix.IsRowID`. -/
theorem isRowID_def [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (S : r → m) (U : Matrix m r K) :
    A.IsRowID S U ↔ U.submatrix S id = 1 ∧ U * A.submatrix S id = A := Iff.rfl

/-- Simplification characterization of `Matrix.IsRowID`. -/
@[simp, grind =]
theorem isRowID_iff [Semiring K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K} :
    A.IsRowID S U ↔ U.submatrix S id = 1 ∧ U * A.submatrix S id = A := Iff.rfl

/-- Exact **column interpolative decomposition** predicate: `V.submatrix id T = 1` and
`A.submatrix id T * V = A`. -/
def IsColID [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (T : r → n) (V : Matrix r n K) : Prop :=
  V.submatrix id T = 1 ∧ A.submatrix id T * V = A

/-- Definitional unfolding of `Matrix.IsColID`. -/
theorem isColID_def [Semiring K] [Fintype r] [DecidableEq r]
    (A : Matrix m n K) (T : r → n) (V : Matrix r n K) :
    A.IsColID T V ↔ V.submatrix id T = 1 ∧ A.submatrix id T * V = A := Iff.rfl

/-- Simplification characterization of `Matrix.IsColID`. -/
@[simp, grind =]
theorem isColID_iff [Semiring K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {T : r → n} {V : Matrix r n K} :
    A.IsColID T V ↔ V.submatrix id T = 1 ∧ A.submatrix id T * V = A := Iff.rfl

/-- Transpose duality between row-ID and column-ID over a commutative semiring. -/
theorem isRowID_transpose_iff [CommSemiring K] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K} :
    A.IsRowID S U ↔ Aᵀ.IsColID S Uᵀ := by
  rw [isRowID_iff, isColID_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have ht := congrArg Matrix.transpose h1
      simpa only [← transpose_submatrix, transpose_one] using ht
    · have ht := congrArg Matrix.transpose h2
      simpa only [transpose_mul, ← transpose_submatrix] using ht
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have ht := congrArg Matrix.transpose h1
      simpa only [← transpose_submatrix, transpose_transpose, transpose_one] using ht
    · have ht := congrArg Matrix.transpose h2
      simpa only [transpose_mul, ← transpose_submatrix, transpose_transpose] using ht

/-- Every `IsRowID` bounds the matrix rank by the skeleton size `Fintype.card r`. -/
theorem IsRowID.rank_le_card [CommRing K] [StrongRankCondition K] [Fintype n] [Fintype r]
    [DecidableEq r] {A : Matrix m n K} {S : r → m} {U : Matrix m r K}
    (h : A.IsRowID S U) : A.rank ≤ Fintype.card r := by
  rw [← h.2]
  exact (rank_mul_le_left U (A.submatrix S id)).trans U.rank_le_card_width

/-- Every `IsRowID` preserves the matrix rank on the selected row submatrix `A.submatrix S id`. -/
theorem IsRowID.rank_submatrix_eq [Field K] [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K} (h : A.IsRowID S U) :
    (A.submatrix S id).rank = A.rank := by
  refine le_antisymm (rank_submatrix_le A S id) ?_
  calc A.rank = (U * A.submatrix S id).rank := congrArg Matrix.rank h.2.symm
    _ ≤ (A.submatrix S id).rank := rank_mul_le_right U (A.submatrix S id)

/-- **Exact column-ID from a rank-sized nonsingular minor.** Over any field `K`, if
`Fintype.card r = A.rank` and `A.submatrix S T` has unit determinant, then
`colInterpFactor A S T` is an exact column-ID of `A` with column skeleton `T`. -/
theorem isColID_colInterpFactor [Field K] [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    A.IsColID T (colInterpFactor A S T) :=
  ⟨submatrix_colInterpFactor_self hdet, submatrix_col_mul_inv_mul_submatrix_eq hr hdet⟩

/-- **Exact row-ID from a rank-sized nonsingular minor.** Over any field `K`, if
`Fintype.card r = A.rank` and `A.submatrix S T` has unit determinant, then
`rowInterpFactor A S T` is an exact row-ID of `A` with row skeleton `S`. -/
theorem isRowID_rowInterpFactor [Field K] [Finite m] [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {T : r → n}
    (hr : Fintype.card r = A.rank) (hdet : IsUnit (A.submatrix S T).det) :
    A.IsRowID S (rowInterpFactor A S T) := by
  have := Fintype.ofFinite m
  rw [isRowID_transpose_iff, rowInterpFactor_transpose]
  have hr' : Fintype.card r = Aᵀ.rank := by simpa only [rank_transpose] using hr
  have hdet' : IsUnit (Aᵀ.submatrix T S).det := by
    simpa only [← transpose_submatrix, det_transpose] using hdet
  exact isColID_colInterpFactor hr' hdet'

/-- When `U * A.submatrix S id = A`, the row-ID interpolation matrix satisfies
`U.submatrix S id = 1` automatically if `A.submatrix S id` has full row rank `Fintype.card r`
(for instance when `Fintype.card r = A.rank` and `(A.submatrix S id).rank = A.rank`). -/
theorem eq_one_submatrix_of_mul_submatrix_eq [Field K] [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix m n K} {S : r → m} {U : Matrix m r K}
    (hS : (A.submatrix S id).rank = Fintype.card r) (hU : U * A.submatrix S id = A) :
    U.submatrix S id = 1 := by
  have hSU : U.submatrix S id * A.submatrix S id = (1 : Matrix r r K) * A.submatrix S id := by
    calc U.submatrix S id * A.submatrix S id
        = (U * A.submatrix S id).submatrix S id := by
            ext i j; simp [Matrix.mul_apply]
      _ = A.submatrix S id := by rw [hU]
      _ = (1 : Matrix r r K) * A.submatrix S id := (Matrix.one_mul _).symm
  have hvec : Function.Injective (A.submatrix S id).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (A.submatrix S id)).mp hS
  ext i j
  have hrow : (U.submatrix S id).row i = (1 : Matrix r r K).row i := hvec <| funext fun c ↦ by
    have hc := congr_fun (congr_fun hSU i) c
    simpa only [Matrix.mul_apply, vecMul, dotProduct, row_apply] using hc
  exact congr_fun hrow j

end ExactID

/-! ### 2. Maximum-volume bounded-entry row-ID existence (`‖U‖_max ≤ 1`) -/

section MaxvolRowID

/-- **Maximum-volume bounded-entry row-ID existence (strong rank-revealing ID).** Over any
strictly linearly ordered field `K` (such as `ℚ` or `ℝ`), every finite matrix
`A : Matrix m n K` admits a row skeleton embedding `S : Fin A.rank ↪ m` and an interpolation
matrix `U : Matrix m (Fin A.rank) K` such that `A.IsRowID S U` and every entry of `U` satisfies
`|U i k| ≤ 1`. -/
theorem exists_rowID_abs_le_one {m n K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite m] [Fintype n] (A : Matrix m n K) :
    ∃ (S : Fin A.rank ↪ m) (U : Matrix m (Fin A.rank) K),
      A.IsRowID S U ∧ ∀ (i : m) (k : Fin A.rank), |U i k| ≤ 1 := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨S₀, T, hdet₀⟩ := exists_row_col_basis_submatrix A
  let f : (Fin A.rank ↪ m) → K := fun S ↦ |(A.submatrix S T).det|
  have hne : (Finset.univ : Finset (Fin A.rank ↪ m)).Nonempty := ⟨S₀, Finset.mem_univ S₀⟩
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image Finset.univ f hne
  have hdetPos₀ : 0 < |(A.submatrix S₀ T).det| := abs_pos.mpr hdet₀.ne_zero
  have hdetPos : 0 < |(A.submatrix S T).det| :=
    lt_of_lt_of_le hdetPos₀ (hSmax S₀ (Finset.mem_univ S₀))
  have hdet : IsUnit (A.submatrix S T).det := isUnit_iff_ne_zero.mpr (abs_pos.mp hdetPos)
  let U : Matrix m (Fin A.rank) K := rowInterpFactor A S T
  refine ⟨S, U, isRowID_rowInterpFactor (Fintype.card_fin A.rank) hdet, fun i k ↦ ?_⟩
  rw [show U i k = (A.submatrix (Function.update S k i) T).det / (A.submatrix S T).det
      from rowInterpFactor_apply hdet i k,
    abs_div, div_le_one hdetPos]
  by_cases hinj : Function.Injective (Function.update (S : Fin A.rank → m) k i)
  · exact hSmax ⟨Function.update S k i, hinj⟩ (Finset.mem_univ _)
  · obtain ⟨a, b, hab, hne_ab⟩ := Function.not_injective_iff.mp hinj
    have hzero : (A.submatrix (Function.update S k i) T).det = 0 :=
      det_zero_of_row_eq hne_ab (funext fun c ↦ by simp only [submatrix_apply, hab])
    rw [hzero, abs_zero]
    exact hdetPos.le

end MaxvolRowID

/-! ### 3. Approximate row-ID and farfield submatrix transfer -/

section ApproxAndTransfer

/-- Approximate row interpolative decomposition: `U.submatrix S id = 1`, every entry of `U` has
norm at most `C`, and the Frobenius approximation error `‖A - U * A.submatrix S id‖` is at most
`ε`. -/
def IsApproxRowID {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (A : Matrix m n K) (S : r → m) (U : Matrix m r K) (C ε : ℝ) : Prop :=
  U.submatrix S id = 1 ∧ (∀ (i : m) (k : r), ‖U i k‖ ≤ C) ∧ ‖A - U * A.submatrix S id‖ ≤ ε

/-- Definitional unfolding of `Matrix.IsApproxRowID`. -/
theorem isApproxRowID_def {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (A : Matrix m n K) (S : r → m) (U : Matrix m r K) (C ε : ℝ) :
    A.IsApproxRowID S U C ε ↔
      U.submatrix S id = 1 ∧ (∀ (i : m) (k : r), ‖U i k‖ ≤ C) ∧
        ‖A - U * A.submatrix S id‖ ≤ ε :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsApproxRowID`. -/
@[simp, grind =]
theorem isApproxRowID_iff {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {A : Matrix m n K} {S : r → m} {U : Matrix m r K} {C ε : ℝ} :
    A.IsApproxRowID S U C ε ↔
      U.submatrix S id = 1 ∧ (∀ (i : m) (k : r), ‖U i k‖ ≤ C) ∧
        ‖A - U * A.submatrix S id‖ ≤ ε :=
  Iff.rfl

/-- Every exact `IsRowID A S U` satisfies `IsApproxRowID A S U C ε` whenever `0 ≤ ε` and `C`
dominates `‖U i k‖`. -/
theorem IsRowID.isApproxRowID {m n r K : Type*} [NormedRing K] [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {A : Matrix m n K} {S : r → m} {U : Matrix m r K}
    (h : A.IsRowID S U) {C ε : ℝ} (hC : ∀ i k, ‖U i k‖ ≤ C) (hε : 0 ≤ ε) :
    A.IsApproxRowID S U C ε :=
  ⟨h.1, hC, by simpa only [h.2, sub_self, norm_zero] using hε⟩

/-- **Exact algebraic identity for transferring a row-ID across column reductions**: for any
matrix `M : Matrix m n R`, column witness selector `J : p → n`, weight matrix `W : Matrix p n R`,
row selector `S : r → m`, and row-ID matrix `U : Matrix m r R`, writing
`E := M - M.submatrix id J * W`, one has `M - U * M.submatrix S id =`
`E - U * E.submatrix S id + (M.submatrix id J - U * M.submatrix S J) * W`. -/
theorem sub_mul_submatrix_eq_add {m n p r R : Type*} [CommRing R] [Fintype p] [Fintype r]
    (M : Matrix m n R) (S : r → m) (J : p → n) (U : Matrix m r R) (W : Matrix p n R) :
    let E := M - M.submatrix id J * W
    M - U * M.submatrix S id =
      E - U * E.submatrix S id + (M.submatrix id J - U * M.submatrix S J) * W := by
  intro E
  have hsubE : E.submatrix S id = M.submatrix S id - M.submatrix S J * W := by
    ext i j
    simp [E, Matrix.mul_apply]
  rw [hsubE]
  simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **Frobenius column-submatrix transfer bound**: if a column subset `J : p → n` approximates all
columns of `M` as `M = M.submatrix id J * W + E` with Frobenius error `‖E‖_F ≤ δ`, and `(S, U)` is
a Frobenius approximate row-ID of `M.submatrix id J` with error `≤ ε`, then
`‖M - U * M.submatrix S id‖_F ≤ (1 + ‖U‖_F) * δ + ε * ‖W‖_F`. -/
theorem frobenius_norm_sub_mul_submatrix_le {m n p r 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (M : Matrix m n 𝕜) (S : r → m) (J : p → n) (U : Matrix m r 𝕜) (W : Matrix p n 𝕜)
    {δ ε : ℝ}
    (hE : ‖M - M.submatrix id J * W‖ ≤ δ)
    (hID : ‖M.submatrix id J - U * M.submatrix S J‖ ≤ ε) (hS : Function.Injective S) :
    ‖M - U * M.submatrix S id‖ ≤ (1 + ‖U‖) * δ + ε * ‖W‖ := by
  classical
  let E := M - M.submatrix id J * W
  have hsplit := sub_mul_submatrix_eq_add M S J U W
  change M - U * M.submatrix S id =
      E - U * E.submatrix S id + (M.submatrix id J - U * M.submatrix S J) * W at hsplit
  have hES_le : ‖E.submatrix S id‖ ≤ ‖E‖ := by
    rw [frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k : r, ∑ j : n, ‖E (S k) j‖ ^ 2
        = ∑ x ∈ (Finset.univ.image S), ∑ j : n, ‖E x j‖ ^ 2 := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact hS hab
      _ ≤ ∑ x : m, ∑ j : n, ‖E x j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : ‖E - U * E.submatrix S id‖ ≤ (1 + ‖U‖) * δ := by
    calc ‖E - U * E.submatrix S id‖
        ≤ ‖E‖ + ‖U * E.submatrix S id‖ := norm_sub_le _ _
      _ ≤ ‖E‖ + ‖U‖ * ‖E.submatrix S id‖ :=
            add_le_add_right (frobenius_norm_mul U (E.submatrix S id)) _
      _ ≤ ‖E‖ + ‖U‖ * ‖E‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hES_le (norm_nonneg U)) _
      _ = (1 + ‖U‖) * ‖E‖ := by ring
      _ ≤ (1 + ‖U‖) * δ := mul_le_mul_of_nonneg_left hE (by positivity)
  have h2 : ‖(M.submatrix id J - U * M.submatrix S J) * W‖ ≤ ε * ‖W‖ :=
    (frobenius_norm_mul _ W).trans
      (mul_le_mul_of_nonneg_right hID (norm_nonneg W))
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Exact column-span recovery for row-ID**: if `M.submatrix id J` preserves the rank of `M`
(so the columns indexed by `J` span the column space of `M`), then any exact row-ID `(S, U)` of
`M.submatrix id J` is an exact row-ID of the entire matrix `M`. -/
theorem IsRowID.of_rank_submatrix_col_eq {m n p r K : Type*} [Field K]
    [Finite m] [Fintype n] [Fintype p] [Fintype r] [DecidableEq r]
    {M : Matrix m n K} {J : p → n} {S : r → m} {U : Matrix m r K}
    (hJ : (M.submatrix id J).rank = M.rank)
    (hID : (M.submatrix id J).IsRowID S U) :
    M.IsRowID S U := by
  refine ⟨hID.1, ?_⟩
  obtain ⟨S₀, T₀, hdet₀⟩ := exists_row_col_basis_submatrix (M.submatrix id J)
  let r₀ := (M.submatrix id J).rank
  let T : Fin r₀ → n := J ∘ T₀
  have hsub : (M.submatrix id J).submatrix S₀ T₀ = M.submatrix S₀ T := rfl
  have hdet : IsUnit (M.submatrix S₀ T).det := hsub ▸ hdet₀
  have hr₀ : Fintype.card (Fin r₀) = M.rank := (Fintype.card_fin r₀).trans hJ
  have hfac : M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) = M :=
    submatrix_col_mul_inv_mul_submatrix_eq hr₀ hdet
  have hcol : U * (M.submatrix id T).submatrix S id = M.submatrix id T := by
    have hmul := congrArg (fun X : Matrix m p K ↦ X.submatrix id T₀) hID.2
    have hlhs : (U * (M.submatrix id J).submatrix S id).submatrix id T₀ =
        U * (M.submatrix id T).submatrix S id := by
      ext i k
      simp [Matrix.mul_apply, T]
    have hrhs : (M.submatrix id J).submatrix id T₀ = M.submatrix id T := rfl
    exact hlhs.symm.trans (hmul.trans hrhs)
  calc U * M.submatrix S id
      = U * (M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id)).submatrix S id := by
          rw [hfac]
    _ = (U * (M.submatrix id T).submatrix S id) * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) := by
          have hs : (M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id)).submatrix S id =
              (M.submatrix id T).submatrix S id * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) := by
            ext i j; simp [Matrix.mul_apply]
          rw [hs, Matrix.mul_assoc]
    _ = M.submatrix id T * ((M.submatrix S₀ T)⁻¹ * M.submatrix S₀ id) := by rw [hcol]
    _ = M := hfac

end ApproxAndTransfer

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

/-- **Positive `3 × 2` rank-2 maxvol row-ID witness**: for `A = [[1, 0], [0, 1], [1/2, 1/2]]` over
any strictly linearly ordered field `K`, the row skeleton `S = ![0, 1]` yields `IsRowID A S U` with
`U.submatrix S id = 1` and `∀ i k, |U i k| ≤ 1`. -/
theorem exists_rowID_abs_le_one_fin_three_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    let A : Matrix (Fin 3) (Fin 2) K := Matrix.of ![![1, 0], ![0, 1], ![1 / 2, 1 / 2]]
    let S : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
    let U : Matrix (Fin 3) (Fin 2) K := Matrix.of ![![1, 0], ![0, 1], ![1 / 2, 1 / 2]]
    A.rank = 2 ∧ A.IsRowID S U ∧ ∀ (i : Fin 3) (k : Fin 2), |U i k| ≤ 1 := by
  intro A S U
  have hsub : A.submatrix S id = (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, S]
  have hUsub : U.submatrix S id = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, S]
  have hmul : U * A.submatrix S id = A := by rw [hsub, Matrix.mul_one]
  have hid : A.IsRowID S U := ⟨hUsub, hmul⟩
  have hrank : A.rank = 2 := by
    refine le_antisymm A.rank_le_width ?_
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) K).rank := (Matrix.rank_one (R := K) (n := Fin 2)).symm
      _ = (A.submatrix S id).rank := congrArg Matrix.rank hsub.symm
      _ ≤ A.rank := rank_submatrix_le A S id
  refine ⟨hrank, hid, fun i k ↦ ?_⟩
  fin_cases i <;> fin_cases k <;> simp [U] <;> norm_num

private lemma isUnit_det_iff_rank_eq_card_local {L p : Type*} [Field L] [Fintype p]
    [DecidableEq p] (M : Matrix p p L) : IsUnit M.det ↔ M.rank = Fintype.card p := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
    ← Matrix.rank_eq_card_iff_mulVec_injective]

/-- **Negative witness (a) — non-maxvol skeleton violates `|U i k| ≤ 1`**: on `A = [[1, 0], [0, 1],
[1/2, 1/2]]`, choosing the non-maxvol row skeleton `S₀ = ![0, 2]` gives an exact `IsRowID`, yet
`|U 1 1| = 2 > 1`. -/
theorem exists_nonMaxvol_rowID_abs_gt_one_fin_three_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    let A : Matrix (Fin 3) (Fin 2) K := Matrix.of ![![1, 0], ![0, 1], ![1 / 2, 1 / 2]]
    let S₀ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
    let U₀ := rowInterpFactor A S₀ id
    A.IsRowID S₀ U₀ ∧ 1 < |U₀ 1 1| := by
  intro A S₀ U₀
  have hdet_val : (A.submatrix S₀ id).det = 1 / 2 := by
    rw [det_fin_two]
    simp [A, S₀]
  have hdet : IsUnit (A.submatrix S₀ id).det := by
    rw [hdet_val]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hrank : A.rank = 2 := by
    refine le_antisymm A.rank_le_width ?_
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (A.submatrix S₀ id).rank :=
            ((isUnit_det_iff_rank_eq_card_local (A.submatrix S₀ id)).mp hdet).symm
      _ ≤ A.rank := rank_submatrix_le A S₀ id
  have hid : A.IsRowID S₀ U₀ := isRowID_rowInterpFactor (by rw [Fintype.card_fin, hrank]) hdet
  have h11 : U₀ 1 1 = 2 := by
    rw [show U₀ 1 1 = (A.submatrix (Function.update S₀ 1 1) id).det / (A.submatrix S₀ id).det
        from rowInterpFactor_apply hdet 1 1,
      hdet_val, det_fin_two]
    simp [A, S₀]
  refine ⟨hid, ?_⟩
  rw [h11, abs_of_pos (zero_lt_two (α := K))]
  exact one_lt_two

/-- **Negative witness (b) — rank-deficient row skeleton fails `IsRowID`**: for the identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℝ` of rank `2`, no `1`-row skeleton `S : Fin 1 → Fin 2` can admit an
exact `IsRowID`. -/
theorem exists_rank_deficient_not_isRowID_fin_two :
    ∀ (S : Fin 1 → Fin 2) (U : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsRowID S U := by
  intro S U h
  have hle := h.rank_le_card
  rw [Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at hle
  omega

end Witnesses

end Matrix
