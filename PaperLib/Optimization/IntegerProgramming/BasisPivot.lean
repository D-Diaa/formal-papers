module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Row-Basis Pivoting, Lattice-Span Equivalence, and Totally Unimodular Basis Counts

This module develops the algebraic and polyhedral-combinatorial theory of row-basis pivoting
`A * (A.submatrix b id)⁻¹` and Schrijver's basis-inverse integrality characterization of totally
unimodular matrices (*Theory of Linear and Integer Programming*, Wiley, 1986, §19.3), together
with the Cauchy–Binet / Plücker basis-count formula for `(Aᵀ * A).det`:

1. **Row-basis pivot matrices (`PaperLib.Matrix.rowBasisPivot`)**:
   For `A : Matrix m n R` over a commutative ring (specializing directly to any field `K`) and a
   row-basis selection `b : n → m`, `rowBasisPivot A b := A * (A.submatrix b id)⁻¹` normalizes the
   `b`-indexed `n × n` submatrix to `1`, expands every row as
   `A.row i = ∑ j, rowBasisPivot A b i j • A.row (b j)`, cancels nonsingular right column factors
   `rowBasisPivot (A * U) b = rowBasisPivot A b`, satisfies
   `rowBasisPivot (rowBasisPivot A b₁) b₂ = rowBasisPivot A b₂`, and satisfies cross-basis
   inversion `(rowBasisPivot A b₁).submatrix b₂ id * (rowBasisPivot A b₂).submatrix b₁ id = 1`.
2. **Integer row-lattice equivalence**:
   For `A : Matrix m n ℤ` and `b : n → m` with `(A.submatrix b id).det ≠ 0`, every entry of
   `rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b` lies in `Set.range (Int.cast : ℤ → ℚ)` if and only
   if `Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row)`.
3. **Schrijver's basis-pivot characterization and identity-submatrix criteria**:
   Block-triangular minor-to-basis extension
   (`PaperLib.Matrix.exists_row_selection_det_submatrix_eq`) shows that for `A : Matrix m n ℤ`
   admitting a nonsingular `n × n` row submatrix, common `ℤ`-row-span generation, integrality of
   all rational row-basis pivots, total unimodularity of all row-basis pivots, and factorization
   `A = M * U` with `M` totally unimodular and `U` nonsingular are equivalent
   (`PaperLib.Matrix.schrijver_basisPivot_tfae`), yielding the identity-submatrix criterion, its
   converse, and pivot closure of `Matrix.IsTotallyUnimodular`.
4. **Cauchy–Binet / Plücker basis-count formula**:
   Via `TauCeti.plucker` and `Matrix.det_mul_transpose_eq_sum_plucker_sq`, for totally unimodular
   `A : Matrix m n ℤ`, `(Aᵀ * A).det` equals the number of `#n`-element row subsets whose rows are
   `ℝ`-linearly independent
   (`PaperLib.Matrix.IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn`).
5. **Concrete nontrivial witnesses**:
   `PaperLib.Matrix.triadBasisMatrix` (`[[1, 0], [0, 1], [1, 1]]` on `Fin 3 × Fin 2`) and
   `PaperLib.Matrix.hadamardTwoInt` (`[[1, 1], [1, -1]]` on `Fin 2 × Fin 2`).

## Main declarations

- `PaperLib.Matrix.rowBasisPivot`, `PaperLib.Matrix.rowBasisPivot_def`,
  `PaperLib.Matrix.rowBasisPivot_apply`, `PaperLib.Matrix.submatrix_rowBasisPivot`,
  `PaperLib.Matrix.submatrix_rowBasisPivot_self_of_isUnit`,
  `PaperLib.Matrix.submatrix_rowBasisPivot_self`,
  `PaperLib.Matrix.row_eq_sum_rowBasisPivot_smul_of_isUnit`,
  `PaperLib.Matrix.row_eq_sum_rowBasisPivot_smul`,
  `PaperLib.Matrix.rowBasisPivot_mul_right_of_isUnit`, `PaperLib.Matrix.rowBasisPivot_mul_right`,
  `PaperLib.Matrix.rowBasisPivot_rowBasisPivot_of_isUnit`,
  `PaperLib.Matrix.rowBasisPivot_rowBasisPivot`,
  `PaperLib.Matrix.submatrix_rowBasisPivot_mul_submatrix_rowBasisPivot`.
- `PaperLib.Matrix.rowBasisPivot_intCast_mem_range_iff_span_eq`,
  `PaperLib.Matrix.exists_map_intCast_eq_rowBasisPivot_iff_span_eq`.
- `PaperLib.Matrix.exists_row_selection_det_submatrix_eq`,
  `PaperLib.Matrix.forall_span_eq_iff_forall_rowBasisPivot_mem_range`,
  `PaperLib.Matrix.forall_rowBasisPivot_mem_range_iff_forall_exists_isTotallyUnimodular`,
  `PaperLib.Matrix.forall_span_eq_iff_forall_exists_isTotallyUnimodular`,
  `PaperLib.Matrix.basisPivot_forall_tfae`, `PaperLib.Matrix.schrijver_basisPivot_tfae`.
- `PaperLib.Matrix.isTotallyUnimodular_of_submatrix_eq_one_of_forall_span_eq`,
  `PaperLib.Matrix.IsTotallyUnimodular.det_submatrix_mem`,
  `PaperLib.Matrix.IsTotallyUnimodular.isUnit_det_submatrix`,
  `PaperLib.Matrix.IsTotallyUnimodular.span_row_submatrix_eq`,
  `PaperLib.Matrix.IsTotallyUnimodular.rowBasisPivot`,
  `PaperLib.Matrix.isTotallyUnimodular_iff_forall_span_eq_of_submatrix_eq_one`.
- `PaperLib.Matrix.IsTotallyUnimodular.plucker_sq_eq_ite`,
  `PaperLib.Matrix.IsTotallyUnimodular.det_mul_transpose_eq_card_plucker_ne_zero`,
  `PaperLib.Matrix.IsTotallyUnimodular.det_transpose_mul_self_eq_natCard_linearIndepOn`,
  `PaperLib.Matrix.IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn_field`,
  `PaperLib.Matrix.IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn`.
- `PaperLib.Matrix.triadBasisMatrix`, `PaperLib.Matrix.isTotallyUnimodular_triadBasisMatrix`,
  `PaperLib.Matrix.det_transpose_mul_self_triadBasisMatrix`,
  `PaperLib.Matrix.span_row_triadBasisMatrix_finset_eq_top`,
  `PaperLib.Matrix.hadamardTwoInt`, `PaperLib.Matrix.det_hadamardTwoInt`,
  `PaperLib.Matrix.span_row_hadamardTwoInt_ne_top`,
  `PaperLib.Matrix.not_isTotallyUnimodular_hadamardTwoInt`,
  `PaperLib.Matrix.not_forall_span_eq_fromRows_one_hadamardTwoInt`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Row-basis pivot matrices over commutative rings and fields -/

section RowBasisPivotCommRing

variable {m m' n R S : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]

/-- The row-basis pivot of `A : Matrix m n R` with respect to a row selection `b : n → m`, defined
as `A * (A.submatrix b id)⁻¹`. When `(A.submatrix b id).det` is a unit, this expresses every row of
`A` in the row basis indexed by `b` and normalizes the `b`-submatrix to `1`; when
`(A.submatrix b id).det` is not a unit, it evaluates to `0`. -/
noncomputable def rowBasisPivot (A : Matrix m n R) (b : n → m) : Matrix m n R :=
  A * (A.submatrix b id)⁻¹

theorem rowBasisPivot_def (A : Matrix m n R) (b : n → m) :
    rowBasisPivot A b = A * (A.submatrix b id)⁻¹ := by
  rfl

@[simp, grind =]
theorem rowBasisPivot_apply (A : Matrix m n R) (b : n → m) (i : m) (j : n) :
    rowBasisPivot A b i j = ∑ k : n, A i k * (A.submatrix b id)⁻¹ k j := by
  rfl

/-- Restricting the rows of `rowBasisPivot A b` along `f : m' → m` commutes with right
multiplication by `(A.submatrix b id)⁻¹`. -/
theorem submatrix_rowBasisPivot (A : Matrix m n R) (b : n → m) (f : m' → m) :
    (rowBasisPivot A b).submatrix f id = A.submatrix f id * (A.submatrix b id)⁻¹ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Guard for singular row selections: if `(A.submatrix b id).det` is not a unit, then
`rowBasisPivot A b = 0`. -/
theorem rowBasisPivot_of_not_isUnit {A : Matrix m n R} {b : n → m}
    (hb : ¬ IsUnit (A.submatrix b id).det) :
    rowBasisPivot A b = 0 := by
  rw [rowBasisPivot_def, nonsing_inv_apply_not_isUnit _ hb, Matrix.mul_zero]

/-- On the selected basis rows `b`, `rowBasisPivot A b` restricts to the `n × n` identity matrix
whenever `(A.submatrix b id).det` is a unit. -/
theorem submatrix_rowBasisPivot_self_of_isUnit {A : Matrix m n R} {b : n → m}
    (hb : IsUnit (A.submatrix b id).det) :
    (rowBasisPivot A b).submatrix b id = 1 := by
  rw [submatrix_rowBasisPivot, mul_nonsing_inv _ hb]

/-- Multiplying `rowBasisPivot A b` on the right by `A.submatrix b id` recovers `A` whenever
`(A.submatrix b id).det` is a unit. -/
theorem rowBasisPivot_mul_submatrix_of_isUnit {A : Matrix m n R} {b : n → m}
    (hb : IsUnit (A.submatrix b id).det) :
    rowBasisPivot A b * A.submatrix b id = A := by
  rw [rowBasisPivot_def, nonsing_inv_mul_cancel_right _ _ hb]

/-- Row expansion in the selected row basis: when `(A.submatrix b id).det` is a unit, every row
`A.row i` is the linear combination of `A.row (b j)` weighted by `rowBasisPivot A b i j`. -/
theorem row_eq_sum_rowBasisPivot_smul_of_isUnit {A : Matrix m n R} {b : n → m}
    (hb : IsUnit (A.submatrix b id).det) (i : m) :
    A.row i = ∑ j : n, rowBasisPivot A b i j • A.row (b j) := by
  ext k
  have hmul := congrArg (fun M ↦ M i k) (rowBasisPivot_mul_submatrix_of_isUnit hb)
  simpa [Matrix.mul_apply] using hmul.symm

/-- If `A` already carries the identity matrix on `b`, pivoting at `b` leaves `A` unchanged. -/
theorem rowBasisPivot_eq_self_of_submatrix_eq_one {A : Matrix m n R} {b : n → m}
    (hb : A.submatrix b id = 1) :
    rowBasisPivot A b = A := by
  rw [rowBasisPivot_def, hb, inv_one, Matrix.mul_one]

/-- Right multiplication of `A` by any square matrix `U` with unit determinant cancels out of
`rowBasisPivot` for every row selection `b`. -/
theorem rowBasisPivot_mul_right_of_isUnit (A : Matrix m n R) {U : Matrix n n R}
    (hU : IsUnit U.det) (b : n → m) :
    rowBasisPivot (A * U) b = rowBasisPivot A b := by
  have hsub : (A * U).submatrix b id = A.submatrix b id * U := by
    ext i j
    simp [Matrix.mul_apply]
  by_cases hb : IsUnit (A.submatrix b id).det
  · have hprod : (A.submatrix b id * U) * (U⁻¹ * (A.submatrix b id)⁻¹) = 1 := by
      calc
        (A.submatrix b id * U) * (U⁻¹ * (A.submatrix b id)⁻¹)
            = A.submatrix b id * (U * U⁻¹) * (A.submatrix b id)⁻¹ := by
                simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv U hU, Matrix.mul_one, mul_nonsing_inv _ hb]
    have hBU : IsUnit (A.submatrix b id * U).det := isUnit_det_of_right_inverse hprod
    have hinv : (A.submatrix b id * U)⁻¹ = U⁻¹ * (A.submatrix b id)⁻¹ := by
      calc
        (A.submatrix b id * U)⁻¹
            = (A.submatrix b id * U)⁻¹ *
                ((A.submatrix b id * U) * (U⁻¹ * (A.submatrix b id)⁻¹)) := by
                  rw [hprod, Matrix.mul_one]
        _ = U⁻¹ * (A.submatrix b id)⁻¹ :=
              nonsing_inv_mul_cancel_left (A.submatrix b id * U) _ hBU
    calc
      rowBasisPivot (A * U) b = A * U * (U⁻¹ * (A.submatrix b id)⁻¹) := by
          rw [rowBasisPivot_def, hsub, hinv]
      _ = A * (U * U⁻¹) * (A.submatrix b id)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = rowBasisPivot A b := by rw [mul_nonsing_inv U hU, Matrix.mul_one, rowBasisPivot_def]
  · have hBU : ¬ IsUnit ((A * U).submatrix b id).det := by
      rw [hsub, det_mul]
      exact fun h ↦ hb (isUnit_of_mul_isUnit_left h)
    rw [rowBasisPivot_of_not_isUnit hBU, rowBasisPivot_of_not_isUnit hb]

/-- Change-of-basis transitivity: pivoting at `b₁` (with unit determinant) followed by pivoting at
`b₂` agrees with pivoting `A` directly at `b₂`. -/
theorem rowBasisPivot_rowBasisPivot_of_isUnit {A : Matrix m n R} {b₁ : n → m}
    (hb₁ : IsUnit (A.submatrix b₁ id).det) (b₂ : n → m) :
    rowBasisPivot (rowBasisPivot A b₁) b₂ = rowBasisPivot A b₂ := by
  rw [rowBasisPivot_def A b₁]
  exact rowBasisPivot_mul_right_of_isUnit A
    (isUnit_det_of_left_inverse (mul_nonsing_inv _ hb₁)) b₂

/-- Cross-basis inversion: for two nonsingular row bases `b₁` and `b₂`, the `b₂`-submatrix of
`rowBasisPivot A b₁` and the `b₁`-submatrix of `rowBasisPivot A b₂` are mutual inverses. -/
theorem submatrix_rowBasisPivot_mul_submatrix_rowBasisPivot_of_isUnit
    {A : Matrix m n R} {b₁ b₂ : n → m}
    (hb₁ : IsUnit (A.submatrix b₁ id).det) (hb₂ : IsUnit (A.submatrix b₂ id).det) :
    (rowBasisPivot A b₁).submatrix b₂ id * (rowBasisPivot A b₂).submatrix b₁ id = 1 := by
  rw [submatrix_rowBasisPivot, submatrix_rowBasisPivot]
  calc
    A.submatrix b₂ id * (A.submatrix b₁ id)⁻¹ * (A.submatrix b₁ id * (A.submatrix b₂ id)⁻¹)
        = A.submatrix b₂ id * ((A.submatrix b₁ id)⁻¹ * A.submatrix b₁ id) *
            (A.submatrix b₂ id)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hb₁, Matrix.mul_one, mul_nonsing_inv _ hb₂]

/-- Ring homomorphisms commute with `rowBasisPivot` whenever `(A.submatrix b id).det` is a unit. -/
theorem map_rowBasisPivot_of_isUnit {A : Matrix m n R} {b : n → m}
    (hb : IsUnit (A.submatrix b id).det) (φ : R →+* S) :
    (rowBasisPivot A b).map φ = rowBasisPivot (A.map φ) b := by
  have hsub : (A.map φ).submatrix b id = (A.submatrix b id).map φ := rfl
  have hmul : (A.submatrix b id).map φ * ((A.submatrix b id)⁻¹).map φ = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ hb]
    ext i j
    simp [Matrix.one_apply]
  have hφ : IsUnit ((A.submatrix b id).map φ).det := isUnit_det_of_right_inverse hmul
  have hinv : ((A.submatrix b id)⁻¹).map φ = ((A.submatrix b id).map φ)⁻¹ := by
    calc
      ((A.submatrix b id)⁻¹).map φ
          = ((A.submatrix b id).map φ)⁻¹ *
              ((A.submatrix b id).map φ * ((A.submatrix b id)⁻¹).map φ) :=
            (nonsing_inv_mul_cancel_left _ _ hφ).symm
      _ = ((A.submatrix b id).map φ)⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [rowBasisPivot_def, rowBasisPivot_def, Matrix.map_mul, hsub, hinv]

end RowBasisPivotCommRing

section RowBasisPivotField

variable {m n K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Over a field, `rowBasisPivot A b = 0` whenever `(A.submatrix b id).det = 0`. -/
theorem rowBasisPivot_of_det_eq_zero {A : Matrix m n K} {b : n → m}
    (hb : (A.submatrix b id).det = 0) :
    rowBasisPivot A b = 0 :=
  rowBasisPivot_of_not_isUnit (by simp [hb])

/-- Over a field, `(rowBasisPivot A b).submatrix b id = 1` whenever
`(A.submatrix b id).det ≠ 0`. -/
theorem submatrix_rowBasisPivot_self {A : Matrix m n K} {b : n → m}
    (hb : (A.submatrix b id).det ≠ 0) :
    (rowBasisPivot A b).submatrix b id = 1 :=
  submatrix_rowBasisPivot_self_of_isUnit hb.isUnit

/-- Over a field, `rowBasisPivot A b * A.submatrix b id = A` whenever
`(A.submatrix b id).det ≠ 0`. -/
theorem rowBasisPivot_mul_submatrix {A : Matrix m n K} {b : n → m}
    (hb : (A.submatrix b id).det ≠ 0) :
    rowBasisPivot A b * A.submatrix b id = A :=
  rowBasisPivot_mul_submatrix_of_isUnit hb.isUnit

/-- Over a field, every row `A.row i` expands in the nonsingular row basis `b` with coefficients
`rowBasisPivot A b i j`. -/
theorem row_eq_sum_rowBasisPivot_smul {A : Matrix m n K} {b : n → m}
    (hb : (A.submatrix b id).det ≠ 0) (i : m) :
    A.row i = ∑ j : n, rowBasisPivot A b i j • A.row (b j) :=
  row_eq_sum_rowBasisPivot_smul_of_isUnit hb.isUnit i

/-- Over a field, right multiplication by a nonsingular `n × n` matrix `U` cancels out of
`rowBasisPivot`. -/
theorem rowBasisPivot_mul_right (A : Matrix m n K) {U : Matrix n n K}
    (hU : U.det ≠ 0) (b : n → m) :
    rowBasisPivot (A * U) b = rowBasisPivot A b :=
  rowBasisPivot_mul_right_of_isUnit A hU.isUnit b

/-- Over a field, pivoting at a nonsingular row basis `b₁` and then at `b₂` equals pivoting
directly at `b₂`. -/
theorem rowBasisPivot_rowBasisPivot {A : Matrix m n K} {b₁ : n → m}
    (hb₁ : (A.submatrix b₁ id).det ≠ 0) (b₂ : n → m) :
    rowBasisPivot (rowBasisPivot A b₁) b₂ = rowBasisPivot A b₂ :=
  rowBasisPivot_rowBasisPivot_of_isUnit hb₁.isUnit b₂

/-- Over a field, for two nonsingular row bases `b₁` and `b₂`, the cross-basis submatrices of
`rowBasisPivot A b₁` and `rowBasisPivot A b₂` are mutual inverses. -/
theorem submatrix_rowBasisPivot_mul_submatrix_rowBasisPivot {A : Matrix m n K} {b₁ b₂ : n → m}
    (hb₁ : (A.submatrix b₁ id).det ≠ 0) (hb₂ : (A.submatrix b₂ id).det ≠ 0) :
    (rowBasisPivot A b₁).submatrix b₂ id * (rowBasisPivot A b₂).submatrix b₁ id = 1 :=
  submatrix_rowBasisPivot_mul_submatrix_rowBasisPivot_of_isUnit hb₁.isUnit hb₂.isUnit

end RowBasisPivotField

/-! ### Integer row-lattice span equivalence -/

section IntRowSpan

variable {m n : Type*}

private lemma span_row_submatrix_le {R : Type*} [Semiring R] (A : Matrix m n R) (b : n → m) :
    Submodule.span R (Set.range fun j ↦ A.row (b j)) ≤ Submodule.span R (Set.range A.row) :=
  Submodule.span_mono (Set.range_comp_subset_range b A.row)

private lemma exists_fun_of_mem_span_range [Fintype n] {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {v : n → M} {x : M}
    (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : n → R, ∑ j : n, c j • v j = x := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    classical
    obtain ⟨j, rfl⟩ := hy
    exact ⟨Pi.single j 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, rfl⟩ := ih₁
    obtain ⟨c₂, rfl⟩ := ih₂
    exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul r _ _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact ⟨r • c, by simp [mul_smul, Finset.smul_sum]⟩

private lemma det_map_intCast {K : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) :
    (B.map (Int.cast : ℤ → K)).det = (B.det : K) := by
  simpa [Int.coe_castRingHom] using ((Int.castRingHom K).map_det B).symm

private lemma det_submatrix_map_intCast {K : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : n → m) :
    ((A.map (Int.cast : ℤ → K)).submatrix b id).det = ((A.submatrix b id).det : K) :=
  det_map_intCast (A.submatrix b id)

private lemma map_intCast_mul {l : Type*} {K : Type*} [Ring K] [Fintype n]
    (M : Matrix m n ℤ) (N : Matrix n l ℤ) :
    (M * N).map (Int.cast : ℤ → K) = M.map (Int.cast : ℤ → K) * N.map (Int.cast : ℤ → K) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma eq_of_map_intCast_eq {K : Type*} [Ring K] [CharZero K]
    {M₁ M₂ : Matrix m n ℤ} (h : M₁.map (Int.cast : ℤ → K) = M₂.map (Int.cast : ℤ → K)) :
    M₁ = M₂ := by
  ext i j
  exact Int.cast_injective (congrArg (fun M ↦ M i j) h)

/-- **Basis-inverse integrality and `ℤ`-row-lattice equality.** For an integer matrix
`A : Matrix m n ℤ` and a nonsingular row selection `b : n → m` (`(A.submatrix b id).det ≠ 0`),
every entry of the rational pivot `rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b` lies in
`Set.range (Int.cast : ℤ → ℚ)` if and only if the `b`-selected rows generate the same `ℤ`-lattice
as all rows of `A`. -/
theorem rowBasisPivot_intCast_mem_range_iff_span_eq [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} {b : n → m} (hb : (A.submatrix b id).det ≠ 0) :
    (∀ i : m, ∀ j : n,
      rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b i j ∈ Set.range (Int.cast : ℤ → ℚ)) ↔
      Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row) := by
  have hbQ : ((A.map (Int.cast : ℤ → ℚ)).submatrix b id).det ≠ 0 := by
    rw [det_submatrix_map_intCast]
    exact Int.cast_ne_zero.mpr hb
  constructor
  · intro hint
    refine le_antisymm (span_row_submatrix_le A b) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    choose c hc using hint i
    have hrow : A.row i = ∑ j : n, c j • A.row (b j) := by
      ext k
      apply Int.cast_injective (α := ℚ)
      have hexp := congrArg (fun v ↦ v k)
        (row_eq_sum_rowBasisPivot_smul (A := A.map (Int.cast : ℤ → ℚ)) hbQ i)
      simpa [hc] using hexp
    rw [hrow]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hspan i j
    have hmem : A.row i ∈ Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := exists_fun_of_mem_span_range hmem
    refine ⟨c j, ?_⟩
    let B := (A.map (Int.cast : ℤ → ℚ)).submatrix b id
    have hvec : (fun r : n ↦ (c r : ℚ)) ᵥ* B =
        (rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b).row i ᵥ* B := by
      ext k
      have hlhs : ((fun r : n ↦ (c r : ℚ)) ᵥ* B) k = (A i k : ℚ) := by
        simpa [B, vecMul, dotProduct] using congrArg (fun v ↦ (v k : ℚ)) hc
      have hrhs : ((rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b).row i ᵥ* B) k = (A i k : ℚ) := by
        simpa [B, vecMul, dotProduct, Matrix.mul_apply] using
          congrArg (fun M ↦ M i k)
            (rowBasisPivot_mul_submatrix (A := A.map (Int.cast : ℤ → ℚ)) hbQ)
      exact hlhs.trans hrhs.symm
    have heq : (fun r : n ↦ (c r : ℚ)) = (rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b).row i := by
      simpa [vecMul_vecMul, mul_nonsing_inv B hbQ.isUnit] using congrArg (fun v ↦ v ᵥ* B⁻¹) hvec
    exact congrArg (fun v ↦ v j) heq

/-- Matrix-lifting form of `rowBasisPivot_intCast_mem_range_iff_span_eq`: for a nonsingular row
selection `b`, `rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b` lifts to `Matrix m n ℤ` if and only if
the `b`-selected rows span the full `ℤ`-row lattice of `A`. -/
theorem exists_map_intCast_eq_rowBasisPivot_iff_span_eq [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} {b : n → m} (hb : (A.submatrix b id).det ≠ 0) :
    (∃ M : Matrix m n ℤ, M.map (Int.cast : ℤ → ℚ) =
      rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b) ↔
      Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row) := by
  rw [← rowBasisPivot_intCast_mem_range_iff_span_eq hb]
  constructor
  · rintro ⟨M, hM⟩ i j
    exact ⟨M i j, congrArg (fun N ↦ N i j) hM⟩
  · intro h
    choose M hM using fun i j ↦ h i j
    exact ⟨Matrix.of M, Matrix.ext fun i j ↦ hM i j⟩

end IntRowSpan

/-! ### Schrijver's basis-pivot theorem and identity-submatrix TU characterizations -/

section SchrijverBasisPivot

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- **Minor-to-basis block-triangular extension.** If `M : Matrix m n R` carries the `n × n`
identity matrix on a row selection `b : n → m` (`M.submatrix b id = 1`), then for every `k : ℕ`,
row map `f : Fin k → m`, and injective column map `g : Fin k → n`, extending `f` to `b' : n → m`
by setting `b' (g r) = f r` and `b' j = b j` outside `Set.range g` yields
`(M.submatrix b' id).det = (M.submatrix f g).det`. -/
theorem exists_row_selection_det_submatrix_eq {R : Type*} [CommRing R]
    {M : Matrix m n R} {b : n → m} (hMb : M.submatrix b id = 1)
    {k : ℕ} (f : Fin k → m) {g : Fin k → n} (hg : Function.Injective g) :
    ∃ b' : n → m,
      (∀ r : Fin k, b' (g r) = f r) ∧
      (∀ j : n, j ∉ Set.range g → b' j = b j) ∧
      (M.submatrix b' id).det = (M.submatrix f g).det := by
  classical
  let Sc := {j : n // j ∉ Set.range g}
  have hbij : Function.Bijective (Sum.elim g (Subtype.val : Sc → n)) := by
    refine ⟨?_, ?_⟩
    · rintro (r₁ | j₁) (r₂ | j₂) h
      · exact congrArg Sum.inl (hg h)
      · exact (j₂.2 ⟨r₁, h⟩).elim
      · exact (j₁.2 ⟨r₂, h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases hj : j ∈ Set.range g
      · obtain ⟨r, rfl⟩ := hj
        exact ⟨Sum.inl r, rfl⟩
      · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  let e : Fin k ⊕ Sc ≃ n := Equiv.ofBijective (Sum.elim g Subtype.val) hbij
  let b' : n → m := Sum.elim f (fun x : Sc ↦ b x.1) ∘ e.symm
  have hb'_g (r : Fin k) : b' (g r) = f r :=
    calc
      b' (g r) = b' (e (Sum.inl r)) := rfl
      _ = f r := by simp [b']
  have hb'_compl (j : n) (hj : j ∉ Set.range g) : b' j = b j :=
    calc
      b' j = b' (e (Sum.inr ⟨j, hj⟩)) := rfl
      _ = b j := by simp [b']
  refine ⟨b', hb'_g, hb'_compl, ?_⟩
  have hblock : (M.submatrix b' id).submatrix e e =
      Matrix.fromBlocks (M.submatrix f g) (Matrix.of fun r (x : Sc) ↦ M (f r) x.1) 0 1 := by
    ext (r₁ | x₁) (r₂ | x₂)
    · simp [e, hb'_g]
    · simp [e, hb'_g]
    · have hne : x₁.1 ≠ g r₂ := fun h ↦ x₁.2 ⟨r₂, h.symm⟩
      have h10 : M (b x₁.1) (g r₂) = (1 : Matrix n n R) x₁.1 (g r₂) :=
        congrArg (fun N ↦ N x₁.1 (g r₂)) hMb
      simp [e, hb'_compl x₁.1 x₁.2, h10, hne]
    · have h11 : M (b x₁.1) x₂.1 = (1 : Matrix n n R) x₁.1 x₂.1 :=
        congrArg (fun N ↦ N x₁.1 x₂.1) hMb
      simp [e, hb'_compl x₁.1 x₁.2, h11, Matrix.one_apply, Subtype.coe_inj]
  rw [← det_submatrix_equiv_self e (M.submatrix b' id), hblock, det_fromBlocks_zero₂₁, det_one,
    mul_one]

/-- Every nonsingular `n × n` row submatrix of `A : Matrix m n ℤ` spans the full `ℤ`-row lattice
of `A` if and only if every nonsingular rational row-basis pivot has integer entries. -/
theorem forall_span_eq_iff_forall_rowBasisPivot_mem_range (A : Matrix m n ℤ) :
    (∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row)) ↔
    (∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      ∀ i : m, ∀ j : n,
        rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b i j ∈ Set.range (Int.cast : ℤ → ℚ)) :=
  forall₂_congr fun _ hb ↦ (rowBasisPivot_intCast_mem_range_iff_span_eq hb).symm

/-- **Core step of Schrijver's basis-pivot characterization.** Every nonsingular rational
row-basis pivot of `A : Matrix m n ℤ` has integer entries if and only if every nonsingular
rational row-basis pivot lifts to a totally unimodular integer matrix. -/
theorem forall_rowBasisPivot_mem_range_iff_forall_exists_isTotallyUnimodular (A : Matrix m n ℤ) :
    (∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      ∀ i : m, ∀ j : n,
        rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b i j ∈ Set.range (Int.cast : ℤ → ℚ)) ↔
    (∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      ∃ M : Matrix m n ℤ, M.IsTotallyUnimodular ∧
        M.map (Int.cast : ℤ → ℚ) = rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b) := by
  constructor
  · intro hint b hb
    choose Mf hMf using fun i j ↦ hint b hb i j
    let M : Matrix m n ℤ := Matrix.of Mf
    have hMmap : M.map (Int.cast : ℤ → ℚ) = rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b :=
      Matrix.ext fun i j ↦ hMf i j
    refine ⟨M, ?_, hMmap⟩
    have hbQ : ((A.map (Int.cast : ℤ → ℚ)).submatrix b id).det ≠ 0 := by
      rw [det_submatrix_map_intCast]
      exact Int.cast_ne_zero.mpr hb
    have hMb : M.submatrix b id = 1 := by
      apply eq_of_map_intCast_eq (K := ℚ)
      change (M.map (Int.cast : ℤ → ℚ)).submatrix b id = (1 : Matrix n n ℤ).map (Int.cast : ℤ → ℚ)
      rw [hMmap, submatrix_rowBasisPivot_self hbQ]
      ext i j
      simp [Matrix.one_apply]
    intro k f g _ hg
    obtain ⟨b', -, -, hdet⟩ := exists_row_selection_det_submatrix_eq hMb f hg
    rw [← hdet]
    by_cases hdet0 : (M.submatrix b' id).det = 0
    · exact ⟨0, by simp [hdet0]⟩
    · have hb' : (A.submatrix b' id).det ≠ 0 := by
        have hAQ : A.map (Int.cast : ℤ → ℚ) =
            M.map (Int.cast : ℤ → ℚ) * (A.map (Int.cast : ℤ → ℚ)).submatrix b id := by
          rw [hMmap, rowBasisPivot_mul_submatrix hbQ]
        have hsubQ : (A.map (Int.cast : ℤ → ℚ)).submatrix b' id =
            (M.map (Int.cast : ℤ → ℚ)).submatrix b' id *
              (A.map (Int.cast : ℤ → ℚ)).submatrix b id := by
          ext i j
          simpa [Matrix.mul_apply] using congrArg (fun N ↦ N (b' i) j) hAQ
        have hdetQ := congrArg Matrix.det hsubQ
        rw [det_mul, det_submatrix_map_intCast, det_submatrix_map_intCast,
          det_submatrix_map_intCast] at hdetQ
        exact Int.cast_ne_zero (α := ℚ).mp
          (hdetQ ▸ mul_ne_zero (Int.cast_ne_zero.mpr hdet0) (Int.cast_ne_zero.mpr hb))
      have hb'Q : ((A.map (Int.cast : ℤ → ℚ)).submatrix b' id).det ≠ 0 := by
        rw [det_submatrix_map_intCast]
        exact Int.cast_ne_zero.mpr hb'
      choose M'f hM'f using fun i j ↦ hint b' hb' i j
      let M' : Matrix m n ℤ := Matrix.of M'f
      have hM'map : M'.map (Int.cast : ℤ → ℚ) = rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b' :=
        Matrix.ext fun i j ↦ hM'f i j
      have hinvZ : M.submatrix b' id * M'.submatrix b id = 1 := by
        apply eq_of_map_intCast_eq (K := ℚ)
        rw [map_intCast_mul (M.submatrix b' id) (M'.submatrix b id)]
        change (M.map (Int.cast : ℤ → ℚ)).submatrix b' id *
            (M'.map (Int.cast : ℤ → ℚ)).submatrix b id = (1 : Matrix n n ℤ).map (Int.cast : ℤ → ℚ)
        rw [hMmap, hM'map, submatrix_rowBasisPivot_mul_submatrix_rowBasisPivot hbQ hb'Q]
        ext i j
        simp [Matrix.one_apply]
      rcases Int.isUnit_iff.mp (isUnit_det_of_right_inverse hinvZ) with h1 | hm1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [hm1]⟩
  · intro htu b hb i j
    obtain ⟨M, -, hM⟩ := htu b hb
    exact ⟨M i j, congrArg (fun N ↦ N i j) hM⟩

/-- Every nonsingular `n × n` row submatrix of `A : Matrix m n ℤ` spans the full `ℤ`-row lattice
if and only if every nonsingular rational row-basis pivot lifts to a totally unimodular integer
matrix. -/
theorem forall_span_eq_iff_forall_exists_isTotallyUnimodular (A : Matrix m n ℤ) :
    (∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row)) ↔
    (∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      ∃ M : Matrix m n ℤ, M.IsTotallyUnimodular ∧
        M.map (Int.cast : ℤ → ℚ) = rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b) :=
  (forall_span_eq_iff_forall_rowBasisPivot_mem_range A).trans
    (forall_rowBasisPivot_mem_range_iff_forall_exists_isTotallyUnimodular A)

/-- Three-way equivalence of common `ℤ`-row-lattice generation, basis-pivot integrality, and
basis-pivot total unimodularity for an arbitrary integer matrix `A : Matrix m n ℤ`. -/
theorem basisPivot_forall_tfae (A : Matrix m n ℤ) :
    List.TFAE
      [∀ b : n → m, (A.submatrix b id).det ≠ 0 →
          Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row),
       ∀ b : n → m, (A.submatrix b id).det ≠ 0 →
          ∀ i : m, ∀ j : n,
            rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b i j ∈ Set.range (Int.cast : ℤ → ℚ),
       ∀ b : n → m, (A.submatrix b id).det ≠ 0 →
          ∃ M : Matrix m n ℤ, M.IsTotallyUnimodular ∧
            M.map (Int.cast : ℤ → ℚ) = rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b] := by
  tfae_have 1 ↔ 2 := forall_span_eq_iff_forall_rowBasisPivot_mem_range A
  tfae_have 2 ↔ 3 := forall_rowBasisPivot_mem_range_iff_forall_exists_isTotallyUnimodular A
  tfae_finish

/-- Every nonsingular `n × n` row submatrix of a totally unimodular integer matrix has determinant
`1` or `-1`. -/
theorem IsTotallyUnimodular.det_submatrix_mem {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : n → m} (hb : (A.submatrix b id).det ≠ 0) :
    (A.submatrix b id).det ∈ ({1, -1} : Set ℤ) := by
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype A).mp hA n b id
  rw [← hs] at hb ⊢
  cases s with
  | zero => exact (hb rfl).elim
  | pos => exact Or.inl rfl
  | neg => exact Or.inr rfl

/-- Every nonsingular `n × n` row submatrix of a totally unimodular integer matrix has unit
determinant in `ℤ`. -/
theorem IsTotallyUnimodular.isUnit_det_submatrix {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : n → m} (hb : (A.submatrix b id).det ≠ 0) :
    IsUnit (A.submatrix b id).det :=
  Int.isUnit_iff.mpr (IsTotallyUnimodular.det_submatrix_mem hA hb)

/-- **Schrijver's basis-pivot characterization of total unimodularity.** Let `A : Matrix m n ℤ`
admit at least one nonsingular `n × n` row submatrix (`∃ b₀, (A.submatrix b₀ id).det ≠ 0`). Then
the following are equivalent:
1. Every nonsingular `n × n` row submatrix of `A` generates `Submodule.span ℤ (Set.range A.row)`.
2. For every nonsingular `b : n → m`, every entry of
   `rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b` lies in `Set.range (Int.cast : ℤ → ℚ)`.
3. For every nonsingular `b : n → m`, `rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b` lifts to a
   totally unimodular integer matrix `M : Matrix m n ℤ`.
4. `A = M * U` for some totally unimodular `M : Matrix m n ℤ` and nonsingular `U : Matrix n n ℤ`. -/
theorem schrijver_basisPivot_tfae {A : Matrix m n ℤ}
    (hA : ∃ b₀ : n → m, (A.submatrix b₀ id).det ≠ 0) :
    List.TFAE
      [∀ b : n → m, (A.submatrix b id).det ≠ 0 →
          Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row),
       ∀ b : n → m, (A.submatrix b id).det ≠ 0 →
          ∀ i : m, ∀ j : n,
            rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b i j ∈ Set.range (Int.cast : ℤ → ℚ),
       ∀ b : n → m, (A.submatrix b id).det ≠ 0 →
          ∃ M : Matrix m n ℤ, M.IsTotallyUnimodular ∧
            M.map (Int.cast : ℤ → ℚ) = rowBasisPivot (A.map (Int.cast : ℤ → ℚ)) b,
       ∃ (M : Matrix m n ℤ) (U : Matrix n n ℤ),
          M.IsTotallyUnimodular ∧ U.det ≠ 0 ∧ A = M * U] := by
  tfae_have 1 ↔ 2 := forall_span_eq_iff_forall_rowBasisPivot_mem_range A
  tfae_have 2 ↔ 3 := forall_rowBasisPivot_mem_range_iff_forall_exists_isTotallyUnimodular A
  tfae_have 3 → 4 := by
    intro h3
    obtain ⟨b₀, hb₀⟩ := hA
    obtain ⟨M, hMTU, hMmap⟩ := h3 b₀ hb₀
    refine ⟨M, A.submatrix b₀ id, hMTU, hb₀, ?_⟩
    apply eq_of_map_intCast_eq (K := ℚ)
    have hb₀Q : ((A.map (Int.cast : ℤ → ℚ)).submatrix b₀ id).det ≠ 0 := by
      rw [det_submatrix_map_intCast]
      exact Int.cast_ne_zero.mpr hb₀
    rw [map_intCast_mul M (A.submatrix b₀ id), hMmap]
    exact (rowBasisPivot_mul_submatrix (A := A.map (Int.cast : ℤ → ℚ)) hb₀Q).symm
  tfae_have 4 → 2 := by
    rintro ⟨M, U, hMTU, hU, rfl⟩ b hb i j
    have hsub : (M * U).submatrix b id = M.submatrix b id * U := by
      ext r c
      simp [Matrix.mul_apply]
    have hMb_ne : (M.submatrix b id).det ≠ 0 := by
      rw [hsub, det_mul] at hb
      exact left_ne_zero_of_mul hb
    have hMb_unit : IsUnit (M.submatrix b id).det :=
      IsTotallyUnimodular.isUnit_det_submatrix hMTU hMb_ne
    have hUQ : (U.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      rw [det_map_intCast]
      exact Int.cast_ne_zero.mpr hU
    have hpiv : rowBasisPivot ((M * U).map (Int.cast : ℤ → ℚ)) b =
        (rowBasisPivot M b).map (Int.cast : ℤ → ℚ) := by
      have hmap_piv := map_rowBasisPivot_of_isUnit hMb_unit (Int.castRingHom ℚ)
      simp only [Int.coe_castRingHom] at hmap_piv
      rw [map_intCast_mul, rowBasisPivot_mul_right _ hUQ b, hmap_piv]
    exact ⟨rowBasisPivot M b i j, congrArg (fun N ↦ N i j) hpiv.symm⟩
  tfae_finish

/-- **Identity-submatrix criterion for total unimodularity.** If an integer matrix `A` contains the
`n × n` identity matrix on some row selection `b₀` and every nonsingular `n × n` row submatrix of
`A` spans `Submodule.span ℤ (Set.range A.row)` over `ℤ`, then `A` is totally unimodular. -/
theorem isTotallyUnimodular_of_submatrix_eq_one_of_forall_span_eq {A : Matrix m n ℤ} {b₀ : n → m}
    (hb₀ : A.submatrix b₀ id = 1)
    (hspan : ∀ b : n → m, (A.submatrix b id).det ≠ 0 →
      Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row)) :
    A.IsTotallyUnimodular := by
  have hb₀_ne : (A.submatrix b₀ id).det ≠ 0 := by
    rw [hb₀, det_one]
    exact one_ne_zero
  obtain ⟨M, hMTU, hMmap⟩ :=
    (forall_span_eq_iff_forall_exists_isTotallyUnimodular A).mp hspan b₀ hb₀_ne
  have hb₀Q : (A.map (Int.cast : ℤ → ℚ)).submatrix b₀ id = 1 := by
    change (A.submatrix b₀ id).map (Int.cast : ℤ → ℚ) = 1
    rw [hb₀]
    ext i j
    simp [Matrix.one_apply]
  have hMA : M = A :=
    eq_of_map_intCast_eq (K := ℚ) (hMmap.trans (rowBasisPivot_eq_self_of_submatrix_eq_one hb₀Q))
  exact hMA ▸ hMTU

/-- **Common `ℤ`-lattice property of totally unimodular matrices.** If `A : Matrix m n ℤ` is
totally unimodular, then every nonsingular `n × n` row submatrix of `A` generates the full `ℤ`-row
lattice `Submodule.span ℤ (Set.range A.row)`. -/
theorem IsTotallyUnimodular.span_row_submatrix_eq {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : n → m} (hb : (A.submatrix b id).det ≠ 0) :
    Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row) := by
  rw [← rowBasisPivot_intCast_mem_range_iff_span_eq hb]
  intro i j
  have hmap := map_rowBasisPivot_of_isUnit (IsTotallyUnimodular.isUnit_det_submatrix hA hb)
    (Int.castRingHom ℚ)
  simp only [Int.coe_castRingHom] at hmap
  exact ⟨rowBasisPivot A b i j, congrArg (fun N ↦ N i j) hmap⟩

/-- **Pivot closure of totally unimodular integer matrices.** For any totally unimodular integer
matrix `A : Matrix m n ℤ` and any row selection `b : n → m`, `rowBasisPivot A b` is totally
unimodular. -/
theorem IsTotallyUnimodular.rowBasisPivot {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : n → m) :
    (PaperLib.Matrix.rowBasisPivot A b).IsTotallyUnimodular := by
  by_cases hb : (A.submatrix b id).det = 0
  · rw [rowBasisPivot_of_not_isUnit (by simp [hb])]
    intro k f g _ _
    cases k with
    | zero => exact ⟨1, by simp⟩
    | succ k => exact ⟨0, by simp⟩
  · have hspan : ∀ b' : n → m, (A.submatrix b' id).det ≠ 0 →
        Submodule.span ℤ (Set.range fun j ↦ A.row (b' j)) = Submodule.span ℤ (Set.range A.row) :=
      fun _ hb' ↦ IsTotallyUnimodular.span_row_submatrix_eq hA hb'
    obtain ⟨M, hMTU, hMmap⟩ :=
      (forall_span_eq_iff_forall_exists_isTotallyUnimodular A).mp hspan b hb
    have hAmap := map_rowBasisPivot_of_isUnit (IsTotallyUnimodular.isUnit_det_submatrix hA hb)
      (Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hAmap
    exact eq_of_map_intCast_eq (K := ℚ) (hMmap.trans hAmap.symm) ▸ hMTU

/-- Exact two-way characterization for integer matrices carrying an embedded identity submatrix:
`A` is totally unimodular if and only if every nonsingular `n × n` row submatrix spans the full
`ℤ`-row lattice of `A`. -/
theorem isTotallyUnimodular_iff_forall_span_eq_of_submatrix_eq_one {A : Matrix m n ℤ} {b₀ : n → m}
    (hb₀ : A.submatrix b₀ id = 1) :
    A.IsTotallyUnimodular ↔
      ∀ b : n → m, (A.submatrix b id).det ≠ 0 →
        Submodule.span ℤ (Set.range fun j ↦ A.row (b j)) = Submodule.span ℤ (Set.range A.row) :=
  ⟨fun hA _ hb ↦ IsTotallyUnimodular.span_row_submatrix_eq hA hb,
   isTotallyUnimodular_of_submatrix_eq_one_of_forall_span_eq hb₀⟩

end SchrijverBasisPivot

/-! ### Cauchy–Binet / Plücker basis-count formula for totally unimodular matrices -/

section CauchyBinetBasisCount

/-- Every squared Plücker coordinate of the rows of a totally unimodular integer matrix lies in
`{0, 1}`, equal to `1` precisely when the Plücker coordinate is nonzero. -/
theorem IsTotallyUnimodular.plucker_sq_eq_ite {ι : Type*} [LinearOrder ι] {p : ℕ}
    {B : Matrix (Fin p) ι ℤ} (hB : B.IsTotallyUnimodular) (t : Set.powersetCard ι p) :
    TauCeti.plucker B.row t ^ 2 = if TauCeti.plucker B.row t ≠ 0 then 1 else 0 := by
  have hmem : TauCeti.plucker B.row t ∈ Set.range (SignType.cast : SignType → ℤ) := by
    rw [TauCeti.plucker_apply]
    exact (isTotallyUnimodular_iff B).mp hB p id (Set.powersetCard.ofFinEmbEquiv.symm t)
  obtain ⟨s, hs⟩ := hmem
  rw [← hs]
  cases s <;> decide

/-- For a totally unimodular matrix `B : Matrix (Fin p) ι ℤ`, the Gram determinant `(B * Bᵀ).det`
counts the `p`-element column subsets with nonzero Plücker coordinate. -/
theorem IsTotallyUnimodular.det_mul_transpose_eq_card_plucker_ne_zero {ι : Type*} [LinearOrder ι]
    [Fintype ι] {p : ℕ} {B : Matrix (Fin p) ι ℤ} (hB : B.IsTotallyUnimodular) :
    (B * Bᵀ).det =
      ((Finset.univ.filter fun t : Set.powersetCard ι p ↦
        TauCeti.plucker B.row t ≠ 0).card : ℤ) := by
  classical
  rw [det_mul_transpose_eq_sum_plucker_sq]
  simp_rw [IsTotallyUnimodular.plucker_sq_eq_ite hB, Finset.sum_boole]

/-- **Cauchy–Binet / Plücker basis-count formula over any characteristic-zero field (`Finset`
form).** For a totally unimodular integer matrix `A : Matrix m n ℤ`, `(Aᵀ * A).det` equals the
number of row subsets `s : Finset m` of cardinality `Fintype.card n` whose rows are `K`-linearly
independent. -/
theorem IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn_field
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (K : Type*) [Field K] [CharZero K]
    {A : Matrix m n ℤ}
    [DecidablePred fun s : Finset m ↦ LinearIndepOn K (fun i j ↦ (A i j : K)) (s : Set m)]
    (hA : A.IsTotallyUnimodular) :
    (Aᵀ * A).det =
      ((Finset.univ.filter fun s : Finset m ↦
        s.card = Fintype.card n ∧
          LinearIndepOn K (fun i j ↦ (A i j : K)) (s : Set m)).card : ℤ) := by
  set p := Fintype.card n
  set q := Fintype.card m
  let eₙ : n ≃ Fin p := Fintype.equivFin n
  let eₘ : m ≃ Fin q := Fintype.equivFin m
  let B : Matrix (Fin p) (Fin q) ℤ := Aᵀ.submatrix eₙ.symm eₘ.symm
  have hB : B.IsTotallyUnimodular := hA.transpose.submatrix _ _
  have hgram : Aᵀ * A = (B * Bᵀ).submatrix eₙ eₙ := by
    ext j₁ j₂
    simp only [B, submatrix_apply, Matrix.mul_apply, transpose_apply, Equiv.symm_apply_apply]
    exact (Equiv.sum_comp eₘ.symm fun i ↦ A i j₁ * A i j₂).symm
  have hrange_of (t : Set.powersetCard (Fin q) p) :
      Set.range (((Set.powersetCard.ofFinEmbEquiv.symm t).toEmbedding).trans
        eₘ.symm.toEmbedding) = ((t.1.map eₘ.symm.toEmbedding : Finset m) : Set m) := by
    let φ := (Set.powersetCard.ofFinEmbEquiv.symm t).toEmbedding
    ext i
    simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Finset.coe_map, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨φ r, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (φ r)).mp ⟨r, rfl⟩,
        rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mpr hx
      exact ⟨r, congrArg eₘ.symm hr⟩
  rw [hgram, det_submatrix_equiv_self eₙ,
    IsTotallyUnimodular.det_mul_transpose_eq_card_plucker_ne_zero hB]
  congr 1
  refine Finset.card_bij
    (fun (t : Set.powersetCard (Fin q) p) _ ↦ t.1.map eₘ.symm.toEmbedding)
    (fun t ht ↦ ?_)
    (fun t₁ _ t₂ _ hmap ↦ Subtype.ext (Finset.map_injective eₘ.symm.toEmbedding hmap))
    (fun s hs ↦ ?_)
  · have ht_ne : TauCeti.plucker B.row t ≠ 0 := (Finset.mem_filter.mp ht).2
    let ψ : Fin p ↪ m :=
      ((Set.powersetCard.ofFinEmbEquiv.symm t).toEmbedding).trans eₘ.symm.toEmbedding
    let s : Finset m := t.1.map eₘ.symm.toEmbedding
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp, ?_⟩
    have hdetZ : (A.submatrix ψ eₙ.symm).det ≠ 0 := by
      have hpl : TauCeti.plucker B.row t = ((A.submatrix ψ eₙ.symm)ᵀ).det := by
        rw [TauCeti.plucker_apply]
        rfl
      rwa [hpl, det_transpose] at ht_ne
    have hdetK : ((A.map (Int.cast : ℤ → K)).submatrix ψ eₙ.symm).det ≠ 0 := by
      have hd : ((A.map (Int.cast : ℤ → K)).submatrix ψ eₙ.symm).det =
          ((A.submatrix ψ eₙ.symm).det : K) := det_map_intCast (K := K) (A.submatrix ψ eₙ.symm)
      exact hd ▸ Int.cast_ne_zero.mpr hdetZ
    have hli_sub : LinearIndependent K ((A.map (Int.cast : ℤ → K)).submatrix ψ id).row := by
      rw [linearIndependent_row_iff_exists_det_submatrix_ne_zero]
      exact ⟨eₙ.symm.toEmbedding, by simpa using hdetK⟩
    let es : Fin p ≃ (s : Set m) :=
      (Equiv.ofInjective ψ ψ.injective).trans (Set.equivOfEq (hrange_of t))
    have hcomp : (fun (x : (s : Set m)) j ↦ (A x.1 j : K)) ∘ es =
        ((A.map (Int.cast : ℤ → K)).submatrix ψ id).row := rfl
    exact (linearIndependent_equiv es).mp (hcomp ▸ hli_sub)
  · obtain ⟨_, hcard, hli⟩ := Finset.mem_filter.mp hs
    have hcard_map : (s.map eₘ.toEmbedding).card = p := by simp [hcard]
    let t : Set.powersetCard (Fin q) p := Set.powersetCard.ofCard hcard_map
    have hts : t.1.map eₘ.symm.toEmbedding = s := by
      ext i
      simp [t]
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hts⟩
    let ψ : Fin p ↪ m :=
      ((Set.powersetCard.ofFinEmbEquiv.symm t).toEmbedding).trans eₘ.symm.toEmbedding
    have hrange : Set.range ψ = (s : Set m) := by
      rw [← hts]
      exact hrange_of t
    let es : Fin p ≃ (s : Set m) :=
      (Equiv.ofInjective ψ ψ.injective).trans (Set.equivOfEq hrange)
    have hli_sub : LinearIndependent K ((A.map (Int.cast : ℤ → K)).submatrix ψ id).row := by
      have hcomp : (fun (x : (s : Set m)) j ↦ (A x.1 j : K)) ∘ es =
          ((A.map (Int.cast : ℤ → K)).submatrix ψ id).row := rfl
      exact hcomp ▸ (linearIndependent_equiv es).mpr hli
    obtain ⟨cEmb, hcEmb⟩ :=
      (linearIndependent_row_iff_exists_det_submatrix_ne_zero
        (A := (A.map (Int.cast : ℤ → K)).submatrix ψ id)).mp hli_sub
    let cEq : Fin p ≃ n := Equiv.ofBijective cEmb
      ((Fintype.bijective_iff_injective_and_card cEmb).mpr ⟨cEmb.injective, by simp [p]⟩)
    let σ : Equiv.Perm (Fin p) := eₙ.symm.trans cEq.symm
    have hcEq (x : n) : cEmb (cEq.symm x) = x := cEq.apply_symm_apply x
    have hperm : (A.map (Int.cast : ℤ → K)).submatrix ψ eₙ.symm =
        ((A.map (Int.cast : ℤ → K)).submatrix ψ cEmb).submatrix id σ := by
      ext r c
      simp [σ, hcEq]
    have hdetK : ((A.map (Int.cast : ℤ → K)).submatrix ψ eₙ.symm).det ≠ 0 := by
      rw [hperm, det_permute']
      refine mul_ne_zero ?_ (by simpa using hcEmb)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hdetZ : (A.submatrix ψ eₙ.symm).det ≠ 0 := by
      intro h0
      have hd : ((A.map (Int.cast : ℤ → K)).submatrix ψ eₙ.symm).det =
          ((A.submatrix ψ eₙ.symm).det : K) := det_map_intCast (K := K) (A.submatrix ψ eₙ.symm)
      exact hdetK (by simp [hd, h0])
    have hpl : TauCeti.plucker B.row t = ((A.submatrix ψ eₙ.symm)ᵀ).det := by
      rw [TauCeti.plucker_apply]
      rfl
    rwa [hpl, det_transpose]

/-- **Cauchy–Binet / Plücker basis-count formula for totally unimodular matrices.** For a totally
unimodular integer matrix `A : Matrix m n ℤ`, `(Aᵀ * A).det` equals the number of row subsets
`s : Finset m` of cardinality `Fintype.card n` whose rows are `ℝ`-linearly independent. -/
theorem IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℤ}
    [DecidablePred fun s : Finset m ↦ LinearIndepOn ℝ (fun i j ↦ (A i j : ℝ)) (s : Set m)]
    (hA : A.IsTotallyUnimodular) :
    (Aᵀ * A).det =
      ((Finset.univ.filter fun s : Finset m ↦
        s.card = Fintype.card n ∧
          LinearIndepOn ℝ (fun i j ↦ (A i j : ℝ)) (s : Set m)).card : ℤ) :=
  IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn_field ℝ hA

/-- Decidability-free `Nat.card` form of the Cauchy–Binet / Plücker basis-count formula for totally
unimodular integer matrices. -/
theorem IsTotallyUnimodular.det_transpose_mul_self_eq_natCard_linearIndepOn
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) :
    (Aᵀ * A).det =
      (Nat.card {s : Finset m // s.card = Fintype.card n ∧
        LinearIndepOn ℝ (fun i j ↦ (A i j : ℝ)) (s : Set m)} : ℤ) := by
  classical
  rw [IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn hA,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

end CauchyBinetBasisCount

/-! ### Concrete nontrivial positive and sharpness witnesses -/

section Examples

/-- The `3 × 2` full-column-rank integer triad matrix `[[1, 0], [0, 1], [1, 1]]`, defined via
`Matrix.of`. -/
def triadBasisMatrix : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 1 | 2, 1 => 1

/-- The top two rows (`Fin.castSucc : Fin 2 → Fin 3`) of `triadBasisMatrix` form the `2 × 2`
identity matrix. -/
@[simp]
theorem triadBasisMatrix_submatrix_castSucc :
    triadBasisMatrix.submatrix Fin.castSucc id = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The rows of `triadBasisMatrix` span the full lattice `Fin 2 → ℤ`. -/
theorem span_row_triadBasisMatrix :
    Submodule.span ℤ (Set.range triadBasisMatrix.row) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • triadBasisMatrix.row 0 + v 1 • triadBasisMatrix.row 1 := by
    ext j
    fin_cases j <;> simp [triadBasisMatrix]
  rw [hv]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Every `2`-element subset of rows of `triadBasisMatrix` spans the entire `ℤ`-lattice `⊤`. -/
theorem span_row_triadBasisMatrix_finset_eq_top {s : Finset (Fin 3)} (hs : s.card = 2) :
    Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) = ⊤ := by
  have hcompl : (sᶜ : Finset (Fin 3)).card = 1 := by
    have htot := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at htot
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
  have hs_eq : s = {k}ᶜ := by rw [← hk, compl_compl]
  rw [eq_top_iff]
  intro v _
  fin_cases k
  · have h1 : triadBasisMatrix.row 1 ∈
        Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) :=
      Submodule.subset_span ⟨1, by simp [hs_eq], rfl⟩
    have h2 : triadBasisMatrix.row 2 ∈
        Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) :=
      Submodule.subset_span ⟨2, by simp [hs_eq], rfl⟩
    have hv : v = v 0 • triadBasisMatrix.row 2 + (v 1 - v 0) • triadBasisMatrix.row 1 := by
      ext j
      fin_cases j <;> simp [triadBasisMatrix]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)
  · have h0 : triadBasisMatrix.row 0 ∈
        Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) :=
      Submodule.subset_span ⟨0, by simp [hs_eq], rfl⟩
    have h2 : triadBasisMatrix.row 2 ∈
        Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) :=
      Submodule.subset_span ⟨2, by simp [hs_eq], rfl⟩
    have hv : v = (v 0 - v 1) • triadBasisMatrix.row 0 + v 1 • triadBasisMatrix.row 2 := by
      ext j
      fin_cases j <;> simp [triadBasisMatrix]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h2)
  · have h0 : triadBasisMatrix.row 0 ∈
        Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) :=
      Submodule.subset_span ⟨0, by simp [hs_eq], rfl⟩
    have h1 : triadBasisMatrix.row 1 ∈
        Submodule.span ℤ (triadBasisMatrix.row '' (s : Set (Fin 3))) :=
      Submodule.subset_span ⟨1, by simp [hs_eq], rfl⟩
    have hv : v = v 0 • triadBasisMatrix.row 0 + v 1 • triadBasisMatrix.row 1 := by
      ext j
      fin_cases j <;> simp [triadBasisMatrix]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- Positive witness: `triadBasisMatrix` is totally unimodular, proved directly via the
identity-submatrix lattice-span criterion. -/
theorem isTotallyUnimodular_triadBasisMatrix :
    triadBasisMatrix.IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_submatrix_eq_one_of_forall_span_eq
    triadBasisMatrix_submatrix_castSucc fun b hb ↦ ?_
  have hinj : Function.Injective b := by
    intro j₁ j₂ hbj
    by_contra hne
    exact hb (det_zero_of_row_eq hne (by ext k; simp [hbj]))
  let s : Finset (Fin 3) := Finset.univ.image b
  have hs_card : s.card = 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hrange : (Set.range fun j ↦ triadBasisMatrix.row (b j)) =
      triadBasisMatrix.row '' (s : Set (Fin 3)) := by
    ext v
    simp [s]
  rw [hrange, span_row_triadBasisMatrix_finset_eq_top hs_card, span_row_triadBasisMatrix]

/-- Positive Gram-determinant witness: `(triadBasisMatrixᵀ * triadBasisMatrix).det = 3`. -/
theorem det_transpose_mul_self_triadBasisMatrix :
    (triadBasisMatrixᵀ * triadBasisMatrix).det = 3 := by
  decide

/-- All `3` two-element row subsets of `triadBasisMatrix` are `ℝ`-linearly independent, matching
`(triadBasisMatrixᵀ * triadBasisMatrix).det = 3` via the Cauchy–Binet basis-count formula. -/
theorem card_linearIndepOn_triadBasisMatrix
    [DecidablePred fun s : Finset (Fin 3) ↦
      LinearIndepOn ℝ (fun i j ↦ (triadBasisMatrix i j : ℝ)) (s : Set (Fin 3))] :
    (Finset.univ.filter fun s : Finset (Fin 3) ↦
      s.card = 2 ∧
        LinearIndepOn ℝ (fun i j ↦ (triadBasisMatrix i j : ℝ)) (s : Set (Fin 3))).card = 3 := by
  have h := IsTotallyUnimodular.det_transpose_mul_self_eq_card_linearIndepOn
    isTotallyUnimodular_triadBasisMatrix
  rw [det_transpose_mul_self_triadBasisMatrix, Fintype.card_fin] at h
  exact Int.ofNat_inj.mp h.symm

/-- The `2 × 2` integer Hadamard matrix `[[1, 1], [1, -1]]`, defined via `Matrix.of`. -/
def hadamardTwoInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 1 | 1, 1 => -1

/-- Every entry of `hadamardTwoInt` lies in `{-1, 0, 1}` (`Set.range SignType.cast`). -/
theorem hadamardTwoInt_apply_mem_range_sign (i j : Fin 2) :
    hadamardTwoInt i j ∈ Set.range (SignType.cast : SignType → ℤ) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩

/-- `hadamardTwoInt` is nonsingular with determinant `-2`. -/
@[simp]
theorem det_hadamardTwoInt : hadamardTwoInt.det = -2 := by
  decide

/-- The standard basis vector `(1, 0)` does not lie in the `ℤ`-row span of `hadamardTwoInt`, since
every integer row combination `(x, y)` satisfies `2 ∣ (x + y)`. -/
theorem single_zero_notMem_span_row_hadamardTwoInt :
    Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1 ∉ Submodule.span ℤ (Set.range hadamardTwoInt.row) := by
  have hparity : ∀ v ∈ Submodule.span ℤ (Set.range hadamardTwoInt.row),
      (2 : ℤ) ∣ (v 0 + v 1) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
    | zero => exact ⟨0, by decide⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a, ha⟩ := ihx
      obtain ⟨b, hb⟩ := ihy
      simp only [Pi.add_apply]
      exact ⟨a + b, by omega⟩
    | smul r x _ ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨r * a, ?_⟩
      have hsum : (r • x) 0 + (r • x) 1 = r * (x 0 + x 1) := by simp [mul_add]
      rw [hsum, ha]
      ring
  intro hmem
  obtain ⟨a, ha⟩ := hparity _ hmem
  have h1 : (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1) 0 +
      (Pi.single (M := fun _ : Fin 2 ↦ ℤ) 0 1) 1 = 1 := by decide
  omega

/-- Negative witness: `hadamardTwoInt` has full rank over `ℚ` and entries in `{-1, 0, 1}`, yet its
rows fail to generate the standard `ℤ`-lattice `⊤`. -/
theorem span_row_hadamardTwoInt_ne_top :
    Submodule.span ℤ (Set.range hadamardTwoInt.row) ≠ ⊤ := by
  intro htop
  exact single_zero_notMem_span_row_hadamardTwoInt (htop ▸ trivial)

/-- Sharpness witness: `hadamardTwoInt` is not totally unimodular despite having all entries in
`{-1, 0, 1}`. -/
theorem not_isTotallyUnimodular_hadamardTwoInt :
    ¬ hadamardTwoInt.IsTotallyUnimodular := by
  intro htu
  have hmem := IsTotallyUnimodular.det_submatrix_mem htu (b := id) (by simp)
  simp at hmem

/-- Sharpness witness for the identity-submatrix TU criterion: stacking the `2 × 2` identity matrix
above `hadamardTwoInt` yields an integer matrix with entries in `{-1, 0, 1}` and an embedded
identity submatrix (`Sum.inl`) that violates common `ℤ`-row-span equality at the nonsingular
basis `Sum.inr` (`det = -2 ≠ 0`). -/
theorem not_forall_span_eq_fromRows_one_hadamardTwoInt :
    let A := Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℤ) hadamardTwoInt
    A.submatrix Sum.inl id = 1 ∧
      (A.submatrix Sum.inr id).det ≠ 0 ∧
      Submodule.span ℤ (Set.range fun j ↦ A.row (Sum.inr j)) ≠
        Submodule.span ℤ (Set.range A.row) := by
  refine ⟨rfl, ?_, ?_⟩
  · change hadamardTwoInt.det ≠ 0
    decide
  · let A := Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℤ) hadamardTwoInt
    have htop : Submodule.span ℤ (Set.range A.row) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • A.row (Sum.inl 0) + v 1 • A.row (Sum.inl 1) := by
        ext j
        fin_cases j <;> simp [A]
      rw [hv]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 1, rfl⟩))
    have hinr : (Set.range fun j ↦ A.row (Sum.inr j)) = Set.range hadamardTwoInt.row := rfl
    rw [hinr, htop]
    exact span_row_hadamardTwoInt_ne_top

end Examples

end PaperLib.Matrix
