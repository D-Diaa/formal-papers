module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Smallest Singular Values, Inverse Operator Norms, and Orthonormal Submatrix Preliminaries

For real square matrices `Q : Matrix (Fin k) (Fin k) ℝ`, this module develops general
interfaces connecting the smallest singular value `matrixSingularValue Q (k - 1)`, invertibility,
the inverse Euclidean `ℓ²` operator norm `‖Q⁻¹‖`, and the smallest Gram eigenvalue
`IsHermitian.minEigenvalue`, together with orthogonal/row-permutation invariance,
supermultiplicative product and nonnegative diagonal formulas for the smallest singular value,
`2 × 2` Gram eigenvalue trace–determinant characterizations, and a `Fin 2` strict product witness.

## Main results

- `PaperLib.Matrix.isUnit_iff_pos_matrixSingularValue_last`,
  `PaperLib.Matrix.l2_opNorm_inv_eq_inv_matrixSingularValue_last`,
  `PaperLib.Matrix.isUnit_and_l2_opNorm_inv_le_iff_le_matrixSingularValue_last`,
  `PaperLib.Matrix.matrixSingularValue_last_sq_eq_minEigenvalue_conjTranspose_mul_self`,
  `PaperLib.Matrix.matrixSingularValue_last_sq_eq_minEigenvalue_mul_conjTranspose_self`,
  `PaperLib.Matrix.isUnit_and_l2_opNorm_inv_le_sqrt_iff_inv_le_minEigenvalue`,
  `PaperLib.Matrix.minEigenvalue_mul_transpose_self_eq`: smallest singular value, inverse Euclidean
  operator norm, and Gram minimum eigenvalue equivalences.
- `PaperLib.Matrix.minEigenvalue_mul_conjTranspose_self_fin_two`,
  `PaperLib.Matrix.det_sq_div_trace_le_minEigenvalue_mul_conjTranspose_self`,
  `PaperLib.Matrix.minEigenvalue_mul_conjTranspose_self_le_two_mul_det_sq_div_trace`: `2 × 2` real
  Gram minimum-eigenvalue formula and trace–determinant sandwiches.
- `PaperLib.Matrix.submatrix_comp_perm_eq_permMatrix_mul`,
  `PaperLib.Matrix.isUnit_orthogonal_mul_iff`, `PaperLib.Matrix.isUnit_mul_orthogonal_iff`,
  `PaperLib.Matrix.l2_opNorm_inv_orthogonal_mul`, `PaperLib.Matrix.l2_opNorm_inv_mul_orthogonal`,
  `PaperLib.Matrix.isUnit_and_l2_opNorm_inv_le_submatrix_comp_perm_iff`: orthogonal and
  row-permutation invariance of invertibility and inverse Euclidean operator norm.
- `PaperLib.Matrix.matrixSingularValue_last_mul_ge`,
  `PaperLib.Matrix.matrixSingularValue_diagonal_last_of_nonneg`,
  `PaperLib.Matrix.matrixSingularValue_diagonal_fin_two`,
  `PaperLib.Matrix.exists_fin_two_matrixSingularValue_last_mul_strict_gt`: smallest singular values
  of products and nonnegative diagonals, and a concrete `Fin 2` strict product witness.

## References

- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (`doi:10.56021/9781421407944`).
- S. A. Goreinov, E. E. Tyrtyshnikov, and N. L. Zamarashkin, "A theory of pseudoskeleton
  approximations", *Linear Algebra Appl.* 261 (1997), 1–21 (`doi:10.1016/s0024-3795(96)00301-1`).
- M. Gu and S. C. Eisenstat, "Efficient Algorithms for Computing a Strong Rank-Revealing QR
  Factorization", *SIAM J. Sci. Comput.* 17(4) (1996), 848–869 (`doi:10.1137/0917055`).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Smallest Singular Value, Inverse `ℓ²` Operator Norm, and Gram Eigenvalues -/

section SmallestSingularValue

variable {k : ℕ} [NeZero k]

/-- A real `k × k` matrix (`k ≠ 0`) is invertible if and only if its smallest singular value
`matrixSingularValue Q (k - 1)` is strictly positive. -/
theorem isUnit_iff_pos_matrixSingularValue_last (Q : Matrix (Fin k) (Fin k) ℝ) :
    IsUnit Q ↔ 0 < matrixSingularValue Q (k - 1) := by
  constructor
  · intro hQ
    rw [matrixSingularValue_eq_singularValues]
    exact singularValues_pred_pos_of_isUnit hQ
  · intro hpos
    rw [matrixSingularValue_eq_singularValues,
      LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Q.rank_eq_finrank_range_toEuclideanLin] at hpos
    have hle : Q.rank ≤ k := by simpa only [Fintype.card_fin] using Q.rank_le_card_width
    have hk : 0 < k := NeZero.pos k
    have hcard : Q.rank = Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      omega
    exact Matrix.mulVec_injective_iff_isUnit.mp (Q.rank_eq_card_iff_mulVec_injective.mp hcard)

/-- For an invertible real `k × k` matrix (`k ≠ 0`), `‖Q⁻¹‖` equals the reciprocal of the
smallest singular value `matrixSingularValue Q (k - 1)`. -/
theorem l2_opNorm_inv_eq_inv_matrixSingularValue_last {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : IsUnit Q) : ‖Q⁻¹‖ = (matrixSingularValue Q (k - 1))⁻¹ := by
  rw [matrixSingularValue_eq_singularValues]
  exact l2_opNorm_inv_eq_inv_singularValues_pred hQ

/-- For `Q : Matrix (Fin k) (Fin k) ℝ` (`k ≠ 0`) and `0 < C`, `IsUnit Q ∧ ‖Q⁻¹‖ ≤ C` is
equivalent to `C⁻¹ ≤ matrixSingularValue Q (k - 1)`. -/
theorem isUnit_and_l2_opNorm_inv_le_iff_le_matrixSingularValue_last
    (Q : Matrix (Fin k) (Fin k) ℝ) {C : ℝ} (hC : 0 < C) :
    (IsUnit Q ∧ ‖Q⁻¹‖ ≤ C) ↔ C⁻¹ ≤ matrixSingularValue Q (k - 1) := by
  constructor
  · rintro ⟨hQ, hnorm⟩
    have hpos : 0 < matrixSingularValue Q (k - 1) :=
      (isUnit_iff_pos_matrixSingularValue_last Q).mp hQ
    rw [l2_opNorm_inv_eq_inv_matrixSingularValue_last hQ] at hnorm
    exact (inv_le_comm₀ hpos hC).mp hnorm
  · intro hσ
    have hpos : 0 < matrixSingularValue Q (k - 1) := (inv_pos.mpr hC).trans_le hσ
    have hQ : IsUnit Q := (isUnit_iff_pos_matrixSingularValue_last Q).mpr hpos
    refine ⟨hQ, ?_⟩
    rw [l2_opNorm_inv_eq_inv_matrixSingularValue_last hQ]
    exact (inv_le_comm₀ hC hpos).mp hσ

/-- For `Q : Matrix (Fin k) (Fin k) ℝ` (`k ≠ 0`), the squared smallest singular value equals
the smallest eigenvalue of `Qᴴ * Q`. -/
theorem matrixSingularValue_last_sq_eq_minEigenvalue_conjTranspose_mul_self
    (Q : Matrix (Fin k) (Fin k) ℝ) :
    matrixSingularValue Q (k - 1) ^ 2 = (isHermitian_conjTranspose_mul_self Q).minEigenvalue := by
  have hk : 0 < k := NeZero.pos k
  have hlt : k - 1 < k := Nat.sub_lt hk Nat.one_pos
  have hdim_k : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hdim_card : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Fintype.card (Fin k) :=
    finrank_euclideanSpace
  have heq : toEuclideanLin (Qᴴ * Q) =
      LinearMap.adjoint (toEuclideanLin Q) ∘ₗ toEuclideanLin Q := by
    rw [toEuclideanLin, toLpLin_mul_same, ← toEuclideanLin_conjTranspose_eq_adjoint]
  have hcong :
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self Q)).eigenvalues
        hdim_card =
      (toEuclideanLin Q).isSymmetric_adjoint_comp_self.eigenvalues hdim_card :=
    LinearMap.IsSymmetric.eigenvalues_congr heq _ _ hdim_card
  have hcast : (toEuclideanLin Q).isSymmetric_adjoint_comp_self.eigenvalues hdim_card
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (toEuclideanLin Q).isSymmetric_adjoint_comp_self.eigenvalues hdim_k ⟨k - 1, hlt⟩ := by
    rw [LinearMap.IsSymmetric.eigenvalues_cast _ hdim_card hdim_k (Fintype.card_fin k)]
    congr 1
    ext
    simp [Fintype.card_fin]
  rw [matrixSingularValue_eq_singularValues,
    LinearMap.sq_singularValues_of_lt (toEuclideanLin Q) hdim_k hlt,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  change (toEuclideanLin Q).isSymmetric_adjoint_comp_self.eigenvalues hdim_k ⟨k - 1, hlt⟩ =
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self Q)).eigenvalues
      hdim_card ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hcong, hcast]

/-- For `Q : Matrix (Fin k) (Fin k) ℝ` (`k ≠ 0`), the squared smallest singular value equals
the smallest eigenvalue of `Q * Qᴴ`. -/
theorem matrixSingularValue_last_sq_eq_minEigenvalue_mul_conjTranspose_self
    (Q : Matrix (Fin k) (Fin k) ℝ) :
    matrixSingularValue Q (k - 1) ^ 2 = (isHermitian_mul_conjTranspose_self Q).minEigenvalue := by
  have hsq := matrixSingularValue_last_sq_eq_minEigenvalue_conjTranspose_mul_self Qᵀ
  rw [matrixSingularValue_transpose] at hsq
  refine hsq.trans (IsHermitian.minEigenvalue_congr ?_ _ _)
  simp [conjTranspose_eq_transpose_of_trivial]

/-- For `Q : Matrix (Fin k) (Fin k) ℝ` (`k ≠ 0`) and `0 < n`, `IsUnit Q ∧ ‖Q⁻¹‖ ≤ Real.sqrt n`
is equivalent to `(n : ℝ)⁻¹ ≤ (isHermitian_mul_conjTranspose_self Q).minEigenvalue`. -/
theorem isUnit_and_l2_opNorm_inv_le_sqrt_iff_inv_le_minEigenvalue
    (Q : Matrix (Fin k) (Fin k) ℝ) {n : ℕ} (hn : 0 < n) :
    (IsUnit Q ∧ ‖Q⁻¹‖ ≤ Real.sqrt n) ↔
      (n : ℝ)⁻¹ ≤ (isHermitian_mul_conjTranspose_self Q).minEigenvalue := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [isUnit_and_l2_opNorm_inv_le_iff_le_matrixSingularValue_last Q hsqrt_pos,
    ← matrixSingularValue_last_sq_eq_minEigenvalue_mul_conjTranspose_self Q,
    ← sq_le_sq₀ (inv_nonneg.mpr hsqrt_pos.le) (matrixSingularValue_nonneg Q (k - 1)),
    inv_pow, Real.sq_sqrt hn_pos.le]

/-- Proof-irrelevance and real-symmetric compatibility helper equating `minEigenvalue` on
`(Q * Qᵀ).IsSymm` and `isHermitian_mul_conjTranspose_self Q`. -/
theorem minEigenvalue_mul_transpose_self_eq {Q : Matrix (Fin k) (Fin k) ℝ}
    (hS : (Q * Qᵀ).IsSymm) :
    (isHermitian_iff_isSymm.mpr hS).minEigenvalue =
      (isHermitian_mul_conjTranspose_self Q).minEigenvalue :=
  IsHermitian.minEigenvalue_congr (by simp [conjTranspose_eq_transpose_of_trivial]) _ _

end SmallestSingularValue

/-! ### 2. `2 × 2` Real Gram Minimum-Eigenvalue Characterizations -/

section FinTwoGramEigenvalues

/-- Exact trace–determinant formula for the smallest eigenvalue of the `2 × 2` real Gram matrix
`Q * Qᴴ`. -/
theorem minEigenvalue_mul_conjTranspose_self_fin_two (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (isHermitian_mul_conjTranspose_self Q).minEigenvalue =
      ((Q * Qᵀ).trace - Real.sqrt ((Q * Qᵀ).trace ^ 2 - 4 * Q.det ^ 2)) / 2 := by
  have hS : (Q * Qᵀ).IsSymm := isSymm_mul_transpose_self Q
  rw [← minEigenvalue_mul_transpose_self_eq hS, minEigenvalue_fin_two_of_isSymm hS,
    det_mul, det_transpose, ← sq]

/-- For a `2 × 2` real matrix `Q` with positive Gram trace `0 < (Q * Qᵀ).trace`, the smallest
eigenvalue of `Q * Qᴴ` is bounded below by `Q.det ^ 2 / (Q * Qᵀ).trace`. -/
theorem det_sq_div_trace_le_minEigenvalue_mul_conjTranspose_self (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : 0 < (Q * Qᵀ).trace) :
    Q.det ^ 2 / (Q * Qᵀ).trace ≤ (isHermitian_mul_conjTranspose_self Q).minEigenvalue := by
  have hS : (Q * Qᵀ).IsSymm := isSymm_mul_transpose_self Q
  rw [← minEigenvalue_mul_transpose_self_eq hS]
  simpa only [det_mul, det_transpose, sq] using det_div_trace_le_minEigenvalue_of_isSymm hS htr

/-- For a `2 × 2` real matrix `Q` with positive Gram trace `0 < (Q * Qᵀ).trace`, the smallest
eigenvalue of `Q * Qᴴ` is bounded above by `2 * Q.det ^ 2 / (Q * Qᵀ).trace`. -/
theorem minEigenvalue_mul_conjTranspose_self_le_two_mul_det_sq_div_trace
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (htr : 0 < (Q * Qᵀ).trace) :
    (isHermitian_mul_conjTranspose_self Q).minEigenvalue ≤ 2 * Q.det ^ 2 / (Q * Qᵀ).trace := by
  have hS : (Q * Qᵀ).IsSymm := isSymm_mul_transpose_self Q
  have hdet : 0 ≤ (Q * Qᵀ).det := by
    rw [det_mul, det_transpose, ← sq]
    exact sq_nonneg _
  rw [← minEigenvalue_mul_transpose_self_eq hS]
  simpa only [det_mul, det_transpose, sq] using
    minEigenvalue_le_two_mul_det_div_trace_of_isSymm hS htr hdet

end FinTwoGramEigenvalues

/-! ### 3. Orthogonal and Row-Permutation Invariance -/

section OrthogonalPermutationInvariance

private lemma isUnit_of_mem_orthogonalGroup {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U ∈ orthogonalGroup (Fin k) ℝ) : IsUnit U :=
  ⟨⟨U, Uᵀ, (mem_orthogonalGroup_iff (Fin k) ℝ).mp hU,
    (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hU⟩, rfl⟩

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U ∈ orthogonalGroup (Fin k) ℝ) : U ∈ unitaryGroup (Fin k) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact (mem_orthogonalGroup_iff (Fin k) ℝ).mp hU

/-- Permuting the selected rows `r` of `A` by `σ` multiplies the submatrix `A.submatrix r id`
on the left by `σ.permMatrix ℝ`. -/
theorem submatrix_comp_perm_eq_permMatrix_mul {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    A.submatrix (r ∘ σ) id = σ.permMatrix ℝ * A.submatrix r id := by
  ext i j
  have hcol : (σ.permMatrix ℝ * A.submatrix r id) i j =
      (σ.permMatrix ℝ *ᵥ fun l ↦ (A.submatrix r id) l j) i := rfl
  rw [hcol, permMatrix_mulVec]
  rfl

/-- Left multiplication by an orthogonal matrix preserves invertibility. -/
theorem isUnit_orthogonal_mul_iff {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U ∈ orthogonalGroup (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    IsUnit (U * Q) ↔ IsUnit Q := by
  constructor
  · intro hUQ
    have hUt : IsUnit Uᵀ := isUnit_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hU)
    rw [← Matrix.one_mul Q, ← (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hU, Matrix.mul_assoc]
    exact hUt.mul hUQ
  · intro hQ
    exact (isUnit_of_mem_orthogonalGroup hU).mul hQ

/-- Right multiplication by an orthogonal matrix preserves invertibility. -/
theorem isUnit_mul_orthogonal_iff {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ orthogonalGroup (Fin k) ℝ) :
    IsUnit (Q * V) ↔ IsUnit Q := by
  constructor
  · intro hQV
    have hVt : IsUnit Vᵀ := isUnit_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV)
    rw [← Matrix.mul_one Q, ← (mem_orthogonalGroup_iff (Fin k) ℝ).mp hV, ← Matrix.mul_assoc]
    exact hQV.mul hVt
  · intro hQ
    exact hQ.mul (isUnit_of_mem_orthogonalGroup hV)

/-- Left multiplication by an orthogonal matrix preserves `‖Q⁻¹‖`. -/
theorem l2_opNorm_inv_orthogonal_mul {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U ∈ orthogonalGroup (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    ‖(U * Q)⁻¹‖ = ‖Q⁻¹‖ := by
  let Ut : unitaryGroup (Fin k) ℝ :=
    ⟨Uᵀ, mem_unitaryGroup_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hU)⟩
  have hUinv : U⁻¹ = (Ut : Matrix (Fin k) (Fin k) ℝ) :=
    Matrix.inv_eq_right_inv ((mem_orthogonalGroup_iff (Fin k) ℝ).mp hU)
  rw [Matrix.mul_inv_rev, hUinv, CStarRing.norm_mul_coe_unitary]

/-- Right multiplication by an orthogonal matrix preserves `‖Q⁻¹‖`. -/
theorem l2_opNorm_inv_mul_orthogonal {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ orthogonalGroup (Fin k) ℝ) :
    ‖(Q * V)⁻¹‖ = ‖Q⁻¹‖ := by
  let Vt : unitaryGroup (Fin k) ℝ :=
    ⟨Vᵀ, mem_unitaryGroup_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV)⟩
  have hVinv : V⁻¹ = (Vt : Matrix (Fin k) (Fin k) ℝ) :=
    Matrix.inv_eq_right_inv ((mem_orthogonalGroup_iff (Fin k) ℝ).mp hV)
  rw [Matrix.mul_inv_rev, hVinv, CStarRing.norm_coe_unitary_mul]

/-- Permuting the row selection `r` by `σ : Equiv.Perm (Fin k)` leaves the joint condition
`IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ ≤ C` invariant. -/
theorem isUnit_and_l2_opNorm_inv_le_submatrix_comp_perm_iff {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (r : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) (C : ℝ) :
    (IsUnit (A.submatrix (r ∘ σ) id) ∧ ‖(A.submatrix (r ∘ σ) id)⁻¹‖ ≤ C) ↔
      (IsUnit (A.submatrix r id) ∧ ‖(A.submatrix r id)⁻¹‖ ≤ C) := by
  have hσ := permMatrix_mem_orthogonalGroup ℝ σ
  rw [submatrix_comp_perm_eq_permMatrix_mul, isUnit_orthogonal_mul_iff hσ,
    l2_opNorm_inv_orthogonal_mul hσ]

end OrthogonalPermutationInvariance

/-! ### 4. Smallest Singular Value of Products and Nonnegative Diagonals -/

section ProductAndDiagonal

/-- Supermultiplicativity of the smallest singular value on real square matrices (`k ≠ 0`):
`σ_{k-1}(Y) * σ_{k-1}(Z) ≤ σ_{k-1}(Y * Z)`. -/
theorem matrixSingularValue_last_mul_ge {k : ℕ} [NeZero k] (Y Z : Matrix (Fin k) (Fin k) ℝ) :
    matrixSingularValue Y (k - 1) * matrixSingularValue Z (k - 1) ≤
      matrixSingularValue (Y * Z) (k - 1) := by
  by_cases hY : IsUnit Y
  · by_cases hZ : IsUnit Z
    · have hYZ : IsUnit (Y * Z) := hY.mul hZ
      have hσY : 0 < matrixSingularValue Y (k - 1) :=
        (isUnit_iff_pos_matrixSingularValue_last Y).mp hY
      have hσZ : 0 < matrixSingularValue Z (k - 1) :=
        (isUnit_iff_pos_matrixSingularValue_last Z).mp hZ
      have hσYZ : 0 < matrixSingularValue (Y * Z) (k - 1) :=
        (isUnit_iff_pos_matrixSingularValue_last (Y * Z)).mp hYZ
      have hnorm : ‖(Y * Z)⁻¹‖ ≤ ‖Z⁻¹‖ * ‖Y⁻¹‖ := by
        rw [Matrix.mul_inv_rev]
        exact norm_mul_le Z⁻¹ Y⁻¹
      rw [l2_opNorm_inv_eq_inv_matrixSingularValue_last hYZ,
        l2_opNorm_inv_eq_inv_matrixSingularValue_last hZ,
        l2_opNorm_inv_eq_inv_matrixSingularValue_last hY] at hnorm
      have hinv_le : (matrixSingularValue (Y * Z) (k - 1))⁻¹ ≤
          (matrixSingularValue Y (k - 1) * matrixSingularValue Z (k - 1))⁻¹ := by
        rw [mul_inv, mul_comm]
        exact hnorm
      exact (inv_le_inv₀ hσYZ (mul_pos hσY hσZ)).mp hinv_le
    · have hσZ0 : matrixSingularValue Z (k - 1) = 0 := by
        have hle := not_lt.mp ((isUnit_iff_pos_matrixSingularValue_last Z).not.mp hZ)
        exact le_antisymm hle (matrixSingularValue_nonneg Z (k - 1))
      rw [hσZ0, mul_zero]
      exact matrixSingularValue_nonneg (Y * Z) (k - 1)
  · have hσY0 : matrixSingularValue Y (k - 1) = 0 := by
      have hle := not_lt.mp ((isUnit_iff_pos_matrixSingularValue_last Y).not.mp hY)
      exact le_antisymm hle (matrixSingularValue_nonneg Y (k - 1))
    rw [hσY0, zero_mul]
    exact matrixSingularValue_nonneg (Y * Z) (k - 1)

/-- For a nonnegative vector `d : Fin k → ℝ` (`k ≠ 0`), the smallest singular value of
`diagonal d` equals `Finset.univ.inf' Finset.univ_nonempty d`. -/
theorem matrixSingularValue_diagonal_last_of_nonneg {k : ℕ} [NeZero k] {d : Fin k → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    matrixSingularValue (diagonal d) (k - 1) = Finset.univ.inf' Finset.univ_nonempty d := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let π : Fin k ≃ Fin k := Tuple.sortDesc d
  have hanti : Antitone fun i ↦ ‖d (π i)‖ := fun i j hij ↦ by
    dsimp only
    rw [Real.norm_of_nonneg (hd (π i)), Real.norm_of_nonneg (hd (π j))]
    exact Tuple.antitone_sortDesc d hij
  have hk : 0 < k := NeZero.pos k
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hdiag : matrixSingularValue (diagonal d) (k - 1) = d (π ilast) := by
    rw [matrixSingularValue_eq_singularValues, toEuclideanLin_eq_toLin_orthonormal]
    simpa only [e, Real.norm_of_nonneg (hd (π ilast))] using
      Matrix.singularValues_toLin_diagonal e d π hanti ilast
  rw [hdiag]
  refine le_antisymm ?_ (Finset.inf'_le d (Finset.mem_univ (π ilast)))
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  have hle : π.symm i ≤ ilast := Fin.le_def.mpr (Nat.le_sub_one_of_lt (π.symm i).isLt)
  have hanti_d : d (π ilast) ≤ d (π (π.symm i)) := Tuple.antitone_sortDesc d hle
  simpa only [Equiv.apply_symm_apply] using hanti_d

/-- For nonnegative `a, b : ℝ`, the smallest singular value of `diagonal ![a, b]` is `min a b`. -/
theorem matrixSingularValue_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    matrixSingularValue (diagonal ![a, b]) 1 = min a b := by
  have hd : ∀ i : Fin 2, 0 ≤ (![a, b] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> assumption
  have hdiag := matrixSingularValue_diagonal_last_of_nonneg hd
  change matrixSingularValue (diagonal ![a, b]) 1 =
    Finset.univ.inf' Finset.univ_nonempty (![a, b] : Fin 2 → ℝ) at hdiag
  rw [hdiag]
  refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.inf'_le _ (Finset.mem_univ 1))) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  fin_cases i
  · exact min_le_left a b
  · exact min_le_right a b

/-- **Sharpness witness on `Fin 2`**: the smallest singular value product bound can be strict,
attained by `Y = diagonal ![2, 1]` and `Z = diagonal ![1, 2]`. -/
theorem exists_fin_two_matrixSingularValue_last_mul_strict_gt :
    ∃ Y Z : Matrix (Fin 2) (Fin 2) ℝ,
      matrixSingularValue Y 1 * matrixSingularValue Z 1 < matrixSingularValue (Y * Z) 1 := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hYZ : Y * Z = diagonal ![2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Z]
  refine ⟨Y, Z, ?_⟩
  rw [hYZ, matrixSingularValue_diagonal_fin_two (by norm_num) (by norm_num),
    matrixSingularValue_diagonal_fin_two (by norm_num) (by norm_num),
    matrixSingularValue_diagonal_fin_two (by norm_num) (by norm_num)]
  norm_num

end ProductAndDiagonal

end PaperLib.Matrix
