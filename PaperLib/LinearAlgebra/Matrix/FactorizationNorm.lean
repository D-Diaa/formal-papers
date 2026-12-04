module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The Matrix Factorization Norm $\gamma_2$

This module defines the $\gamma_2$ factorization norm (also known as the Schur multiplier norm or
max-norm) of a finite real matrix $M \in \mathbb{R}^{m \times n}$, together with its dual norm
$\gamma_2^*$, the maximum row and column Euclidean norms, the entrywise (Hadamard) product, and the
matrix trace (nuclear) norm.

We prove under standard Lean axioms the positive semidefinite block-matrix characterization and
finite-dimensional attainment of $\gamma_2$, homogeneity, subadditivity, submatrix monotonicity,
row and column duplication invariance, zero-padding monotonicity, transpose invariance, Schur's
diagonal formula for symmetric positive semidefinite matrices, the Hadamard trace-norm lower bound
$\|M \circ (u v^{\top})\|_{\mathrm{tr}} \le \gamma_2(M)$, the normalized trace-norm inequality
$\|M\|_{\mathrm{tr}} \le \sqrt{mn}\,\gamma_2(M)$, Kronecker trace-norm multiplicativity, the
eigenvalue formula for the trace norm of a real symmetric matrix, extraction of large submatrices
with bounded $\gamma_2$-norm from matrices of bounded trace norm, and the Frobenius pairing
inequality between $\gamma_2$ and $\gamma_2^*$.

## Main definitions

* `PaperLib.Matrix.hadamard`: entrywise (Hadamard / Schur) product of two matrices.
* `PaperLib.Matrix.rowL2Norm`: maximum Euclidean ($\ell_2$) norm of the rows of a real matrix.
* `PaperLib.Matrix.colL2Norm`: maximum Euclidean ($\ell_2$) norm of the columns of a real matrix.
* `PaperLib.Matrix.traceNorm`: trace (nuclear / Schatten-$1$) norm of a real matrix.
* `PaperLib.Matrix.gamma2`: the $\gamma_2$ factorization norm
  $\min_{M = U V} \|U\|_{\mathrm{row}} \|V\|_{\mathrm{col}}$.

## Main results

* `PaperLib.Matrix.exists_factorization_eq_gamma2` and
  `PaperLib.Matrix.exists_balanced_factorization`: finite-dimensional attainment of `gamma2 M`.
* `PaperLib.Matrix.gamma2_smul`, `PaperLib.Matrix.gamma2_add_le`,
  `PaperLib.Matrix.gamma2_submatrix_le`, `PaperLib.Matrix.gamma2_submatrix_eq_of_surjective`,
  `PaperLib.Matrix.gamma2_transpose`: norm, monotonicity, duplication, and symmetry properties.
* `PaperLib.Matrix.gamma2_eq_max_diag_of_posSemidef`: Schur's formula for symmetric positive
  semidefinite matrices.
* `PaperLib.Matrix.traceNorm_hadamard_vecMulVec_le_gamma2` and
  `PaperLib.Matrix.traceNorm_le_sqrt_card_mul_gamma2`: trace-norm lower bounds on `gamma2 M`.
* `PaperLib.Matrix.traceNorm_kronecker` and `PaperLib.Matrix.traceNorm_eq_sum_abs_eigenvalues`:
  Kronecker multiplicativity and symmetric eigenvalue formula for `traceNorm`.

## References

* N. Linial and A. Shraibman, *Lower bounds in communication complexity based on factorization
  norms*, Random Structures & Algorithms **34** (2009), 368--394, doi:10.1002/rsa.20232.
* T. Lee, A. Shraibman, and R. Špalek, *A direct product theorem for discrepancy*, Proceedings of
  the 23rd Annual IEEE Conference on Computational Complexity (2008), 71--80,
  doi:10.1109/CCC.2008.25.
* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen*, J. Reine Angew. Math. **140** (1911), 1--28, doi:10.1515/crll.1911.140.1.
* I. Balla, L. Hambardzumyan, and I. Tomon, *Factorization norms and an inverse theorem for
  MaxCut*, Mathematische Annalen (2026), doi:10.1007/s00208-026-03355-2.

## Tags

factorization norm, gamma2 norm, Schur multiplier, Hadamard product, trace norm, nuclear norm
-/

public section

open scoped BigOperators Matrix ComplexOrder MatrixOrder NNReal Kronecker Matrix.Norms.Elementwise

namespace PaperLib
namespace Matrix

section Hadamard

variable {m n m' n' α : Type*}

/-- Entrywise (Hadamard / Schur) product `(hadamard M N) i j = M i j * N i j` of two matrices. -/
def hadamard [Mul α] (M N : _root_.Matrix m n α) : _root_.Matrix m n α :=
  _root_.Matrix.of fun i j ↦ M i j * N i j

@[simp]
theorem hadamard_apply [Mul α] (M N : _root_.Matrix m n α) (i : m) (j : n) :
    hadamard M N i j = M i j * N i j := by rfl

@[simp]
theorem hadamard_zero_left [MulZeroClass α] (N : _root_.Matrix m n α) :
    hadamard 0 N = 0 := by ext i j; simp

@[simp]
theorem hadamard_zero_right [MulZeroClass α] (M : _root_.Matrix m n α) :
    hadamard M 0 = 0 := by ext i j; simp

/-- Commutativity of the Hadamard product over a commutative magma. -/
theorem hadamard_comm [CommMagma α] (M N : _root_.Matrix m n α) :
    hadamard M N = hadamard N M := by ext i j; simp [mul_comm]

/-- Associativity of the Hadamard product over a semigroup. -/
theorem hadamard_assoc [Semigroup α] (A B C : _root_.Matrix m n α) :
    hadamard (hadamard A B) C = hadamard A (hadamard B C) := by ext i j; simp [mul_assoc]

@[simp]
theorem hadamard_ones_right [MulOneClass α] (M : _root_.Matrix m n α) :
    hadamard M (_root_.Matrix.of fun _ _ ↦ 1) = M := by ext i j; simp

@[simp]
theorem hadamard_ones_left [MulOneClass α] (M : _root_.Matrix m n α) :
    hadamard (_root_.Matrix.of fun _ _ ↦ 1) M = M := by ext i j; simp

/-- Left distributivity of the Hadamard product over matrix addition. -/
theorem hadamard_add_left [Distrib α] (A B C : _root_.Matrix m n α) :
    hadamard (A + B) C = hadamard A C + hadamard B C := by ext i j; simp [add_mul]

/-- Right distributivity of the Hadamard product over matrix addition. -/
theorem hadamard_add_right [Distrib α] (A B C : _root_.Matrix m n α) :
    hadamard A (B + C) = hadamard A B + hadamard A C := by ext i j; simp [mul_add]

/-- Scalar homogeneity of the Hadamard product in the left argument. -/
theorem hadamard_smul_left [Semiring α] (c : α) (A B : _root_.Matrix m n α) :
    hadamard (c • A) B = c • hadamard A B := by ext i j; simp [mul_assoc]

/-- Scalar homogeneity of the Hadamard product in the right argument. -/
theorem hadamard_smul_right [CommSemiring α] (c : α) (A B : _root_.Matrix m n α) :
    hadamard A (c • B) = c • hadamard A B := by ext i j; simp [mul_left_comm]

/-- Transpose commutes with the Hadamard product. -/
theorem hadamard_transpose [Mul α] (M N : _root_.Matrix m n α) :
    (hadamard M N)ᵀ = hadamard Mᵀ Nᵀ := by ext i j; rfl

/-- Restricting to a submatrix commutes with the Hadamard product. -/
theorem hadamard_submatrix [Mul α] (M N : _root_.Matrix m n α) (f : m' → m) (g : n' → n) :
    hadamard (M.submatrix f g) (N.submatrix f g) = (hadamard M N).submatrix f g := by
  ext i j; rfl

/-- The Hadamard product `hadamard M N` is the diagonal submatrix of the Kronecker product
`M ⊗ₖ N`. -/
theorem hadamard_eq_kronecker_submatrix [Mul α] (M N : _root_.Matrix m n α) :
    hadamard M N = (M ⊗ₖ N).submatrix (fun i ↦ (i, i)) (fun j ↦ (j, j)) := by
  ext i j; rfl

end Hadamard

section RowColNorm

variable {m n k m' n' k' : Type*}

/-- The maximum Euclidean ($\ell_2$) norm of the rows of a real matrix `U`, equal to `0` when
`m` is empty. -/
noncomputable def rowL2Norm [Fintype m] [Fintype k] (U : _root_.Matrix m k ℝ) : ℝ :=
  (((Finset.univ : Finset m).sup
    (fun i : m ↦ (⟨√(∑ r : k, U i r ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- The maximum Euclidean ($\ell_2$) norm of the columns of a real matrix `V`, equal to `0` when
`n` is empty. -/
noncomputable def colL2Norm [Fintype k] [Fintype n] (V : _root_.Matrix k n ℝ) : ℝ :=
  rowL2Norm Vᵀ

/-- The maximum row Euclidean norm is nonnegative. -/
theorem rowL2Norm_nonneg [Fintype m] [Fintype k] (U : _root_.Matrix m k ℝ) :
    0 ≤ rowL2Norm U :=
  NNReal.coe_nonneg _

/-- The maximum column Euclidean norm is nonnegative. -/
theorem colL2Norm_nonneg [Fintype k] [Fintype n] (V : _root_.Matrix k n ℝ) :
    0 ≤ colL2Norm V :=
  rowL2Norm_nonneg Vᵀ

/-- Characterization of upper bounds on `rowL2Norm U` for nonnegative thresholds. -/
theorem rowL2Norm_le_iff [Fintype m] [Fintype k] {U : _root_.Matrix m k ℝ} {c : ℝ} (hc : 0 ≤ c) :
    rowL2Norm U ≤ c ↔ ∀ i : m, √(∑ r : k, U i r ^ 2) ≤ c := by
  lift c to ℝ≥0 using hc
  let f : m → ℝ≥0 := fun i ↦ ⟨√(∑ r : k, U i r ^ 2), Real.sqrt_nonneg _⟩
  have hsup : Finset.univ.sup f ≤ c ↔ ∀ i ∈ (Finset.univ : Finset m), f i ≤ c := Finset.sup_le_iff
  change ((Finset.univ.sup f : ℝ≥0) : ℝ) ≤ (c : ℝ) ↔ _
  rw [NNReal.coe_le_coe, hsup]
  exact ⟨fun h i ↦ by exact_mod_cast h i (Finset.mem_univ i),
    fun h i _ ↦ by exact_mod_cast h i⟩

/-- Characterization of upper bounds on `colL2Norm V` for nonnegative thresholds. -/
theorem colL2Norm_le_iff [Fintype k] [Fintype n] {V : _root_.Matrix k n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    colL2Norm V ≤ c ↔ ∀ j : n, √(∑ r : k, V r j ^ 2) ≤ c :=
  rowL2Norm_le_iff hc

/-- Every row of `U` has Euclidean norm at most `rowL2Norm U`. -/
theorem sqrt_sum_row_sq_le_rowL2Norm [Fintype m] [Fintype k] (U : _root_.Matrix m k ℝ) (i : m) :
    √(∑ r : k, U i r ^ 2) ≤ rowL2Norm U :=
  (rowL2Norm_le_iff (rowL2Norm_nonneg U)).mp le_rfl i

/-- Every column of `V` has Euclidean norm at most `colL2Norm V`. -/
theorem sqrt_sum_col_sq_le_colL2Norm [Fintype k] [Fintype n] (V : _root_.Matrix k n ℝ) (j : n) :
    √(∑ r : k, V r j ^ 2) ≤ colL2Norm V :=
  sqrt_sum_row_sq_le_rowL2Norm Vᵀ j

/-- Every row of `U` has squared Euclidean norm at most `rowL2Norm U ^ 2`. -/
theorem sum_row_sq_le_rowL2Norm_sq [Fintype m] [Fintype k] (U : _root_.Matrix m k ℝ) (i : m) :
    ∑ r : k, U i r ^ 2 ≤ rowL2Norm U ^ 2 := by
  have hsum : 0 ≤ ∑ r : k, U i r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := sqrt_sum_row_sq_le_rowL2Norm U i
  calc ∑ r : k, U i r ^ 2 = √(∑ r : k, U i r ^ 2) ^ 2 := (Real.sq_sqrt hsum).symm
    _ ≤ rowL2Norm U ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ r : k, U i r ^ 2)]) h

/-- Every column of `V` has squared Euclidean norm at most `colL2Norm V ^ 2`. -/
theorem sum_col_sq_le_colL2Norm_sq [Fintype k] [Fintype n] (V : _root_.Matrix k n ℝ) (j : n) :
    ∑ r : k, V r j ^ 2 ≤ colL2Norm V ^ 2 :=
  sum_row_sq_le_rowL2Norm_sq Vᵀ j

/-- Squared upper-bound characterization of `rowL2Norm U`. -/
theorem rowL2Norm_sq_le_iff [Fintype m] [Fintype k] {U : _root_.Matrix m k ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    rowL2Norm U ^ 2 ≤ c ↔ ∀ i : m, ∑ r : k, U i r ^ 2 ≤ c := by
  refine ⟨fun h i ↦ (sum_row_sq_le_rowL2Norm_sq U i).trans h, fun h ↦ ?_⟩
  have hle : rowL2Norm U ≤ √c :=
    (rowL2Norm_le_iff (Real.sqrt_nonneg c)).mpr fun i ↦ Real.sqrt_le_sqrt (h i)
  calc rowL2Norm U ^ 2 ≤ √c ^ 2 := sq_le_sq' (by linarith [rowL2Norm_nonneg U]) hle
    _ = c := Real.sq_sqrt hc

/-- Squared upper-bound characterization of `colL2Norm V`. -/
theorem colL2Norm_sq_le_iff [Fintype k] [Fintype n] {V : _root_.Matrix k n ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    colL2Norm V ^ 2 ≤ c ↔ ∀ j : n, ∑ r : k, V r j ^ 2 ≤ c :=
  rowL2Norm_sq_le_iff hc

@[simp]
theorem rowL2Norm_zero [Fintype m] [Fintype k] : rowL2Norm (0 : _root_.Matrix m k ℝ) = 0 :=
  le_antisymm ((rowL2Norm_le_iff le_rfl).mpr fun _ ↦ by simp) (rowL2Norm_nonneg _)

@[simp]
theorem colL2Norm_zero [Fintype k] [Fintype n] : colL2Norm (0 : _root_.Matrix k n ℝ) = 0 := by
  simp [colL2Norm]

@[simp]
theorem rowL2Norm_transpose [Fintype k] [Fintype n] (V : _root_.Matrix k n ℝ) :
    rowL2Norm Vᵀ = colL2Norm V := by rfl

@[simp]
theorem colL2Norm_transpose [Fintype m] [Fintype k] (U : _root_.Matrix m k ℝ) :
    colL2Norm Uᵀ = rowL2Norm U := by rfl

/-- Scalar homogeneity of `rowL2Norm`. -/
theorem rowL2Norm_smul [Fintype m] [Fintype k] (c : ℝ) (U : _root_.Matrix m k ℝ) :
    rowL2Norm (c • U) = |c| * rowL2Norm U := by
  have hrow : ∀ i : m, √(∑ r : k, (c * U i r) ^ 2) = |c| * √(∑ r : k, U i r ^ 2) := by
    intro i
    have : (∑ r : k, (c * U i r) ^ 2) = c ^ 2 * ∑ r : k, U i r ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  apply le_antisymm
  · rw [rowL2Norm_le_iff (mul_nonneg (abs_nonneg c) (rowL2Norm_nonneg U))]
    intro i
    simp only [_root_.Matrix.smul_apply, smul_eq_mul, hrow]
    exact mul_le_mul_of_nonneg_left (sqrt_sum_row_sq_le_rowL2Norm U i) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcp : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcp, rowL2Norm_le_iff (div_nonneg (rowL2Norm_nonneg _) hcp.le)]
      intro i
      rw [le_div_iff₀' hcp, ← hrow i]
      simpa using sqrt_sum_row_sq_le_rowL2Norm (c • U) i

/-- Scalar homogeneity of `colL2Norm`. -/
theorem colL2Norm_smul [Fintype k] [Fintype n] (c : ℝ) (V : _root_.Matrix k n ℝ) :
    colL2Norm (c • V) = |c| * colL2Norm V :=
  rowL2Norm_smul c Vᵀ

/-- Reindexing rows arbitrarily and columns injectively does not increase `rowL2Norm`. -/
theorem rowL2Norm_submatrix_le [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (U : _root_.Matrix m k ℝ) (f : m' → m) {g : k' → k} (hg : Function.Injective g) :
    rowL2Norm (U.submatrix f g) ≤ rowL2Norm U := by
  rw [rowL2Norm_le_iff (rowL2Norm_nonneg U)]
  intro i
  apply (Real.sqrt_le_sqrt _).trans (sqrt_sum_row_sq_le_rowL2Norm U (f i))
  classical
  simpa using Finset.sum_le_univ_sum_of_nonneg (f := fun r : k ↦ U (f i) r ^ 2)
    (fun _ ↦ sq_nonneg _) (s := Finset.univ.map ⟨g, hg⟩)

/-- Reindexing columns arbitrarily and rows injectively does not increase `colL2Norm`. -/
theorem colL2Norm_submatrix_le [Fintype k] [Fintype n] [Fintype k'] [Fintype n']
    (V : _root_.Matrix k n ℝ) {f : k' → k} (hf : Function.Injective f) (g : n' → n) :
    colL2Norm (V.submatrix f g) ≤ colL2Norm V :=
  rowL2Norm_submatrix_le Vᵀ g hf

/-- Reindexing columns by an equivalence preserves `rowL2Norm`. -/
theorem rowL2Norm_submatrix_equiv_right [Fintype m] [Fintype k] [Fintype k']
    (U : _root_.Matrix m k ℝ) (e : k' ≃ k) :
    rowL2Norm (U.submatrix id e) = rowL2Norm U := by
  refine le_antisymm (rowL2Norm_submatrix_le U id e.injective) ?_
  have h : (U.submatrix id e).submatrix id e.symm = U := by ext i r; simp
  simpa only [h] using rowL2Norm_submatrix_le (U.submatrix id e) id e.symm.injective

/-- Reindexing rows by an equivalence preserves `colL2Norm`. -/
theorem colL2Norm_submatrix_equiv_left [Fintype k] [Fintype n] [Fintype k']
    (V : _root_.Matrix k n ℝ) (e : k' ≃ k) :
    colL2Norm (V.submatrix e id) = colL2Norm V :=
  rowL2Norm_submatrix_equiv_right Vᵀ e

/-- The identity matrix has row Euclidean norm at most `1`. -/
theorem rowL2Norm_one_le [Fintype n] [DecidableEq n] :
    rowL2Norm (1 : _root_.Matrix n n ℝ) ≤ 1 := by
  rw [rowL2Norm_le_iff zero_le_one]
  intro i; simp [_root_.Matrix.one_apply]

/-- The identity matrix has column Euclidean norm at most `1`. -/
theorem colL2Norm_one_le [Fintype n] [DecidableEq n] :
    colL2Norm (1 : _root_.Matrix n n ℝ) ≤ 1 := by
  simpa [colL2Norm] using (rowL2Norm_one_le (n := n))

/-- Frobenius sum of squares is bounded by `(card m) * rowL2Norm U ^ 2`. -/
theorem sum_sq_le_card_mul_rowL2Norm_sq [Fintype m] [Fintype k] (U : _root_.Matrix m k ℝ) :
    ∑ i : m, ∑ r : k, U i r ^ 2 ≤ (Fintype.card m : ℝ) * rowL2Norm U ^ 2 := by
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i : m ↦ ∑ r : k, U i r ^ 2)
    (rowL2Norm U ^ 2) fun i _ ↦ sum_row_sq_le_rowL2Norm_sq U i

/-- Frobenius sum of squares is bounded by `(card n) * colL2Norm V ^ 2`. -/
theorem sum_sq_le_card_mul_colL2Norm_sq [Fintype k] [Fintype n] (V : _root_.Matrix k n ℝ) :
    ∑ r : k, ∑ j : n, V r j ^ 2 ≤ (Fintype.card n : ℝ) * colL2Norm V ^ 2 := by
  rw [Finset.sum_comm]
  exact sum_sq_le_card_mul_rowL2Norm_sq Vᵀ

/-- Cauchy--Schwarz entrywise bound `|(U * V) i j| ≤ rowL2Norm U * colL2Norm V`. -/
theorem abs_mul_apply_le_rowL2Norm_mul_colL2Norm [Fintype m] [Fintype k] [Fintype n]
    (U : _root_.Matrix m k ℝ) (V : _root_.Matrix k n ℝ) (i : m) (j : n) :
    |(U * V) i j| ≤ rowL2Norm U * colL2Norm V := by
  have hcs : (∑ r : k, U i r * V r j) ^ 2 ≤
      (∑ r : k, U i r ^ 2) * (∑ r : k, V r j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ U i r) (fun r ↦ V r j)
  have hle : |(U * V) i j| ≤ √(∑ r : k, U i r ^ 2) * √(∑ r : k, V r j ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  exact hle.trans (mul_le_mul (sqrt_sum_row_sq_le_rowL2Norm U i)
    (sqrt_sum_col_sq_le_colL2Norm V j) (Real.sqrt_nonneg _) (rowL2Norm_nonneg U))

/-- Submultiplicativity of `rowL2Norm` under Kronecker product. -/
theorem rowL2Norm_kronecker_le [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (U₁ : _root_.Matrix m k ℝ) (U₂ : _root_.Matrix m' k' ℝ) :
    rowL2Norm (U₁ ⊗ₖ U₂) ≤ rowL2Norm U₁ * rowL2Norm U₂ := by
  rw [rowL2Norm_le_iff (mul_nonneg (rowL2Norm_nonneg _) (rowL2Norm_nonneg _))]
  rintro ⟨i₁, i₂⟩
  have hsum : (∑ r : k × k', (U₁ i₁ r.1 * U₂ i₂ r.2) ^ 2) =
      (∑ r₁ : k, U₁ i₁ r₁ ^ 2) * (∑ r₂ : k', U₂ i₂ r₂ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  simp only [_root_.Matrix.kroneckerMap_apply, hsum,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact mul_le_mul (sqrt_sum_row_sq_le_rowL2Norm U₁ i₁) (sqrt_sum_row_sq_le_rowL2Norm U₂ i₂)
    (Real.sqrt_nonneg _) (rowL2Norm_nonneg U₁)

/-- Submultiplicativity of `colL2Norm` under Kronecker product. -/
theorem colL2Norm_kronecker_le [Fintype k] [Fintype n] [Fintype k'] [Fintype n']
    (V₁ : _root_.Matrix k n ℝ) (V₂ : _root_.Matrix k' n' ℝ) :
    colL2Norm (V₁ ⊗ₖ V₂) ≤ colL2Norm V₁ * colL2Norm V₂ := by
  have ht : (V₁ ⊗ₖ V₂)ᵀ = V₁ᵀ ⊗ₖ V₂ᵀ := by ext ⟨j₁, j₂⟩ ⟨r₁, r₂⟩; rfl
  unfold colL2Norm
  rw [ht]
  exact rowL2Norm_kronecker_le V₁ᵀ V₂ᵀ

end RowColNorm

section TraceNorm

variable {m n k m' n' : Type*}

private theorem toEuclideanLin_apply_coord [Fintype n] [DecidableEq n]
    (M : _root_.Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (_root_.Matrix.toEuclideanLin M x) i = ∑ j : n, M i j * x j := by
  simp [_root_.Matrix.toEuclideanLin, _root_.Matrix.mulVec, dotProduct]

/-- The trace norm (nuclear norm / Schatten-$1$ norm) of a finite real matrix `M`, defined as the
sum of its singular values via `TauCeti.UnitarilyInvariantSeminorm.nuclear`. -/
noncomputable def traceNorm [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) : ℝ := by
  classical
  exact TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
    (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (_root_.Matrix.toEuclideanLin M)

/-- The matrix trace norm equals `TauCeti.UnitarilyInvariantSeminorm.nuclear` applied to
`Matrix.toEuclideanLin M` for any `DecidableEq n` instance. -/
theorem traceNorm_eq_nuclear [Fintype m] [Fintype n] [DecidableEq n]
    (M : _root_.Matrix m n ℝ) :
    traceNorm M = TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
      (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) (_root_.Matrix.toEuclideanLin M) := by
  unfold traceNorm
  congr!

/-- The matrix trace norm equals the sum of singular values of `Matrix.toEuclideanLin M`. -/
theorem traceNorm_eq_sum_singularValues [Fintype m] [Fintype n] [DecidableEq n]
    (M : _root_.Matrix m n ℝ) :
    traceNorm M = (_root_.Matrix.toEuclideanLin M).singularValues.sum fun _ s ↦ s := by
  rw [traceNorm_eq_nuclear, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]

/-- The trace norm of a matrix is nonnegative. -/
theorem traceNorm_nonneg [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    0 ≤ traceNorm M := by
  classical
  rw [traceNorm_eq_nuclear]; exact apply_nonneg _ _

@[simp]
theorem traceNorm_zero [Fintype m] [Fintype n] : traceNorm (0 : _root_.Matrix m n ℝ) = 0 := by
  classical
  rw [traceNorm_eq_nuclear, map_zero, map_zero]

/-- Scalar homogeneity of `traceNorm`. -/
theorem traceNorm_smul [Fintype m] [Fintype n] (c : ℝ) (M : _root_.Matrix m n ℝ) :
    traceNorm (c • M) = |c| * traceNorm M := by
  classical
  rw [traceNorm_eq_nuclear, traceNorm_eq_nuclear, LinearEquiv.map_smul,
    map_smul_eq_mul, Real.norm_eq_abs]

/-- Triangle inequality for `traceNorm`. -/
theorem traceNorm_add_le [Fintype m] [Fintype n] (M N : _root_.Matrix m n ℝ) :
    traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  classical
  simp only [traceNorm_eq_nuclear, map_add]
  exact map_add_le_add _ _ _

@[simp]
theorem traceNorm_neg [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    traceNorm (-M) = traceNorm M := by
  simpa using traceNorm_smul (-1) M

/-- Transpose invariance of `traceNorm`. -/
@[simp]
theorem traceNorm_transpose [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    traceNorm Mᵀ = traceNorm M := by
  classical
  rw [traceNorm_eq_sum_singularValues, traceNorm_eq_sum_singularValues]
  have hadj : _root_.Matrix.toEuclideanLin Mᵀ =
      LinearMap.adjoint (_root_.Matrix.toEuclideanLin M) := by
    simpa using _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [hadj, LinearMap.singularValues_adjoint]

/-- Cauchy--Schwarz upper bound `traceNorm M ≤ √(card n) * √(∑ i, ∑ j, M i j ^ 2)`. -/
theorem traceNorm_le_sqrt_card_mul_frobenius [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) :
    traceNorm M ≤ √(Fintype.card n : ℝ) * √(∑ i : m, ∑ j : n, M i j ^ 2) := by
  classical
  let T := _root_.Matrix.toEuclideanLin M
  rw [traceNorm_eq_nuclear]
  have h1 :=
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply T
  have hrank : Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card n := by
    calc Module.finrank ℝ (LinearMap.range T)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := LinearMap.finrank_range_le T
      _ = Fintype.card n := finrank_euclideanSpace
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) T = √(∑ i : m, ∑ j : n, M i j ^ 2) := by
    rw [← Real.sqrt_sq (apply_nonneg _ _),
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
        (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ) T]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : inner ℝ (EuclideanSpace.basisFun m ℝ i) (T (EuclideanSpace.basisFun n ℝ j)) =
        M i j := by
      simp [T, EuclideanSpace.basisFun_apply, toEuclideanLin_apply_coord, PiLp.inner_apply,
        EuclideanSpace.single]
    rw [hval, Real.norm_eq_abs, sq_abs]
  rw [hfrob] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by exact_mod_cast hrank)) (Real.sqrt_nonneg _))

/-- Continuity of `traceNorm` on `Matrix m n ℝ`. -/
@[fun_prop]
theorem continuous_traceNorm [Fintype m] [Fintype n] :
    Continuous (traceNorm : _root_.Matrix m n ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := √(Fintype.card n : ℝ) * √((Fintype.card m : ℝ) * Fintype.card n) + 1
  have hCp : 0 < C := by positivity
  let U : Set (_root_.Matrix m n ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Metric.ball (A i j) (ε / C)
  have hUopen : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hAU : A ∈ U := fun i _ j _ ↦ Metric.mem_ball_self (div_pos hε hCp)
  refine Filter.mem_of_superset (hUopen.mem_nhds hAU) fun B hB ↦ ?_
  change dist (traceNorm B) (traceNorm A) < ε
  rw [Real.dist_eq]
  have hsub : |traceNorm B - traceNorm A| ≤ traceNorm (B - A) := abs_le.mpr <| by
    have h1 := sub_add_cancel B A ▸ traceNorm_add_le (B - A) A
    have h2 := traceNorm_add_le (A - B) B
    rw [sub_add_cancel, show A - B = -(B - A) by abel, traceNorm_neg] at h2
    exact ⟨by linarith, by linarith⟩
  have hfrob : √(∑ i : m, ∑ j : n, (B i j - A i j) ^ 2) ≤
      √((Fintype.card m : ℝ) * Fintype.card n) * (ε / C) := by
    rw [← Real.sqrt_sq (div_pos hε hCp).le,
      ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    refine Real.sqrt_le_sqrt
      ((Finset.sum_le_sum (g := fun _ ↦ (Fintype.card n : ℝ) * (ε / C) ^ 2) fun i _ ↦ ?_).trans_eq
        (by simp [mul_assoc]))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ ((ε / C) ^ 2) fun j _ ↦ sq_le_sq.mpr <| by
      rw [abs_of_pos (div_pos hε hCp)]
      exact le_of_lt (by simpa [Real.dist_eq] using hB i trivial j trivial)
  calc |traceNorm B - traceNorm A|
      ≤ √(Fintype.card n : ℝ) * √(∑ i, ∑ j, (B i j - A i j) ^ 2) :=
        hsub.trans (traceNorm_le_sqrt_card_mul_frobenius (B - A))
    _ ≤ √(Fintype.card n : ℝ) * (√((Fintype.card m : ℝ) * Fintype.card n) * (ε / C)) :=
        mul_le_mul_of_nonneg_left hfrob (Real.sqrt_nonneg _)
    _ = (C - 1) * (ε / C) := by simp only [C]; ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hCp)
    _ = ε := mul_div_cancel₀ ε hCp.ne'

/-- Singular-value decomposition of a real matrix `M` as a sum of rank-one outer products of two
orthonormal Euclidean families weighted by its singular values. -/
theorem exists_orthonormal_svd [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    ∃ (v : Fin (min (Fintype.card n) (Fintype.card m)) → EuclideanSpace ℝ n)
      (w : Fin (min (Fintype.card n) (Fintype.card m)) → EuclideanSpace ℝ m)
      (σ : Fin (min (Fintype.card n) (Fintype.card m)) → ℝ),
      Orthonormal ℝ v ∧ Orthonormal ℝ w ∧ (∀ s, 0 ≤ σ s) ∧
      (∑ s, σ s = traceNorm M) ∧
      (∀ i j, M i j = ∑ s, σ s * w s i * v s j) := by
  classical
  let T := _root_.Matrix.toEuclideanLin M
  have hdn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  have hdm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  obtain ⟨v₀, w₀, hv₀, hw₀, hT⟩ :=
    LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne T
  let e : Fin (min (Fintype.card n) (Fintype.card m)) ≃
      Fin (min (Module.finrank ℝ (EuclideanSpace ℝ n))
        (Module.finrank ℝ (EuclideanSpace ℝ m))) :=
    finCongr (by rw [hdn, hdm])
  refine ⟨v₀ ∘ e, w₀ ∘ e, fun s ↦ T.singularValues (s : ℕ),
    hv₀.comp _ e.injective, hw₀.comp _ e.injective,
    fun _ ↦ LinearMap.singularValues_nonneg T _, ?_, ?_⟩
  · rw [traceNorm_eq_sum_singularValues,
      ← LinearMap.sum_fin_singularValues T (fun s ↦ s) rfl]
    by_cases hle : Fintype.card n ≤ Fintype.card m
    · exact Fintype.sum_equiv (finCongr (by rw [hdn, Nat.min_eq_left hle])) _ _ fun _ ↦ rfl
    · push Not at hle
      have hmin : min (Fintype.card n) (Fintype.card m) = Fintype.card m :=
        Nat.min_eq_right hle.le
      have hcast : Fintype.card m ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := by
        rw [hdn]; exact hle.le
      symm
      calc ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), T.singularValues (i : ℕ)
          = ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
              if (i : ℕ) < Fintype.card m then T.singularValues (i : ℕ) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              split_ifs with hi
              · rfl
              · exact LinearMap.singularValues_of_finrank_le_right T (by rw [hdm]; omega)
        _ = ∑ s : Fin (Fintype.card m), T.singularValues (s : ℕ) := by
            rw [← Finset.sum_filter]
            symm
            exact Finset.sum_bij (fun (s : Fin (Fintype.card m)) _ ↦ Fin.castLE hcast s)
              (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
              (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
              (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = ∑ s : Fin (min (Fintype.card n) (Fintype.card m)), T.singularValues (s : ℕ) :=
            Fintype.sum_equiv (finCongr hmin.symm) _ _ fun _ ↦ rfl
  · intro i j
    have happ : (T (EuclideanSpace.single j 1)) i = M i j := by
      simp [T, toEuclideanLin_apply_coord, EuclideanSpace.single]
    let g : Fin (min (Module.finrank ℝ (EuclideanSpace ℝ n))
        (Module.finrank ℝ (EuclideanSpace ℝ m))) → EuclideanSpace ℝ m :=
      fun d ↦ ((T.singularValues (d : ℕ) : ℝ) •
        ((InnerProductSpace.rankOne ℝ (w₀ d) (v₀ d) : _ →L[ℝ] _) : _ →ₗ[ℝ] _))
          (EuclideanSpace.single (𝕜 := ℝ) j 1)
    have hTapp : (T (EuclideanSpace.single j 1)) i = (∑ d, g d) i := by
      simpa [g, LinearMap.sum_apply] using
        congrArg (fun S : _ →ₗ[ℝ] _ ↦ (S (EuclideanSpace.single (𝕜 := ℝ) j 1)) i) hT
    have hsumi : (∑ d, g d) i = ∑ d, g d i := by simp
    rw [← happ, hTapp, hsumi, ← e.sum_comp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hev : (e s : ℕ) = (s : ℕ) := rfl
    simp only [g, Function.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul, hev]
    have hinner : inner ℝ (v₀ (e s)) (EuclideanSpace.single j 1) = v₀ (e s) j := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hinner]; ring

private theorem sum_triple_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc (∑ a, ∑ b, ∑ c, f a b c)
      = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- Trace duality inequality: `∑ i, ∑ j, Z i j * M i j ≤ C * traceNorm M` whenever the bilinear
form of `Z` is bounded by `C * ‖w‖ * ‖v‖`. -/
theorem frobenius_inner_le_mul_traceNorm [Fintype m] [Fintype n]
    (Z M : _root_.Matrix m n ℝ) {C : ℝ}
    (hZ : ∀ (w : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n),
      ∑ i, ∑ j, Z i j * w i * v j ≤ C * ‖w‖ * ‖v‖) :
    ∑ i, ∑ j, Z i j * M i j ≤ C * traceNorm M := by
  obtain ⟨v, w, σ, hv, hw, hσ, hsum, hM⟩ := exists_orthonormal_svd M
  calc ∑ i, ∑ j, Z i j * M i j
      = ∑ i, ∑ j, ∑ s, σ s * (Z i j * w s i * v s j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hM i j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ s, σ s * (∑ i, ∑ j, Z i j * w s i * v s j) := by
        rw [sum_triple_swap]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    _ ≤ ∑ s, σ s * C := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (by simpa [hv.1 s, hw.1 s] using hZ (w s) (v s)) (hσ s)
    _ = C * traceNorm M := by rw [← Finset.sum_mul, hsum, mul_comm]

/-- A rank-one outer product `vecMulVec w v` has trace norm at most `‖w‖₂ * ‖v‖₂`. -/
theorem traceNorm_vecMulVec_le [Fintype m] [Fintype n]
    (w : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    traceNorm (_root_.Matrix.vecMulVec (fun i ↦ w i) (fun j ↦ v j)) ≤ ‖w‖ * ‖v‖ := by
  classical
  let A := _root_.Matrix.vecMulVec (fun i ↦ w i) (fun j ↦ v j)
  let T := _root_.Matrix.toEuclideanLin A
  rw [traceNorm_eq_nuclear]
  have hrank : Module.finrank ℝ (LinearMap.range T) ≤ 1 := by
    have hsub : LinearMap.range T ≤ Submodule.span ℝ {w} := by
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨∑ j, v j * x j, ?_⟩
      ext i
      simp only [T, A, toEuclideanLin_apply_coord, _root_.Matrix.vecMulVec_apply,
        PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card {w} |>.trans (by simp))
  have hle :=
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply T
  have hsq : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) T ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
      (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ) T]
    have hentry : ∀ (j : n) (i : m),
        ‖inner ℝ (EuclideanSpace.basisFun m ℝ i) (T (EuclideanSpace.basisFun n ℝ j))‖ ^ 2 =
          w i ^ 2 * v j ^ 2 := by
      intro j i
      have hval : inner ℝ (EuclideanSpace.basisFun m ℝ i) (T (EuclideanSpace.basisFun n ℝ j)) =
          w i * v j := by
        simp [T, A, EuclideanSpace.basisFun_apply, toEuclideanLin_apply_coord,
          _root_.Matrix.vecMulVec_apply, PiLp.inner_apply, EuclideanSpace.single]
      rw [hval, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hentry]; rw [Finset.sum_comm]
    have hw2 : ‖w‖ ^ 2 = ∑ i : m, w i ^ 2 := by
      simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hv2 : ‖v‖ ^ 2 = ∑ j : n, v j ^ 2 := by
      simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hw2, hv2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) T = ‖w‖ * ‖v‖ := by
    rw [← Real.sqrt_sq (apply_nonneg _ _), hsq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsqrt : √(Module.finrank ℝ (LinearMap.range T) : ℝ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show (Module.finrank ℝ (LinearMap.range T) : ℝ) ≤ 1 by
      exact_mod_cast hrank)
  calc TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ _ _ T
      ≤ √(Module.finrank ℝ (LinearMap.range T) : ℝ) * (‖w‖ * ‖v‖) := by rwa [hfrob] at hle
    _ ≤ 1 * (‖w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hsqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖w‖ * ‖v‖ := one_mul _

private theorem orthonormal_sum_vecMulVec_op {ι : Type*} [Fintype ι] [Fintype m] [Fintype n]
    {w : ι → EuclideanSpace ℝ m} {v : ι → EuclideanSpace ℝ n}
    (hw : Orthonormal ℝ w) (hv : Orthonormal ℝ v)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ∑ i, ∑ j, (∑ s : ι, w s i * v s j) * x i * y j ≤ 1 * ‖x‖ * ‖y‖ := by
  have hrew : (∑ i, ∑ j, (∑ s : ι, w s i * v s j) * x i * y j) =
      ∑ s : ι, inner ℝ (w s) x * inner ℝ (v s) y := by
    calc (∑ i, ∑ j, (∑ s : ι, w s i * v s j) * x i * y j)
        = ∑ i, ∑ j, ∑ s : ι, (x i * w s i) * (y j * v s j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ s : ι, (∑ i, x i * w s i) * (∑ j, y j * v s j) := by
          rw [sum_triple_swap]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ s : ι, inner ℝ (w s) x * inner ℝ (v s) y := by
          simp [PiLp.inner_apply]
  rw [hrew, one_mul]
  have h1 : (∑ s : ι, inner ℝ (w s) x * inner ℝ (v s) y) ≤
      ∑ s : ι, |inner ℝ (w s) x| * |inner ℝ (v s) y| :=
    Finset.sum_le_sum fun _ _ ↦ by rw [← abs_mul]; exact le_abs_self _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun s : ι ↦ |inner ℝ (w s) x|) (fun s : ι ↦ |inner ℝ (v s) y|)
  have hbw : √(∑ s : ι, |inner ℝ (w s) x| ^ 2) ≤ ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs] using hw.sum_inner_products_le x)
  have hbv : √(∑ s : ι, |inner ℝ (v s) y| ^ 2) ≤ ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y)]
    exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs] using hv.sum_inner_products_le y)
  exact h1.trans (hcs.trans (mul_le_mul hbw hbv (Real.sqrt_nonneg _) (norm_nonneg x)))

private theorem orthonormal_frobenius_pairing {ι : Type*} [Fintype ι] [Fintype m] [Fintype n]
    {w : ι → EuclideanSpace ℝ m} {v : ι → EuclideanSpace ℝ n}
    (hw : Orthonormal ℝ w) (hv : Orthonormal ℝ v) (σ : ι → ℝ) :
    (∑ i : m, ∑ j : n, (∑ s : ι, w s i * v s j) * (∑ t : ι, σ t * (w t i * v t j))) =
      ∑ t : ι, σ t := by
  classical
  have horth_w : ∀ s t : ι, (∑ i : m, w s i * w t i) = if s = t then 1 else 0 := fun s t ↦ by
    simpa [PiLp.inner_apply, mul_comm] using orthonormal_iff_ite.mp hw s t
  have horth_v : ∀ s t : ι, (∑ j : n, v s j * v t j) = if s = t then 1 else 0 := fun s t ↦ by
    simpa [PiLp.inner_apply, mul_comm] using orthonormal_iff_ite.mp hv s t
  calc (∑ i, ∑ j, (∑ s, w s i * v s j) * (∑ t, σ t * (w t i * v t j)))
      = ∑ i, ∑ j, ∑ t, σ t * ∑ s, (w s i * w t i) * (v s j * v t j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ t, σ t * ∑ s, (∑ i, w s i * w t i) * (∑ j, v s j * v t j) := by
        rw [sum_triple_swap]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [sum_triple_swap]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ t, σ t := by simp_rw [horth_w, horth_v]; simp

/-- A nonnegative linear combination of rank-one outer products of two orthonormal systems has
trace norm equal to the sum of the coefficients. -/
theorem traceNorm_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] [Fintype m] [Fintype n]
    {M : _root_.Matrix m n ℝ} {w : ι → EuclideanSpace ℝ m} {v : ι → EuclideanSpace ℝ n}
    {σ : ι → ℝ} (hw : Orthonormal ℝ w) (hv : Orthonormal ℝ v) (hσ : ∀ s, 0 ≤ σ s)
    (hM : M = ∑ s : ι, σ s • _root_.Matrix.vecMulVec (fun i ↦ w s i) (fun j ↦ v s j)) :
    traceNorm M = ∑ s : ι, σ s := by
  apply le_antisymm
  · rw [hM]
    calc traceNorm (∑ s : ι, σ s • _root_.Matrix.vecMulVec (fun i ↦ w s i) (fun j ↦ v s j))
        ≤ ∑ s : ι, traceNorm (σ s • _root_.Matrix.vecMulVec (fun i ↦ w s i) (fun j ↦ v s j)) := by
          classical
          induction (Finset.univ : Finset ι) using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (traceNorm_add_le _ _).trans (add_le_add_right ih _)
      _ ≤ ∑ s : ι, σ s := Finset.sum_le_sum fun s _ ↦ by
          rw [traceNorm_smul, abs_of_nonneg (hσ s)]
          calc σ s * traceNorm (_root_.Matrix.vecMulVec (fun i ↦ w s i) (fun j ↦ v s j))
              ≤ σ s * (‖w s‖ * ‖v s‖) :=
                mul_le_mul_of_nonneg_left (traceNorm_vecMulVec_le _ _) (hσ s)
            _ = σ s := by simp [hw.1 s, hv.1 s]
  · let Z : _root_.Matrix m n ℝ := _root_.Matrix.of fun i j ↦ ∑ s : ι, w s i * v s j
    have h1 := frobenius_inner_le_mul_traceNorm Z M (orthonormal_sum_vecMulVec_op hw hv)
    have hZM : (∑ i, ∑ j, Z i j * M i j) = ∑ t : ι, σ t := by
      rw [hM]
      simpa only [Z, _root_.Matrix.of_apply, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
        _root_.Matrix.vecMulVec_apply, smul_eq_mul] using orthonormal_frobenius_pairing hw hv σ
    linarith

/-- Cauchy--Schwarz bound `traceNorm (U * V) ≤ ‖U‖_F * ‖V‖_F` in terms of entrywise sums of
squares. -/
theorem traceNorm_mul_le_frobenius [Fintype m] [Fintype k] [Fintype n]
    (U : _root_.Matrix m k ℝ) (V : _root_.Matrix k n ℝ) :
    traceNorm (U * V) ≤ √(∑ i, ∑ r, U i r ^ 2) * √(∑ r, ∑ j, V r j ^ 2) := by
  obtain ⟨v, w, σ, hv, hw, _, hsum, hUV⟩ := exists_orthonormal_svd (U * V)
  let Z : _root_.Matrix m n ℝ := _root_.Matrix.of fun i j ↦ ∑ s, w s i * v s j
  have htr : traceNorm (U * V) = ∑ i, ∑ j, Z i j * (U * V) i j := by
    rw [← hsum, ← orthonormal_frobenius_pairing hw hv σ]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hUV i j]; simp only [Z, _root_.Matrix.of_apply, mul_assoc]
  rw [htr]
  let uCol : k → EuclideanSpace ℝ m := fun r ↦ WithLp.toLp 2 (fun i ↦ U i r)
  let vRow : k → EuclideanSpace ℝ n := fun r ↦ WithLp.toLp 2 (fun j ↦ V r j)
  calc ∑ i, ∑ j, Z i j * (U * V) i j
      = ∑ i, ∑ j, ∑ r : k, Z i j * U i r * V r j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [_root_.Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ r : k, ∑ i, ∑ j, Z i j * U i r * V r j := sum_triple_swap _
    _ ≤ ∑ r : k, ‖uCol r‖ * ‖vRow r‖ := Finset.sum_le_sum fun r _ ↦ by
        have h := orthonormal_sum_vecMulVec_op hw hv (uCol r) (vRow r)
        simpa only [Z, _root_.Matrix.of_apply, uCol, vRow, one_mul] using h
    _ ≤ √(∑ r : k, ‖uCol r‖ ^ 2) * √(∑ r : k, ‖vRow r‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r ↦ ‖uCol r‖) (fun r ↦ ‖vRow r‖)
    _ = √(∑ i, ∑ r, U i r ^ 2) * √(∑ r, ∑ j, V r j ^ 2) := by
        have hu : (∑ r : k, ‖uCol r‖ ^ 2) = ∑ i, ∑ r, U i r ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [uCol, EuclideanSpace.norm_eq,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hv' : (∑ r : k, ‖vRow r‖ ^ 2) = ∑ r, ∑ j, V r j ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp [vRow, EuclideanSpace.norm_eq,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [hu, hv']

/-- Multiplicativity of `traceNorm` under Kronecker product. -/
theorem traceNorm_kronecker [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : _root_.Matrix m n ℝ) (B : _root_.Matrix m' n' ℝ) :
    traceNorm (A ⊗ₖ B) = traceNorm A * traceNorm B := by
  obtain ⟨vA, wA, σA, hvA, hwA, hσA, hsumA, hA⟩ := exists_orthonormal_svd A
  obtain ⟨vB, wB, σB, hvB, hwB, hσB, hsumB, hB⟩ := exists_orthonormal_svd B
  let wAB : Fin (min (Fintype.card n) (Fintype.card m)) ×
      Fin (min (Fintype.card n') (Fintype.card m')) → EuclideanSpace ℝ (m × m') :=
    fun p ↦ WithLp.toLp 2 (fun i ↦ wA p.1 i.1 * wB p.2 i.2)
  let vAB : Fin (min (Fintype.card n) (Fintype.card m)) ×
      Fin (min (Fintype.card n') (Fintype.card m')) → EuclideanSpace ℝ (n × n') :=
    fun p ↦ WithLp.toLp 2 (fun j ↦ vA p.1 j.1 * vB p.2 j.2)
  have hwAB : Orthonormal ℝ wAB := by
    rw [orthonormal_iff_ite]
    rintro ⟨s₁, s₂⟩ ⟨t₁, t₂⟩
    have hinner : inner ℝ (wAB (s₁, s₂)) (wAB (t₁, t₂)) =
        inner ℝ (wA s₁) (wA t₁) * inner ℝ (wB s₂) (wB t₂) := by
      simp only [wAB, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, orthonormal_iff_ite.mp hwA, orthonormal_iff_ite.mp hwB]
    by_cases h1 : s₁ = t₁ <;> by_cases h2 : s₂ = t₂ <;> simp [h1, h2]
  have hvAB : Orthonormal ℝ vAB := by
    rw [orthonormal_iff_ite]
    rintro ⟨s₁, s₂⟩ ⟨t₁, t₂⟩
    have hinner : inner ℝ (vAB (s₁, s₂)) (vAB (t₁, t₂)) =
        inner ℝ (vA s₁) (vA t₁) * inner ℝ (vB s₂) (vB t₂) := by
      simp only [vAB, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, orthonormal_iff_ite.mp hvA, orthonormal_iff_ite.mp hvB]
    by_cases h1 : s₁ = t₁ <;> by_cases h2 : s₂ = t₂ <;> simp [h1, h2]
  have hdecomp : A ⊗ₖ B = ∑ p, (σA p.1 * σB p.2) •
      _root_.Matrix.vecMulVec (fun i ↦ wAB p i) (fun j ↦ vAB p j) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [_root_.Matrix.kroneckerMap_apply, hA, hB, _root_.Matrix.sum_apply,
      _root_.Matrix.smul_apply, _root_.Matrix.vecMulVec_apply, smul_eq_mul,
      Fintype.sum_prod_type, Finset.sum_mul, wAB, vAB]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [traceNorm_eq_sum_of_orthonormal hwAB hvAB (fun p ↦ mul_nonneg (hσA p.1) (hσB p.2)) hdecomp,
    Fintype.sum_prod_type, ← hsumA, ← hsumB, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum Finset.univ σB (σA r)).symm

/-- For a real symmetric (Hermitian) matrix `A`, its trace norm equals the sum of the absolute
values of its eigenvalues. -/
theorem traceNorm_eq_sum_abs_eigenvalues [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n ℝ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i : n, |hA.eigenvalues i| := by
  let b := hA.eigenvectorBasis
  let w : n → EuclideanSpace ℝ n := fun k ↦
    if 0 ≤ hA.eigenvalues k then b k else -(b k)
  have hw : Orthonormal ℝ w := orthonormal_iff_ite.mpr fun i j ↦ by
    have hij := orthonormal_iff_ite.mp b.orthonormal i j
    by_cases heq : i = j
    · subst heq; by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [w, hi]
    · by_cases hi : 0 ≤ hA.eigenvalues i <;> by_cases hj : 0 ≤ hA.eigenvalues j <;>
        simp [w, hi, hj, hij, heq]
  have hdecomp : A = ∑ k : n, |hA.eigenvalues k| •
      _root_.Matrix.vecMulVec (fun i ↦ w k i) (fun j ↦ b k j) := by
    ext i j
    have happ : A i j = ∑ k : n, hA.eigenvalues k * b k i * b k j := by
      rw [congr_fun (congr_fun hA.spectral_theorem i) j]
      simp [b, _root_.Matrix.mul_apply, _root_.Matrix.diagonal_apply,
        _root_.Matrix.IsHermitian.eigenvectorUnitary_apply, mul_assoc, mul_comm]
    rw [happ]
    simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w]; split_ifs with hk
    · rw [abs_of_nonneg hk, mul_assoc]
    · rw [abs_of_neg (lt_of_not_ge hk), PiLp.neg_apply]; ring
  exact traceNorm_eq_sum_of_orthonormal hw b.orthonormal (fun _ ↦ abs_nonneg _) hdecomp

end TraceNorm

section Gamma2

variable {m n k m' n' : Type*}

/-- The $\gamma_2$ factorization norm of a finite real matrix `M`, defined as the infimum of
`rowL2Norm U * colL2Norm V` over all finite-dimensional factorizations `M = U * V`. -/
noncomputable def gamma2 [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) : ℝ :=
  sInf {t : ℝ | ∃ (d : ℕ) (U : _root_.Matrix m (Fin d) ℝ) (V : _root_.Matrix (Fin d) n ℝ),
    M = U * V ∧ rowL2Norm U * colL2Norm V = t}

private theorem gamma2Set_nonempty [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    {t : ℝ | ∃ (d : ℕ) (U : _root_.Matrix m (Fin d) ℝ) (V : _root_.Matrix (Fin d) n ℝ),
      M = U * V ∧ rowL2Norm U * colL2Norm V = t}.Nonempty := by
  classical
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let U : _root_.Matrix m (Fin (Fintype.card n)) ℝ := M.submatrix id e
  let V : _root_.Matrix (Fin (Fintype.card n)) n ℝ := (1 : _root_.Matrix n n ℝ).submatrix e id
  refine ⟨rowL2Norm U * colL2Norm V, Fintype.card n, U, V, ?_, rfl⟩
  ext i j
  simp only [U, V, _root_.Matrix.mul_apply, _root_.Matrix.submatrix_apply, id_eq,
    _root_.Matrix.one_apply]
  have := e.sum_comp (fun x ↦ M i x * if x = j then (1 : ℝ) else 0)
  rw [this]; simp

private theorem gamma2Set_bddBelow [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    BddBelow {t : ℝ | ∃ (d : ℕ) (U : _root_.Matrix m (Fin d) ℝ) (V : _root_.Matrix (Fin d) n ℝ),
      M = U * V ∧ rowL2Norm U * colL2Norm V = t} :=
  ⟨0, by rintro _ ⟨_, U, V, _, rfl⟩; exact mul_nonneg (rowL2Norm_nonneg U) (colL2Norm_nonneg V)⟩

/-- The factorization norm `gamma2 M` is nonnegative. -/
theorem gamma2_nonneg [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) : 0 ≤ gamma2 M :=
  le_csInf (gamma2Set_nonempty M) fun _ ⟨_, U, V, _, h⟩ ↦
    h ▸ mul_nonneg (rowL2Norm_nonneg U) (colL2Norm_nonneg V)

/-- Any factorization `M = U * V` over a finite inner index type `k` gives
`gamma2 M ≤ rowL2Norm U * colL2Norm V`. -/
theorem gamma2_le_of_factorization [Fintype m] [Fintype k] [Fintype n]
    {M : _root_.Matrix m n ℝ} (U : _root_.Matrix m k ℝ) (V : _root_.Matrix k n ℝ)
    (hM : M = U * V) :
    gamma2 M ≤ rowL2Norm U * colL2Norm V := by
  let e : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  have hmul : M = U.submatrix id e * V.submatrix e id := by
    rw [hM]; ext i j
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.submatrix_apply, id_eq]
    exact (e.sum_comp (fun r ↦ U i r * V r j)).symm
  rw [← rowL2Norm_submatrix_equiv_right U e, ← colL2Norm_submatrix_equiv_left V e]
  exact csInf_le (gamma2Set_bddBelow M) ⟨Fintype.card k, _, _, hmul, rfl⟩

/-- Positive semidefinite block-matrix characterization of a factorization norm bound. -/
theorem exists_posSemidef_fromBlocks_iff [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∃ (X : _root_.Matrix m m ℝ) (Y : _root_.Matrix n n ℝ),
      (_root_.Matrix.fromBlocks X M Mᵀ Y).PosSemidef ∧
      (∀ i, X i i ≤ t) ∧ (∀ j, Y j j ≤ t)) ↔
    (∃ (d : ℕ) (U : _root_.Matrix m (Fin d) ℝ) (V : _root_.Matrix (Fin d) n ℝ),
      M = U * V ∧ rowL2Norm U * colL2Norm V ≤ t) := by
  constructor
  · rintro ⟨X, Y, hG, hX, hY⟩
    classical
    let S := CFC.sqrt (_root_.Matrix.fromBlocks X M Mᵀ Y)
    have hSS : S * Sᵀ = _root_.Matrix.fromBlocks X M Mᵀ Y := hG.sqrt_mul_transpose_sqrt
    let U : _root_.Matrix m (m ⊕ n) ℝ := _root_.Matrix.of fun i r ↦ S (Sum.inl i) r
    let V : _root_.Matrix (m ⊕ n) n ℝ := _root_.Matrix.of fun r j ↦ S (Sum.inr j) r
    have hM : M = U * V := by
      ext i j
      have := congr_fun (congr_fun hSS (Sum.inl i)) (Sum.inr j)
      simpa [U, V, _root_.Matrix.mul_apply, _root_.Matrix.fromBlocks_apply₁₂] using this.symm
    have hU : rowL2Norm U ≤ √t := (rowL2Norm_le_iff (Real.sqrt_nonneg t)).mpr fun i ↦ by
      apply Real.sqrt_le_sqrt
      have heq : (∑ r : m ⊕ n, U i r ^ 2) = X i i := by
        simpa [U, sq, _root_.Matrix.mul_apply, _root_.Matrix.fromBlocks_apply₁₁] using
          congr_fun (congr_fun hSS (Sum.inl i)) (Sum.inl i)
      exact heq ▸ hX i
    have hV : colL2Norm V ≤ √t := (colL2Norm_le_iff (Real.sqrt_nonneg t)).mpr fun j ↦ by
      apply Real.sqrt_le_sqrt
      have heq : (∑ r : m ⊕ n, V r j ^ 2) = Y j j := by
        simpa [V, sq, _root_.Matrix.mul_apply, _root_.Matrix.fromBlocks_apply₂₂] using
          congr_fun (congr_fun hSS (Sum.inr j)) (Sum.inr j)
      exact heq ▸ hY j
    let e : Fin (Fintype.card (m ⊕ n)) ≃ m ⊕ n := (Fintype.equivFin (m ⊕ n)).symm
    refine ⟨Fintype.card (m ⊕ n), U.submatrix id e, V.submatrix e id, ?_, ?_⟩
    · rw [hM]; ext i j
      simp only [_root_.Matrix.mul_apply, _root_.Matrix.submatrix_apply, id_eq]
      exact (e.sum_comp (fun r ↦ U i r * V r j)).symm
    · rw [rowL2Norm_submatrix_equiv_right, colL2Norm_submatrix_equiv_left]
      exact (mul_le_mul hU hV (colL2Norm_nonneg V) (Real.sqrt_nonneg t)).trans_eq
        (Real.mul_self_sqrt ht)
  · rintro ⟨d, U, V, rfl, hUV⟩
    by_cases hU0 : rowL2Norm U = 0
    · have hUz : U = 0 := by
        ext i r
        have h0 := sum_row_sq_le_rowL2Norm_sq U i
        rw [hU0, zero_pow two_ne_zero] at h0
        exact sq_eq_zero_iff.mp (le_antisymm
          ((Finset.single_le_sum (f := fun r ↦ U i r ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ r)).trans h0) (sq_nonneg _))
      refine ⟨0, 0, ?_, fun _ ↦ ht, fun _ ↦ ht⟩
      have hz : _root_.Matrix.fromBlocks (0 : _root_.Matrix m m ℝ) (U * V) (U * V)ᵀ
          (0 : _root_.Matrix n n ℝ) = 0 := by
        subst hUz; ext (i | j) (i' | j') <;> simp
      rw [hz]; exact _root_.Matrix.PosSemidef.zero
    · by_cases hV0 : colL2Norm V = 0
      · have hVz : V = 0 := by
          ext r j
          have h0 := sum_col_sq_le_colL2Norm_sq V j
          rw [hV0, zero_pow two_ne_zero] at h0
          exact sq_eq_zero_iff.mp (le_antisymm
            ((Finset.single_le_sum (f := fun r ↦ V r j ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ r)).trans h0) (sq_nonneg _))
        refine ⟨0, 0, ?_, fun _ ↦ ht, fun _ ↦ ht⟩
        have hz : _root_.Matrix.fromBlocks (0 : _root_.Matrix m m ℝ) (U * V) (U * V)ᵀ
            (0 : _root_.Matrix n n ℝ) = 0 := by
          subst hVz; ext (i | j) (i' | j') <;> simp
        rw [hz]; exact _root_.Matrix.PosSemidef.zero
      · have ha : 0 < rowL2Norm U := lt_of_le_of_ne (rowL2Norm_nonneg U) (Ne.symm hU0)
        have hb : 0 < colL2Norm V := lt_of_le_of_ne (colL2Norm_nonneg V) (Ne.symm hV0)
        let s := √(colL2Norm V / rowL2Norm U)
        have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hb ha)
        let U' := s • U
        let V' := s⁻¹ • V
        let W : _root_.Matrix (m ⊕ n) (Fin d) ℝ :=
          _root_.Matrix.of fun x r ↦ Sum.casesOn x (fun i ↦ U' i r) (fun j ↦ V' r j)
        have hblock : W * Wᵀ =
            _root_.Matrix.fromBlocks (U' * U'ᵀ) (U * V) (U * V)ᵀ (V'ᵀ * V') := by
          ext (i | j) (i' | j')
          · simp [W, _root_.Matrix.mul_apply]
          · simp only [W, U', V', _root_.Matrix.mul_apply, _root_.Matrix.of_apply,
              _root_.Matrix.transpose_apply, _root_.Matrix.smul_apply, smul_eq_mul,
              _root_.Matrix.fromBlocks_apply₁₂]
            exact Finset.sum_congr rfl fun r _ ↦ by field_simp
          · simp only [W, U', V', _root_.Matrix.mul_apply, _root_.Matrix.of_apply,
              _root_.Matrix.transpose_apply, _root_.Matrix.smul_apply, smul_eq_mul,
              _root_.Matrix.fromBlocks_apply₂₁]
            exact Finset.sum_congr rfl fun r _ ↦ by field_simp
          · simp [W, _root_.Matrix.mul_apply]
        have hpsd : (W * Wᵀ).PosSemidef := by
          simpa using _root_.Matrix.posSemidef_self_mul_conjTranspose W
        refine ⟨U' * U'ᵀ, V'ᵀ * V', hblock ▸ hpsd, ?_, ?_⟩
        · intro i
          have h1 : (U' * U'ᵀ) i i = s ^ 2 * ∑ r, U i r ^ 2 := by
            simp only [U', _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
              _root_.Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1, Real.sq_sqrt (div_nonneg hb.le ha.le)]
          calc colL2Norm V / rowL2Norm U * ∑ r, U i r ^ 2
              ≤ colL2Norm V / rowL2Norm U * rowL2Norm U ^ 2 :=
                mul_le_mul_of_nonneg_left (sum_row_sq_le_rowL2Norm_sq U i) (div_nonneg hb.le ha.le)
            _ = rowL2Norm U * colL2Norm V := by field_simp
            _ ≤ t := hUV
        · intro j
          have h1 : (V'ᵀ * V') j j = (s ^ 2)⁻¹ * ∑ r, V r j ^ 2 := by
            simp only [V', _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
              _root_.Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1, Real.sq_sqrt (div_nonneg hb.le ha.le), inv_div]
          calc rowL2Norm U / colL2Norm V * ∑ r, V r j ^ 2
              ≤ rowL2Norm U / colL2Norm V * colL2Norm V ^ 2 :=
                mul_le_mul_of_nonneg_left (sum_col_sq_le_colL2Norm_sq V j) (div_nonneg ha.le hb.le)
            _ = rowL2Norm U * colL2Norm V := by field_simp
            _ ≤ t := hUV

/-- Entrywise bound `|G x y| ≤ B` for any real symmetric positive semidefinite matrix `G` whose
diagonal entries are at most `B`. -/
theorem abs_entry_le_of_posSemidef {ι : Type*} [Finite ι]
    {G : _root_.Matrix ι ι ℝ} (hG : G.PosSemidef) {B : ℝ} (hdiag : ∀ x, G x x ≤ B)
    (x y : ι) : |G x y| ≤ B := by
  classical
  cases nonempty_fintype ι
  have hq := (_root_.Matrix.posSemidef_iff_dotProduct_mulVec.mp hG).2
  have hsym : G y x = G x y := by simpa using congr_fun (congr_fun hG.isHermitian x) y
  have hdiag_nn : ∀ z, 0 ≤ G z z := fun z ↦ by
    simpa [dotProduct, _root_.Matrix.mulVec, Pi.single_apply] using hq (Pi.single z 1)
  have hquad : ∀ s : ℝ, 0 ≤ G x x + 2 * s * G x y + s ^ 2 * G y y := by
    intro s
    by_cases hxy : x = y
    · subst hxy
      rw [show G x x + 2 * s * G x x + s ^ 2 * G x x = (1 + s) ^ 2 * G x x by ring]
      exact mul_nonneg (sq_nonneg _) (hdiag_nn x)
    · let v : ι → ℝ := Pi.single x 1 + Pi.single y s
      have hv := hq v
      have hmv : ∀ z, (G *ᵥ v) z = G z x + s * G z y := fun z ↦ by
        simp [v, _root_.Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
          Pi.single_apply, mul_comm]
      have hdp : star v ⬝ᵥ G *ᵥ v = G x x + 2 * s * G x y + s ^ 2 * G y y := by
        simp [dotProduct, hmv, v, add_mul, Finset.sum_add_distrib, Pi.single_apply]
        linarith [congrArg (s * ·) hsym]
      rwa [hdp] at hv
  rw [abs_le]
  constructor <;> linarith [hquad 1, hquad (-1), hdiag x, hdiag y]

/-- Exact positive semidefinite block-matrix attainment of `gamma2 M`. -/
theorem exists_posSemidef_fromBlocks_gamma2 [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) :
    ∃ (X : _root_.Matrix m m ℝ) (Y : _root_.Matrix n n ℝ),
      (_root_.Matrix.fromBlocks X M Mᵀ Y).PosSemidef ∧
      (∀ i, X i i ≤ gamma2 M) ∧ (∀ j, Y j j ≤ gamma2 M) := by
  have hseq : ∀ k : ℕ, ∃ G : _root_.Matrix (m ⊕ n) (m ⊕ n) ℝ,
      G.PosSemidef ∧
      (∀ i j, G (Sum.inl i) (Sum.inr j) = M i j) ∧
      (∀ x, G x x ≤ gamma2 M + 1 / ((k : ℝ) + 1)) := by
    intro k
    have hinv : 0 < 1 / ((k : ℝ) + 1) := div_pos one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hlt : gamma2 M < gamma2 M + 1 / ((k : ℝ) + 1) := by linarith
    obtain ⟨t, ⟨d, U, V, hM, rfl⟩, htk⟩ := exists_lt_of_csInf_lt (gamma2Set_nonempty M) hlt
    have ht0 : 0 ≤ gamma2 M + 1 / ((k : ℝ) + 1) := by linarith [gamma2_nonneg M]
    obtain ⟨X, Y, hG, hX, hY⟩ :=
      (exists_posSemidef_fromBlocks_iff M ht0).mpr ⟨d, U, V, hM, htk.le⟩
    exact ⟨_root_.Matrix.fromBlocks X M Mᵀ Y, hG, fun _ _ ↦ rfl, fun x ↦ Sum.casesOn x hX hY⟩
  choose G hGpos hGM hGdiag using hseq
  let B : ℝ := gamma2 M + 1
  let K : Set ((m ⊕ n) → (m ⊕ n) → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k : ℕ, (G k : (m ⊕ n) → (m ⊕ n) → ℝ) ∈ K := fun k x _ y _ ↦ by
    have hle : gamma2 M + 1 / ((k : ℝ) + 1) ≤ B := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith
    exact abs_le.mp (abs_entry_le_of_posSemidef (hGpos k) (fun z ↦ (hGdiag k z).trans hle) x y)
  obtain ⟨G₀f, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  let G₀ : _root_.Matrix (m ⊕ n) (m ⊕ n) ℝ := _root_.Matrix.of G₀f
  have hentry : ∀ x y, Filter.Tendsto (fun k ↦ G (φ k) x y) Filter.atTop (nhds (G₀ x y)) :=
    fun x y ↦ (show Continuous (fun H : (m ⊕ n) → (m ⊕ n) → ℝ ↦ H x y) by
      fun_prop).continuousAt.tendsto.comp hlim
  let X : _root_.Matrix m m ℝ := _root_.Matrix.of fun i i' ↦ G₀ (Sum.inl i) (Sum.inl i')
  let Y : _root_.Matrix n n ℝ := _root_.Matrix.of fun j j' ↦ G₀ (Sum.inr j) (Sum.inr j')
  have hsym : G₀.IsHermitian := by
    ext x y
    have hxy : ∀ k, G (φ k) y x = G (φ k) x y := fun k ↦ by
      simpa using congr_fun (congr_fun (hGpos (φ k)).isHermitian x) y
    exact tendsto_nhds_unique (by simpa [hxy] using hentry y x) (hentry x y)
  have hblocks : _root_.Matrix.fromBlocks X M Mᵀ Y = G₀ := by
    ext (i | j) (i' | j')
    · rfl
    · exact (tendsto_nhds_unique (hentry _ _) (by simp [hGM])).symm
    · have hs : G₀ (Sum.inr j) (Sum.inl i') = G₀ (Sum.inl i') (Sum.inr j) := by
        simpa using congr_fun (congr_fun hsym (Sum.inl i')) (Sum.inr j)
      exact (hs.trans (tendsto_nhds_unique (hentry _ _) (by simp [hGM]))).symm
    · rfl
  have hpsd : G₀.PosSemidef := _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v ↦ by
    have hcont : Continuous (fun H : (m ⊕ n) → (m ⊕ n) → ℝ ↦ ∑ x, v x * ∑ y, H x y * v y) := by
      fun_prop
    refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hvk := (_root_.Matrix.posSemidef_iff_dotProduct_mulVec.mp (hGpos (φ k))).2 v
    simp only [dotProduct, _root_.Matrix.mulVec, star_trivial] at hvk
    exact hvk⟩
  have htd : Filter.Tendsto (fun k : ℕ ↦ gamma2 M + 1 / ((φ k : ℝ) + 1)) Filter.atTop
      (nhds (gamma2 M)) := by
    have h0 := (tendsto_const_nhds (x := gamma2 M)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rwa [add_zero] at h0
  exact ⟨X, Y, hblocks.symm ▸ hpsd,
    fun i ↦ le_of_tendsto_of_tendsto (hentry (Sum.inl i) (Sum.inl i)) htd
      (Filter.Eventually.of_forall fun k ↦ hGdiag (φ k) (Sum.inl i)),
    fun j ↦ le_of_tendsto_of_tendsto (hentry (Sum.inr j) (Sum.inr j)) htd
      (Filter.Eventually.of_forall fun k ↦ hGdiag (φ k) (Sum.inr j))⟩

/-- Every matrix `M` with `gamma2 M ≤ γ` admits a balanced factorization `M = U * V` with
`rowL2Norm U ^ 2 ≤ γ` and `colL2Norm V ^ 2 ≤ γ`. -/
theorem exists_balanced_factorization [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) {γ : ℝ} (hγ : gamma2 M ≤ γ) :
    ∃ (d : ℕ) (U : _root_.Matrix m (Fin d) ℝ) (V : _root_.Matrix (Fin d) n ℝ),
      M = U * V ∧ rowL2Norm U ≤ √γ ∧ colL2Norm V ≤ √γ ∧
      rowL2Norm U ^ 2 ≤ γ ∧ colL2Norm V ^ 2 ≤ γ := by
  classical
  have hγ0 : 0 ≤ γ := (gamma2_nonneg M).trans hγ
  obtain ⟨X, Y, hG, hX, hY⟩ := exists_posSemidef_fromBlocks_gamma2 M
  let S := CFC.sqrt (_root_.Matrix.fromBlocks X M Mᵀ Y)
  have hSS : S * Sᵀ = _root_.Matrix.fromBlocks X M Mᵀ Y := hG.sqrt_mul_transpose_sqrt
  let e : Fin (Fintype.card (m ⊕ n)) ≃ m ⊕ n := (Fintype.equivFin (m ⊕ n)).symm
  let U : _root_.Matrix m (Fin (Fintype.card (m ⊕ n))) ℝ :=
    _root_.Matrix.of fun i r ↦ S (Sum.inl i) (e r)
  let V : _root_.Matrix (Fin (Fintype.card (m ⊕ n))) n ℝ :=
    _root_.Matrix.of fun r j ↦ S (Sum.inr j) (e r)
  have hU2 : rowL2Norm U ^ 2 ≤ γ := (rowL2Norm_sq_le_iff hγ0).mpr fun i ↦ by
    have h1 : (∑ r, U i r ^ 2) = X i i := by
      simp only [U, _root_.Matrix.of_apply]
      rw [e.sum_comp (fun x ↦ S (Sum.inl i) x ^ 2)]
      simpa [sq, _root_.Matrix.mul_apply, _root_.Matrix.fromBlocks_apply₁₁] using
        congr_fun (congr_fun hSS (Sum.inl i)) (Sum.inl i)
    exact h1 ▸ (hX i).trans hγ
  have hV2 : colL2Norm V ^ 2 ≤ γ := (colL2Norm_sq_le_iff hγ0).mpr fun j ↦ by
    have h1 : (∑ r, V r j ^ 2) = Y j j := by
      simp only [V, _root_.Matrix.of_apply]
      rw [e.sum_comp (fun x ↦ S (Sum.inr j) x ^ 2)]
      simpa [sq, _root_.Matrix.mul_apply, _root_.Matrix.fromBlocks_apply₂₂] using
        congr_fun (congr_fun hSS (Sum.inr j)) (Sum.inr j)
    exact h1 ▸ (hY j).trans hγ
  refine ⟨Fintype.card (m ⊕ n), U, V, ?_, ?_, ?_, hU2, hV2⟩
  · ext i j
    simp only [U, V, _root_.Matrix.mul_apply, _root_.Matrix.of_apply]
    rw [e.sum_comp (fun x ↦ S (Sum.inl i) x * S (Sum.inr j) x)]
    simpa [_root_.Matrix.mul_apply, _root_.Matrix.fromBlocks_apply₁₂] using
      (congr_fun (congr_fun hSS (Sum.inl i)) (Sum.inr j)).symm
  · rw [← Real.sqrt_sq (rowL2Norm_nonneg U)]; exact Real.sqrt_le_sqrt hU2
  · rw [← Real.sqrt_sq (colL2Norm_nonneg V)]; exact Real.sqrt_le_sqrt hV2

/-- The infimum defining `gamma2 M` is attained by a finite factorization `M = U * V`. -/
theorem exists_factorization_eq_gamma2 [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    ∃ (d : ℕ) (U : _root_.Matrix m (Fin d) ℝ) (V : _root_.Matrix (Fin d) n ℝ),
      M = U * V ∧ rowL2Norm U ≤ √(gamma2 M) ∧ colL2Norm V ≤ √(gamma2 M) ∧
      rowL2Norm U * colL2Norm V = gamma2 M := by
  obtain ⟨d, U, V, hM, hU, hV, _, _⟩ := exists_balanced_factorization M le_rfl
  refine ⟨d, U, V, hM, hU, hV, le_antisymm ?_ (gamma2_le_of_factorization U V hM)⟩
  exact (mul_le_mul hU hV (colL2Norm_nonneg V) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (gamma2_nonneg M))

@[simp]
theorem gamma2_zero [Fintype m] [Fintype n] : gamma2 (0 : _root_.Matrix m n ℝ) = 0 :=
  le_antisymm
    (by simpa using gamma2_le_of_factorization (0 : _root_.Matrix m (Fin 0) ℝ) 0 (by ext; simp))
    (gamma2_nonneg _)

/-- Every entry of `M` satisfies `|M i j| ≤ gamma2 M`. -/
theorem abs_apply_le_gamma2 [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) (i : m) (j : n) :
    |M i j| ≤ gamma2 M := by
  obtain ⟨d, U, V, hM, _, _, hUV⟩ := exists_factorization_eq_gamma2 M
  rw [← hUV, hM]; exact abs_mul_apply_le_rowL2Norm_mul_colL2Norm U V i j

/-- Definiteness of `gamma2`: `gamma2 M = 0` if and only if `M = 0`. -/
@[simp]
theorem gamma2_eq_zero_iff [Fintype m] [Fintype n] {M : _root_.Matrix m n ℝ} :
    gamma2 M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, gamma2_zero]⟩
  ext i j
  have hle := abs_apply_le_gamma2 M i j
  rw [h] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- Scalar homogeneity: `gamma2 (c • M) = |c| * gamma2 M`. -/
theorem gamma2_smul [Fintype m] [Fintype n] (c : ℝ) (M : _root_.Matrix m n ℝ) :
    gamma2 (c • M) = |c| * gamma2 M := by
  by_cases hc : c = 0
  · simp [hc]
  · have hle : ∀ (a : ℝ) (A : _root_.Matrix m n ℝ), gamma2 (a • A) ≤ |a| * gamma2 A := by
      intro a A
      obtain ⟨d, U, V, hA, _, _, hUV⟩ := exists_factorization_eq_gamma2 A
      calc gamma2 (a • A) ≤ rowL2Norm (a • U) * colL2Norm V :=
            gamma2_le_of_factorization (a • U) V (by rw [hA, _root_.Matrix.smul_mul])
        _ = |a| * gamma2 A := by rw [rowL2Norm_smul, mul_assoc, hUV]
    refine le_antisymm (hle c M) ?_
    have h2 := hle c⁻¹ (c • M)
    rw [inv_smul_smul₀ hc, abs_inv] at h2
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h2

@[simp]
theorem gamma2_neg [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    gamma2 (-M) = gamma2 M := by simpa using gamma2_smul (-1) M

/-- Submatrix and row/column-reindexing monotonicity of `gamma2`. -/
theorem gamma2_submatrix_le [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (M : _root_.Matrix m n ℝ) (f : m' → m) (g : n' → n) :
    gamma2 (M.submatrix f g) ≤ gamma2 M := by
  obtain ⟨d, U, V, hM, _, _, hUV⟩ := exists_factorization_eq_gamma2 M
  have hfac : M.submatrix f g = U.submatrix f id * V.submatrix id g := by
    rw [hM]; ext i j; simp [_root_.Matrix.mul_apply]
  calc gamma2 (M.submatrix f g)
      ≤ rowL2Norm (U.submatrix f id) * colL2Norm (V.submatrix id g) :=
        gamma2_le_of_factorization _ _ hfac
    _ ≤ rowL2Norm U * colL2Norm V :=
        mul_le_mul (rowL2Norm_submatrix_le U f Function.injective_id)
          (colL2Norm_submatrix_le V Function.injective_id g)
          (colL2Norm_nonneg _) (rowL2Norm_nonneg _)
    _ = gamma2 M := hUV

/-- Duplicating rows or columns (reindexing along surjective maps) preserves `gamma2`. -/
theorem gamma2_submatrix_eq_of_surjective [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (M : _root_.Matrix m n ℝ) {f : m' → m} {g : n' → n}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    gamma2 (M.submatrix f g) = gamma2 M := by
  refine le_antisymm (gamma2_submatrix_le M f g) ?_
  obtain ⟨f', hf'⟩ := hf.hasRightInverse
  obtain ⟨g', hg'⟩ := hg.hasRightInverse
  have hback : (M.submatrix f g).submatrix f' g' = M := by ext i j; simp [hf' i, hg' j]
  simpa [hback] using gamma2_submatrix_le (M.submatrix f g) f' g'

/-- Padding a matrix with all-zero rows and columns does not increase `gamma2`. -/
theorem gamma2_zero_pad_le [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (M : _root_.Matrix m n ℝ) (rMap : m' → Option m) (cMap : n' → Option n) :
    gamma2 (_root_.Matrix.of fun i' j' ↦
      match rMap i', cMap j' with
      | some i, some j => M i j
      | _, _ => 0) ≤ gamma2 M := by
  obtain ⟨d, U, V, hM, _, _, hUV⟩ := exists_factorization_eq_gamma2 M
  let U' : _root_.Matrix m' (Fin d) ℝ :=
    _root_.Matrix.of fun i' r ↦ match rMap i' with | some i => U i r | none => 0
  let V' : _root_.Matrix (Fin d) n' ℝ :=
    _root_.Matrix.of fun r j' ↦ match cMap j' with | some j => V r j | none => 0
  have hfac : (_root_.Matrix.of fun i' j' ↦
      match rMap i', cMap j' with | some i, some j => M i j | _, _ => 0) = U' * V' := by
    ext i' j'
    simp only [_root_.Matrix.of_apply, _root_.Matrix.mul_apply, U', V']
    cases rMap i' <;> cases cMap j' <;> simp [hM, _root_.Matrix.mul_apply]
  have hU' : rowL2Norm U' ≤ rowL2Norm U := (rowL2Norm_le_iff (rowL2Norm_nonneg U)).mpr fun i' ↦ by
    cases h : rMap i'
    · simp [U', h, rowL2Norm_nonneg U]
    · simpa [U', h] using sqrt_sum_row_sq_le_rowL2Norm U _
  have hV' : colL2Norm V' ≤ colL2Norm V := (colL2Norm_le_iff (colL2Norm_nonneg V)).mpr fun j' ↦ by
    cases h : cMap j'
    · simp [V', h, colL2Norm_nonneg V]
    · simpa [V', h] using sqrt_sum_col_sq_le_colL2Norm V _
  calc gamma2 _ ≤ rowL2Norm U' * colL2Norm V' := gamma2_le_of_factorization U' V' hfac
    _ ≤ rowL2Norm U * colL2Norm V :=
        mul_le_mul hU' hV' (colL2Norm_nonneg V') (rowL2Norm_nonneg U)
    _ = gamma2 M := hUV

private theorem gamma2_transpose_le [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    gamma2 Mᵀ ≤ gamma2 M := by
  obtain ⟨d, U, V, hM, _, _, hUV⟩ := exists_factorization_eq_gamma2 M
  calc gamma2 Mᵀ ≤ rowL2Norm Vᵀ * colL2Norm Uᵀ :=
        gamma2_le_of_factorization Vᵀ Uᵀ (by rw [hM, _root_.Matrix.transpose_mul])
    _ = gamma2 M := by rw [rowL2Norm_transpose, colL2Norm_transpose, mul_comm, hUV]

/-- Transpose invariance of `gamma2`. -/
@[simp]
theorem gamma2_transpose [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    gamma2 Mᵀ = gamma2 M :=
  le_antisymm (gamma2_transpose_le M) (gamma2_transpose_le Mᵀ)

/-- Subadditivity (triangle inequality): `gamma2 (M + N) ≤ gamma2 M + gamma2 N`. -/
theorem gamma2_add_le [Fintype m] [Fintype n] (M N : _root_.Matrix m n ℝ) :
    gamma2 (M + N) ≤ gamma2 M + gamma2 N := by
  obtain ⟨X₁, Y₁, hG₁, hX₁, hY₁⟩ := exists_posSemidef_fromBlocks_gamma2 M
  obtain ⟨X₂, Y₂, hG₂, hX₂, hY₂⟩ := exists_posSemidef_fromBlocks_gamma2 N
  have hsum : _root_.Matrix.fromBlocks (X₁ + X₂) (M + N) (M + N)ᵀ (Y₁ + Y₂) =
      _root_.Matrix.fromBlocks X₁ M Mᵀ Y₁ + _root_.Matrix.fromBlocks X₂ N Nᵀ Y₂ := by
    ext (i | j) (i' | j') <;> simp
  have ht : 0 ≤ gamma2 M + gamma2 N := add_nonneg (gamma2_nonneg M) (gamma2_nonneg N)
  obtain ⟨d, U, V, hMN, hUV⟩ := (exists_posSemidef_fromBlocks_iff (M + N) ht).mp
    ⟨X₁ + X₂, Y₁ + Y₂, hsum ▸ hG₁.add hG₂,
      fun i ↦ add_le_add (hX₁ i) (hX₂ i), fun j ↦ add_le_add (hY₁ j) (hY₂ j)⟩
  exact (gamma2_le_of_factorization U V hMN).trans hUV

/-- Subtraction triangle inequality: `gamma2 (M - N) ≤ gamma2 M + gamma2 N`. -/
theorem gamma2_sub_le [Fintype m] [Fintype n] (M N : _root_.Matrix m n ℝ) :
    gamma2 (M - N) ≤ gamma2 M + gamma2 N := by
  simpa [sub_eq_add_neg] using gamma2_add_le M (-N)

/-- Upper bound `gamma2 M ≤ rowL2Norm M`. -/
theorem gamma2_le_rowL2Norm [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    gamma2 M ≤ rowL2Norm M := by
  classical
  calc gamma2 M ≤ rowL2Norm M * colL2Norm (1 : _root_.Matrix n n ℝ) :=
        gamma2_le_of_factorization M 1 (_root_.Matrix.mul_one M).symm
    _ ≤ rowL2Norm M * 1 := mul_le_mul_of_nonneg_left colL2Norm_one_le (rowL2Norm_nonneg M)
    _ = rowL2Norm M := mul_one _

/-- Upper bound `gamma2 M ≤ colL2Norm M`. -/
theorem gamma2_le_colL2Norm [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    gamma2 M ≤ colL2Norm M := by
  rw [← gamma2_transpose]; exact gamma2_le_rowL2Norm Mᵀ

/-- The all-ones matrix satisfies `gamma2 J ≤ 1`. -/
theorem gamma2_ones_le_one [Fintype m] [Fintype n] :
    gamma2 (_root_.Matrix.of fun (_ : m) (_ : n) ↦ (1 : ℝ)) ≤ 1 := by
  let U : _root_.Matrix m (Fin 1) ℝ := _root_.Matrix.of fun _ _ ↦ 1
  let V : _root_.Matrix (Fin 1) n ℝ := _root_.Matrix.of fun _ _ ↦ 1
  have hU : rowL2Norm U ≤ 1 := (rowL2Norm_le_iff zero_le_one).mpr fun _ ↦ by simp [U]
  have hV : colL2Norm V ≤ 1 := (colL2Norm_le_iff zero_le_one).mpr fun _ ↦ by simp [V]
  exact (gamma2_le_of_factorization U V (by ext; simp [U, V, _root_.Matrix.mul_apply])).trans
    ((mul_le_mul hU hV (colL2Norm_nonneg V) zero_le_one).trans_eq (one_mul 1))

/-- On nonempty index sets, the all-ones matrix satisfies `gamma2 J = 1`. -/
theorem gamma2_ones [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] :
    gamma2 (_root_.Matrix.of fun (_ : m) (_ : n) ↦ (1 : ℝ)) = 1 :=
  le_antisymm gamma2_ones_le_one <| by
    simpa using abs_apply_le_gamma2 (_root_.Matrix.of fun (_ : m) (_ : n) ↦ (1 : ℝ))
      (Classical.arbitrary m) (Classical.arbitrary n)

/-- The identity matrix satisfies `gamma2 1 ≤ 1`. -/
theorem gamma2_one_le_one [Fintype n] [DecidableEq n] :
    gamma2 (1 : _root_.Matrix n n ℝ) ≤ 1 :=
  (gamma2_le_rowL2Norm 1).trans rowL2Norm_one_le

/-- On a nonempty index set, the identity matrix satisfies `gamma2 1 = 1`. -/
theorem gamma2_one [Fintype n] [DecidableEq n] [Nonempty n] :
    gamma2 (1 : _root_.Matrix n n ℝ) = 1 :=
  le_antisymm gamma2_one_le_one <| by
    have h := abs_apply_le_gamma2 (1 : _root_.Matrix n n ℝ)
      (Classical.arbitrary n) (Classical.arbitrary n)
    simpa [_root_.Matrix.one_apply] using h

/-- Schur's bound (1911): for a real symmetric positive semidefinite matrix `M`, `gamma2 M ≤ c`
whenever `0 ≤ c` and every diagonal entry satisfies `M i i ≤ c`. -/
theorem gamma2_le_of_posSemidef [Fintype n] {M : _root_.Matrix n n ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ i, M i i ≤ c) :
    gamma2 M ≤ c := by
  classical
  let S := CFC.sqrt M
  have hSS : S * Sᵀ = M := hM.sqrt_mul_transpose_sqrt
  have hS : rowL2Norm S ≤ √c := (rowL2Norm_le_iff (Real.sqrt_nonneg c)).mpr fun i ↦ by
    apply Real.sqrt_le_sqrt
    have heq : (∑ r : n, S i r ^ 2) = M i i := by
      simpa [sq, _root_.Matrix.mul_apply] using congr_fun (congr_fun hSS i) i
    exact heq ▸ hdiag i
  calc gamma2 M ≤ rowL2Norm S * colL2Norm Sᵀ := gamma2_le_of_factorization S Sᵀ hSS.symm
    _ = rowL2Norm S * rowL2Norm S := by rw [colL2Norm_transpose]
    _ ≤ √c * √c := mul_le_mul hS hS (rowL2Norm_nonneg S) (Real.sqrt_nonneg c)
    _ = c := Real.mul_self_sqrt hc

/-- Schur's theorem (1911): for a real symmetric positive semidefinite matrix `M` on a nonempty
finite index set, `gamma2 M` equals the maximum diagonal entry of `M`. -/
theorem gamma2_eq_max_diag_of_posSemidef [Fintype n] [Nonempty n]
    {M : _root_.Matrix n n ℝ} (hM : M.PosSemidef) :
    gamma2 M = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i i) := by
  classical
  let c := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i i)
  have hi0 : 0 ≤ M (Classical.arbitrary n) (Classical.arbitrary n) := by
    simpa [dotProduct, _root_.Matrix.mulVec, Pi.single_apply] using
      (_root_.Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single (Classical.arbitrary n) 1)
  have hc : 0 ≤ c := hi0.trans (Finset.le_sup' (fun i ↦ M i i) (Finset.mem_univ _))
  refine le_antisymm
    (gamma2_le_of_posSemidef hM hc fun i ↦ Finset.le_sup' (fun j ↦ M j j) (Finset.mem_univ i)) ?_
  rw [Finset.sup'_le_iff]
  intro i _; exact (le_abs_self (M i i)).trans (abs_apply_le_gamma2 M i i)

/-- Trace-norm Hadamard lower bound:
`traceNorm (hadamard M (vecMulVec u v)) ≤ √(∑ u_i^2) * √(∑ v_j^2) * gamma2 M`. -/
theorem traceNorm_hadamard_vecMulVec_le_mul_gamma2 [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    traceNorm (hadamard M (_root_.Matrix.vecMulVec u v)) ≤
      √(∑ i, u i ^ 2) * √(∑ j, v j ^ 2) * gamma2 M := by
  obtain ⟨d, U, V, hM, _, _, hUV⟩ := exists_factorization_eq_gamma2 M
  let U' : _root_.Matrix m (Fin d) ℝ := _root_.Matrix.of fun i r ↦ u i * U i r
  let V' : _root_.Matrix (Fin d) n ℝ := _root_.Matrix.of fun r j ↦ V r j * v j
  have hfac : hadamard M (_root_.Matrix.vecMulVec u v) = U' * V' := by
    ext i j
    simp only [hadamard_apply, _root_.Matrix.vecMulVec_apply, hM, _root_.Matrix.mul_apply,
      U', V', _root_.Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hU' : √(∑ i, ∑ r, U' i r ^ 2) ≤ √(∑ i, u i ^ 2) * rowL2Norm U := by
    rw [← Real.sqrt_sq (rowL2Norm_nonneg U),
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    apply Real.sqrt_le_sqrt; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq : (∑ r, U' i r ^ 2) = u i ^ 2 * ∑ r, U i r ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ mul_pow (u i) (U i r) 2
    rw [heq]; exact mul_le_mul_of_nonneg_left (sum_row_sq_le_rowL2Norm_sq U i) (sq_nonneg _)
  have hV' : √(∑ r, ∑ j, V' r j ^ 2) ≤ √(∑ j, v j ^ 2) * colL2Norm V := by
    rw [← Real.sqrt_sq (colL2Norm_nonneg V),
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_comm]
    apply Real.sqrt_le_sqrt; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heq : (∑ r, V' r j ^ 2) = v j ^ 2 * ∑ r, V r j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (V r j * v j) ^ 2 = v j ^ 2 * V r j ^ 2; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left (sum_col_sq_le_colL2Norm_sq V j) (sq_nonneg _)
  calc traceNorm (hadamard M (_root_.Matrix.vecMulVec u v))
      = traceNorm (U' * V') := by rw [hfac]
    _ ≤ √(∑ i, ∑ r, U' i r ^ 2) * √(∑ r, ∑ j, V' r j ^ 2) := traceNorm_mul_le_frobenius U' V'
    _ ≤ (√(∑ i, u i ^ 2) * rowL2Norm U) * (√(∑ j, v j ^ 2) * colL2Norm V) :=
        mul_le_mul hU' hV' (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (rowL2Norm_nonneg U))
    _ = √(∑ i, u i ^ 2) * √(∑ j, v j ^ 2) * gamma2 M := by rw [← hUV]; ring

/-- For vectors `u`, `v` in the unit Euclidean ball,
`traceNorm (hadamard M (vecMulVec u v)) ≤ gamma2 M`. -/
theorem traceNorm_hadamard_vecMulVec_le_gamma2 [Fintype m] [Fintype n]
    (M : _root_.Matrix m n ℝ) {u : m → ℝ} {v : n → ℝ}
    (hu : ∑ i, u i ^ 2 ≤ 1) (hv : ∑ j, v j ^ 2 ≤ 1) :
    traceNorm (hadamard M (_root_.Matrix.vecMulVec u v)) ≤ gamma2 M := by
  have hu' : √(∑ i, u i ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have hv' : √(∑ j, v j ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hv
  have hprod : √(∑ i, u i ^ 2) * √(∑ j, v j ^ 2) ≤ 1 := by
    simpa using mul_le_mul hu' hv' (Real.sqrt_nonneg _) zero_le_one
  exact (traceNorm_hadamard_vecMulVec_le_mul_gamma2 M u v).trans
    (by simpa using mul_le_mul_of_nonneg_right hprod (gamma2_nonneg M))

/-- Normalized trace-norm lower bound: `traceNorm M ≤ √(card m * card n) * gamma2 M`. -/
theorem traceNorm_le_sqrt_card_mul_gamma2 [Fintype m] [Fintype n] (M : _root_.Matrix m n ℝ) :
    traceNorm M ≤ √((Fintype.card m : ℝ) * Fintype.card n) * gamma2 M := by
  have heq : hadamard M (_root_.Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) = M := by
    ext i j; simp [_root_.Matrix.vecMulVec_apply]
  have h := traceNorm_hadamard_vecMulVec_le_mul_gamma2 M (fun _ ↦ 1) (fun _ ↦ 1)
  rw [heq] at h
  simpa [Real.sqrt_mul (Nat.cast_nonneg _)] using h

/-- Any nonzero `{0, 1}`-valued matrix satisfies `1 ≤ gamma2 M`. -/
theorem one_le_gamma2_of_boolean_ne_zero [Fintype m] [Fintype n]
    {M : _root_.Matrix m n ℝ} (hbool : ∀ i j, M i j = 0 ∨ M i j = 1) (hne : M ≠ 0) :
    1 ≤ gamma2 M := by
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext i j; exact hall i j)
  obtain ⟨i, j, hij⟩ := hex
  simpa [(hbool i j).resolve_left hij] using abs_apply_le_gamma2 M i j

-- Non-vacuity check on the 2 × 2 Walsh--Hadamard sign matrix (rank 2, gamma2 = √2 > 1).
example :
    let H : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    1 < gamma2 H ∧ gamma2 H ≤ √2 := by
  intro H
  refine ⟨?_, ?_⟩
  · let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 (fun _ ↦ (√2)⁻¹)
      else WithLp.toLp 2 (fun j ↦ if j = 0 then (√2)⁻¹ else -(√2)⁻¹)
    have hw : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      intro i j; fin_cases i <;> fin_cases j <;> simp [w, PiLp.inner_apply, EuclideanSpace.single]
    have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [v, EuclideanSpace.norm_eq]
      · simp [v, PiLp.inner_apply, Fin.sum_univ_two]
      · simp [v, PiLp.inner_apply, Fin.sum_univ_two]
      · simp [v, EuclideanSpace.norm_eq]
    have hH : H = ∑ k : Fin 2, √2 •
        _root_.Matrix.vecMulVec (fun i ↦ w k i) (fun j ↦ v k j) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, w, v, Fin.sum_univ_two, _root_.Matrix.vecMulVec_apply, EuclideanSpace.single]
    have htr : traceNorm H = 2 * √2 := by
      rw [traceNorm_eq_sum_of_orthonormal hw hv (fun _ ↦ Real.sqrt_nonneg 2) hH, Fin.sum_univ_two]
      ring
    have hle := traceNorm_le_sqrt_card_mul_gamma2 H
    have hcard : √((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 := by
      rw [show (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [htr, hcard] at hle
    have h2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  · refine (gamma2_le_rowL2Norm H).trans ((rowL2Norm_le_iff (Real.sqrt_nonneg 2)).mpr fun i ↦ ?_)
    fin_cases i <;> exact Real.sqrt_le_sqrt (by simp [H])

end Gamma2

end Matrix
end PaperLib
