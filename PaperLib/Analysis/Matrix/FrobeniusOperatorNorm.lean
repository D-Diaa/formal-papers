module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# Frobenius and Euclidean Operator Norm Inequalities for Matrices

Establishes submultiplicative bounds relating the Frobenius norm on `Matrix m n ℝ` (under
`Matrix.frobeniusNormedAddCommGroup`) to the Euclidean operator norm `‖Matrix.toEuclideanCLM A‖`,
column-wise and row-wise norm decompositions, and the Frobenius norm identity for rank-one outer
products `Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v`.

## Main declarations

* `Matrix.frobenius_norm_sq_eq_sum_row`: squared Frobenius norm as the sum of squared Euclidean
  row norms.
* `Matrix.frobenius_norm_sq_eq_sum_col`: squared Frobenius norm as the sum of squared Euclidean
  column norms.
* `Matrix.frobenius_norm_mul_le_opNorm_mul_frobenius`: `‖A * B‖ ≤ ‖Matrix.toEuclideanCLM A‖ * ‖B‖`.
* `Matrix.frobenius_norm_mul_le_frobenius_mul_opNorm`: `‖A * B‖ ≤ ‖A‖ * ‖Matrix.toEuclideanCLM B‖`.
* `Matrix.frobenius_norm_replicateCol_mul_replicateRow`:
  `‖Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v‖ = ‖u‖ * ‖v‖`.
* `Matrix.frobenius_norm_replicateCol_const_one_mul_replicateRow`:
  `‖Matrix.replicateCol (Fin 1) (fun _ : m ↦ (1 : ℝ)) * Matrix.replicateRow (Fin 1) v‖ =
  Real.sqrt (Fintype.card m) * ‖v‖`.
-/

public section

open scoped BigOperators
open WithLp

namespace Matrix

section FrobeniusNormBounds

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- Squared Frobenius norm of a real matrix `A : Matrix m n ℝ` expressed as the sum of squared
Euclidean norms of its rows. -/
theorem frobenius_norm_sq_eq_sum_row {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ‖toLp 2 (A i)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Squared Frobenius norm of a real matrix `A : Matrix m n ℝ` expressed as the sum of squared
Euclidean norms of its columns. -/
theorem frobenius_norm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ‖toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [← frobenius_norm_transpose A, frobenius_norm_sq_eq_sum_row]
  rfl

/-- Submultiplicativity of the Frobenius norm with respect to the left Euclidean operator norm:
`‖A * B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖B‖`. -/
theorem frobenius_norm_mul_le_opNorm_mul_frobenius {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖B‖ := by
  have hrhs_nn : 0 ≤ ‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖B‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow, frobenius_norm_sq_eq_sum_col,
    frobenius_norm_sq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : toLp 2 (fun i : m ↦ (A * B) i j) =
      toEuclideanCLM (𝕜 := ℝ) A (toLp 2 (fun i : m ↦ B i j)) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (toLp 2 (fun i : m ↦ B i j))) 2

/-- Submultiplicativity of the Frobenius norm with respect to the right Euclidean operator norm:
`‖A * B‖ ≤ ‖A‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖`. -/
theorem frobenius_norm_mul_le_frobenius_mul_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖toEuclideanCLM (𝕜 := ℝ) B‖ := by
  have hB : ‖toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ = ‖toEuclideanCLM (𝕜 := ℝ) B‖ := by
    have hstar : toEuclideanCLM (𝕜 := ℝ) Bᵀ = star (toEuclideanCLM (𝕜 := ℝ) B) := by
      rw [← conjTranspose_eq_transpose_of_trivial B]
      exact map_star (toEuclideanCLM (𝕜 := ℝ)) B
    rw [hstar, norm_star]
  calc ‖A * B‖ = ‖(A * B)ᵀ‖ := (frobenius_norm_transpose (A * B)).symm
    _ = ‖Bᵀ * Aᵀ‖ := by rw [transpose_mul]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ * ‖Aᵀ‖ :=
        frobenius_norm_mul_le_opNorm_mul_frobenius Bᵀ Aᵀ
    _ = ‖A‖ * ‖toEuclideanCLM (𝕜 := ℝ) B‖ := by
        rw [hB, frobenius_norm_transpose, mul_comm]

/-- Exact Frobenius norm of a rank-one outer product
`Matrix.replicateCol (Fin 1) u.ofLp * Matrix.replicateRow (Fin 1) v.ofLp`:
`‖replicateCol (Fin 1) u.ofLp * replicateRow (Fin 1) v.ofLp‖ = ‖u‖ * ‖v‖`. -/
theorem frobenius_norm_replicateCol_mul_replicateRow {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ‖replicateCol (Fin 1) u.ofLp * replicateRow (Fin 1) v.ofLp‖ = ‖u‖ * ‖v‖ := by
  have hlhs_nn : 0 ≤ ‖replicateCol (Fin 1) u.ofLp * replicateRow (Fin 1) v.ofLp‖ := norm_nonneg _
  have hrhs_nn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← sq_eq_sq₀ hlhs_nn hrhs_nn, frobenius_norm_sq_eq_sum_row, mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, mul_pow]

/-- Frobenius norm of the rank-one outer product
`Matrix.replicateCol (Fin 1) (fun _ : m ↦ (1 : ℝ)) * Matrix.replicateRow (Fin 1) v.ofLp`
equals `Real.sqrt (Fintype.card m) * ‖v‖`. -/
theorem frobenius_norm_replicateCol_const_one_mul_replicateRow {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace ℝ n) :
    ‖replicateCol (Fin 1) (fun _ : m ↦ (1 : ℝ)) * replicateRow (Fin 1) v.ofLp‖ =
      Real.sqrt (Fintype.card m) * ‖v‖ := by
  let ones : EuclideanSpace ℝ m := toLp 2 (fun _ : m ↦ (1 : ℝ))
  have hones : ‖ones‖ = Real.sqrt (Fintype.card m) := by
    have hsq : ‖ones‖ ^ 2 = (Fintype.card m : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [ones]
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hsq,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (fun _ : m ↦ (1 : ℝ)) = ones.ofLp from rfl,
    frobenius_norm_replicateCol_mul_replicateRow, hones]

/-- Concrete witness: for the `2 × 2` diagonal matrix `diag(2, 1)` and the identity matrix `1`,
`‖A * 1‖ = √5` and `‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = √2`. -/
theorem frobenius_mul_opNorm_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    ‖A * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 5 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
  intro A
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_one, frobenius_norm_diagonal, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num [A]
  · rw [← diagonal_one, frobenius_norm_diagonal, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num

end FrobeniusNormBounds

end Matrix
