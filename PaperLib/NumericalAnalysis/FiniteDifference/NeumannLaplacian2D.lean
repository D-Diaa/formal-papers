module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real

/-!
# Two-Dimensional Discrete Neumann Laplacian and Tensor DCT-II Diagonalization

This module develops two-dimensional finite-difference Neumann operators on the rectangular grid
`Fin N × Fin N` uniformly for all `N : ℕ`, built from Kronecker products of the one-dimensional
path-graph forward-difference matrix `Matrix.neumannDiffMatrix N`, the 1D Neumann Laplacian
`Matrix.neumannLaplacian1D N`, and the orthonormal DCT-II matrix `Matrix.dctTwoMatrix N`:

1. **2D Neumann forward-difference incidence matrices** (`N : ℕ`):
   `Matrix.neumannDiffX N = 1 ⊗ₖ D_N` on `Fin N × Fin (N - 1)` and
   `Matrix.neumannDiffY N = D_N ⊗ₖ 1` on `Fin (N - 1) × Fin N`, together with their entrywise
   formulas and stencil actions `(D_x *ᵥ u) (i, j) = u (i, j + 1) - u (i, j)` and
   `(D_y *ᵥ u) (i, j) = u (i + 1, j) - u (i, j)`.
2. **2D discrete Neumann Laplacian on `Fin N × Fin N`**:
   `Matrix.neumannLaplacian2D N = D_xᵀ * D_x + D_yᵀ * D_y`, its Kronecker-sum representation
   `1 ⊗ₖ L_N + L_N ⊗ₖ 1`, explicit diagonal entries (`0` for `N ≤ 1`, `2` at corners, `3` on
   boundary edges, `4` in the interior for `N ≥ 2`), off-diagonal entries (`-1` at Manhattan
   distance `1`, `0` otherwise), symmetry, positive semidefiniteness, Dirichlet energy identity,
   zero-sum conservation law, exact constant kernel, and positive definiteness and coercivity of
   the implicit shifts `1 + α • L_{2D}` and `1 + α • L_{2D} ^ 2` for `0 ≤ α`.
3. **Energy bound and 2D DCT-II spectral theory**:
   sharp discrete gradient bounds `∑ p, (D_x *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2` and
   `∑ p, (D_y *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`, quadratic-form bound
   `u ⬝ᵥ (L_{2D} *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`, 2D Neumann eigenvalues
   `Matrix.neumannLaplacian2DEig N k = λ_{k₁}(L_N) + λ_{k₂}(L_N) ∈ [0, 8)`, and exact orthogonal
   diagonalization `L_{2D} = C_{2D} * diagonal λ * C_{2D}ᵀ` via the 2D tensor DCT-II matrix
   `Matrix.dctTwoMatrix2D N = C_N ⊗ₖ C_N ∈ O(N²)`.
4. **Non-vacuity and sharpness witnesses** on `Fin 1 × Fin 1`, `Fin 2 × Fin 2`, and
   `Fin 3 × Fin 3`:
   degeneracy at `N = 1`, non-positive-definiteness of `L_{2D}` vs. positive definiteness of
   `1 + (1 / 4) • L_{2D} ^ 2` at `N = 2`, corner/edge/interior diagonal values `(2, 3, 4)` at
   `N = 3`, and explicit integer spectrum `{0, 1, 2, 3, 4, 6}` at `N = 3`.

## Main declarations

* `Matrix.neumannDiffX`, `Matrix.neumannDiffX_def`, `Matrix.neumannDiffX_apply`,
  `Matrix.neumannDiffX_mulVec`, `Matrix.neumannDiffY`, `Matrix.neumannDiffY_def`,
  `Matrix.neumannDiffY_apply`, `Matrix.neumannDiffY_mulVec`.
* `Matrix.neumannLaplacian2D`, `Matrix.neumannLaplacian2D_def`,
  `Matrix.neumannLaplacian2D_eq_kroneckerSum`, `Matrix.neumannLaplacian2D_apply`,
  `Matrix.neumannLaplacian2D_diag_of_le_one`, `Matrix.neumannLaplacian2D_diag_corner`,
  `Matrix.neumannLaplacian2D_diag_edge`, `Matrix.neumannLaplacian2D_diag_interior`,
  `Matrix.neumannLaplacian2D_apply_eq_neg_one`, `Matrix.neumannLaplacian2D_apply_eq_zero`,
  `Matrix.isSymm_neumannLaplacian2D`, `Matrix.posSemidef_neumannLaplacian2D`,
  `Matrix.dotProduct_neumannLaplacian2D_mulVec`, `Matrix.sum_neumannLaplacian2D_mulVec`,
  `Matrix.neumannLaplacian2D_mulVec_const`, `Matrix.neumannLaplacian2D_mulVec_eq_zero_iff`,
  `Matrix.posDef_one_add_smul_neumannLaplacian2D`,
  `Matrix.posDef_one_add_smul_neumannLaplacian2D_sq`,
  `Matrix.dotProduct_one_add_smul_neumannLaplacian2D_ge`.
* `Matrix.sum_sq_neumannDiffX_mulVec_le`, `Matrix.sum_sq_neumannDiffY_mulVec_le`,
  `Matrix.dotProduct_neumannLaplacian2D_mulVec_le`, `Matrix.neumannLaplacian2DEig`,
  `Matrix.neumannLaplacian2DEig_def`, `Matrix.neumannLaplacian2DEig_zero`,
  `Matrix.neumannLaplacian2DEig_nonneg`, `Matrix.neumannLaplacian2DEig_lt_eight`,
  `Matrix.neumannLaplacian2DEig_pos`, `Matrix.neumannLaplacian2DEig_eq_zero_iff`,
  `Matrix.dctTwoMatrix2D`, `Matrix.dctTwoMatrix2D_def`, `Matrix.dctTwoMatrix2D_apply`,
  `Matrix.dctTwoMatrix2D_transpose_mul_self`, `Matrix.dctTwoMatrix2D_mul_transpose`,
  `Matrix.dctTwoMatrix2D_mem_orthogonalGroup`, `Matrix.isUnit_dctTwoMatrix2D`,
  `Matrix.dctTwoMatrix2D_inv`, `Matrix.neumannLaplacian2D_mul_dctTwoMatrix2D`,
  `Matrix.neumannLaplacian2D_eq_dctTwoMatrix2D_mul_diagonal`.
* `Matrix.neumannLaplacian2D_one_eq_zero`, `Matrix.not_posDef_neumannLaplacian2D_two`,
  `Matrix.posDef_one_add_quarter_neumannLaplacian2D_sq_two`, `Matrix.neumannLaplacian2D_three_diag`,
  `Matrix.neumannLaplacian2DEig_three_witness`.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Two-Dimensional Neumann Forward-Difference Incidence Matrices -/

section NeumannDiff2D

/-- The 2D Neumann forward finite-difference incidence matrix in the second (`x`) coordinate on
`Fin N × Fin N`, defined uniformly for all `N : ℕ` as `1 ⊗ₖ neumannDiffMatrix N`. -/
def neumannDiffX (N : ℕ) : Matrix (Fin N × Fin (N - 1)) (Fin N × Fin N) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ neumannDiffMatrix N

/-- Definitional expansion of `Matrix.neumannDiffX`. -/
theorem neumannDiffX_def (N : ℕ) :
    neumannDiffX N = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ neumannDiffMatrix N :=
  rfl

/-- Entrywise formula for `Matrix.neumannDiffX N`. -/
@[simp, grind =]
theorem neumannDiffX_apply (N : ℕ) (p : Fin N × Fin (N - 1)) (q : Fin N × Fin N) :
    neumannDiffX N p q =
      if p.1 = q.1 then
        if q.2.1 = p.2.1 + 1 then 1 else if q.2.1 = p.2.1 then -1 else 0
      else 0 := by
  rw [neumannDiffX_def, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    neumannDiffMatrix_apply]

/-- Matrix-vector action of `Matrix.neumannDiffX N`:
`(neumannDiffX N *ᵥ u) (i, j) = u (i, ⟨j.1 + 1, _⟩) - u (i, ⟨j.1, _⟩)`. -/
theorem neumannDiffX_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) (i : Fin N) (j : Fin (N - 1)) :
    (neumannDiffX N *ᵥ u) (i, j) = u (i, ⟨j.1 + 1, by omega⟩) - u (i, ⟨j.1, by omega⟩) := by
  have hrow : (neumannDiffX N *ᵥ u) (i, j) =
      (neumannDiffMatrix N *ᵥ fun q2 : Fin N ↦ u (i, q2)) j := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, neumannDiffX_def, kronecker_apply,
      Matrix.one_apply, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hrow, neumannDiffMatrix_mulVec]

/-- The 2D Neumann forward finite-difference incidence matrix in the first (`y`) coordinate on
`Fin N × Fin N`, defined uniformly for all `N : ℕ` as `neumannDiffMatrix N ⊗ₖ 1`. -/
def neumannDiffY (N : ℕ) : Matrix (Fin (N - 1) × Fin N) (Fin N × Fin N) ℝ :=
  neumannDiffMatrix N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional expansion of `Matrix.neumannDiffY`. -/
theorem neumannDiffY_def (N : ℕ) :
    neumannDiffY N = neumannDiffMatrix N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) :=
  rfl

/-- Entrywise formula for `Matrix.neumannDiffY N`. -/
@[simp, grind =]
theorem neumannDiffY_apply (N : ℕ) (p : Fin (N - 1) × Fin N) (q : Fin N × Fin N) :
    neumannDiffY N p q =
      if p.2 = q.2 then
        if q.1.1 = p.1.1 + 1 then 1 else if q.1.1 = p.1.1 then -1 else 0
      else 0 := by
  rw [neumannDiffY_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    neumannDiffMatrix_apply]

/-- Matrix-vector action of `Matrix.neumannDiffY N`:
`(neumannDiffY N *ᵥ u) (i, j) = u (⟨i.1 + 1, _⟩, j) - u (⟨i.1, _⟩, j)`. -/
theorem neumannDiffY_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) (i : Fin (N - 1)) (j : Fin N) :
    (neumannDiffY N *ᵥ u) (i, j) = u (⟨i.1 + 1, by omega⟩, j) - u (⟨i.1, by omega⟩, j) := by
  have hrow : (neumannDiffY N *ᵥ u) (i, j) =
      (neumannDiffMatrix N *ᵥ fun q1 : Fin N ↦ u (q1, j)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, neumannDiffY_def, kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [hrow, neumannDiffMatrix_mulVec]

end NeumannDiff2D

/-! ### 2. Two-Dimensional Discrete Neumann Laplacian on `Fin N × Fin N` -/

section NeumannLaplacian2D

/-- The 2D discrete Neumann Laplacian on `Fin N × Fin N`, defined uniformly for all `N : ℕ` via
`(neumannDiffX N)ᵀ * neumannDiffX N + (neumannDiffY N)ᵀ * neumannDiffY N`. -/
def neumannLaplacian2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (neumannDiffX N)ᵀ * neumannDiffX N + (neumannDiffY N)ᵀ * neumannDiffY N

/-- Definitional expansion of `Matrix.neumannLaplacian2D`. -/
theorem neumannLaplacian2D_def (N : ℕ) :
    neumannLaplacian2D N =
      (neumannDiffX N)ᵀ * neumannDiffX N + (neumannDiffY N)ᵀ * neumannDiffY N :=
  rfl

/-- Kronecker-sum representation of `Matrix.neumannLaplacian2D N`:
`L_{2D} = 1 ⊗ₖ L_N + L_N ⊗ₖ 1`. -/
theorem neumannLaplacian2D_eq_kroneckerSum (N : ℕ) :
    neumannLaplacian2D N =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ neumannLaplacian1D N +
        neumannLaplacian1D N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have htx : (neumannDiffX N)ᵀ =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (neumannDiffMatrix N)ᵀ := by
    rw [neumannDiffX_def, ← kroneckerMap_transpose, transpose_one]
  have hty : (neumannDiffY N)ᵀ =
      (neumannDiffMatrix N)ᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [neumannDiffY_def, ← kroneckerMap_transpose, transpose_one]
  rw [neumannLaplacian2D_def, htx, hty, neumannDiffX_def, neumannDiffY_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    ← neumannLaplacian1D_eq_diff_transpose_mul_diff]

/-- Uniform entrywise formula for `Matrix.neumannLaplacian2D N`: on the diagonal, `0` for `N ≤ 1`
and `(boundary_x ? 1 : 2) + (boundary_y ? 1 : 2)` for `N ≥ 2`; `-1` at Manhattan-distance `1`
neighbors; and `0` elsewhere. -/
@[simp, grind =]
theorem neumannLaplacian2D_apply (N : ℕ) (p q : Fin N × Fin N) :
    neumannLaplacian2D N p q =
      if p = q then
        if N ≤ 1 then 0
        else
          (if p.1.1 = 0 ∨ p.1.1 + 1 = N then 1 else 2) +
            (if p.2.1 = 0 ∨ p.2.1 + 1 = N then 1 else 2)
      else if (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
          (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) then -1
      else 0 := by
  rw [neumannLaplacian2D_eq_kroneckerSum, Matrix.add_apply, kronecker_apply, kronecker_apply,
    Matrix.one_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    neumannLaplacian1D_apply, neumannLaplacian1D_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true]
    split_ifs <;> ring
  · have hneq : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    simp only [hpq, ite_false]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hneq ⟨h1, h2⟩
      have h2v : p.2.1 ≠ q.2.1 := fun hv ↦ h2 (Fin.ext hv)
      simp only [h1, h2, h2v, ite_true, ite_false, false_and, or_false, true_and]
      split_ifs <;> ring
    · by_cases h2 : p.2 = q.2
      · have h1v : p.1.1 ≠ q.1.1 := fun hv ↦ h1 (Fin.ext hv)
        simp only [h1, h2, h1v, ite_true, ite_false, false_and, false_or, true_and]
        split_ifs <;> ring
      · simp only [h1, h2, ite_false, false_and, or_self, add_zero]

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` vanishes when `N ≤ 1`. -/
theorem neumannLaplacian2D_diag_of_le_one {N : ℕ} (hN : N ≤ 1) (p : Fin N × Fin N) :
    neumannLaplacian2D N p p = 0 := by
  simp [neumannLaplacian2D_apply, hN]

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` at a corner node equals `2` for `N ≥ 2`. -/
theorem neumannLaplacian2D_diag_corner {N : ℕ} (hN : 2 ≤ N) {p : Fin N × Fin N}
    (h1 : p.1.1 = 0 ∨ p.1.1 + 1 = N) (h2 : p.2.1 = 0 ∨ p.2.1 + 1 = N) :
    neumannLaplacian2D N p p = 2 := by
  have hnot : ¬ N ≤ 1 := by omega
  simp [neumannLaplacian2D_apply, hnot, h1, h2]
  norm_num

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` at a non-corner boundary edge node
equals `3`. -/
theorem neumannLaplacian2D_diag_edge {N : ℕ} {p : Fin N × Fin N}
    (hedge : ((p.1.1 = 0 ∨ p.1.1 + 1 = N) ∧ (0 < p.2.1 ∧ p.2.1 + 1 < N)) ∨
      ((p.2.1 = 0 ∨ p.2.1 + 1 = N) ∧ (0 < p.1.1 ∧ p.1.1 + 1 < N))) :
    neumannLaplacian2D N p p = 3 := by
  have hnot : ¬ N ≤ 1 := by omega
  rcases hedge with ⟨h1, h2a, h2b⟩ | ⟨h2, h1a, h1b⟩
  · have h2 : ¬ (p.2.1 = 0 ∨ p.2.1 + 1 = N) := by omega
    simp [neumannLaplacian2D_apply, hnot, h1, h2]
    norm_num
  · have h1 : ¬ (p.1.1 = 0 ∨ p.1.1 + 1 = N) := by omega
    simp [neumannLaplacian2D_apply, hnot, h1, h2]
    norm_num

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` at a strictly interior node equals `4`. -/
theorem neumannLaplacian2D_diag_interior {N : ℕ} {p : Fin N × Fin N}
    (h1l : 0 < p.1.1) (h1r : p.1.1 + 1 < N) (h2l : 0 < p.2.1) (h2r : p.2.1 + 1 < N) :
    neumannLaplacian2D N p p = 4 := by
  have hnot : ¬ N ≤ 1 := by omega
  have h1 : ¬ (p.1.1 = 0 ∨ p.1.1 + 1 = N) := by omega
  have h2 : ¬ (p.2.1 = 0 ∨ p.2.1 + 1 = N) := by omega
  simp [neumannLaplacian2D_apply, hnot, h1, h2]
  norm_num

/-- Off-diagonal entry of `Matrix.neumannLaplacian2D N` at Manhattan-distance `1` neighbors equals
`-1`. -/
theorem neumannLaplacian2D_apply_eq_neg_one {N : ℕ} {p q : Fin N × Fin N}
    (hdist : Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1) :
    neumannLaplacian2D N p q = -1 := by
  have hne : p ≠ q := fun hpq ↦ by subst hpq; simp at hdist
  have hadj : (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) := by
    by_cases h1 : p.1.1 = q.1.1
    · left; refine ⟨Fin.ext h1, ?_⟩; omega
    · right; refine ⟨Fin.ext (by omega), ?_⟩; omega
  simp only [neumannLaplacian2D_apply, hne, hadj, ite_false, ite_true]

/-- Off-diagonal entry of `Matrix.neumannLaplacian2D N` at Manhattan distance greater than `1`
vanishes. -/
theorem neumannLaplacian2D_apply_eq_zero {N : ℕ} {p q : Fin N × Fin N}
    (hdist : 1 < Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1)) :
    neumannLaplacian2D N p q = 0 := by
  have hne : p ≠ q := fun hpq ↦ by subst hpq; simp at hdist
  have hnot : ¬ ((p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1))) := by
    rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · have h1v : p.1.1 = q.1.1 := congrArg Fin.val h1; omega
    · have h2v : p.2.1 = q.2.1 := congrArg Fin.val h2; omega
  simp only [neumannLaplacian2D_apply, hne, hnot, ite_false]

/-- `Matrix.neumannLaplacian2D N` is symmetric. -/
theorem isSymm_neumannLaplacian2D (N : ℕ) : (neumannLaplacian2D N).IsSymm := by
  rw [IsSymm, neumannLaplacian2D_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose]

/-- `Matrix.neumannLaplacian2D N` is symmetric positive semidefinite for every `N : ℕ`. -/
theorem posSemidef_neumannLaplacian2D (N : ℕ) : (neumannLaplacian2D N).PosSemidef := by
  rw [neumannLaplacian2D_def]
  have hx : ((neumannDiffX N)ᵀ * neumannDiffX N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (neumannDiffX N)
  have hy : ((neumannDiffY N)ᵀ * neumannDiffY N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (neumannDiffY N)
  exact hx.add hy

/-- Discrete 2D Neumann Dirichlet energy identity:
`u ⬝ᵥ (L_{2D} *ᵥ u) = ∑ p, (D_x *ᵥ u) p ^ 2 + ∑ q, (D_y *ᵥ u) q ^ 2`. -/
theorem dotProduct_neumannLaplacian2D_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) :
    dotProduct u (neumannLaplacian2D N *ᵥ u) =
      (∑ p : Fin N × Fin (N - 1), (neumannDiffX N *ᵥ u) p ^ 2) +
        (∑ q : Fin (N - 1) × Fin N, (neumannDiffY N *ᵥ u) q ^ 2) := by
  have hx : dotProduct u ((neumannDiffX N)ᵀ *ᵥ (neumannDiffX N *ᵥ u)) =
      dotProduct (neumannDiffX N *ᵥ u) (neumannDiffX N *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hy : dotProduct u ((neumannDiffY N)ᵀ *ᵥ (neumannDiffY N *ᵥ u)) =
      dotProduct (neumannDiffY N *ᵥ u) (neumannDiffY N *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [neumannLaplacian2D_def, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    hx, hy]
  simp only [dotProduct, sq]

/-- Constant grid functions lie in the kernel of `Matrix.neumannLaplacian2D N`. -/
@[simp]
theorem neumannLaplacian2D_mulVec_const (N : ℕ) (c : ℝ) :
    neumannLaplacian2D N *ᵥ (fun _ ↦ c) = 0 := by
  have hx : neumannDiffX N *ᵥ (fun _ ↦ c) = 0 := by
    ext ⟨i, j⟩
    rw [neumannDiffX_mulVec, Pi.zero_apply, sub_self]
  have hy : neumannDiffY N *ᵥ (fun _ ↦ c) = 0 := by
    ext ⟨i, j⟩
    rw [neumannDiffY_mulVec, Pi.zero_apply, sub_self]
  rw [neumannLaplacian2D_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx, hy,
    mulVec_zero, mulVec_zero, add_zero]

/-- Discrete 2D Neumann conservation law: the entries of `neumannLaplacian2D N *ᵥ u` sum to `0`.
-/
theorem sum_neumannLaplacian2D_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, (neumannLaplacian2D N *ᵥ u) p = 0 := by
  have hdot : ∑ p : Fin N × Fin N, (neumannLaplacian2D N *ᵥ u) p =
      dotProduct (fun _ ↦ (1 : ℝ)) (neumannLaplacian2D N *ᵥ u) := by
    simp [dotProduct]
  rw [hdot, dotProduct_mulVec, ← mulVec_transpose, (isSymm_neumannLaplacian2D N).eq,
    neumannLaplacian2D_mulVec_const, zero_dotProduct]

private lemma eq_zero_val_of_step_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hstep : ∀ i : Fin n, f ⟨i.1 + 1, by omega⟩ = f ⟨i.1, by omega⟩) :
    ∀ k : Fin (n + 1), f k = f 0 := by
  have hall : ∀ r : ℕ, (hr : r < n + 1) → f ⟨r, hr⟩ = f 0 := fun r ↦ by
    induction r with
    | zero => intro _; rfl
    | succ r ih => intro hr; exact (hstep ⟨r, by omega⟩).trans (ih (by omega))
  exact fun ⟨r, hr⟩ ↦ hall r hr

/-- Exact kernel characterization of `Matrix.neumannLaplacian2D N`:
`L_{2D} *ᵥ u = 0` if and only if `u` is constant on `Fin N × Fin N`. -/
theorem neumannLaplacian2D_mulVec_eq_zero_iff (N : ℕ) (u : Fin N × Fin N → ℝ) :
    neumannLaplacian2D N *ᵥ u = 0 ↔ ∀ p q : Fin N × Fin N, u p = u q := by
  constructor
  · intro h0
    cases N with
    | zero => intro ⟨i, _⟩; exact i.elim0
    | succ n =>
      have hdot : dotProduct u (neumannLaplacian2D (n + 1) *ᵥ u) = 0 := by
        rw [h0, dotProduct_zero]
      have henergy :
          (∑ p : Fin (n + 1) × Fin n, (neumannDiffX (n + 1) *ᵥ u) p ^ 2) +
            (∑ q : Fin n × Fin (n + 1), (neumannDiffY (n + 1) *ᵥ u) q ^ 2) = 0 :=
        (dotProduct_neumannLaplacian2D_mulVec (n + 1) u).symm.trans hdot
      have hx0 : ∑ p : Fin (n + 1) × Fin n, (neumannDiffX (n + 1) *ᵥ u) p ^ 2 = 0 := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ)
          (fun p : Fin (n + 1) × Fin n ↦ fun _ ↦ sq_nonneg ((neumannDiffX (n + 1) *ᵥ u) p)),
          Finset.sum_nonneg (s := Finset.univ)
          (fun q : Fin n × Fin (n + 1) ↦ fun _ ↦ sq_nonneg ((neumannDiffY (n + 1) *ᵥ u) q))]
      have hy0 : ∑ q : Fin n × Fin (n + 1), (neumannDiffY (n + 1) *ᵥ u) q ^ 2 = 0 := by
        linarith
      have hstepX : ∀ i : Fin (n + 1), ∀ j : Fin n,
          u (i, ⟨j.1 + 1, by omega⟩) = u (i, ⟨j.1, by omega⟩) := fun i j ↦ by
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx0
          (i, j) (Finset.mem_univ _)
        rw [neumannDiffX_mulVec] at hsq
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hstepY : ∀ i : Fin n, ∀ j : Fin (n + 1),
          u (⟨i.1 + 1, by omega⟩, j) = u (⟨i.1, by omega⟩, j) := fun i j ↦ by
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hy0
          (i, j) (Finset.mem_univ _)
        rw [neumannDiffY_mulVec] at hsq
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      calc u (i₁, j₁)
          = u (i₁, 0) := eq_zero_val_of_step_succ (f := fun j ↦ u (i₁, j)) (hstepX i₁) j₁
        _ = u (0, 0) := eq_zero_val_of_step_succ (f := fun i ↦ u (i, 0)) (fun i ↦ hstepY i 0) i₁
        _ = u (i₂, 0) := (eq_zero_val_of_step_succ (f := fun i ↦ u (i, 0))
            (fun i ↦ hstepY i 0) i₂).symm
        _ = u (i₂, j₂) := (eq_zero_val_of_step_succ (f := fun j ↦ u (i₂, j)) (hstepX i₂) j₂).symm
  · intro hconst
    cases N with
    | zero => ext ⟨i, _⟩; exact i.elim0
    | succ n =>
      have hu : u = fun _ ↦ u (0, 0) := funext fun p ↦ hconst p (0, 0)
      rw [hu, neumannLaplacian2D_mulVec_const]

/-- For every `α ≥ 0`, the shifted 2D Neumann Laplacian `1 + α • neumannLaplacian2D N` is
symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian2D (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • neumannLaplacian2D N).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_neumannLaplacian2D N).smul hα)

/-- For every `α ≥ 0`, the biharmonic-shifted 2D Neumann operator
`1 + α • (neumannLaplacian2D N) ^ 2` is symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian2D_sq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • (neumannLaplacian2D N) ^ 2).PosDef := by
  have hsq : ((neumannLaplacian2D N) ^ 2).PosSemidef := by
    rw [sq]
    nth_rw 1 [← (isSymm_neumannLaplacian2D N).eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (neumannLaplacian2D N)
  exact PosDef.one.add_posSemidef (hsq.smul hα)

/-- Coercivity of the shifted 2D Neumann Laplacian: for `α ≥ 0`,
`u ⬝ᵥ u ≤ u ⬝ᵥ ((1 + α • neumannLaplacian2D N) *ᵥ u)`. -/
theorem dotProduct_one_add_smul_neumannLaplacian2D_ge (N : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (u : Fin N × Fin N → ℝ) :
    dotProduct u u ≤ dotProduct u ((1 + α • neumannLaplacian2D N) *ᵥ u) := by
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hnn : 0 ≤ dotProduct u (neumannLaplacian2D N *ᵥ u) := by
    simpa only [star_trivial] using (posSemidef_neumannLaplacian2D N).dotProduct_mulVec_nonneg u
  linarith [mul_nonneg hα hnn]

end NeumannLaplacian2D

/-! ### 3. Energy Bound and 2D Tensor DCT-II Spectral Theory -/

section EnergyAndSpectrum2D

private lemma sum_sq_diff_fin_le (N : ℕ) (v : Fin N → ℝ) :
    ∑ j : Fin (N - 1), (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) ^ 2 ≤
      4 * ∑ k : Fin N, v k ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have hpt : ∀ j : Fin n,
        (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) ^ 2 ≤
          2 * v j.succ ^ 2 + 2 * v j.castSucc ^ 2 := fun j ↦ by
      have h1 : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = j.succ := rfl
      have h2 : (⟨j.1, by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
      rw [h1, h2]
      nlinarith [sq_nonneg (v j.succ + v j.castSucc)]
    have hsucc : ∑ j : Fin n, v j.succ ^ 2 ≤ ∑ k : Fin (n + 1), v k ^ 2 := by
      rw [Fin.sum_univ_succ]
      linarith [sq_nonneg (v 0)]
    have hcast : ∑ j : Fin n, v j.castSucc ^ 2 ≤ ∑ k : Fin (n + 1), v k ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      linarith [sq_nonneg (v (Fin.last n))]
    calc ∑ j : Fin n, (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) ^ 2
        ≤ ∑ j : Fin n, (2 * v j.succ ^ 2 + 2 * v j.castSucc ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = 2 * (∑ j : Fin n, v j.succ ^ 2) + 2 * (∑ j : Fin n, v j.castSucc ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * ∑ k : Fin (n + 1), v k ^ 2 := by linarith

/-- Sharp discrete `L²` energy bound for `Matrix.neumannDiffX N`:
`∑ p, (neumannDiffX N *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`. -/
theorem sum_sq_neumannDiffX_mulVec_le (N : ℕ) (u : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin (N - 1), (neumannDiffX N *ᵥ u) p ^ 2 ≤
      4 * ∑ q : Fin N × Fin N, u q ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [neumannDiffX_mulVec]
  exact sum_sq_diff_fin_le N (fun j ↦ u (i, j))

/-- Sharp discrete `L²` energy bound for `Matrix.neumannDiffY N`:
`∑ p, (neumannDiffY N *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`. -/
theorem sum_sq_neumannDiffY_mulVec_le (N : ℕ) (u : Fin N × Fin N → ℝ) :
    ∑ p : Fin (N - 1) × Fin N, (neumannDiffY N *ᵥ u) p ^ 2 ≤
      4 * ∑ q : Fin N × Fin N, u q ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp_rw [neumannDiffY_mulVec]
  exact sum_sq_diff_fin_le N (fun i ↦ u (i, j))

/-- Sharp quadratic-form upper bound for `Matrix.neumannLaplacian2D N`:
`u ⬝ᵥ (L_{2D} *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`. -/
theorem dotProduct_neumannLaplacian2D_mulVec_le (N : ℕ) (u : Fin N × Fin N → ℝ) :
    dotProduct u (neumannLaplacian2D N *ᵥ u) ≤ 8 * dotProduct u u := by
  rw [dotProduct_neumannLaplacian2D_mulVec]
  have hdot : dotProduct u u = ∑ q : Fin N × Fin N, u q ^ 2 := by simp only [dotProduct, sq]
  rw [hdot]
  linarith [sum_sq_neumannDiffX_mulVec_le N u, sum_sq_neumannDiffY_mulVec_le N u]

/-- The `k`-th 2D DCT-II eigenvalue of `Matrix.neumannLaplacian2D N`:
`λ_k(L_{2D}) = λ_{k.1}(L_N) + λ_{k.2}(L_N)`. -/
noncomputable def neumannLaplacian2DEig (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  neumannLaplacian1DEig N k.1 + neumannLaplacian1DEig N k.2

/-- Definitional expansion of `Matrix.neumannLaplacian2DEig`. -/
theorem neumannLaplacian2DEig_def (N : ℕ) (k : Fin N × Fin N) :
    neumannLaplacian2DEig N k = neumannLaplacian1DEig N k.1 + neumannLaplacian1DEig N k.2 :=
  rfl

/-- The zero-frequency 2D Neumann eigenvalue vanishes for `[NeZero N]`:
`λ_{(0,0)}(L_{2D}) = 0`. -/
@[simp]
theorem neumannLaplacian2DEig_zero (N : ℕ) [NeZero N] : neumannLaplacian2DEig N 0 = 0 := by
  rw [neumannLaplacian2DEig_def, Prod.fst_zero, Prod.snd_zero, neumannLaplacian1DEig_zero, add_zero]

/-- Every eigenvalue `Matrix.neumannLaplacian2DEig N k` is nonnegative. -/
theorem neumannLaplacian2DEig_nonneg (N : ℕ) (k : Fin N × Fin N) :
    0 ≤ neumannLaplacian2DEig N k := by
  rw [neumannLaplacian2DEig_def]
  exact add_nonneg (neumannLaplacian1DEig_nonneg N k.1) (neumannLaplacian1DEig_nonneg N k.2)

/-- Strict spectral upper bound: every eigenvalue of `Matrix.neumannLaplacian2D N` satisfies
`λ_k(L_{2D}) < 8`. -/
theorem neumannLaplacian2DEig_lt_eight (N : ℕ) (k : Fin N × Fin N) :
    neumannLaplacian2DEig N k < 8 := by
  rw [neumannLaplacian2DEig_def]
  linarith [neumannLaplacian1DEig_lt_four N k.1, neumannLaplacian1DEig_lt_four N k.2]

/-- Every nonzero 2D Neumann frequency mode has a strictly positive eigenvalue:
`k ≠ 0 → 0 < λ_k(L_{2D})`. -/
theorem neumannLaplacian2DEig_pos {N : ℕ} [NeZero N] {k : Fin N × Fin N} (hk : k ≠ 0) :
    0 < neumannLaplacian2DEig N k := by
  rw [neumannLaplacian2DEig_def]
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun h2 ↦ hk (Prod.ext h1 h2)
    exact add_pos_of_nonneg_of_pos (neumannLaplacian1DEig_nonneg N k.1)
      (neumannLaplacian1DEig_pos_of_ne_zero h2)
  · exact add_pos_of_pos_of_nonneg (neumannLaplacian1DEig_pos_of_ne_zero h1)
      (neumannLaplacian1DEig_nonneg N k.2)

/-- Characterization of the zero 2D Neumann eigenvalue: `λ_k(L_{2D}) = 0 ↔ k = 0`. -/
theorem neumannLaplacian2DEig_eq_zero_iff {N : ℕ} [NeZero N] {k : Fin N × Fin N} :
    neumannLaplacian2DEig N k = 0 ↔ k = 0 :=
  ⟨fun h0 ↦ by by_contra hk; exact (neumannLaplacian2DEig_pos hk).ne' h0,
    fun h ↦ h ▸ neumannLaplacian2DEig_zero N⟩

/-- The `N² × N²` orthonormal 2D tensor Discrete Cosine Transform Type II (DCT-II) eigenvector
matrix `C_{2D} = C_N ⊗ₖ C_N`. -/
noncomputable def dctTwoMatrix2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  dctTwoMatrix N ⊗ₖ dctTwoMatrix N

/-- Definitional expansion of `Matrix.dctTwoMatrix2D`. -/
theorem dctTwoMatrix2D_def (N : ℕ) :
    dctTwoMatrix2D N = dctTwoMatrix N ⊗ₖ dctTwoMatrix N :=
  rfl

/-- Entrywise formula for `Matrix.dctTwoMatrix2D`:
`C_{2D} j k = C_N j.1 k.1 * C_N j.2 k.2`. -/
@[grind =]
theorem dctTwoMatrix2D_apply (N : ℕ) (j k : Fin N × Fin N) :
    dctTwoMatrix2D N j k = dctTwoMatrix N j.1 k.1 * dctTwoMatrix N j.2 k.2 :=
  rfl

/-- Column orthonormality of the 2D tensor DCT-II matrix: `C_{2D}ᵀ * C_{2D} = 1`. -/
@[simp]
theorem dctTwoMatrix2D_transpose_mul_self (N : ℕ) :
    (dctTwoMatrix2D N)ᵀ * dctTwoMatrix2D N = 1 := by
  rw [dctTwoMatrix2D_def, ← kroneckerMap_transpose, ← mul_kronecker_mul,
    dctTwoMatrix_transpose_mul_self, one_kronecker_one]

/-- Row orthonormality of the 2D tensor DCT-II matrix: `C_{2D} * C_{2D}ᵀ = 1`. -/
@[simp]
theorem dctTwoMatrix2D_mul_transpose (N : ℕ) :
    dctTwoMatrix2D N * (dctTwoMatrix2D N)ᵀ = 1 := by
  rw [mul_eq_one_comm]
  exact dctTwoMatrix2D_transpose_mul_self N

/-- `Matrix.dctTwoMatrix2D N` belongs to the real orthogonal group `O(N²)`. -/
theorem dctTwoMatrix2D_mem_orthogonalGroup (N : ℕ) :
    dctTwoMatrix2D N ∈ orthogonalGroup (Fin N × Fin N) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact dctTwoMatrix2D_mul_transpose N

/-- `Matrix.dctTwoMatrix2D N` is invertible (`IsUnit`). -/
theorem isUnit_dctTwoMatrix2D (N : ℕ) : IsUnit (dctTwoMatrix2D N) :=
  ⟨⟨dctTwoMatrix2D N, (dctTwoMatrix2D N)ᵀ,
    dctTwoMatrix2D_mul_transpose N, dctTwoMatrix2D_transpose_mul_self N⟩, rfl⟩

/-- The inverse of `Matrix.dctTwoMatrix2D N` equals its transpose. -/
@[simp]
theorem dctTwoMatrix2D_inv (N : ℕ) : (dctTwoMatrix2D N)⁻¹ = (dctTwoMatrix2D N)ᵀ :=
  inv_eq_right_inv (dctTwoMatrix2D_mul_transpose N)

/-- Eigenvector matrix equation for the 2D discrete Neumann Laplacian:
`L_{2D} * C_{2D} = C_{2D} * diagonal (neumannLaplacian2DEig N)`. -/
theorem neumannLaplacian2D_mul_dctTwoMatrix2D (N : ℕ) :
    neumannLaplacian2D N * dctTwoMatrix2D N =
      dctTwoMatrix2D N * diagonal (neumannLaplacian2DEig N) := by
  rw [neumannLaplacian2D_eq_kroneckerSum, dctTwoMatrix2D_def, Matrix.add_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    neumannLaplacian1D_mul_dctTwoMatrix]
  have hd1 : (dctTwoMatrix N ⊗ₖ (dctTwoMatrix N * diagonal (neumannLaplacian1DEig N))) =
      (dctTwoMatrix N ⊗ₖ dctTwoMatrix N) *
        diagonal (fun k : Fin N × Fin N ↦ neumannLaplacian1DEig N k.2) := by
    calc dctTwoMatrix N ⊗ₖ (dctTwoMatrix N * diagonal (neumannLaplacian1DEig N))
        = (dctTwoMatrix N * 1) ⊗ₖ (dctTwoMatrix N * diagonal (neumannLaplacian1DEig N)) := by
            rw [Matrix.mul_one]
      _ = (dctTwoMatrix N ⊗ₖ dctTwoMatrix N) *
            (diagonal (fun _ ↦ (1 : ℝ)) ⊗ₖ diagonal (neumannLaplacian1DEig N)) := by
            rw [mul_kronecker_mul, diagonal_one]
      _ = (dctTwoMatrix N ⊗ₖ dctTwoMatrix N) *
            diagonal (fun k : Fin N × Fin N ↦ neumannLaplacian1DEig N k.2) := by
            rw [diagonal_kronecker_diagonal]
            congr 1; ext ⟨i, j⟩ ⟨k, l⟩; simp [diagonal_apply]
  have hd2 : ((dctTwoMatrix N * diagonal (neumannLaplacian1DEig N)) ⊗ₖ dctTwoMatrix N) =
      (dctTwoMatrix N ⊗ₖ dctTwoMatrix N) *
        diagonal (fun k : Fin N × Fin N ↦ neumannLaplacian1DEig N k.1) := by
    calc (dctTwoMatrix N * diagonal (neumannLaplacian1DEig N)) ⊗ₖ dctTwoMatrix N
        = (dctTwoMatrix N * diagonal (neumannLaplacian1DEig N)) ⊗ₖ (dctTwoMatrix N * 1) := by
            rw [Matrix.mul_one]
      _ = (dctTwoMatrix N ⊗ₖ dctTwoMatrix N) *
            (diagonal (neumannLaplacian1DEig N) ⊗ₖ diagonal (fun _ ↦ (1 : ℝ))) := by
            rw [mul_kronecker_mul, diagonal_one]
      _ = (dctTwoMatrix N ⊗ₖ dctTwoMatrix N) *
            diagonal (fun k : Fin N × Fin N ↦ neumannLaplacian1DEig N k.1) := by
            rw [diagonal_kronecker_diagonal]
            congr 1; ext ⟨i, j⟩ ⟨k, l⟩; simp [diagonal_apply]
  rw [hd1, hd2, ← Matrix.mul_add]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, diagonal_apply, neumannLaplacian2DEig_def]
  split_ifs <;> simp [add_comm]

/-- **Exact 2D tensor DCT-II spectral diagonalization of `Matrix.neumannLaplacian2D`**:
`L_{2D} = C_{2D} * diagonal (neumannLaplacian2DEig N) * C_{2D}ᵀ`. -/
theorem neumannLaplacian2D_eq_dctTwoMatrix2D_mul_diagonal (N : ℕ) :
    neumannLaplacian2D N =
      dctTwoMatrix2D N * diagonal (neumannLaplacian2DEig N) * (dctTwoMatrix2D N)ᵀ := by
  calc neumannLaplacian2D N
      = neumannLaplacian2D N * (dctTwoMatrix2D N * (dctTwoMatrix2D N)ᵀ) := by
          rw [dctTwoMatrix2D_mul_transpose, Matrix.mul_one]
    _ = (neumannLaplacian2D N * dctTwoMatrix2D N) * (dctTwoMatrix2D N)ᵀ := by
          rw [Matrix.mul_assoc]
    _ = dctTwoMatrix2D N * diagonal (neumannLaplacian2DEig N) * (dctTwoMatrix2D N)ᵀ := by
          rw [neumannLaplacian2D_mul_dctTwoMatrix2D]

end EnergyAndSpectrum2D

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 1`, `Fin 2`, and `Fin 3` -/

section Witnesses2D

/-- On a `1 × 1` grid (`N = 1`), `Matrix.neumannLaplacian2D 1` vanishes identically. -/
theorem neumannLaplacian2D_one_eq_zero : neumannLaplacian2D 1 = 0 := by
  rw [neumannLaplacian2D_eq_kroneckerSum, neumannLaplacian1D_one, kronecker_zero, zero_kronecker,
    add_zero]

/-- Sharpness witness on `Fin 2 × Fin 2`: `Matrix.neumannLaplacian2D 2` is positive semidefinite
(`posSemidef_neumannLaplacian2D 2`) but NOT positive definite. -/
theorem not_posDef_neumannLaplacian2D_two : ¬ (neumannLaplacian2D 2).PosDef := by
  intro hpd
  have hne : (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (0, 0))
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [neumannLaplacian2D_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness on `Fin 2 × Fin 2`: the implicit biharmonic-shifted operator
`1 + (1 / 4) • (neumannLaplacian2D 2) ^ 2` is symmetric positive definite. -/
theorem posDef_one_add_quarter_neumannLaplacian2D_sq_two :
    (1 + (1 / 4 : ℝ) • (neumannLaplacian2D 2) ^ 2).PosDef :=
  posDef_one_add_smul_neumannLaplacian2D_sq 2 (by norm_num)

/-- Corner, boundary-edge, and interior diagonal witness on `Fin 3 × Fin 3`:
corner `(0, 0)` has entry `2`, boundary edge `(0, 1)` has entry `3`, and interior `(1, 1)` has
entry `4`. -/
theorem neumannLaplacian2D_three_diag :
    neumannLaplacian2D 3 (0, 0) (0, 0) = 2 ∧
      neumannLaplacian2D 3 (0, 1) (0, 1) = 3 ∧
      neumannLaplacian2D 3 (1, 1) (1, 1) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact neumannLaplacian2D_diag_corner (by decide) (Or.inl rfl) (Or.inl rfl)
  · exact neumannLaplacian2D_diag_edge (Or.inl ⟨Or.inl rfl, by decide, by decide⟩)
  · exact neumannLaplacian2D_diag_interior (by decide) (by decide) (by decide) (by decide)

/-- Explicit spectral witness on `Fin 3 × Fin 3`: the 2D DCT-II eigenvalues take the exact integer
values `0, 1, 2, 3, 4, 6` at `(0, 0)`, `(0, 1)`, `(1, 1)`, `(0, 2)`, `(1, 2)`, `(2, 2)`. -/
theorem neumannLaplacian2DEig_three_witness :
    neumannLaplacian2DEig 3 (0, 0) = 0 ∧
      neumannLaplacian2DEig 3 (0, 1) = 1 ∧
      neumannLaplacian2DEig 3 (1, 1) = 2 ∧
      neumannLaplacian2DEig 3 (0, 2) = 3 ∧
      neumannLaplacian2DEig 3 (1, 2) = 4 ∧
      neumannLaplacian2DEig 3 (2, 2) = 6 := by
  obtain ⟨h0, h1, h2, -, -⟩ := neumannLaplacian1D_three_eigenpairs
  simp only [neumannLaplacian2DEig_def, h0, h1, h2]
  norm_num

end Witnesses2D

end Matrix
