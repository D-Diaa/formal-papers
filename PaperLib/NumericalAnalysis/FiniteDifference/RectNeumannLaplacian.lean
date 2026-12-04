module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

import Mathlib.Algebra.Order.Star.Real

/-!
# Two-Dimensional Kronecker Neumann Laplacian, 2D DCT-II, and Normal-Equation Solvers

This module develops the two-dimensional finite-difference Neumann Laplacian on rectangular grids
`Fin m × Fin n`, its orthonormal two-dimensional Discrete Cosine Transform Type II (DCT-II)
spectral diagonalization, and the closed-form spectral solver for regularized normal equations
`1 + η • (L₂ᵀ * L₂)` uniformly across all grid dimensions `m n : ℕ`:

1. **2D Kronecker Neumann Laplacian**:
   `Matrix.rectNeumannLaplacian2D m n = kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n)`,
   symmetry, positive semidefiniteness, and vanishing on constant grid vectors.
2. **2D orthonormal DCT-II eigenvector matrix and spectral diagonalization**:
   `Matrix.rectDctTwoMatrix2D m n = dctTwoMatrix m ⊗ₖ dctTwoMatrix n ∈ O(m n)`, additive eigenvalues
   `Matrix.rectNeumannLaplacian2DEig m n k = λ_{k₁}(L_m) + λ_{k₂}(L_n) ∈ [0, 8)`, and exact
   diagonalization `L_{m,n} = C_{m,n} * diagonal (rectNeumannLaplacian2DEig m n) * C_{m,n}ᵀ`.
3. **Regularized normal operator and closed-form DCT-II solver**:
   `Matrix.rectNeumannNormalOp m n η = 1 + η • (L_{m,n}ᵀ * L_{m,n})`, positive definiteness and
   invertibility for all `0 ≤ η`, and closed-form solution
   `rectNeumannNormalOp m n η *ᵥ x = b ↔`
   `x = C_{m,n} *ᵥ (fun k ↦ (1 + η * λ_k^2)⁻¹ * (C_{m,n}ᵀ *ᵥ b) k)`.
4. **Concrete non-vacuity and sharpness witnesses**:
   explicit `Fin 2` matrix forms for `neumannLaplacian1D 2` and `dctTwoMatrix 2`, non-positivity
   of `rectNeumannLaplacian2D 2 2`, positive definiteness of `rectNeumannNormalOp 2 2 1` and
   `rectNeumannNormalOp 2 1 1`, and sharpness failure of `0 ≤ η` at `η = -1` on `Fin 2 × Fin 1`.

## Main declarations

* `Matrix.rectNeumannLaplacian2D`, `Matrix.rectNeumannLaplacian2D_def`,
  `Matrix.rectNeumannLaplacian2D_apply`, `Matrix.isSymm_rectNeumannLaplacian2D`,
  `Matrix.rectNeumannLaplacian2D_mulVec_const_eq_zero`:
  2D Kronecker Neumann Laplacian, symmetry, and constant-mode annihilation.
* `Matrix.rectDctTwoMatrix2D`, `Matrix.rectDctTwoMatrix2D_def`, `Matrix.rectDctTwoMatrix2D_apply`,
  `Matrix.rectDctTwoMatrix2D_mul_transpose`, `Matrix.rectDctTwoMatrix2D_transpose_mul_self`,
  `Matrix.rectDctTwoMatrix2D_mem_orthogonalGroup`, `Matrix.isUnit_rectDctTwoMatrix2D`,
  `Matrix.rectDctTwoMatrix2D_inv`, `Matrix.rectNeumannLaplacian2DEig`,
  `Matrix.rectNeumannLaplacian2DEig_zero`, `Matrix.rectNeumannLaplacian2DEig_nonneg`,
  `Matrix.rectNeumannLaplacian2DEig_lt_eight`,
  `Matrix.rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal`,
  `Matrix.posSemidef_rectNeumannLaplacian2D`: 2D DCT-II matrix, eigenvalues, spectral
  diagonalization, and positive semidefiniteness.
* `Matrix.rectNeumannNormalOp`, `Matrix.rectNeumannNormalOp_def`,
  `Matrix.rectNeumannNormalOp_apply`,
  `Matrix.rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal`,
  `Matrix.posDef_rectNeumannNormalOp`, `Matrix.isUnit_rectNeumannNormalOp`,
  `Matrix.rectNeumannNormalOp_mulVec_solve`: regularized normal operator, spectral factorization,
  positive definiteness, and closed-form solver.
* `Matrix.neumannLaplacian1D_two`, `Matrix.dctTwoMatrix_two`,
  `Matrix.not_posDef_rectNeumannLaplacian2D_two`, `Matrix.posDef_rectNeumannNormalOp_two`,
  `Matrix.posDef_rectNeumannNormalOp_two_one`,
  `Matrix.not_posSemidef_rectNeumannNormalOp_neg_witness`,
  `Matrix.not_posDef_rectNeumannNormalOp_neg_witness`: concrete `Fin 2`, `Fin 2 × Fin 2`, and
  `Fin 2 × Fin 1` non-vacuity and sharpness witnesses.
-/

public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Two-Dimensional Kronecker Neumann Laplacian and 2D DCT-II Diagonalization -/

section Neumann2D

/-- The two-dimensional finite-difference Neumann Laplacian on `Fin m × Fin n`, defined as the
Kronecker sum `kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n)` uniformly for all
`m n : ℕ`. -/
def rectNeumannLaplacian2D (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n)

/-- Definitional unfolding of `Matrix.rectNeumannLaplacian2D`. -/
theorem rectNeumannLaplacian2D_def (m n : ℕ) :
    rectNeumannLaplacian2D m n = kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n) := by
  rfl

/-- Entry formula for `Matrix.rectNeumannLaplacian2D`. -/
@[simp, grind =]
theorem rectNeumannLaplacian2D_apply (m n : ℕ) (i j : Fin m × Fin n) :
    rectNeumannLaplacian2D m n i j =
      (if i.2 = j.2 then neumannLaplacian1D m i.1 j.1 else 0) +
        (if i.1 = j.1 then neumannLaplacian1D n i.2 j.2 else 0) :=
  kroneckerSum_apply (neumannLaplacian1D m) (neumannLaplacian1D n) i j

/-- `Matrix.rectNeumannLaplacian2D m n` is symmetric for every `m n : ℕ`. -/
theorem isSymm_rectNeumannLaplacian2D (m n : ℕ) : (rectNeumannLaplacian2D m n).IsSymm :=
  (isSymm_neumannLaplacian1D m).kroneckerSum (isSymm_neumannLaplacian1D n)

/-- Every constant grid vector `Function.const (Fin m × Fin n) c` lies in the kernel of
`Matrix.rectNeumannLaplacian2D m n`. -/
@[simp]
theorem rectNeumannLaplacian2D_mulVec_const_eq_zero (m n : ℕ) (c : ℝ) :
    rectNeumannLaplacian2D m n *ᵥ Function.const (Fin m × Fin n) c = 0 := by
  have hconst : Function.const (Fin m × Fin n) c =
      fun ij : Fin m × Fin n ↦ Function.const (Fin m) c ij.1 * Function.const (Fin n) 1 ij.2 := by
    ext ij
    simp
  rw [rectNeumannLaplacian2D_def, hconst,
    kroneckerSum_mulVec_mul (neumannLaplacian1D m) (neumannLaplacian1D n),
    neumannLaplacian1D_mulVec_const_eq_zero, neumannLaplacian1D_mulVec_const_eq_zero]
  ext ij
  simp

/-- The two-dimensional orthonormal DCT-II eigenvector matrix `C_m ⊗ₖ C_n` on `Fin m × Fin n`. -/
noncomputable def rectDctTwoMatrix2D (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  dctTwoMatrix m ⊗ₖ dctTwoMatrix n

/-- Definitional unfolding of `Matrix.rectDctTwoMatrix2D`. -/
theorem rectDctTwoMatrix2D_def (m n : ℕ) :
    rectDctTwoMatrix2D m n = dctTwoMatrix m ⊗ₖ dctTwoMatrix n := by
  rfl

/-- Entry formula for `Matrix.rectDctTwoMatrix2D`. -/
@[simp, grind =]
theorem rectDctTwoMatrix2D_apply (m n : ℕ) (i j : Fin m × Fin n) :
    rectDctTwoMatrix2D m n i j = dctTwoMatrix m i.1 j.1 * dctTwoMatrix n i.2 j.2 := by
  rfl

/-- Row orthonormality of `Matrix.rectDctTwoMatrix2D m n`: `C_{m,n} * C_{m,n}ᵀ = 1`. -/
@[simp]
theorem rectDctTwoMatrix2D_mul_transpose (m n : ℕ) :
    rectDctTwoMatrix2D m n * (rectDctTwoMatrix2D m n)ᵀ = 1 := by
  rw [rectDctTwoMatrix2D_def, transpose_kronecker, ← mul_kronecker_mul, dctTwoMatrix_mul_transpose,
    dctTwoMatrix_mul_transpose, one_kronecker_one]

/-- Column orthonormality of `Matrix.rectDctTwoMatrix2D m n`: `C_{m,n}ᵀ * C_{m,n} = 1`. -/
@[simp]
theorem rectDctTwoMatrix2D_transpose_mul_self (m n : ℕ) :
    (rectDctTwoMatrix2D m n)ᵀ * rectDctTwoMatrix2D m n = 1 :=
  mul_eq_one_comm.mp (rectDctTwoMatrix2D_mul_transpose m n)

/-- `Matrix.rectDctTwoMatrix2D m n` belongs to the real orthogonal group `O(m n)`. -/
theorem rectDctTwoMatrix2D_mem_orthogonalGroup (m n : ℕ) :
    rectDctTwoMatrix2D m n ∈ orthogonalGroup (Fin m × Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, rectDctTwoMatrix2D_mul_transpose]

/-- `Matrix.rectDctTwoMatrix2D m n` is invertible (`IsUnit`). -/
theorem isUnit_rectDctTwoMatrix2D (m n : ℕ) : IsUnit (rectDctTwoMatrix2D m n) :=
  ⟨⟨rectDctTwoMatrix2D m n, (rectDctTwoMatrix2D m n)ᵀ, rectDctTwoMatrix2D_mul_transpose m n,
    rectDctTwoMatrix2D_transpose_mul_self m n⟩, rfl⟩

/-- The matrix inverse of `Matrix.rectDctTwoMatrix2D m n` equals its transpose. -/
@[simp]
theorem rectDctTwoMatrix2D_inv (m n : ℕ) :
    (rectDctTwoMatrix2D m n)⁻¹ = (rectDctTwoMatrix2D m n)ᵀ :=
  inv_eq_right_inv (rectDctTwoMatrix2D_mul_transpose m n)

/-- The `(k₁, k₂)`-th eigenvalue of `Matrix.rectNeumannLaplacian2D m n`:
`λ_{k₁, k₂} = λ_{k₁}(L_m) + λ_{k₂}(L_n)`. -/
noncomputable def rectNeumannLaplacian2DEig (m n : ℕ) (k : Fin m × Fin n) : ℝ :=
  neumannLaplacian1DEig m k.1 + neumannLaplacian1DEig n k.2

/-- Definitional unfolding of `Matrix.rectNeumannLaplacian2DEig`. -/
theorem rectNeumannLaplacian2DEig_def (m n : ℕ) (k : Fin m × Fin n) :
    rectNeumannLaplacian2DEig m n k =
      neumannLaplacian1DEig m k.1 + neumannLaplacian1DEig n k.2 := by
  rfl

/-- The zero-frequency 2D Neumann eigenvalue vanishes: `λ_{(0, 0)} = 0`. -/
@[simp]
theorem rectNeumannLaplacian2DEig_zero (m n : ℕ) [NeZero m] [NeZero n] :
    rectNeumannLaplacian2DEig m n 0 = 0 := by
  simp [rectNeumannLaplacian2DEig_def]

/-- Every 2D Neumann eigenvalue is nonnegative. -/
theorem rectNeumannLaplacian2DEig_nonneg (m n : ℕ) (k : Fin m × Fin n) :
    0 ≤ rectNeumannLaplacian2DEig m n k :=
  add_nonneg (neumannLaplacian1DEig_nonneg m k.1) (neumannLaplacian1DEig_nonneg n k.2)

/-- Sharp spectral upper bound: every 2D Neumann eigenvalue satisfies `λ_k < 8`. -/
theorem rectNeumannLaplacian2DEig_lt_eight (m n : ℕ) (k : Fin m × Fin n) :
    rectNeumannLaplacian2DEig m n k < 8 := by
  rw [rectNeumannLaplacian2DEig_def]
  linarith [neumannLaplacian1DEig_lt_four m k.1, neumannLaplacian1DEig_lt_four n k.2]

/-- **Exact 2D DCT-II spectral diagonalization of `Matrix.rectNeumannLaplacian2D`**:
`L_{m,n} = C_{m,n} * diagonal (rectNeumannLaplacian2DEig m n) * C_{m,n}ᵀ`. -/
theorem rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal (m n : ℕ) :
    rectNeumannLaplacian2D m n =
      rectDctTwoMatrix2D m n * diagonal (rectNeumannLaplacian2DEig m n) *
        (rectDctTwoMatrix2D m n)ᵀ := by
  let Cm := dctTwoMatrix m
  let Cn := dctTwoMatrix n
  let Dm := diagonal (neumannLaplacian1DEig m)
  let Dn := diagonal (neumannLaplacian1DEig n)
  have h1 : neumannLaplacian1D m ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Cm ⊗ₖ Cn) * (Dm ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (Cmᵀ ⊗ₖ Cnᵀ) := by
    rw [neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal m]
    nth_rw 1 [← dctTwoMatrix_mul_transpose n]
    dsimp only [Cm, Cn, Dm]
    nth_rw 1 [← Matrix.mul_one (dctTwoMatrix n)]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
  have h2 : (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ neumannLaplacian1D n =
      (Cm ⊗ₖ Cn) * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Dn) * (Cmᵀ ⊗ₖ Cnᵀ) := by
    rw [neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal n]
    nth_rw 1 [← dctTwoMatrix_mul_transpose m]
    dsimp only [Cm, Cn, Dn]
    nth_rw 1 [← Matrix.mul_one (dctTwoMatrix m)]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
  have hdiag : Dm ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Dn = diagonal (rectNeumannLaplacian2DEig m n) := by
    rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal,
      diagonal_add]
    congr 1
    ext k
    simp [rectNeumannLaplacian2DEig_def]
  rw [rectNeumannLaplacian2D_def, kroneckerSum_def, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add,
    hdiag, rectDctTwoMatrix2D_def, transpose_kronecker]

/-- `Matrix.rectNeumannLaplacian2D m n` is positive semidefinite for every `m n : ℕ`. -/
theorem posSemidef_rectNeumannLaplacian2D (m n : ℕ) : (rectNeumannLaplacian2D m n).PosSemidef := by
  rw [rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal]
  have h := (PosSemidef.diagonal (rectNeumannLaplacian2DEig_nonneg m n)).mul_mul_conjTranspose_same
    (rectDctTwoMatrix2D m n)
  simpa only [conjTranspose_eq_transpose_of_trivial] using h

end Neumann2D

/-! ### 2. Regularized Normal Operator and Closed-Form DCT-II Solver -/

section NormalSolver

/-- The 2D regularized Neumann normal operator `1 + η • (L_{2D}ᵀ * L_{2D})`, defined uniformly
for all `m n : ℕ` and `η : ℝ`. -/
def rectNeumannNormalOp (m n : ℕ) (η : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  1 + η • ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n)

/-- Definitional unfolding of `Matrix.rectNeumannNormalOp`. -/
theorem rectNeumannNormalOp_def (m n : ℕ) (η : ℝ) :
    rectNeumannNormalOp m n η =
      1 + η • ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n) := by
  rfl

/-- Entry formula for `Matrix.rectNeumannNormalOp`. -/
@[simp, grind =]
theorem rectNeumannNormalOp_apply (m n : ℕ) (η : ℝ) (i j : Fin m × Fin n) :
    rectNeumannNormalOp m n η i j =
      (if i = j then (1 : ℝ) else 0) +
        η * ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n) i j := by
  simp [rectNeumannNormalOp_def, Matrix.one_apply]

/-- **Exact 2D DCT-II spectral diagonalization of `Matrix.rectNeumannNormalOp`**:
`1 + η • (L_{2D}ᵀ * L_{2D}) = C_{m,n} * diagonal (fun k ↦ 1 + η * λ_k^2) * C_{m,n}ᵀ`. -/
theorem rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal (m n : ℕ) (η : ℝ) :
    rectNeumannNormalOp m n η =
      rectDctTwoMatrix2D m n *
        diagonal (fun k ↦ 1 + η * rectNeumannLaplacian2DEig m n k ^ 2) *
        (rectDctTwoMatrix2D m n)ᵀ := by
  let C := rectDctTwoMatrix2D m n
  let D := diagonal (rectNeumannLaplacian2DEig m n)
  have hL : rectNeumannLaplacian2D m n = C * D * Cᵀ :=
    rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal m n
  have hLtL : (rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n =
      C * diagonal (fun k ↦ rectNeumannLaplacian2DEig m n k ^ 2) * Cᵀ := by
    rw [(isSymm_rectNeumannLaplacian2D m n).eq, hL]
    calc (C * D * Cᵀ) * (C * D * Cᵀ)
        = C * D * (Cᵀ * C) * D * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * (D * D) * Cᵀ := by
          rw [rectDctTwoMatrix2D_transpose_mul_self]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = C * diagonal (fun k ↦ rectNeumannLaplacian2DEig m n k ^ 2) * Cᵀ := by
          dsimp only [D]
          rw [diagonal_mul_diagonal]
          simp only [sq]
  have hone : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) =
      C * diagonal (fun _ ↦ 1) * Cᵀ := by
    rw [diagonal_one, Matrix.mul_one, rectDctTwoMatrix2D_mul_transpose]
  rw [rectNeumannNormalOp_def, hLtL, hone, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul,
    ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
  congr 2

/-- `Matrix.rectNeumannNormalOp m n η` is symmetric positive definite whenever `0 ≤ η`. -/
theorem posDef_rectNeumannNormalOp (m n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (rectNeumannNormalOp m n η).PosDef := by
  rw [rectNeumannNormalOp_def]
  have hgram : ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (rectNeumannLaplacian2D m n)
  exact PosDef.one.add_posSemidef (hgram.smul hη)

/-- `Matrix.rectNeumannNormalOp m n η` is invertible (`IsUnit`) whenever `0 ≤ η`. -/
theorem isUnit_rectNeumannNormalOp (m n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    IsUnit (rectNeumannNormalOp m n η) :=
  (posDef_rectNeumannNormalOp m n hη).isUnit

/-- **Closed-form 2D DCT-II normal-equation solver**: for every `0 ≤ η` and `x b`,
`(1 + η • L₂ᵀ L₂) *ᵥ x = b ↔ x = C_{m,n} *ᵥ (fun k ↦ (1 + η * λ_k^2)⁻¹ * (C_{m,n}ᵀ *ᵥ b) k)`. -/
theorem rectNeumannNormalOp_mulVec_solve (m n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (x b : Fin m × Fin n → ℝ) :
    rectNeumannNormalOp m n η *ᵥ x = b ↔
      x = rectDctTwoMatrix2D m n *ᵥ
        (fun k ↦ (1 + η * rectNeumannLaplacian2DEig m n k ^ 2)⁻¹ *
          ((rectDctTwoMatrix2D m n)ᵀ *ᵥ b) k) := by
  let C := rectDctTwoMatrix2D m n
  let d : Fin m × Fin n → ℝ := fun k ↦ 1 + η * rectNeumannLaplacian2DEig m n k ^ 2
  have hd_ne : ∀ k, d k ≠ 0 := fun k ↦ by
    have : 0 ≤ η * rectNeumannLaplacian2DEig m n k ^ 2 := mul_nonneg hη (sq_nonneg _)
    dsimp [d]; linarith
  have hCT : Cᵀ * C = 1 := rectDctTwoMatrix2D_transpose_mul_self m n
  have hCCt : C * Cᵀ = 1 := rectDctTwoMatrix2D_mul_transpose m n
  have hC_iff : ∀ u v : Fin m × Fin n → ℝ, Cᵀ *ᵥ u = v ↔ u = C *ᵥ v := fun u v ↦
    ⟨fun huv ↦ by rw [← huv, mulVec_mulVec, hCCt, one_mulVec],
     fun huv ↦ by rw [huv, mulVec_mulVec, hCT, one_mulVec]⟩
  have hC_inj : Function.Injective (Cᵀ *ᵥ ·) := fun u v huv ↦ by
    have := congrArg (C *ᵥ ·) huv
    simpa only [mulVec_mulVec, hCCt, one_mulVec] using this
  rw [rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal]
  calc (C * diagonal d * Cᵀ) *ᵥ x = b
      ↔ Cᵀ *ᵥ ((C * diagonal d * Cᵀ) *ᵥ x) = Cᵀ *ᵥ b := hC_inj.eq_iff.symm
    _ ↔ diagonal d *ᵥ (Cᵀ *ᵥ x) = Cᵀ *ᵥ b := by
          rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc Cᵀ, hCT,
            Matrix.one_mul]
    _ ↔ Cᵀ *ᵥ x = fun k ↦ (d k)⁻¹ * (Cᵀ *ᵥ b) k := by
          constructor
          · intro h
            ext k
            have hk := congr_fun h k
            rw [mulVec_diagonal] at hk
            rw [← hk, inv_mul_cancel_left₀ (hd_ne k)]
          · intro h
            ext k
            rw [mulVec_diagonal, h, mul_inv_cancel_left₀ (hd_ne k)]
    _ ↔ x = C *ᵥ (fun k ↦ (d k)⁻¹ * (Cᵀ *ᵥ b) k) := hC_iff x _

end NormalSolver

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit `Fin 2` matrix form for `Matrix.neumannLaplacian1D 2`:
`L_2 = [[1, -1], [-1, 1]]`. -/
theorem neumannLaplacian1D_two :
    neumannLaplacian1D 2 = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neumannLaplacian1D_apply]

/-- Explicit `Fin 2` matrix form for `Matrix.dctTwoMatrix 2`:
`C_2 = (1 / √2) * [[1, 1], [1, -1]]`. -/
theorem dctTwoMatrix_two :
    dctTwoMatrix 2 =
      Matrix.of fun j k : Fin 2 ↦
        if j = 1 ∧ k = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 := by
  have hsqrt : Real.sqrt (2 / (2 : ℝ)) = 1 := by norm_num
  have h1div : Real.sqrt (1 / (2 : ℝ)) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hcos1 : Real.cos (((2 * 0 + 1) * 1 * Real.pi) / (2 * 2)) = 1 / Real.sqrt 2 := by
    have harg : ((2 * (0 : ℝ) + 1) * 1 * Real.pi) / (2 * 2) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hcos3 : Real.cos (((2 * 1 + 1) * 1 * Real.pi) / (2 * 2)) = -(1 / Real.sqrt 2) := by
    have harg : ((2 * (1 : ℝ) + 1) * 1 * Real.pi) / (2 * 2) = Real.pi - Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  ext j k
  fin_cases j <;> fin_cases k <;>
    rw [dctTwoMatrix_apply, discreteCosineMode_apply, of_apply] <;> dsimp
  · rw [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one, h1div]
  · rw [Nat.cast_zero, Nat.cast_one, hsqrt, one_mul]
    exact hcos1
  · rw [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one, h1div]
  · rw [Nat.cast_one, hsqrt, one_mul]
    exact hcos3

/-- Sharpness witness on `Fin 2 × Fin 2`: `Matrix.rectNeumannLaplacian2D 2 2` is positive
semidefinite but NOT positive definite, since the nonzero constant vector lies in its kernel. -/
theorem not_posDef_rectNeumannLaplacian2D_two : ¬ (rectNeumannLaplacian2D 2 2).PosDef := by
  intro hpd
  have hne : Function.const (Fin 2 × Fin 2) (1 : ℝ) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (0, 0))
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [rectNeumannLaplacian2D_mulVec_const_eq_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness on `Fin 2 × Fin 2`: `Matrix.rectNeumannNormalOp 2 2 1` is symmetric positive
definite. -/
theorem posDef_rectNeumannNormalOp_two : (rectNeumannNormalOp 2 2 1).PosDef :=
  posDef_rectNeumannNormalOp 2 2 zero_le_one

/-- Non-vacuity witness on `Fin 2 × Fin 1`: `Matrix.rectNeumannNormalOp 2 1 1` is symmetric positive
definite. -/
theorem posDef_rectNeumannNormalOp_two_one : (rectNeumannNormalOp 2 1 1).PosDef :=
  posDef_rectNeumannNormalOp 2 1 zero_le_one

/-- Sharpness witness for the regularization sign hypothesis `0 ≤ η`: at `m = 2`, `n = 1`, and
`η = -1`, the `(1, 0)` eigenmode gives eigenvalue `1 - 1 * 2^2 = -3 < 0`, so
`Matrix.rectNeumannNormalOp 2 1 (-1)` is NOT positive semidefinite. -/
theorem not_posSemidef_rectNeumannNormalOp_neg_witness :
    ¬ (rectNeumannNormalOp 2 1 (-1)).PosSemidef := by
  intro hpsd
  let C := rectDctTwoMatrix2D 2 1
  let e : Fin 2 × Fin 1 → ℝ := Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : ℝ)
  let v : Fin 2 × Fin 1 → ℝ := C *ᵥ e
  have heig : rectNeumannLaplacian2DEig 2 1 ((1 : Fin 2), (0 : Fin 1)) = 2 := by
    rw [rectNeumannLaplacian2DEig_def, neumannLaplacian1DEig_two_one, neumannLaplacian1DEig_zero,
      add_zero]
  have hCv : Cᵀ *ᵥ v = e := by
    dsimp [v]; rw [mulVec_mulVec, rectDctTwoMatrix2D_transpose_mul_self, one_mulVec]
  have hMv : rectNeumannNormalOp 2 1 (-1) *ᵥ v = (-3 : ℝ) • v := by
    rw [rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal]
    change (C * diagonal (fun k ↦ 1 + (-1 : ℝ) * rectNeumannLaplacian2DEig 2 1 k ^ 2) * Cᵀ) *ᵥ v =
      (-3 : ℝ) • v
    rw [← mulVec_mulVec, ← mulVec_mulVec, hCv]
    have hdiag : diagonal (fun k ↦ 1 + (-1 : ℝ) * rectNeumannLaplacian2DEig 2 1 k ^ 2) *ᵥ e =
        (-3 : ℝ) • e := by
      ext k
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = ((1 : Fin 2), (0 : Fin 1))
      · subst hk; simp [e, heig]; norm_num
      · simp [e, hk]
    rw [hdiag, mulVec_smul]
  have hdot_v : dotProduct v v = 1 := by
    change dotProduct v (C *ᵥ e) = 1
    rw [dotProduct_mulVec, ← mulVec_transpose, hCv]
    simp [e]
  have hnn : 0 ≤ dotProduct v (rectNeumannNormalOp 2 1 (-1) *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  rw [hMv, dotProduct_smul, smul_eq_mul, hdot_v] at hnn
  linarith

/-- Sharpness witness for `0 ≤ η`: `Matrix.rectNeumannNormalOp 2 1 (-1)` is NOT positive
definite. -/
theorem not_posDef_rectNeumannNormalOp_neg_witness : ¬ (rectNeumannNormalOp 2 1 (-1)).PosDef :=
  fun hpd ↦ not_posSemidef_rectNeumannNormalOp_neg_witness hpd.posSemidef

end Witnesses

end Matrix
