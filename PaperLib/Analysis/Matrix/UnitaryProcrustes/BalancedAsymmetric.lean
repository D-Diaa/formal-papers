module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.FactorDistance
public import PaperLib.Probability.RandomMatrix.Hermitization
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic

/-!
# Balanced Asymmetric Matrix Factorizations and Unitary Procrustes Bounds

For finite matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module
establishes Frobenius-norm Lipschitz stability of the Hermitian matrix modulus, Gram-difference
control for balanced asymmetric factorizations, weighted asymmetric Procrustes perturbation bounds,
a scaled pseudoinverse operator-norm bound, and general-linear balancing of full-rank factor pairs:

1. **Lipschitz stability of the Hermitian modulus**: for Hermitian matrices `A, B : Matrix ι ι 𝕜`,
   `matrixFrobNorm (CFC.sqrt (A ^ 2) - CFC.sqrt (B ^ 2)) ≤ matrixFrobNorm (A - B)`
   (`PaperLib.Matrix.abs_hermitian_frobenius_sub_le`).
2. **Balanced Gram-difference inequality**: for balanced factor pairs `Lᴴ * L = Rᴴ * R` and
   `L₀ᴴ * L₀ = R₀ᴴ * R₀`, the sum of squared Gram differences is bounded by twice the squared
   product difference (`PaperLib.Matrix.frobenius_gram_sub_sq_le_of_balanced`).
3. **PSD alignment of Procrustes minimizers and balanced asymmetric Procrustes bound**: every
   right Procrustes minimizer `Q : unitaryGroup r 𝕜` satisfies `((V * Q)ᴴ * W).PosSemidef`
   (`PaperLib.Matrix.posSemidef_conjTranspose_mul_of_isMin_rightProcrustes`). Combining this with
   the factored Gram-difference inequality and the balanced Gram bound yields
   `matrixFrobNorm ((L * O - L₀) * Ssqrt) ^ 2 + matrixFrobNorm ((R * O - R₀) * Ssqrt) ^ 2 ≤`
   `(Real.sqrt 2 + 1) * matrixFrobNorm (L * Rᴴ - U₀ * diagonal (fun i ↦ (σ i : 𝕜)) * V₀ᴴ) ^ 2`
   for every Procrustes minimizer `O` (`PaperLib.Matrix.balanced_asymmetric_procrustes_sq_le`,
   `PaperLib.Matrix.exists_unitary_balanced_asymmetric_procrustes_sq_le`).
4. **Scaled pseudoinverse operator-norm bound**: for `L₀ = U₀ * Ssqrt` with `U₀ᴴ * U₀ = 1` and
   positive singular values `σ`, whenever `l2OpNorm ((L - L₀) * SinvSqrt) < 1`, the Gram matrix
   `Lᴴ * L` is positive definite and
   `l2OpNorm (L * (Lᴴ * L)⁻¹ * Ssqrt) ≤ 1 / (1 - l2OpNorm ((L - L₀) * SinvSqrt))`
   (`PaperLib.Matrix.tong_ma_chi_inv_bound`).
5. **General-linear balancing of full-rank factorizations**: every factor pair `(L, R)` whose
   product `L * Rᴴ` has full inner rank `Fintype.card r` admits `Q : Matrix.GeneralLinearGroup r 𝕜`
   preserving `L * Rᴴ` and balancing the column Gram matrices, together with balanced
   isometric-diagonal factors (`PaperLib.Matrix.exists_gl_balanced_svd_factorization`,
   `PaperLib.Matrix.exists_gl_balanced_factorization`).
6. **Non-vacuity and sharpness witnesses on `Fin 2`**: explicit balanced witnesses, unbalanced
   counterexamples showing that `Lᴴ * L = Rᴴ * R` cannot be omitted in the Gram and Procrustes
   bounds, and an exact-equality sharpness witness for `PaperLib.Matrix.tong_ma_chi_inv_bound`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Matrix.abs_hermitian_frobenius_sub_le`
- `PaperLib.Matrix.frobenius_gram_sub_sq_le_of_balanced`
- `PaperLib.Matrix.posSemidef_conjTranspose_mul_of_isMin_rightProcrustes`
- `PaperLib.Matrix.balanced_asymmetric_procrustes_sq_le`
- `PaperLib.Matrix.exists_unitary_balanced_asymmetric_procrustes_sq_le`
- `PaperLib.Matrix.tong_ma_chi_inv_bound`
- `PaperLib.Matrix.exists_gl_balanced_svd_factorization`
- `PaperLib.Matrix.exists_gl_balanced_factorization`
- `PaperLib.Matrix.balanced_asymmetric_procrustes_witness_fin_two`
- `PaperLib.Matrix.unbalanced_gram_sub_counterexample_fin_two`
- `PaperLib.Matrix.unbalanced_asymmetric_procrustes_counterexample_fin_two`
- `PaperLib.Matrix.tong_ma_chi_inv_bound_sharp_witness_fin_two`
-/

public section

noncomputable section

open Matrix PaperLib.Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Frobenius Lipschitz Bound for the Hermitian Matrix Absolute Value -/

section HermitianModulus

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Left multiplication by a unitary matrix preserves `Matrix.matrixFrobNorm`. -/
private theorem matrixFrobNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    matrixFrobNorm ((U : Matrix m m 𝕜) * A) = matrixFrobNorm A := by
  have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix m m 𝕜)ᴴ, hU, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.matrixFrobNorm`. -/
private theorem matrixFrobNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    matrixFrobNorm (A * (V : Matrix n n 𝕜)) = matrixFrobNorm A := by
  have hstarV : ((star V : unitaryGroup n 𝕜) : Matrix n n 𝕜) = (V : Matrix n n 𝕜)ᴴ := by
    simp [Unitary.coe_star, star_eq_conjTranspose]
  rw [← matrixFrobNorm_conjTranspose, conjTranspose_mul, ← hstarV,
    matrixFrobNorm_unitary_mul (star V) Aᴴ, matrixFrobNorm_conjTranspose]

/-- Spectral factorization of `CFC.sqrt (A ^ 2)` for a Hermitian matrix `A`: its eigenvalues are
the absolute values of those of `A` in the same eigenbasis. -/
private theorem cfc_sqrt_sq_eq_eigenvectorUnitary_mul_abs (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) :
    CFC.sqrt (A ^ 2) =
      (hA.eigenvectorUnitary : Matrix ι ι 𝕜) *
        diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) *
        (hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ := by
  set U : unitaryGroup ι 𝕜 := hA.eigenvectorUnitary
  set M : Matrix ι ι 𝕜 :=
    (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) * (U : Matrix ι ι 𝕜)ᴴ
  have hU_l : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hA_spec : A = (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (U : Matrix ι ι 𝕜)ᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hM_nonneg : 0 ≤ M := by
    refine Matrix.nonneg_iff_posSemidef.mpr ?_
    change ((U : Matrix ι ι 𝕜) * diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) *
      (U : Matrix ι ι 𝕜)ᴴ).PosSemidef
    exact (posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U
      (fun i ↦ |hA.eigenvalues i|)).mpr fun i ↦ abs_nonneg _
  have hdiag : (diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜))) *
        diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) =
      diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [← map_mul, ← map_mul, abs_mul_abs_self]
  have hM_sq : M * M = A ^ 2 := by
    calc
      M * M = (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) *
          ((U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜)) *
          diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) * (U : Matrix ι ι 𝕜)ᴴ := by
        simp only [M, Matrix.mul_assoc]
      _ = (U : Matrix ι ι 𝕜) *
            (diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜)) *
              diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : 𝕜))) *
            (U : Matrix ι ι 𝕜)ᴴ := by
        rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι 𝕜) *
            (diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
              diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))) *
            (U : Matrix ι ι 𝕜)ᴴ := by
        rw [hdiag]
      _ = (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
            ((U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜)) *
            diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * (U : Matrix ι ι 𝕜)ᴴ := by
        rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A * A := by (conv_rhs => rw [hA_spec]); simp only [Matrix.mul_assoc]
      _ = A ^ 2 := (sq A).symm
  rw [← hM_sq, CFC.sqrt_mul_self M hM_nonneg]

/-- **Frobenius Lipschitz stability of the Hermitian matrix modulus**: for any Hermitian matrices
`A, B : Matrix ι ι 𝕜`, `matrixFrobNorm (CFC.sqrt (A ^ 2) - CFC.sqrt (B ^ 2)) ≤
matrixFrobNorm (A - B)`. -/
theorem abs_hermitian_frobenius_sub_le (A B : Matrix ι ι 𝕜)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixFrobNorm (CFC.sqrt (A ^ 2) - CFC.sqrt (B ^ 2)) ≤ matrixFrobNorm (A - B) := by
  set U : unitaryGroup ι 𝕜 := hA.eigenvectorUnitary
  set V : unitaryGroup ι 𝕜 := hB.eigenvectorUnitary
  set W : Matrix ι ι 𝕜 := (U : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜)
  have hU_l : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hV_l : (V : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have hA_spec : A = (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (U : Matrix ι ι 𝕜)ᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hB_spec : B = (V : Matrix ι ι 𝕜) * diagonal (fun i ↦ (hB.eigenvalues i : 𝕜)) *
      (V : Matrix ι ι 𝕜)ᴴ := by
    simpa only [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hB.spectral_theorem
  have hconj (d₁ d₂ : ι → ℝ) :
      (U : Matrix ι ι 𝕜)ᴴ *
          ((U : Matrix ι ι 𝕜) * diagonal (fun i ↦ (d₁ i : 𝕜)) * (U : Matrix ι ι 𝕜)ᴴ -
            (V : Matrix ι ι 𝕜) * diagonal (fun i ↦ (d₂ i : 𝕜)) * (V : Matrix ι ι 𝕜)ᴴ) *
          (V : Matrix ι ι 𝕜) =
        diagonal (fun i ↦ (d₁ i : 𝕜)) * W - W * diagonal (fun i ↦ (d₂ i : 𝕜)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix ι ι 𝕜)ᴴ (U : Matrix ι ι 𝕜), hU_l, Matrix.one_mul]
    · simp only [W, Matrix.mul_assoc, hV_l, Matrix.mul_one]
  have hnorm_diag (d₁ d₂ : ι → ℝ) :
      matrixFrobNorm (diagonal (fun i ↦ (d₁ i : 𝕜)) * W - W * diagonal (fun i ↦ (d₂ i : 𝕜))) ^ 2 =
        ∑ i : ι, ∑ j : ι, (d₁ i - d₂ j) ^ 2 * ‖W i j‖ ^ 2 := by
    rw [matrixFrobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      mul_comm (W i j) ((d₂ j : 𝕜)), ← sub_mul, norm_mul, mul_pow]
    rw [← map_sub, RCLike.norm_ofReal, sq_abs]
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  have hL : matrixFrobNorm (CFC.sqrt (A ^ 2) - CFC.sqrt (B ^ 2)) ^ 2 =
      ∑ i : ι, ∑ j : ι, (|hA.eigenvalues i| - |hB.eigenvalues j|) ^ 2 * ‖W i j‖ ^ 2 := by
    rw [← matrixFrobNorm_mul_unitary _ V, ← matrixFrobNorm_unitary_mul (star U),
      ← Matrix.mul_assoc]
    change matrixFrobNorm ((U : Matrix ι ι 𝕜)ᴴ * (CFC.sqrt (A ^ 2) - CFC.sqrt (B ^ 2)) *
        (V : Matrix ι ι 𝕜)) ^ 2 = _
    rw [cfc_sqrt_sq_eq_eigenvectorUnitary_mul_abs A hA,
      cfc_sqrt_sq_eq_eigenvectorUnitary_mul_abs B hB, hconj, hnorm_diag]
  have hR : matrixFrobNorm (A - B) ^ 2 =
      ∑ i : ι, ∑ j : ι, (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖W i j‖ ^ 2 := by
    rw [← matrixFrobNorm_mul_unitary _ V, ← matrixFrobNorm_unitary_mul (star U),
      ← Matrix.mul_assoc]
    change matrixFrobNorm ((U : Matrix ι ι 𝕜)ᴴ * (A - B) * (V : Matrix ι ι 𝕜)) ^ 2 = _
    nth_rw 1 [hA_spec, hB_spec]
    rw [hconj, hnorm_diag]
  rw [hL, hR]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs := abs_abs_sub_abs_le_abs_sub (hA.eigenvalues i) (hB.eigenvalues j)
  nlinarith [sq_abs (|hA.eigenvalues i| - |hB.eigenvalues j|),
    sq_abs (hA.eigenvalues i - hB.eigenvalues j),
    abs_nonneg (|hA.eigenvalues i| - |hB.eigenvalues j|),
    abs_nonneg (hA.eigenvalues i - hB.eigenvalues j)]

end HermitianModulus

/-! ### 2. Balanced Gram-Difference Inequality via Hermitization -/

section BalancedGram

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype r]

/-- Squared Frobenius norm of a block-diagonal matrix equals the sum of block squared norms. -/
private theorem matrixFrobNorm_fromBlocks_zero_sq (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    matrixFrobNorm (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) B) ^ 2 =
      matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 := by
  rw [matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq]
  simp [Fintype.sum_sum_type]

/-- For a balanced pair `Lᴴ * L = Rᴴ * R`, `CFC.sqrt (hermitize (L * Rᴴ) ^ 2)` equals
`fromBlocks (L * Lᴴ) 0 0 (R * Rᴴ)`. -/
private theorem cfc_sqrt_hermitize_sq_of_balanced [DecidableEq m] [DecidableEq n]
    (L : Matrix m r 𝕜) (R : Matrix n r 𝕜) (hbal : Lᴴ * L = Rᴴ * R) :
    CFC.sqrt (hermitize (L * Rᴴ) ^ 2) = fromBlocks (L * Lᴴ) 0 0 (R * Rᴴ) := by
  classical
  set P : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks (L * Lᴴ) 0 0 (R * Rᴴ)
  set F : Matrix (m ⊕ n) (r ⊕ r) 𝕜 := fromBlocks L 0 0 R
  have hP_eq : P = F * Fᴴ := by
    simp only [P, F, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hP_nonneg : 0 ≤ P :=
    Matrix.nonneg_iff_posSemidef.mpr (hP_eq ▸ Matrix.posSemidef_self_mul_conjTranspose F)
  have hP_sq : P * P = hermitize (L * Rᴴ) ^ 2 := by
    rw [hermitize_sq]
    simp only [P, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · calc
        L * Lᴴ * (L * Lᴴ) = L * (Lᴴ * L) * Lᴴ := by simp only [Matrix.mul_assoc]
        _ = L * (Rᴴ * R) * Lᴴ := by rw [hbal]
        _ = L * Rᴴ * (L * Rᴴ)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    · calc
        R * Rᴴ * (R * Rᴴ) = R * (Rᴴ * R) * Rᴴ := by simp only [Matrix.mul_assoc]
        _ = R * (Lᴴ * L) * Rᴴ := by rw [← hbal]
        _ = (L * Rᴴ)ᴴ * (L * Rᴴ) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← hP_sq, CFC.sqrt_mul_self P hP_nonneg]

/-- **Balanced Gram-difference inequality**: if `Lᴴ * L = Rᴴ * R` and `L₀ᴴ * L₀ = R₀ᴴ * R₀`, then
`matrixFrobNorm (L * Lᴴ - L₀ * L₀ᴴ) ^ 2 + matrixFrobNorm (R * Rᴴ - R₀ * R₀ᴴ) ^ 2 ≤
2 * matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) ^ 2`. -/
theorem frobenius_gram_sub_sq_le_of_balanced (L L₀ : Matrix m r 𝕜) (R R₀ : Matrix n r 𝕜)
    (hbal : Lᴴ * L = Rᴴ * R) (hbal₀ : L₀ᴴ * L₀ = R₀ᴴ * R₀) :
    matrixFrobNorm (L * Lᴴ - L₀ * L₀ᴴ) ^ 2 + matrixFrobNorm (R * Rᴴ - R₀ * R₀ᴴ) ^ 2 ≤
      2 * matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) ^ 2 := by
  classical
  have hLip := abs_hermitian_frobenius_sub_le (hermitize (L * Rᴴ)) (hermitize (L₀ * R₀ᴴ))
    (isHermitian_hermitize _) (isHermitian_hermitize _)
  rw [cfc_sqrt_hermitize_sq_of_balanced L R hbal,
    cfc_sqrt_hermitize_sq_of_balanced L₀ R₀ hbal₀] at hLip
  have hsq : matrixFrobNorm (fromBlocks (L * Lᴴ) 0 0 (R * Rᴴ) -
        fromBlocks (L₀ * L₀ᴴ) 0 0 (R₀ * R₀ᴴ)) ^ 2 ≤
      matrixFrobNorm (hermitize (L * Rᴴ) - hermitize (L₀ * R₀ᴴ)) ^ 2 :=
    (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mpr hLip
  have hsub_blocks : fromBlocks (L * Lᴴ) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (R * Rᴴ) -
      fromBlocks (L₀ * L₀ᴴ) 0 0 (R₀ * R₀ᴴ) =
      fromBlocks (L * Lᴴ - L₀ * L₀ᴴ) 0 0 (R * Rᴴ - R₀ * R₀ᴴ) := by
    rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [neg_zero, add_zero, ← sub_eq_add_neg]
  rw [hsub_blocks, matrixFrobNorm_fromBlocks_zero_sq, ← hermitize_sub] at hsq
  have hherm : matrixFrobNorm (hermitize (L * Rᴴ - L₀ * R₀ᴴ)) ^ 2 =
      2 * matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
    exact frobenius_norm_hermitize_sq (L * Rᴴ - L₀ * R₀ᴴ)
  linarith

end BalancedGram

/-! ### 3. PSD Alignment of Right Procrustes Minimizers and Balanced Asymmetric Bound -/

section BalancedAsymmetricProcrustes

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]

/-- **PSD alignment for every right unitary Procrustes minimizer**: for any `W, V : Matrix m r 𝕜`
and any unitary matrix `Q : unitaryGroup r 𝕜` minimizing `matrixFrobNorm (W - V * Q) ^ 2` over
`unitaryGroup r 𝕜`, the cross-Gram matrix `(V * Q)ᴴ * W` is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_of_isMin_rightProcrustes (W V : Matrix m r 𝕜)
    (Q : unitaryGroup r 𝕜)
    (hQ : ∀ R : unitaryGroup r 𝕜,
      matrixFrobNorm (W - V * (Q : Matrix r r 𝕜)) ^ 2 ≤
        matrixFrobNorm (W - V * (R : Matrix r r 𝕜)) ^ 2) :
    ((V * (Q : Matrix r r 𝕜))ᴴ * W).PosSemidef := by
  classical
  obtain ⟨U₁, U₂, s, hs, hsvd⟩ := exists_unitary_svd (Vᴴ * W)
  have hQ_eq : matrixFrobNorm (W - V * (Q : Matrix r r 𝕜)) ^ 2 =
      matrixFrobNorm W ^ 2 + matrixFrobNorm V ^ 2 - 2 * schattenNorm 1 (Vᴴ * W) := by
    open scoped Matrix.Norms.Frobenius in
    have hge := frobenius_sub_mul_unitary_sq_ge W V Q
    obtain ⟨R₀, _, hR₀⟩ := exists_unitary_posSemidef_conjTranspose_mul_sq W V
    have hle := hQ R₀
    simp only [matrixFrobNorm_eq_frobenius_norm] at hle ⊢
    linarith
  have hQ_exp : matrixFrobNorm (W - V * (Q : Matrix r r 𝕜)) ^ 2 =
      matrixFrobNorm W ^ 2 + matrixFrobNorm V ^ 2 -
        2 * RCLike.re (Wᴴ * V * (Q : Matrix r r 𝕜)).trace := by
    open scoped Matrix.Norms.Frobenius in
    simp only [matrixFrobNorm_eq_frobenius_norm]
    exact frobenius_sub_mul_unitary_sq_eq W V (mem_unitaryGroup_iff.mp Q.property)
  have htr : RCLike.re ((Vᴴ * W)ᴴ * (Q : Matrix r r 𝕜)).trace = schattenNorm 1 (Vᴴ * W) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]; linarith
  set Z : unitaryGroup r 𝕜 := star U₁ * Q * U₂
  have hZ_coe : (Z : Matrix r r 𝕜) =
      (U₁ : Matrix r r 𝕜)ᴴ * (Q : Matrix r r 𝕜) * (U₂ : Matrix r r 𝕜) := rfl
  have htr_Z : ∑ i : r, s i * RCLike.re ((Z : Matrix r r 𝕜) i i) = ∑ i : r, s i := by
    have hsch := schattenNorm_one_of_unitary_svd hsvd hs
    have hdiag_tr : ((Vᴴ * W)ᴴ * (Q : Matrix r r 𝕜)).trace =
        (diagonal (fun i ↦ (s i : 𝕜)) * (Z : Matrix r r 𝕜)).trace := by
      rw [hsvd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        diagonal_conjTranspose]
      have hstar_s : star (fun i : r ↦ (s i : 𝕜)) = fun i ↦ (s i : 𝕜) := by funext i; simp
      rw [hstar_s, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm (U₂ : Matrix r r 𝕜), hZ_coe]
      simp only [Matrix.mul_assoc]
    rw [← hsch, ← htr, hdiag_tr]
    simp only [trace, Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diagonal_mul]
  have hZ_diag_eq : ∀ i : r, s i ≠ 0 → (Z : Matrix r r 𝕜) i i = 1 := by
    intro i hsi
    have hle_t : ∀ j : r, s j * RCLike.re ((Z : Matrix r r 𝕜) j j) ≤ s j := fun j ↦
      mul_le_of_le_one_right (hs j) (re_diag_le_one_of_mem_unitaryGroup Z.property j)
    have heq_t : s i * RCLike.re ((Z : Matrix r r 𝕜) i i) = s i := by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle_t j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_t i) hne⟩
      linarith
    exact (re_diag_eq_one_iff_eq_one_of_mem_unitaryGroup Z.property i).mp
      (mul_left_cancel₀ hsi (by simpa using heq_t))
  have hZ_row_zero : ∀ i j : r, s i ≠ 0 → j ≠ i → (Z : Matrix r r 𝕜) i j = 0 := by
    intro i j hsi hji
    have hZZ : ((Z : Matrix r r 𝕜) * (Z : Matrix r r 𝕜)ᴴ) i i = (1 : Matrix r r 𝕜) i i :=
      congrArg (fun M : Matrix r r 𝕜 ↦ M i i)
        (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Z.property)
    have hsum_norm : ∑ k : r, ‖(Z : Matrix r r 𝕜) i k‖ ^ 2 = 1 := by
      have hre := congrArg RCLike.re hZZ
      rw [one_apply_eq, RCLike.one_re, Matrix.mul_apply, map_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← map_pow, RCLike.ofReal_re]
    have hii : ‖(Z : Matrix r r 𝕜) i i‖ ^ 2 = 1 := by
      rw [hZ_diag_eq i hsi, norm_one, one_pow]
    have hrest : ∑ k ∈ Finset.univ.erase i, ‖(Z : Matrix r r 𝕜) i k‖ ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k ↦ ‖(Z : Matrix r r 𝕜) i k‖ ^ 2) (Finset.mem_univ i)
      linarith
    have hzero : ‖(Z : Matrix r r 𝕜) i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hrest j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hZ_mul_diag : (Z : Matrix r r 𝕜)ᴴ * diagonal (fun i ↦ (s i : 𝕜)) =
      diagonal (fun i ↦ (s i : 𝕜)) := by
    ext j i
    simp only [mul_diagonal, conjTranspose_apply, diagonal_apply]
    by_cases hji : j = i
    · subst hji
      by_cases hsi : s j = 0
      · simp [hsi]
      · simp [hZ_diag_eq j hsi]
    · by_cases hsi : s i = 0
      · simp [hji, hsi]
      · simp [hji, hZ_row_zero i j hsi hji]
  have hprod : (V * (Q : Matrix r r 𝕜))ᴴ * W =
      (U₂ : Matrix r r 𝕜) * diagonal (fun i ↦ (s i : 𝕜)) * (U₂ : Matrix r r 𝕜)ᴴ := by
    have hU₂_r : (U₂ : Matrix r r 𝕜) * (U₂ : Matrix r r 𝕜)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U₂.property
    have hQ_U₁ : (Q : Matrix r r 𝕜)ᴴ * (U₁ : Matrix r r 𝕜) =
        (U₂ : Matrix r r 𝕜) * (Z : Matrix r r 𝕜)ᴴ := by
      rw [hZ_coe, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc
        (Q : Matrix r r 𝕜)ᴴ * (U₁ : Matrix r r 𝕜)
            = ((U₂ : Matrix r r 𝕜) * (U₂ : Matrix r r 𝕜)ᴴ) *
                ((Q : Matrix r r 𝕜)ᴴ * (U₁ : Matrix r r 𝕜)) := by
          rw [hU₂_r, Matrix.one_mul]
        _ = (U₂ : Matrix r r 𝕜) *
              ((U₂ : Matrix r r 𝕜)ᴴ * ((Q : Matrix r r 𝕜)ᴴ * (U₁ : Matrix r r 𝕜))) := by
          simp only [Matrix.mul_assoc]
    calc
      (V * (Q : Matrix r r 𝕜))ᴴ * W = (Q : Matrix r r 𝕜)ᴴ * (Vᴴ * W) := by
        rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q : Matrix r r 𝕜)ᴴ * (U₁ : Matrix r r 𝕜) *
            diagonal (fun i ↦ (s i : 𝕜)) * (U₂ : Matrix r r 𝕜)ᴴ := by
        rw [hsvd]; simp only [Matrix.mul_assoc]
      _ = (U₂ : Matrix r r 𝕜) * ((Z : Matrix r r 𝕜)ᴴ * diagonal (fun i ↦ (s i : 𝕜))) *
            (U₂ : Matrix r r 𝕜)ᴴ := by
        rw [hQ_U₁]; simp only [Matrix.mul_assoc]
      _ = (U₂ : Matrix r r 𝕜) * diagonal (fun i ↦ (s i : 𝕜)) * (U₂ : Matrix r r 𝕜)ᴴ := by
        rw [hZ_mul_diag]
  rw [hprod]
  exact (posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U₂ s).mpr hs

omit [DecidableEq r] in
/-- First-step Gram-difference lower bound (Tu et al.): when `(Xᴴ * Y).PosSemidef`,
`2 * (Real.sqrt 2 - 1) * matrixFrobNorm (X * (Y - X)ᴴ) ^ 2 ≤
matrixFrobNorm (Y * Yᴴ - X * Xᴴ) ^ 2`. -/
private theorem tu_step1_of_posSemidef {p : Type*} [Fintype p]
    (X Y : Matrix p r 𝕜) (hpsd : (Xᴴ * Y).PosSemidef) :
    2 * (Real.sqrt 2 - 1) * matrixFrobNorm (X * (Y - X)ᴴ) ^ 2 ≤
      matrixFrobNorm (Y * Yᴴ - X * Xᴴ) ^ 2 := by
  classical
  set D : Matrix p r 𝕜 := Y - X
  have hXhY : Xᴴ * Y = Xᴴ * X + Xᴴ * D := by simp only [D, Matrix.mul_sub]; abel
  have hHerm : (Xᴴ * D).IsHermitian := by
    have hEq : Xᴴ * D = Xᴴ * Y - Xᴴ * X := by rw [hXhY]; abel
    rw [hEq]
    exact hpsd.isHermitian.sub (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  have hD_herm : Dᴴ * X = Xᴴ * D := by
    have h := hHerm.eq; rwa [conjTranspose_mul, conjTranspose_conjTranspose] at h
  have hdiff : Y * Yᴴ - X * Xᴴ = X * Dᴴ + D * Xᴴ + D * Dᴴ := by
    have hY : Y = X + D := by simp [D]
    rw [hY, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hdiff_herm : (Y * Yᴴ - X * Xᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  have hlhs : matrixFrobNorm (Y * Yᴴ - X * Xᴴ) ^ 2 =
      2 * matrixFrobNorm (X * Dᴴ) ^ 2 + 2 * matrixFrobNorm (Xᴴ * D) ^ 2 +
        matrixFrobNorm (Dᴴ * D) ^ 2 + 4 * RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hdiff_herm.eq, hdiff]
    have h1 : (X * Dᴴ * (X * Dᴴ)).trace = ((Xᴴ * D)ᴴ * (Xᴴ * D)).trace := by
      rw [hHerm.eq, Matrix.mul_assoc, trace_mul_comm X, ← Matrix.mul_assoc Dᴴ X,
        hD_herm, Matrix.mul_assoc, hD_herm]
    have h2 : (D * Xᴴ * (D * Xᴴ)).trace = ((Xᴴ * D)ᴴ * (Xᴴ * D)).trace := by
      rw [hHerm.eq, Matrix.mul_assoc, trace_mul_comm D, ← Matrix.mul_assoc Xᴴ D, Matrix.mul_assoc]
    have h3 : (X * Dᴴ * (D * Xᴴ)).trace = ((X * Dᴴ)ᴴ * (X * Dᴴ)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm (X * Dᴴ), Matrix.mul_assoc]
    have h4 : (D * Xᴴ * (X * Dᴴ)).trace = ((X * Dᴴ)ᴴ * (X * Dᴴ)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have h5 : (D * Dᴴ * (D * Dᴴ)).trace = ((Dᴴ * D)ᴴ * (Dᴴ * D)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm D,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h6 : (X * Dᴴ * (D * Dᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm X, ← Matrix.mul_assoc Dᴴ D, Matrix.mul_assoc (Dᴴ * D),
        hD_herm, trace_mul_comm (Dᴴ * D)]
    have h7 : (D * Dᴴ * (X * Dᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [trace_mul_comm (D * Dᴴ), h6]
    have h8 : (D * Xᴴ * (D * Dᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm D, ← Matrix.mul_assoc Xᴴ D, Matrix.mul_assoc]
    have h9 : (D * Dᴴ * (D * Xᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [trace_mul_comm (D * Dᴴ), h8]
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add, map_add, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, ← matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    ring
  have hsq_term : matrixFrobNorm (((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D) ^ 2 =
      2 * matrixFrobNorm (Xᴴ * D) ^ 2 + matrixFrobNorm (Dᴴ * D) ^ 2 +
        2 * Real.sqrt 2 * RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
    have hDD_h : (Dᴴ * D).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    have hsum_h : (((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, RCLike.star_def,
        RCLike.conj_ofReal, hHerm.eq, hDD_h.eq]
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hsum_h.eq]
    have htr_c : (Dᴴ * D * (Xᴴ * D)).trace = (Xᴴ * D * (Dᴴ * D)).trace :=
      trace_mul_comm (Dᴴ * D) (Xᴴ * D)
    have hA : RCLike.re (Xᴴ * D * (Xᴴ * D)).trace = matrixFrobNorm (Xᴴ * D) ^ 2 := by
      rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hHerm.eq]
    have hB : RCLike.re (Dᴴ * D * (Dᴴ * D)).trace = matrixFrobNorm (Dᴴ * D) ^ 2 := by
      rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hDD_h.eq]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
      smul_eq_mul, map_add, mul_add, RCLike.re_ofReal_mul, htr_c, hA, hB]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have htr_nonneg : 0 ≤ RCLike.re (Xᴴ * Y * (Dᴴ * D)).trace :=
    re_trace_mul_nonneg_of_posSemidef hpsd (Matrix.posSemidef_conjTranspose_mul_self D)
  have htr_split : RCLike.re (Xᴴ * Y * (Dᴴ * D)).trace =
      matrixFrobNorm (X * Dᴴ) ^ 2 + RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
    rw [hXhY, Matrix.add_mul, trace_add, map_add]
    have hXXDD : (Xᴴ * X * (Dᴴ * D)).trace = ((X * Dᴴ)ᴴ * (X * Dᴴ)).trace := by
      symm
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        trace_mul_comm D, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X]
    rw [hXXDD, ← matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  have hcoeff : 0 ≤ 4 - 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hmul_lb := mul_le_mul_of_nonneg_left (show -matrixFrobNorm (X * Dᴴ) ^ 2 ≤
    RCLike.re (Xᴴ * D * (Dᴴ * D)).trace by linarith) hcoeff
  have hsq_nonneg := sq_nonneg (matrixFrobNorm (((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D))
  linarith

omit [DecidableEq r] in
/-- Squared Frobenius norm of a vertically stacked matrix `fromRows A B`. -/
private theorem matrixFrobNorm_fromRows_sq (A : Matrix m r 𝕜) (B : Matrix n r 𝕜) :
    matrixFrobNorm (fromRows A B) ^ 2 = matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 := by
  rw [matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq]
  simp [Fintype.sum_sum_type]

omit [DecidableEq r] in
/-- Squared Frobenius norm of a `2 × 2` block matrix. -/
private theorem matrixFrobNorm_fromBlocks_sq (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (C : Matrix n m 𝕜) (D : Matrix n n 𝕜) :
    matrixFrobNorm (fromBlocks A B C D) ^ 2 =
      matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2 +
        matrixFrobNorm C ^ 2 + matrixFrobNorm D ^ 2 := by
  rw [matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq,
    matrixFrobNorm_sq]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

/-- Unitary right-action identity rewriting stacked right Procrustes distance as a sum of factor
differences. -/
private theorem matrixFrobNorm_fromRows_sub_mul_unitary_sq (L L₀ : Matrix m r 𝕜)
    (R R₀ : Matrix n r 𝕜) (Q : unitaryGroup r 𝕜) :
    matrixFrobNorm (fromRows L R - fromRows L₀ R₀ * (Q : Matrix r r 𝕜)) ^ 2 =
      matrixFrobNorm (L * ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) - L₀) ^ 2 +
        matrixFrobNorm (R * ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) - R₀) ^ 2 := by
  have hQ_r : (Q : Matrix r r 𝕜) * ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) = 1 := by
    simpa only [Unitary.coe_star] using mem_unitaryGroup_iff.mp Q.property
  have hmul : (fromRows L R - fromRows L₀ R₀ * (Q : Matrix r r 𝕜)) *
        ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) =
      fromRows (L * ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) - L₀)
        (R * ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) - R₀) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hQ_r, Matrix.mul_one]
    ext (i | j) k <;> simp
  rw [← matrixFrobNorm_mul_unitary (fromRows L R - fromRows L₀ R₀ * (Q : Matrix r r 𝕜)) (star Q),
    hmul, matrixFrobNorm_fromRows_sq]

/-- **Balanced asymmetric Procrustes perturbation bound** (Tong–Ma–Chi, Lemma 24, generalized
over `[RCLike 𝕜]`): for orthonormal factor bases `U₀, V₀`, nonnegative singular values `σ`, balanced
ground-truth factors `L₀ = U₀ * Ssqrt`, `R₀ = V₀ * Ssqrt` (satisfying
`L₀ * R₀ᴴ = U₀ * diagonal (fun i ↦ (σ i : 𝕜)) * V₀ᴴ`), and any balanced pair `(L, R)` with
`Lᴴ * L = Rᴴ * R`, every unitary Procrustes minimizer `O : unitaryGroup r 𝕜` satisfies
`matrixFrobNorm ((L * O - L₀) * Ssqrt) ^ 2 + matrixFrobNorm ((R * O - R₀) * Ssqrt) ^ 2 ≤`
`(Real.sqrt 2 + 1) * matrixFrobNorm (L * Rᴴ - U₀ * diagonal (fun i ↦ (σ i : 𝕜)) * V₀ᴴ) ^ 2`. -/
theorem balanced_asymmetric_procrustes_sq_le
    (U₀ : Matrix m r 𝕜) (V₀ : Matrix n r 𝕜) (σ : r → ℝ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hV₀ : V₀ᴴ * V₀ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (L : Matrix m r 𝕜) (R : Matrix n r 𝕜) (hbal : Lᴴ * L = Rᴴ * R)
    (O : unitaryGroup r 𝕜)
    (hO : ∀ Q : unitaryGroup r 𝕜,
      matrixFrobNorm (L * (O : Matrix r r 𝕜) - U₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 +
        matrixFrobNorm
          (R * (O : Matrix r r 𝕜) - V₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 ≤
      matrixFrobNorm (L * (Q : Matrix r r 𝕜) - U₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 +
        matrixFrobNorm
          (R * (Q : Matrix r r 𝕜) - V₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2) :
    matrixFrobNorm
        ((L * (O : Matrix r r 𝕜) - U₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) *
          diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 +
      matrixFrobNorm
        ((R * (O : Matrix r r 𝕜) - V₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) *
          diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 ≤
      (Real.sqrt 2 + 1) *
        matrixFrobNorm (L * Rᴴ - U₀ * diagonal (fun i ↦ (σ i : 𝕜)) * V₀ᴴ) ^ 2 := by
  set Ssqrt : Matrix r r 𝕜 := diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))
  set L₀ : Matrix m r 𝕜 := U₀ * Ssqrt
  set R₀ : Matrix n r 𝕜 := V₀ * Ssqrt
  set F : Matrix (m ⊕ n) r 𝕜 := fromRows L R
  set F₀ : Matrix (m ⊕ n) r 𝕜 := fromRows L₀ R₀
  have hS_herm : Ssqrtᴴ = Ssqrt := by
    simp only [Ssqrt, diagonal_conjTranspose]; congr 1; funext i; simp
  have hL₀_gram : L₀ᴴ * L₀ = Ssqrt * Ssqrt := by
    simp only [L₀, conjTranspose_mul, hS_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀, Matrix.one_mul]
  have hR₀_gram : R₀ᴴ * R₀ = Ssqrt * Ssqrt := by
    simp only [R₀, conjTranspose_mul, hS_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V₀ᴴ V₀, hV₀, Matrix.one_mul]
  have hbal₀ : L₀ᴴ * L₀ = R₀ᴴ * R₀ := hL₀_gram.trans hR₀_gram.symm
  have hL₀R₀ : L₀ * R₀ᴴ = U₀ * diagonal (fun i ↦ (σ i : 𝕜)) * V₀ᴴ := by
    have hSS : Ssqrt * Ssqrt = diagonal (fun i ↦ (σ i : 𝕜)) := by
      rw [diagonal_mul_diagonal]
      congr 1; funext i
      calc (Real.sqrt (σ i) : 𝕜) * (Real.sqrt (σ i) : 𝕜)
          = ((Real.sqrt (σ i) * Real.sqrt (σ i) : ℝ) : 𝕜) := by push_cast; rfl
        _ = (σ i : 𝕜) := by rw [Real.mul_self_sqrt (hσ i)]
    simp only [L₀, R₀, conjTranspose_mul, hS_herm]
    rw [Matrix.mul_assoc U₀ Ssqrt (Ssqrt * V₀ᴴ), ← Matrix.mul_assoc Ssqrt Ssqrt V₀ᴴ, hSS,
      ← Matrix.mul_assoc]
  have hQ_min : ∀ Q : unitaryGroup r 𝕜,
      matrixFrobNorm (F - F₀ * ((star O : unitaryGroup r 𝕜) : Matrix r r 𝕜)) ^ 2 ≤
        matrixFrobNorm (F - F₀ * (Q : Matrix r r 𝕜)) ^ 2 := by
    intro Q
    rw [matrixFrobNorm_fromRows_sub_mul_unitary_sq L L₀ R R₀ (star O),
      matrixFrobNorm_fromRows_sub_mul_unitary_sq L L₀ R R₀ Q, star_star]
    exact hO (star Q)
  have hpsd := posSemidef_conjTranspose_mul_of_isMin_rightProcrustes F F₀ (star O) hQ_min
  set X : Matrix (m ⊕ n) r 𝕜 := F₀ * ((star O : unitaryGroup r 𝕜) : Matrix r r 𝕜)
  have htu := tu_step1_of_posSemidef X F hpsd
  have hstarO_coe : ((star O : unitaryGroup r 𝕜) : Matrix r r 𝕜) = (O : Matrix r r 𝕜)ᴴ := by
    simp [Unitary.coe_star, star_eq_conjTranspose]
  have hO_r : (O : Matrix r r 𝕜) * (O : Matrix r r 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp O.property
  have hO_l : (O : Matrix r r 𝕜)ᴴ * (O : Matrix r r 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp O.property
  have hXX : X * Xᴴ = F₀ * F₀ᴴ := by
    simp only [X, hstarO_coe, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (O : Matrix r r 𝕜)ᴴ (O : Matrix r r 𝕜), hO_l, Matrix.one_mul]
  set Δ : Matrix (m ⊕ n) r 𝕜 := fromRows (L * (O : Matrix r r 𝕜) - L₀) (R * (O : Matrix r r 𝕜) - R₀)
  have hXD : X * (F - X)ᴴ = F₀ * Δᴴ := by
    have hF_sub : F - X = Δ * (O : Matrix r r 𝕜)ᴴ := by
      have hX_rows : X = fromRows (L₀ * (O : Matrix r r 𝕜)ᴴ) (R₀ * (O : Matrix r r 𝕜)ᴴ) := by
        ext (i | j) k <;> simp [X, F₀, hstarO_coe, Matrix.mul_apply]
      have hL_s : L - L₀ * (O : Matrix r r 𝕜)ᴴ =
          (L * (O : Matrix r r 𝕜) - L₀) * (O : Matrix r r 𝕜)ᴴ := by
        calc
          L - L₀ * (O : Matrix r r 𝕜)ᴴ
              = L * ((O : Matrix r r 𝕜) * (O : Matrix r r 𝕜)ᴴ) - L₀ * (O : Matrix r r 𝕜)ᴴ := by
            rw [hO_r, Matrix.mul_one]
          _ = (L * (O : Matrix r r 𝕜) - L₀) * (O : Matrix r r 𝕜)ᴴ := by
            rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      have hR_s : R - R₀ * (O : Matrix r r 𝕜)ᴴ =
          (R * (O : Matrix r r 𝕜) - R₀) * (O : Matrix r r 𝕜)ᴴ := by
        calc
          R - R₀ * (O : Matrix r r 𝕜)ᴴ
              = R * ((O : Matrix r r 𝕜) * (O : Matrix r r 𝕜)ᴴ) - R₀ * (O : Matrix r r 𝕜)ᴴ := by
            rw [hO_r, Matrix.mul_one]
          _ = (R * (O : Matrix r r 𝕜) - R₀) * (O : Matrix r r 𝕜)ᴴ := by
            rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      rw [hX_rows]
      ext (i | j) k
      · change (L - L₀ * (O : Matrix r r 𝕜)ᴴ) i k = (Δ * (O : Matrix r r 𝕜)ᴴ) (Sum.inl i) k
        rw [hL_s]; simp [Δ, Matrix.mul_apply]
      · change (R - R₀ * (O : Matrix r r 𝕜)ᴴ) j k = (Δ * (O : Matrix r r 𝕜)ᴴ) (Sum.inr j) k
        rw [hR_s]; simp [Δ, Matrix.mul_apply]
    rw [hF_sub, conjTranspose_mul, conjTranspose_conjTranspose]
    calc
      X * ((O : Matrix r r 𝕜) * Δᴴ) = F₀ * ((O : Matrix r r 𝕜)ᴴ * (O : Matrix r r 𝕜)) * Δᴴ := by
        simp only [X, hstarO_coe, Matrix.mul_assoc]
      _ = F₀ * Δᴴ := by rw [hO_l, Matrix.mul_one]
  have hF₀_gram : F₀ᴴ * F₀ = (2 : 𝕜) • (Ssqrt * Ssqrt) := by
    have hfrom : F₀ᴴ * F₀ = L₀ᴴ * L₀ + R₀ᴴ * R₀ := by
      ext i j
      simp only [F₀, Matrix.mul_apply, conjTranspose_apply, fromRows_apply_inl, fromRows_apply_inr,
        Fintype.sum_sum_type]
      rfl
    rw [hfrom, hL₀_gram, hR₀_gram, two_smul]
  have hLHS : matrixFrobNorm (X * (F - X)ᴴ) ^ 2 =
      2 * (matrixFrobNorm ((L * (O : Matrix r r 𝕜) - L₀) * Ssqrt) ^ 2 +
        matrixFrobNorm ((R * (O : Matrix r r 𝕜) - R₀) * Ssqrt) ^ 2) := by
    rw [hXD, matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm Δ,
      ← Matrix.mul_assoc F₀ᴴ F₀, hF₀_gram, Matrix.smul_mul, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    have hre2 : RCLike.re ((2 : 𝕜) * (Ssqrt * Ssqrt * Δᴴ * Δ).trace) =
        2 * RCLike.re (Ssqrt * Ssqrt * Δᴴ * Δ).trace := by
      simp
    have htr_Δ : (Ssqrt * Ssqrt * Δᴴ * Δ).trace = ((Δ * Ssqrt)ᴴ * (Δ * Ssqrt)).trace := by
      rw [conjTranspose_mul, hS_herm]
      calc
        (Ssqrt * Ssqrt * Δᴴ * Δ).trace
            = (Ssqrt * (Ssqrt * (Δᴴ * Δ))).trace := by simp only [Matrix.mul_assoc]
        _ = (Ssqrt * (Δᴴ * Δ) * Ssqrt).trace := trace_mul_comm Ssqrt _
        _ = (Ssqrt * Δᴴ * (Δ * Ssqrt)).trace := by simp only [Matrix.mul_assoc]
    have hΔS : Δ * Ssqrt = fromRows ((L * (O : Matrix r r 𝕜) - L₀) * Ssqrt)
        ((R * (O : Matrix r r 𝕜) - R₀) * Ssqrt) := by
      ext (i | j) k <;> simp [Δ, Matrix.mul_apply]
    rw [hre2, htr_Δ, ← matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hΔS,
      matrixFrobNorm_fromRows_sq]
  have hFF_sub : F * Fᴴ - F₀ * F₀ᴴ =
      fromBlocks (L * Lᴴ - L₀ * L₀ᴴ) (L * Rᴴ - L₀ * R₀ᴴ)
        (R * Lᴴ - R₀ * L₀ᴴ) (R * Rᴴ - R₀ * R₀ᴴ) := by
    ext (i | j) (i' | j') <;>
      simp only [F, F₀, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.mul_apply, conjTranspose_apply,
        fromRows_apply_inl, fromRows_apply_inr]
  have hRL_frob : matrixFrobNorm (R * Lᴴ - R₀ * L₀ᴴ) = matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) := by
    rw [← matrixFrobNorm_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  have hRHS : matrixFrobNorm (F * Fᴴ - F₀ * F₀ᴴ) ^ 2 ≤
      4 * matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) ^ 2 := by
    rw [hFF_sub, matrixFrobNorm_fromBlocks_sq, hRL_frob]
    linarith [frobenius_gram_sub_sq_le_of_balanced L L₀ R R₀ hbal hbal₀]
  have hcomb : 4 * (Real.sqrt 2 - 1) *
      (matrixFrobNorm ((L * (O : Matrix r r 𝕜) - L₀) * Ssqrt) ^ 2 +
        matrixFrobNorm ((R * (O : Matrix r r 𝕜) - R₀) * Ssqrt) ^ 2) ≤
      4 * matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) ^ 2 := by
    rw [hXX, hLHS] at htu; linarith
  have hsq2_pos : 0 < Real.sqrt 2 + 1 := by linarith [Real.sqrt_nonneg 2]
  have hprod_one : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hL₀R₀] at hcomb
  have hscaled := mul_le_mul_of_nonneg_left hcomb hsq2_pos.le
  nlinarith [hprod_one]

/-- Existential form of `Matrix.balanced_asymmetric_procrustes_sq_le`: there exists a unitary
matrix `O : unitaryGroup r 𝕜` achieving the balanced asymmetric Procrustes bound. -/
theorem exists_unitary_balanced_asymmetric_procrustes_sq_le
    (U₀ : Matrix m r 𝕜) (V₀ : Matrix n r 𝕜) (σ : r → ℝ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hV₀ : V₀ᴴ * V₀ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (L : Matrix m r 𝕜) (R : Matrix n r 𝕜) (hbal : Lᴴ * L = Rᴴ * R) :
    ∃ O : unitaryGroup r 𝕜,
      matrixFrobNorm
          ((L * (O : Matrix r r 𝕜) - U₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) *
            diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 +
        matrixFrobNorm
          ((R * (O : Matrix r r 𝕜) - V₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) *
            diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ^ 2 ≤
        (Real.sqrt 2 + 1) *
          matrixFrobNorm (L * Rᴴ - U₀ * diagonal (fun i ↦ (σ i : 𝕜)) * V₀ᴴ) ^ 2 := by
  classical
  set Ssqrt : Matrix r r 𝕜 := diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))
  set F : Matrix (m ⊕ n) r 𝕜 := fromRows L R
  set F₀ : Matrix (m ⊕ n) r 𝕜 := fromRows (U₀ * Ssqrt) (V₀ * Ssqrt)
  obtain ⟨Q₀, _, hQ₀⟩ := exists_unitary_posSemidef_conjTranspose_mul_sq F F₀
  refine ⟨star Q₀, balanced_asymmetric_procrustes_sq_le U₀ V₀ σ hU₀ hV₀ hσ L R hbal (star Q₀) ?_⟩
  intro Q
  rw [← matrixFrobNorm_fromRows_sub_mul_unitary_sq L (U₀ * Ssqrt) R (V₀ * Ssqrt) Q₀,
    ← star_star Q,
    ← matrixFrobNorm_fromRows_sub_mul_unitary_sq L (U₀ * Ssqrt) R (V₀ * Ssqrt) (star Q)]
  change matrixFrobNorm (F - F₀ * (Q₀ : Matrix r r 𝕜)) ^ 2 ≤
    matrixFrobNorm (F - F₀ * ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜)) ^ 2
  open scoped Matrix.Norms.Frobenius in
  simpa only [matrixFrobNorm_eq_frobenius_norm, hQ₀] using
    frobenius_sub_mul_unitary_sq_ge F F₀ (star Q)

end BalancedAsymmetricProcrustes

/-! ### 4. Scaled Pseudoinverse Operator-Norm Bound -/

section ScaledInverseBound

variable {𝕜 m r : Type*} [RCLike 𝕜] [Fintype m] [Fintype r] [DecidableEq r]

/-- Diagonal square-root matrices `diagonal √σ` and `diagonal (√σ)⁻¹` are mutual inverses for
strictly positive `σ`. -/
private theorem diagonal_sqrt_mul_inv_sqrt {σ : r → ℝ} (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜)) *
      diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜)) = 1 ∧
    diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜)) *
      diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜)) = 1 := by
  have hne : ∀ i, (Real.sqrt (σ i) : 𝕜) ≠ 0 := fun i ↦
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hσ i))
  constructor <;>
    · rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hne i]
      · simp [hij]

omit [DecidableEq r] in
/-- Quadratic form of `Bᴴ * B` equals the cast sum of squared entry norms of `B *ᵥ x`. -/
private theorem dotProduct_conjTranspose_mul_self_mulVec (B : Matrix m r 𝕜) (x : r → 𝕜) :
    star x ⬝ᵥ (Bᴴ * B) *ᵥ x = ((∑ i : m, ‖(B *ᵥ x) i‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul]
  push_cast
  rfl

/-- If `U₀ᴴ * U₀ = 1`, then `U₀.toEuclideanLin` preserves Euclidean norms. -/
private theorem norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one
    (U₀ : Matrix m r 𝕜) (hU₀ : U₀ᴴ * U₀ = 1) (x : EuclideanSpace 𝕜 r) :
    ‖U₀.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h := congrArg RCLike.re (dotProduct_conjTranspose_mul_self_mulVec U₀ x.ofLp)
  rw [RCLike.ofReal_re, hU₀, Matrix.one_mulVec] at h
  simp only [toLpLin_apply]
  rw [← h]
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]

omit [DecidableEq r] in
/-- If `B.mulVec` is injective, then `Bᴴ * B` is positive definite. -/
private theorem posDef_conjTranspose_mul_self_of_injective (B : Matrix m r 𝕜)
    (hinj : Function.Injective B.mulVec) : (Bᴴ * B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.posSemidef_conjTranspose_mul_self B).isHermitian, fun x hx ↦ ?_⟩
  rw [dotProduct_conjTranspose_mul_self_mulVec, RCLike.ofReal_pos]
  have hBx : B *ᵥ x ≠ 0 := fun h ↦ hx (hinj (h.trans (Matrix.mulVec_zero B).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hBx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- **Scaled pseudoinverse operator-norm bound** (Tong–Ma–Chi, Lemma 25, generalized over
`[RCLike 𝕜]`): for `U₀ : Matrix m r 𝕜` with `U₀ᴴ * U₀ = 1`, positive `σ : r → ℝ`,
`Ssqrt := diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))`,
`SinvSqrt := diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜))`, and `L₀ := U₀ * Ssqrt`,
if `l2OpNorm ((L - L₀) * SinvSqrt) < 1`, then `(Lᴴ * L).PosDef` and
`l2OpNorm (L * (Lᴴ * L)⁻¹ * Ssqrt) ≤ 1 / (1 - l2OpNorm ((L - L₀) * SinvSqrt))`. -/
theorem tong_ma_chi_inv_bound
    (U₀ : Matrix m r 𝕜) (σ : r → ℝ) (hU₀ : U₀ᴴ * U₀ = 1) (hσ : ∀ i, 0 < σ i)
    (L : Matrix m r 𝕜)
    (hpert :
      l2OpNorm ((L - U₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) *
        diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜))) < 1) :
    (Lᴴ * L).PosDef ∧
      l2OpNorm (L * (Lᴴ * L)⁻¹ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) ≤
        1 / (1 - l2OpNorm ((L - U₀ * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))) *
          diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜)))) := by
  set Ssqrt : Matrix r r 𝕜 := diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))
  set SinvSqrt : Matrix r r 𝕜 := diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜))
  set A : Matrix m r 𝕜 := L * SinvSqrt
  set E : Matrix m r 𝕜 := (L - U₀ * Ssqrt) * SinvSqrt
  set δ : ℝ := l2OpNorm E
  have h1mδ_pos : 0 < 1 - δ := by linarith
  obtain ⟨hS_mul_r, hS_mul_l⟩ := diagonal_sqrt_mul_inv_sqrt (𝕜 := 𝕜) hσ
  have hS_herm : Ssqrtᴴ = Ssqrt := by
    simp only [Ssqrt, diagonal_conjTranspose]; congr 1; funext i; simp
  have hA_eq : A = U₀ + E := by
    simp only [A, E, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hS_mul_r, Matrix.mul_one]
    abel
  have hL_eq : L = A * Ssqrt := by
    simp only [A, Matrix.mul_assoc]
    rw [hS_mul_l, Matrix.mul_one]
  have hA_lb : ∀ x : EuclideanSpace 𝕜 r, (1 - δ) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
    intro x
    have hAx : A.toEuclideanLin x = U₀.toEuclideanLin x + E.toEuclideanLin x := by
      rw [hA_eq, map_add, LinearMap.add_apply]
    have hU := norm_toEuclideanLin_of_conjTranspose_mul_self_eq_one U₀ hU₀ x
    have hE : ‖E.toEuclideanLin x‖ ≤ δ * ‖x‖ := (toEuclideanRectCLM E).le_opNorm x
    have htri := norm_sub_norm_le (U₀.toEuclideanLin x) (-E.toEuclideanLin x)
    rw [sub_neg_eq_add, norm_neg, ← hAx, hU] at htri
    linarith
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    let v : EuclideanSpace 𝕜 r := WithLp.toLp 2 (x - y)
    have hAv : A.toEuclideanLin v = 0 := by
      ext i; exact congrFun (by rw [Matrix.mulVec_sub, hxy, sub_self] : A *ᵥ (x - y) = 0) i
    have hlb := hA_lb v; rw [hAv, norm_zero] at hlb
    have hv := norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
    exact sub_eq_zero.mp (by ext i; exact congrFun (congrArg WithLp.ofLp hv) i)
  have hAA_pd : (Aᴴ * A).PosDef := posDef_conjTranspose_mul_self_of_injective A hA_inj
  have hL_inj : Function.Injective L.mulVec := by
    intro x y hxy
    have hxy' : A *ᵥ (Ssqrt *ᵥ x) = A *ᵥ (Ssqrt *ᵥ y) := by
      simpa only [← hL_eq, Matrix.mulVec_mulVec] using hxy
    have := congrArg (SinvSqrt *ᵥ ·) (hA_inj hxy')
    simpa only [Matrix.mulVec_mulVec, Ssqrt, SinvSqrt, hS_mul_l, Matrix.one_mulVec] using this
  refine ⟨posDef_conjTranspose_mul_self_of_injective L hL_inj, ?_⟩
  have hAA_mul_inv : (Aᴴ * A) * (Aᴴ * A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Aᴴ * A) ((Matrix.isUnit_iff_isUnit_det _).mp hAA_pd.isUnit)
  have hLL_inv : (Lᴴ * L)⁻¹ = SinvSqrt * (Aᴴ * A)⁻¹ * SinvSqrt := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (Lᴴ * L) * (SinvSqrt * (Aᴴ * A)⁻¹ * SinvSqrt)
          = Ssqrt * (Aᴴ * A) * (Ssqrt * SinvSqrt) * (Aᴴ * A)⁻¹ * SinvSqrt := by
        rw [hL_eq, conjTranspose_mul, hS_herm]; simp only [Matrix.mul_assoc]
      _ = Ssqrt * ((Aᴴ * A) * (Aᴴ * A)⁻¹) * SinvSqrt := by
        rw [hS_mul_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAA_mul_inv, Matrix.mul_one, hS_mul_r]
  have hM_eq : L * (Lᴴ * L)⁻¹ * Ssqrt = A * (Aᴴ * A)⁻¹ := by
    nth_rw 1 [hL_eq]
    rw [hLL_inv]
    calc
      A * Ssqrt * (SinvSqrt * (Aᴴ * A)⁻¹ * SinvSqrt) * Ssqrt
          = A * (Ssqrt * SinvSqrt) * (Aᴴ * A)⁻¹ * (SinvSqrt * Ssqrt) := by
        simp only [Matrix.mul_assoc]
      _ = A * (Aᴴ * A)⁻¹ := by rw [hS_mul_r, hS_mul_l, Matrix.mul_one, Matrix.mul_one]
  rw [hM_eq, l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one h1mδ_pos.le) fun y ↦ ?_
  set z : EuclideanSpace 𝕜 r := ((Aᴴ * A)⁻¹).toEuclideanLin y
  have hAz : (toEuclideanRectCLM (A * (Aᴴ * A)⁻¹)) y = A.toEuclideanLin z := by
    ext i
    change ((A * (Aᴴ * A)⁻¹) *ᵥ y.ofLp) i = (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ y.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  have hAAz : (Aᴴ * A).toEuclideanLin z = y := by
    ext i
    change ((Aᴴ * A) *ᵥ ((Aᴴ * A)⁻¹ *ᵥ y.ofLp)) i = y.ofLp i
    rw [Matrix.mulVec_mulVec, hAA_mul_inv, Matrix.one_mulVec]
  have hAz_sq : ‖A.toEuclideanLin z‖ ^ 2 ≤ ‖z‖ * ‖y‖ := by
    have hinner : ‖A.toEuclideanLin z‖ ^ 2 = RCLike.re ⟪z, y⟫_𝕜 := by
      rw [EuclideanSpace.norm_sq_eq, ← hAAz]
      have hdot := congrArg RCLike.re (dotProduct_conjTranspose_mul_self_mulVec A z.ofLp)
      rw [RCLike.ofReal_re] at hdot
      simp only [toLpLin_apply]
      rw [← hdot, PiLp.inner_apply]
      simp only [dotProduct, Pi.star_apply, RCLike.inner_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change RCLike.re (star (z.ofLp j) * ((Aᴴ * A) *ᵥ z.ofLp) j) =
        RCLike.re (((Aᴴ * A) *ᵥ z.ofLp) j * star (z.ofLp j))
      rw [mul_comm]
    rw [hinner]
    exact (RCLike.re_le_norm ⟪z, y⟫_𝕜).trans (norm_inner_le_norm z y)
  have hlb_z := hA_lb z
  rw [hAz]
  by_cases h0 : ‖A.toEuclideanLin z‖ = 0
  · rw [h0]; exact mul_nonneg (div_nonneg zero_le_one h1mδ_pos.le) (norm_nonneg y)
  · have hpos : 0 < ‖A.toEuclideanLin z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : (1 - δ) * ‖A.toEuclideanLin z‖ ^ 2 ≤ ‖A.toEuclideanLin z‖ * ‖y‖ := by
      calc
        (1 - δ) * ‖A.toEuclideanLin z‖ ^ 2 ≤ (1 - δ) * (‖z‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hAz_sq h1mδ_pos.le
        _ = ((1 - δ) * ‖z‖) * ‖y‖ := by ring
        _ ≤ ‖A.toEuclideanLin z‖ * ‖y‖ := mul_le_mul_of_nonneg_right hlb_z (norm_nonneg y)
    have hdiv : (1 - δ) * ‖A.toEuclideanLin z‖ ≤ ‖y‖ := by nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h1mδ_pos]; linarith

end ScaledInverseBound

/-! ### 5. General-Linear Balancing of Full-Rank Factorizations -/

section GeneralLinearBalancing

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype r]

/-- Every positive-definite matrix `S` admits a positive-definite square root `H` with
`H * H = S`. -/
private theorem exists_posDef_sq_eq {S : Matrix r r 𝕜} (hS : S.PosDef) :
    ∃ H : Matrix r r 𝕜, H.PosDef ∧ H * H = S := by
  classical
  obtain ⟨U, d, hd_pos, hS_eq⟩ := hS.exists_unitary_mul_diagonal_mul_conjTranspose
  set H : Matrix r r 𝕜 :=
    (U : Matrix r r 𝕜) * diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * (U : Matrix r r 𝕜)ᴴ
  have hU_l : (U : Matrix r r 𝕜)ᴴ * (U : Matrix r r 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hH_pd : H.PosDef :=
    (posDef_unitary_mul_diagonal_mul_conjTranspose_iff U (fun i ↦ Real.sqrt (d i))).mpr
      fun i ↦ Real.sqrt_pos.mpr (hd_pos i)
  have hH_sq : H * H = S := by
    rw [hS_eq]
    simp only [H, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix r r 𝕜)ᴴ (U : Matrix r r 𝕜), hU_l, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have hdiag : (fun i ↦ (Real.sqrt (d i) : 𝕜) * (Real.sqrt (d i) : 𝕜)) =
        (fun i ↦ (d i : 𝕜)) := by
      funext i; rw [← map_mul, Real.mul_self_sqrt (hd_pos i).le]
    rw [hdiag]
  exact ⟨H, hH_pd, hH_sq⟩

omit [Fintype m] [Fintype n] in
/-- Full column rank `L.rank = Fintype.card r` implies `L.mulVec` is injective. -/
private theorem mulVec_injective_of_rank_eq {m' : Type*} (L : Matrix m' r 𝕜)
    (hrank : L.rank = Fintype.card r) : Function.Injective L.mulVec := by
  have hlin_inj : Function.Injective L.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    have hnull := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    have hdom : Module.finrank 𝕜 (r → 𝕜) = Fintype.card r := Module.finrank_fintype_fun_eq_card 𝕜
    have hker0 : Module.finrank 𝕜 (LinearMap.ker L.mulVecLin) = 0 := by
      have : L.rank = Module.finrank 𝕜 (LinearMap.range L.mulVecLin) := rfl; omega
    exact Submodule.finrank_eq_zero.mp hker0
  exact hlin_inj

/-- **General-linear balanced SVD factorization**: for any factor pair `L : Matrix m r 𝕜`,
`R : Matrix n r 𝕜` whose product `L * Rᴴ` has full inner rank `Fintype.card r`, there exists
`Q : Matrix.GeneralLinearGroup r 𝕜` together with orthonormal-column bases `U, V` and strictly
positive singular values `σ : r → ℝ` such that `L' := L * Q` and `R' := R * (Q⁻¹)ᴴ` satisfy
`L' * R'ᴴ = L * Rᴴ`, `L'ᴴ * L' = R'ᴴ * R'`, `L' = U * Ssqrt`, and `R' = V * Ssqrt`. -/
theorem exists_gl_balanced_svd_factorization [DecidableEq r]
    (L : Matrix m r 𝕜) (R : Matrix n r 𝕜) (hrank : (L * Rᴴ).rank = Fintype.card r) :
    ∃ (Q : Matrix.GeneralLinearGroup r 𝕜) (U : Matrix m r 𝕜) (V : Matrix n r 𝕜) (σ : r → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 < σ i) ∧
      L * (Q : Matrix r r 𝕜) = U * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜)) ∧
      R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ =
        V * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜)) ∧
      (L * (Q : Matrix r r 𝕜)) *
        (R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ)ᴴ = L * Rᴴ ∧
      (L * (Q : Matrix r r 𝕜))ᴴ * (L * (Q : Matrix r r 𝕜)) =
        (R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ)ᴴ *
          (R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ) := by
  classical
  have hL_rank : L.rank = Fintype.card r := by
    have h1 := Matrix.rank_mul_le_left L Rᴴ
    have h2 : L.rank ≤ Fintype.card r :=
      (LinearMap.finrank_range_le L.mulVecLin).trans_eq (Module.finrank_fintype_fun_eq_card 𝕜)
    omega
  have hR_rank : R.rank = Fintype.card r := by
    have h1 := (Matrix.rank_mul_le_right L Rᴴ).trans_eq (Matrix.rank_conjTranspose R)
    have h2 : R.rank ≤ Fintype.card r :=
      (LinearMap.finrank_range_le R.mulVecLin).trans_eq (Module.finrank_fintype_fun_eq_card 𝕜)
    omega
  have hL_inj := mulVec_injective_of_rank_eq L hL_rank
  have hR_inj := mulVec_injective_of_rank_eq R hR_rank
  have hA_pd : (Lᴴ * L).PosDef := posDef_conjTranspose_mul_self_of_injective L hL_inj
  obtain ⟨H, hH_pd, hH_sq⟩ := exists_posDef_sq_eq hA_pd
  have hH_herm : Hᴴ = H := hH_pd.isHermitian.eq
  have hH_inv_l : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit)
  have hH_inv_r : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit)
  have hM_pd : (H * (Rᴴ * R) * H).PosDef := by
    have hM_eq : H * (Rᴴ * R) * H = (R * H)ᴴ * (R * H) := by
      rw [conjTranspose_mul, hH_herm]; simp only [Matrix.mul_assoc]
    rw [hM_eq]
    refine posDef_conjTranspose_mul_self_of_injective (R * H) fun x y hxy ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    have := congrArg (H⁻¹ *ᵥ ·) (hR_inj hxy)
    simpa only [Matrix.mulVec_mulVec, hH_inv_l, Matrix.one_mulVec] using this
  obtain ⟨C, hC_pd, hC_sq⟩ := exists_posDef_sq_eq hM_pd
  obtain ⟨D, hD_pd, hD_sq⟩ := exists_posDef_sq_eq hC_pd
  obtain ⟨W, σ, hσ_pos, hC_spec⟩ := hC_pd.exists_unitary_mul_diagonal_mul_conjTranspose
  have hD_herm : Dᴴ = D := hD_pd.isHermitian.eq
  have hD_inv_l : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD_pd.isUnit)
  have hD_inv_r : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_pd.isUnit)
  have hH_inv_herm : (H⁻¹)ᴴ = H⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hH_herm]
  have hD_inv_herm : (D⁻¹)ᴴ = D⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hD_herm]
  have hW_l : (W : Matrix r r 𝕜)ᴴ * (W : Matrix r r 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp W.property
  have hW_r : (W : Matrix r r 𝕜) * (W : Matrix r r 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.property
  set Qmat : Matrix r r 𝕜 := H⁻¹ * D * (W : Matrix r r 𝕜)
  set Qinv : Matrix r r 𝕜 := (W : Matrix r r 𝕜)ᴴ * D⁻¹ * H
  have hQ_mul : Qmat * Qinv = 1 := by
    calc
      Qmat * Qinv = H⁻¹ * D * ((W : Matrix r r 𝕜) * (W : Matrix r r 𝕜)ᴴ) * D⁻¹ * H := by
        simp only [Qmat, Qinv, Matrix.mul_assoc]
      _ = H⁻¹ * (D * D⁻¹) * H := by rw [hW_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_inv_r, Matrix.mul_one, hH_inv_l]
  have hQ_mul' : Qinv * Qmat = 1 := by
    calc
      Qinv * Qmat = (W : Matrix r r 𝕜)ᴴ * D⁻¹ * (H * H⁻¹) * D * (W : Matrix r r 𝕜) := by
        simp only [Qmat, Qinv, Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * (D⁻¹ * D) * (W : Matrix r r 𝕜) := by
        rw [hH_inv_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_inv_l, Matrix.mul_one, hW_l]
  let Q : Matrix.GeneralLinearGroup r 𝕜 := ⟨Qmat, Qinv, hQ_mul, hQ_mul'⟩
  have hQinv_conj : Qinvᴴ = H * D⁻¹ * (W : Matrix r r 𝕜) := by
    simp only [Qinv, conjTranspose_mul, hH_herm, hD_inv_herm, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  set SinvSqrt : Matrix r r 𝕜 := diagonal (fun i ↦ ((Real.sqrt (σ i))⁻¹ : 𝕜))
  obtain ⟨_, hS_mul_l⟩ := diagonal_sqrt_mul_inv_sqrt (𝕜 := 𝕜) hσ_pos
  have hSis_herm : SinvSqrtᴴ = SinvSqrt := by
    simp only [SinvSqrt, diagonal_conjTranspose]; congr 1; funext i; simp
  have hL'_gram : (L * Qmat)ᴴ * (L * Qmat) = diagonal (fun i ↦ (σ i : 𝕜)) := by
    calc
      (L * Qmat)ᴴ * (L * Qmat) = Qmatᴴ * (Lᴴ * L) * Qmat := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * D * (H⁻¹ * H) * (H * H⁻¹) * D * (W : Matrix r r 𝕜) := by
        rw [← hH_sq]; simp only [Qmat, conjTranspose_mul, hD_herm, hH_inv_herm, Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * (D * D) * (W : Matrix r r 𝕜) := by
        rw [hH_inv_l, hH_inv_r, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * C * (W : Matrix r r 𝕜) := by rw [hD_sq]
      _ = ((W : Matrix r r 𝕜)ᴴ * (W : Matrix r r 𝕜)) * diagonal (fun i ↦ (σ i : 𝕜)) *
            ((W : Matrix r r 𝕜)ᴴ * (W : Matrix r r 𝕜)) := by
        rw [hC_spec]; simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (σ i : 𝕜)) := by rw [hW_l, Matrix.one_mul, Matrix.mul_one]
  have hR'_gram : (R * Qinvᴴ)ᴴ * (R * Qinvᴴ) = diagonal (fun i ↦ (σ i : 𝕜)) := by
    calc
      (R * Qinvᴴ)ᴴ * (R * Qinvᴴ) = Qinv * (Rᴴ * R) * Qinvᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * D⁻¹ * (H * (Rᴴ * R) * H) * D⁻¹ * (W : Matrix r r 𝕜) := by
        rw [hQinv_conj]; simp only [Qinv, Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * D⁻¹ * (C * C) * D⁻¹ * (W : Matrix r r 𝕜) := by
        rw [← hC_sq]
      _ = (W : Matrix r r 𝕜)ᴴ * (D⁻¹ * D) * (D * D) * (D * D⁻¹) * (W : Matrix r r 𝕜) := by
        rw [← hD_sq]; simp only [Matrix.mul_assoc]
      _ = (W : Matrix r r 𝕜)ᴴ * C * (W : Matrix r r 𝕜) := by
        rw [hD_inv_l, hD_inv_r, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc, hD_sq]
      _ = ((W : Matrix r r 𝕜)ᴴ * (W : Matrix r r 𝕜)) * diagonal (fun i ↦ (σ i : 𝕜)) *
            ((W : Matrix r r 𝕜)ᴴ * (W : Matrix r r 𝕜)) := by
        rw [hC_spec]; simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (σ i : 𝕜)) := by rw [hW_l, Matrix.one_mul, Matrix.mul_one]
  have hdiag_scale : SinvSqrt * diagonal (fun i ↦ (σ i : 𝕜)) * SinvSqrt = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsq : (Real.sqrt (σ i) : 𝕜) * (Real.sqrt (σ i) : 𝕜) = (σ i : 𝕜) := by
        rw [← map_mul, Real.mul_self_sqrt (hσ_pos i).le]
      have hne : (Real.sqrt (σ i) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hσ_pos i))
      simp only [diagonal_apply_eq, one_apply_eq]; rw [← hsq]; field_simp [hne]
    · simp [hij]
  refine ⟨Q, L * Qmat * SinvSqrt, R * Qinvᴴ * SinvSqrt, σ, ?_, ?_, hσ_pos, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, hSis_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (L * Qmat)ᴴ,
      hL'_gram, ← Matrix.mul_assoc, hdiag_scale]
  · rw [conjTranspose_mul, hSis_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (R * Qinvᴴ)ᴴ,
      hR'_gram, ← Matrix.mul_assoc, hdiag_scale]
  · change L * Qmat = L * Qmat * SinvSqrt * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))
    rw [Matrix.mul_assoc, hS_mul_l, Matrix.mul_one]
  · change R * Qinvᴴ = R * Qinvᴴ * SinvSqrt * diagonal (fun i ↦ (Real.sqrt (σ i) : 𝕜))
    rw [Matrix.mul_assoc, hS_mul_l, Matrix.mul_one]
  · change (L * Qmat) * (R * Qinvᴴ)ᴴ = L * Rᴴ
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qmat Qinv, hQ_mul, Matrix.one_mul]
  · change (L * Qmat)ᴴ * (L * Qmat) = (R * Qinvᴴ)ᴴ * (R * Qinvᴴ)
    rw [hL'_gram, hR'_gram]

/-- **General-linear balancing of a full-rank factor pair**: any factor pair `(L, R)` with
`(L * Rᴴ).rank = Fintype.card r` admits `Q : Matrix.GeneralLinearGroup r 𝕜` preserving `L * Rᴴ`
and balancing the column Gram matrices `(L * Q)ᴴ * (L * Q) = (R * (Q⁻¹)ᴴ)ᴴ * (R * (Q⁻¹)ᴴ)`. -/
theorem exists_gl_balanced_factorization [DecidableEq r]
    (L : Matrix m r 𝕜) (R : Matrix n r 𝕜) (hrank : (L * Rᴴ).rank = Fintype.card r) :
    ∃ Q : Matrix.GeneralLinearGroup r 𝕜,
      (L * (Q : Matrix r r 𝕜)) *
        (R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ)ᴴ = L * Rᴴ ∧
      (L * (Q : Matrix r r 𝕜))ᴴ * (L * (Q : Matrix r r 𝕜)) =
        (R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ)ᴴ *
          (R * ((Q⁻¹ : Matrix.GeneralLinearGroup r 𝕜) : Matrix r r 𝕜)ᴴ) := by
  obtain ⟨Q, _, _, _, _, _, _, _, _, hprod, hbal⟩ :=
    exists_gl_balanced_svd_factorization L R hrank
  exact ⟨Q, hprod, hbal⟩

end GeneralLinearBalancing

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for `Matrix.frobenius_gram_sub_sq_le_of_balanced`,
`Matrix.balanced_asymmetric_procrustes_sq_le`, and `Matrix.tong_ma_chi_inv_bound`: distinct balanced
real factors with strictly positive product error and operator perturbation `< 1`. -/
theorem balanced_asymmetric_procrustes_witness_fin_two :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![1, 4]
    let Ssqrt : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i ↦ Real.sqrt (σ i))
    let SinvSqrt : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := U₀ * Ssqrt
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := V₀ * Ssqrt
    let L : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![(3 / 2 : ℝ), 2])
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![(3 / 2 : ℝ), 2])
    U₀ᴴ * U₀ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ (∀ i, 0 < σ i) ∧
      Lᴴ * L = Rᴴ * R ∧ L * Rᴴ ≠ L₀ * R₀ᴴ ∧
      l2OpNorm ((L - L₀) * SinvSqrt) < 1 := by
  intro U₀ V₀ σ Ssqrt SinvSqrt L₀ R₀ L R
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS : Ssqrt = diagonal (![(1 : ℝ), 2]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ssqrt, σ, hsqrt4]
  have hSis : SinvSqrt = diagonal (![(1 : ℝ), (2 : ℝ)⁻¹]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SinvSqrt, σ, hsqrt4]
  have hne : L * Rᴴ ≠ L₀ * R₀ᴴ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [L, R, L₀, R₀, U₀, V₀, Matrix.one_mul, hS, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_apply_eq, star_trivial] at h00
    norm_num at h00
  have hpert : l2OpNorm ((L - L₀) * SinvSqrt) < 1 := by
    have hdiff : (L - L₀) * SinvSqrt = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 / 2 : ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, L₀, U₀, hS, hSis, Matrix.single]; norm_num
    rw [hdiff, l2OpNorm_single]; norm_num
  exact ⟨by simp [U₀], by simp [V₀], fun i ↦ by fin_cases i <;> norm_num [σ], rfl, hne, hpert⟩

/-- Counterexample showing that the balancing assumption `Lᴴ * L = Rᴴ * R` cannot be omitted from
`Matrix.frobenius_gram_sub_sq_le_of_balanced`: `L = 2 • 1`, `R = (1/2) • 1` reproduce `L₀ * R₀ᴴ = 1`
with zero product error while `matrixFrobNorm (L * Lᴴ - L₀ * L₀ᴴ) ^ 2 > 0`. -/
theorem unbalanced_gram_sub_counterexample_fin_two :
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    L₀ᴴ * L₀ = R₀ᴴ * R₀ ∧ Lᴴ * L ≠ Rᴴ * R ∧ L * Rᴴ = L₀ * R₀ᴴ ∧
      2 * matrixFrobNorm (L * Rᴴ - L₀ * R₀ᴴ) ^ 2 <
        matrixFrobNorm (L * Lᴴ - L₀ * L₀ᴴ) ^ 2 + matrixFrobNorm (R * Rᴴ - R₀ * R₀ᴴ) ^ 2 := by
  intro L₀ R₀ L R
  have hprod : L * Rᴴ = L₀ * R₀ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, R, L₀, R₀]
  have hunbal : Lᴴ * L ≠ Rᴴ * R := by
    intro h; have h00 := congrFun (congrFun h 0) 0; simp [L, R] at h00; norm_num at h00
  have hpos : 0 < matrixFrobNorm (L * Lᴴ - L₀ * L₀ᴴ) ^ 2 := by
    rw [matrixFrobNorm_sq]
    have h00 : ‖(L * Lᴴ - L₀ * L₀ᴴ) 0 0‖ ^ 2 = 9 := by simp [L, L₀]; norm_num
    have hle₁ : ‖(L * Lᴴ - L₀ * L₀ᴴ) 0 0‖ ^ 2 ≤
        ∑ j : Fin 2, ‖(L * Lᴴ - L₀ * L₀ᴴ) 0 j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(L * Lᴴ - L₀ * L₀ᴴ) 0 j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    have hle₂ : (∑ j : Fin 2, ‖(L * Lᴴ - L₀ * L₀ᴴ) 0 j‖ ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ‖(L * Lᴴ - L₀ * L₀ᴴ) i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖(L * Lᴴ - L₀ * L₀ᴴ) i j‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    linarith
  refine ⟨by simp [L₀, R₀], hunbal, hprod, ?_⟩
  rw [hprod, sub_self, matrixFrobNorm_zero]
  nlinarith [sq_nonneg (matrixFrobNorm (R * Rᴴ - R₀ * R₀ᴴ))]

/-- Counterexample showing that `Lᴴ * L = Rᴴ * R` cannot be omitted from
`Matrix.balanced_asymmetric_procrustes_sq_le` or
`Matrix.exists_unitary_balanced_asymmetric_procrustes_sq_le`: even with `L * Rᴴ = L₀ * R₀ᴴ`, every
unitary `O : unitaryGroup (Fin 2) ℝ` has strictly positive weighted Procrustes error. -/
theorem unbalanced_asymmetric_procrustes_counterexample_fin_two :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![1, 1]
    let Ssqrt : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i ↦ Real.sqrt (σ i))
    let L : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    U₀ᴴ * U₀ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧ Lᴴ * L ≠ Rᴴ * R ∧
      ∀ O : unitaryGroup (Fin 2) ℝ,
        (Real.sqrt 2 + 1) *
          matrixFrobNorm (L * Rᴴ - (U₀ * Ssqrt) * (V₀ * Ssqrt)ᴴ) ^ 2 <
        matrixFrobNorm ((L * (O : Matrix (Fin 2) (Fin 2) ℝ) - U₀ * Ssqrt) * Ssqrt) ^ 2 +
          matrixFrobNorm ((R * (O : Matrix (Fin 2) (Fin 2) ℝ) - V₀ * Ssqrt) * Ssqrt) ^ 2 := by
  intro U₀ V₀ σ Ssqrt L R
  have hS : Ssqrt = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ssqrt, σ]
  have hprod : L * Rᴴ = (U₀ * Ssqrt) * (V₀ * Ssqrt)ᴴ := by
    rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [L, R, U₀, V₀]
  have hunbal : Lᴴ * L ≠ Rᴴ * R := by
    intro h; have h00 := congrFun (congrFun h 0) 0; simp [L, R] at h00; norm_num at h00
  refine ⟨by simp [U₀], by simp [V₀], fun i ↦ by fin_cases i <;> norm_num [σ], hunbal, ?_⟩
  intro O
  rw [hprod, sub_self, matrixFrobNorm_zero, zero_pow two_ne_zero, mul_zero]
  simp only [hS, Matrix.mul_one]
  have hne : L * (O : Matrix (Fin 2) (Fin 2) ℝ) - U₀ ≠ 0 := by
    intro h
    have hLO : (2 : ℝ) • (O : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      have : L * (O : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • (O : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [L]
      rw [← this]; simpa [U₀] using sub_eq_zero.mp h
    have hnorm := congrArg matrixFrobNorm hLO
    rw [matrixFrobNorm_smul] at hnorm
    have hO_norm : matrixFrobNorm (O : Matrix (Fin 2) (Fin 2) ℝ) =
        matrixFrobNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa using matrixFrobNorm_mul_unitary (1 : Matrix (Fin 2) (Fin 2) ℝ) O
    rw [hO_norm] at hnorm
    have h1_pos : 0 < matrixFrobNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      lt_of_le_of_ne (matrixFrobNorm_nonneg _)
        (Ne.symm (mt matrixFrobNorm_eq_zero_iff.mp one_ne_zero))
    norm_num at hnorm
  have hpos : 0 < matrixFrobNorm (L * (O : Matrix (Fin 2) (Fin 2) ℝ) - U₀) ^ 2 :=
    sq_pos_of_pos (lt_of_le_of_ne (matrixFrobNorm_nonneg _)
      (Ne.symm (mt matrixFrobNorm_eq_zero_iff.mp hne)))
  nlinarith [sq_nonneg (matrixFrobNorm (R * (O : Matrix (Fin 2) (Fin 2) ℝ) - V₀))]

/-- Exact-equality sharpness witness for `Matrix.tong_ma_chi_inv_bound`: for `U₀ = 1`,
`σ = ![1, 1]`, and `L = (1/2) • 1`, the perturbation norm is `1/2 < 1` and
`l2OpNorm (L * (Lᴴ * L)⁻¹ * Ssqrt) = 2 = 1 / (1 - 1/2)`. -/
theorem tong_ma_chi_inv_bound_sharp_witness_fin_two :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![1, 1]
    let Ssqrt : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i ↦ Real.sqrt (σ i))
    let SinvSqrt : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
    let L : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    U₀ᴴ * U₀ = 1 ∧ (∀ i, 0 < σ i) ∧
      l2OpNorm ((L - U₀ * Ssqrt) * SinvSqrt) = 1 / 2 ∧
      l2OpNorm (L * (Lᴴ * L)⁻¹ * Ssqrt) = 1 / (1 - l2OpNorm ((L - U₀ * Ssqrt) * SinvSqrt)) := by
  intro U₀ σ Ssqrt SinvSqrt L
  have hS : Ssqrt = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ssqrt, σ]
  have hSis : SinvSqrt = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [SinvSqrt, σ]
  have hpert : l2OpNorm ((L - U₀ * Ssqrt) * SinvSqrt) = 1 / 2 := by
    have hdiff : (L - U₀ * Ssqrt) * SinvSqrt = (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hS, hSis]; ext i j; fin_cases i <;> fin_cases j <;> simp [L, U₀] <;> norm_num
    rw [hdiff, l2OpNorm_smul, l2OpNorm_one]; norm_num
  have hinv : (Lᴴ * L)⁻¹ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [L] <;> norm_num
  have hbound : l2OpNorm (L * (Lᴴ * L)⁻¹ * Ssqrt) = 2 := by
    have hprod : L * (Lᴴ * L)⁻¹ * Ssqrt = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hinv, hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [L] <;> norm_num
    rw [hprod, l2OpNorm_smul, l2OpNorm_one]; norm_num
  refine ⟨by simp [U₀], fun i ↦ by fin_cases i <;> norm_num [σ], hpert, ?_⟩
  rw [hpert, hbound]; norm_num

end Witnesses

end PaperLib.Matrix
