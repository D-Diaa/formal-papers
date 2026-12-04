module

public import PaperLib.Analysis.Matrix.RectangularSVD
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.PseudoinverseProjectors
import PaperLib.LinearAlgebra.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Covariance Square-Root and Orthogonal Completion Factorization

This module develops the covariance square-root factorizations and Moore–Penrose orthogonal
completions of an arbitrary rectangular matrix `G : Matrix n m 𝕜` over an `[RCLike 𝕜]` scalar
field, connecting `CFC.sqrt (G * Gᴴ)`, `Matrix.hermitianPseudoInverse`, `Matrix.pinv`, and
`Matrix.UnitarySVD`:

1. **Left and right covariance square-root factors and null projectors**:
   - `Matrix.covSqrtLeftFactor G := (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse * G`,
   - `Matrix.covSqrtLeftNullProj G := 1 - CFC.sqrt (G * Gᴴ) * (CFC.sqrt (G * Gᴴ))⁺`,
   - `Matrix.covSqrtRightFactor G := Gᴴ * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse`,
   - `Matrix.covSqrtRightNullProj G := 1 - Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G`.
2. **Core algebraic identities and pseudoinverse bridges**:
   - Left factorization and orthogonal completion:
     `CFC.sqrt (G * Gᴴ) * covSqrtLeftFactor G = G`,
     `CFC.sqrt (G * Gᴴ) * covSqrtLeftNullProj G = 0`, and
     `covSqrtLeftFactor G * (covSqrtLeftFactor G)ᴴ +`
     `covSqrtLeftNullProj G * (covSqrtLeftNullProj G)ᴴ = 1`.
   - Right factorization and orthogonal completion:
     `G * covSqrtRightFactor G = CFC.sqrt (G * Gᴴ)`,
     `G * covSqrtRightNullProj G = 0`, and
     `covSqrtRightFactor G * (covSqrtRightFactor G)ᴴ +`
     `covSqrtRightNullProj G * (covSqrtRightNullProj G)ᴴ = 1`.
   - Real-matrix transpose specializations (`𝕜 = ℝ`, replacing `ᴴ` with `ᵀ`) and explicit
     identification with `Matrix.pinv`.
3. **Measurability and entrywise bounds**: Borel measurability (`@[fun_prop]`) of all four
   constructions and entrywise operator-unit bounds `‖... i j‖ ≤ 1` deduced from the diagonal of
   the orthogonal completion identity.
4. **Explicit unitary SVD formulas**: exact `Matrix.UnitarySVD` diagonalizations of
   `CFC.sqrt (G * Gᴴ)` and all four factorization/projection matrices.
5. **Rank-deficient real witnesses**: explicit `2 × 3` and `3 × 2` rank-`1` real matrix witnesses
   with non-vanishing null projectors.

## Main declarations

- `Matrix.covSqrtLeftFactor`, `Matrix.covSqrtLeftFactor_def`,
  `Matrix.covSqrtLeftNullProj`, `Matrix.covSqrtLeftNullProj_def`,
  `Matrix.covSqrtRightFactor`, `Matrix.covSqrtRightFactor_def`,
  `Matrix.covSqrtRightNullProj`, `Matrix.covSqrtRightNullProj_def`.
- `Matrix.cfc_sqrt_mul_covSqrtLeftFactor`, `Matrix.cfc_sqrt_mul_covSqrtLeftNullProj`,
  `Matrix.covSqrtLeftFactor_mul_conjTranspose_add`,
  `Matrix.mul_covSqrtRightFactor`, `Matrix.mul_covSqrtRightNullProj`,
  `Matrix.covSqrtRightFactor_mul_conjTranspose_add`.
- `Matrix.cfc_sqrt_mul_transpose_covSqrtLeftFactor`,
  `Matrix.cfc_sqrt_mul_transpose_covSqrtLeftNullProj`,
  `Matrix.covSqrtLeftFactor_mul_transpose_add`,
  `Matrix.mul_covSqrtRightFactor_transpose`,
  `Matrix.covSqrtRightFactor_mul_transpose_add`.
- `Matrix.measurable_covSqrtLeftFactor`, `Matrix.measurable_covSqrtLeftNullProj`,
  `Matrix.measurable_covSqrtRightFactor`, `Matrix.measurable_covSqrtRightNullProj`.
- `Matrix.norm_covSqrtLeftFactor_entry_le_one`, `Matrix.norm_covSqrtLeftNullProj_entry_le_one`,
  `Matrix.norm_covSqrtRightFactor_entry_le_one`, `Matrix.norm_covSqrtRightNullProj_entry_le_one`.
- `Matrix.UnitarySVD.IsUnitarySVD.cfc_sqrt_mul_conjTranspose_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.covSqrtLeftFactor_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.covSqrtLeftNullProj_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.covSqrtRightFactor_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.covSqrtRightNullProj_eq`.
- `Matrix.covSqrt_real_two_three_rank_one_witness`,
  `Matrix.covSqrt_real_three_two_rank_one_witness`.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Definitions and Basic API -/

section Definitions

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq n]

/-- Left covariance square-root factor `(CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse * G` of a
rectangular matrix `G : Matrix n m 𝕜`, satisfying `CFC.sqrt (G * Gᴴ) * covSqrtLeftFactor G = G`. -/
def covSqrtLeftFactor (G : Matrix n m 𝕜) : Matrix n m 𝕜 :=
  (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse * G

/-- Definitional expansion of `Matrix.covSqrtLeftFactor`. -/
theorem covSqrtLeftFactor_def (G : Matrix n m 𝕜) :
    covSqrtLeftFactor G = (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse * G := by
  rw [covSqrtLeftFactor]

/-- Left covariance square-root factor of the zero matrix. -/
@[simp]
theorem covSqrtLeftFactor_zero : covSqrtLeftFactor (0 : Matrix n m 𝕜) = 0 := by
  simp [covSqrtLeftFactor_def]

/-- Left nullspace orthogonal projector `1 - CFC.sqrt (G * Gᴴ) * (CFC.sqrt (G * Gᴴ))⁺`
completing `covSqrtLeftFactor G` to an orthogonal factorization of the identity. -/
def covSqrtLeftNullProj (G : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  1 - CFC.sqrt (G * Gᴴ) * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse

/-- Definitional expansion of `Matrix.covSqrtLeftNullProj`. -/
theorem covSqrtLeftNullProj_def (G : Matrix n m 𝕜) :
    covSqrtLeftNullProj G =
      1 - CFC.sqrt (G * Gᴴ) * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse := by
  rw [covSqrtLeftNullProj]

/-- Left nullspace projector of the zero matrix is the identity. -/
@[simp]
theorem covSqrtLeftNullProj_zero : covSqrtLeftNullProj (0 : Matrix n m 𝕜) = 1 := by
  simp [covSqrtLeftNullProj_def]

/-- Right covariance square-root factor `Gᴴ * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse` of a
rectangular matrix `G : Matrix n m 𝕜`, satisfying `G * covSqrtRightFactor G = CFC.sqrt (G * Gᴴ)`. -/
def covSqrtRightFactor (G : Matrix n m 𝕜) : Matrix m n 𝕜 :=
  Gᴴ * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse

/-- Definitional expansion of `Matrix.covSqrtRightFactor`. -/
theorem covSqrtRightFactor_def (G : Matrix n m 𝕜) :
    covSqrtRightFactor G = Gᴴ * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse := by
  rw [covSqrtRightFactor]

/-- Right covariance square-root factor of the zero matrix. -/
@[simp]
theorem covSqrtRightFactor_zero : covSqrtRightFactor (0 : Matrix n m 𝕜) = 0 := by
  simp [covSqrtRightFactor_def]

/-- Right nullspace orthogonal projector `1 - Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G`
completing `covSqrtRightFactor G` to an orthogonal factorization of the identity. -/
def covSqrtRightNullProj [DecidableEq m] (G : Matrix n m 𝕜) : Matrix m m 𝕜 :=
  1 - Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G

/-- Definitional expansion of `Matrix.covSqrtRightNullProj`. -/
theorem covSqrtRightNullProj_def [DecidableEq m] (G : Matrix n m 𝕜) :
    covSqrtRightNullProj G = 1 - Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G := by
  rw [covSqrtRightNullProj]

/-- Right nullspace projector of the zero matrix is the identity. -/
@[simp]
theorem covSqrtRightNullProj_zero [DecidableEq m] :
    covSqrtRightNullProj (0 : Matrix n m 𝕜) = 1 := by
  simp [covSqrtRightNullProj_def]

/-- Conjugate-transposing `covSqrtLeftFactor G` yields `covSqrtRightFactor G`. -/
@[simp]
theorem conjTranspose_covSqrtLeftFactor (G : Matrix n m 𝕜) :
    (covSqrtLeftFactor G)ᴴ = covSqrtRightFactor G := by
  rw [covSqrtLeftFactor_def, covSqrtRightFactor_def, Matrix.conjTranspose_mul,
    (isHermitian_hermitianPseudoInverse _).eq]

/-- Conjugate-transposing `covSqrtRightFactor G` yields `covSqrtLeftFactor G`. -/
@[simp]
theorem conjTranspose_covSqrtRightFactor (G : Matrix n m 𝕜) :
    (covSqrtRightFactor G)ᴴ = covSqrtLeftFactor G := by
  rw [← conjTranspose_covSqrtLeftFactor, Matrix.conjTranspose_conjTranspose]

end Definitions

section RealDefs

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Real-matrix transpose formula for `Matrix.covSqrtLeftFactor`. -/
theorem covSqrtLeftFactor_eq_transpose (G : Matrix n m ℝ) :
    covSqrtLeftFactor G = (CFC.sqrt (G * Gᵀ)).hermitianPseudoInverse * G := by
  simp only [covSqrtLeftFactor_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Real-matrix transpose formula for `Matrix.covSqrtLeftNullProj`. -/
theorem covSqrtLeftNullProj_eq_transpose (G : Matrix n m ℝ) :
    covSqrtLeftNullProj G =
      1 - CFC.sqrt (G * Gᵀ) * (CFC.sqrt (G * Gᵀ)).hermitianPseudoInverse := by
  simp only [covSqrtLeftNullProj_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Real-matrix transpose formula for `Matrix.covSqrtRightFactor`. -/
theorem covSqrtRightFactor_eq_transpose (G : Matrix n m ℝ) :
    covSqrtRightFactor G = Gᵀ * (CFC.sqrt (G * Gᵀ)).hermitianPseudoInverse := by
  simp only [covSqrtRightFactor_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Real-matrix transpose formula for `Matrix.covSqrtRightNullProj`. -/
theorem covSqrtRightNullProj_eq_transpose [DecidableEq m] (G : Matrix n m ℝ) :
    covSqrtRightNullProj G = 1 - Gᵀ * (G * Gᵀ).hermitianPseudoInverse * G := by
  simp only [covSqrtRightNullProj_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Transposing `covSqrtLeftFactor G` for a real matrix `G` yields `covSqrtRightFactor G`. -/
@[simp]
theorem transpose_covSqrtLeftFactor (G : Matrix n m ℝ) :
    (covSqrtLeftFactor G)ᵀ = covSqrtRightFactor G := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_covSqrtLeftFactor G

/-- Transposing `covSqrtRightFactor G` for a real matrix `G` yields `covSqrtLeftFactor G`. -/
@[simp]
theorem transpose_covSqrtRightFactor (G : Matrix n m ℝ) :
    (covSqrtRightFactor G)ᵀ = covSqrtLeftFactor G := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_covSqrtRightFactor G

end RealDefs

/-! ### 2. Core Algebraic Identities and Pseudoinverse Bridges -/

section CoreIdentities

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq n]

/-- For any positive-semidefinite matrix `V`, squaring the Hermitian pseudoinverse of `CFC.sqrt V`
recovers the Hermitian pseudoinverse of `V`. -/
theorem hermitianPseudoInverse_cfc_sqrt_mul_self {V : Matrix n n 𝕜} (hV : V.PosSemidef) :
    (CFC.sqrt V).hermitianPseudoInverse * (CFC.sqrt V).hermitianPseudoInverse =
      V.hermitianPseudoInverse := by
  set B := CFC.sqrt V
  set Bpinv := B.hermitianPseudoInverse
  have hB_herm : B.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian
  have hBB : B * B = V := CFC.sqrt_mul_sqrt_self V hV.nonneg
  have hcomm : B * Bpinv = Bpinv * B := (commute_hermitianPseudoInverse B).eq
  have h1 : B * Bpinv * B = B := mul_hermitianPseudoInverse_mul hB_herm
  have h2 : Bpinv * B * Bpinv = Bpinv := hermitianPseudoInverse_mul_self_mul B
  have h3 : (B * Bpinv).IsHermitian := isHermitian_mul_hermitianPseudoInverse B
  have hVD : V * (Bpinv * Bpinv) = B * Bpinv := by
    calc V * (Bpinv * Bpinv) = (B * B) * (Bpinv * Bpinv) := by rw [hBB]
      _ = B * (B * Bpinv) * Bpinv := by simp only [Matrix.mul_assoc]
      _ = B * (Bpinv * B) * Bpinv := by rw [hcomm]
      _ = (B * Bpinv * B) * Bpinv := by simp only [Matrix.mul_assoc]
      _ = B * Bpinv := by rw [h1]
  have hDV : (Bpinv * Bpinv) * V = B * Bpinv := by
    calc (Bpinv * Bpinv) * V = Bpinv * (Bpinv * (B * B)) := by rw [hBB, Matrix.mul_assoc]
      _ = Bpinv * ((Bpinv * B) * B) := by rw [Matrix.mul_assoc Bpinv B B]
      _ = Bpinv * ((B * Bpinv) * B) := by rw [hcomm]
      _ = (Bpinv * B * Bpinv) * B := by simp only [Matrix.mul_assoc]
      _ = Bpinv * B := by rw [h2]
      _ = B * Bpinv := hcomm.symm
  refine eq_hermitianPseudoInverse_of_penrose hV.isHermitian ?_ ?_ ?_ ?_
  · calc V * (Bpinv * Bpinv) * V = (B * Bpinv) * (B * B) := by rw [hVD, hBB]
      _ = (B * Bpinv * B) * B := by simp only [Matrix.mul_assoc]
      _ = B * B := by rw [h1]
      _ = V := hBB
  · calc (Bpinv * Bpinv) * V * (Bpinv * Bpinv) = (B * Bpinv) * (Bpinv * Bpinv) := by rw [hDV]
      _ = (Bpinv * B) * (Bpinv * Bpinv) := by rw [hcomm]
      _ = (Bpinv * B * Bpinv) * Bpinv := by simp only [Matrix.mul_assoc]
      _ = Bpinv * Bpinv := by rw [h2]
  · rw [hVD]; exact h3
  · rw [hDV]; exact h3

/-- The Euclidean range of `G * Gᴴ` coincides with the Euclidean range of `G`. -/
theorem range_toEuclideanLin_mul_conjTranspose_self [DecidableEq m] (G : Matrix n m 𝕜) :
    LinearMap.range (G * Gᴴ).toEuclideanLin = LinearMap.range G.toEuclideanLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [toEuclideanLin, toLpLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [← rank_eq_finrank_range_toEuclideanLin, ← rank_eq_finrank_range_toEuclideanLin]
    have hr : (G * Gᴴ).rank = G.rank := by
      have hct := rank_conjTranspose_mul_self Gᴴ
      simpa only [Matrix.conjTranspose_conjTranspose, rank_conjTranspose] using hct
    exact hr.ge

/-- Range-projector absorption `(G * Gᴴ).hermitianRangeProj * G = G`. -/
theorem mul_conjTranspose_self_hermitianRangeProj_mul (G : Matrix n m 𝕜) :
    (G * Gᴴ).hermitianRangeProj * G = G := by
  classical
  rw [← range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self
    (isHermitian_mul_conjTranspose_self G), range_toEuclideanLin_mul_conjTranspose_self]

/-- Square-root range-projector absorption `(CFC.sqrt (G * Gᴴ)).hermitianRangeProj * G = G`. -/
theorem cfc_sqrt_mul_conjTranspose_hermitianRangeProj_mul (G : Matrix n m 𝕜) :
    (CFC.sqrt (G * Gᴴ)).hermitianRangeProj * G = G := by
  rw [hermitianRangeProj_cfc_sqrt (posSemidef_self_mul_conjTranspose G)]
  exact mul_conjTranspose_self_hermitianRangeProj_mul G

/-- **Left covariance square-root factorization**: `CFC.sqrt (G * Gᴴ) * covSqrtLeftFactor G = G`. -/
theorem cfc_sqrt_mul_covSqrtLeftFactor (G : Matrix n m 𝕜) :
    CFC.sqrt (G * Gᴴ) * covSqrtLeftFactor G = G := by
  have h := cfc_sqrt_mul_conjTranspose_hermitianRangeProj_mul G
  rw [hermitianRangeProj_def, Matrix.mul_assoc] at h
  simpa only [covSqrtLeftFactor_def] using h

/-- **Left nullspace annihilation**: `CFC.sqrt (G * Gᴴ) * covSqrtLeftNullProj G = 0`. -/
theorem cfc_sqrt_mul_covSqrtLeftNullProj (G : Matrix n m 𝕜) :
    CFC.sqrt (G * Gᴴ) * covSqrtLeftNullProj G = 0 := by
  have hB_herm : (CFC.sqrt (G * Gᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  rw [covSqrtLeftNullProj_def, Matrix.mul_sub, Matrix.mul_one,
    (commute_hermitianPseudoInverse (CFC.sqrt (G * Gᴴ))).eq, ← Matrix.mul_assoc,
    mul_hermitianPseudoInverse_mul hB_herm, sub_self]

/-- `covSqrtLeftNullProj G` is Hermitian. -/
theorem isHermitian_covSqrtLeftNullProj (G : Matrix n m 𝕜) :
    (covSqrtLeftNullProj G).IsHermitian := by
  rw [covSqrtLeftNullProj_def]
  exact isHermitian_one.sub (isHermitian_mul_hermitianPseudoInverse _)

/-- `covSqrtLeftNullProj G` is idempotent. -/
theorem isIdempotentElem_covSqrtLeftNullProj (G : Matrix n m 𝕜) :
    IsIdempotentElem (covSqrtLeftNullProj G) := by
  rw [IsIdempotentElem, covSqrtLeftNullProj_def, ← hermitianRangeProj_def,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hermitianRangeProj_mul_self]
  abel

/-- **Left orthogonal completion**:
`covSqrtLeftFactor G * (covSqrtLeftFactor G)ᴴ +`
`covSqrtLeftNullProj G * (covSqrtLeftNullProj G)ᴴ = 1`. -/
theorem covSqrtLeftFactor_mul_conjTranspose_add (G : Matrix n m 𝕜) :
    covSqrtLeftFactor G * (covSqrtLeftFactor G)ᴴ +
      covSqrtLeftNullProj G * (covSqrtLeftNullProj G)ᴴ = 1 := by
  set B := CFC.sqrt (G * Gᴴ)
  set Bpinv := B.hermitianPseudoInverse
  have hB_herm : B.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hBB : B * B = G * Gᴴ :=
    CFC.sqrt_mul_sqrt_self (G * Gᴴ) (posSemidef_self_mul_conjTranspose G).nonneg
  have hcomm : Bpinv * B = B * Bpinv := (commute_hermitianPseudoInverse B).eq.symm
  have h1 : covSqrtLeftFactor G * (covSqrtLeftFactor G)ᴴ = B * Bpinv := by
    rw [covSqrtLeftFactor_def, Matrix.conjTranspose_mul,
      (isHermitian_hermitianPseudoInverse B).eq]
    calc Bpinv * G * (Gᴴ * Bpinv)
        = Bpinv * (G * Gᴴ) * Bpinv := by simp only [Matrix.mul_assoc]
      _ = Bpinv * (B * B) * Bpinv := by rw [← hBB]
      _ = (Bpinv * B) * (B * Bpinv) := by simp only [Matrix.mul_assoc]
      _ = (B * Bpinv) * (B * Bpinv) := by rw [hcomm]
      _ = (B * Bpinv * B) * Bpinv := by simp only [Matrix.mul_assoc]
      _ = B * Bpinv := by rw [mul_hermitianPseudoInverse_mul hB_herm]
  have h2 : covSqrtLeftNullProj G * (covSqrtLeftNullProj G)ᴴ = 1 - B * Bpinv := by
    rw [(isHermitian_covSqrtLeftNullProj G).eq]
    exact (isIdempotentElem_covSqrtLeftNullProj G).eq
  rw [h1, h2, add_sub_cancel]

/-- **Right covariance square-root factorization**:
`G * covSqrtRightFactor G = CFC.sqrt (G * Gᴴ)`. -/
theorem mul_covSqrtRightFactor (G : Matrix n m 𝕜) :
    G * covSqrtRightFactor G = CFC.sqrt (G * Gᴴ) := by
  let B := CFC.sqrt (G * Gᴴ)
  have hB_herm : B.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hBB : B * B = G * Gᴴ :=
    CFC.sqrt_mul_sqrt_self (G * Gᴴ) (posSemidef_self_mul_conjTranspose G).nonneg
  change G * covSqrtRightFactor G = B
  rw [covSqrtRightFactor_def, ← Matrix.mul_assoc G Gᴴ B.hermitianPseudoInverse, ← hBB,
    Matrix.mul_assoc B B B.hermitianPseudoInverse, (commute_hermitianPseudoInverse B).eq,
    ← Matrix.mul_assoc B B.hermitianPseudoInverse B, mul_hermitianPseudoInverse_mul hB_herm]

/-- **Right nullspace annihilation**: `G * covSqrtRightNullProj G = 0`. -/
theorem mul_covSqrtRightNullProj [DecidableEq m] (G : Matrix n m 𝕜) :
    G * covSqrtRightNullProj G = 0 := by
  rw [covSqrtRightNullProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← hermitianRangeProj_def, mul_conjTranspose_self_hermitianRangeProj_mul,
    sub_self]

/-- `covSqrtRightNullProj G` is Hermitian. -/
theorem isHermitian_covSqrtRightNullProj [DecidableEq m] (G : Matrix n m 𝕜) :
    (covSqrtRightNullProj G).IsHermitian := by
  rw [covSqrtRightNullProj_def]
  refine isHermitian_one.sub ?_
  simpa only [Matrix.mul_assoc] using
    isHermitian_conjTranspose_mul_mul G (isHermitian_hermitianPseudoInverse (G * Gᴴ))

/-- `covSqrtRightNullProj G` is idempotent. -/
theorem isIdempotentElem_covSqrtRightNullProj [DecidableEq m] (G : Matrix n m 𝕜) :
    IsIdempotentElem (covSqrtRightNullProj G) := by
  rw [IsIdempotentElem, covSqrtRightNullProj_def]
  set P := Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G
  have hPP : P * P = P := by
    calc P * P
        = Gᴴ * ((G * Gᴴ).hermitianPseudoInverse * (G * Gᴴ) *
            (G * Gᴴ).hermitianPseudoInverse) * G := by
          simp only [P, Matrix.mul_assoc]
      _ = Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G := by
          rw [hermitianPseudoInverse_mul_self_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hPP]
  abel

/-- **Right orthogonal completion**:
`covSqrtRightFactor G * (covSqrtRightFactor G)ᴴ +`
`covSqrtRightNullProj G * (covSqrtRightNullProj G)ᴴ = 1`. -/
theorem covSqrtRightFactor_mul_conjTranspose_add [DecidableEq m] (G : Matrix n m 𝕜) :
    covSqrtRightFactor G * (covSqrtRightFactor G)ᴴ +
      covSqrtRightNullProj G * (covSqrtRightNullProj G)ᴴ = 1 := by
  set B := CFC.sqrt (G * Gᴴ)
  set Bpinv := B.hermitianPseudoInverse
  have hV_psd : (G * Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose G
  have h1 : covSqrtRightFactor G * (covSqrtRightFactor G)ᴴ =
      Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G := by
    rw [covSqrtRightFactor_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_hermitianPseudoInverse B).eq]
    calc Gᴴ * Bpinv * (Bpinv * G)
        = Gᴴ * (Bpinv * Bpinv) * G := by simp only [Matrix.mul_assoc]
      _ = Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G := by
          rw [hermitianPseudoInverse_cfc_sqrt_mul_self hV_psd]
  have h2 : covSqrtRightNullProj G * (covSqrtRightNullProj G)ᴴ =
      1 - Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G := by
    rw [(isHermitian_covSqrtRightNullProj G).eq]
    exact (isIdempotentElem_covSqrtRightNullProj G).eq
  rw [h1, h2, add_sub_cancel]

/-- Closed-form identification `G.pinv = Gᴴ * (G * Gᴴ).hermitianPseudoInverse`. -/
theorem pinv_eq_conjTranspose_mul_hermitianPseudoInverse (G : Matrix n m 𝕜) :
    G.pinv = Gᴴ * (G * Gᴴ).hermitianPseudoInverse := by
  classical
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc G * (Gᴴ * (G * Gᴴ).hermitianPseudoInverse) * G
        = ((G * Gᴴ) * (G * Gᴴ).hermitianPseudoInverse) * G := by
          rw [← Matrix.mul_assoc G Gᴴ]
      _ = (G * Gᴴ).hermitianRangeProj * G := by rw [hermitianRangeProj_def]
      _ = G := mul_conjTranspose_self_hermitianRangeProj_mul G
  · calc (Gᴴ * (G * Gᴴ).hermitianPseudoInverse) * G * (Gᴴ * (G * Gᴴ).hermitianPseudoInverse)
        = Gᴴ * ((G * Gᴴ).hermitianPseudoInverse * (G * Gᴴ) *
            (G * Gᴴ).hermitianPseudoInverse) := by simp only [Matrix.mul_assoc]
      _ = Gᴴ * (G * Gᴴ).hermitianPseudoInverse := by
          rw [hermitianPseudoInverse_mul_self_mul]
  · rw [← Matrix.mul_assoc G Gᴴ]
    exact isHermitian_mul_hermitianPseudoInverse (G * Gᴴ)
  · exact isHermitian_conjTranspose_mul_mul G (isHermitian_hermitianPseudoInverse (G * Gᴴ))

/-- `covSqrtLeftNullProj G = 1 - G * G.pinv`. -/
theorem covSqrtLeftNullProj_eq_one_sub_mul_pinv (G : Matrix n m 𝕜) :
    covSqrtLeftNullProj G = 1 - G * G.pinv := by
  rw [covSqrtLeftNullProj_def, ← hermitianRangeProj_def,
    hermitianRangeProj_cfc_sqrt (posSemidef_self_mul_conjTranspose G), hermitianRangeProj_def,
    pinv_eq_conjTranspose_mul_hermitianPseudoInverse, Matrix.mul_assoc]

/-- `covSqrtRightNullProj G = 1 - G.pinv * G`. -/
theorem covSqrtRightNullProj_eq_one_sub_pinv_mul [DecidableEq m] (G : Matrix n m 𝕜) :
    covSqrtRightNullProj G = 1 - G.pinv * G := by
  rw [covSqrtRightNullProj_def, pinv_eq_conjTranspose_mul_hermitianPseudoInverse]

/-- `covSqrtRightFactor G = G.pinv * CFC.sqrt (G * Gᴴ)`. -/
theorem covSqrtRightFactor_eq_pinv_mul_cfc_sqrt (G : Matrix n m 𝕜) :
    covSqrtRightFactor G = G.pinv * CFC.sqrt (G * Gᴴ) := by
  let B := CFC.sqrt (G * Gᴴ)
  let Bpinv := B.hermitianPseudoInverse
  have hV_psd : (G * Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose G
  have hB2 : Bpinv * Bpinv = (G * Gᴴ).hermitianPseudoInverse :=
    hermitianPseudoInverse_cfc_sqrt_mul_self hV_psd
  calc covSqrtRightFactor G
      = Gᴴ * Bpinv := covSqrtRightFactor_def G
    _ = Gᴴ * (Bpinv * B * Bpinv) := by rw [hermitianPseudoInverse_mul_self_mul]
    _ = Gᴴ * (Bpinv * (B * Bpinv)) := by rw [Matrix.mul_assoc Bpinv B Bpinv]
    _ = Gᴴ * (Bpinv * (Bpinv * B)) := by rw [(commute_hermitianPseudoInverse B).eq]
    _ = (Gᴴ * (Bpinv * Bpinv)) * B := by simp only [Matrix.mul_assoc]
    _ = (Gᴴ * (G * Gᴴ).hermitianPseudoInverse) * B := by rw [hB2]
    _ = G.pinv * B := by rw [pinv_eq_conjTranspose_mul_hermitianPseudoInverse]

/-- `covSqrtLeftFactor G = CFC.sqrt (G * Gᴴ) * Gᴴ.pinv`. -/
theorem covSqrtLeftFactor_eq_cfc_sqrt_mul_conjTranspose_pinv (G : Matrix n m 𝕜) :
    covSqrtLeftFactor G = CFC.sqrt (G * Gᴴ) * Gᴴ.pinv := by
  have hB_herm : (CFC.sqrt (G * Gᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have h := congrArg Matrix.conjTranspose (covSqrtRightFactor_eq_pinv_mul_cfc_sqrt G)
  simpa only [conjTranspose_covSqrtRightFactor, Matrix.conjTranspose_mul,
    hB_herm.eq, pinv_conjTranspose] using h

/-- Left orthogonality cross-term `covSqrtLeftNullProj G * covSqrtLeftFactor G = 0`. -/
theorem covSqrtLeftNullProj_mul_covSqrtLeftFactor (G : Matrix n m 𝕜) :
    covSqrtLeftNullProj G * covSqrtLeftFactor G = 0 := by
  let B := CFC.sqrt (G * Gᴴ)
  rw [covSqrtLeftNullProj_def, covSqrtLeftFactor_def]
  change (1 - B * B.hermitianPseudoInverse) * (B.hermitianPseudoInverse * G) = 0
  rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
    (commute_hermitianPseudoInverse B).eq,
    hermitianPseudoInverse_mul_self_mul, sub_self, Matrix.zero_mul]

/-- Right orthogonality cross-term `covSqrtRightNullProj G * covSqrtRightFactor G = 0`. -/
theorem covSqrtRightNullProj_mul_covSqrtRightFactor [DecidableEq m] (G : Matrix n m 𝕜) :
    covSqrtRightNullProj G * covSqrtRightFactor G = 0 := by
  rw [covSqrtRightNullProj_eq_one_sub_pinv_mul, covSqrtRightFactor_eq_pinv_mul_cfc_sqrt,
    ← Matrix.mul_assoc, one_sub_pinv_mul_mul_pinv, Matrix.zero_mul]

end CoreIdentities

section RealCorollaries

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Real left factorization: `CFC.sqrt (G * Gᵀ) * covSqrtLeftFactor G = G`. -/
theorem cfc_sqrt_mul_transpose_covSqrtLeftFactor (G : Matrix n m ℝ) :
    CFC.sqrt (G * Gᵀ) * covSqrtLeftFactor G = G := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    cfc_sqrt_mul_covSqrtLeftFactor G

/-- Real left nullspace annihilation: `CFC.sqrt (G * Gᵀ) * covSqrtLeftNullProj G = 0`. -/
theorem cfc_sqrt_mul_transpose_covSqrtLeftNullProj (G : Matrix n m ℝ) :
    CFC.sqrt (G * Gᵀ) * covSqrtLeftNullProj G = 0 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    cfc_sqrt_mul_covSqrtLeftNullProj G

/-- Real left orthogonal completion:
`covSqrtLeftFactor G * (covSqrtLeftFactor G)ᵀ +`
`covSqrtLeftNullProj G * (covSqrtLeftNullProj G)ᵀ = 1`. -/
theorem covSqrtLeftFactor_mul_transpose_add (G : Matrix n m ℝ) :
    covSqrtLeftFactor G * (covSqrtLeftFactor G)ᵀ +
      covSqrtLeftNullProj G * (covSqrtLeftNullProj G)ᵀ = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    covSqrtLeftFactor_mul_conjTranspose_add G

/-- Real right factorization: `G * covSqrtRightFactor G = CFC.sqrt (G * Gᵀ)`. -/
theorem mul_covSqrtRightFactor_transpose (G : Matrix n m ℝ) :
    G * covSqrtRightFactor G = CFC.sqrt (G * Gᵀ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    mul_covSqrtRightFactor G

/-- Real right orthogonal completion:
`covSqrtRightFactor G * (covSqrtRightFactor G)ᵀ +`
`covSqrtRightNullProj G * (covSqrtRightNullProj G)ᵀ = 1`. -/
theorem covSqrtRightFactor_mul_transpose_add [DecidableEq m] (G : Matrix n m ℝ) :
    covSqrtRightFactor G * (covSqrtRightFactor G)ᵀ +
      covSqrtRightNullProj G * (covSqrtRightNullProj G)ᵀ = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    covSqrtRightFactor_mul_conjTranspose_add G

end RealCorollaries

/-! ### 3. Measurability and Entrywise Norm Bounds -/

section MeasurabilityAndBounds

private lemma measurable_matrix_mul {𝕜 α p q r : Type*} [RCLike 𝕜] [MeasurableSpace α]
    [Fintype q] {f : α → Matrix p q 𝕜} {g : α → Matrix q r 𝕜}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a * g a) :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦ (hf.eval_matrix).mul (hg.eval_matrix)

private lemma measurable_matrix_sub {𝕜 α p q : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {f g : α → Matrix p q 𝕜} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - g a) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ (hf.eval_matrix).sub (hg.eval_matrix)

private lemma measurable_matrix_conjTranspose {𝕜 n m : Type*} [RCLike 𝕜] :
    Measurable (Matrix.conjTranspose : Matrix n m 𝕜 → Matrix m n 𝕜) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply

private lemma measurable_gram_self {𝕜 n m : Type*} [RCLike 𝕜] [Fintype m] :
    Measurable (fun G : Matrix n m 𝕜 ↦ G * Gᴴ) :=
  measurable_matrix_mul measurable_id measurable_matrix_conjTranspose

section MeasurableTheorems

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq n]

/-- `Matrix.covSqrtLeftFactor` is Borel measurable. -/
@[fun_prop]
theorem measurable_covSqrtLeftFactor :
    Measurable (covSqrtLeftFactor : Matrix n m 𝕜 → Matrix n m 𝕜) := by
  have h1 : Measurable (fun G : Matrix n m 𝕜 ↦ (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse) :=
    measurable_hermitianPseudoInverse.comp (measurable_cfc_sqrt.comp measurable_gram_self)
  have heq : (covSqrtLeftFactor : Matrix n m 𝕜 → Matrix n m 𝕜) =
      fun G ↦ (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse * G :=
    funext covSqrtLeftFactor_def
  rw [heq]
  exact measurable_matrix_mul h1 measurable_id

/-- `Matrix.covSqrtLeftNullProj` is Borel measurable. -/
@[fun_prop]
theorem measurable_covSqrtLeftNullProj :
    Measurable (covSqrtLeftNullProj : Matrix n m 𝕜 → Matrix n n 𝕜) := by
  have hsqrt : Measurable (fun G : Matrix n m 𝕜 ↦ CFC.sqrt (G * Gᴴ)) :=
    measurable_cfc_sqrt.comp measurable_gram_self
  have hpinv : Measurable (fun G : Matrix n m 𝕜 ↦ (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse) :=
    measurable_hermitianPseudoInverse.comp hsqrt
  have heq : (covSqrtLeftNullProj : Matrix n m 𝕜 → Matrix n n 𝕜) =
      fun G ↦ 1 - CFC.sqrt (G * Gᴴ) * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse :=
    funext covSqrtLeftNullProj_def
  rw [heq]
  exact measurable_matrix_sub measurable_const (measurable_matrix_mul hsqrt hpinv)

/-- `Matrix.covSqrtRightFactor` is Borel measurable. -/
@[fun_prop]
theorem measurable_covSqrtRightFactor :
    Measurable (covSqrtRightFactor : Matrix n m 𝕜 → Matrix m n 𝕜) := by
  have hpinv : Measurable (fun G : Matrix n m 𝕜 ↦ (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse) :=
    measurable_hermitianPseudoInverse.comp (measurable_cfc_sqrt.comp measurable_gram_self)
  have heq : (covSqrtRightFactor : Matrix n m 𝕜 → Matrix m n 𝕜) =
      fun G ↦ Gᴴ * (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse :=
    funext covSqrtRightFactor_def
  rw [heq]
  exact measurable_matrix_mul measurable_matrix_conjTranspose hpinv

/-- `Matrix.covSqrtRightNullProj` is Borel measurable. -/
@[fun_prop]
theorem measurable_covSqrtRightNullProj [DecidableEq m] :
    Measurable (covSqrtRightNullProj : Matrix n m 𝕜 → Matrix m m 𝕜) := by
  have hpinv : Measurable (fun G : Matrix n m 𝕜 ↦ (G * Gᴴ).hermitianPseudoInverse) :=
    measurable_hermitianPseudoInverse.comp measurable_gram_self
  have heq : (covSqrtRightNullProj : Matrix n m 𝕜 → Matrix m m 𝕜) =
      fun G ↦ 1 - Gᴴ * (G * Gᴴ).hermitianPseudoInverse * G :=
    funext covSqrtRightNullProj_def
  rw [heq]
  exact measurable_matrix_sub measurable_const
    (measurable_matrix_mul (measurable_matrix_mul measurable_matrix_conjTranspose hpinv)
      measurable_id)

end MeasurableTheorems

private lemma re_mul_conjTranspose_diag {𝕜 p s : Type*} [RCLike 𝕜] [Fintype s]
    (M : Matrix p s 𝕜) (i : p) :
    RCLike.re ((M * Mᴴ) i i) = ∑ k : s, ‖M i k‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

section EntryBounds

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq n]

private lemma norm_entry_le_one_of_mul_conjTranspose_add_eq_one
    {p q r : Type*} [Fintype q] [Fintype r] [DecidableEq p]
    {A : Matrix p q 𝕜} {R : Matrix p r 𝕜} (h : A * Aᴴ + R * Rᴴ = 1) (i : p) (j : q) :
    ‖A i j‖ ≤ 1 := by
  have hii : RCLike.re ((A * Aᴴ) i i) + RCLike.re ((R * Rᴴ) i i) = 1 := by
    have h0 := congrArg (fun M : Matrix p p 𝕜 ↦ RCLike.re (M i i)) h
    simpa [Matrix.add_apply, map_add, Matrix.one_apply_eq] using h0
  rw [re_mul_conjTranspose_diag A i, re_mul_conjTranspose_diag R i] at hii
  have hsumA : ‖A i j‖ ^ 2 ≤ ∑ k : q, ‖A i k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖A i k‖) (Finset.mem_univ j)
  have hsumR : 0 ≤ ∑ l : r, ‖R i l‖ ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ sq_nonneg ‖R i l‖
  have hsq : ‖A i j‖ ^ 2 ≤ 1 := by linarith
  have hnorm_sq : ‖A i j‖ ^ 2 ≤ 1 ^ 2 := by simpa using hsq
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hnorm_sq

/-- Entrywise bound `‖covSqrtLeftFactor G i j‖ ≤ 1`. -/
theorem norm_covSqrtLeftFactor_entry_le_one (G : Matrix n m 𝕜) (i : n) (j : m) :
    ‖covSqrtLeftFactor G i j‖ ≤ 1 :=
  norm_entry_le_one_of_mul_conjTranspose_add_eq_one
    (covSqrtLeftFactor_mul_conjTranspose_add G) i j

/-- Entrywise bound `‖covSqrtLeftNullProj G i j‖ ≤ 1`. -/
theorem norm_covSqrtLeftNullProj_entry_le_one (G : Matrix n m 𝕜) (i j : n) :
    ‖covSqrtLeftNullProj G i j‖ ≤ 1 :=
  norm_entry_le_one_of_mul_conjTranspose_add_eq_one
    ((add_comm _ _).trans (covSqrtLeftFactor_mul_conjTranspose_add G)) i j

/-- Entrywise bound `‖covSqrtRightFactor G i j‖ ≤ 1`. -/
theorem norm_covSqrtRightFactor_entry_le_one (G : Matrix n m 𝕜) (i : m) (j : n) :
    ‖covSqrtRightFactor G i j‖ ≤ 1 := by
  classical
  exact norm_entry_le_one_of_mul_conjTranspose_add_eq_one
    (covSqrtRightFactor_mul_conjTranspose_add G) i j

/-- Entrywise bound `‖covSqrtRightNullProj G i j‖ ≤ 1`. -/
theorem norm_covSqrtRightNullProj_entry_le_one [DecidableEq m]
    (G : Matrix n m 𝕜) (i j : m) :
    ‖covSqrtRightNullProj G i j‖ ≤ 1 :=
  norm_entry_le_one_of_mul_conjTranspose_add_eq_one
    ((add_comm _ _).trans (covSqrtRightFactor_mul_conjTranspose_add G)) i j

end EntryBounds

end MeasurabilityAndBounds

/-! ### 4. Explicit Unitary SVD Factorization Formulas -/

section UnitarySVDFormulas

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

private lemma hermitianPseudoInverse_unitary_conj {p : Type*} [Fintype p] [DecidableEq p]
    {U : Matrix p p 𝕜} (hU2 : Uᴴ * U = 1)
    {A : Matrix p p 𝕜} (hA : A.IsHermitian) :
    (U * A * Uᴴ).hermitianPseudoInverse = U * A.hermitianPseudoInverse * Uᴴ := by
  symm
  refine eq_hermitianPseudoInverse_of_penrose (isHermitian_mul_mul_conjTranspose U hA)
    ?_ ?_ ?_ ?_
  · calc (U * A * Uᴴ) * (U * A.hermitianPseudoInverse * Uᴴ) * (U * A * Uᴴ)
        = U * A * (Uᴴ * U) * A.hermitianPseudoInverse * (Uᴴ * U) * A * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (A * A.hermitianPseudoInverse * A) * Uᴴ := by
          simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * A * Uᴴ := by rw [mul_hermitianPseudoInverse_mul hA]
  · calc (U * A.hermitianPseudoInverse * Uᴴ) * (U * A * Uᴴ) *
          (U * A.hermitianPseudoInverse * Uᴴ)
        = U * A.hermitianPseudoInverse * (Uᴴ * U) * A * (Uᴴ * U) *
            A.hermitianPseudoInverse * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A.hermitianPseudoInverse * A * A.hermitianPseudoInverse) * Uᴴ := by
          simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * A.hermitianPseudoInverse * Uᴴ := by rw [hermitianPseudoInverse_mul_self_mul]
  · have hmul : (U * A * Uᴴ) * (U * A.hermitianPseudoInverse * Uᴴ) =
        U * (A * A.hermitianPseudoInverse) * Uᴴ := by
      calc (U * A * Uᴴ) * (U * A.hermitianPseudoInverse * Uᴴ)
          = U * A * (Uᴴ * U) * A.hermitianPseudoInverse * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (A * A.hermitianPseudoInverse) * Uᴴ := by
            simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_mul_hermitianPseudoInverse A)
  · have hmul : (U * A.hermitianPseudoInverse * Uᴴ) * (U * A * Uᴴ) =
        U * (A.hermitianPseudoInverse * A) * Uᴴ := by
      calc (U * A.hermitianPseudoInverse * Uᴴ) * (U * A * Uᴴ)
          = U * A.hermitianPseudoInverse * (Uᴴ * U) * A * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (A.hermitianPseudoInverse * A) * Uᴴ := by
            simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_hermitianPseudoInverse_mul A)

/-- Explicit diagonal formula for `CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)` when `D.σ ≥ 0`. -/
theorem UnitarySVD.IsUnitarySVD.cfc_sqrt_sigmaMatrix_mul_conjTranspose_eq
    {D : UnitarySVD 𝕜 n m} {G : Matrix (Fin n) (Fin m) 𝕜} (hD : D.IsUnitarySVD G) :
    CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) =
      diagonal fun i : Fin n ↦
        if hi : i.1 < min n m then (D.σ ⟨i.1, hi⟩ : 𝕜) else 0 := by
  let E : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal fun i : Fin n ↦ if hi : i.1 < min n m then (D.σ ⟨i.1, hi⟩ : 𝕜) else 0
  have hE_psd : E.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    by_cases hi : i.1 < min n m
    · rw [dite_eq_left hi]
      exact RCLike.ofReal_nonneg.mpr (hD.nonneg _)
    · rw [dite_eq_right hi]
  have hEE : E * E = D.sigmaMatrix * D.sigmaMatrixᴴ := by
    rw [diagonal_mul_diagonal, D.sigmaMatrix_mul_conjTranspose_self]
    congr 1; funext i
    by_cases hi : i.1 < min n m
    · simp [hi, ← sq]
    · simp [hi]
  have hS_psd : (D.sigmaMatrix * D.sigmaMatrixᴴ).PosSemidef :=
    posSemidef_self_mul_conjTranspose D.sigmaMatrix
  have hsqrt_psd : (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact hsqrt_psd.eq_of_mul_self_eq hE_psd
    (by rw [CFC.sqrt_mul_sqrt_self _ hS_psd.nonneg, hEE])

/-- Explicit SVD factorization of `CFC.sqrt (G * Gᴴ)`. -/
theorem UnitarySVD.IsUnitarySVD.cfc_sqrt_mul_conjTranspose_eq
    {D : UnitarySVD 𝕜 n m} {G : Matrix (Fin n) (Fin m) 𝕜} (hD : D.IsUnitarySVD G) :
    CFC.sqrt (G * Gᴴ) = D.U * CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ := by
  let Q := CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_psd : (D.sigmaMatrix * D.sigmaMatrixᴴ).PosSemidef :=
    posSemidef_self_mul_conjTranspose D.sigmaMatrix
  have hV_psd : (G * Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose G
  have hR_psd : (D.U * Q * D.Uᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hQ_psd.conjTranspose_mul_mul_same D.Uᴴ
  have hRR : (D.U * Q * D.Uᴴ) * (D.U * Q * D.Uᴴ) = G * Gᴴ := by
    calc (D.U * Q * D.Uᴴ) * (D.U * Q * D.Uᴴ)
        = D.U * Q * (D.Uᴴ * D.U) * Q * D.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Q * Q) * D.Uᴴ := by
          simp only [hD.conjTranspose_mul_left, Matrix.mul_one, Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ := by
          rw [CFC.sqrt_mul_sqrt_self _ hS_psd.nonneg]
      _ = G * Gᴴ := hD.mul_conjTranspose_eq.symm
  have hsqrt_psd : (CFC.sqrt (G * Gᴴ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact hsqrt_psd.eq_of_mul_self_eq hR_psd
    (by rw [CFC.sqrt_mul_sqrt_self _ hV_psd.nonneg, hRR])

/-- Explicit SVD factorization of `covSqrtLeftFactor G`. -/
theorem UnitarySVD.IsUnitarySVD.covSqrtLeftFactor_eq
    {D : UnitarySVD 𝕜 n m} {G : Matrix (Fin n) (Fin m) 𝕜} (hD : D.IsUnitarySVD G) :
    covSqrtLeftFactor G =
      D.U * (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).hermitianPseudoInverse *
        D.sigmaMatrix * D.Vᴴ := by
  have hQ_herm : (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hpinv : (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse =
      D.U * (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).hermitianPseudoInverse * D.Uᴴ := by
    rw [hD.cfc_sqrt_mul_conjTranspose_eq]
    exact hermitianPseudoInverse_unitary_conj hD.conjTranspose_mul_left hQ_herm
  rw [covSqrtLeftFactor_def, hpinv]
  conv_lhs => rw [hD.eq_eval, UnitarySVD.eval_def]
  calc (D.U * (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).hermitianPseudoInverse * D.Uᴴ) *
        (D.U * D.sigmaMatrix * D.Vᴴ)
      = D.U * (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).hermitianPseudoInverse *
          (D.Uᴴ * D.U) * D.sigmaMatrix * D.Vᴴ := by simp only [Matrix.mul_assoc]
    _ = D.U * (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).hermitianPseudoInverse *
          D.sigmaMatrix * D.Vᴴ := by rw [hD.conjTranspose_mul_left, Matrix.mul_one]

/-- Explicit SVD factorization of `covSqrtLeftNullProj G`. -/
theorem UnitarySVD.IsUnitarySVD.covSqrtLeftNullProj_eq
    {D : UnitarySVD 𝕜 n m} {G : Matrix (Fin n) (Fin m) 𝕜} (hD : D.IsUnitarySVD G) :
    covSqrtLeftNullProj G =
      D.U * (1 - CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) *
        (CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)).hermitianPseudoInverse) * D.Uᴴ := by
  let Q := CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ)
  have hQ_herm : Q.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hpinv : (CFC.sqrt (G * Gᴴ)).hermitianPseudoInverse =
      D.U * Q.hermitianPseudoInverse * D.Uᴴ := by
    rw [hD.cfc_sqrt_mul_conjTranspose_eq]
    exact hermitianPseudoInverse_unitary_conj hD.conjTranspose_mul_left hQ_herm
  change covSqrtLeftNullProj G = D.U * (1 - Q * Q.hermitianPseudoInverse) * D.Uᴴ
  rw [covSqrtLeftNullProj_def, hpinv, hD.cfc_sqrt_mul_conjTranspose_eq]
  have hprod : (D.U * Q * D.Uᴴ) * (D.U * Q.hermitianPseudoInverse * D.Uᴴ) =
      D.U * (Q * Q.hermitianPseudoInverse) * D.Uᴴ := by
    calc (D.U * Q * D.Uᴴ) * (D.U * Q.hermitianPseudoInverse * D.Uᴴ)
        = D.U * Q * (D.Uᴴ * D.U) * Q.hermitianPseudoInverse * D.Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = D.U * (Q * Q.hermitianPseudoInverse) * D.Uᴴ := by
          rw [hD.conjTranspose_mul_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  change 1 - (D.U * Q * D.Uᴴ) * (D.U * Q.hermitianPseudoInverse * D.Uᴴ) =
    D.U * (1 - Q * Q.hermitianPseudoInverse) * D.Uᴴ
  rw [hprod]
  nth_rw 1 [← hD.mul_conjTranspose_left]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]

/-- Explicit SVD factorization of `covSqrtRightFactor G`. -/
theorem UnitarySVD.IsUnitarySVD.covSqrtRightFactor_eq
    {D : UnitarySVD 𝕜 n m} {G : Matrix (Fin n) (Fin m) 𝕜} (hD : D.IsUnitarySVD G) :
    covSqrtRightFactor G =
      D.V * D.pinvSigmaMatrix * CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ := by
  rw [covSqrtRightFactor_eq_pinv_mul_cfc_sqrt, hD.pinv_eq, hD.cfc_sqrt_mul_conjTranspose_eq]
  calc (D.V * D.pinvSigmaMatrix * D.Uᴴ) *
        (D.U * CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ)
      = D.V * D.pinvSigmaMatrix * (D.Uᴴ * D.U) *
          CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ := by simp only [Matrix.mul_assoc]
    _ = D.V * D.pinvSigmaMatrix * CFC.sqrt (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ := by
          rw [hD.conjTranspose_mul_left, Matrix.mul_one]

/-- Explicit SVD factorization of `covSqrtRightNullProj G`. -/
theorem UnitarySVD.IsUnitarySVD.covSqrtRightNullProj_eq
    {D : UnitarySVD 𝕜 n m} {G : Matrix (Fin n) (Fin m) 𝕜} (hD : D.IsUnitarySVD G) :
    covSqrtRightNullProj G = D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ := by
  rw [covSqrtRightNullProj_eq_one_sub_pinv_mul, hD.one_sub_pinv_mul_eq]

end UnitarySVDFormulas

/-! ### 5. Nontrivial Real Rank-Deficient Witnesses -/

section Witnesses

private lemma transpose_vecMulVec_real {a b : Type*} (x : a → ℝ) (y : b → ℝ) :
    (vecMulVec x y)ᵀ = vecMulVec y x := by
  ext i j; simp [vecMulVec, mul_comm]

/-- Explicit rank-`1` real `2 × 3` matrix witness verifying `CFC.sqrt (G * Gᵀ)`, all four
covariance factorization/projection matrices, nonzero nullspace projectors, and all orthogonal
completion identities. -/
theorem covSqrt_real_two_three_rank_one_witness :
    let G : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else if j = 2 then 4 else 0) else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else 0
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 3 / 5 else if j = 2 then 4 / 5 else 0) else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let AR : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 3 / 5 else if i = 2 then 4 / 5 else 0) else 0
    let RR : Matrix (Fin 3) (Fin 3) ℝ :=
      1 - vecMulVec ![3 / 5, 0, 4 / 5] ![3 / 5, 0, 4 / 5]
    G.rank = 1 ∧
      CFC.sqrt (G * Gᵀ) = B ∧
      covSqrtLeftFactor G = A ∧
      covSqrtLeftNullProj G = R ∧
      covSqrtRightFactor G = AR ∧
      covSqrtRightNullProj G = RR ∧
      R ≠ 0 ∧ RR ≠ 0 ∧
      A * Aᵀ + R * Rᵀ = 1 ∧
      AR * ARᵀ + RR * RRᵀ = 1 := by
  intro G B A R AR RR
  let e : Fin 2 → ℝ := ![1, 0]
  let u : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]
  have he : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Fin.sum_univ_two]
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
  have hG_eq : G = (5 : ℝ) • vecMulVec e u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, e, u, vecMulVec] <;> norm_num
  have hGt_eq : Gᵀ = (5 : ℝ) • vecMulVec u e := by
    rw [hG_eq, Matrix.transpose_smul, transpose_vecMulVec_real]
  have hP_idem : vecMulVec e e * vecMulVec e e = vecMulVec e e := by
    rw [vecMulVec_mul_vecMulVec, he, one_smul]
  have hGGt : G * Gᵀ = (25 : ℝ) • vecMulVec e e := by
    rw [hGt_eq, hG_eq, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, hu, one_smul, smul_smul]
    norm_num
  have hB_eq : B = (5 : ℝ) • vecMulVec e e := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, e, vecMulVec]
  have hV_psd : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose G
  have hB_psd : B.PosSemidef := by
    have hdiag : B = diagonal ![5, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    rw [hdiag, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hBB : B * B = G * Gᵀ := by
    rw [hB_eq, hGGt, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
    norm_num
  have hsqrt_psd : (CFC.sqrt (G * Gᵀ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt (G * Gᵀ) = B :=
    hsqrt_psd.eq_of_mul_self_eq hB_psd (by rw [CFC.sqrt_mul_sqrt_self _ hV_psd.nonneg, hBB])
  let Bpinv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • vecMulVec e e
  have hBP_eq : B * Bpinv = vecMulVec e e := by
    rw [hB_eq]
    simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
    norm_num
  have hBP_symm : (B * Bpinv).IsHermitian := by
    rw [hBP_eq, IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_vecMulVec_real]
  have hBpinv : B.hermitianPseudoInverse = Bpinv := by
    symm
    refine eq_hermitianPseudoInverse_of_penrose hB_psd.isHermitian ?_ ?_ hBP_symm ?_
    · rw [hB_eq]
      simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
      norm_num
    · rw [hB_eq]
      simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
      norm_num
    · have hcomm : Bpinv * B = B * Bpinv := by
        rw [hB_eq]
        simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul, mul_comm]
      rwa [hcomm]
  have hVpinv : (G * Gᵀ).hermitianPseudoInverse = (1 / 25 : ℝ) • vecMulVec e e := by
    rw [← hermitianPseudoInverse_cfc_sqrt_mul_self hV_psd, hsqrt, hBpinv]
    simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
    norm_num
  have hA : covSqrtLeftFactor G = A := by
    rw [covSqrtLeftFactor_eq_transpose, hsqrt, hBpinv, hG_eq]
    have hA_eq : A = vecMulVec e u := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, e, u, vecMulVec]
    rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, he, one_smul, smul_smul]
    norm_num
  have hR : covSqrtLeftNullProj G = R := by
    rw [covSqrtLeftNullProj_eq_transpose, hsqrt, hBpinv, hBP_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, e, vecMulVec]
  have hAR : covSqrtRightFactor G = AR := by
    rw [covSqrtRightFactor_eq_transpose, hsqrt, hBpinv, hGt_eq]
    have hAR_eq : AR = vecMulVec u e := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [AR, e, u, vecMulVec]
    rw [hAR_eq, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, he, one_smul, smul_smul]
    norm_num
  have hRR : covSqrtRightNullProj G = RR := by
    rw [covSqrtRightNullProj_eq_transpose, hVpinv, hGt_eq, hG_eq]
    simp only [RR, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, he, one_smul,
      smul_smul, u]
    norm_num
  have hrank : G.rank = 1 := by
    have h1 : (G * Gᵀ).rank = G.rank := by
      have hct := rank_conjTranspose_mul_self Gᴴ
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        rank_transpose] using hct
    have hdiag : G * Gᵀ = diagonal ![25, 0] := by
      rw [hGGt]; ext i j; fin_cases i <;> fin_cases j <;> simp [e, vecMulVec]
    rw [← h1, hdiag, rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![25, 0] : Fin 2 → ℝ) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_singleton]
  have hR_ne : R ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [R] at h11
  have hRR_ne : RR ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [RR] at h11
  refine ⟨hrank, hsqrt, hA, hR, hAR, hRR, hR_ne, hRR_ne, ?_, ?_⟩
  · simpa only [hA, hR] using covSqrtLeftFactor_mul_transpose_add G
  · simpa only [hAR, hRR] using covSqrtRightFactor_mul_transpose_add G

/-- Explicit rank-`1` real `3 × 2` matrix witness (with non-diagonal covariance `G * Gᵀ`)
verifying `CFC.sqrt (G * Gᵀ)`, all four covariance factorization/projection matrices, nonzero
nullspace projectors, and all orthogonal completion identities. -/
theorem covSqrt_real_three_two_rank_one_witness :
    let G : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 3 else if i = 2 then 4 else 0) else 0
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      (5 : ℝ) • vecMulVec ![3 / 5, 0, 4 / 5] ![3 / 5, 0, 4 / 5]
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 3 / 5 else if i = 2 then 4 / 5 else 0) else 0
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      1 - vecMulVec ![3 / 5, 0, 4 / 5] ![3 / 5, 0, 4 / 5]
    let AR : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 3 / 5 else if j = 2 then 4 / 5 else 0) else 0
    let RR : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    G.rank = 1 ∧
      CFC.sqrt (G * Gᵀ) = B ∧
      covSqrtLeftFactor G = A ∧
      covSqrtLeftNullProj G = R ∧
      covSqrtRightFactor G = AR ∧
      covSqrtRightNullProj G = RR ∧
      R ≠ 0 ∧ RR ≠ 0 ∧
      A * Aᵀ + R * Rᵀ = 1 ∧
      AR * ARᵀ + RR * RRᵀ = 1 := by
  intro G B A R AR RR
  let u : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]
  let e : Fin 2 → ℝ := ![1, 0]
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
  have he : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Fin.sum_univ_two]
  have hG_eq : G = (5 : ℝ) • vecMulVec u e := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, u, e, vecMulVec] <;> norm_num
  have hGt_eq : Gᵀ = (5 : ℝ) • vecMulVec e u := by
    rw [hG_eq, Matrix.transpose_smul, transpose_vecMulVec_real]
  have hP_idem : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec, hu, one_smul]
  have hGGt : G * Gᵀ = (25 : ℝ) • vecMulVec u u := by
    rw [hGt_eq, hG_eq, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, he, one_smul, smul_smul]
    norm_num
  have hV_psd : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose G
  have hB_smul : B = (5 : ℝ) • vecMulVec u u := rfl
  have hB_eq : B = (1 / 5 : ℝ) • (G * Gᵀ) := by
    rw [hB_smul, hGGt, smul_smul]
    congr 1
    norm_num
  have hB_psd : B.PosSemidef := by
    rw [hB_eq]
    exact hV_psd.smul (by norm_num)
  have hBB : B * B = G * Gᵀ := by
    rw [hB_smul, hGGt]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
    norm_num
  have hsqrt_psd : (CFC.sqrt (G * Gᵀ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt (G * Gᵀ) = B :=
    hsqrt_psd.eq_of_mul_self_eq hB_psd (by rw [CFC.sqrt_mul_sqrt_self _ hV_psd.nonneg, hBB])
  let Bpinv : Matrix (Fin 3) (Fin 3) ℝ := (1 / 5 : ℝ) • vecMulVec u u
  have hBP_eq : B * Bpinv = vecMulVec u u := by
    rw [hB_smul]
    simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
    norm_num
  have hBP_symm : (B * Bpinv).IsHermitian := by
    rw [hBP_eq, IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_vecMulVec_real]
  have hBpinv : B.hermitianPseudoInverse = Bpinv := by
    symm
    refine eq_hermitianPseudoInverse_of_penrose hB_psd.isHermitian ?_ ?_ hBP_symm ?_
    · rw [hB_smul]
      simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
      norm_num
    · rw [hB_smul]
      simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
      norm_num
    · have hcomm : Bpinv * B = B * Bpinv := by
        rw [hB_smul]
        simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul, mul_comm]
      rwa [hcomm]
  have hVpinv : (G * Gᵀ).hermitianPseudoInverse = (1 / 25 : ℝ) • vecMulVec u u := by
    rw [← hermitianPseudoInverse_cfc_sqrt_mul_self hV_psd, hsqrt, hBpinv]
    simp only [Bpinv, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul]
    norm_num
  have hA : covSqrtLeftFactor G = A := by
    rw [covSqrtLeftFactor_eq_transpose, hsqrt, hBpinv, hG_eq]
    have hA_eq : A = vecMulVec u e := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, u, e, vecMulVec]
    rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hu, one_smul, smul_smul]
    norm_num
  have hR : covSqrtLeftNullProj G = R := by
    rw [covSqrtLeftNullProj_eq_transpose, hsqrt, hBpinv, hBP_eq]
  have hAR : covSqrtRightFactor G = AR := by
    rw [covSqrtRightFactor_eq_transpose, hsqrt, hBpinv, hGt_eq]
    have hAR_eq : AR = vecMulVec e u := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [AR, u, e, vecMulVec]
    rw [hAR_eq, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hu, one_smul, smul_smul]
    norm_num
  have hRR : covSqrtRightNullProj G = RR := by
    rw [covSqrtRightNullProj_eq_transpose, hVpinv, hGt_eq, hG_eq]
    have hmid : (5 : ℝ) • vecMulVec e u * ((1 / 25 : ℝ) • vecMulVec u u) *
        ((5 : ℝ) • vecMulVec u e) = vecMulVec e e := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hu, one_smul,
        smul_smul]
      norm_num
    rw [hmid]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RR, e, vecMulVec]
  have hrank : G.rank = 1 := by
    have ⟨hG1, _⟩ := covSqrt_real_two_three_rank_one_witness
    have hGt : G = (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        if i = 0 then (if j = 0 then 3 else if j = 2 then 4 else 0) else 0)ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hGt, rank_transpose, hG1]
  have hR_ne : R ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [R] at h11
  have hRR_ne : RR ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [RR] at h11
  refine ⟨hrank, hsqrt, hA, hR, hAR, hRR, hR_ne, hRR_ne, ?_, ?_⟩
  · simpa only [hA, hR] using covSqrtLeftFactor_mul_transpose_add G
  · simpa only [hAR, hRR] using covSqrtRightFactor_mul_transpose_add G

end Witnesses

end Matrix
