module

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# Restricted Low-Rank Matrix Approximation (Friedland–Torokhti Theory)

This module develops the variational geometry, closed-form Moore–Penrose truncated singular-value
estimator, and sharp spectral-gap uniqueness theory for restricted low-rank Frobenius matrix
approximation `min_{rank(W) ≤ r} ‖A - B * W * C‖_F` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), following
S. Friedland and A. Torokhti, *SIAM J. Matrix Anal. Appl.* 29(2), 656–659 (2007), together with
the classical unconstrained theory of C. Eckart and G. Young (1936) and L. Mirsky (1960):

1. **Left and right Moore–Penrose orthogonal projectors (`Matrix.leftRangeProj`,
   `Matrix.rightRowProj`)**: algebraic projector identities (`P_B = B * B.pinv`,
   `Q_C = C.pinv * C`), Hermiticity, idempotence, cancellation, rank preservation, full-rank
   trivialization, compact orthonormal singular-value formulas `P_B = U * Uᴴ`, `Q_C = V * Vᴴ`,
   and bridges to `Matrix.rangeProjector` over `ℝ` (`LowRankPreconditioning.lean`),
   `Submodule.starProjection` (`PrincipalPivot/Basic.lean`), PSD/Loewner bounds, and Borel
   measurability.
2. **Projected target and Pythagorean Frobenius decomposition (`Matrix.restrictedTarget`)**:
   orthogonal splitting `‖A - B * W * C‖_F^2 = ‖P_B A Q_C - B * W * C‖_F^2 + ‖A - P_B A Q_C‖_F^2`
   and automatic two-sided subspace invariance `P_B * Z * Q_C = Z` of every best rank-at-most-`r`
   Frobenius approximant `Z` of `P_B * A * Q_C`.
3. **Friedland–Torokhti estimator and fiber-minimal Frobenius norm
   (`Matrix.restrictedLowRankSol`)**: closed-form rank-at-most-`r` minimizer
   `B.pinv * (restrictedTarget A B C).truncatedSVD r * C.pinv`, lifting of arbitrary best
   rank-at-most-`r` approximants of `restrictedTarget A B C`, and fiber-wise Pythagorean norm
   minimization `‖W‖_F^2 = ‖B⁺ (B W C) C⁺‖_F^2 + ‖W - B⁺ (B W C) C⁺‖_F^2`.
4. **Restricted spectral-gap uniqueness (`Matrix.IsRestrictedSpectralGap`)**: global minimum-norm
   uniqueness of `restrictedLowRankSol` under
   `r = 0 ∨ IsRestrictedSpectralGap (restrictedTarget A B C) r`, and exact necessary-and-sufficient
   spectral-gap characterizations of both optimal-product uniqueness and fiber-minimal
   rank-at-most-`r` uniqueness for `1 ≤ r`.
5. **Sharpness on `Matrix (Fin 2) (Fin 2) ℝ`**: when the spectral gap fails (`A = B = I_2`,
   `C = \mathrm{diag}(1, 2)`, `r = 1`), distinct rank-`1` minimizers attain different Frobenius
   norms depending on singular-basis ordering, while `\mathrm{diag}(0, 1/2)` is the unique global
   minimum-norm rank-at-most-`1` minimizer under standard Lean axioms.

## Main declarations

- `Matrix.leftRangeProj`, `Matrix.rightRowProj`: left column-space and right row-space
  Moore–Penrose orthogonal projectors `B * B.pinv` and `C.pinv * C`.
- `Matrix.leftRangeProj_eq_rangeProjector`, `Matrix.rightRowProj_eq_rangeProjector_transpose`,
  `Matrix.toEuclideanLin_leftRangeProj`, `Matrix.toEuclideanLin_rightRowProj`,
  `Matrix.leftRangeProj_eq_of_range_eq`, `Matrix.rightRowProj_eq_of_ker_eq`,
  `Matrix.posSemidef_leftRangeProj`, `Matrix.posSemidef_rightRowProj`,
  `Matrix.leftRangeProj_le_one`, `Matrix.rightRowProj_le_one`,
  `Matrix.measurable_leftRangeProj`, `Matrix.measurable_rightRowProj`: canonical bridges to
  `Matrix.rangeProjector` and `Submodule.starProjection`, Loewner/PSD bounds, and measurability.
- `Matrix.leftRangeProj_eq_mul_conjTranspose_of_svd`,
  `Matrix.rightRowProj_eq_mul_conjTranspose_of_svd`: compact orthonormal SVD projector formulas.
- `Matrix.restrictedTarget`, `Matrix.frobenius_norm_sub_mul_mul_sq_eq`,
  `Matrix.frobenius_norm_restrictedTarget_sub_sq_eq`,
  `Matrix.bestApprox_restrictedTarget_invariance`: projected target, Pythagorean decomposition,
  and automatic subspace invariance of best low-rank approximants.
- `Matrix.restrictedLowRankSol`, `Matrix.rank_restrictedLowRankSol_le`,
  `Matrix.mul_restrictedLowRankSol_mul`, `Matrix.frobenius_norm_sub_restrictedLowRankSol_le`,
  `Matrix.frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox`,
  `Matrix.frobenius_norm_sq_eq_pinv_mul_pinv_add`,
  `Matrix.frobenius_norm_pinv_mul_pinv_le_of_mul_eq`: Friedland–Torokhti estimator and fiber-wise
  minimum Frobenius norm.
- `Matrix.IsRestrictedSpectralGap`, `Matrix.eq_truncatedSVD_of_isRestrictedSpectralGap`,
  `Matrix.frobenius_norm_restrictedLowRankSol_le_of_gap`, `Matrix.eq_restrictedLowRankSol_of_gap`,
  `Matrix.exists_ne_bestApprox_of_not_isRestrictedSpectralGap`,
  `Matrix.existsUnique_optimal_product_iff_isRestrictedSpectralGap`,
  `Matrix.existsUnique_fiberMinimal_iff_isRestrictedSpectralGap`: sharp spectral-gap uniqueness.
- `Matrix.not_isRestrictedSpectralGap_fin_two_witness`,
  `Matrix.unique_minNorm_restrictedLowRank_fin_two_witness`: `2 × 2` sharpness witnesses.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Left and right Moore–Penrose orthogonal projectors -/

section Projectors

variable {𝕜 m n p q : Type*} [RCLike 𝕜]

/-- The left Moore–Penrose orthogonal projector `B * B.pinv : Matrix m m 𝕜` onto the column space
of `B : Matrix m p 𝕜`. -/
noncomputable def leftRangeProj [Fintype m] [Fintype p] (B : Matrix m p 𝕜) : Matrix m m 𝕜 :=
  B * B.pinv

/-- The right Moore–Penrose orthogonal projector `C.pinv * C : Matrix n n 𝕜` onto the row space
of `C : Matrix q n 𝕜`. -/
noncomputable def rightRowProj [Fintype q] [Fintype n] (C : Matrix q n 𝕜) : Matrix n n 𝕜 :=
  C.pinv * C

/-- Definitional expansion `B.leftRangeProj = B * B.pinv`. -/
theorem leftRangeProj_def [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    B.leftRangeProj = B * B.pinv := by rfl

/-- Definitional expansion `C.rightRowProj = C.pinv * C`. -/
theorem rightRowProj_def [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    C.rightRowProj = C.pinv * C := by rfl

private lemma leftRangeProj_conjTranspose_self [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    Cᴴ.leftRangeProj = C.rightRowProj := by
  rw [leftRangeProj_def, pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul C).eq,
    rightRowProj_def]

/-- The left range projector of the zero matrix is zero. -/
@[simp, grind =]
theorem leftRangeProj_zero [Fintype m] [Fintype p] :
    (0 : Matrix m p 𝕜).leftRangeProj = 0 := by
  rw [leftRangeProj_def, Matrix.zero_mul]

/-- The left range projector of the identity matrix is the identity matrix. -/
@[simp, grind =]
theorem leftRangeProj_one [Fintype m] [DecidableEq m] :
    (1 : Matrix m m 𝕜).leftRangeProj = 1 := by
  rw [leftRangeProj_def, pinv_one, Matrix.mul_one]

/-- The left range projector `B.leftRangeProj` is Hermitian. -/
@[simp]
theorem isHermitian_leftRangeProj [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    (B.leftRangeProj).IsHermitian :=
  isHermitian_mul_pinv B

/-- Conjugate transposition fixes `B.leftRangeProj`. -/
@[simp, grind =]
theorem leftRangeProj_conjTranspose [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    (B.leftRangeProj)ᴴ = B.leftRangeProj :=
  (isHermitian_leftRangeProj B).eq

/-- Over `ℝ`, matrix transposition fixes `B.leftRangeProj`. -/
@[simp, grind =]
theorem leftRangeProj_transpose [Fintype m] [Fintype p] (B : Matrix m p ℝ) :
    (B.leftRangeProj)ᵀ = B.leftRangeProj := by
  simpa using leftRangeProj_conjTranspose B

/-- Idempotence of the left range projector:
`B.leftRangeProj * B.leftRangeProj = B.leftRangeProj`. -/
@[simp, grind =]
theorem leftRangeProj_mul_self [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    B.leftRangeProj * B.leftRangeProj = B.leftRangeProj := by
  rw [leftRangeProj_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Left absorption of `B` by its column-space projector: `B.leftRangeProj * B = B`. -/
@[simp, grind =]
theorem leftRangeProj_mul_cancel [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    B.leftRangeProj * B = B :=
  mul_pinv_mul_self B

/-- Right absorption of `B.leftRangeProj` by `B.pinv`: `B.pinv * B.leftRangeProj = B.pinv`. -/
@[simp, grind =]
theorem pinv_mul_leftRangeProj [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    B.pinv * B.leftRangeProj = B.pinv := by
  rw [leftRangeProj_def, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- The left range projector `B.leftRangeProj` has the same rank as `B`. -/
@[simp, grind =]
theorem rank_leftRangeProj [Fintype m] [Fintype p] (B : Matrix m p 𝕜) :
    (B.leftRangeProj).rank = B.rank :=
  (isMoorePenroseInverse_pinv B).isInnerInverse.rank_mul_left

/-- When `B : Matrix m p 𝕜` has full row rank `Fintype.card m`, `B.leftRangeProj = 1`. -/
theorem leftRangeProj_eq_one_of_rank_eq_card [Fintype m] [DecidableEq m] [Fintype p]
    {B : Matrix m p 𝕜} (hB : B.rank = Fintype.card m) :
    B.leftRangeProj = 1 := by
  have hu : IsUnit (B * Bᴴ) := (isUnit_self_mul_conjTranspose_iff_rank_eq_card B).mpr hB
  have hinj : Function.Injective B.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mp hu
  have hdet : IsUnit (B * Bᴴ).det := (isUnit_iff_isUnit_det _).mp hu
  rw [leftRangeProj_def, pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc,
    (B * Bᴴ).mul_nonsing_inv hdet]

/-- The right row projector of the zero matrix is zero. -/
@[simp, grind =]
theorem rightRowProj_zero [Fintype q] [Fintype n] :
    (0 : Matrix q n 𝕜).rightRowProj = 0 := by
  rw [rightRowProj_def, pinv_zero, Matrix.zero_mul]

/-- The right row projector of the identity matrix is the identity matrix. -/
@[simp, grind =]
theorem rightRowProj_one [Fintype n] [DecidableEq n] :
    (1 : Matrix n n 𝕜).rightRowProj = 1 := by
  rw [rightRowProj_def, pinv_one, Matrix.mul_one]

/-- The right row projector `C.rightRowProj` is Hermitian. -/
@[simp]
theorem isHermitian_rightRowProj [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    (C.rightRowProj).IsHermitian :=
  isHermitian_pinv_mul C

/-- Conjugate transposition fixes `C.rightRowProj`. -/
@[simp, grind =]
theorem rightRowProj_conjTranspose [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    (C.rightRowProj)ᴴ = C.rightRowProj :=
  (isHermitian_rightRowProj C).eq

/-- Over `ℝ`, matrix transposition fixes `C.rightRowProj`. -/
@[simp, grind =]
theorem rightRowProj_transpose [Fintype q] [Fintype n] (C : Matrix q n ℝ) :
    (C.rightRowProj)ᵀ = C.rightRowProj := by
  simpa using rightRowProj_conjTranspose C

/-- Idempotence of the right row projector: `C.rightRowProj * C.rightRowProj = C.rightRowProj`. -/
@[simp, grind =]
theorem rightRowProj_mul_self [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    C.rightRowProj * C.rightRowProj = C.rightRowProj := by
  rw [← leftRangeProj_conjTranspose_self, leftRangeProj_mul_self]

/-- Right absorption of `C` by its row-space projector: `C * C.rightRowProj = C`. -/
@[simp, grind =]
theorem mul_rightRowProj_cancel [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    C * C.rightRowProj = C := by
  rw [rightRowProj_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Left absorption of `C.rightRowProj` by `C.pinv`: `C.rightRowProj * C.pinv = C.pinv`. -/
@[simp, grind =]
theorem rightRowProj_mul_pinv [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    C.rightRowProj * C.pinv = C.pinv :=
  pinv_mul_self_mul_pinv C

/-- The right row projector `C.rightRowProj` has the same rank as `C`. -/
@[simp, grind =]
theorem rank_rightRowProj [Fintype q] [Fintype n] (C : Matrix q n 𝕜) :
    (C.rightRowProj).rank = C.rank :=
  (isMoorePenroseInverse_pinv C).isInnerInverse.rank_mul_right

/-- When `C : Matrix q n 𝕜` has full column rank `Fintype.card n`, `C.rightRowProj = 1`. -/
theorem rightRowProj_eq_one_of_rank_eq_card [Fintype q] [Fintype n] [DecidableEq n]
    {C : Matrix q n 𝕜} (hC : C.rank = Fintype.card n) :
    C.rightRowProj = 1 := by
  rw [← leftRangeProj_conjTranspose_self]
  exact leftRangeProj_eq_one_of_rank_eq_card (by rwa [rank_conjTranspose])

/-- **Compact SVD formula for `Matrix.leftRangeProj`.** If `B = U * \mathrm{diag}(σ) * Vᴴ` with
orthonormal columns `Uᴴ * U = 1`, `Vᴴ * V = 1` and strictly positive singular values `0 < σ i`,
then `B.leftRangeProj = U * Uᴴ`. -/
theorem leftRangeProj_eq_mul_conjTranspose_of_svd {k : Type*} [Fintype m] [Fintype p]
    [Fintype k] [DecidableEq k] {B : Matrix m p 𝕜} {U : Matrix m k 𝕜} {V : Matrix p k 𝕜}
    {σ : k → ℝ} (hB : B = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i) :
    B.leftRangeProj = U * Uᴴ := by
  let D : Matrix k k 𝕜 := diagonal (fun i ↦ (σ i : 𝕜))
  let Dinv : Matrix k k 𝕜 := diagonal (fun i ↦ ((σ i)⁻¹ : 𝕜))
  have hDD : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := k) (α := 𝕜) with i
    exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := k) (α := 𝕜) with i
    exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')
  let G : Matrix p m 𝕜 := V * Dinv * Uᴴ
  have hBG : B * G = U * Uᴴ := by
    calc B * G = U * D * (Vᴴ * V) * Dinv * Uᴴ := by
          subst hB; simp only [G, D, Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᴴ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc U D Dinv]
      _ = U * Uᴴ := by rw [hDD, Matrix.mul_one]
  have hGB : G * B = V * Vᴴ := by
    calc G * B = V * Dinv * (Uᴴ * U) * D * Vᴴ := by
          subst hB; simp only [G, D, Matrix.mul_assoc]
      _ = V * (Dinv * D) * Vᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc V Dinv D]
      _ = V * Vᴴ := by rw [hDinvD, Matrix.mul_one]
  have hMP : IsMoorePenroseInverse B G := by
    rw [isMoorePenroseInverse_iff, hBG, hGB]
    refine ⟨?_, ?_, isHermitian_mul_conjTranspose_self U,
      isHermitian_mul_conjTranspose_self V⟩
    · subst hB
      calc U * Uᴴ * (U * D * Vᴴ) = U * (Uᴴ * U) * D * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = U * D * Vᴴ := by rw [hU, Matrix.mul_one]
    · calc V * Vᴴ * G = V * (Vᴴ * V) * Dinv * Uᴴ := by simp only [G, Matrix.mul_assoc]
        _ = G := by rw [hV, Matrix.mul_one]
  rw [leftRangeProj_def, ← hMP.eq_pinv, hBG]

/-- **Compact SVD formula for `Matrix.rightRowProj`.** If `C = U * \mathrm{diag}(σ) * Vᴴ` with
orthonormal columns `Uᴴ * U = 1`, `Vᴴ * V = 1` and strictly positive singular values `0 < σ i`,
then `C.rightRowProj = V * Vᴴ`. -/
theorem rightRowProj_eq_mul_conjTranspose_of_svd {k : Type*} [Fintype q] [Fintype n]
    [Fintype k] [DecidableEq k] {C : Matrix q n 𝕜} {U : Matrix q k 𝕜} {V : Matrix n k 𝕜}
    {σ : k → ℝ} (hC : C = U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hσ : ∀ i, 0 < σ i) :
    C.rightRowProj = V * Vᴴ := by
  rw [← leftRangeProj_conjTranspose_self]
  refine leftRangeProj_eq_mul_conjTranspose_of_svd ?_ hV hU hσ
  rw [hC, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagonal]
  · simp [diagonal, hij, Ne.symm hij]

/-- Bridge from `Matrix.leftRangeProj` over `ℝ` to `Matrix.rangeProjector`
(`LowRankPreconditioning.lean`). -/
theorem leftRangeProj_eq_rangeProjector [Fintype m] [Fintype p] (B : Matrix m p ℝ) :
    B.leftRangeProj = B.rangeProjector := by
  rw [leftRangeProj_def, rangeProjector_def]

/-- Bridge from `Matrix.rightRowProj` over `ℝ` to `Cᵀ.rangeProjector`
(`LowRankPreconditioning.lean`). -/
theorem rightRowProj_eq_rangeProjector_transpose [Fintype q] [Fintype n] (C : Matrix q n ℝ) :
    C.rightRowProj = Cᵀ.rangeProjector := by
  rw [← leftRangeProj_conjTranspose_self, conjTranspose_eq_transpose_of_trivial,
    leftRangeProj_eq_rangeProjector]

/-- Bridge to `Submodule.starProjection` (`PrincipalPivot/Basic.lean`): `B.leftRangeProj` acts
on Euclidean space as orthogonal projection onto `LinearMap.range B.toEuclideanLin`. -/
theorem toEuclideanLin_leftRangeProj [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (B : Matrix m p 𝕜) :
    B.leftRangeProj.toEuclideanLin = (LinearMap.range B.toEuclideanLin).starProjection := by
  rw [leftRangeProj_def, toEuclideanLin_mul_pinv_eq_starProjection]

/-- Bridge to `Submodule.starProjection` (`PrincipalPivot/Basic.lean`): `C.rightRowProj` acts on
Euclidean space as orthogonal projection onto the row space `LinearMap.range Cᴴ.toEuclideanLin`. -/
theorem toEuclideanLin_rightRowProj [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n]
    (C : Matrix q n 𝕜) :
    C.rightRowProj.toEuclideanLin = (LinearMap.range Cᴴ.toEuclideanLin).starProjection := by
  rw [rightRowProj_def, toEuclideanLin_pinv_mul_eq_starProjection]

/-- Equal column ranges determine the same left range projector (`PrincipalPivot/Basic.lean`). -/
theorem leftRangeProj_eq_of_range_eq [Fintype m] [Fintype p] {k : Type*} [Fintype k]
    {B₁ : Matrix m p 𝕜} {B₂ : Matrix m k 𝕜}
    (h : LinearMap.range B₁.mulVecLin = LinearMap.range B₂.mulVecLin) :
    B₁.leftRangeProj = B₂.leftRangeProj :=
  mul_pinv_eq_of_range_eq h

/-- Equal kernels determine the same right row projector (`PrincipalPivot/Basic.lean`). -/
theorem rightRowProj_eq_of_ker_eq [Fintype q] [Fintype n] {k : Type*} [Fintype k]
    {C₁ : Matrix q n 𝕜} {C₂ : Matrix k n 𝕜}
    (h : LinearMap.ker C₁.mulVecLin = LinearMap.ker C₂.mulVecLin) :
    C₁.rightRowProj = C₂.rightRowProj :=
  pinv_mul_eq_of_ker_eq h

/-- Over `ℝ`, `B.leftRangeProj` is positive semidefinite (`LowRankPreconditioning.lean`). -/
theorem posSemidef_leftRangeProj [Fintype m] [Fintype p] (B : Matrix m p ℝ) :
    B.leftRangeProj.PosSemidef := by
  rw [leftRangeProj_eq_rangeProjector]
  exact posSemidef_rangeProjector B

/-- Over `ℝ`, `C.rightRowProj` is positive semidefinite (`LowRankPreconditioning.lean`). -/
theorem posSemidef_rightRowProj [Fintype q] [Fintype n] (C : Matrix q n ℝ) :
    C.rightRowProj.PosSemidef := by
  rw [rightRowProj_eq_rangeProjector_transpose]
  exact posSemidef_rangeProjector Cᵀ

open scoped MatrixOrder in
/-- Over `ℝ`, Loewner contraction bound `B.leftRangeProj ≤ 1` (`LowRankPreconditioning.lean`). -/
theorem leftRangeProj_le_one [Fintype m] [DecidableEq m] [Fintype p] (B : Matrix m p ℝ) :
    B.leftRangeProj ≤ 1 := by
  rw [leftRangeProj_eq_rangeProjector]
  exact rangeProjector_le_one B

open scoped MatrixOrder in
/-- Over `ℝ`, Loewner contraction bound `C.rightRowProj ≤ 1` (`LowRankPreconditioning.lean`). -/
theorem rightRowProj_le_one [Fintype q] [Fintype n] [DecidableEq n] (C : Matrix q n ℝ) :
    C.rightRowProj ≤ 1 := by
  rw [rightRowProj_eq_rangeProjector_transpose]
  exact rangeProjector_le_one Cᵀ

/-- Borel measurability of `Matrix.leftRangeProj` over `ℝ` (`LowRankPreconditioning.lean`). -/
@[fun_prop]
theorem measurable_leftRangeProj {m p : ℕ} :
    Measurable
      (Matrix.leftRangeProj : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  simpa only [show (Matrix.leftRangeProj : Matrix (Fin m) (Fin p) ℝ → Matrix (Fin m) (Fin m) ℝ) =
      Matrix.rangeProjector from funext leftRangeProj_eq_rangeProjector] using
    measurable_rangeProjector

/-- Borel measurability of `Matrix.rightRowProj` over `ℝ` (`LowRankPreconditioning.lean`). -/
@[fun_prop]
theorem measurable_rightRowProj {q n : ℕ} :
    Measurable
      (Matrix.rightRowProj : Matrix (Fin q) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have htr : Measurable
      (Matrix.transpose : Matrix (Fin q) (Fin n) ℝ → Matrix (Fin n) (Fin q) ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hfun : (Matrix.rightRowProj : Matrix (Fin q) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun C ↦ Cᵀ.rangeProjector := funext rightRowProj_eq_rangeProjector_transpose
  rw [hfun]
  exact measurable_rangeProjector.comp htr

end Projectors

/-! ### 2. Projected target and Pythagorean Frobenius decomposition -/

section ProjectedTarget

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The two-sided projected target matrix `B.leftRangeProj * A * C.rightRowProj : Matrix m n 𝕜`
isolating the component of `A` in `\mathrm{range}(B) ⊗ \mathrm{row}(C)`. -/
noncomputable def restrictedTarget (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) : Matrix m n 𝕜 :=
  B.leftRangeProj * A * C.rightRowProj

/-- Definitional expansion of `Matrix.restrictedTarget`. -/
theorem restrictedTarget_def (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (C : Matrix q n 𝕜) :
    restrictedTarget A B C = B.leftRangeProj * A * C.rightRowProj := by rfl

/-- Left invariance of `restrictedTarget` under `B.leftRangeProj`. -/
@[simp, grind =]
theorem leftRangeProj_mul_restrictedTarget (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) :
    B.leftRangeProj * restrictedTarget A B C = restrictedTarget A B C := by
  rw [restrictedTarget_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, leftRangeProj_mul_self]

/-- Right invariance of `restrictedTarget` under `C.rightRowProj`. -/
@[simp, grind =]
theorem restrictedTarget_mul_rightRowProj (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) :
    restrictedTarget A B C * C.rightRowProj = restrictedTarget A B C := by
  rw [restrictedTarget_def, Matrix.mul_assoc, rightRowProj_mul_self]

/-- When `B = 1`, `restrictedTarget A 1 C` reduces to `A * C.rightRowProj`. -/
@[simp, grind =]
theorem restrictedTarget_one_left [DecidableEq m] (A : Matrix m n 𝕜) (C : Matrix q n 𝕜) :
    restrictedTarget A (1 : Matrix m m 𝕜) C = A * C.rightRowProj := by
  rw [restrictedTarget_def, leftRangeProj_one, Matrix.one_mul]

/-- When `C = 1`, `restrictedTarget A B 1` reduces to `B.leftRangeProj * A`. -/
@[simp, grind =]
theorem restrictedTarget_one_right [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    restrictedTarget A B (1 : Matrix n n 𝕜) = B.leftRangeProj * A := by
  rw [restrictedTarget_def, rightRowProj_one, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of a matrix equals the real part of `\mathrm{tr}(Xᴴ * X)`. -/
theorem frobenius_norm_sq_eq_trace_conjTranspose_mul (X : Matrix m n 𝕜) :
    ‖X‖ ^ 2 = RCLike.re (Xᴴ * X).trace := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜) X, frobenius_inner_eq_trace_conjTranspose_mul]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_sub_proj_eq_zero {X : Matrix m n 𝕜} (Y : Matrix m n 𝕜)
    (B : Matrix m p 𝕜) (C : Matrix q n 𝕜)
    (hX : B.leftRangeProj * X * C.rightRowProj = X) :
    ⟪X, Y - B.leftRangeProj * Y * C.rightRowProj⟫_𝕜 = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_sub, trace_sub]
  have htr : (Xᴴ * (B.leftRangeProj * Y * C.rightRowProj)).trace = (Xᴴ * Y).trace := by
    calc (Xᴴ * (B.leftRangeProj * Y * C.rightRowProj)).trace
        = ((Xᴴ * B.leftRangeProj * Y) * C.rightRowProj).trace := by
            simp only [Matrix.mul_assoc]
      _ = (C.rightRowProj * (Xᴴ * B.leftRangeProj * Y)).trace := trace_mul_comm _ _
      _ = ((C.rightRowProj * Xᴴ * B.leftRangeProj) * Y).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((B.leftRangeProj * X * C.rightRowProj)ᴴ * Y).trace := by
            simp only [conjTranspose_mul, leftRangeProj_conjTranspose,
              rightRowProj_conjTranspose, Matrix.mul_assoc]
      _ = (Xᴴ * Y).trace := by rw [hX]
  rw [htr, sub_self]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition for restricted approximation.** For all `A`, `B`, `C`,
and `W`, `‖A - B * W * C‖_F^2 = ‖restrictedTarget A B C - B * W * C‖_F^2 +
‖A - restrictedTarget A B C‖_F^2`. -/
theorem frobenius_norm_sub_mul_mul_sq_eq (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) (W : Matrix p q 𝕜) :
    ‖A - B * W * C‖ ^ 2 =
      ‖restrictedTarget A B C - B * W * C‖ ^ 2 + ‖A - restrictedTarget A B C‖ ^ 2 := by
  let X := restrictedTarget A B C - B * W * C
  have hX : B.leftRangeProj * X * C.rightRowProj = X := by
    simp only [X, Matrix.mul_sub, Matrix.sub_mul, leftRangeProj_mul_restrictedTarget,
      restrictedTarget_mul_rightRowProj]
    congr 1
    calc B.leftRangeProj * (B * W * C) * C.rightRowProj
        = (B.leftRangeProj * B) * W * (C * C.rightRowProj) := by simp only [Matrix.mul_assoc]
      _ = B * W * C := by rw [leftRangeProj_mul_cancel, mul_rightRowProj_cancel]
  have hsplit : A - B * W * C = X + (A - restrictedTarget A B C) := by simp [X]
  have horth : ⟪X, A - restrictedTarget A B C⟫_𝕜 = 0 :=
    frobenius_inner_sub_proj_eq_zero A B C hX
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition against `B.leftRangeProj * Z * C.rightRowProj`.** -/
theorem frobenius_norm_restrictedTarget_sub_sq_eq (A Z : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) :
    ‖restrictedTarget A B C - Z‖ ^ 2 =
      ‖restrictedTarget A B C - B.leftRangeProj * Z * C.rightRowProj‖ ^ 2 +
        ‖Z - B.leftRangeProj * Z * C.rightRowProj‖ ^ 2 := by
  let X := restrictedTarget A B C - B.leftRangeProj * Z * C.rightRowProj
  have hX : B.leftRangeProj * X * C.rightRowProj = X := by
    simp only [X, Matrix.mul_sub, Matrix.sub_mul, leftRangeProj_mul_restrictedTarget,
      restrictedTarget_mul_rightRowProj]
    congr 1
    calc B.leftRangeProj * (B.leftRangeProj * Z * C.rightRowProj) * C.rightRowProj
        = (B.leftRangeProj * B.leftRangeProj) * Z * (C.rightRowProj * C.rightRowProj) := by
            simp only [Matrix.mul_assoc]
      _ = B.leftRangeProj * Z * C.rightRowProj := by
            rw [leftRangeProj_mul_self, rightRowProj_mul_self]
  have hsplit : restrictedTarget A B C - Z =
      X + -(Z - B.leftRangeProj * Z * C.rightRowProj) := by
    simp only [X, neg_sub]
    abel
  have horth : ⟪X, -(Z - B.leftRangeProj * Z * C.rightRowProj)⟫_𝕜 = 0 := by
    rw [inner_neg_right, frobenius_inner_sub_proj_eq_zero Z B C hX, neg_zero]
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    norm_neg, ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- **Automatic two-sided subspace invariance of every best rank-`≤ r` Frobenius approximant** of
`restrictedTarget A B C`. -/
theorem bestApprox_restrictedTarget_invariance {A Z : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {C : Matrix q n 𝕜} {r : ℕ} (hZ : Z.rank ≤ r)
    (hmin : ∀ Z' : Matrix m n 𝕜, Z'.rank ≤ r →
      ‖restrictedTarget A B C - Z‖ ≤ ‖restrictedTarget A B C - Z'‖) :
    B.leftRangeProj * Z * C.rightRowProj = Z ∧
      B.leftRangeProj * Z = Z ∧
      Z * C.rightRowProj = Z ∧
      B * (B.pinv * Z * C.pinv) * C = Z := by
  let Z₀ := B.leftRangeProj * Z * C.rightRowProj
  have hZ₀ : Z₀.rank ≤ r :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZ)
  have hle : ‖restrictedTarget A B C - Z‖ ^ 2 ≤ ‖restrictedTarget A B C - Z₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin Z₀ hZ₀) 2
  rw [frobenius_norm_restrictedTarget_sub_sq_eq A Z B C] at hle
  have hzero : ‖Z - Z₀‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (Z - Z₀)]) (norm_nonneg _)
  have h0 : B.leftRangeProj * Z * C.rightRowProj = Z :=
    (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  have hL : B.leftRangeProj * Z = Z := by
    calc B.leftRangeProj * Z = B.leftRangeProj * (B.leftRangeProj * Z * C.rightRowProj) :=
          congrArg (B.leftRangeProj * ·) h0.symm
      _ = (B.leftRangeProj * B.leftRangeProj) * Z * C.rightRowProj := by
          simp only [Matrix.mul_assoc]
      _ = Z := by rw [leftRangeProj_mul_self, h0]
  have hR : Z * C.rightRowProj = Z := by
    calc Z * C.rightRowProj = (B.leftRangeProj * Z * C.rightRowProj) * C.rightRowProj :=
          congrArg (· * C.rightRowProj) h0.symm
      _ = B.leftRangeProj * Z * (C.rightRowProj * C.rightRowProj) := by
          simp only [Matrix.mul_assoc]
      _ = Z := by rw [rightRowProj_mul_self, h0]
  have hfact : B * (B.pinv * Z * C.pinv) * C = Z := by
    calc B * (B.pinv * Z * C.pinv) * C
        = (B * B.pinv) * Z * (C.pinv * C) := by simp only [Matrix.mul_assoc]
      _ = Z := h0
  exact ⟨h0, hL, hR, hfact⟩

end ProjectedTarget

/-! ### 3. Friedland–Torokhti closed-form estimator and fiber-minimal Frobenius norm -/

section Estimator

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

open scoped Matrix.Norms.Frobenius in
/-- **Generalized Friedland–Torokhti lifting.** For any rank-at-most-`r` best Frobenius approximant
`Z` of `restrictedTarget A B C`, the lifted matrix `W₀ := B.pinv * Z * C.pinv` has rank at most
`r`, satisfies `B * W₀ * C = Z`, and globally minimizes `‖A - B * W * C‖_F` over `{W | W.rank ≤ r}`.
-/
theorem frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) {Z : Matrix m n 𝕜} {r : ℕ} (hZ : Z.rank ≤ r)
    (hmin : ∀ Z' : Matrix m n 𝕜, Z'.rank ≤ r →
      ‖restrictedTarget A B C - Z‖ ≤ ‖restrictedTarget A B C - Z'‖) :
    (B.pinv * Z * C.pinv).rank ≤ r ∧
      B * (B.pinv * Z * C.pinv) * C = Z ∧
      ∀ W : Matrix p q 𝕜, W.rank ≤ r →
        ‖A - B * (B.pinv * Z * C.pinv) * C‖ ≤ ‖A - B * W * C‖ := by
  have hfact := (bestApprox_restrictedTarget_invariance hZ hmin).2.2.2
  refine ⟨(rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZ), hfact, fun W hW ↦ ?_⟩
  have hBWC : (B * W * C).rank ≤ r :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hW)
  have hle : ‖restrictedTarget A B C - Z‖ ^ 2 ≤ ‖restrictedTarget A B C - B * W * C‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin (B * W * C) hBWC) 2
  have hsq : ‖A - B * (B.pinv * Z * C.pinv) * C‖ ^ 2 ≤ ‖A - B * W * C‖ ^ 2 := by
    rw [frobenius_norm_sub_mul_mul_sq_eq A B C (B.pinv * Z * C.pinv),
      frobenius_norm_sub_mul_mul_sq_eq A B C W, hfact]
    linarith
  nlinarith [norm_nonneg (A - B * (B.pinv * Z * C.pinv) * C), norm_nonneg (A - B * W * C)]

/-- The **Friedland–Torokhti closed-form restricted low-rank estimator**
`B.pinv * (restrictedTarget A B C).truncatedSVD r * C.pinv : Matrix p q 𝕜`. -/
noncomputable def restrictedLowRankSol [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) (r : ℕ) : Matrix p q 𝕜 :=
  B.pinv * (restrictedTarget A B C).truncatedSVD r * C.pinv

/-- Definitional expansion of `Matrix.restrictedLowRankSol`. -/
theorem restrictedLowRankSol_def [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) (r : ℕ) :
    restrictedLowRankSol A B C r =
      B.pinv * (restrictedTarget A B C).truncatedSVD r * C.pinv := by rfl

/-- `restrictedLowRankSol A B C r` has rank at most `r`. -/
theorem rank_restrictedLowRankSol_le [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) (r : ℕ) :
    (restrictedLowRankSol A B C r).rank ≤ r :=
  (rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans ((restrictedTarget A B C).rank_truncatedSVD_le r))

/-- Two-sided multiplication by `B` and `C` sends `restrictedLowRankSol A B C r` to
`(restrictedTarget A B C).truncatedSVD r`. -/
@[simp, grind =]
theorem mul_restrictedLowRankSol_mul [DecidableEq n] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜) (r : ℕ) :
    B * restrictedLowRankSol A B C r * C = (restrictedTarget A B C).truncatedSVD r := by
  open scoped Matrix.Norms.Frobenius in
  exact (frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox A B C
    ((restrictedTarget A B C).rank_truncatedSVD_le r) fun _ hZ' ↦
      PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le
        (restrictedTarget A B C) hZ').2.1

open scoped Matrix.Norms.Frobenius in
/-- **Friedland–Torokhti global Frobenius optimality.** For every `W : Matrix p q 𝕜` of rank at
most `r`, `‖A - B * restrictedLowRankSol A B C r * C‖_F ≤ ‖A - B * W * C‖_F`. -/
theorem frobenius_norm_sub_restrictedLowRankSol_le [DecidableEq n] (A : Matrix m n 𝕜)
    (B : Matrix m p 𝕜) (C : Matrix q n 𝕜) {W : Matrix p q 𝕜} {r : ℕ} (hW : W.rank ≤ r) :
    ‖A - B * restrictedLowRankSol A B C r * C‖ ≤ ‖A - B * W * C‖ :=
  (frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox A B C
    ((restrictedTarget A B C).rank_truncatedSVD_le r) fun _ hZ' ↦
      PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le
        (restrictedTarget A B C) hZ').2.2 W hW

/-- Projecting `W` onto `\mathrm{row}(B) ⊗ \mathrm{range}(C)` equals
`B.pinv * (B * W * C) * C.pinv`. -/
@[simp, grind =]
theorem rightRowProj_mul_mul_leftRangeProj (B : Matrix m p 𝕜) (W : Matrix p q 𝕜)
    (C : Matrix q n 𝕜) :
    B.rightRowProj * W * C.leftRangeProj = B.pinv * (B * W * C) * C.pinv := by
  simp only [rightRowProj_def, leftRangeProj_def, Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- **Fiber-wise Pythagorean Frobenius identity.** Every parameter matrix `W : Matrix p q 𝕜`
splits orthogonally into its fiber-minimal representative `B.pinv * (B * W * C) * C.pinv` and the
null-fiber residual `W - B.pinv * (B * W * C) * C.pinv`. -/
theorem frobenius_norm_sq_eq_pinv_mul_pinv_add (B : Matrix m p 𝕜) (W : Matrix p q 𝕜)
    (C : Matrix q n 𝕜) :
    ‖W‖ ^ 2 =
      ‖B.pinv * (B * W * C) * C.pinv‖ ^ 2 + ‖W - B.pinv * (B * W * C) * C.pinv‖ ^ 2 := by
  have hpB : B.pinv.leftRangeProj = B.rightRowProj := by
    rw [leftRangeProj_def, pinv_pinv, rightRowProj_def]
  have hpC : C.pinv.rightRowProj = C.leftRangeProj := by
    rw [rightRowProj_def, pinv_pinv, leftRangeProj_def]
  let X := B.pinv.leftRangeProj * W * C.pinv.rightRowProj
  have hXeq : X = B.pinv * (B * W * C) * C.pinv := by
    rw [← rightRowProj_mul_mul_leftRangeProj, ← hpB, ← hpC]
  have hX : B.pinv.leftRangeProj * X * C.pinv.rightRowProj = X := by
    calc B.pinv.leftRangeProj * X * C.pinv.rightRowProj
        = (B.pinv.leftRangeProj * B.pinv.leftRangeProj) * W *
            (C.pinv.rightRowProj * C.pinv.rightRowProj) := by simp only [X, Matrix.mul_assoc]
      _ = X := by rw [leftRangeProj_mul_self, rightRowProj_mul_self]
  have hsplit : W = X + (W - X) := by abel
  have horth : ⟪X, W - X⟫_𝕜 = 0 := frobenius_inner_sub_proj_eq_zero W B.pinv C.pinv hX
  rw [← hXeq]
  conv_lhs => rw [hsplit]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- **Fiber-wise minimum Frobenius norm.** Among all `W` satisfying `B * W * C = Z`, the matrix
`B.pinv * Z * C.pinv` uniquely minimizes `‖W‖_F`. -/
theorem frobenius_norm_pinv_mul_pinv_le_of_mul_eq {B : Matrix m p 𝕜} {W : Matrix p q 𝕜}
    {C : Matrix q n 𝕜} {Z : Matrix m n 𝕜} (hW : B * W * C = Z) :
    ‖B.pinv * Z * C.pinv‖ ≤ ‖W‖ ∧
      (‖W‖ ≤ ‖B.pinv * Z * C.pinv‖ ↔ W = B.pinv * Z * C.pinv) := by
  have hpyth := frobenius_norm_sq_eq_pinv_mul_pinv_add B W C
  rw [hW] at hpyth
  have hle : ‖B.pinv * Z * C.pinv‖ ≤ ‖W‖ := by
    nlinarith [sq_nonneg ‖W - B.pinv * Z * C.pinv‖, norm_nonneg (B.pinv * Z * C.pinv),
      norm_nonneg W]
  refine ⟨hle, ⟨fun hle' ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
  have heq : ‖W‖ = ‖B.pinv * Z * C.pinv‖ := le_antisymm hle' hle
  rw [heq] at hpyth
  have hzero : ‖W - B.pinv * Z * C.pinv‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (W - B.pinv * Z * C.pinv)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end Estimator

/-! ### 4. Spectral-gap condition and sharp product/fiber uniqueness -/

section SpectralGap

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
  [Fintype p] [Fintype q]

/-- The **restricted spectral-gap condition** at target rank `r` for `M : Matrix m n 𝕜`: either
`M.rank ≤ r` (so `M` is approximated with zero error by itself) or `1 ≤ r < M.rank` with a strict
singular-value gap `σ_r(M) < σ_{r - 1}(M)`. -/
def IsRestrictedSpectralGap (M : Matrix m n 𝕜) (r : ℕ) : Prop :=
  M.rank ≤ r ∨
    (1 ≤ r ∧ r < M.rank ∧
      (toEuclideanLin M).singularValues r < (toEuclideanLin M).singularValues (r - 1))

/-- Characterization of `Matrix.IsRestrictedSpectralGap`. -/
@[simp, grind =]
theorem isRestrictedSpectralGap_iff {M : Matrix m n 𝕜} {r : ℕ} :
    IsRestrictedSpectralGap M r ↔
      M.rank ≤ r ∨
        (1 ≤ r ∧ r < M.rank ∧
          (toEuclideanLin M).singularValues r < (toEuclideanLin M).singularValues (r - 1)) :=
  Iff.rfl

open scoped Matrix.Norms.Frobenius in
/-- Under `r = 0 ∨ IsRestrictedSpectralGap M r`, `M.truncatedSVD r` is the unique matrix of rank at
most `r` attaining minimal Frobenius distance to `M`. -/
theorem eq_truncatedSVD_of_isRestrictedSpectralGap (M : Matrix m n 𝕜) {Z : Matrix m n 𝕜} {r : ℕ}
    (hgap : r = 0 ∨ IsRestrictedSpectralGap M r) (hZ : Z.rank ≤ r)
    (hF : ‖M - Z‖ ≤ ‖M - M.truncatedSVD r‖) :
    Z = M.truncatedSVD r := by
  rcases hgap with rfl | hM | ⟨hr, _, hlt⟩
  · exact PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le' M (Or.inl rfl) hZ hF
  · have htr : M.truncatedSVD r = M := PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le hM
    rw [htr, sub_self, norm_zero] at hF
    have h0 : M - Z = 0 := norm_eq_zero.mp (le_antisymm hF (norm_nonneg _))
    rw [htr, sub_eq_zero.mp h0]
  · exact PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le M hr hlt hZ hF

open scoped Matrix.Norms.Frobenius in
private lemma mul_eq_truncatedSVD_of_gap {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {C : Matrix q n 𝕜} {W : Matrix p q 𝕜} {r : ℕ}
    (hgap : r = 0 ∨ IsRestrictedSpectralGap (restrictedTarget A B C) r)
    (hW : W.rank ≤ r)
    (hmin : ∀ W' : Matrix p q 𝕜, W'.rank ≤ r → ‖A - B * W * C‖ ≤ ‖A - B * W' * C‖) :
    B * W * C = (restrictedTarget A B C).truncatedSVD r := by
  let M := restrictedTarget A B C
  have hle := pow_le_pow_left₀ (norm_nonneg _)
    (hmin (restrictedLowRankSol A B C r) (rank_restrictedLowRankSol_le A B C r)) 2
  rw [frobenius_norm_sub_mul_mul_sq_eq A B C W,
    frobenius_norm_sub_mul_mul_sq_eq A B C (restrictedLowRankSol A B C r),
    mul_restrictedLowRankSol_mul] at hle
  have hF : ‖M - B * W * C‖ ≤ ‖M - M.truncatedSVD r‖ := by
    nlinarith [norm_nonneg (M - B * W * C), norm_nonneg (M - M.truncatedSVD r)]
  exact eq_truncatedSVD_of_isRestrictedSpectralGap M hgap
    ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hW)) hF

open scoped Matrix.Norms.Frobenius in
/-- **Strict global minimum-norm dominance of `restrictedLowRankSol` under spectral gap.** Under
`r = 0 ∨ IsRestrictedSpectralGap (restrictedTarget A B C) r`, every rank-at-most-`r` residual
minimizer `W` satisfies `‖restrictedLowRankSol A B C r‖_F ≤ ‖W‖_F`, with strict inequality
whenever `W ≠ restrictedLowRankSol A B C r`. -/
theorem frobenius_norm_restrictedLowRankSol_le_of_gap {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {C : Matrix q n 𝕜} {W : Matrix p q 𝕜} {r : ℕ}
    (hgap : r = 0 ∨ IsRestrictedSpectralGap (restrictedTarget A B C) r)
    (hW : W.rank ≤ r)
    (hmin : ∀ W' : Matrix p q 𝕜, W'.rank ≤ r → ‖A - B * W * C‖ ≤ ‖A - B * W' * C‖) :
    ‖restrictedLowRankSol A B C r‖ ≤ ‖W‖ ∧
      (W ≠ restrictedLowRankSol A B C r → ‖restrictedLowRankSol A B C r‖ < ‖W‖) := by
  have hprod := mul_eq_truncatedSVD_of_gap hgap hW hmin
  have hfib := frobenius_norm_pinv_mul_pinv_le_of_mul_eq hprod
  rw [← restrictedLowRankSol_def] at hfib
  exact ⟨hfib.1, fun hne ↦ lt_of_le_of_ne hfib.1 fun heq ↦ hne (hfib.2.mp heq.symm.le)⟩

open scoped Matrix.Norms.Frobenius in
/-- **Global minimum-norm uniqueness of `restrictedLowRankSol` under spectral gap.** Under
`r = 0 ∨ IsRestrictedSpectralGap (restrictedTarget A B C) r`, any minimum-Frobenius-norm element of
`argmin_{rank(W) ≤ r} ‖A - B * W * C‖_F` equals `restrictedLowRankSol A B C r`. -/
theorem eq_restrictedLowRankSol_of_gap {A : Matrix m n 𝕜} {B : Matrix m p 𝕜} {C : Matrix q n 𝕜}
    {W : Matrix p q 𝕜} {r : ℕ}
    (hgap : r = 0 ∨ IsRestrictedSpectralGap (restrictedTarget A B C) r)
    (hW : W.rank ≤ r)
    (hmin : ∀ W' : Matrix p q 𝕜, W'.rank ≤ r → ‖A - B * W * C‖ ≤ ‖A - B * W' * C‖)
    (hnorm : ∀ W' : Matrix p q 𝕜, W'.rank ≤ r →
      (∀ W'' : Matrix p q 𝕜, W''.rank ≤ r → ‖A - B * W' * C‖ ≤ ‖A - B * W'' * C‖) →
      ‖W‖ ≤ ‖W'‖) :
    W = restrictedLowRankSol A B C r := by
  have hprod := mul_eq_truncatedSVD_of_gap hgap hW hmin
  have hfib := frobenius_norm_pinv_mul_pinv_le_of_mul_eq hprod
  rw [← restrictedLowRankSol_def] at hfib
  exact hfib.2.mp (hnorm (restrictedLowRankSol A B C r) (rank_restrictedLowRankSol_le A B C r)
    fun _ hW'' ↦ frobenius_norm_sub_restrictedLowRankSol_le A B C hW'')

open scoped Matrix.Norms.Frobenius in
/-- **Non-uniqueness when the spectral gap fails (`1 ≤ r`).** If `1 ≤ r` and
`¬ IsRestrictedSpectralGap M r`, there exist two distinct rank-at-most-`r` matrices `Z₁ ≠ Z₂`
both attaining minimal Frobenius distance to `M`. -/
theorem exists_ne_bestApprox_of_not_isRestrictedSpectralGap {M : Matrix m n 𝕜} {r : ℕ}
    (hr : 1 ≤ r) (hngap : ¬ IsRestrictedSpectralGap M r) :
    ∃ Z₁ Z₂ : Matrix m n 𝕜, Z₁ ≠ Z₂ ∧ Z₁.rank ≤ r ∧ Z₂.rank ≤ r ∧
      (∀ Z' : Matrix m n 𝕜, Z'.rank ≤ r → ‖M - Z₁‖ ≤ ‖M - Z'‖) ∧
      (∀ Z' : Matrix m n 𝕜, Z'.rank ≤ r → ‖M - Z₂‖ ≤ ‖M - Z'‖) := by
  rw [isRestrictedSpectralGap_iff] at hngap
  push Not at hngap
  obtain ⟨hrank, hgap_le⟩ := hngap
  have hgap_le' := hgap_le hr hrank
  let L := toEuclideanLin M
  let v := L.rightSingularBasis
  have hσeq : L.singularValues r = L.singularValues (r - 1) :=
    le_antisymm (L.singularValues_antitone (by omega)) hgap_le'
  have hdim_range : r < Module.finrank 𝕜 (LinearMap.range L) := by
    rwa [← rank_eq_finrank_range_toEuclideanLin]
  have hr_dim : r < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
    lt_of_lt_of_le hdim_range (LinearMap.finrank_range_le L)
  have hσne : L.singularValues (r - 1) ≠ 0 :=
    mt L.singularValues_eq_zero_iff_le_finrank_range.mp (by omega)
  let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨r - 1, by omega⟩
  let i₁ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨r, hr_dim⟩
  let F₁ : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :=
    Finset.univ.filter fun i ↦ (i : ℕ) < r
  let F₂ : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) := insert i₁ (F₁.erase i₀)
  have hi₀_mem : i₀ ∈ F₁ := by simp [F₁, i₀]; omega
  have hi₁_nmem : i₁ ∉ F₁ := by simp [F₁, i₁]
  have hi₁_nerase : i₁ ∉ F₁.erase i₀ := fun h ↦ hi₁_nmem (Finset.mem_of_mem_erase h)
  let V₂ := v.spanIndices (F₂ : Set (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))))
  let Z₁ := M.truncatedSVD r
  let Z₂ := toEuclideanLin.symm (L ∘ₗ V₂.starProjection.toLinearMap)
  have hF₁_eq : (F₁ : Set (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))) =
      {i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) | (i : ℕ) < r} := by
    ext i; simp [F₁]
  have hZ₂_rank : Z₂.rank ≤ r := by
    have htr : toEuclideanLin Z₂ = L ∘ₗ V₂.starProjection.toLinearMap :=
      toEuclideanLin.apply_symm_apply _
    rw [rank_eq_finrank_range_toEuclideanLin, htr, LinearMap.range_comp]
    have hleV : LinearMap.range V₂.starProjection.toLinearMap ≤ V₂ := by
      rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem V₂ x
    calc Module.finrank 𝕜 (Submodule.map L (LinearMap.range V₂.starProjection.toLinearMap))
        ≤ Module.finrank 𝕜 V₂ := (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono hleV)
      _ = (F₂ : Set (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))).ncard :=
          v.finrank_spanIndices_set _
      _ = F₂.card := Set.ncard_coe_finset F₂
      _ = F₁.card := by
          rw [Finset.card_insert_of_notMem hi₁_nerase, Finset.card_erase_add_one hi₀_mem]
      _ ≤ r := by rw [Fin.card_filter_val_lt]; exact min_le_right _ _
  have hsq_eq : ‖M - Z₂‖ ^ 2 = ‖M - Z₁‖ ^ 2 := by
    classical
    have hnorm_span (F : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))) :
        ‖M - toEuclideanLin.symm
            (L ∘ₗ (v.spanIndices (F : Set _)).starProjection.toLinearMap)‖ ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ F), L.singularValues i ^ 2 := by
      let Z := toEuclideanLin.symm (L ∘ₗ (v.spanIndices (F : Set _)).starProjection.toLinearMap)
      have hFrob : ‖M - Z‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
          (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin (M - Z)) := by
        rw [← LinearMap.frobenius_norm_toMatrix _ (EuclideanSpace.basisFun n 𝕜)
          (EuclideanSpace.basisFun m 𝕜), toEuclideanLin_eq_toLin_orthonormal,
          LinearMap.toMatrix_toLin]
      rw [hFrob, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sub, LinearMap.sub_apply]
      have hZi : toEuclideanLin Z (v i) =
          L ((v.spanIndices (F : Set _)).starProjection (v i)) := by
        simp [Z]
      rw [hZi]
      by_cases hi : i ∈ F
      · have hmem : v i ∈ v.spanIndices (F : Set _) := v.mem_spanIndices_of_mem hi
        rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self, norm_zero,
          zero_pow two_ne_zero, ite_eq_right_iff.mpr fun h ↦ absurd hi h]
      · have horth : v i ∈ (v.spanIndices (F : Set _))ᗮ :=
          v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
        rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr horth, map_zero, sub_zero,
          L.norm_apply_rightSingularBasis i, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hZ₁_def : Z₁ = toEuclideanLin.symm
        (L ∘ₗ (v.spanIndices (F₁ : Set _)).starProjection.toLinearMap) := by
      apply toEuclideanLin.injective
      rw [toEuclideanLin.apply_symm_apply]
      simpa only [Z₁, L, v, hF₁_eq] using PaperLib.Matrix.toEuclideanLin_truncatedSVD M r
    rw [hZ₁_def, hnorm_span F₂, hnorm_span F₁]
    have hadd (F : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))) :
        (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ F), L.singularValues i ^ 2) +
          ∑ i ∈ F, L.singularValues i ^ 2 =
          ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), L.singularValues i ^ 2 := by
      have hfeq : Finset.univ.filter (fun i ↦ i ∈ F) = F := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsplit_sum := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))))
        (p := fun i ↦ i ∈ F) (fun i ↦ L.singularValues i ^ 2)
      rw [hfeq, add_comm] at hsplit_sum
      exact hsplit_sum
    have hF_sum : ∑ i ∈ F₂, L.singularValues i ^ 2 = ∑ i ∈ F₁, L.singularValues i ^ 2 := by
      rw [Finset.sum_insert hi₁_nerase]
      have hval : L.singularValues i₁ = L.singularValues i₀ := hσeq
      rw [hval]
      exact Finset.add_sum_erase F₁ (fun i ↦ L.singularValues i ^ 2) hi₀_mem
    linarith [hadd F₁, hadd F₂, hF_sum]
  have hnorm_eq : ‖M - Z₂‖ = ‖M - Z₁‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
  have hne : Z₁ ≠ Z₂ := by
    intro heq
    have h₁ : toEuclideanLin Z₁ (v i₀) = L (v i₀) := by
      rw [PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis]
      simp [L, v, i₀]; omega
    have hi₀_nF₂ : i₀ ∉ F₂ := by
      simp only [F₂, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        or_false, Fin.ext_iff, i₀, i₁]
      omega
    have horth : v i₀ ∈ V₂ᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi₀_nF₂
    have h₂ : toEuclideanLin Z₂ (v i₀) = 0 := by
      have htr : toEuclideanLin Z₂ = L ∘ₗ V₂.starProjection.toLinearMap :=
        toEuclideanLin.apply_symm_apply _
      rw [htr, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        (Submodule.starProjection_apply_eq_zero_iff V₂).mpr horth, map_zero]
    rw [heq, h₂] at h₁
    have hnorm0 : ‖L (v i₀)‖ = 0 := by rw [← h₁, norm_zero]
    rw [L.norm_apply_rightSingularBasis i₀] at hnorm0
    exact hσne hnorm0
  refine ⟨Z₁, Z₂, hne, M.rank_truncatedSVD_le r, hZ₂_rank,
    fun _ hZ' ↦ PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le M hZ',
    fun _ hZ' ↦ hnorm_eq.trans_le
      (PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le M hZ')⟩

open scoped Matrix.Norms.Frobenius in
/-- **Sharp `iff` characterization of optimal-product uniqueness (`1 ≤ r`).** For `1 ≤ r`, the
optimal restricted product `B * W * C` is unique across all rank-at-most-`r` residual minimizers
`W` if and only if `IsRestrictedSpectralGap (restrictedTarget A B C) r`. -/
theorem existsUnique_optimal_product_iff_isRestrictedSpectralGap (A : Matrix m n 𝕜)
    (B : Matrix m p 𝕜) (C : Matrix q n 𝕜) {r : ℕ} (hr : 1 ≤ r) :
    (∃! Z : Matrix m n 𝕜, ∃ W : Matrix p q 𝕜, W.rank ≤ r ∧
      (∀ W' : Matrix p q 𝕜, W'.rank ≤ r → ‖A - B * W * C‖ ≤ ‖A - B * W' * C‖) ∧
      Z = B * W * C) ↔
      IsRestrictedSpectralGap (restrictedTarget A B C) r := by
  refine ⟨fun huniq ↦ ?_, fun hgap ↦ ?_⟩
  · by_contra hngap
    obtain ⟨Z₁, Z₂, hne, hZ₁, hZ₂, hmin₁, hmin₂⟩ :=
      exists_ne_bestApprox_of_not_isRestrictedSpectralGap hr hngap
    obtain ⟨hW₁_rk, hW₁_eq, hW₁_min⟩ :=
      frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox A B C hZ₁ hmin₁
    obtain ⟨hW₂_rk, hW₂_eq, hW₂_min⟩ :=
      frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox A B C hZ₂ hmin₂
    exact hne (huniq.unique ⟨_, hW₁_rk, hW₁_min, hW₁_eq.symm⟩ ⟨_, hW₂_rk, hW₂_min, hW₂_eq.symm⟩)
  · refine ⟨(restrictedTarget A B C).truncatedSVD r,
      ⟨restrictedLowRankSol A B C r, rank_restrictedLowRankSol_le A B C r,
        fun _ hW' ↦ frobenius_norm_sub_restrictedLowRankSol_le A B C hW',
        (mul_restrictedLowRankSol_mul A B C r).symm⟩, ?_⟩
    rintro Z ⟨W, hW, hmin, rfl⟩
    exact mul_eq_truncatedSVD_of_gap (Or.inr hgap) hW hmin

open scoped Matrix.Norms.Frobenius in
/-- **Sharp `iff` characterization of fiber-minimal minimizer uniqueness (`1 ≤ r`).** For `1 ≤ r`,
there is a unique fiber-minimal rank-at-most-`r` residual minimizer (`W = B.rightRowProj * W *
C.leftRangeProj`) if and only if `IsRestrictedSpectralGap (restrictedTarget A B C) r`. -/
theorem existsUnique_fiberMinimal_iff_isRestrictedSpectralGap (A : Matrix m n 𝕜)
    (B : Matrix m p 𝕜) (C : Matrix q n 𝕜) {r : ℕ} (hr : 1 ≤ r) :
    (∃! W : Matrix p q 𝕜, W.rank ≤ r ∧
      (∀ W' : Matrix p q 𝕜, W'.rank ≤ r → ‖A - B * W * C‖ ≤ ‖A - B * W' * C‖) ∧
      W = B.rightRowProj * W * C.leftRangeProj) ↔
      IsRestrictedSpectralGap (restrictedTarget A B C) r := by
  refine ⟨fun huniq ↦ ?_, fun hgap ↦ ?_⟩
  · by_contra hngap
    obtain ⟨Z₁, Z₂, hne, hZ₁, hZ₂, hmin₁, hmin₂⟩ :=
      exists_ne_bestApprox_of_not_isRestrictedSpectralGap hr hngap
    obtain ⟨hW₁_rk, hW₁_eq, hW₁_min⟩ :=
      frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox A B C hZ₁ hmin₁
    obtain ⟨hW₂_rk, hW₂_eq, hW₂_min⟩ :=
      frobenius_norm_sub_pinv_mul_pinv_le_of_bestApprox A B C hZ₂ hmin₂
    have hfib₁ : B.pinv * Z₁ * C.pinv =
        B.rightRowProj * (B.pinv * Z₁ * C.pinv) * C.leftRangeProj := by
      rw [rightRowProj_mul_mul_leftRangeProj, hW₁_eq]
    have hfib₂ : B.pinv * Z₂ * C.pinv =
        B.rightRowProj * (B.pinv * Z₂ * C.pinv) * C.leftRangeProj := by
      rw [rightRowProj_mul_mul_leftRangeProj, hW₂_eq]
    have hW_eq := huniq.unique ⟨hW₁_rk, hW₁_min, hfib₁⟩ ⟨hW₂_rk, hW₂_min, hfib₂⟩
    exact hne (by rw [← hW₁_eq, hW_eq, hW₂_eq])
  · let W₀ := restrictedLowRankSol A B C r
    have hfib₀ : W₀ = B.rightRowProj * W₀ * C.leftRangeProj := by
      rw [rightRowProj_mul_mul_leftRangeProj, mul_restrictedLowRankSol_mul,
        ← restrictedLowRankSol_def]
    refine ⟨W₀, ⟨rank_restrictedLowRankSol_le A B C r,
      fun _ hW' ↦ frobenius_norm_sub_restrictedLowRankSol_le A B C hW', hfib₀⟩, ?_⟩
    rintro W ⟨hW, hmin, hfib⟩
    rw [hfib, rightRowProj_mul_mul_leftRangeProj, mul_eq_truncatedSVD_of_gap (Or.inr hgap) hW hmin,
      ← restrictedLowRankSol_def]

end SpectralGap

/-! ### 5. Concrete `2 × 2` sharpness witnesses -/

section FinTwoSharpness

private lemma pinv_diagonal_one_two_fin_two :
    (diagonal ![1, (2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).pinv =
      diagonal ![1, (2 : ℝ)⁻¹] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [diagonal, Matrix.mul_apply, Fin.sum_univ_two]

private lemma restrictedTarget_one_one_diagonal_fin_two :
    restrictedTarget (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (diagonal ![1, (2 : ℝ)]) = 1 := by
  rw [restrictedTarget_one_left, rightRowProj_def, pinv_diagonal_one_two_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal, Matrix.mul_apply, Fin.sum_univ_two]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_fin_two_real (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖X‖ ^ 2 = X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]
  ring

open scoped Matrix.Norms.Frobenius in
/-- **Singular-basis-ordering norm separation when the spectral gap fails (`r = 1`).** For
`A = B = I_2` and `C = \mathrm{diag}(1, 2)` on `Matrix (Fin 2) (Fin 2) ℝ`,
`restrictedTarget A B C = I_2` fails `IsRestrictedSpectralGap _ 1`, and the two lifted rank-`1`
minimizers `W₁ = \mathrm{diag}(1, 0)` and `W₂ = \mathrm{diag}(0, 1/2)` both globally minimize
`‖A - B * W * C‖_F` with optimal error `1`, yet `‖W₂‖_F = 1/2 < 1 = ‖W₁‖_F`. -/
theorem not_isRestrictedSpectralGap_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, (2 : ℝ)⁻¹]
    restrictedTarget A B C = 1 ∧
      ¬ IsRestrictedSpectralGap (restrictedTarget A B C) 1 ∧
      W₁ = B.pinv * diagonal ![1, 0] * C.pinv ∧
      W₂ = B.pinv * diagonal ![0, 1] * C.pinv ∧
      W₁.rank = 1 ∧
      W₂.rank = 1 ∧
      ‖A - B * W₁ * C‖ = 1 ∧
      ‖A - B * W₂ * C‖ = 1 ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ, W.rank ≤ 1 → 1 ≤ ‖A - B * W * C‖) ∧
      ‖W₂‖ = (2 : ℝ)⁻¹ ∧
      ‖W₁‖ = 1 ∧
      ‖W₂‖ < ‖W₁‖ := by
  intro A B C W₁ W₂
  obtain ⟨B₁, B₂, hB₁, hB₂, _, hrk₁, hrk₂, herr₁, herr₂, hlow⟩ :=
    PaperLib.Matrix.exists_distinct_best_rank_one_frobenius_one_fin_two
  subst hB₁; subst hB₂
  have hrt : restrictedTarget A B C = 1 := restrictedTarget_one_one_diagonal_fin_two
  have hngap : ¬ IsRestrictedSpectralGap (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rw [isRestrictedSpectralGap_iff]
    have hrkI : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by simp
    rw [hrkI, PaperLib.Matrix.singularValues_one_fin_two.1,
      PaperLib.Matrix.singularValues_one_fin_two.2]
    norm_num
  have hW₁_lift : W₁ = B.pinv * diagonal ![1, 0] * C.pinv := by
    rw [show B = 1 from rfl, pinv_one, Matrix.one_mul, pinv_diagonal_one_two_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W₁, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have hW₂_lift : W₂ = B.pinv * diagonal ![0, 1] * C.pinv := by
    rw [show B = 1 from rfl, pinv_one, Matrix.one_mul, pinv_diagonal_one_two_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W₂, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod₁ : B * W₁ * C = diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, W₁, C, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod₂ : B * W₂ * C = diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, W₂, C, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have hrkW₂ : W₂.rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [hW₂_lift]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hrk₂.le)
    · rw [← hrk₂, ← hprod₂]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hnW₂ : ‖W₂‖ = (2 : ℝ)⁻¹ := by
    have hsq : ‖W₂‖ ^ 2 = ((2 : ℝ)⁻¹) ^ 2 := by
      rw [frobenius_norm_sq_fin_two_real]; norm_num [W₂, diagonal]
    nlinarith [norm_nonneg W₂]
  have hnW₁ : ‖W₁‖ = 1 := by
    have hsq : ‖W₁‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_fin_two_real]; norm_num [W₁, diagonal]
    nlinarith [norm_nonneg W₁]
  refine ⟨hrt, hrt ▸ hngap, hW₁_lift, hW₂_lift, hrk₁, hrkW₂, hprod₁ ▸ herr₁, hprod₂ ▸ herr₂,
    fun W hW ↦ hlow (B * W * C) ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hW)),
    hnW₂, hnW₁, by linarith⟩

open scoped Matrix.Norms.Frobenius in
/-- **Unique global minimum-norm rank-`≤ 1` minimizer without a spectral gap.** On
`Matrix (Fin 2) (Fin 2) ℝ` with `A = B = I_2` and `C = \mathrm{diag}(1, 2)`,
`W₂ = \mathrm{diag}(0, 1/2)` uniquely minimizes `‖W‖_F` across the entire rank-at-most-`1`
solution manifold `argmin_{rank(W) ≤ 1} ‖A - B * W * C‖_F`. -/
theorem unique_minNorm_restrictedLowRank_fin_two_witness {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W.rank ≤ 1)
    (hmin : ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, W'.rank ≤ 1 →
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * W * diagonal ![1, 2]‖ ≤
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * W' * diagonal ![1, 2]‖) :
    ‖(diagonal ![0, (2 : ℝ)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ ‖W‖ ∧
      (‖W‖ ≤ ‖(diagonal ![0, (2 : ℝ)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)‖ ↔
        W = diagonal ![0, (2 : ℝ)⁻¹]) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, (2 : ℝ)⁻¹]
  obtain ⟨_, _, _, _, _, hrkW₂, _, herr₂, _, hnW₂, _, _⟩ :=
    not_isRestrictedSpectralGap_fin_two_witness
  let Z : Matrix (Fin 2) (Fin 2) ℝ := W * C
  have hZrk : Z.rank ≤ 1 := (rank_mul_le_left W C).trans hW
  have hZdet : Z.det = 0 := by
    by_contra hne
    have hinv := Z.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hne)
    have h2 : 2 ≤ Z.rank := by
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
        _ = (Z * Z⁻¹).rank := by rw [hinv]
        _ ≤ Z.rank := rank_mul_le_left Z Z⁻¹
    omega
  rw [det_fin_two] at hZdet
  have hZ00 : Z 0 0 = W 0 0 := by simp [Z, C]
  have hZ01 : Z 0 1 = 2 * W 0 1 := by simp [Z, C]; ring
  have hZ10 : Z 1 0 = W 1 0 := by simp [Z, C]
  have hZ11 : Z 1 1 = 2 * W 1 1 := by simp [Z, C]; ring
  rw [hZ00, hZ01, hZ10, hZ11] at hZdet
  have herr_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - Z‖ ≤ 1 := by
    have h := hmin W₂ hrkW₂.le
    rwa [Matrix.one_mul, herr₂] at h
  have herr_sq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - Z‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) herr_le 2
  rw [frobenius_norm_sq_fin_two_real] at herr_sq
  have herr_sq' : (1 - W 0 0) ^ 2 + (0 - 2 * W 0 1) ^ 2 + (0 - W 1 0) ^ 2 +
      (1 - 2 * W 1 1) ^ 2 ≤ 1 := by
    simpa [hZ00, hZ01, hZ10, hZ11] using herr_sq
  have halg : (W 0 0 + 2 * W 1 1 - 1) ^ 2 + (2 * W 0 1 - W 1 0) ^ 2 =
      ((1 - W 0 0) ^ 2 + (0 - 2 * W 0 1) ^ 2 + (0 - W 1 0) ^ 2 + (1 - 2 * W 1 1) ^ 2 - 1) +
        2 * (W 0 0 * (2 * W 1 1) - 2 * W 0 1 * W 1 0) := by ring
  have hsum_ident : (W 0 0 + 2 * W 1 1 - 1) ^ 2 + (2 * W 0 1 - W 1 0) ^ 2 ≤ 0 := by
    linarith [halg, herr_sq', hZdet]
  have hsq1_zero : (W 0 0 + 2 * W 1 1 - 1) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (2 * W 0 1 - W 1 0)]) (sq_nonneg _)
  have hsq2_zero : (2 * W 0 1 - W 1 0) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (W 0 0 + 2 * W 1 1 - 1)]) (sq_nonneg _)
  have htr_eq : W 0 0 + 2 * W 1 1 = 1 := by linarith [sq_eq_zero_iff.mp hsq1_zero]
  have hoff_eq : W 1 0 = 2 * W 0 1 := by linarith [sq_eq_zero_iff.mp hsq2_zero]
  have hprod_eq : W 0 0 * (1 - W 0 0) = 4 * W 0 1 ^ 2 := by
    calc W 0 0 * (1 - W 0 0)
        = W 0 0 * (2 * W 1 1) := by rw [show 1 - W 0 0 = 2 * W 1 1 by linarith]
      _ = 2 * W 0 1 * W 1 0 := by linarith [hZdet]
      _ = 4 * W 0 1 ^ 2 := by rw [hoff_eq]; ring
  have hx_nonneg : 0 ≤ W 0 0 := by
    have hx_split : W 0 0 = W 0 0 * (1 - W 0 0) + W 0 0 ^ 2 := by ring
    linarith [hx_split, hprod_eq, sq_nonneg (W 0 1), sq_nonneg (W 0 0)]
  have hW_sq : ‖W‖ ^ 2 = (4 : ℝ)⁻¹ + 3 / 4 * W 0 0 := by
    rw [frobenius_norm_sq_fin_two_real, hoff_eq, show W 1 1 = (1 - W 0 0) / 2 by linarith]
    calc W 0 0 ^ 2 + W 0 1 ^ 2 + (2 * W 0 1) ^ 2 + ((1 - W 0 0) / 2) ^ 2
        = 5 / 4 * W 0 0 ^ 2 - 1 / 2 * W 0 0 + (4 : ℝ)⁻¹ + 5 / 4 * (4 * W 0 1 ^ 2) := by ring
      _ = 5 / 4 * W 0 0 ^ 2 - 1 / 2 * W 0 0 + (4 : ℝ)⁻¹ + 5 / 4 * (W 0 0 * (1 - W 0 0)) := by
          rw [← hprod_eq]
      _ = (4 : ℝ)⁻¹ + 3 / 4 * W 0 0 := by ring
  have hW₂_sq : ‖W₂‖ ^ 2 = (4 : ℝ)⁻¹ := by rw [hnW₂]; norm_num
  have hle : ‖W₂‖ ≤ ‖W‖ :=
    (sq_le_sq₀ (norm_nonneg W₂) (norm_nonneg W)).mp (by linarith [hx_nonneg, hW_sq, hW₂_sq])
  refine ⟨hle, ⟨fun hle' ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
  have hx0 : W 0 0 = 0 := by
    have hsq_le : ‖W‖ ^ 2 ≤ ‖W₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle' 2
    linarith
  have hy0 : W 0 1 = 0 := by
    have h0 := hprod_eq
    rw [hx0, zero_mul] at h0
    have hy_sq : W 0 1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hy_sq
  have hz0 : W 1 0 = 0 := by linarith
  have hw0 : W 1 1 = (2 : ℝ)⁻¹ := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, hx0, hy0, hz0, hw0]

end FinTwoSharpness

end Matrix
