module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gram Matrix Deflation and Subspace-Projected Least Squares

For a positive-semidefinite matrix $H \in M_{m \times m}(\mathbb{k})$ over an `RCLike` scalar
field $\mathbb{k}$ and a subspace-spanning factor $L \in M_{m \times r}(\mathbb{k})$, the
*deflated Gram matrix*
$$H_\perp = H - H L (L^{\mathsf{H}} H L)^\dagger L^{\mathsf{H}} H$$
eliminates the image of $L$ via the Moore--Penrose pseudoinverse $(L^{\mathsf{H}} H L)^\dagger$.
This module establishes the annihilation identity $H_\perp L = 0$, Hermitian symmetry and
positive-semidefiniteness $0 \le H_\perp \le H$, closed-form weighted least-squares optimality
for $\min_X \mathrm{tr}((U - L X)^{\mathsf{H}} H (U - L X))$ at
$X^\star = (L^{\mathsf{H}} H L)^\dagger L^{\mathsf{H}} H U$, simplification under an
$H$-orthogonal gauge $L^{\mathsf{H}} H L = 1$, congruence equivariance under invertible
coordinate transformations, and the spectral trace lower bound
$\mathrm{tr}(H_\perp) \ge \sum_{i = |r|}^{|m|-1} \lambda_i(H)$ with attainment on a
`Fin 2` witness.

## Main declarations

- `Matrix.gramDeflate`, `Matrix.gramLeastSquares`: deflated Gram matrix and subspace-projected
  weighted least-squares operator.
- `Matrix.PosSemidef.gramDeflate_mul_right`: annihilation $H_\perp L = 0$ for PSD $H$.
- `Matrix.PosSemidef.gramDeflate_isHermitian`, `Matrix.PosSemidef.gramDeflate_posSemidef`,
  `Matrix.PosSemidef.gramDeflate_le`: Hermitian symmetry and Loewner sandwich $0 \le H_\perp \le H$.
- `Matrix.PosSemidef.gramLeastSquares_minimizes`: exact decomposition and global optimality of
  `Matrix.gramLeastSquares` for $H$-weighted Frobenius least squares.
- `Matrix.PosSemidef.gramDeflate_of_orthogonal_gauge`,
  `Matrix.PosSemidef.gramLeastSquares_of_orthogonal_gauge`: simplifications when
  $L^{\mathsf{H}} H L = 1$.
- `Matrix.PosSemidef.gramDeflate_conj_isUnit`,
  `Matrix.PosSemidef.gramDeflate_conj_isHermitian_isUnit`: congruence equivariance under
  invertible transforms.
- `Matrix.PosSemidef.le_trace_gramDeflate`: eigenvalue tail lower bound under rank-$r$ deflation.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

section Defs

variable {𝕜 m r n : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
  [Fintype m] [Fintype r]

/-- The **deflated Gram matrix** `H - H * L * (Lᴴ * H * L).pinv * Lᴴ * H`, removing the subspace
spanned by `L` from `H` via the Moore--Penrose pseudoinverse. -/
def gramDeflate (H : Matrix m m 𝕜) (L : Matrix m r 𝕜) : Matrix m m 𝕜 :=
  have := Classical.decEq r
  H - H * L * (Lᴴ * H * L).pinv * Lᴴ * H

/-- The **subspace-projected weighted least-squares solution**
`(Lᴴ * H * L).pinv * Lᴴ * H * U` minimizing `trace ((U - L * X)ᴴ * H * (U - L * X))` over `X`. -/
def gramLeastSquares (H : Matrix m m 𝕜) (L : Matrix m r 𝕜) (U : Matrix m n 𝕜) : Matrix r n 𝕜 :=
  have := Classical.decEq r
  (Lᴴ * H * L).pinv * Lᴴ * H * U

/-- Definitional unfolding of `Matrix.gramDeflate`. -/
theorem gramDeflate_def (H : Matrix m m 𝕜) (L : Matrix m r 𝕜) :
    H.gramDeflate L =
      have := Classical.decEq r
      H - H * L * (Lᴴ * H * L).pinv * Lᴴ * H := by
  rfl

/-- Definitional unfolding of `Matrix.gramLeastSquares`. -/
theorem gramLeastSquares_def (H : Matrix m m 𝕜) (L : Matrix m r 𝕜) (U : Matrix m n 𝕜) :
    H.gramLeastSquares L U =
      have := Classical.decEq r
      (Lᴴ * H * L).pinv * Lᴴ * H * U := by
  rfl

/-- Deflating the zero matrix yields `0`. -/
@[simp]
theorem gramDeflate_zero_left (L : Matrix m r 𝕜) :
    (0 : Matrix m m 𝕜).gramDeflate L = 0 := by
  classical
  simp [gramDeflate_def]

/-- Deflating by the zero factor leaves `H` unchanged. -/
@[simp]
theorem gramDeflate_zero_right (H : Matrix m m 𝕜) :
    H.gramDeflate (0 : Matrix m r 𝕜) = H := by
  classical
  simp [gramDeflate_def]

/-- Least-squares projection of `0` is `0`. -/
@[simp]
theorem gramLeastSquares_zero_right (H : Matrix m m 𝕜) (L : Matrix m r 𝕜) :
    H.gramLeastSquares L (0 : Matrix m n 𝕜) = 0 := by
  classical
  simp [gramLeastSquares_def]

end Defs

section Properties

variable {𝕜 m r n : Type*} [RCLike 𝕜] [Fintype m] [Fintype r]

private lemma sqrt_conjTranspose_mul_sqrt {H : Matrix m m 𝕜} (hH : H.PosSemidef) :
    have := Classical.decEq m
    (CFC.sqrt H)ᴴ * CFC.sqrt H = H := by
  classical
  have h1 : (CFC.sqrt H)ᴴ = CFC.sqrt H :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)).isHermitian.eq
  have h2 : (CFC.sqrt H)ᴴ * CFC.sqrt H = H := by
    rw [h1, CFC.sqrt_mul_sqrt_self H hH.nonneg]
  simpa using h2

private lemma factor_proj_mul_self (B : Matrix m r 𝕜) :
    have := Classical.decEq r
    B * (Bᴴ * B).pinv * Bᴴ * B = B := by
  classical
  set P := B * (Bᴴ * B).pinv * Bᴴ
  have hM : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  have hP : P.IsHermitian := by
    dsimp [P]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← pinv_conjTranspose, hM.eq, Matrix.mul_assoc]
  have h1 : Bᴴ * P * B = Bᴴ * B := by
    calc Bᴴ * P * B
        = (Bᴴ * B) * (Bᴴ * B).pinv * (Bᴴ * B) := by simp only [P, Matrix.mul_assoc]
      _ = Bᴴ * B := mul_pinv_mul_self (Bᴴ * B)
  have h2 : Bᴴ * (P * P) * B = Bᴴ * B := by
    calc Bᴴ * (P * P) * B
        = Bᴴ * (B * (Bᴴ * B).pinv * (Bᴴ * B) * (Bᴴ * B).pinv * Bᴴ) * B := by
          simp only [P, Matrix.mul_assoc]
      _ = Bᴴ * (B * ((Bᴴ * B).pinv * (Bᴴ * B) * (Bᴴ * B).pinv) * Bᴴ) * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (B * (Bᴴ * B).pinv * Bᴴ) * B := by rw [pinv_mul_self_mul_pinv (Bᴴ * B)]
      _ = (Bᴴ * B) * (Bᴴ * B).pinv * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * B := mul_pinv_mul_self (Bᴴ * B)
  have hZ : (B - P * B)ᴴ * (B - P * B) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub]
    have hPB : Bᴴ * P * B = Bᴴ * (P * B) := by simp only [Matrix.mul_assoc]
    have hPPB : Bᴴ * (P * P) * B = Bᴴ * P * (P * B) := by simp only [Matrix.mul_assoc]
    rw [← hPB, ← hPPB, h1, h2]
    abel
  have hzero : B - P * B = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hZ
  have heq : P * B = B := (sub_eq_zero.mp hzero).symm
  simpa only [P, Matrix.mul_assoc] using heq

private lemma factor_proj_idempotent (B : Matrix m r 𝕜) :
    have := Classical.decEq r
    (B * (Bᴴ * B).pinv * Bᴴ) * (B * (Bᴴ * B).pinv * Bᴴ) = B * (Bᴴ * B).pinv * Bᴴ := by
  classical
  calc (B * (Bᴴ * B).pinv * Bᴴ) * (B * (Bᴴ * B).pinv * Bᴴ)
      = B * ((Bᴴ * B).pinv * (Bᴴ * B) * (Bᴴ * B).pinv) * Bᴴ := by simp only [Matrix.mul_assoc]
    _ = B * (Bᴴ * B).pinv * Bᴴ := by rw [pinv_mul_self_mul_pinv]

private lemma factor_proj_isHermitian (B : Matrix m r 𝕜) :
    have := Classical.decEq r
    (B * (Bᴴ * B).pinv * Bᴴ).IsHermitian := by
  classical
  have hM : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← pinv_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- **Annihilation of the protected subspace**: for any positive-semidefinite matrix `H` and
factor `L`, the deflated Gram matrix satisfies `H.gramDeflate L * L = 0`. -/
theorem PosSemidef.gramDeflate_mul_right {H : Matrix m m 𝕜} (hH : H.PosSemidef)
    (L : Matrix m r 𝕜) :
    H.gramDeflate L * L = 0 := by
  classical
  set S := CFC.sqrt H
  set B := S * L
  have hS : Sᴴ * S = H := sqrt_conjTranspose_mul_sqrt hH
  have hBHB : Bᴴ * B = Lᴴ * H * L := by
    calc Bᴴ * B = Lᴴ * (Sᴴ * S) * L := by simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Lᴴ * H * L := by rw [hS]
  have hproj : H * L * (Lᴴ * H * L).pinv * Lᴴ * H * L = H * L := by
    calc H * L * (Lᴴ * H * L).pinv * Lᴴ * H * L
        = (Sᴴ * S) * L * (Bᴴ * B).pinv * Lᴴ * (Sᴴ * S) * L := by rw [hS, hBHB]
      _ = Sᴴ * (B * (Bᴴ * B).pinv * Bᴴ * B) := by
          simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Sᴴ * B := by rw [factor_proj_mul_self B]
      _ = H * L := by simp only [B, ← Matrix.mul_assoc, hS]
  rw [gramDeflate_def, Matrix.sub_mul, hproj, sub_self]

/-- The deflated Gram matrix `H.gramDeflate L` of a positive-semidefinite matrix is Hermitian. -/
theorem PosSemidef.gramDeflate_isHermitian {H : Matrix m m 𝕜} (hH : H.PosSemidef)
    (L : Matrix m r 𝕜) :
    (H.gramDeflate L).IsHermitian := by
  classical
  have hM : (Lᴴ * H * L).IsHermitian := isHermitian_conjTranspose_mul_mul L hH.isHermitian
  rw [gramDeflate_def, IsHermitian, conjTranspose_sub, hH.isHermitian.eq]
  congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← pinv_conjTranspose,
    hH.isHermitian.eq, Matrix.mul_assoc]

/-- Left annihilation `Lᴴ * H.gramDeflate L = 0` for positive-semidefinite `H`. -/
theorem PosSemidef.conjTranspose_mul_gramDeflate {H : Matrix m m 𝕜} (hH : H.PosSemidef)
    (L : Matrix m r 𝕜) :
    Lᴴ * H.gramDeflate L = 0 := by
  classical
  have h1 : (H.gramDeflate L * L)ᴴ = 0 := by rw [hH.gramDeflate_mul_right L, conjTranspose_zero]
  simpa only [conjTranspose_mul, (hH.gramDeflate_isHermitian L).eq] using h1

/-- The deflated Gram matrix `H.gramDeflate L` is positive semidefinite. -/
theorem PosSemidef.gramDeflate_posSemidef {H : Matrix m m 𝕜} (hH : H.PosSemidef)
    (L : Matrix m r 𝕜) :
    (H.gramDeflate L).PosSemidef := by
  classical
  set S := CFC.sqrt H
  set B := S * L
  set P := B * (Bᴴ * B).pinv * Bᴴ
  have hS : Sᴴ * S = H := sqrt_conjTranspose_mul_sqrt hH
  have hBHB : Bᴴ * B = Lᴴ * H * L := by
    calc Bᴴ * B = Lᴴ * (Sᴴ * S) * L := by simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Lᴴ * H * L := by rw [hS]
  have hidem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P)
        = (1 : Matrix m m 𝕜) * (1 - P) - P * (1 - P) := by rw [Matrix.sub_mul]
      _ = (1 - P) - (P * 1 - P * P) := by rw [Matrix.one_mul, Matrix.mul_sub]
      _ = 1 - P - (P - P) := by rw [Matrix.mul_one, factor_proj_idempotent B]
      _ = 1 - P := by rw [sub_self, sub_zero]
  have hfac : ((1 - P) * S)ᴴ * ((1 - P) * S) = H.gramDeflate L := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, (factor_proj_isHermitian B).eq]
    calc Sᴴ * (1 - P) * ((1 - P) * S)
        = Sᴴ * ((1 - P) * (1 - P)) * S := by simp only [Matrix.mul_assoc]
      _ = Sᴴ * (1 - P) * S := by rw [hidem]
      _ = Sᴴ * S - Sᴴ * P * S := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = H - H * L * (Lᴴ * H * L).pinv * Lᴴ * H := by
          rw [← hBHB, ← hS]
          simp only [P, B, conjTranspose_mul, Matrix.mul_assoc]
      _ = H.gramDeflate L := (gramDeflate_def H L).symm
  rw [← hfac]
  exact posSemidef_conjTranspose_mul_self ((1 - P) * S)

/-- Loewner upper bound `H.gramDeflate L ≤ H` for positive-semidefinite `H`. -/
theorem PosSemidef.gramDeflate_le {H : Matrix m m 𝕜} (hH : H.PosSemidef)
    (L : Matrix m r 𝕜) :
    H.gramDeflate L ≤ H := by
  classical
  rw [Matrix.le_iff]
  set S := CFC.sqrt H
  set B := S * L
  set P := B * (Bᴴ * B).pinv * Bᴴ
  have hS : Sᴴ * S = H := sqrt_conjTranspose_mul_sqrt hH
  have hBHB : Bᴴ * B = Lᴴ * H * L := by
    calc Bᴴ * B = Lᴴ * (Sᴴ * S) * L := by simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Lᴴ * H * L := by rw [hS]
  have hdiff : H - H.gramDeflate L = (P * S)ᴴ * (P * S) := by
    rw [gramDeflate_def, sub_sub_cancel, conjTranspose_mul, (factor_proj_isHermitian B).eq]
    calc H * L * (Lᴴ * H * L).pinv * Lᴴ * H
        = Sᴴ * P * S := by
          rw [← hBHB, ← hS]
          simp only [P, B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Sᴴ * (P * P) * S := by rw [factor_proj_idempotent B]
      _ = Sᴴ * P * (P * S) := by simp only [Matrix.mul_assoc]
  rw [hdiff]
  exact posSemidef_conjTranspose_mul_self (P * S)

/-- Under the `H`-orthogonal gauge `Lᴴ * H * L = 1`, `H.gramLeastSquares L U` simplifies to
`Lᴴ * H * U`. -/
theorem PosSemidef.gramLeastSquares_of_orthogonal_gauge [DecidableEq r]
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) {L : Matrix m r 𝕜} (hgauge : Lᴴ * H * L = 1)
    (U : Matrix m n 𝕜) :
    H.gramLeastSquares L U = Lᴴ * H * U := by
  have _ := hH
  rw [gramLeastSquares_def, hgauge, pinv_one, Matrix.one_mul]

/-- Under the `H`-orthogonal gauge `Lᴴ * H * L = 1`, `H.gramDeflate L` simplifies to
`H - H * L * Lᴴ * H`. -/
theorem PosSemidef.gramDeflate_of_orthogonal_gauge [DecidableEq r]
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) {L : Matrix m r 𝕜} (hgauge : Lᴴ * H * L = 1) :
    H.gramDeflate L = H - H * L * Lᴴ * H := by
  have _ := hH
  rw [gramDeflate_def, hgauge, pinv_one, Matrix.mul_one]

/-- **Normal equation for subspace-projected weighted least squares**:
`Lᴴ * H * (U - L * H.gramLeastSquares L U) = 0`. -/
theorem PosSemidef.conjTranspose_mul_mul_sub_gramLeastSquares
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) (L : Matrix m r 𝕜) (U : Matrix m n 𝕜) :
    Lᴴ * H * (U - L * H.gramLeastSquares L U) = 0 := by
  classical
  set S := CFC.sqrt H
  set B := S * L
  have hS : Sᴴ * S = H := sqrt_conjTranspose_mul_sqrt hH
  have hBHB : Bᴴ * B = Lᴴ * H * L := by
    calc Bᴴ * B = Lᴴ * (Sᴴ * S) * L := by simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Lᴴ * H * L := by rw [hS]
  have hproj : Bᴴ * B * (Bᴴ * B).pinv * Bᴴ = Bᴴ := by
    have h0 := congrArg Matrix.conjTranspose (factor_proj_mul_self B)
    have hM : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, ← pinv_conjTranspose, hM.eq,
      Matrix.mul_assoc] using h0
  rw [Matrix.mul_sub, sub_eq_zero, gramLeastSquares_def]
  symm
  calc Lᴴ * H * (L * ((Lᴴ * H * L).pinv * Lᴴ * H * U))
      = (Lᴴ * H * L) * (Lᴴ * H * L).pinv * Lᴴ * H * U := by simp only [Matrix.mul_assoc]
    _ = ((Bᴴ * B) * (Bᴴ * B).pinv * Bᴴ) * (S * U) := by
        rw [hBHB, ← hS]
        simp only [B, conjTranspose_mul, Matrix.mul_assoc]
    _ = Bᴴ * (S * U) := by rw [hproj]
    _ = Lᴴ * H * U := by
        rw [← hS]
        simp only [B, conjTranspose_mul, Matrix.mul_assoc]

/-- **Pythagorean decomposition and global optimality of `Matrix.gramLeastSquares`**:
for any positive-semidefinite `H` and any `X : Matrix r n 𝕜`, the `H`-weighted squared Frobenius
residual decomposes orthogonally around `X⋆ = H.gramLeastSquares L U` and is minimized at `X⋆`
with minimum value `trace (Uᴴ * H.gramDeflate L * U)`. -/
theorem PosSemidef.gramLeastSquares_minimizes [Fintype n]
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) (L : Matrix m r 𝕜) (U : Matrix m n 𝕜)
    (X : Matrix r n 𝕜) :
    ((U - L * X)ᴴ * H * (U - L * X)).trace =
      (Uᴴ * H.gramDeflate L * U).trace +
        ((X - H.gramLeastSquares L U)ᴴ * (Lᴴ * H * L) * (X - H.gramLeastSquares L U)).trace ∧
    RCLike.re (Uᴴ * H.gramDeflate L * U).trace ≤
      RCLike.re ((U - L * X)ᴴ * H * (U - L * X)).trace := by
  classical
  set X_star := H.gramLeastSquares L U
  set R_star := U - L * X_star
  set E := X - X_star
  have hnorm : Lᴴ * H * R_star = 0 := hH.conjTranspose_mul_mul_sub_gramLeastSquares L U
  have hnorm' : R_starᴴ * H * L = 0 := by
    have h0 : (Lᴴ * H * R_star)ᴴ = 0 := by rw [hnorm, conjTranspose_zero]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hH.isHermitian.eq,
      Matrix.mul_assoc] using h0
  have hsplit : U - L * X = R_star - L * E := by
    dsimp [R_star, E]
    rw [Matrix.mul_sub]
    abel
  have hexp : (U - L * X)ᴴ * H * (U - L * X) =
      R_starᴴ * H * R_star - R_starᴴ * H * (L * E) - (L * E)ᴴ * H * R_star +
        (L * E)ᴴ * H * (L * E) := by
    rw [hsplit, conjTranspose_sub]
    calc (R_starᴴ - (L * E)ᴴ) * H * (R_star - L * E)
        = (R_starᴴ * H - (L * E)ᴴ * H) * (R_star - L * E) := by rw [Matrix.sub_mul]
      _ = (R_starᴴ * H - (L * E)ᴴ * H) * R_star - (R_starᴴ * H - (L * E)ᴴ * H) * (L * E) := by
          rw [Matrix.mul_sub]
      _ = (R_starᴴ * H * R_star - (L * E)ᴴ * H * R_star) -
            (R_starᴴ * H * (L * E) - (L * E)ᴴ * H * (L * E)) := by
          rw [Matrix.sub_mul, Matrix.sub_mul]
      _ = R_starᴴ * H * R_star - R_starᴴ * H * (L * E) - (L * E)ᴴ * H * R_star +
            (L * E)ᴴ * H * (L * E) := by abel
  have hc1 : R_starᴴ * H * (L * E) = 0 := by
    calc R_starᴴ * H * (L * E) = (R_starᴴ * H * L) * E := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hnorm', Matrix.zero_mul]
  have hc2 : (L * E)ᴴ * H * R_star = 0 := by
    calc (L * E)ᴴ * H * R_star = Eᴴ * (Lᴴ * H * R_star) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hnorm, Matrix.mul_zero]
  have hopt : R_starᴴ * H * R_star = Uᴴ * H.gramDeflate L * U := by
    have hR2 : R_starᴴ * H = Uᴴ * H - X_starᴴ * Lᴴ * H := by
      dsimp [R_star]
      rw [conjTranspose_sub, Matrix.sub_mul, conjTranspose_mul]
    calc R_starᴴ * H * R_star
        = (Uᴴ * H - X_starᴴ * Lᴴ * H) * R_star := by rw [hR2]
      _ = Uᴴ * H * R_star - X_starᴴ * (Lᴴ * H * R_star) := by
          rw [Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * H * (U - L * X_star) := by rw [hnorm, Matrix.mul_zero, sub_zero]
      _ = Uᴴ * H * U - Uᴴ * H * (L * ((Lᴴ * H * L).pinv * Lᴴ * H * U)) := by
          dsimp [X_star]
          rw [gramLeastSquares_def, Matrix.mul_sub]
      _ = Uᴴ * (H - H * L * (Lᴴ * H * L).pinv * Lᴴ * H) * U := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * H.gramDeflate L * U := by rw [← gramDeflate_def]
  have hquad : (L * E)ᴴ * H * (L * E) = Eᴴ * (Lᴴ * H * L) * E := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hmat : (U - L * X)ᴴ * H * (U - L * X) =
      Uᴴ * H.gramDeflate L * U + Eᴴ * (Lᴴ * H * L) * E := by
    rw [hexp, hc1, hc2, sub_zero, sub_zero, hopt, hquad]
  have htr : ((U - L * X)ᴴ * H * (U - L * X)).trace =
      (Uᴴ * H.gramDeflate L * U).trace + (Eᴴ * (Lᴴ * H * L) * E).trace := by
    rw [hmat, trace_add]
  refine ⟨htr, ?_⟩
  have hpsdL : (Lᴴ * H * L).PosSemidef := conjTranspose_mul_mul_same hH L
  have hpsdE : (Eᴴ * (Lᴴ * H * L) * E).PosSemidef := conjTranspose_mul_mul_same hpsdL E
  have hnonneg : 0 ≤ RCLike.re (Eᴴ * (Lᴴ * H * L) * E).trace := by
    rw [hpsdE.isHermitian.trace_eq_sum_eigenvalues]
    simp only [map_sum, RCLike.ofReal_re]
    exact Finset.sum_nonneg fun i _ ↦ hpsdE.eigenvalues_nonneg i
  rw [htr, map_add]
  linarith

/-- **Congruence equivariance of Gram deflation**: for any invertible coordinate transform
`D : Matrix m m 𝕜` (`IsUnit D`), deflating `D⁻¹ * H * D⁻¹ᴴ` by `Dᴴ * A` equals
`D⁻¹ * (H.gramDeflate A) * D⁻¹ᴴ`. -/
theorem PosSemidef.gramDeflate_conj_isUnit [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) {D : Matrix m m 𝕜} (hD : IsUnit D)
    (A : Matrix m r 𝕜) :
    (D⁻¹ * H * D⁻¹ᴴ).gramDeflate (Dᴴ * A) = D⁻¹ * H.gramDeflate A * D⁻¹ᴴ := by
  classical
  have _ := hH
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDdet
  have hDDH : D⁻¹ᴴ * Dᴴ = 1 := by
    rw [← conjTranspose_mul, hDD, conjTranspose_one]
  have hgram : (Dᴴ * A)ᴴ * (D⁻¹ * H * D⁻¹ᴴ) * (Dᴴ * A) = Aᴴ * H * A := by
    calc (Dᴴ * A)ᴴ * (D⁻¹ * H * D⁻¹ᴴ) * (Dᴴ * A)
        = Aᴴ * (D * D⁻¹) * H * (D⁻¹ᴴ * Dᴴ) * A := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Aᴴ * H * A := by rw [hDD, hDDH, Matrix.mul_one, Matrix.mul_one]
  have hleft : (D⁻¹ * H * D⁻¹ᴴ) * (Dᴴ * A) = D⁻¹ * H * A := by
    calc (D⁻¹ * H * D⁻¹ᴴ) * (Dᴴ * A)
        = D⁻¹ * H * (D⁻¹ᴴ * Dᴴ) * A := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * H * A := by rw [hDDH, Matrix.mul_one]
  have hright : (Dᴴ * A)ᴴ * (D⁻¹ * H * D⁻¹ᴴ) = Aᴴ * H * D⁻¹ᴴ := by
    calc (Dᴴ * A)ᴴ * (D⁻¹ * H * D⁻¹ᴴ)
        = Aᴴ * (D * D⁻¹) * H * D⁻¹ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Aᴴ * H * D⁻¹ᴴ := by rw [hDD, Matrix.mul_one]
  calc (D⁻¹ * H * D⁻¹ᴴ).gramDeflate (Dᴴ * A)
      = D⁻¹ * H * D⁻¹ᴴ -
          ((D⁻¹ * H * D⁻¹ᴴ) * (Dᴴ * A)) *
            ((Dᴴ * A)ᴴ * (D⁻¹ * H * D⁻¹ᴴ) * (Dᴴ * A)).pinv *
            ((Dᴴ * A)ᴴ * (D⁻¹ * H * D⁻¹ᴴ)) := by
        rw [gramDeflate_def]; simp only [Matrix.mul_assoc]
    _ = D⁻¹ * H * D⁻¹ᴴ - (D⁻¹ * H * A) * (Aᴴ * H * A).pinv * (Aᴴ * H * D⁻¹ᴴ) := by
        rw [hgram, hleft, hright]
    _ = (D⁻¹ * H - D⁻¹ * H * A * (Aᴴ * H * A).pinv * Aᴴ * H) * D⁻¹ᴴ := by
        rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = D⁻¹ * (H - H * A * (Aᴴ * H * A).pinv * Aᴴ * H) * D⁻¹ᴴ := by
        rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = D⁻¹ * H.gramDeflate A * D⁻¹ᴴ := by rw [← gramDeflate_def]

/-- **Hermitian congruence equivariance of Gram deflation**: when `D : Matrix m m 𝕜` is both
invertible (`IsUnit D`) and Hermitian (`D.IsHermitian`), deflating `D⁻¹ * H * D⁻¹` by `D * A`
equals `D⁻¹ * H.gramDeflate A * D⁻¹`. -/
theorem PosSemidef.gramDeflate_conj_isHermitian_isUnit [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) {D : Matrix m m 𝕜} (hD : IsUnit D)
    (hDh : D.IsHermitian) (A : Matrix m r 𝕜) :
    (D⁻¹ * H * D⁻¹).gramDeflate (D * A) = D⁻¹ * H.gramDeflate A * D⁻¹ := by
  have hDinvH : D⁻¹ᴴ = D⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hDh.eq]
  have h := hH.gramDeflate_conj_isUnit hD A
  simpa only [hDinvH, hDh.eq] using h

/-- **Spectral trace lower bound for rank-`r` Gram deflation**: for any positive-semidefinite
`H : Matrix m m 𝕜` and any `L : Matrix m r 𝕜` with `Fintype.card r ≤ Fintype.card m`, the trace of
`H.gramDeflate L` is bounded below by the sum of the smallest `Fintype.card m - Fintype.card r`
eigenvalues of `H` (ordered non-increasingly by `eigenvalues₀`). -/
theorem PosSemidef.le_trace_gramDeflate [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.PosSemidef) (L : Matrix m r 𝕜)
    (hr : Fintype.card r ≤ Fintype.card m) :
    ∑ i ∈ Finset.Ico (Fintype.card r) (Fintype.card m),
        (if h : i < Fintype.card m then hH.isHermitian.eigenvalues₀ ⟨i, h⟩ else 0) ≤
      RCLike.re (H.gramDeflate L).trace := by
  classical
  have hHp : (H.gramDeflate L).PosSemidef := hH.gramDeflate_posSemidef L
  have hrank : (H - H.gramDeflate L).rank ≤ Fintype.card r := by
    have hdiff : H - H.gramDeflate L = H * L * ((Lᴴ * H * L).pinv * Lᴴ * H) := by
      rw [gramDeflate_def, sub_sub_cancel]
      simp only [Matrix.mul_assoc]
    rw [hdiff]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_width L))
  have htr : RCLike.re (H.gramDeflate L).trace =
      ∑ j : Fin (Fintype.card m), hHp.isHermitian.eigenvalues₀ j := by
    rw [hHp.isHermitian.trace_eq_sum_eigenvalues]
    simp only [map_sum, RCLike.ofReal_re]
    let e : m ≃ Fin (Fintype.card m) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
    refine Fintype.sum_equiv e
      (fun j ↦ hHp.isHermitian.eigenvalues j)
      (fun j ↦ hHp.isHermitian.eigenvalues₀ j) ?_
    intro j
    have he := hHp.isHermitian.eigenvalues_apply_equivOfCardEq (e j)
    simpa only [e, Equiv.apply_symm_apply] using he
  rw [htr]
  have hsplit : ∑ j : Fin (Fintype.card m), hHp.isHermitian.eigenvalues₀ j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card m) ↦
          (j : ℕ) < Fintype.card m - Fintype.card r), hHp.isHermitian.eigenvalues₀ j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card m) ↦
          ¬ ((j : ℕ) < Fintype.card m - Fintype.card r)), hHp.isHermitian.eigenvalues₀ j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card m) ↦ (j : ℕ) < Fintype.card m - Fintype.card r)
      (fun j ↦ hHp.isHermitian.eigenvalues₀ j)).symm
  rw [hsplit]
  have htail_nonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card m) ↦
      ¬ ((j : ℕ) < Fintype.card m - Fintype.card r)), hHp.isHermitian.eigenvalues₀ j :=
    Finset.sum_nonneg fun j _ ↦ hHp.eigenvalues₀_nonneg j
  have hhead : ∑ i ∈ Finset.Ico (Fintype.card r) (Fintype.card m),
      (if h : i < Fintype.card m then hH.isHermitian.eigenvalues₀ ⟨i, h⟩ else 0) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card m) ↦
        (j : ℕ) < Fintype.card m - Fintype.card r), hHp.isHermitian.eigenvalues₀ j := by
    have hreidx : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card m) ↦
        (j : ℕ) < Fintype.card m - Fintype.card r), hHp.isHermitian.eigenvalues₀ j =
        ∑ k ∈ Finset.range (Fintype.card m - Fintype.card r),
          if h : k < Fintype.card m then hHp.isHermitian.eigenvalues₀ ⟨k, h⟩ else 0 := by
      refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
      · intro j _
        split_ifs with h
        · rfl
        · exact (h j.isLt).elim
    have hreidx2 : ∑ k ∈ Finset.range (Fintype.card m - Fintype.card r),
        (if h : k < Fintype.card m then hHp.isHermitian.eigenvalues₀ ⟨k, h⟩ else 0) =
        ∑ i ∈ Finset.Ico (Fintype.card r) (Fintype.card m),
          if h : i - Fintype.card r < Fintype.card m then
            hHp.isHermitian.eigenvalues₀ ⟨i - Fintype.card r, h⟩ else 0 := by
      refine Finset.sum_bij (fun k _ ↦ k + Fintype.card r) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        exact ⟨i - Fintype.card r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp only [Nat.add_sub_cancel]
    rw [hreidx, hreidx2]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have h1 : i < Fintype.card m := hi.2
    have h2 : i - Fintype.card r < Fintype.card m := by omega
    split_ifs
    exact hH.isHermitian.eigenvalues₀_le_of_rank_sub_le hHp.isHermitian hrank (by simp; omega)
  linarith

end Properties

section Witnesses

/-- Non-vacuity and sharpness witness on `Fin 2`: deflating `diag(4, 1)` along `e₀` gives
`diag(0, 1)` with `H_⊥ * L = 0` and trace `1`, matching the smallest eigenvalue `1`. -/
theorem gramDeflate_fin_two_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    H.PosSemidef ∧ H.gramDeflate L * L = 0 ∧ (H.gramDeflate L).trace = 1 := by
  intro H L
  have hH : H.PosSemidef := by
    have hfac : (Matrix.diagonal ![(2 : ℝ), 1])ᴴ * Matrix.diagonal ![(2 : ℝ), 1] = H := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]; norm_num
    rw [← hfac]
    exact posSemidef_conjTranspose_mul_self _
  have hLHL : Lᴴ * H * L = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [H, L, Matrix.mul_apply]
  have hpinv : (Lᴴ * H * L).pinv = ((4 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hLHL]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  have hdef : H.gramDeflate L = Matrix.diagonal ![0, 1] := by
    rw [gramDeflate_def, hpinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, L, Matrix.mul_apply]
  refine ⟨hH, hH.gramDeflate_mul_right L, ?_⟩
  rw [hdef]
  simp [Matrix.trace]

end Witnesses

end Matrix
