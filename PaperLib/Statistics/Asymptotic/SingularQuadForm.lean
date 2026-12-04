/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Singular Gaussian Quadratic Forms and Asymptotic Moore–Penrose Wald Theory

This module develops the exact finite-sample distribution and asymptotic limit theory of Euclidean
quadratic forms weighted by the Moore–Penrose pseudoinverse `S.pinv` of a possibly singular positive
semidefinite covariance matrix `S`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Spectral, kernel, and Borel-measurability properties of `Matrix.pinv`**: unitary spectral
   representation of the Moore–Penrose pseudoinverse of any Hermitian matrix, nonnegativity and
   kernel/strict-positivity characterizations of `matrixQuadForm S.pinv μ` for `S.PosSemidef`, and
   Borel measurability of `Matrix.pinv` on arbitrary finite index types.
2. **Cochran–Mathai–Provost singular Gaussian quadratic form theorem**: exact noncentral and
   central chi-squared pushforward and `HasLaw` identifications for `matrixQuadForm S.pinv` under
   `multivariateGaussian m S` with `S.rank` degrees of freedom.
3. **Singular Wald asymptotic chi-squared convergence and divergence under alternatives**:
   asymptotic equivalence between the empirical singular Wald statistic
   `n * matrixQuadForm (S_hat n).pinv (Y n)` and the oracle form `matrixQuadForm S.pinv (√n • Y n)`,
   asymptotic `chiSquaredMeasure (S.rank : ℝ)` convergence under `√n • Y n → N(0, S)` and entrywise
   consistency `(S_hat n).pinv → S.pinv`, and divergence in probability above every threshold `M`
   under fixed alternatives `Y n → μ` with `S.pinv.toEuclideanLin μ ≠ 0`.
4. **Explicit `Fin 2` positive and kernel-sharpness witnesses**: concrete rank-1 singular
   covariance witnesses on `S = !![1, -1; -1, 1]`.

## Main results

* `Matrix.IsHermitian.pinv_eq_spectral`,
  `Matrix.PosSemidef.matrixQuadForm_pinv_nonneg`,
  `Matrix.PosSemidef.ker_pinv_toEuclideanLin_eq_ker_toEuclideanLin`,
  `Matrix.PosSemidef.matrixQuadForm_pinv_eq_zero_iff`,
  `Matrix.PosSemidef.zero_lt_matrixQuadForm_pinv_iff`,
  `Matrix.measurable_pinv_of_fintype`: spectral formula, definite locus, and Borel measurability
  of `Matrix.pinv`.
* `ProbabilityTheory.continuous_matrixQuadForm`,
  `ProbabilityTheory.map_matrixQuadForm_pinv_multivariateGaussian`,
  `ProbabilityTheory.hasLaw_matrixQuadForm_pinv_multivariateGaussian_noncentral`,
  `ProbabilityTheory.map_matrixQuadForm_pinv_multivariateGaussian_zero`,
  `ProbabilityTheory.hasLaw_matrixQuadForm_pinv_multivariateGaussian`: continuity and exact
  (noncentral and central) chi-squared laws of singular Gaussian quadratic forms.
* `ProbabilityTheory.tendstoInDistribution_matrixQuadForm_pinv_chiSquared`,
  `ProbabilityTheory.tendsto_measureReal_abs_singularWaldStat_sub_matrixQuadForm_pinv_ge`,
  `ProbabilityTheory.tendstoInDistribution_singularWaldStat_chiSquared`,
  `ProbabilityTheory.tendsto_measureReal_singularWaldStat_gt_of_pinv_toEuclideanLin_ne_zero`:
  singular Wald asymptotic chi-squared limit and divergence under non-orthogonal alternatives.
* `ProbabilityTheory.exists_fin_two_singular_gaussian_quadForm_chiSquared`,
  `ProbabilityTheory.exists_fin_two_singular_quadForm_ker_zero`: explicit `Fin 2` rank-1 singular
  chi-squared and kernel-sharpness witnesses.

## References

* A. M. Mathai and S. B. Provost, *Quadratic Forms in Random Variables: Theory and Applications*,
  Marcel Dekker (1992), Corollary 5.1.2a, ISBN 978-0-8247-8691-5.
* D. S. Moore, "Generalized inverses, Wald's method, and the construction of chi-squared tests of
  fit," *Journal of the American Statistical Association* **72** (1977), 131–137,
  doi:10.1080/01621459.1977.10479921.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998),
  doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.

## Tags

Moore–Penrose pseudoinverse, singular covariance, Gaussian quadratic form, chi-squared
distribution, Wald test
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Spectral Representation, Definite Locus, and Measurability of `Matrix.pinv` -/

namespace Matrix

section SpectralAndQuadForm

private lemma pinv_diagonal_rclike {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (d : m → 𝕜) : (diagonal d).pinv = diagonal (fun i ↦ (d i)⁻¹) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]
  · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]

private lemma pinv_conj_of_isometry {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) (B : Matrix n n 𝕜) :
    (U * B * Uᴴ).pinv = U * B.pinv * Uᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc
      (U * B * Uᴴ) * (U * B.pinv * Uᴴ) * (U * B * Uᴴ)
          = U * (B * (Uᴴ * U) * B.pinv * (Uᴴ * U) * B) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (B * B.pinv * B) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      _ = U * B * Uᴴ := by rw [mul_pinv_mul_self]
  · calc
      (U * B.pinv * Uᴴ) * (U * B * Uᴴ) * (U * B.pinv * Uᴴ)
          = U * (B.pinv * (Uᴴ * U) * B * (Uᴴ * U) * B.pinv) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (B.pinv * B * B.pinv) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      _ = U * B.pinv * Uᴴ := by rw [pinv_mul_self_mul_pinv]
  · rw [show (U * B * Uᴴ) * (U * B.pinv * Uᴴ) = U * (B * (Uᴴ * U) * B.pinv) * Uᴴ by
        simp only [Matrix.mul_assoc], hU, Matrix.mul_one]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_mul_pinv B)
  · rw [show (U * B.pinv * Uᴴ) * (U * B * Uᴴ) = U * (B.pinv * (Uᴴ * U) * B) * Uᴴ by
        simp only [Matrix.mul_assoc], hU, Matrix.mul_one]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_pinv_mul B)

/-- **Spectral representation of the Moore–Penrose pseudoinverse**: for a Hermitian matrix `C`
over `[RCLike 𝕜]`, `C.pinv = U * diagonal ((λ_i)⁻¹) * Uᴴ` where `U = hC.eigenvectorUnitary`. -/
theorem IsHermitian.pinv_eq_spectral {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {C : Matrix m m 𝕜} (hC : C.IsHermitian) :
    C.pinv = (hC.eigenvectorUnitary : Matrix m m 𝕜) *
      diagonal (fun i ↦ (((hC.eigenvalues i)⁻¹ : ℝ) : 𝕜)) *
      (hC.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  let U : Matrix m m 𝕜 := (hC.eigenvectorUnitary : Matrix m m 𝕜)
  have hspec : C = U * diagonal (fun i ↦ (hC.eigenvalues i : 𝕜)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hC.spectral_theorem
  have hU₁ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hC.eigenvectorUnitary
  conv_lhs => rw [hspec]
  rw [pinv_conj_of_isometry hU₁, pinv_diagonal_rclike]
  simp [U]

private noncomputable def spectralEigenvectorSubmatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Matrix ι {i : ι // hS.isHermitian.eigenvalues i ≠ 0} ℝ :=
  (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).submatrix id Subtype.val

private noncomputable def spectralInvSqrtDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Matrix {i : ι // hS.isHermitian.eigenvalues i ≠ 0}
      {i : ι // hS.isHermitian.eigenvalues i ≠ 0} ℝ :=
  diagonal fun j ↦ (Real.sqrt (hS.isHermitian.eigenvalues j.1))⁻¹

private noncomputable def spectralWhiteningMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Matrix {i : ι // hS.isHermitian.eigenvalues i ≠ 0} ι ℝ :=
  spectralInvSqrtDiag hS * (spectralEigenvectorSubmatrix hS)ᴴ

private lemma spectralWhiteningMatrix_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (spectralWhiteningMatrix hS)ᴴ =
      spectralEigenvectorSubmatrix hS * spectralInvSqrtDiag hS := by
  have hD_self : (spectralInvSqrtDiag hS)ᴴ = spectralInvSqrtDiag hS :=
    (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ rfl)).eq
  rw [spectralWhiteningMatrix, conjTranspose_mul, conjTranspose_conjTranspose, hD_self]

private lemma spectralWhiteningMatrix_conjTranspose_mul_self {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (spectralWhiteningMatrix hS)ᴴ * spectralWhiteningMatrix hS = S.pinv := by
  let hH := hS.isHermitian
  let d : ι → ℝ := hH.eigenvalues
  let rType := {i : ι // d i ≠ 0}
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hD_sq : spectralInvSqrtDiag hS * spectralInvSqrtDiag hS =
      diagonal (fun j : rType ↦ (d j.1)⁻¹) := by
    rw [spectralInvSqrtDiag, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun j ↦ ?_)
    rw [← mul_inv, Real.mul_self_sqrt (hS.eigenvalues_nonneg j.1)]
  have hprod : (spectralWhiteningMatrix hS)ᴴ * spectralWhiteningMatrix hS =
      spectralEigenvectorSubmatrix hS * diagonal (fun j : rType ↦ (d j.1)⁻¹) *
        (spectralEigenvectorSubmatrix hS)ᴴ := by
    rw [spectralWhiteningMatrix_conjTranspose, spectralWhiteningMatrix]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (spectralInvSqrtDiag hS), hD_sq]
  rw [hprod, hH.pinv_eq_spectral]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ext k₁ k₂
  have hL : (spectralEigenvectorSubmatrix hS * diagonal (fun j : rType ↦ (d j.1)⁻¹) *
      (spectralEigenvectorSubmatrix hS)ᴴ) k₁ k₂ =
      ∑ j : rType, U k₁ j.1 * (d j.1)⁻¹ * U k₂ j.1 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [spectralEigenvectorSubmatrix, U, mul_diagonal]
  have hR : ((hH.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i : ι ↦ (hH.eigenvalues i)⁻¹) *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ) k₁ k₂ =
      ∑ i : ι, U k₁ i * (d i)⁻¹ * U k₂ i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [U, d, mul_diagonal]
  rw [hL, hR, ← Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ d i ≠ 0)
    (fun _ ↦ by simp) (fun i ↦ U k₁ i * (d i)⁻¹ * U k₂ i)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp [hi]

private lemma spectralWhiteningMatrix_mul_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    spectralWhiteningMatrix hS * S * (spectralWhiteningMatrix hS).transpose = 1 := by
  let hH := hS.isHermitian
  let d : ι → ℝ := hH.eigenvalues
  let rType := {i : ι // d i ≠ 0}
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUCU : Uᴴ * S * U = diagonal d := by
    simpa [U, d, hH, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hsub : (spectralEigenvectorSubmatrix hS)ᴴ * S * spectralEigenvectorSubmatrix hS =
      diagonal (fun j : rType ↦ d j.1) := by
    have heq : (spectralEigenvectorSubmatrix hS)ᴴ * S * spectralEigenvectorSubmatrix hS =
        (Uᴴ * S * U).submatrix Subtype.val Subtype.val := by
      ext j₁ j₂; simp [spectralEigenvectorSubmatrix, U, Matrix.mul_apply, submatrix_apply]
    rw [heq, hUCU]
    ext j₁ j₂; simp [diagonal_apply, Subtype.coe_inj]
  have hWT : (spectralWhiteningMatrix hS).transpose =
      spectralEigenvectorSubmatrix hS * spectralInvSqrtDiag hS := by
    rw [← conjTranspose_eq_transpose_of_trivial, spectralWhiteningMatrix_conjTranspose]
  calc
    spectralWhiteningMatrix hS * S * (spectralWhiteningMatrix hS).transpose
        = spectralInvSqrtDiag hS *
            ((spectralEigenvectorSubmatrix hS)ᴴ * S * spectralEigenvectorSubmatrix hS) *
            spectralInvSqrtDiag hS := by
          rw [hWT, spectralWhiteningMatrix]; simp only [Matrix.mul_assoc]
    _ = spectralInvSqrtDiag hS * diagonal (fun j : rType ↦ d j.1) * spectralInvSqrtDiag hS := by
          rw [hsub]
    _ = diagonal (fun j : rType ↦ (Real.sqrt (d j.1))⁻¹ * d j.1 * (Real.sqrt (d j.1))⁻¹) := by
          rw [spectralInvSqrtDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    _ = 1 := by
          rw [← diagonal_one]
          refine congrArg diagonal (funext fun j ↦ ?_)
          have hpos : 0 < d j.1 := lt_of_le_of_ne (hS.eigenvalues_nonneg j.1) j.2.symm
          have hsq_ne : Real.sqrt (d j.1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          calc
            (Real.sqrt (d j.1))⁻¹ * d j.1 * (Real.sqrt (d j.1))⁻¹
                = (Real.sqrt (d j.1))⁻¹ * (Real.sqrt (d j.1) * Real.sqrt (d j.1)) *
                    (Real.sqrt (d j.1))⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
            _ = 1 := by field_simp [hsq_ne]

private lemma matrixQuadForm_pinv_eq_norm_sq_spectralWhitening {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    matrixQuadForm S.pinv x = ‖(spectralWhiteningMatrix hS).toEuclideanLin x‖ ^ 2 := by
  rw [matrixQuadForm_def, ← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    (spectralWhiteningMatrix hS) 1 x
  have h1 (y : EuclideanSpace ℝ {i : ι // hS.isHermitian.eigenvalues i ≠ 0}) :
      (1 : Matrix _ _ ℝ).toEuclideanLin y = y := by simp
  simpa only [h1, Matrix.mul_one, spectralWhiteningMatrix_conjTranspose_mul_self hS] using h.symm

/-- For a positive semidefinite real matrix `S`, `0 ≤ matrixQuadForm S.pinv x` for all `x`. -/
theorem PosSemidef.matrixQuadForm_pinv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ matrixQuadForm S.pinv x :=
  matrixQuadForm_nonneg_of_posSemidef hS.pinv x

/-- For a positive semidefinite real matrix `S`, `S.pinv.toEuclideanLin μ = 0` holds if and only if
`S.toEuclideanLin μ = 0`. -/
theorem PosSemidef.ker_pinv_toEuclideanLin_eq_ker_toEuclideanLin {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ : EuclideanSpace ℝ ι) :
    S.pinv.toEuclideanLin μ = 0 ↔ S.toEuclideanLin μ = 0 := by
  constructor
  · intro h0
    calc
      S.toEuclideanLin μ = (S * S * S.pinv).toEuclideanLin μ := by
        rw [Matrix.mul_assoc, hS.isHermitian.mul_pinv_comm, ← Matrix.mul_assoc,
          mul_pinv_mul_self]
      _ = (S * S).toEuclideanLin (S.pinv.toEuclideanLin μ) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, map_zero]
  · intro h0
    calc
      S.pinv.toEuclideanLin μ = (S.pinv * S.pinv * S).toEuclideanLin μ := by
        rw [Matrix.mul_assoc, ← hS.isHermitian.mul_pinv_comm, ← Matrix.mul_assoc,
          pinv_mul_self_mul_pinv]
      _ = (S.pinv * S.pinv).toEuclideanLin (S.toEuclideanLin μ) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, map_zero]

/-- For a positive semidefinite real matrix `S`, `matrixQuadForm S.pinv μ = 0` holds if and only if
`S.pinv.toEuclideanLin μ = 0`. -/
@[simp, grind =]
theorem PosSemidef.matrixQuadForm_pinv_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ : EuclideanSpace ℝ ι) :
    matrixQuadForm S.pinv μ = 0 ↔ S.pinv.toEuclideanLin μ = 0 := by
  rw [matrixQuadForm_pinv_eq_norm_sq_spectralWhitening hS μ, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun hW ↦ ?_, fun h0 ↦ ?_⟩
  · calc
      S.pinv.toEuclideanLin μ
          = ((spectralWhiteningMatrix hS)ᴴ * spectralWhiteningMatrix hS).toEuclideanLin μ := by
            rw [spectralWhiteningMatrix_conjTranspose_mul_self hS]
      _ = (spectralWhiteningMatrix hS)ᴴ.toEuclideanLin
            ((spectralWhiteningMatrix hS).toEuclideanLin μ) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hW, map_zero]
  · have hq : matrixQuadForm S.pinv μ = 0 := by rw [matrixQuadForm_def, h0, inner_zero_right]
    rwa [matrixQuadForm_pinv_eq_norm_sq_spectralWhitening hS μ, sq_eq_zero_iff,
      norm_eq_zero] at hq

/-- **Strict positivity characterization of the Moore–Penrose quadratic form**: for `S.PosSemidef`
and `μ : EuclideanSpace ℝ ι`, `0 < matrixQuadForm S.pinv μ ↔ S.pinv.toEuclideanLin μ ≠ 0`. -/
theorem PosSemidef.zero_lt_matrixQuadForm_pinv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ : EuclideanSpace ℝ ι) :
    0 < matrixQuadForm S.pinv μ ↔ S.pinv.toEuclideanLin μ ≠ 0 := by
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ lt_of_le_of_ne (hS.matrixQuadForm_pinv_nonneg μ) ?_⟩
  · rw [(hS.matrixQuadForm_pinv_eq_zero_iff μ).mpr h0] at hpos
    exact lt_irrefl 0 hpos
  · exact fun h0 ↦ hne ((hS.matrixQuadForm_pinv_eq_zero_iff μ).mp h0.symm)

end SpectralAndQuadForm

section Measurability

private lemma submatrix_pinv_equiv {R m n m' n' : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n R) :
    (A.submatrix e₁ e₂).pinv = A.pinv.submatrix e₂ e₁ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, mul_pinv_mul_self]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, pinv_mul_self_mul_pinv]
  · rw [submatrix_mul_equiv, IsHermitian, conjTranspose_submatrix, (isHermitian_mul_pinv A).eq]
  · rw [submatrix_mul_equiv, IsHermitian, conjTranspose_submatrix, (isHermitian_pinv_mul A).eq]

/-- **Borel measurability of the Moore–Penrose pseudoinverse on arbitrary finite index types**:
`Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ` is Borel measurable. -/
@[fun_prop]
theorem measurable_pinv_of_fintype {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ) := by
  let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e₂ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hfun : (Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ) =
      fun A ↦ ((A.submatrix e₁.symm e₂.symm).pinv).submatrix e₂ e₁ := by
    funext A
    rw [submatrix_pinv_equiv e₁.symm e₂.symm A]
    ext i j; simp
  rw [hfun]
  have hsub₁ : Measurable fun A : Matrix m n ℝ ↦ A.submatrix e₁.symm e₂.symm :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hsub₂ : Measurable fun B : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) ℝ ↦
      B.submatrix e₂ e₁ :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  exact hsub₂.comp (Matrix.measurable_pinv.comp hsub₁)

end Measurability

end Matrix

/-! ### 2. Cochran–Mathai–Provost Singular Gaussian Quadratic Form Theorem -/

namespace ProbabilityTheory

section SingularGaussianQuadForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Euclidean quadratic form `matrixQuadForm A : EuclideanSpace ℝ ι → ℝ` is continuous. -/
@[fun_prop]
theorem continuous_matrixQuadForm (A : Matrix ι ι ℝ) : Continuous (matrixQuadForm A) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  have heq : matrixQuadForm A = fun x ↦ ⟪x, L x⟫ := by
    funext x; simp [matrixQuadForm_def, L]
  rw [heq]; fun_prop

/-- **Exact noncentral chi-squared pushforward law of a singular Gaussian quadratic form**: for
`S.PosSemidef` and any mean `m : EuclideanSpace ℝ ι`, pushing `multivariateGaussian m S` forward
along `matrixQuadForm S.pinv` yields `noncentralChiSquaredMeasure (S.rank : ℝ)` with noncentrality
parameter `matrixQuadForm S.pinv m`. -/
theorem map_matrixQuadForm_pinv_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (matrixQuadForm S.pinv) =
      noncentralChiSquaredMeasure (S.rank : ℝ)
        (NNReal.mk (matrixQuadForm S.pinv m) (hS.matrixQuadForm_pinv_nonneg m)) := by
  let W_mat := Matrix.spectralWhiteningMatrix hS
  have hcomp : matrixQuadForm S.pinv =
      (fun y : EuclideanSpace ℝ {i : ι // hS.isHermitian.eigenvalues i ≠ 0} ↦ ‖y‖ ^ 2) ∘
        (fun x ↦ W_mat.toEuclideanLin x) :=
    funext (Matrix.matrixQuadForm_pinv_eq_norm_sq_spectralWhitening hS)
  have hmap_W : (multivariateGaussian m S).map (fun x ↦ W_mat.toEuclideanLin x) =
      multivariateGaussian (W_mat.toEuclideanLin m) 1 := by
    simpa only [W_mat, add_zero, Matrix.spectralWhiteningMatrix_mul_mul_transpose hS] using
      map_affine_multivariateGaussian m hS W_mat 0
  have hrank : (Fintype.card {i : ι // hS.isHermitian.eigenvalues i ≠ 0} : ℝ) = (S.rank : ℝ) :=
    congrArg Nat.cast hS.isHermitian.rank_eq_card_non_zero_eigs.symm
  calc
    (multivariateGaussian m S).map (matrixQuadForm S.pinv)
        = ((multivariateGaussian m S).map (fun x ↦ W_mat.toEuclideanLin x)).map
            (fun y ↦ ‖y‖ ^ 2) := by
          rw [hcomp, Measure.map_map (by fun_prop) (by fun_prop)]
    _ = noncentralChiSquaredMeasure
          (Fintype.card {i : ι // hS.isHermitian.eigenvalues i ≠ 0})
          (‖W_mat.toEuclideanLin m‖₊ ^ 2) := by
          rw [hmap_W, map_norm_sq_multivariateGaussian_noncentral]
    _ = noncentralChiSquaredMeasure (S.rank : ℝ)
          (NNReal.mk (matrixQuadForm S.pinv m) (hS.matrixQuadForm_pinv_nonneg m)) := by
          rw [hrank]
          congr 1
          apply NNReal.eq
          simpa only [W_mat, NNReal.coe_pow, coe_nnNorm, NNReal.coe_mk] using
            (Matrix.matrixQuadForm_pinv_eq_norm_sq_spectralWhitening hS m).symm

/-- Random-vector `HasLaw` form of `ProbabilityTheory.map_matrixQuadForm_pinv_multivariateGaussian`
for general mean `m`. -/
theorem hasLaw_matrixQuadForm_pinv_multivariateGaussian_noncentral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ matrixQuadForm S.pinv (Z ω))
      (noncentralChiSquaredMeasure (S.rank : ℝ)
        (NNReal.mk (matrixQuadForm S.pinv m) (hS.matrixQuadForm_pinv_nonneg m))) P :=
  (HasLaw.mk (continuous_matrixQuadForm S.pinv).measurable.aemeasurable
    (map_matrixQuadForm_pinv_multivariateGaussian hS m)).fun_comp hZ

/-- **Centered singular Gaussian quadratic form pushforward law**: for `S.PosSemidef`, pushing
`multivariateGaussian 0 S` forward along `matrixQuadForm S.pinv` yields
`chiSquaredMeasure (S.rank : ℝ)`. -/
theorem map_matrixQuadForm_pinv_multivariateGaussian_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (matrixQuadForm S.pinv) =
      chiSquaredMeasure (S.rank : ℝ) := by
  rw [map_matrixQuadForm_pinv_multivariateGaussian hS 0]
  have h0 : NNReal.mk (matrixQuadForm S.pinv 0) (hS.matrixQuadForm_pinv_nonneg 0) = 0 :=
    NNReal.eq (by simp)
  rw [h0, noncentralChiSquaredMeasure_zero_noncentrality]

/-- **Cochran–Mathai–Provost Singular Gaussian Quadratic Form Theorem**
(Mathai & Provost 1992, Corollary 5.1.2a): if `Z : Ω → EuclideanSpace ℝ ι` has law
`multivariateGaussian 0 S` under `P` where `S.PosSemidef`, then
`fun ω ↦ matrixQuadForm S.pinv (Z ω)` has law `chiSquaredMeasure (S.rank : ℝ)`. -/
theorem hasLaw_matrixQuadForm_pinv_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ matrixQuadForm S.pinv (Z ω)) (chiSquaredMeasure (S.rank : ℝ)) P :=
  (HasLaw.mk (continuous_matrixQuadForm S.pinv).measurable.aemeasurable
    (map_matrixQuadForm_pinv_multivariateGaussian_zero hS)).fun_comp hZ

end SingularGaussianQuadForm

/-! ### 3. Singular Wald Asymptotic Chi-Squared Convergence and Divergence under Alternatives -/

section SingularWaldAsymptotics

private lemma inner_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    ⟪x, A.toEuclideanLin x⟫ = ∑ j : ι, ∑ k : ι, x j * x k * A j k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma aemeasurable_matrixQuadForm_pinv {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {M : Ω → Matrix ι ι ℝ}
    (hX : AEMeasurable X P) (hM : ∀ j k, AEMeasurable (fun ω ↦ M ω j k) P) :
    AEMeasurable (fun ω ↦ matrixQuadForm (M ω).pinv (X ω)) P := by
  have hM_pi : AEMeasurable M P :=
    aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr (hM j)
  have hpinv : AEMeasurable (fun ω ↦ (M ω).pinv) P :=
    Matrix.measurable_pinv_of_fintype.comp_aemeasurable hM_pi
  simp_rw [matrixQuadForm_def, inner_toEuclideanLin_eq_sum]
  refine Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp_aemeasurable hX).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp_aemeasurable hX)).mul
    (Matrix.measurable_apply.comp_aemeasurable hpinv)

private lemma natCast_mul_matrixQuadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (A : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    (n : ℝ) * matrixQuadForm A y = matrixQuadForm A (Real.sqrt (n : ℝ) • y) := by
  rw [matrixQuadForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma abs_inner_toEuclideanLin_le_sum_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ) :
    |⟪x, D.toEuclideanLin x⟫| ≤ ‖x‖ ^ 2 * ∑ j : ι, ∑ k : ι, |D j k| := by
  rw [inner_toEuclideanLin_eq_sum, sq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hx : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hy : |x k| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

private lemma one_sub_measureReal_le_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {G B : Set Ω} (hsub : Gᶜ ⊆ B) :
    1 - P.real B ≤ P.real G := by
  let T : Set Ω := toMeasurable P Gᶜ
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable P Gᶜ
  have hT_compl_sub : Tᶜ ⊆ G := compl_subset_comm.mp (subset_toMeasurable P Gᶜ)
  have hT_eq : P.real T = P.real Gᶜ := by simp [T, Measure.real_def, measure_toMeasurable]
  have hcompl : P.real Tᶜ = 1 - P.real T := by
    rw [measureReal_compl hT_meas]; simp [Measure.real]
  linarith [measureReal_mono (μ := P) hsub, measureReal_mono (μ := P) hT_compl_sub]

private lemma exists_deltas_matrixQuadForm_gt_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {μ : EuclideanSpace ℝ ι} (hS : S.PosSemidef)
    (hμ : S.pinv.toEuclideanLin μ ≠ 0) :
    ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ (y : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ),
      ‖y - μ‖ < δ₁ → (∀ j k : ι, |A j k - S.pinv j k| < δ₂) →
        matrixQuadForm S.pinv μ / 2 < matrixQuadForm A y := by
  let q₀ : ℝ := matrixQuadForm S.pinv μ
  have hq₀_pos : 0 < q₀ := (hS.zero_lt_matrixQuadForm_pinv_iff μ).mpr hμ
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp (continuous_matrixQuadForm S.pinv).continuousAt (q₀ / 4)
      (by positivity)
  let δ₁ : ℝ := min δ₀ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos zero_lt_one
  let R : ℝ := ‖μ‖ + 1
  have hR_pos : 0 < R := by positivity
  let N_card : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
  have hN_pos : 0 < N_card := by positivity
  let δ₂ : ℝ := (q₀ / 4) / (R ^ 2 * N_card)
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, fun y A hy hA ↦ ?_⟩
  have hy_δ₀ : dist y μ < δ₀ := by
    rw [dist_eq_norm]; exact hy.trans_le (min_le_left δ₀ 1)
  have hq_diff : |matrixQuadForm S.pinv y - q₀| < q₀ / 4 := by
    simpa only [Real.dist_eq, q₀] using hδ₀ hy_δ₀
  have hnorm_y : ‖y‖ ≤ R := by
    calc
      ‖y‖ = ‖μ + (y - μ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖μ‖ + ‖y - μ‖ := norm_add_le _ _
      _ ≤ ‖μ‖ + 1 := by linarith [hy.le.trans (min_le_right δ₀ 1)]
  have hsum_le : ∑ j : ι, ∑ k : ι, |(A - S.pinv) j k| ≤ (Fintype.card ι : ℝ) ^ 2 * δ₂ := by
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ (hA j k).le).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hmat_diff : |matrixQuadForm A y - matrixQuadForm S.pinv y| < q₀ / 4 := by
    have hid : matrixQuadForm A y - matrixQuadForm S.pinv y =
        ⟪y, (A - S.pinv).toEuclideanLin y⟫ := by
      rw [matrixQuadForm_def, matrixQuadForm_def, ← inner_sub_right, ← LinearMap.sub_apply,
        ← map_sub]
    rw [hid]
    calc
      |⟪y, (A - S.pinv).toEuclideanLin y⟫|
          ≤ ‖y‖ ^ 2 * ∑ j : ι, ∑ k : ι, |(A - S.pinv) j k| :=
        abs_inner_toEuclideanLin_le_sum_abs y (A - S.pinv)
      _ ≤ R ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * δ₂) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_y 2) hsum_le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (by positivity)
      _ < R ^ 2 * (N_card * δ₂) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by dsimp [N_card]; linarith) hδ₂_pos)
          (sq_pos_of_pos hR_pos)
      _ = q₀ / 4 := by dsimp [δ₂]; field_simp [hR_pos.ne', hN_pos.ne']
  linarith [(abs_lt.mp hq_diff).1, (abs_lt.mp hmat_diff).1]

/-- **Oracle singular quadratic form chi-squared limit**: if `X i → Z` in distribution along `l`
with `HasLaw Z (multivariateGaussian 0 S) P'` (`S.PosSemidef`), then
`fun i ω ↦ matrixQuadForm S.pinv (X i ω)` converges in distribution along `l` to any `W` with law
`chiSquaredMeasure (S.rank : ℝ)`. -/
theorem tendstoInDistribution_matrixQuadForm_pinv_chiSquared
    {ι_idx ι Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι_idx → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι_idx) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι_idx} {X : (i : ι_idx) → Ω i → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {W : Ω'' → ℝ} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : TendstoInDistribution X l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hW : HasLaw W (chiSquaredMeasure (S.rank : ℝ)) P'') :
    TendstoInDistribution (fun i ω ↦ matrixQuadForm S.pinv (X i ω)) l W P P'' := by
  have hQ_lim := hX.continuous_comp (g := matrixQuadForm S.pinv) (continuous_matrixQuadForm S.pinv)
  have hZ_law := hasLaw_matrixQuadForm_pinv_multivariateGaussian hS hZ
  exact (tendstoInDistribution_congr_target_law hZ_law.aemeasurable hW.aemeasurable
    (hZ_law.map_eq.trans hW.map_eq.symm)).mp hQ_lim

/-- **Asymptotic equivalence of the singular Wald statistic and the oracle Moore–Penrose quadratic
form**: if `√n • Y n → Z` in distribution and `(S_hat n).pinv → S.pinv` entrywise in
`(P n).real`-probability, then
`(n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω) - matrixQuadForm S.pinv (√n • Y n ω) → 0` in
`(P n).real`-probability. -/
theorem tendsto_measureReal_abs_singularWaldStat_sub_matrixQuadForm_pinv_ge
    {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {S_hat : (n : ℕ) → Ω n → Matrix ι ι ℝ} {S : Matrix ι ι ℝ}
    (hY : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • Y n ω) atTop Z P P')
    (hS_pinv : ∀ j k : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(S_hat n ω).pinv j k - S.pinv j k|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (P n).real
      {ω | ε ≤ |(n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω) -
        matrixQuadForm S.pinv (Real.sqrt (n : ℝ) • Y n ω)|}) atTop (𝓝 0) := by
  simp_rw [natCast_mul_matrixQuadForm_eq, matrixQuadForm_def]
  exact tendsto_measureReal_abs_inner_matrix_diff_ge hY hS_pinv hε

/-- **Singular Wald Asymptotic Chi-Squared Convergence**: if `√n • Y n → Z` in distribution with
`HasLaw Z (multivariateGaussian 0 S) P'` (`S.PosSemidef`), `S_hat n` has `P n`-almost-everywhere
measurable entries, and `(S_hat n).pinv → S.pinv` entrywise in `(P n).real`-probability, then
`fun ω ↦ (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω)` converges in distribution as `n → ∞`
to any `W : Ω'' → ℝ` with `HasLaw W (chiSquaredMeasure (S.rank : ℝ)) P''`. -/
theorem tendstoInDistribution_singularWaldStat_chiSquared
    {ι Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {S_hat : (n : ℕ) → Ω n → Matrix ι ι ℝ} {S : Matrix ι ι ℝ} {W : Ω'' → ℝ}
    (hS : S.PosSemidef)
    (hY : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • Y n ω) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hS_meas : ∀ n j k, AEMeasurable (fun ω ↦ S_hat n ω j k) (P n))
    (hS_pinv : ∀ j k : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(S_hat n ω).pinv j k - S.pinv j k|}) atTop (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (S.rank : ℝ)) P'') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω)) atTop W P P'' := by
  have hQ := tendstoInDistribution_matrixQuadForm_pinv_chiSquared hS hY hZ hW
  have hmeas (n : ℕ) :
      AEMeasurable (fun ω ↦ (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω)) (P n) := by
    simp_rw [natCast_mul_matrixQuadForm_eq]
    exact aemeasurable_matrixQuadForm_pinv (hY.forall_aemeasurable n) (hS_meas n)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ hmeas fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_abs_singularWaldStat_sub_matrixQuadForm_pinv_ge hY hS_pinv hε

/-- **Singular Wald Divergence under Non-Orthogonal Alternatives**: if `Y n → μ` in probability,
`(S_hat n).pinv → S.pinv` entrywise in probability, `S.PosSemidef`, and
`S.pinv.toEuclideanLin μ ≠ 0`, then for every threshold `M : ℝ`,
`(P n).real {ω | M < (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω)} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_singularWaldStat_gt_of_pinv_toEuclideanLin_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} {S_hat : (n : ℕ) → Ω n → Matrix ι ι ℝ}
    {S : Matrix ι ι ℝ} {μ : EuclideanSpace ℝ ι}
    (hS : S.PosSemidef) (hμ : S.pinv.toEuclideanLin μ ≠ 0)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖Y n ω - μ‖}) atTop (𝓝 0))
    (hS_pinv : ∀ j k : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(S_hat n ω).pinv j k - S.pinv j k|}) atTop (𝓝 0))
    (M : ℝ) :
    Tendsto (fun (n : ℕ) ↦ (P n).real
      {ω | M < (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω)}) atTop (𝓝 1) := by
  -- Step 1: Isolate positive tolerances `δ₁, δ₂` forcing `matrixQuadForm A y > q₀ / 2`.
  let q₀ : ℝ := matrixQuadForm S.pinv μ
  have hq₀_pos : 0 < q₀ := (hS.zero_lt_matrixQuadForm_pinv_iff μ).mpr hμ
  obtain ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, hquad_gt⟩ := exists_deltas_matrixQuadForm_gt_half hS hμ
  -- Step 2: Show the union bound for the bad event tends to `0` and `n * (q₀ / 2)` exceeds `M`.
  have hbad_tend : Tendsto (fun n ↦
      (P n).real {ω | δ₁ ≤ ‖Y n ω - μ‖} +
        ∑ p : ι × ι, (P n).real {ω | δ₂ ≤ |(S_hat n ω).pinv p.1 p.2 - S.pinv p.1 p.2|})
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦
        ∑ p : ι × ι, (P n).real {ω | δ₂ ≤ |(S_hat n ω).pinv p.1 p.2 - S.pinv p.1 p.2|})
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum (Finset.univ : Finset (ι × ι)) fun p _ ↦ hS_pinv p.1 p.2 δ₂ hδ₂_pos
    simpa only [add_zero] using (hY δ₁ hδ₁_pos).add hsum
  have hscale : ∀ᶠ n : ℕ in atTop, max M 0 + 1 ≤ (n : ℝ) * (q₀ / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hq₀_pos)).eventually
      (eventually_ge_atTop (max M 0 + 1))
  -- Step 3: Squeeze `(P n).real {M < n * Q_{(S_hat n)⁺}(Y n)}` between `1 - bad_n` and `1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hbad_tend)
    tendsto_const_nhds
    (hscale.mono fun n hn ↦ ?_)
    (Eventually.of_forall fun n ↦ measureReal_le_one)
  have hcompl_sub :
      ({ω : Ω n | M < (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω)})ᶜ ⊆
        {ω : Ω n | δ₁ ≤ ‖Y n ω - μ‖} ∪
          ⋃ p : ι × ι, {ω : Ω n | δ₂ ≤ |(S_hat n ω).pinv p.1 p.2 - S.pinv p.1 p.2|} :=
    fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
        not_lt] at hω ⊢
      by_contra! hgood
      rcases hgood with ⟨hY_lt, hS_lt⟩
      have hq_lower : q₀ / 2 < matrixQuadForm (S_hat n ω).pinv (Y n ω) :=
        hquad_gt (Y n ω) (S_hat n ω).pinv hY_lt fun j k ↦ hS_lt (j, k)
      have hn_pos : 0 < (n : ℝ) := by
        by_contra! hn0
        have hn_eq : (n : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg n)
        rw [hn_eq, zero_mul] at hn
        linarith [le_max_right M 0]
      have hstat_gt : M < (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω) :=
        calc
          M ≤ max M 0 := le_max_left M 0
          _ < max M 0 + 1 := by linarith
          _ ≤ (n : ℝ) * (q₀ / 2) := hn
          _ < (n : ℝ) * matrixQuadForm (S_hat n ω).pinv (Y n ω) :=
            mul_lt_mul_of_pos_left hq_lower hn_pos
      exact not_lt_of_ge hω hstat_gt
  have hcompl_bound := one_sub_measureReal_le_of_compl_subset (P n) hcompl_sub
  have hunion_bound := measureReal_union_le (μ := P n) {ω | δ₁ ≤ ‖Y n ω - μ‖}
    (⋃ p : ι × ι, {ω | δ₂ ≤ |(S_hat n ω).pinv p.1 p.2 - S.pinv p.1 p.2|})
  have hiUnion_bound := measureReal_iUnion_fintype_le (μ := P n)
    (fun p : ι × ι ↦ {ω | δ₂ ≤ |(S_hat n ω).pinv p.1 p.2 - S.pinv p.1 p.2|})
  linarith

end SingularWaldAsymptotics

/-! ### 4. Standard-Axiom `Fin 2` Positive and Kernel-Sharpness Witnesses -/

section FinTwoWitnesses

private def finTwoSingularCov : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

private lemma finTwoSingularCov_eq_gram :
    (!![(1 : ℝ), -1] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ * !![(1 : ℝ), -1] = finTwoSingularCov := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoSingularCov, Matrix.mul_apply]

private lemma finTwoSingularCov_posSemidef : finTwoSingularCov.PosSemidef := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  have hpsd := (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)).conjTranspose_mul_mul_same B
  rwa [Matrix.mul_one, finTwoSingularCov_eq_gram] at hpsd

private lemma finTwoSingularCov_det_eq_zero : finTwoSingularCov.det = 0 := by
  simp [finTwoSingularCov, Matrix.det_fin_two]

private lemma finTwoSingularCov_rank_eq_one : finTwoSingularCov.rank = 1 := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  have hle1 : finTwoSingularCov.rank ≤ 1 := by
    rw [← finTwoSingularCov_eq_gram]
    exact (Matrix.rank_mul_le_right Bᴴ B).trans (by simpa using Matrix.rank_le_card_height B)
  have hne0 : finTwoSingularCov.rank ≠ 0 := by
    intro h0
    have hbot : LinearMap.range finTwoSingularCov.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hmem : finTwoSingularCov.mulVecLin ![1, 0] ∈
        LinearMap.range finTwoSingularCov.mulVecLin := ⟨![1, 0], rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h00 := congrFun hmem 0
    norm_num [finTwoSingularCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
  omega

private lemma finTwoSingularCov_pinv :
    finTwoSingularCov.pinv = !![(1 / 4 : ℝ), -(1 / 4); -(1 / 4), 1 / 4] := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), -(1 / 4); -(1 / 4), 1 / 4]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoSingularCov, G, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoSingularCov, G, Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoSingularCov, G, Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoSingularCov, G, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Rank-1 singular Gaussian quadratic form witness on `Fin 2`**: for the singular positive
semidefinite matrix `S = !![1, -1; -1, 1]` on `EuclideanSpace ℝ (Fin 2)` (`S.det = 0`,
`S.rank = 1`), `fun z ↦ matrixQuadForm S.pinv z` under `multivariateGaussian 0 S` has law
`chiSquaredMeasure 1`. -/
theorem exists_fin_two_singular_gaussian_quadForm_chiSquared :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    S.PosSemidef ∧ S.det = 0 ∧ ¬ S.PosDef ∧ S.rank = 1 ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ matrixQuadForm S.pinv z)
        (chiSquaredMeasure 1) (multivariateGaussian 0 S) ∧
      (multivariateGaussian 0 S).map (matrixQuadForm S.pinv) = chiSquaredMeasure 1 := by
  intro S
  have hS : S = finTwoSingularCov := rfl
  have hpsd : S.PosSemidef := hS ▸ finTwoSingularCov_posSemidef
  have hdet : S.det = 0 := hS ▸ finTwoSingularCov_det_eq_zero
  have hnot_pd : ¬ S.PosDef := fun hpd ↦ hpd.det_pos.ne' hdet
  have hrank : S.rank = 1 := hS ▸ finTwoSingularCov_rank_eq_one
  have hid_law : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw := hasLaw_matrixQuadForm_pinv_multivariateGaussian hpsd hid_law
  have hmap := map_matrixQuadForm_pinv_multivariateGaussian_zero hpsd
  rw [hrank, Nat.cast_one] at hlaw hmap
  exact ⟨hpsd, hdet, hnot_pd, hrank, hlaw, hmap⟩

/-- **Kernel-sharpness witness on `Fin 2`**: for the singular positive semidefinite matrix
`S = !![1, -1; -1, 1]`, the nonzero vector `μ = (1, 1)` lies in `ker(S)` and satisfies both
`S.pinv.toEuclideanLin μ = 0` and `matrixQuadForm S.pinv μ = 0` (so the constant singular Wald
statistic vanishes identically), whereas `μ' = (1, -1)` satisfies `S.pinv.toEuclideanLin μ' ≠ 0`
and `matrixQuadForm S.pinv μ' = 1 > 0`. -/
theorem exists_fin_two_singular_quadForm_ker_zero :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let μ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
    let μ' : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -1]
    S.PosSemidef ∧ μ ≠ 0 ∧ S.toEuclideanLin μ = 0 ∧ S.pinv.toEuclideanLin μ = 0 ∧
      matrixQuadForm S.pinv μ = 0 ∧ S.pinv.toEuclideanLin μ' ≠ 0 ∧
      matrixQuadForm S.pinv μ' = 1 := by
  intro S μ μ'
  have hS : S = finTwoSingularCov := rfl
  have hpsd : S.PosSemidef := hS ▸ finTwoSingularCov_posSemidef
  have hpinv : S.pinv = !![(1 / 4 : ℝ), -(1 / 4); -(1 / 4), 1 / 4] :=
    hS ▸ finTwoSingularCov_pinv
  have hμ_ne : μ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [μ] at h0
  have hSμ : S.toEuclideanLin μ = 0 := by
    ext i; fin_cases i <;>
      norm_num [S, μ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hpinv_μ : S.pinv.toEuclideanLin μ = 0 :=
    (hpsd.ker_pinv_toEuclideanLin_eq_ker_toEuclideanLin μ).mpr hSμ
  have hquad_μ : matrixQuadForm S.pinv μ = 0 :=
    (hpsd.matrixQuadForm_pinv_eq_zero_iff μ).mpr hpinv_μ
  have hquad_μ' : matrixQuadForm S.pinv μ' = 1 := by
    rw [matrixQuadForm_def, hpinv]
    norm_num [μ', PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hpinv_μ' : S.pinv.toEuclideanLin μ' ≠ 0 :=
    (hpsd.zero_lt_matrixQuadForm_pinv_iff μ').mp (by linarith)
  exact ⟨hpsd, hμ_ne, hSμ, hpinv_μ, hquad_μ, hpinv_μ', hquad_μ'⟩

end FinTwoWitnesses

end ProbabilityTheory

end
