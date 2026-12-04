module

public import PaperLib.Analysis.Matrix.BauerHouseholder
public import PaperLib.Analysis.Matrix.FrobeniusOperatorNorm
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.Basic
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Spatial-Temporal Kronecker Gaussian Processes, OU Forward Marginals, and Score Objectives

Develops the covariance, spectral, probabilistic, and variational theory of spatial-temporal
Kronecker Gaussian processes and their Ornstein--Uhlenbeck (OU) forward evolutions on finite
Euclidean spaces:

1. **Spatial-temporal Kronecker covariance matrices and Gaussian process kernels**:
   `ProbabilityTheory.spatialTemporalCov`, flattened matrix reindexing
   `ProbabilityTheory.spatialTemporalCovFlat`, symmetry/Hermitian/positive-(semi)definiteness
   preservation, exact squared Frobenius entry sum (`ProbabilityTheory.sum_sq_spatialTemporalCov`),
   the $\ell^2$-operator norm submultiplicativity bound
   `ProbabilityTheory.l2_opNorm_spatialTemporalCov_le`, and the product covariance kernel
   `ProbabilityTheory.spatialTemporalKernel` feeding into
   `ProbabilityTheory.gaussianProcessLaw`.
2. **Ornstein--Uhlenbeck forward scaling, spectral conditioning, and marginal law**:
   scaling coefficients `ProbabilityTheory.ouAlpha`, `ProbabilityTheory.ouSigmaSq`,
   `ProbabilityTheory.ouSigma`, the exact inverse-variance integral bound
   `ProbabilityTheory.integral_inv_ouSigmaSq_le`, the OU forward covariance matrix
   `ProbabilityTheory.ouCovMatrix`, minimum/maximum eigenvalue, inverse operator-norm, and
   spectral condition number bounds (`ProbabilityTheory.ouSigmaSq_le_minEigenvalue_ouCovMatrix`,
   `ProbabilityTheory.l2_opNorm_inv_ouCovMatrix_le`,
   `ProbabilityTheory.maxEigenvalue_ouCovMatrix_le`,
   `ProbabilityTheory.spectralCondNumber_ouCovMatrix_le`), and the forward OU Gaussian marginal law
   `ProbabilityTheory.hasLaw_ouForward`.
3. **Gaussian score functions and strongly convex quadratic variational objectives**:
   `ProbabilityTheory.gaussianScore`, exact identification of
   `PaperLib.InformationTheory.densityScore` on nondegenerate multivariate Gaussian and OU
   spatial-temporal Gaussian densities
   (`ProbabilityTheory.densityScore_multivariateGaussianPDFReal`,
   `ProbabilityTheory.densityScore_ouSpatialTemporalGaussianPDFReal`), and the quadratic score
   objective `ProbabilityTheory.quadraticScoreObj` with exact gradient, strong convexity,
   `TauCeti.HasLipschitzGrad` smoothness, completed-square identity, and unique global minimizer.
4. **Non-vacuity witness**: explicit $2 \times 2$ spatial-temporal witness
   `ProbabilityTheory.kroneckerSpatialTemporal_finTwo_witness` verifying positive definiteness,
   Gaussian density score evaluation, and unique variational score minimization.

## Main declarations

* `ProbabilityTheory.spatialTemporalCov`, `ProbabilityTheory.spatialTemporalCovFlat`,
  `ProbabilityTheory.sum_sq_spatialTemporalCov`,
  `ProbabilityTheory.l2_opNorm_spatialTemporalCov_le`,
  `ProbabilityTheory.spatialTemporalKernel`,
  `ProbabilityTheory.isCovarianceKernel_spatialTemporalKernel`.
* `ProbabilityTheory.ouAlpha`, `ProbabilityTheory.ouSigmaSq`, `ProbabilityTheory.ouSigma`,
  `ProbabilityTheory.integral_inv_ouSigmaSq_le`, `ProbabilityTheory.ouCovMatrix`,
  `ProbabilityTheory.posDef_ouCovMatrix`,
  `ProbabilityTheory.ouSigmaSq_le_minEigenvalue_ouCovMatrix`,
  `ProbabilityTheory.l2_opNorm_inv_ouCovMatrix_le`,
  `ProbabilityTheory.maxEigenvalue_ouCovMatrix_le`,
  `ProbabilityTheory.spectralCondNumber_ouCovMatrix_le`,
  `ProbabilityTheory.hasLaw_ouForward`.
* `ProbabilityTheory.gaussianScore`,
  `ProbabilityTheory.densityScore_multivariateGaussianPDFReal`,
  `ProbabilityTheory.densityScore_ouSpatialTemporalGaussianPDFReal`,
  `ProbabilityTheory.quadraticScoreObj`, `ProbabilityTheory.hasGradientAt_quadraticScoreObj`,
  `ProbabilityTheory.strongConvexOn_quadraticScoreObj`,
  `ProbabilityTheory.hasLipschitzGrad_quadraticScoreObj`,
  `ProbabilityTheory.quadraticScoreObj_eq_add`, `ProbabilityTheory.isMinOn_quadraticScoreObj`,
  `ProbabilityTheory.eq_neg_inv_of_isMinOn_quadraticScoreObj`.
* `ProbabilityTheory.kroneckerSpatialTemporal_finTwo_witness`.
-/

public section

noncomputable section

open Filter PaperLib.InformationTheory Matrix MeasureTheory Real Set
open scoped BigOperators InnerProductSpace Interval Matrix.Norms.L2Operator MatrixOrder
  RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Spatial-Temporal Kronecker Covariance and Gaussian Process Kernels -/

section SpatialTemporalCov

/-- Spatial-temporal Kronecker covariance matrix `Matrix.kronecker Γ S` on the product index
type `ι × τ`. -/
def spatialTemporalCov {ι τ : Type*} (Γ : Matrix ι ι ℝ) (S : Matrix τ τ ℝ) :
    Matrix (ι × τ) (ι × τ) ℝ :=
  Matrix.kronecker Γ S

/-- Definitional equality for `ProbabilityTheory.spatialTemporalCov`. -/
theorem spatialTemporalCov_def {ι τ : Type*} (Γ : Matrix ι ι ℝ) (S : Matrix τ τ ℝ) :
    spatialTemporalCov Γ S = Matrix.kronecker Γ S := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.spatialTemporalCov`. -/
@[simp, grind =]
theorem spatialTemporalCov_apply {ι τ : Type*} (Γ : Matrix ι ι ℝ) (S : Matrix τ τ ℝ)
    (p q : ι × τ) :
    spatialTemporalCov Γ S p q = Γ p.1 q.1 * S p.2 q.2 := by rfl

/-- Symmetry of `ProbabilityTheory.spatialTemporalCov` when both factors are symmetric. -/
theorem isSymm_spatialTemporalCov {ι τ : Type*} {Γ : Matrix ι ι ℝ} {S : Matrix τ τ ℝ}
    (hΓ : Γ.IsSymm) (hS : S.IsSymm) : (spatialTemporalCov Γ S).IsSymm := by
  ext p q
  simp [hΓ.apply, hS.apply]

/-- Hermitian symmetry of `ProbabilityTheory.spatialTemporalCov` when both factors are
Hermitian. -/
theorem isHermitian_spatialTemporalCov {ι τ : Type*} {Γ : Matrix ι ι ℝ} {S : Matrix τ τ ℝ}
    (hΓ : Γ.IsHermitian) (hS : S.IsHermitian) : (spatialTemporalCov Γ S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_spatialTemporalCov hΓ.isSymm hS.isSymm)

/-- Positive semidefiniteness of `ProbabilityTheory.spatialTemporalCov` when both factors are
positive semidefinite. -/
theorem posSemidef_spatialTemporalCov {ι τ : Type*} {Γ : Matrix ι ι ℝ}
    {S : Matrix τ τ ℝ} (hΓ : Γ.PosSemidef) (hS : S.PosSemidef) :
    (spatialTemporalCov Γ S).PosSemidef := by
  rw [spatialTemporalCov_def]
  exact hΓ.kronecker hS

/-- Positive definiteness of `ProbabilityTheory.spatialTemporalCov` when both factors are positive
definite. -/
theorem posDef_spatialTemporalCov {ι τ : Type*} {Γ : Matrix ι ι ℝ}
    {S : Matrix τ τ ℝ} (hΓ : Γ.PosDef) (hS : S.PosDef) :
    (spatialTemporalCov Γ S).PosDef := by
  rw [spatialTemporalCov_def]
  exact hΓ.kronecker hS

/-- Exact squared Frobenius entry sum of `ProbabilityTheory.spatialTemporalCov`:
$\sum_{p, q} ((\Gamma \otimes S)_{p, q})^2 =
\bigl(\sum_{i, j} \Gamma_{i, j}^2\bigr)\bigl(\sum_{a, b} S_{a, b}^2\bigr)$. -/
theorem sum_sq_spatialTemporalCov {ι τ : Type*} [Fintype ι] [Fintype τ]
    (Γ : Matrix ι ι ℝ) (S : Matrix τ τ ℝ) :
    (∑ p : ι × τ, ∑ q : ι × τ, (spatialTemporalCov Γ S p q) ^ 2) =
      (∑ i : ι, ∑ j : ι, (Γ i j) ^ 2) * (∑ a : τ, ∑ b : τ, (S a b) ^ 2) := by
  simp only [spatialTemporalCov_apply, mul_pow, Fintype.sum_prod_type]
  calc
    (∑ i : ι, ∑ a : τ, ∑ j : ι, ∑ b : τ, (Γ i j) ^ 2 * (S a b) ^ 2)
        = ∑ i : ι, ∑ a : τ, (∑ j : ι, (Γ i j) ^ 2) * (∑ b : τ, (S a b) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul_sum]
    _ = ∑ i : ι, (∑ j : ι, (Γ i j) ^ 2) * (∑ a : τ, ∑ b : τ, (S a b) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = (∑ i : ι, ∑ j : ι, (Γ i j) ^ 2) * (∑ a : τ, ∑ b : τ, (S a b) ^ 2) := by
          rw [← Finset.sum_mul]

private lemma l2_opNorm_kronecker_one_le {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ] (Γ : Matrix ι ι ℝ) :
    ‖Matrix.kronecker Γ (1 : Matrix τ τ ℝ)‖ ≤ ‖Γ‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Γ) fun x ↦ ?_
  have hrhs_nn : 0 ≤ ‖Γ‖ * ‖x‖ := mul_nonneg (norm_nonneg Γ) (norm_nonneg x)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow]
  let fiber : τ → EuclideanSpace ℝ ι := fun a ↦ WithLp.toLp 2 (fun j ↦ x (j, a))
  have hx_sq : ‖x‖ ^ 2 = ∑ a : τ, ‖fiber a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hAx_sq :
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.kronecker Γ (1 : Matrix τ τ ℝ))) x‖ ^ 2 =
        ∑ a : τ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) (fiber a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry :
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.kronecker Γ (1 : Matrix τ τ ℝ))) x) (i, a) =
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) (fiber a)) i := by
      change ((Matrix.kronecker Γ (1 : Matrix τ τ ℝ)) *ᵥ x.ofLp) (i, a) =
        (Γ *ᵥ (fiber a).ofLp) i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.kronecker, Matrix.one_apply, fiber]
    rw [hentry]
  rw [hAx_sq, hx_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hfa : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) (fiber a)‖ ≤ ‖Γ‖ * ‖fiber a‖ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ).le_opNorm (fiber a)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hfa 2

private lemma l2_opNorm_one_kronecker_le {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ] (S : Matrix τ τ ℝ) :
    ‖Matrix.kronecker (1 : Matrix ι ι ℝ) S‖ ≤ ‖S‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_
  have hrhs_nn : 0 ≤ ‖S‖ * ‖x‖ := mul_nonneg (norm_nonneg S) (norm_nonneg x)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow]
  let fiber : ι → EuclideanSpace ℝ τ := fun i ↦ WithLp.toLp 2 (fun b ↦ x (i, b))
  have hx_sq : ‖x‖ ^ 2 = ∑ i : ι, ‖fiber i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  have hBx_sq :
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.kronecker (1 : Matrix ι ι ℝ) S)) x‖ ^ 2 =
        ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) S) (fiber i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hentry :
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.kronecker (1 : Matrix ι ι ℝ) S)) x) (i, a) =
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) S) (fiber i)) a := by
      change ((Matrix.kronecker (1 : Matrix ι ι ℝ) S) *ᵥ x.ofLp) (i, a) =
        (S *ᵥ (fiber i).ofLp) a
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [Matrix.kronecker, fiber]
      · intro j _ hji
        simp [Matrix.kronecker, hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hentry]
  rw [hBx_sq, hx_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfi : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) S) (fiber i)‖ ≤ ‖S‖ * ‖fiber i‖ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm (fiber i)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hfi 2

/-- Submultiplicativity of the $\ell^2$ operator norm under Kronecker products:
$\|\Gamma \otimes S\| \le \|\Gamma\| \cdot \|S\|$. -/
theorem l2_opNorm_spatialTemporalCov_le {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ] (Γ : Matrix ι ι ℝ) (S : Matrix τ τ ℝ) :
    ‖spatialTemporalCov Γ S‖ ≤ ‖Γ‖ * ‖S‖ := by
  have hfac :
      spatialTemporalCov Γ S =
        (Matrix.kronecker Γ (1 : Matrix τ τ ℝ)) *
          (Matrix.kronecker (1 : Matrix ι ι ℝ) S) := by
    simpa only [spatialTemporalCov_def, Matrix.kronecker, Matrix.mul_one, Matrix.one_mul] using
      Matrix.mul_kronecker_mul Γ (1 : Matrix ι ι ℝ) (1 : Matrix τ τ ℝ) S
  rw [hfac]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_kronecker_one_le Γ) (l2_opNorm_one_kronecker_le S)
      (norm_nonneg _) (norm_nonneg _))

/-- Flattened spatial-temporal Kronecker covariance matrix on `Fin (N * d)` via
`finProdFinEquiv`. -/
def spatialTemporalCovFlat {N d : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (N * d)) (Fin (N * d)) ℝ :=
  (Matrix.kronecker Γ S).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional equality for `ProbabilityTheory.spatialTemporalCovFlat`. -/
theorem spatialTemporalCovFlat_def {N d : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    spatialTemporalCovFlat Γ S =
      (Matrix.kronecker Γ S).reindex finProdFinEquiv finProdFinEquiv := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.spatialTemporalCovFlat`. -/
@[simp, grind =]
theorem spatialTemporalCovFlat_apply {N d : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (p q : Fin (N * d)) :
    spatialTemporalCovFlat Γ S p q =
      Γ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        S (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by rfl

/-- Positive semidefiniteness of `ProbabilityTheory.spatialTemporalCovFlat`. -/
theorem posSemidef_spatialTemporalCovFlat {N d : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosSemidef) (hS : S.PosSemidef) :
    (spatialTemporalCovFlat Γ S).PosSemidef := by
  rw [spatialTemporalCovFlat_def]
  exact (hΓ.kronecker hS).submatrix finProdFinEquiv.symm

/-- Positive definiteness of `ProbabilityTheory.spatialTemporalCovFlat`. -/
theorem posDef_spatialTemporalCovFlat {N d : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (hS : S.PosDef) :
    (spatialTemporalCovFlat Γ S).PosDef := by
  rw [spatialTemporalCovFlat_def]
  exact (hΓ.kronecker hS).submatrix finProdFinEquiv.symm.injective

/-- Spatial-temporal product Gaussian process kernel
`k((s, a), (t, b)) = γ s t * S a b` on `T × τ`. -/
def spatialTemporalKernel {T τ : Type*} (γ : T → T → ℝ) (S : Matrix τ τ ℝ)
    (p q : T × τ) : ℝ :=
  γ p.1 q.1 * S p.2 q.2

/-- Definitional equality for `ProbabilityTheory.spatialTemporalKernel`. -/
theorem spatialTemporalKernel_def {T τ : Type*} (γ : T → T → ℝ) (S : Matrix τ τ ℝ) :
    spatialTemporalKernel γ S = fun p q ↦ γ p.1 q.1 * S p.2 q.2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.spatialTemporalKernel`. -/
@[simp, grind =]
theorem spatialTemporalKernel_apply {T τ : Type*} (γ : T → T → ℝ) (S : Matrix τ τ ℝ)
    (p q : T × τ) :
    spatialTemporalKernel γ S p q = γ p.1 q.1 * S p.2 q.2 := by rfl

/-- A product of a temporal covariance kernel `γ` and a positive-semidefinite spatial covariance
matrix `S` is a covariance kernel on `T × τ`. -/
theorem isCovarianceKernel_spatialTemporalKernel {T τ : Type*} {γ : T → T → ℝ}
    {S : Matrix τ τ ℝ} (hγ : IsCovarianceKernel γ) (hS : S.PosSemidef) :
    IsCovarianceKernel (spatialTemporalKernel γ S) := by
  classical
  intro I
  let I₁ : Finset T := I.image Prod.fst
  let I₂ : Finset τ := I.image Prod.snd
  let K₁ : Matrix I₁ I₁ ℝ := Matrix.of fun s t : I₁ ↦ γ s.1 t.1
  let S₂ : Matrix I₂ I₂ ℝ := S.submatrix Subtype.val Subtype.val
  have hK₁ : K₁.PosSemidef := hγ I₁
  have hS₂ : S₂.PosSemidef := hS.submatrix Subtype.val
  have hprod : (Matrix.kronecker K₁ S₂).PosSemidef := hK₁.kronecker hS₂
  let f : I → I₁ × I₂ := fun p ↦
    (⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩, ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩)
  have hsub : ((Matrix.kronecker K₁ S₂).submatrix f f).PosSemidef := hprod.submatrix f
  have heq : (Matrix.of fun p q : I ↦ spatialTemporalKernel γ S p.1 q.1) =
      (Matrix.kronecker K₁ S₂).submatrix f f := by
    ext p q
    simp [K₁, S₂, f, Matrix.kronecker]
  exact heq ▸ hsub

/-- Canonical Kolmogorov Gaussian process law for `spatialTemporalKernel γ S` defines a Gaussian
process under `IsCovarianceKernel γ` and `S.PosSemidef`. -/
theorem isGaussianProcess_eval_gaussianProcessLaw_spatialTemporal {T τ : Type*}
    (m : T × τ → ℝ) {γ : T → T → ℝ} {S : Matrix τ τ ℝ}
    (hγ : IsCovarianceKernel γ) (hS : S.PosSemidef) :
    IsGaussianProcess (fun p (ω : T × τ → ℝ) ↦ ω p)
      (gaussianProcessLaw m (spatialTemporalKernel γ S)
        (isCovarianceKernel_spatialTemporalKernel hγ hS)) :=
  isGaussianProcess_eval_gaussianProcessLaw m (spatialTemporalKernel γ S)
    (isCovarianceKernel_spatialTemporalKernel hγ hS)

/-- Coordinate covariance of the canonical `spatialTemporalKernel γ S` Gaussian process law. -/
theorem covariance_eval_gaussianProcessLaw_spatialTemporal {T τ : Type*}
    (m : T × τ → ℝ) {γ : T → T → ℝ} {S : Matrix τ τ ℝ}
    (hγ : IsCovarianceKernel γ) (hS : S.PosSemidef) (p q : T × τ) :
    cov[fun ω ↦ ω p, fun ω ↦ ω q;
        gaussianProcessLaw m (spatialTemporalKernel γ S)
          (isCovarianceKernel_spatialTemporalKernel hγ hS)] =
      γ p.1 q.1 * S p.2 q.2 :=
  covariance_eval_gaussianProcessLaw m (spatialTemporalKernel γ S)
    (isCovarianceKernel_spatialTemporalKernel hγ hS) p q

end SpatialTemporalCov

/-! ### 2. Ornstein-Uhlenbeck Forward Scaling, Spectral Conditioning, and Marginal Law -/

section OrnsteinUhlenbeck

/-- Ornstein--Uhlenbeck forward signal decay coefficient $\alpha(t) = e^{-t / 2}$. -/
def ouAlpha (t : ℝ) : ℝ :=
  Real.exp (-t / 2)

/-- Definitional equality for `ProbabilityTheory.ouAlpha`. -/
theorem ouAlpha_def : ouAlpha = fun t : ℝ ↦ Real.exp (-t / 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ouAlpha`. -/
theorem ouAlpha_apply (t : ℝ) : ouAlpha t = Real.exp (-t / 2) := by rfl

/-- At `t = 0`, the Ornstein--Uhlenbeck signal coefficient equals `1`. -/
@[simp, grind =]
theorem ouAlpha_zero : ouAlpha 0 = 1 := by simp [ouAlpha_apply]

/-- Strict positivity of `ProbabilityTheory.ouAlpha`. -/
theorem ouAlpha_pos (t : ℝ) : 0 < ouAlpha t := by
  rw [ouAlpha_apply]
  exact Real.exp_pos (-t / 2)

/-- For `0 ≤ t`, `ProbabilityTheory.ouAlpha t ≤ 1`. -/
theorem ouAlpha_le_one {t : ℝ} (ht : 0 ≤ t) : ouAlpha t ≤ 1 := by
  rw [ouAlpha_apply, Real.exp_le_one_iff]
  linarith

/-- Ornstein--Uhlenbeck forward noise variance $\sigma^2(t) = 1 - e^{-t}$. -/
def ouSigmaSq (t : ℝ) : ℝ :=
  1 - Real.exp (-t)

/-- Definitional equality for `ProbabilityTheory.ouSigmaSq`. -/
theorem ouSigmaSq_def : ouSigmaSq = fun t : ℝ ↦ 1 - Real.exp (-t) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ouSigmaSq`. -/
theorem ouSigmaSq_apply (t : ℝ) : ouSigmaSq t = 1 - Real.exp (-t) := by rfl

/-- At `t = 0`, the Ornstein--Uhlenbeck noise variance equals `0`. -/
@[simp, grind =]
theorem ouSigmaSq_zero : ouSigmaSq 0 = 0 := by simp [ouSigmaSq_apply]

/-- Variance conservation identity $\alpha(t)^2 + \sigma^2(t) = 1$. -/
theorem ouAlpha_sq_add_ouSigmaSq (t : ℝ) : ouAlpha t ^ 2 + ouSigmaSq t = 1 := by
  rw [ouAlpha_apply, ouSigmaSq_apply, ← Real.exp_nat_mul]
  have hmul : ((2 : ℕ) : ℝ) * (-t / 2) = -t := by ring
  rw [hmul]
  ring

/-- Nonnegativity of `ProbabilityTheory.ouSigmaSq` for `0 ≤ t`. -/
theorem ouSigmaSq_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ouSigmaSq t := by
  rw [ouSigmaSq_apply, sub_nonneg, Real.exp_le_one_iff]
  linarith

/-- Strict positivity of `ProbabilityTheory.ouSigmaSq` for `0 < t`. -/
theorem ouSigmaSq_pos {t : ℝ} (ht : 0 < t) : 0 < ouSigmaSq t := by
  rw [ouSigmaSq_apply, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- Strict upper bound `ProbabilityTheory.ouSigmaSq t < 1` for all `t : ℝ`. -/
theorem ouSigmaSq_lt_one (t : ℝ) : ouSigmaSq t < 1 := by
  rw [ouSigmaSq_apply]
  linarith [Real.exp_pos (-t)]

/-- Ornstein--Uhlenbeck forward noise standard deviation $\sigma(t) = \sqrt{1 - e^{-t}}$. -/
def ouSigma (t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-t))

/-- Definitional equality for `ProbabilityTheory.ouSigma`. -/
theorem ouSigma_def : ouSigma = fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-t)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ouSigma`. -/
theorem ouSigma_apply (t : ℝ) : ouSigma t = Real.sqrt (1 - Real.exp (-t)) := by rfl

/-- At `t = 0`, the Ornstein--Uhlenbeck noise scale equals `0`. -/
@[simp, grind =]
theorem ouSigma_zero : ouSigma 0 = 0 := by simp [ouSigma_apply]

/-- Nonnegativity of `ProbabilityTheory.ouSigma`. -/
theorem ouSigma_nonneg (t : ℝ) : 0 ≤ ouSigma t := by
  rw [ouSigma_apply]
  exact Real.sqrt_nonneg _

/-- Squared Ornstein--Uhlenbeck noise scale for `0 ≤ t`: $\sigma(t)^2 = \sigma^2(t)$. -/
theorem ouSigma_sq {t : ℝ} (ht : 0 ≤ t) : ouSigma t ^ 2 = ouSigmaSq t := by
  rw [ouSigma_apply, ← ouSigmaSq_apply, Real.sq_sqrt (ouSigmaSq_nonneg ht)]

/-- Strict positivity of `ProbabilityTheory.ouSigma` for `0 < t`. -/
theorem ouSigma_pos {t : ℝ} (ht : 0 < t) : 0 < ouSigma t := by
  rw [ouSigma_apply, ← ouSigmaSq_apply]
  exact Real.sqrt_pos.mpr (ouSigmaSq_pos ht)

/-- Global upper bound `ProbabilityTheory.ouSigma t ≤ 1`. -/
theorem ouSigma_le_one (t : ℝ) : ouSigma t ≤ 1 := by
  rw [ouSigma_apply, ← ouSigmaSq_apply]
  exact Real.sqrt_le_one.mpr (ouSigmaSq_lt_one t).le

/-- Exact antiderivative formula for the reciprocal noise variance on `[t₀, T]` with `0 < t₀ ≤ T`:
$\int_{t_0}^{T} (1 - e^{-t})^{-1}\,dt = \log(e^T - 1) - \log(e^{t_0} - 1)$. -/
theorem integral_inv_ouSigmaSq_eq {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    (∫ t in t₀..T, (ouSigmaSq t)⁻¹) = Real.log (Real.exp T - 1) - Real.log (Real.exp t₀ - 1) := by
  have hderiv :
      ∀ t ∈ Set.uIcc t₀ T,
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.exp s - 1)) ((ouSigmaSq t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have ht_pos : 0 < t := ht₀.trans_le ht.1
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht_pos
    have hsub_pos : Real.exp t - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
    have hinner : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    have hlog := (Real.hasDerivAt_log hsub_pos).comp t hinner
    have hval : Real.exp t / (Real.exp t - 1) = (ouSigmaSq t)⁻¹ := by
      rw [ouSigmaSq_apply, Real.exp_neg]
      have hexp0 : Real.exp t ≠ 0 := Real.exp_ne_zero t
      field_simp [hexp0, hsub_pos]
    simp only [Function.comp_def] at hlog
    rw [mul_comm, ← div_eq_mul_inv, hval] at hlog
    exact hlog
  have hcont : ContinuousOn (fun t : ℝ ↦ (ouSigmaSq t)⁻¹) (Set.Icc t₀ T) := by
    intro t ht
    have hne : ouSigmaSq t ≠ 0 := (ouSigmaSq_pos (ht₀.trans_le ht.1)).ne'
    have hc : ContinuousAt ouSigmaSq t := by
      rw [ouSigmaSq_def]
      fun_prop
    exact (hc.inv₀ hne).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hT)

/-- Fundamental upper bound on the integrated reciprocal OU noise variance on `[t₀, T]`:
$\int_{t_0}^{T} \sigma^2(t)^{-1}\,dt \le T + \log(1 / t_0)$ for `0 < t₀ ≤ T`. -/
theorem integral_inv_ouSigmaSq_le {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    (∫ t in t₀..T, (ouSigmaSq t)⁻¹) ≤ T + Real.log (1 / t₀) := by
  rw [integral_inv_ouSigmaSq_eq ht₀ hT]
  have hT_pos : 0 < Real.exp T - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (ht₀.trans_le hT))
  have h1 : Real.log (Real.exp T - 1) ≤ T := by
    have hle : Real.exp T - 1 ≤ Real.exp T := by linarith
    simpa only [Real.log_exp] using Real.log_le_log hT_pos hle
  have h2 : t₀ ≤ Real.exp t₀ - 1 := by linarith [Real.add_one_le_exp t₀]
  have h3 : Real.log t₀ ≤ Real.log (Real.exp t₀ - 1) := Real.log_le_log ht₀ h2
  rw [one_div, Real.log_inv]
  linarith

/-- Ornstein--Uhlenbeck forward marginal covariance matrix
`ouCovMatrix C t = α(t)^2 • C + σ^2(t) • 1`. -/
def ouCovMatrix {κ : Type*} [DecidableEq κ] (C : Matrix κ κ ℝ) (t : ℝ) : Matrix κ κ ℝ :=
  (ouAlpha t ^ 2) • C + (ouSigmaSq t) • 1

/-- Definitional equality for `ProbabilityTheory.ouCovMatrix`. -/
theorem ouCovMatrix_def {κ : Type*} [DecidableEq κ] (C : Matrix κ κ ℝ) (t : ℝ) :
    ouCovMatrix C t = (ouAlpha t ^ 2) • C + (ouSigmaSq t) • 1 := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.ouCovMatrix`. -/
@[simp, grind =]
theorem ouCovMatrix_apply {κ : Type*} [DecidableEq κ] (C : Matrix κ κ ℝ) (t : ℝ) (i j : κ) :
    ouCovMatrix C t i j = ouAlpha t ^ 2 * C i j + if i = j then ouSigmaSq t else 0 := by
  rw [ouCovMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- At `t = 0`, `ProbabilityTheory.ouCovMatrix C 0 = C`. -/
@[simp, grind =]
theorem ouCovMatrix_zero {κ : Type*} [DecidableEq κ] (C : Matrix κ κ ℝ) :
    ouCovMatrix C 0 = C := by
  simp [ouCovMatrix_def]

/-- Symmetry of `ProbabilityTheory.ouCovMatrix` when `C` is symmetric. -/
theorem isSymm_ouCovMatrix {κ : Type*} [DecidableEq κ] {C : Matrix κ κ ℝ} (hC : C.IsSymm)
    (t : ℝ) : (ouCovMatrix C t).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ouCovMatrix_apply, ouCovMatrix_apply, hC.apply]
  simp only [eq_comm (a := i) (b := j)]

/-- Hermitian symmetry of `ProbabilityTheory.ouCovMatrix` when `C` is Hermitian. -/
theorem isHermitian_ouCovMatrix {κ : Type*} [DecidableEq κ] {C : Matrix κ κ ℝ}
    (hC : C.IsHermitian) (t : ℝ) : (ouCovMatrix C t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_ouCovMatrix hC.isSymm t)

/-- Positive semidefiniteness of `ProbabilityTheory.ouCovMatrix` for `C.PosSemidef` and
`0 ≤ t`. -/
theorem posSemidef_ouCovMatrix {κ : Type*} [DecidableEq κ] {C : Matrix κ κ ℝ}
    (hC : C.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (ouCovMatrix C t).PosSemidef := by
  rw [ouCovMatrix_def]
  exact (hC.smul (sq_nonneg (ouAlpha t))).add
    (Matrix.PosSemidef.one.smul (ouSigmaSq_nonneg ht))

/-- Positive definiteness of `ProbabilityTheory.ouCovMatrix` for `C.PosSemidef` and `0 < t`. -/
theorem posDef_ouCovMatrix {κ : Type*} [DecidableEq κ] {C : Matrix κ κ ℝ}
    (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) : (ouCovMatrix C t).PosDef := by
  rw [ouCovMatrix_def]
  exact Matrix.PosDef.posSemidef_add (hC.smul (sq_nonneg (ouAlpha t)))
    (Matrix.PosDef.one.smul (ouSigmaSq_pos ht))

/-- Invertibility of `ProbabilityTheory.ouCovMatrix C t` for `C.PosSemidef` and `0 < t`. -/
theorem isUnit_ouCovMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] {C : Matrix κ κ ℝ}
    (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) : IsUnit (ouCovMatrix C t) :=
  (posDef_ouCovMatrix hC ht).isUnit

/-- Strict positivity of `(ouCovMatrix C t).det` for `C.PosSemidef` and `0 < t`. -/
theorem det_pos_ouCovMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] {C : Matrix κ κ ℝ}
    (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) : 0 < (ouCovMatrix C t).det :=
  (posDef_ouCovMatrix hC ht).det_pos

/-- Minimum eigenvalue lower bound for the OU forward covariance:
$\sigma^2(t) \le \lambda_{\min}(\alpha(t)^2 C + \sigma^2(t) I)$. -/
theorem ouSigmaSq_le_minEigenvalue_ouCovMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {C : Matrix κ κ ℝ} (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ouSigmaSq t ≤ (posDef_ouCovMatrix hC ht).isHermitian.minEigenvalue := by
  set hM := (posDef_ouCovMatrix hC ht).isHermitian
  obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ κ := hM.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hv_eig : (ouCovMatrix C t).toEuclideanLin v = hM.minEigenvalue • v := by
    have hmv := hM.mulVec_eigenvectorBasis i
    rw [hi] at hmv
    apply WithLp.ofLp_injective 2
    simpa [v] using hmv
  have hquad : hM.minEigenvalue = ⟪v, (ouCovMatrix C t).toEuclideanLin v⟫_ℝ := by
    rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hC_nonneg : 0 ≤ ⟪v, C.toEuclideanLin v⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) C v, Matrix.inner_toEuclideanCLM]
    simpa using hC.dotProduct_mulVec_nonneg v.ofLp
  have h1_apply : (1 : Matrix κ κ ℝ).toEuclideanLin v = v := by
    apply WithLp.ofLp_injective 2
    change (1 : Matrix κ κ ℝ) *ᵥ v.ofLp = v.ofLp
    rw [Matrix.one_mulVec]
  have hdecomp :
      ⟪v, (ouCovMatrix C t).toEuclideanLin v⟫_ℝ =
        ouAlpha t ^ 2 * ⟪v, C.toEuclideanLin v⟫_ℝ + ouSigmaSq t * ‖v‖ ^ 2 := by
    rw [ouCovMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, h1_apply, real_inner_self_eq_norm_sq]
  rw [hquad, hdecomp, hv_norm, one_pow, mul_one]
  linarith [mul_nonneg (sq_nonneg (ouAlpha t)) hC_nonneg]

/-- Operator norm bound for the inverse OU covariance matrix:
$\|(\alpha(t)^2 C + \sigma^2(t) I)^{-1}\| \le \sigma^2(t)^{-1}$. -/
theorem l2_opNorm_inv_ouCovMatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ‖(ouCovMatrix C t)⁻¹‖ ≤ (ouSigmaSq t)⁻¹ := by
  rw [(posDef_ouCovMatrix hC ht).l2_opNorm_inv_eq_inv_minEigenvalue]
  exact inv_anti₀ (ouSigmaSq_pos ht) (ouSigmaSq_le_minEigenvalue_ouCovMatrix hC ht)

/-- Maximum eigenvalue upper bound for the OU forward covariance:
$\lambda_{\max}(\alpha(t)^2 C + \sigma^2(t) I) \le \alpha(t)^2 \|C\| + \sigma^2(t)$. -/
theorem maxEigenvalue_ouCovMatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (posDef_ouCovMatrix hC ht).isHermitian.maxEigenvalue ≤
      ouAlpha t ^ 2 * ‖C‖ + ouSigmaSq t := by
  have hpd := posDef_ouCovMatrix hC ht
  rw [← hpd.posSemidef.l2_opNorm_eq_maxEigenvalue, ouCovMatrix_def]
  have h1 : ‖(1 : Matrix κ κ ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hadd := norm_add_le ((ouAlpha t ^ 2) • C) ((ouSigmaSq t) • (1 : Matrix κ κ ℝ))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg (ouAlpha t)),
    Real.norm_of_nonneg (ouSigmaSq_pos ht).le] at hadd
  exact hadd.trans (add_le_add le_rfl (mul_le_of_le_one_right (ouSigmaSq_pos ht).le h1))

/-- Spectral condition number upper bound for the OU forward covariance:
$\kappa(\alpha(t)^2 C + \sigma^2(t) I) \le (\alpha(t)^2 \|C\| + \sigma^2(t)) / \sigma^2(t)$. -/
theorem spectralCondNumber_ouCovMatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (posDef_ouCovMatrix hC ht).isHermitian.spectralCondNumber ≤
      (ouAlpha t ^ 2 * ‖C‖ + ouSigmaSq t) / ouSigmaSq t := by
  have hpd := posDef_ouCovMatrix hC ht
  rw [Matrix.IsHermitian.spectralCondNumber_def]
  have hrhs_nn : 0 ≤ ouAlpha t ^ 2 * ‖C‖ + ouSigmaSq t :=
    add_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (ouSigmaSq_pos ht).le
  exact div_le_div₀ hrhs_nn (maxEigenvalue_ouCovMatrix_le hC ht)
    (ouSigmaSq_pos ht) (ouSigmaSq_le_minEigenvalue_ouCovMatrix hC ht)

/-- **Forward Ornstein--Uhlenbeck Gaussian marginal law**: if `X₀` has law
`multivariateGaussian m₀ C` with `C.PosSemidef`, `Z` has standard Gaussian law on
`EuclideanSpace ℝ κ`, and `X₀` and `Z` are independent, then for every `0 ≤ t`,
`ω ↦ ouAlpha t • X₀ ω + ouSigma t • Z ω` has law
`multivariateGaussian (ouAlpha t • m₀) (ouCovMatrix C t)`. -/
theorem hasLaw_ouForward {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype κ] [DecidableEq κ] {X₀ Z : Ω → EuclideanSpace ℝ κ}
    {m₀ : EuclideanSpace ℝ κ} {C : Matrix κ κ ℝ} (hC : C.PosSemidef)
    (hind : IndepFun X₀ Z P) (hX₀ : HasLaw X₀ (multivariateGaussian m₀ C) P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ κ)) P) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ ouAlpha t • X₀ ω + ouSigma t • Z ω)
      (multivariateGaussian (ouAlpha t • m₀) (ouCovMatrix C t)) P := by
  have hZ' : HasLaw Z (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P := by
    simpa only [multivariateGaussian_zero_one] using hZ
  have hX₀_scaled :
      HasLaw (fun ω ↦ ouAlpha t • X₀ ω)
        (multivariateGaussian (ouAlpha t • m₀) (ouAlpha t ^ 2 • C)) P := by
    let g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
      fun x ↦ (0 : EuclideanSpace ℝ κ) + ouAlpha t • x
    have hg : HasLaw g ((multivariateGaussian m₀ C).map g) (multivariateGaussian m₀ C) :=
      ⟨(by fun_prop : Measurable g).aemeasurable, rfl⟩
    have hmap := hg.comp hX₀
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian m₀ hC 0 (ouAlpha t), zero_add]
      at hmap
    simpa only [g, Function.comp_def, zero_add] using hmap
  have hZ_scaled :
      HasLaw (fun ω ↦ ouSigma t • Z ω)
        (multivariateGaussian 0 (ouSigmaSq t • (1 : Matrix κ κ ℝ))) P := by
    let g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
      fun z ↦ (0 : EuclideanSpace ℝ κ) + ouSigma t • z
    have hg : HasLaw g ((multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map g)
        (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) :=
      ⟨(by fun_prop : Measurable g).aemeasurable, rfl⟩
    have hmap := hg.comp hZ'
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 (ouSigma t),
      smul_zero, add_zero, ouSigma_sq ht] at hmap
    simpa only [g, Function.comp_def, zero_add] using hmap
  have hind_scaled :
      IndepFun (fun ω ↦ ouAlpha t • X₀ ω) (fun ω ↦ ouSigma t • Z ω) P :=
    hind.comp (measurable_const_smul (ouAlpha t)) (measurable_const_smul (ouSigma t))
  have hsum :
      HasLaw ((fun ω ↦ ouAlpha t • X₀ ω) + (fun ω ↦ ouSigma t • Z ω))
        ((multivariateGaussian (ouAlpha t • m₀) (ouAlpha t ^ 2 • C)) ∗
          (multivariateGaussian 0 (ouSigmaSq t • (1 : Matrix κ κ ℝ)))) P :=
    hind_scaled.hasLaw_add hX₀_scaled hZ_scaled
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian (ouAlpha t • m₀) 0
    (hC.smul (sq_nonneg (ouAlpha t))) (Matrix.PosSemidef.one.smul (ouSigmaSq_nonneg ht)),
    add_zero, ← ouCovMatrix_def] at hsum
  exact hsum

/-- Pushforward measure identity for the forward Ornstein--Uhlenbeck step. -/
theorem map_ouForward_eq {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype κ] [DecidableEq κ] {X₀ Z : Ω → EuclideanSpace ℝ κ}
    {m₀ : EuclideanSpace ℝ κ} {C : Matrix κ κ ℝ} (hC : C.PosSemidef)
    (hind : IndepFun X₀ Z P) (hX₀ : HasLaw X₀ (multivariateGaussian m₀ C) P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ κ)) P) {t : ℝ} (ht : 0 ≤ t) :
    P.map (fun ω ↦ ouAlpha t • X₀ ω + ouSigma t • Z ω) =
      multivariateGaussian (ouAlpha t • m₀) (ouCovMatrix C t) :=
  (hasLaw_ouForward hC hind hX₀ hZ ht).map_eq

end OrnsteinUhlenbeck

/-! ### 3. Gaussian Score Function and Quadratic Variational Objective -/

section ScoreAndQuadratic

private lemma hasGradientAt_neg' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ -f y) (-f') x := by
  rw [hasGradientAt_iff_isLittleO] at hf ⊢
  have hneg :
      (fun x' : E ↦ -f x' - -f x - ⟪-f', x' - x⟫_ℝ) =
        (fun x' : E ↦ -(f x' - f x - ⟪f', x' - x⟫_ℝ)) := by
    ext x'
    simp only [inner_neg_left]
    ring
  rw [hneg]
  exact hf.neg_left

private lemma hasGradientAt_add' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  have hsum :
      (fun x' : E ↦ f x' + g x' - (f x + g x) - ⟪f' + g', x' - x⟫_ℝ) =
        (fun x' : E ↦ (f x' - f x - ⟪f', x' - x⟫_ℝ) + (g x' - g x - ⟪g', x' - x⟫_ℝ)) := by
    ext x'
    simp only [inner_add_left]
    ring
  rw [hsum]
  exact hf.add hg

private lemma hasGradientAt_half_inner_sub_toEuclideanLin {κ : Type*} [Fintype κ]
    [DecidableEq κ] {A : Matrix κ κ ℝ} (hA : A.IsHermitian)
    (m x : EuclideanSpace ℝ κ) :
    HasGradientAt (fun y : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * ⟪y - m, A.toEuclideanLin (y - m)⟫_ℝ)
      (A.toEuclideanLin (x - m)) x := by
  let L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  have hsym : LinearMap.IsSymmetric (A.toEuclideanLin) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hdiff1 : HasFDerivAt (fun y : EuclideanSpace ℝ κ ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) x :=
    (hasFDerivAt_id x).sub_const m
  have hdiff2 : HasFDerivAt (fun y : EuclideanSpace ℝ κ ↦ L (y - m))
      (L.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))) x :=
    L.hasFDerivAt.comp x hdiff1
  have hinner := hdiff1.inner ℝ hdiff2
  have hmul := hinner.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hmul.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, L, LinearMap.coe_toContinuousLinearMap']
  have hcomm : ⟪x - m, A.toEuclideanLin h⟫_ℝ = ⟪h, A.toEuclideanLin (x - m)⟫_ℝ := by
    rw [real_inner_comm, hsym h (x - m)]
  rw [hcomm, real_inner_comm (A.toEuclideanLin (x - m)) h]
  ring

/-- Exact score function $-C^{-1}(x - m)$ of a nondegenerate multivariate Gaussian with
mean `m` and covariance matrix `C`. -/
def gaussianScore {κ : Type*} [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ κ)
    (C : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  -(C⁻¹.toEuclideanLin (x - m))

/-- Definitional equality for `ProbabilityTheory.gaussianScore`. -/
theorem gaussianScore_def {κ : Type*} [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ κ)
    (C : Matrix κ κ ℝ) :
    gaussianScore m C = fun x ↦ -(C⁻¹.toEuclideanLin (x - m)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianScore`. -/
@[simp, grind =]
theorem gaussianScore_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ κ)
    (C : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    gaussianScore m C x = -(C⁻¹.toEuclideanLin (x - m)) := by rfl

/-- Exact score formula for a nondegenerate multivariate Gaussian density:
$\nabla_x \log p_{m, C}(x) = -C^{-1}(x - m)$. -/
theorem densityScore_multivariateGaussianPDFReal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) {C : Matrix κ κ ℝ} (hC : C.PosDef)
    (x : EuclideanSpace ℝ κ) :
    densityScore (TauCeti.Probability.multivariateGaussianPDFReal m C) x =
      gaussianScore m C x := by
  let c : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  have hdet_pos : 0 < C.det := hC.det_pos
  have hc_ne : c ≠ 0 := by positivity
  let q : EuclideanSpace ℝ κ → ℝ :=
    fun y ↦ -(1 / 2 : ℝ) * ⟪y - m, C⁻¹.toEuclideanLin (y - m)⟫_ℝ
  have hpdf :
      TauCeti.Probability.multivariateGaussianPDFReal m C =
        fun y ↦ c * Real.exp (q y) := by
    funext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [c, q]
    ring_nf
  have hcont : ContinuousAt (fun y : EuclideanSpace ℝ κ ↦ Real.exp (q y)) x := by
    have hqc : Continuous q := by
      refine continuous_const.mul ((continuous_id.sub continuous_const).inner ?_)
      exact C⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const)
    exact (Real.continuous_exp.comp hqc).continuousAt
  rw [hpdf, densityScore_const_mul hc_ne hcont (Real.exp_ne_zero _), densityScore_exp]
  have hpos_grad := hasGradientAt_half_inner_sub_toEuclideanLin hC.inv.isHermitian m x
  have hneg_grad : HasGradientAt q (-(C⁻¹.toEuclideanLin (x - m))) x := by
    simpa only [q, neg_mul] using hasGradientAt_neg' hpos_grad
  rw [hneg_grad.gradient, gaussianScore_apply]

/-- Specialization of the Gaussian score formula to the Ornstein--Uhlenbeck spatial-temporal
marginal density for `Γ.PosSemidef`, `S.PosSemidef`, and `0 < t`. -/
theorem densityScore_ouSpatialTemporalGaussianPDFReal {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ] {Γ : Matrix ι ι ℝ} {S : Matrix τ τ ℝ}
    (hΓ : Γ.PosSemidef) (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t)
    (m : EuclideanSpace ℝ (ι × τ)) (x : EuclideanSpace ℝ (ι × τ)) :
    densityScore
        (TauCeti.Probability.multivariateGaussianPDFReal (ouAlpha t • m)
          (ouCovMatrix (spatialTemporalCov Γ S) t)) x =
      gaussianScore (ouAlpha t • m) (ouCovMatrix (spatialTemporalCov Γ S) t) x :=
  densityScore_multivariateGaussianPDFReal (ouAlpha t • m)
    (posDef_ouCovMatrix (posSemidef_spatialTemporalCov hΓ hS) ht) x

/-- Strongly convex quadratic variational score objective
$Q_{\Phi, v}(s) = \frac{1}{2} \langle s, \Phi s \rangle + \langle v, s \rangle$. -/
def quadraticScoreObj {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℝ)
    (v s : EuclideanSpace ℝ κ) : ℝ :=
  (1 / 2 : ℝ) * ⟪s, Φ.toEuclideanLin s⟫_ℝ + ⟪v, s⟫_ℝ

/-- Definitional equality for `ProbabilityTheory.quadraticScoreObj`. -/
theorem quadraticScoreObj_def {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℝ)
    (v : EuclideanSpace ℝ κ) :
    quadraticScoreObj Φ v = fun s ↦ (1 / 2 : ℝ) * ⟪s, Φ.toEuclideanLin s⟫_ℝ + ⟪v, s⟫_ℝ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.quadraticScoreObj`. -/
@[simp, grind =]
theorem quadraticScoreObj_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℝ)
    (v s : EuclideanSpace ℝ κ) :
    quadraticScoreObj Φ v s = (1 / 2 : ℝ) * ⟪s, Φ.toEuclideanLin s⟫_ℝ + ⟪v, s⟫_ℝ := by rfl

/-- Exact gradient of `ProbabilityTheory.quadraticScoreObj` for Hermitian `Φ`:
$\nabla_s Q_{\Phi, v}(s) = \Phi s + v$. -/
theorem hasGradientAt_quadraticScoreObj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : Matrix κ κ ℝ} (hΦ : Φ.IsHermitian) (v s : EuclideanSpace ℝ κ) :
    HasGradientAt (quadraticScoreObj Φ v) (Φ.toEuclideanLin s + v) s := by
  have h1 :
      HasGradientAt (fun y : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * ⟪y, Φ.toEuclideanLin y⟫_ℝ)
        (Φ.toEuclideanLin s) s := by
    simpa only [sub_zero] using hasGradientAt_half_inner_sub_toEuclideanLin hΦ 0 s
  have h2 : HasGradientAt (fun y : EuclideanSpace ℝ κ ↦ ⟪v, y⟫_ℝ) v s := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ v).hasFDerivAt
  rw [quadraticScoreObj_def]
  exact hasGradientAt_add' h1 h2

/-- Strong convexity of `ProbabilityTheory.quadraticScoreObj` on `Set.univ` with modulus
$\lambda_{\min}(\Phi)$ for positive-definite `Φ`. -/
theorem strongConvexOn_quadraticScoreObj {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {Φ : Matrix κ κ ℝ} (hΦ : Φ.PosDef) (v : EuclideanSpace ℝ κ) :
    StrongConvexOn Set.univ hΦ.isHermitian.minEigenvalue (quadraticScoreObj Φ v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsym : LinearMap.IsSymmetric (Φ.toEuclideanLin) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hΦ.isHermitian
  have hid :
      a * quadraticScoreObj Φ v x + b * quadraticScoreObj Φ v y -
          quadraticScoreObj Φ v (a • x + b • y) =
        (a * b / 2) * ⟪x - y, Φ.toEuclideanLin (x - y)⟫_ℝ := by
    simp only [quadraticScoreObj_apply, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, map_sub]
    have hxy : ⟪y, Φ.toEuclideanLin x⟫_ℝ = ⟪x, Φ.toEuclideanLin y⟫_ℝ :=
      (hsym y x).symm.trans (real_inner_comm _ _)
    have ha' : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb' : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    rw [hxy]
    linear_combination
      (1 / 2 : ℝ) * ⟪x, Φ.toEuclideanLin x⟫_ℝ * ha' +
        (1 / 2 : ℝ) * ⟪y, Φ.toEuclideanLin y⟫_ℝ * hb'
  have hmin :
      hΦ.isHermitian.minEigenvalue * ‖x - y‖ ^ 2 ≤ ⟪x - y, Φ.toEuclideanLin (x - y)⟫_ℝ := by
    simpa only [RCLike.re_to_real] using
      hΦ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (x - y)
  have hab_nn : 0 ≤ a * b / 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmin hab_nn
  have hrw : a * b * (hΦ.isHermitian.minEigenvalue / 2 * ‖x - y‖ ^ 2) =
      (a * b / 2) * (hΦ.isHermitian.minEigenvalue * ‖x - y‖ ^ 2) := by ring
  dsimp only
  simp only [smul_eq_mul]
  rw [hrw]
  linarith

/-- Global gradient Lipschitzness (`TauCeti.HasLipschitzGrad`) of
`ProbabilityTheory.quadraticScoreObj` with smoothness constant `‖Φ‖` for Hermitian `Φ`. -/
theorem hasLipschitzGrad_quadraticScoreObj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : Matrix κ κ ℝ} (hΦ : Φ.IsHermitian) (v : EuclideanSpace ℝ κ) :
    TauCeti.HasLipschitzGrad ‖Φ‖ (quadraticScoreObj Φ v) (fun s ↦ Φ.toEuclideanLin s + v) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨norm_nonneg Φ, fun s ↦ ?_, fun x y ↦ ?_⟩
  · exact (hasGradientAt_quadraticScoreObj hΦ v s).hasFDerivAt
  · have hsub : (Φ.toEuclideanLin x + v) - (Φ.toEuclideanLin y + v) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Φ) (x - y) := by
      rw [Matrix.toEuclideanCLM_apply, map_sub]
      abel
    rw [hsub]
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Φ).le_opNorm (x - y)

/-- Completed-square decomposition of `ProbabilityTheory.quadraticScoreObj` around the
stationary point $-\Phi^{-1} v$ for positive-definite `Φ`. -/
theorem quadraticScoreObj_eq_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : Matrix κ κ ℝ} (hΦ : Φ.PosDef) (v s : EuclideanSpace ℝ κ) :
    quadraticScoreObj Φ v s =
      quadraticScoreObj Φ v (-(Φ⁻¹.toEuclideanLin v)) +
        (1 / 2 : ℝ) *
          ⟪s + Φ⁻¹.toEuclideanLin v, Φ.toEuclideanLin (s + Φ⁻¹.toEuclideanLin v)⟫_ℝ := by
  let sStar : EuclideanSpace ℝ κ := -(Φ⁻¹.toEuclideanLin v)
  have hcancel : Φ.toEuclideanLin (Φ⁻¹.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective 2
    change Φ *ᵥ (Φ⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ.isUnit),
      Matrix.one_mulVec]
  have hsStar_eq : Φ.toEuclideanLin sStar = -v := by
    simp only [sStar, map_neg, hcancel]
  have hsym : LinearMap.IsSymmetric (Φ.toEuclideanLin) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hΦ.isHermitian
  let d : EuclideanSpace ℝ κ := s - sStar
  have hd : s + Φ⁻¹.toEuclideanLin v = d := by
    simp only [d, sStar, sub_neg_eq_add]
  have hs : s = sStar + d := by simp only [d, add_sub_cancel]
  have hcross : ⟪sStar, Φ.toEuclideanLin d⟫_ℝ = -⟪v, d⟫_ℝ := by
    rw [← hsym sStar d, hsStar_eq, inner_neg_left]
  have hq_star : quadraticScoreObj Φ v sStar = (1 / 2 : ℝ) * ⟪v, sStar⟫_ℝ := by
    simp only [quadraticScoreObj_apply, hsStar_eq, inner_neg_right, real_inner_comm sStar v]
    ring
  change quadraticScoreObj Φ v s =
    quadraticScoreObj Φ v sStar + (1 / 2 : ℝ) * ⟪s + Φ⁻¹.toEuclideanLin v,
      Φ.toEuclideanLin (s + Φ⁻¹.toEuclideanLin v)⟫_ℝ
  rw [hd, hq_star]
  conv_lhs => rw [hs]
  simp only [quadraticScoreObj_apply, map_add, inner_add_left, inner_add_right, hsStar_eq,
    inner_neg_right]
  rw [hcross, real_inner_comm sStar v, real_inner_comm d v]
  ring

/-- Global optimality of $-\Phi^{-1} v$ for `ProbabilityTheory.quadraticScoreObj Φ v` when
`Φ.PosDef`. -/
theorem isMinOn_quadraticScoreObj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : Matrix κ κ ℝ} (hΦ : Φ.PosDef) (v : EuclideanSpace ℝ κ) :
    IsMinOn (quadraticScoreObj Φ v) Set.univ (-(Φ⁻¹.toEuclideanLin v)) := by
  intro s _
  change quadraticScoreObj Φ v (-(Φ⁻¹.toEuclideanLin v)) ≤ quadraticScoreObj Φ v s
  rw [quadraticScoreObj_eq_add hΦ v s]
  have hnn : 0 ≤ ⟪s + Φ⁻¹.toEuclideanLin v, Φ.toEuclideanLin (s + Φ⁻¹.toEuclideanLin v)⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Φ, Matrix.inner_toEuclideanCLM]
    simpa using hΦ.posSemidef.dotProduct_mulVec_nonneg (s + Φ⁻¹.toEuclideanLin v).ofLp
  linarith

/-- Uniqueness of the global minimizer of `ProbabilityTheory.quadraticScoreObj Φ v` when
`Φ.PosDef`. -/
theorem eq_neg_inv_of_isMinOn_quadraticScoreObj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : Matrix κ κ ℝ} (hΦ : Φ.PosDef) {v s : EuclideanSpace ℝ κ}
    (hs : IsMinOn (quadraticScoreObj Φ v) Set.univ s) :
    s = -(Φ⁻¹.toEuclideanLin v) := by
  have hle : quadraticScoreObj Φ v s ≤ quadraticScoreObj Φ v (-(Φ⁻¹.toEuclideanLin v)) :=
    hs (Set.mem_univ _)
  rw [quadraticScoreObj_eq_add hΦ v s] at hle
  have hquad_nonpos :
      ⟪s + Φ⁻¹.toEuclideanLin v, Φ.toEuclideanLin (s + Φ⁻¹.toEuclideanLin v)⟫_ℝ ≤ 0 := by
    linarith
  have hzero : s + Φ⁻¹.toEuclideanLin v = 0 := by
    by_contra hne
    have hof : (s + Φ⁻¹.toEuclideanLin v).ofLp ≠ 0 := fun h0 ↦
      hne (WithLp.ofLp_injective 2 h0)
    have hpos :
        0 < ⟪s + Φ⁻¹.toEuclideanLin v, Φ.toEuclideanLin (s + Φ⁻¹.toEuclideanLin v)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Φ, Matrix.inner_toEuclideanCLM]
      simpa using hΦ.dotProduct_mulVec_pos hof
    linarith
  exact eq_neg_of_add_eq_zero_left hzero

end ScoreAndQuadratic

/-! ### 4. Concrete `Fin 2 × Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` non-vacuity witness: taking
$\Gamma = \begin{pmatrix} 1 & e^{-1} \\ e^{-1} & 1 \end{pmatrix}$,
$S = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, $t = 1$, and a nonzero vector
$v \ne 0$, verifies positive definiteness of $\Gamma$, $S$, $\Gamma \otimes S$, and
$\Phi = \mathrm{ouCovMatrix}(\Gamma \otimes S, 1)$, the Gaussian density score identity,
and existence and uniqueness of a nonzero global minimizer of `quadraticScoreObj Φ v`. -/
theorem kroneckerSpatialTemporal_finTwo_witness (m : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, Real.exp (-1)], ![Real.exp (-1), 1] ]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2] ]
    let Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ouCovMatrix (spatialTemporalCov Γ S) 1
    let v : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) 1
    let sStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := -(Φ⁻¹.toEuclideanLin v)
    Γ.PosDef ∧ S.PosDef ∧ (spatialTemporalCov Γ S).PosDef ∧ Φ.PosDef ∧ v ≠ 0 ∧ sStar ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2 × Fin 2),
        densityScore (TauCeti.Probability.multivariateGaussianPDFReal (ouAlpha 1 • m) Φ) x =
          gaussianScore (ouAlpha 1 • m) Φ x) ∧
      IsMinOn (quadraticScoreObj Φ v) Set.univ sStar ∧
      ∀ s : EuclideanSpace ℝ (Fin 2 × Fin 2),
        IsMinOn (quadraticScoreObj Φ v) Set.univ s → s = sStar := by
  dsimp only
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, Real.exp (-1)], ![Real.exp (-1), 1] ]
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2] ]
  set Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    ouCovMatrix (spatialTemporalCov Γ S) 1
  set v : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2)) 1
  set sStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := -(Φ⁻¹.toEuclideanLin v)
  have hΓ_symm : Γ.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
  have hΓ_tr : 0 < Γ.trace := by
    simp [Γ, Matrix.trace_fin_two]
  have hΓ_det : 0 < Γ.det := by
    simp only [Γ, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    have hsq : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq, sub_pos, Real.exp_lt_one_iff]
    norm_num
  have hΓ : Γ.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨hΓ_tr, hΓ_det⟩
  have hS_symm : S.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_tr : 0 < S.trace := by
    simp [S, Matrix.trace_fin_two]
  have hS_det : 0 < S.det := by
    simp [S, Matrix.det_fin_two]
    norm_num
  have hS : S.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hS_symm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨hS_tr, hS_det⟩
  have hK : (spatialTemporalCov Γ S).PosDef := posDef_spatialTemporalCov hΓ hS
  have hΦ : Φ.PosDef := posDef_ouCovMatrix hK.posSemidef zero_lt_one
  have hv_ne : v ≠ 0 := by
    intro h0
    have h00 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ u ((0 : Fin 2), (0 : Fin 2))) h0
    simp [v] at h00
  have hsStar_ne : sStar ≠ 0 := by
    intro h0
    have hneg : Φ⁻¹.toEuclideanLin v = 0 := neg_eq_zero.mp h0
    have hv0 : v = 0 := by
      apply WithLp.ofLp_injective 2
      have h1 : Φ *ᵥ (Φ⁻¹ *ᵥ v.ofLp) = 0 := by
        have hm : Φ⁻¹ *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hneg
        rw [hm, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Φ
        ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ.isUnit), Matrix.one_mulVec] at h1
      exact h1
    exact hv_ne hv0
  exact ⟨hΓ, hS, hK, hΦ, hv_ne, hsStar_ne,
    fun x ↦
      densityScore_ouSpatialTemporalGaussianPDFReal hΓ.posSemidef hS.posSemidef zero_lt_one m x,
    isMinOn_quadraticScoreObj hΦ v,
    fun s hs ↦ eq_neg_inv_of_isMinOn_quadraticScoreObj hΦ hs⟩

end Witnesses

end ProbabilityTheory

end
