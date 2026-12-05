module

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Probability.Independence.Integration

/-!
# Empirical Characteristic Functions, Weighted GMM Efficiency, and Cramér–Rao Dominance

This module develops finite-grid empirical characteristic function (ECF) covariance calculus,
weighted generalized method of moments (GMM) sandwich efficiency, Kronecker-separable information
factorization, nonparametric Stein location-score Fisher efficiency bounds, Cramér–Rao Loewner
dominance for time-series covariance matrices, and multi-lag block characteristic function
factorization.

## Main declarations

* `ProbabilityTheory.empiricalCharFun`, `ProbabilityTheory.ecfMomentScore`,
  `ProbabilityTheory.ecfCovKernel`, `ProbabilityTheory.ecfCovMatrix`,
  `ProbabilityTheory.ecfCovKernel_eq_integral`, `ProbabilityTheory.star_ecfCovKernel`,
  `ProbabilityTheory.isHermitian_ecfCovMatrix`, `ProbabilityTheory.posSemidef_ecfCovMatrix`:
  empirical characteristic function, centered Fourier moment score, Hermitian covariance kernel,
  and positive semidefiniteness of the discrete ECF covariance matrix.
* `ProbabilityTheory.gmmQuadForm`, `ProbabilityTheory.gmmHessian`,
  `ProbabilityTheory.gmmScoreCov`, `ProbabilityTheory.gmmSandwichCov`,
  `ProbabilityTheory.gmmSandwichCov_self`,
  `ProbabilityTheory.posSemidef_gmmSandwichCov_sub_optimal`:
  weighted GMM quadratic form, sandwich covariance matrix, optimal weighting collapse, and
  Gauss–Markov Loewner optimality.
* `ProbabilityTheory.separableJacobian`, `ProbabilityTheory.kronecker_inv`,
  `ProbabilityTheory.isHermitian_kronecker_inv`,
  `ProbabilityTheory.separableJacobian_conjTranspose_mul_kronecker_inv_mul`,
  `ProbabilityTheory.re_dotProduct_mulVec_inv_pos`,
  `ProbabilityTheory.im_dotProduct_mulVec_inv_eq_zero`,
  `ProbabilityTheory.inv_separableJacobian_conjTranspose_mul_kronecker_inv_mul`:
  Kronecker-product inversion and exact factorization of separable Jacobian information matrices.
* `InformationTheory.HasLocationScore.integral_cexp_mul_score`,
  `ProbabilityTheory.ecfLocationDeriv`, `ProbabilityTheory.integral_norm_score_sub_ecf_sq_eq`,
  `ProbabilityTheory.ecf_info_le_locationFisherInfo`,
  `ProbabilityTheory.posSemidef_variance_inv_sub_fisher_inv_smul`,
  `ProbabilityTheory.posDef_variance_inv_sub_fisher_inv_smul_of_not_gaussian`,
  `ProbabilityTheory.posDef_variance_inv_sub_fisher_inv_smul_iff`:
  Fourier integration by parts for Stein location scores, discrete ECF Fisher information bound,
  and Cramér–Rao Loewner dominance with Gaussian rigidity.
* `ProbabilityTheory.blockCharFun`, `ProbabilityTheory.blockCharFun_eq_prod_of_iIndepFun`:
  multi-lag block characteristic functions and product factorization under independence.
* `ProbabilityTheory.not_exists_bimodalGaussianMixture_eq_gaussianReal`,
  `ProbabilityTheory.posDef_cramerRao_gap_bimodalGaussianMixture`,
  `ProbabilityTheory.cramerRao_gap_gaussianReal_eq_zero`,
  `ProbabilityTheory.posDef_ecfCovMatrix_gaussianReal_onePoint`:
  nontrivial Gaussian, bimodal mixture, and positive-definite grid witnesses.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker NNReal

namespace ProbabilityTheory

/-! ### 1. Empirical characteristic function and covariance kernel -/

section EmpiricalCharFun

private lemma norm_cexp_I_mul_mul (u x : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (u : ℂ) * (x : ℂ) = (((u * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_cexp_I_mul_mul (u x : ℝ) :
    star (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I, Complex.conj_ofReal]

private lemma integrable_cexp_I_mul_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))) μ :=
  Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (norm_cexp_I_mul_mul u x).le)

private lemma star_integral_cexp_eq {μ : Measure ℝ} (v : ℝ) :
    star (∫ x, Complex.exp (Complex.I * (v : ℂ) * (x : ℂ)) ∂μ) =
      ∫ x, Complex.exp (Complex.I * ((-v : ℝ) : ℂ) * (x : ℂ)) ∂μ := by
  rw [Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ star_cexp_I_mul_mul v x)

/-- Empirical characteristic function of a sample `x : ℕ → ℝ` of size `N` at frequency `u`. -/
noncomputable def empiricalCharFun (x : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Complex.exp (Complex.I * u * x n)

lemma empiricalCharFun_def (x : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    empiricalCharFun x N u =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Complex.exp (Complex.I * u * x n) := by rfl

@[simp, grind =]
theorem empiricalCharFun_zero (x : ℕ → ℝ) (u : ℝ) : empiricalCharFun x 0 u = 0 := by
  simp [empiricalCharFun_def]

/-- At frequency `0`, the empirical characteristic function of a nonempty sample equals `1`. -/
theorem empiricalCharFun_zero_freq (x : ℕ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    empiricalCharFun x N 0 = 1 := by
  rw [empiricalCharFun_def]; simp [Nat.cast_ne_zero.mpr hN]

/-- Conjugate symmetry of `empiricalCharFun`: `φ_N(-u) = star (φ_N(u))`. -/
theorem empiricalCharFun_neg (x : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    empiricalCharFun x N (-u) = star (empiricalCharFun x N u) := by
  rw [empiricalCharFun_def, empiricalCharFun_def, star_mul', star_inv₀,
    show star (N : ℂ) = (N : ℂ) by simp, star_sum]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ (star_cexp_I_mul_mul u (x n)).symm

/-- Pointwise norm bound `‖empiricalCharFun x N u‖ ≤ 1`. -/
theorem norm_empiricalCharFun_le_one (x : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    ‖empiricalCharFun x N u‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [empiricalCharFun_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum :
        ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * (u : ℂ) * (x n : ℂ))‖ ≤ (N : ℝ) :=
      (norm_sum_le _ _).trans_eq (by simp [norm_cexp_I_mul_mul])
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
      (inv_mul_cancel₀ hNpos.ne')

/-- Centered Fourier moment score `j ↦ exp(i u_j x) - φ(u_j)` on a grid `u : ι → ℝ`. -/
noncomputable def ecfMomentScore {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) (x : ℝ) : ι → ℂ :=
  fun j ↦ Complex.exp (Complex.I * u j * x) - φ (u j)

lemma ecfMomentScore_def {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) (x : ℝ) :
    ecfMomentScore φ u x = fun j ↦ Complex.exp (Complex.I * u j * x) - φ (u j) := by rfl

@[simp, grind =]
theorem ecfMomentScore_apply {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) (x : ℝ) (j : ι) :
    ecfMomentScore φ u x j = Complex.exp (Complex.I * u j * x) - φ (u j) := by rfl

/-- Every coordinate of `ecfMomentScore φ u` has mean zero under a probability measure with
characteristic function `φ`. -/
theorem integral_ecfMomentScore_eq_zero {ι : Type*} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℂ} (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ)
    (u : ι → ℝ) (j : ι) :
    ∫ x, ecfMomentScore φ u x j ∂μ = 0 := by
  simp only [ecfMomentScore_apply]
  rw [integral_sub (integrable_cexp_I_mul_mul (u j)) (integrable_const _),
    integral_const, probReal_univ, one_smul, ← hφ (u j), sub_self]

/-- Empirical characteristic function covariance kernel `C(u, v) = φ(u - v) - φ(u) * star (φ v)`. -/
def ecfCovKernel (φ : ℝ → ℂ) (u v : ℝ) : ℂ :=
  φ (u - v) - φ u * star (φ v)

lemma ecfCovKernel_def (φ : ℝ → ℂ) (u v : ℝ) :
    ecfCovKernel φ u v = φ (u - v) - φ u * star (φ v) := by rfl

/-- Diagonal evaluation `ecfCovKernel φ u u = φ 0 - φ u * star (φ u)`. -/
theorem ecfCovKernel_diag (φ : ℝ → ℂ) (u : ℝ) :
    ecfCovKernel φ u u = φ 0 - φ u * star (φ u) := by
  rw [ecfCovKernel_def, sub_self]

/-- Integral covariance representation of `ecfCovKernel` under a probability measure `μ` with
characteristic function `φ(t) = ∫ exp(i t x) dμ`. -/
theorem ecfCovKernel_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u v : ℝ) :
    ecfCovKernel φ u v =
      ∫ x, (Complex.exp (Complex.I * u * x) - φ u) *
        star (Complex.exp (Complex.I * v * x) - φ v) ∂μ := by
  have hexp (x : ℝ) :
      (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) - φ u) *
          star (Complex.exp (Complex.I * (v : ℂ) * (x : ℂ)) - φ v) =
        Complex.exp (Complex.I * ((u - v : ℝ) : ℂ) * (x : ℂ)) -
          Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * star (φ v) -
          φ u * Complex.exp (Complex.I * ((-v : ℝ) : ℂ) * (x : ℂ)) + φ u * star (φ v) := by
    rw [star_sub, star_cexp_I_mul_mul]
    have hmul :
        Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * ((-v : ℝ) : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * ((u - v : ℝ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination hmul
  simp_rw [hexp]
  have h1 := integrable_cexp_I_mul_mul (μ := μ) (u - v)
  have h2 := (integrable_cexp_I_mul_mul (μ := μ) u).mul_const (star (φ v))
  have h3 := (integrable_cexp_I_mul_mul (μ := μ) (-v)).const_mul (φ u)
  have h12 : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * ((u - v : ℝ) : ℂ) * (x : ℂ)) -
        Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * star (φ v)) μ := h1.sub h2
  have h123 : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * ((u - v : ℝ) : ℂ) * (x : ℂ)) -
        Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * star (φ v) -
        φ u * Complex.exp (Complex.I * ((-v : ℝ) : ℂ) * (x : ℂ))) μ := h12.sub h3
  rw [integral_add h123 (integrable_const _), integral_sub h12 h3, integral_sub h1 h2,
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul,
    ← hφ (u - v), ← hφ u, ← star_integral_cexp_eq (μ := μ) v, ← hφ v, ecfCovKernel_def]; ring

/-- Hermitian symmetry of the ECF covariance kernel: `star (C(u, v)) = C(v, u)`. -/
theorem star_ecfCovKernel {μ : Measure ℝ} {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u v : ℝ) :
    star (ecfCovKernel φ u v) = ecfCovKernel φ v u := by
  rw [ecfCovKernel_def, ecfCovKernel_def, star_sub, star_mul', star_star, mul_comm,
    hφ (u - v), star_integral_cexp_eq, ← neg_sub v u, neg_neg, ← hφ (v - u)]

/-- Discrete ECF covariance matrix `(ecfCovKernel φ (u i) (u j))_{i, j}` on a grid `u : ι → ℝ`. -/
def ecfCovMatrix {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ecfCovKernel φ (u i) (u j)

lemma ecfCovMatrix_def {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) :
    ecfCovMatrix φ u = Matrix.of fun i j ↦ ecfCovKernel φ (u i) (u j) := by rfl

@[simp, grind =]
theorem ecfCovMatrix_apply {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) (i j : ι) :
    ecfCovMatrix φ u i j = ecfCovKernel φ (u i) (u j) := by rfl

/-- The discrete ECF covariance matrix of any characteristic function is Hermitian. -/
theorem isHermitian_ecfCovMatrix {ι : Type*} {μ : Measure ℝ} {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ) :
    (ecfCovMatrix φ u).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, ecfCovMatrix_apply]
  exact star_ecfCovKernel hφ (u j) (u i)

private lemma integrable_ecfMomentScore_mul_star {ι : Type*} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (φ : ℝ → ℂ) (u : ι → ℝ) (i j : ι) :
    Integrable (fun x : ℝ ↦ ecfMomentScore φ u x i * star (ecfMomentScore φ u x j)) μ := by
  refine Integrable.of_bound ?_ ((1 + ‖φ (u i)‖) * (1 + ‖φ (u j)‖))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · simp only [ecfMomentScore_apply, Complex.star_def]; fun_prop
  · rw [norm_mul, norm_star]
    exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_cexp_I_mul_mul]))
      ((norm_sub_le _ _).trans (by rw [norm_cexp_I_mul_mul])) (norm_nonneg _) (by positivity)

/-- Quadratic-form `L²(μ)` identity for the discrete ECF covariance matrix:
`star c ⬝ᵥ (ecfCovMatrix φ u *ᵥ c) = ∫ ‖∑ j, star (c j) * ecfMomentScore φ u x j‖² dμ`. -/
theorem dotProduct_mulVec_ecfCovMatrix_eq_integral {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ) (c : ι → ℂ) :
    star c ⬝ᵥ (ecfCovMatrix φ u *ᵥ c) =
      ((∫ x, ‖∑ j, star (c j) * ecfMomentScore φ u x j‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hint (i j : ι) :
      Integrable (fun x : ℝ ↦
        star (c i) * (ecfMomentScore φ u x i * star (ecfMomentScore φ u x j)) * c j) μ :=
    ((integrable_ecfMomentScore_mul_star φ u i j).const_mul _).mul_const _
  calc
    star c ⬝ᵥ (ecfCovMatrix φ u *ᵥ c)
      = ∑ i, ∑ j, star (c i) * (ecfCovKernel φ (u i) (u j) * c j) := by
          simp [dotProduct, mulVec, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ x, star (c i) *
          (ecfMomentScore φ u x i * star (ecfMomentScore φ u x j)) * c j ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [ecfCovKernel_eq_integral hφ, integral_mul_const, integral_const_mul, mul_assoc]; rfl
    _ = ∑ i, ∫ x, ∑ j, star (c i) *
          (ecfMomentScore φ u x i * star (ecfMomentScore φ u x j)) * c j ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ x, ∑ i, ∑ j, star (c i) *
          (ecfMomentScore φ u x i * star (ecfMomentScore φ u x j)) * c j ∂μ :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ x, (((‖∑ j, star (c j) * ecfMomentScore φ u x j‖ ^ 2 : ℝ) : ℂ)) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
          set z : ℂ := ∑ j, star (c j) * ecfMomentScore φ u x j
          rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z by
            rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]]
          dsimp only [z]; rw [star_sum, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [star_mul', star_star]; ring
    _ = ((∫ x, ‖∑ j, star (c j) * ecfMomentScore φ u x j‖ ^ 2 ∂μ : ℝ) : ℂ) :=
          integral_complex_ofReal

/-- The discrete ECF covariance matrix of any probability measure on `ℝ` is positive semidefinite.
-/
theorem posSemidef_ecfCovMatrix {ι : Type*} [Finite ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℂ} (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ) :
    (ecfCovMatrix φ u).PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_ecfCovMatrix hφ u) fun c ↦ ?_
  rw [dotProduct_mulVec_ecfCovMatrix_eq_integral hφ u c]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

end EmpiricalCharFun

/-! ### 2. GMM quadratic forms, sandwich covariances, and Gauss–Markov Loewner optimality -/

section GMMSandwich

private lemma im_dotProduct_mulVec_eq_zero {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) (h : m → ℂ) : (star h ⬝ᵥ (M *ᵥ h)).im = 0 := by
  have hstar : star (star h ⬝ᵥ (M *ᵥ h)) = star h ⬝ᵥ (M *ᵥ h) := by
    rw [← star_dotProduct, star_mulVec, hM.eq, ← dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp hstar

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- Weighted GMM quadratic form `Re(hᴴ K⁻¹ h)`. -/
noncomputable def gmmQuadForm (K : Matrix m m ℂ) (h : m → ℂ) : ℝ :=
  (star h ⬝ᵥ (K⁻¹ *ᵥ h)).re

lemma gmmQuadForm_def (K : Matrix m m ℂ) (h : m → ℂ) :
    gmmQuadForm K h = (star h ⬝ᵥ (K⁻¹ *ᵥ h)).re := by rfl

@[simp, grind =]
theorem gmmQuadForm_zero (K : Matrix m m ℂ) : gmmQuadForm K 0 = 0 := by simp [gmmQuadForm_def]

/-- For positive semidefinite `K`, `star h ⬝ᵥ (K⁻¹ *ᵥ h)` is real and equals `gmmQuadForm K h`. -/
theorem dotProduct_mulVec_inv_eq_ofReal_gmmQuadForm {K : Matrix m m ℂ} (hK : K.PosSemidef)
    (h : m → ℂ) : star h ⬝ᵥ (K⁻¹ *ᵥ h) = (gmmQuadForm K h : ℂ) := by
  apply Complex.ext <;> simp [gmmQuadForm_def, im_dotProduct_mulVec_eq_zero hK.inv.isHermitian h]

/-- Nonnegativity of `gmmQuadForm` for positive semidefinite `K`. -/
theorem gmmQuadForm_nonneg {K : Matrix m m ℂ} (hK : K.PosSemidef) (h : m → ℂ) :
    0 ≤ gmmQuadForm K h := (Complex.le_def.mp (hK.inv.dotProduct_mulVec_nonneg h)).1

/-- Strict positivity of `gmmQuadForm` for positive definite `K` and nonzero `h`. -/
theorem gmmQuadForm_pos {K : Matrix m m ℂ} (hK : K.PosDef) {h : m → ℂ} (hh : h ≠ 0) :
    0 < gmmQuadForm K h := (Complex.lt_def.mp (hK.inv.dotProduct_mulVec_pos hh)).1

/-- Weighted GMM Hessian / information matrix `Gᴴ K⁻¹ G`. -/
noncomputable def gmmHessian (G : Matrix m n ℂ) (K : Matrix m m ℂ) : Matrix n n ℂ :=
  Gᴴ * K⁻¹ * G

lemma gmmHessian_def (G : Matrix m n ℂ) (K : Matrix m m ℂ) :
    gmmHessian G K = Gᴴ * K⁻¹ * G := by rfl

/-- The GMM Hessian `Gᴴ K⁻¹ G` is Hermitian whenever `K` is Hermitian. -/
theorem isHermitian_gmmHessian (G : Matrix m n ℂ) {K : Matrix m m ℂ} (hK : K.IsHermitian) :
    (gmmHessian G K).IsHermitian :=
  isHermitian_conjTranspose_mul_mul G (by rw [IsHermitian, conjTranspose_nonsing_inv, hK.eq])

/-- The GMM Hessian `Gᴴ K⁻¹ G` is positive semidefinite whenever `K` is positive semidefinite. -/
theorem posSemidef_gmmHessian [Finite n] (G : Matrix m n ℂ) {K : Matrix m m ℂ}
    (hK : K.PosSemidef) : (gmmHessian G K).PosSemidef := hK.inv.conjTranspose_mul_mul_same G

/-- The GMM Hessian `Gᴴ K⁻¹ G` is positive definite when `K.PosDef` and `G.mulVec` is injective. -/
theorem posDef_gmmHessian [Fintype n] {G : Matrix m n ℂ} {K : Matrix m m ℂ} (hK : K.PosDef)
    (hG : Function.Injective G.mulVec) : (gmmHessian G K).PosDef :=
  hK.inv.conjTranspose_mul_mul_same hG

/-- Positive definiteness of `gmmHessian G C` forces `G.mulVec` to be injective, so `gmmHessian G K`
is positive definite for every positive definite weight matrix `K`. -/
theorem posDef_gmmHessian_of_posDef [Finite n] {G : Matrix m n ℂ} {C K : Matrix m m ℂ}
    (hK : K.PosDef) (hHC : (gmmHessian G C).PosDef) : (gmmHessian G K).PosDef := by
  have := Fintype.ofFinite n
  refine posDef_gmmHessian hK fun x y hxy ↦ ?_
  have hH0 : gmmHessian G C *ᵥ (x - y) = 0 := by
    rw [gmmHessian_def, ← mulVec_mulVec, mulVec_sub, hxy, sub_self, mulVec_zero]
  exact sub_eq_zero.mp (hHC.mulVec_injective (hH0.trans (mulVec_zero _).symm))

/-- Weighted GMM score covariance matrix `Gᴴ K⁻¹ C K⁻¹ G`. -/
noncomputable def gmmScoreCov (G : Matrix m n ℂ) (K C : Matrix m m ℂ) : Matrix n n ℂ :=
  Gᴴ * K⁻¹ * C * K⁻¹ * G

lemma gmmScoreCov_def (G : Matrix m n ℂ) (K C : Matrix m m ℂ) :
    gmmScoreCov G K C = Gᴴ * K⁻¹ * C * K⁻¹ * G := by rfl

/-- `gmmScoreCov G K C` is Hermitian whenever `K` and `C` are Hermitian. -/
theorem isHermitian_gmmScoreCov (G : Matrix m n ℂ) {K C : Matrix m m ℂ}
    (hK : K.IsHermitian) (hC : C.IsHermitian) : (gmmScoreCov G K C).IsHermitian := by
  rw [gmmScoreCov_def, IsHermitian]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    hK.eq, hC.eq, Matrix.mul_assoc]

/-- `gmmScoreCov G K C` is positive semidefinite when `K` is Hermitian and `C` is PSD. -/
theorem posSemidef_gmmScoreCov [Finite n] (G : Matrix m n ℂ) {K C : Matrix m m ℂ}
    (hK : K.IsHermitian) (hC : C.PosSemidef) : (gmmScoreCov G K C).PosSemidef := by
  rw [show gmmScoreCov G K C = (K⁻¹ * G)ᴴ * C * (K⁻¹ * G) by
    rw [gmmScoreCov_def, conjTranspose_mul, conjTranspose_nonsing_inv, hK.eq]
    simp only [Matrix.mul_assoc]]
  exact hC.conjTranspose_mul_mul_same (K⁻¹ * G)

/-- At optimal weighting `K = C` with invertible `C`, `gmmScoreCov G C C = gmmHessian G C`. -/
theorem gmmScoreCov_self (G : Matrix m n ℂ) {C : Matrix m m ℂ} (hC : IsUnit C) :
    gmmScoreCov G C C = gmmHessian G C := by
  rw [gmmScoreCov_def, gmmHessian_def, Matrix.mul_assoc Gᴴ,
    nonsing_inv_mul C ((isUnit_iff_isUnit_det C).mp hC), Matrix.mul_one]

section Sandwich

variable [Fintype n] [DecidableEq n]

/-- GMM sandwich asymptotic covariance `(Gᴴ K⁻¹ G)⁻¹ (Gᴴ K⁻¹ C K⁻¹ G) (Gᴴ K⁻¹ G)⁻¹`. -/
noncomputable def gmmSandwichCov (G : Matrix m n ℂ) (K C : Matrix m m ℂ) : Matrix n n ℂ :=
  (gmmHessian G K)⁻¹ * gmmScoreCov G K C * (gmmHessian G K)⁻¹

lemma gmmSandwichCov_def (G : Matrix m n ℂ) (K C : Matrix m m ℂ) :
    gmmSandwichCov G K C = (gmmHessian G K)⁻¹ * gmmScoreCov G K C * (gmmHessian G K)⁻¹ := by rfl

/-- `gmmSandwichCov G K C` is Hermitian whenever `K` and `C` are Hermitian. -/
theorem isHermitian_gmmSandwichCov (G : Matrix m n ℂ) {K C : Matrix m m ℂ}
    (hK : K.IsHermitian) (hC : C.IsHermitian) : (gmmSandwichCov G K C).IsHermitian := by
  rw [gmmSandwichCov_def, IsHermitian]
  simp only [conjTranspose_mul, conjTranspose_nonsing_inv, (isHermitian_gmmHessian G hK).eq,
    (isHermitian_gmmScoreCov G hK hC).eq, Matrix.mul_assoc]

/-- `gmmSandwichCov G K C` is positive semidefinite when `K` is Hermitian and `C` is PSD. -/
theorem posSemidef_gmmSandwichCov (G : Matrix m n ℂ) {K C : Matrix m m ℂ}
    (hK : K.IsHermitian) (hC : C.PosSemidef) : (gmmSandwichCov G K C).PosSemidef := by
  rw [show gmmSandwichCov G K C = (gmmHessian G K)⁻¹ᴴ * gmmScoreCov G K C * (gmmHessian G K)⁻¹ by
    rw [conjTranspose_nonsing_inv, (isHermitian_gmmHessian G hK).eq, gmmSandwichCov_def]]
  exact (posSemidef_gmmScoreCov G hK hC).conjTranspose_mul_mul_same _

/-- At optimal weighting `K = C`, the GMM sandwich covariance collapses to `(Gᴴ C⁻¹ G)⁻¹`. -/
theorem gmmSandwichCov_self {G : Matrix m n ℂ} {C : Matrix m m ℂ}
    (hC : C.PosDef) (hHC : (gmmHessian G C).PosDef) :
    gmmSandwichCov G C C = (Gᴴ * C⁻¹ * G)⁻¹ := by
  rw [gmmSandwichCov_def, gmmScoreCov_self G hC.isUnit,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hHC.isUnit), Matrix.one_mul, gmmHessian_def]

/-- Exact Gauss–Markov discrepancy factorization `gmmSandwichCov G K C - (Gᴴ C⁻¹ G)⁻¹ = A C Aᴴ`
for `A = (gmmHessian G K)⁻¹ * Gᴴ * K⁻¹ - (gmmHessian G C)⁻¹ * Gᴴ * C⁻¹`. -/
theorem gmmSandwichCov_sub_optimal_eq {G : Matrix m n ℂ} {C K : Matrix m m ℂ}
    (hC : C.PosDef) (hK : K.PosDef) (hHC : (gmmHessian G C).PosDef) :
    gmmSandwichCov G K C - (Gᴴ * C⁻¹ * G)⁻¹ =
      ((gmmHessian G K)⁻¹ * Gᴴ * K⁻¹ - (gmmHessian G C)⁻¹ * Gᴴ * C⁻¹) * C *
        ((gmmHessian G K)⁻¹ * Gᴴ * K⁻¹ - (gmmHessian G C)⁻¹ * Gᴴ * C⁻¹)ᴴ := by
  have hHK : (gmmHessian G K).PosDef := posDef_gmmHessian_of_posDef hK hHC
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hHCdet : IsUnit (gmmHessian G C).det := (isUnit_iff_isUnit_det _).mp hHC.isUnit
  have hHKdet : IsUnit (gmmHessian G K).det := (isUnit_iff_isUnit_det _).mp hHK.isUnit
  set B₁ : Matrix n m ℂ := (gmmHessian G K)⁻¹ * Gᴴ * K⁻¹
  set B₀ : Matrix n m ℂ := (gmmHessian G C)⁻¹ * Gᴴ * C⁻¹
  have hB₁H : B₁ᴴ = K⁻¹ * G * (gmmHessian G K)⁻¹ := by
    dsimp only [B₁]; simp only [conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hK.isHermitian.eq, hHK.isHermitian.eq, Matrix.mul_assoc]
  have hB₀H : B₀ᴴ = C⁻¹ * G * (gmmHessian G C)⁻¹ := by
    dsimp only [B₀]; simp only [conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hC.isHermitian.eq, hHC.isHermitian.eq, Matrix.mul_assoc]
  have hB₁G : B₁ * G = 1 := by
    dsimp only [B₁]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, ← gmmHessian_def,
      nonsing_inv_mul _ hHKdet]
  have hB₀G : B₀ * G = 1 := by
    dsimp only [B₀]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, ← gmmHessian_def,
      nonsing_inv_mul _ hHCdet]
  have h11 : B₁ * C * B₁ᴴ = gmmSandwichCov G K C := by
    rw [hB₁H, gmmSandwichCov_def, gmmScoreCov_def]; dsimp only [B₁]; simp only [Matrix.mul_assoc]
  have h10 : B₁ * C * B₀ᴴ = (gmmHessian G C)⁻¹ := by
    rw [hB₀H, show B₁ * C * (C⁻¹ * G * (gmmHessian G C)⁻¹) =
        B₁ * (C * C⁻¹) * G * (gmmHessian G C)⁻¹ by simp only [Matrix.mul_assoc],
      mul_nonsing_inv C hCdet, Matrix.mul_one, hB₁G, Matrix.one_mul]
  have h01 : B₀ * C * B₁ᴴ = (gmmHessian G C)⁻¹ := by
    have hconj := congrArg conjTranspose h10
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      hC.isHermitian.eq, hHC.isHermitian.eq, Matrix.mul_assoc] using hconj
  have h00 : B₀ * C * B₀ᴴ = (gmmHessian G C)⁻¹ := by
    rw [hB₀H, show B₀ * C * (C⁻¹ * G * (gmmHessian G C)⁻¹) =
        B₀ * (C * C⁻¹) * G * (gmmHessian G C)⁻¹ by simp only [Matrix.mul_assoc],
      mul_nonsing_inv C hCdet, Matrix.mul_one, hB₀G, Matrix.one_mul]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    h11, h10, h01, h00, gmmHessian_def]; abel

/-- **Gauss–Markov Loewner optimality** of optimal GMM weighting: for positive definite `C`, `K`
and `(gmmHessian G C).PosDef`, `gmmSandwichCov G K C - (Gᴴ C⁻¹ G)⁻¹` is positive semidefinite. -/
theorem posSemidef_gmmSandwichCov_sub_optimal {G : Matrix m n ℂ} {C K : Matrix m m ℂ}
    (hC : C.PosDef) (hK : K.PosDef) (hHC : (gmmHessian G C).PosDef) :
    (gmmSandwichCov G K C - (Gᴴ * C⁻¹ * G)⁻¹).PosSemidef := by
  rw [gmmSandwichCov_sub_optimal_eq hC hK hHC]
  exact hC.posSemidef.mul_mul_conjTranspose_same _

end Sandwich

end GMMSandwich

/-! ### 3. Kronecker separable covariance factorization -/

section KroneckerFactorization

/-- Separable Jacobian matrix `(j, a), b ↦ ψ j * R a b` from frequency factor `ψ` and block `R`. -/
def separableJacobian {m n α : Type*} [Mul α] (ψ : m → α) (R : Matrix n n α) :
    Matrix (m × n) n α :=
  Matrix.of fun ja b ↦ ψ ja.1 * R ja.2 b

lemma separableJacobian_def {m n α : Type*} [Mul α] (ψ : m → α) (R : Matrix n n α) :
    separableJacobian ψ R = Matrix.of fun ja b ↦ ψ ja.1 * R ja.2 b := by rfl

@[simp, grind =]
theorem separableJacobian_apply {m n α : Type*} [Mul α] (ψ : m → α) (R : Matrix n n α)
    (ja : m × n) (b : n) : separableJacobian ψ R ja b = ψ ja.1 * R ja.2 b := by rfl

/-- Inverse of a Kronecker product of invertible matrices: `(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`. -/
theorem kronecker_inv {m n α : Type*} [CommRing α] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m α} {B : Matrix n n α}
    (hA : IsUnit A) (hB : IsUnit B) : (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [← mul_kronecker_mul, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA),
    mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB), one_kronecker_one]

/-- The inverse of a Kronecker product of Hermitian matrices is Hermitian. -/
theorem isHermitian_kronecker_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {R : Matrix n n ℂ}
    (hCh : C.IsHermitian) (hRh : R.IsHermitian) : (C ⊗ₖ R)⁻¹.IsHermitian := by
  rw [IsHermitian, conjTranspose_nonsing_inv, (hCh.kronecker hRh).eq]

/-- Exact Kronecker-separable information factorization:
`Gᴴ * (C ⊗ₖ R)⁻¹ * G = (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)) • R` for `G = separableJacobian ψ R`. -/
theorem separableJacobian_conjTranspose_mul_kronecker_inv_mul {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {R : Matrix n n ℂ}
    (hC : IsUnit C) (hRh : R.IsHermitian) (hRu : IsUnit R) (ψ : m → ℂ) :
    (separableJacobian ψ R)ᴴ * (C ⊗ₖ R)⁻¹ * separableJacobian ψ R =
      (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)) • R := by
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hRu
  have hmid : (C⁻¹ ⊗ₖ R⁻¹) * separableJacobian ψ R =
      Matrix.of fun (jc : m × n) (b : n) ↦ (C⁻¹ *ᵥ ψ) jc.1 * (1 : Matrix n n ℂ) jc.2 b := by
    ext ⟨j, c⟩ b
    simp only [Matrix.mul_apply, kronecker_apply, separableJacobian_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [show (∑ k : m, ∑ d : n, C⁻¹ j k * R⁻¹ c d * (ψ k * R d b)) =
        (∑ k : m, C⁻¹ j k * ψ k) * (∑ d : n, R⁻¹ c d * R d b) by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring,
      show (∑ d : n, R⁻¹ c d * R d b) = (1 : Matrix n n ℂ) c b by
        simpa only [Matrix.mul_apply] using congr_fun (congr_fun (nonsing_inv_mul R hRdet) c) b]
    rfl
  rw [kronecker_inv hC hRu, Matrix.mul_assoc, hmid]
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, separableJacobian_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  have hinner (j : m) :
      (∑ c : n, star (ψ j * R c a) * ((C⁻¹ *ᵥ ψ) j * if c = b then 1 else 0)) =
        star (ψ j) * (C⁻¹ *ᵥ ψ) j * R a b := by
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one, star_mul']
      rw [show star (R b a) = R a b by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hRh.eq a) b]; ring
    · intro c _ hcb; simp [hcb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  simp_rw [hinner, ← Finset.sum_mul]; rfl

/-- `gmmHessian` form of the Kronecker-separable factorization. -/
theorem gmmHessian_separableJacobian_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {R : Matrix n n ℂ}
    (hC : IsUnit C) (hRh : R.IsHermitian) (hRu : IsUnit R) (ψ : m → ℂ) :
    gmmHessian (separableJacobian ψ R) (C ⊗ₖ R) = (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)) • R :=
  separableJacobian_conjTranspose_mul_kronecker_inv_mul hC hRh hRu ψ

/-- For positive definite `C` and nonzero `ψ`, `star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)` has positive real part. -/
theorem re_dotProduct_mulVec_inv_pos {m : Type*} [Fintype m] [DecidableEq m]
    {C : Matrix m m ℂ} (hC : C.PosDef) {ψ : m → ℂ} (hψ : ψ ≠ 0) :
    0 < (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)).re := gmmQuadForm_pos hC hψ

/-- For positive definite `C`, `star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)` has zero imaginary part. -/
theorem im_dotProduct_mulVec_inv_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {C : Matrix m m ℂ} (hC : C.PosDef) (ψ : m → ℂ) :
    (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ)).im = 0 := im_dotProduct_mulVec_eq_zero hC.inv.isHermitian ψ

/-- Inverse of the Kronecker-separable information matrix:
`(Gᴴ * (C ⊗ₖ R)⁻¹ * G)⁻¹ = (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ))⁻¹ • R⁻¹`. -/
theorem inv_separableJacobian_conjTranspose_mul_kronecker_inv_mul {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {R : Matrix n n ℂ}
    (hC : C.PosDef) (hR : R.PosDef) {ψ : m → ℂ} (hψ : ψ ≠ 0) :
    ((separableJacobian ψ R)ᴴ * (C ⊗ₖ R)⁻¹ * separableJacobian ψ R)⁻¹ =
      (star ψ ⬝ᵥ (C⁻¹ *ᵥ ψ))⁻¹ • R⁻¹ := by
  rw [separableJacobian_conjTranspose_mul_kronecker_inv_mul hC.isUnit hR.isHermitian hR.isUnit ψ]
  refine inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (hC.inv.dotProduct_mulVec_pos hψ).ne', one_smul,
    mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)]

/-- Positive definiteness of the separable GMM Hessian `(Gᴴ (C ⊗ₖ R)⁻¹ G)` when `C`, `R` are
positive definite and `ψ ≠ 0`. -/
theorem posDef_gmmHessian_separableJacobian_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {C : Matrix m m ℂ} {R : Matrix n n ℂ}
    (hC : C.PosDef) (hR : R.PosDef) {ψ : m → ℂ} (hψ : ψ ≠ 0) :
    (gmmHessian (separableJacobian ψ R) (C ⊗ₖ R)).PosDef := by
  rw [gmmHessian_separableJacobian_kronecker hC.isUnit hR.isHermitian hR.isUnit ψ]
  exact hR.smul (hC.inv.dotProduct_mulVec_pos hψ)

end KroneckerFactorization

/-! ### 4. Stein location score, Fourier derivative, and Cramér–Rao Loewner dominance -/

section SteinFourier

private lemma integrable_trig_mul_lp {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) (ρ : Lp ℝ 2 μ) :
    Integrable (fun x ↦ g x * ρ x) μ :=
  ((Lp.memLp ρ).integrable one_le_two).norm.mono'
    (hg.measurable.mul (Lp.stronglyMeasurable ρ).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg1 x))

private lemma integral_cos_mul_score {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : InformationTheory.HasLocationScore μ ρ) (u : ℝ) :
    ∫ x, Real.cos (u * x) * ρ x ∂μ = -u * ∫ x, Real.sin (u * x) ∂μ := by
  have hder : deriv (fun x ↦ Real.cos (u * x)) = fun x ↦ -u * Real.sin (u * x) := funext fun x ↦
    (((Real.hasDerivAt_cos (u * x)).comp x (((hasDerivAt_id x).const_mul u).congr_deriv
      (mul_one u)) : HasDerivAt (fun x ↦ Real.cos (u * x)) _ x).congr_deriv (by ring)).deriv
  have hstein := (h.integral_deriv_eq (φ := fun x ↦ Real.cos (u * x))
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    ⟨1, fun _ ↦ Real.abs_cos_le_one _⟩
    ⟨|u|, fun x ↦ by rw [hder, abs_mul, abs_neg]
                     exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_sin_le_one _)⟩).symm
  rwa [hder, integral_const_mul] at hstein

private lemma integral_sin_mul_score {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : InformationTheory.HasLocationScore μ ρ) (u : ℝ) :
    ∫ x, Real.sin (u * x) * ρ x ∂μ = u * ∫ x, Real.cos (u * x) ∂μ := by
  have hder : deriv (fun x ↦ Real.sin (u * x)) = fun x ↦ u * Real.cos (u * x) := funext fun x ↦
    (((Real.hasDerivAt_sin (u * x)).comp x (((hasDerivAt_id x).const_mul u).congr_deriv
      (mul_one u)) : HasDerivAt (fun x ↦ Real.sin (u * x)) _ x).congr_deriv (by ring)).deriv
  have hstein := (h.integral_deriv_eq (φ := fun x ↦ Real.sin (u * x))
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩
    ⟨|u|, fun x ↦ by rw [hder, abs_mul]
                     exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one _)⟩).symm
  rwa [hder, integral_const_mul] at hstein

/-- Fourier integration by parts for a Stein location score:
`∫ exp(i u x) ρ(x) dμ = i u ∫ exp(i u x) dμ`. -/
theorem _root_.InformationTheory.HasLocationScore.integral_cexp_mul_score
    {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ) (u : ℝ) :
    ∫ x, Complex.exp (Complex.I * u * x) * (ρ x : ℂ) ∂μ =
      Complex.I * u * ∫ x, Complex.exp (Complex.I * u * x) ∂μ := by
  let _ := h.isProbabilityMeasure
  have harg (x : ℝ) : Complex.I * (u : ℂ) * (x : ℂ) = (((u * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  simp_rw [show ∀ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (ρ x : ℂ) =
      ((Real.cos (u * x) * ρ x : ℝ) : ℂ) + ((Real.sin (u * x) * ρ x : ℝ) : ℂ) * Complex.I from
    fun x ↦ by rw [harg x, Complex.exp_ofReal_mul_I]; push_cast; ring]
  have hc_lp : Integrable (fun x : ℝ ↦ ((Real.cos (u * x) * ρ x : ℝ) : ℂ)) μ :=
    (integrable_trig_mul_lp (μ := μ) (g := fun x ↦ Real.cos (u * x))
      (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _) ρ).ofReal
  have hs_lp : Integrable (fun x : ℝ ↦ ((Real.sin (u * x) * ρ x : ℝ) : ℂ) * Complex.I) μ :=
    ((integrable_trig_mul_lp (μ := μ) (g := fun x ↦ Real.sin (u * x))
      (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _) ρ).ofReal).mul_const Complex.I
  rw [integral_add hc_lp hs_lp, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_cos_mul_score h u, integral_sin_mul_score h u]
  simp_rw [show ∀ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) =
      (Real.cos (u * x) : ℂ) + (Real.sin (u * x) : ℂ) * Complex.I from
    fun x ↦ by rw [harg x, Complex.exp_ofReal_mul_I]]
  have hc_int : Integrable (fun x : ℝ ↦ (Real.cos (u * x) : ℂ)) μ :=
    (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)).ofReal
  have hs_int : Integrable (fun x : ℝ ↦ (Real.sin (u * x) : ℂ) * Complex.I) μ :=
    ((Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)).ofReal).mul_const Complex.I
  rw [integral_add hc_int hs_int, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]
  set S : ℝ := ∫ x, Real.sin (u * x) ∂μ
  push_cast; linear_combination -(u : ℂ) * (S : ℂ) * Complex.I_mul_I

/-- Location-shift Fourier derivative vector `j ↦ i u_j φ(u_j)` on a grid `u : ι → ℝ`. -/
def ecfLocationDeriv {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) : ι → ℂ :=
  fun j ↦ Complex.I * u j * φ (u j)

lemma ecfLocationDeriv_def {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) :
    ecfLocationDeriv φ u = fun j ↦ Complex.I * u j * φ (u j) := by rfl

@[simp, grind =]
theorem ecfLocationDeriv_apply {ι : Type*} (φ : ℝ → ℂ) (u : ι → ℝ) (j : ι) :
    ecfLocationDeriv φ u j = Complex.I * u j * φ (u j) := by rfl

private lemma integrable_cexp_mul_score {μ : Measure ℝ} [IsFiniteMeasure μ] (u : ℝ)
    (ρ : Lp ℝ 2 μ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (ρ x : ℂ)) μ :=
  ((Lp.memLp ρ).integrable one_le_two).norm.mono'
    ((by fun_prop : Continuous _).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        (Lp.stronglyMeasurable ρ).measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_cexp_I_mul_mul, one_mul, Complex.norm_real])

/-- Covariance between `ecfMomentScore φ u` and the Stein location score equals
`ecfLocationDeriv φ u`. -/
theorem integral_ecfMomentScore_mul_score {ι : Type*} {μ : Measure ℝ} {ρ : Lp ℝ 2 μ}
    (h : InformationTheory.HasLocationScore μ ρ) {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ) (j : ι) :
    ∫ x, ecfMomentScore φ u x j * (ρ x : ℂ) ∂μ = ecfLocationDeriv φ u j := by
  let _ := h.isProbabilityMeasure
  have hρc : Integrable (fun x : ℝ ↦ (ρ x : ℂ)) μ := ((Lp.memLp ρ).integrable one_le_two).ofReal
  simp only [ecfMomentScore_apply, sub_mul, ecfLocationDeriv_apply]
  rw [integral_sub (integrable_cexp_mul_score (u j) ρ) (hρc.const_mul (φ (u j))),
    integral_const_mul, integral_complex_ofReal, h.integral_eq_zero, Complex.ofReal_zero,
    mul_zero, sub_zero, h.integral_cexp_mul_score (u j), ← hφ (u j)]

/-- Exact `L²(μ)` projection defect between the Stein location score `ρ` and its optimal linear
projection onto the finite-grid ECF moment span. -/
theorem integral_norm_score_sub_ecf_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ) {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ)
    (hC : (ecfCovMatrix φ u).PosDef) :
    ∫ x, ‖(ρ x : ℂ) - ∑ j, star (((ecfCovMatrix φ u)⁻¹ *ᵥ ecfLocationDeriv φ u) j) *
        ecfMomentScore φ u x j‖ ^ 2 ∂μ =
      (InformationTheory.locationFisherInfo μ).toReal -
        gmmQuadForm (ecfCovMatrix φ u) (ecfLocationDeriv φ u) := by
  let _ := h.isProbabilityMeasure
  set C : Matrix ι ι ℂ := ecfCovMatrix φ u
  set g : ι → ℂ := ecfLocationDeriv φ u
  set c : ι → ℂ := C⁻¹ *ᵥ g
  let Z : ℝ → ℂ := fun x ↦ ∑ j, star (c j) * ecfMomentScore φ u x j
  have hstar_c : star c ⬝ᵥ g = star g ⬝ᵥ (C⁻¹ *ᵥ g) := by
    dsimp only [c]; rw [star_mulVec, hC.inv.isHermitian.eq, ← dotProduct_mulVec]
  have hZ_norm_sq : ∫ x, ‖Z x‖ ^ 2 ∂μ = gmmQuadForm C g := by
    have hre := congrArg Complex.re (dotProduct_mulVec_ecfCovMatrix_eq_integral hφ u c)
    rw [show C *ᵥ c = g by
        dsimp only [c]
        rw [mulVec_mulVec, mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC.isUnit), one_mulVec],
      hstar_c, Complex.ofReal_re] at hre
    exact hre.symm
  have hterm_int (j : ι) :
      Integrable (fun x : ℝ ↦ star (c j) * (ecfMomentScore φ u x j * (ρ x : ℂ))) μ := by
    have hρc : Integrable (fun x : ℝ ↦ (ρ x : ℂ)) μ := ((Lp.memLp ρ).integrable one_le_two).ofReal
    exact (((integrable_cexp_mul_score (u j) ρ).sub (hρc.const_mul (φ (u j)))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [ecfMomentScore_apply, sub_mul])).const_mul _
  have hZ_rew : (fun x : ℝ ↦ Z x * (ρ x : ℂ)) =
      fun x ↦ ∑ j, star (c j) * (ecfMomentScore φ u x j * (ρ x : ℂ)) := funext fun x ↦ by
    dsimp only [Z]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_mul_ρ_int : Integrable (fun x : ℝ ↦ Z x * (ρ x : ℂ)) μ :=
    hZ_rew ▸ integrable_finsetSum _ fun j _ ↦ hterm_int j
  have hZ_mul_ρ : ∫ x, Z x * (ρ x : ℂ) ∂μ = (gmmQuadForm C g : ℂ) := by
    rw [hZ_rew, integral_finsetSum _ fun j _ ↦ hterm_int j]
    simp_rw [integral_const_mul, integral_ecfMomentScore_mul_score h hφ u]
    exact hstar_c.trans (dotProduct_mulVec_inv_eq_ofReal_gmmQuadForm hC.posSemidef g)
  have hZ_re_int : Integrable (fun x : ℝ ↦ (Z x * (ρ x : ℂ)).re) μ :=
    Complex.reCLM.integrable_comp hZ_mul_ρ_int
  have hZ_re : ∫ x, (Z x * (ρ x : ℂ)).re ∂μ = gmmQuadForm C g := by
    have hcomp := Complex.reCLM.integral_comp_comm hZ_mul_ρ_int
    change ∫ x, (Z x * (ρ x : ℂ)).re ∂μ = (∫ x, Z x * (ρ x : ℂ) ∂μ).re at hcomp
    rw [hcomp, hZ_mul_ρ, Complex.ofReal_re]
  have hZ_sq_int : Integrable (fun x : ℝ ↦ ‖Z x‖ ^ 2) μ := by
    refine Integrable.of_bound (by dsimp only [Z]; simp only [ecfMomentScore_apply]; fun_prop)
      ((∑ j, ‖star (c j)‖ * (1 + ‖φ (u j)‖)) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) 2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by rw [norm_cexp_I_mul_mul])) (norm_nonneg _)
  have hρ_sq_int : Integrable (fun x : ℝ ↦ ρ x ^ 2) μ := (Lp.memLp ρ).integrable_sq
  have hsub_int : Integrable (fun x : ℝ ↦ ρ x ^ 2 - 2 * (Z x * (ρ x : ℂ)).re) μ :=
    hρ_sq_int.sub (hZ_re_int.const_mul 2)
  change ∫ x, ‖(ρ x : ℂ) - Z x‖ ^ 2 ∂μ = _
  simp_rw [show ∀ x : ℝ, ‖(ρ x : ℂ) - Z x‖ ^ 2 =
      ρ x ^ 2 - 2 * (Z x * (ρ x : ℂ)).re + ‖Z x‖ ^ 2 from fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]; ring]
  rw [integral_add hsub_int hZ_sq_int, integral_sub hρ_sq_int (hZ_re_int.const_mul 2),
    integral_const_mul, ← h.toReal_locationFisherInfo_eq_integral_sq, hZ_re, hZ_norm_sq]; ring

/-- **Discrete ECF Fisher Information Bound**: for any measure `μ` admitting a Stein location score
`ρ` and any grid `u` with positive definite ECF covariance, the discrete ECF information does not
exceed `J(μ)`. -/
theorem ecf_info_le_locationFisherInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ) {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ)
    (hC : (ecfCovMatrix φ u).PosDef) :
    (star (ecfLocationDeriv φ u) ⬝ᵥ
      ((ecfCovMatrix φ u)⁻¹ *ᵥ ecfLocationDeriv φ u)).re ≤
      (InformationTheory.locationFisherInfo μ).toReal :=
  sub_nonneg.mp (integral_norm_score_sub_ecf_sq_eq h hφ u hC ▸ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Reciprocal efficiency bound: `J(μ)⁻¹ ≤ (gᴴ C⁻¹ g)⁻¹` whenever `ecfLocationDeriv φ u ≠ 0`. -/
theorem inv_locationFisherInfo_le_inv_ecf_info {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ) {φ : ℝ → ℂ}
    (hφ : ∀ t, φ t = ∫ x, Complex.exp (Complex.I * t * x) ∂μ) (u : ι → ℝ)
    (hC : (ecfCovMatrix φ u).PosDef) (hg : ecfLocationDeriv φ u ≠ 0) :
    ((InformationTheory.locationFisherInfo μ).toReal)⁻¹ ≤
      (gmmQuadForm (ecfCovMatrix φ u) (ecfLocationDeriv φ u))⁻¹ :=
  inv_anti₀ (gmmQuadForm_pos hC hg) (ecf_info_le_locationFisherInfo h hφ u hC)

/-- **Cramér–Rao Loewner Dominance for ARMA Covariances**: under `HasLocationScore μ ρ`,
`MemLp id 2 μ`, and `R.PosDef`, `Var[id; μ] • R⁻¹ - J(μ)⁻¹ • R⁻¹` is positive semidefinite. -/
theorem posSemidef_variance_inv_sub_fisher_inv_smul {n : Type*} [Fintype n] [DecidableEq n]
    {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ)
    (h2 : MemLp id 2 μ) {R : Matrix n n ℝ} (hR : R.PosDef) :
    ((variance id μ) • R⁻¹ -
      ((InformationTheory.locationFisherInfo μ).toReal)⁻¹ • R⁻¹).PosSemidef := by
  rw [← sub_smul]
  have hJ_pos := h.toReal_locationFisherInfo_pos
  have hle : ((InformationTheory.locationFisherInfo μ).toReal)⁻¹ ≤ variance id μ := by
    have hmul := mul_le_mul_of_nonneg_left
      (h.one_le_locationFisherInfo_mul_variance h2) (inv_nonneg.mpr hJ_pos.le)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hJ_pos.ne', one_mul] at hmul
  exact hR.inv.posSemidef.smul (sub_nonneg.mpr hle)

/-- **Strict Cramér–Rao Loewner Dominance**: whenever `μ` is not Gaussian,
`Var[id; μ] • R⁻¹ - J(μ)⁻¹ • R⁻¹` is strictly positive definite. -/
theorem posDef_variance_inv_sub_fisher_inv_smul_of_not_gaussian {n : Type*} [Fintype n]
    [DecidableEq n] {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ)
    (h2 : MemLp id 2 μ) (hng : ¬ ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v)
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    ((variance id μ) • R⁻¹ -
      ((InformationTheory.locationFisherInfo μ).toReal)⁻¹ • R⁻¹).PosDef := by
  rw [← sub_smul]
  have hJ_pos := h.toReal_locationFisherInfo_pos
  have hcr_lt : 1 < (InformationTheory.locationFisherInfo μ).toReal * variance id μ := by
    refine lt_of_le_of_ne (h.one_le_locationFisherInfo_mul_variance h2) fun heq ↦ ?_
    obtain ⟨v, _, hμ⟩ := (h.locationFisherInfo_mul_variance_eq_one_iff h2).mp heq.symm
    exact hng ⟨∫ x, x ∂μ, v, hμ⟩
  have hlt : ((InformationTheory.locationFisherInfo μ).toReal)⁻¹ < variance id μ := by
    have hmul := mul_lt_mul_of_pos_left hcr_lt (inv_pos.mpr hJ_pos)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hJ_pos.ne', one_mul] at hmul
  exact hR.inv.smul (sub_pos.mpr hlt)

/-- On a nonempty index set `n`, `Var[id; μ] • R⁻¹ - J(μ)⁻¹ • R⁻¹` is positive definite if and only
if `μ` is not Gaussian. -/
theorem posDef_variance_inv_sub_fisher_inv_smul_iff {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (h : InformationTheory.HasLocationScore μ ρ)
    (h2 : MemLp id 2 μ) {R : Matrix n n ℝ} (hR : R.PosDef) :
    ((variance id μ) • R⁻¹ -
      ((InformationTheory.locationFisherInfo μ).toReal)⁻¹ • R⁻¹).PosDef ↔
      ¬ ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v := by
  refine ⟨fun hpd ⟨m, v, hμ⟩ ↦ ?_,
    fun hng ↦ posDef_variance_inv_sub_fisher_inv_smul_of_not_gaussian h h2 hng hR⟩
  have hv_ne : v ≠ 0 := by
    intro hv0; subst hv0; rw [gaussianReal_zero_var] at hμ
    exact h.locationFisherInfo_ne_top (hμ ▸ InformationTheory.locationFisherInfo_dirac m)
  rw [hμ, InformationTheory.locationFisherInfo_gaussianReal, variance_id_gaussianReal,
    ENNReal.toReal_inv, ENNReal.coe_toReal, inv_inv, sub_self] at hpd
  obtain ⟨i⟩ := ‹Nonempty n›
  have hdiag : (0 : ℝ) < (0 : Matrix n n ℝ) i i := hpd.diag_pos
  simp at hdiag

end SteinFourier

/-! ### 5. Multi-lag block characteristic function factorization -/

section BlockCharFun

/-- Multi-lag block characteristic function of `X : ℕ → Ω → ℝ` over lags `0, ..., L - 1`. -/
noncomputable def blockCharFun {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (L : ℕ) (u : Fin L → ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ∑ l : Fin L, u l * X l ω) ∂μ

lemma blockCharFun_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (L : ℕ) (u : Fin L → ℝ) :
    blockCharFun X μ L u = ∫ ω, Complex.exp (Complex.I * ∑ l : Fin L, u l * X l ω) ∂μ := by rfl

@[simp, grind =]
theorem blockCharFun_zero_lag {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (u : Fin 0 → ℝ) : blockCharFun X μ 0 u = 1 := by
  simp [blockCharFun_def, probReal_univ]

@[simp, grind =]
theorem blockCharFun_zero_freq {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L : ℕ) : blockCharFun X μ L 0 = 1 := by
  simp [blockCharFun_def, probReal_univ]

/-- Conjugate symmetry of `blockCharFun`: evaluating at `-u` conjugates the value. -/
theorem blockCharFun_neg {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (L : ℕ) (u : Fin L → ℝ) : blockCharFun X μ L (-u) = star (blockCharFun X μ L u) := by
  rw [blockCharFun_def, blockCharFun_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I, Complex.conj_ofReal]

/-- Pointwise norm bound `‖blockCharFun X μ L u‖ ≤ 1` for any probability measure `μ`. -/
theorem norm_blockCharFun_le_one {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L : ℕ) (u : Fin L → ℝ) : ‖blockCharFun X μ L u‖ ≤ 1 := by
  rw [blockCharFun_def]
  calc
    ‖∫ ω, Complex.exp (Complex.I * ∑ l : Fin L, u l * X l ω) ∂μ‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * ∑ l : Fin L, u l * X l ω)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ω, (1 : ℝ) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [show Complex.I * ((∑ l : Fin L, u l * X l ω : ℝ) : ℂ) =
            ((∑ l : Fin L, u l * X l ω : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I])
    _ = 1 := by simp [probReal_univ]

/-- **Multi-lag block characteristic function factorization**: under `iIndepFun X μ`, the `L`-lag
block characteristic function factors into the product of marginal characteristic functions. -/
theorem blockCharFun_eq_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {μ : Measure Ω} (hX : iIndepFun X μ) (L : ℕ)
    (hmX : ∀ l : Fin L, AEMeasurable (X l) μ) (u : Fin L → ℝ) :
    blockCharFun X μ L u = ∏ l : Fin L, ∫ ω, Complex.exp (Complex.I * u l * X l ω) ∂μ := by
  rw [blockCharFun_def]
  simp_rw [show ∀ ω : Ω, Complex.exp (Complex.I * ((∑ l : Fin L, u l * X l ω : ℝ) : ℂ)) =
      ∏ l : Fin L, Complex.exp (Complex.I * (u l : ℂ) * (X l ω : ℂ)) from fun ω ↦ by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring]
  exact (hX.precomp Fin.val_injective).integral_fun_prod_comp
    (f := fun l (x : ℝ) ↦ Complex.exp (Complex.I * (u l : ℂ) * (x : ℂ)))
    hmX fun l ↦ (by fun_prop : Continuous _).aestronglyMeasurable

end BlockCharFun

/-! ### 6. Nontrivial separation and positive-definite grid witnesses -/

section Witnesses

/-- `InformationTheory.bimodalGaussianMixture` is not equal to any `gaussianReal m v`. -/
theorem not_exists_bimodalGaussianMixture_eq_gaussianReal :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), InformationTheory.bimodalGaussianMixture = gaussianReal m v := by
  rintro ⟨m, v, hμ⟩
  have hlt := InformationTheory.one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture
  have hv_ne : v ≠ 0 := by
    intro hv0; subst hv0; rw [gaussianReal_zero_var] at hμ
    exact InformationTheory.locationFisherInfo_bimodalGaussianMixture_ne_top
      (hμ ▸ InformationTheory.locationFisherInfo_dirac m)
  rw [hμ, InformationTheory.locationFisherInfo_gaussianReal, variance_id_gaussianReal,
    ENNReal.toReal_inv, ENNReal.coe_toReal, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hv_ne)] at hlt
  exact lt_irrefl 1 hlt

/-- Nontrivial witness of strict Cramér–Rao Loewner improvement on `Fin 2` for the bimodal Gaussian
mixture. -/
theorem posDef_cramerRao_gap_bimodalGaussianMixture :
    ((variance id InformationTheory.bimodalGaussianMixture) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ -
      ((InformationTheory.locationFisherInfo
        InformationTheory.bimodalGaussianMixture).toReal)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosDef := by
  obtain ⟨ρ, hρ⟩ := InformationTheory.exists_hasLocationScore_bimodalGaussianMixture
  exact posDef_variance_inv_sub_fisher_inv_smul_of_not_gaussian hρ
    InformationTheory.memLp_id_two_bimodalGaussianMixture
    not_exists_bimodalGaussianMixture_eq_gaussianReal PosDef.one

/-- Nontrivial equality witness on `Fin 2`: for `gaussianReal 0 1`, the Cramér–Rao Loewner gap
vanishes identically. -/
theorem cramerRao_gap_gaussianReal_eq_zero :
    (variance id (gaussianReal 0 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ -
      ((InformationTheory.locationFisherInfo (gaussianReal 0 1)).toReal)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 0 := by
  simp [variance_id_gaussianReal, InformationTheory.locationFisherInfo_gaussianReal]

/-- The Cramér–Rao Loewner gap for `gaussianReal 0 1` on `Fin 2` is not positive definite. -/
theorem not_posDef_cramerRao_gap_gaussianReal :
    ¬ ((variance id (gaussianReal 0 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ -
      ((InformationTheory.locationFisherInfo (gaussianReal 0 1)).toReal)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosDef := by
  rw [cramerRao_gap_gaussianReal_eq_zero]
  intro hpd; have hdiag : (0 : ℝ) < (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := hpd.diag_pos
  simp at hdiag

/-- Concrete 1-point grid witness for `gaussianReal 0 1` at `u = fun _ ↦ 1`: the ECF covariance
matrix is strictly positive definite, and its discrete ECF information lies strictly in `(0, 1)`.
-/
theorem posDef_ecfCovMatrix_gaussianReal_onePoint :
    let φ : ℝ → ℂ := fun t ↦ ∫ x, Complex.exp (Complex.I * t * x) ∂(gaussianReal 0 1)
    let u : Fin 1 → ℝ := fun _ ↦ 1
    (ecfCovMatrix φ u).PosDef ∧
      0 < gmmQuadForm (ecfCovMatrix φ u) (ecfLocationDeriv φ u) ∧
      gmmQuadForm (ecfCovMatrix φ u) (ecfLocationDeriv φ u) <
        (InformationTheory.locationFisherInfo (gaussianReal 0 1)).toReal := by
  intro φ u
  have hφ_eval (t : ℝ) : φ t = (Real.exp (-(t ^ 2 / 2)) : ℂ) := by
    have hcf : φ t = charFun (gaussianReal 0 1) t := by
      rw [charFun_apply_real]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; congr 1; ring)
    rw [hcf, charFun_gaussianReal, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hker : ecfCovKernel φ 1 1 = ((1 - Real.exp (-1) : ℝ) : ℂ) := by
    rw [ecfCovKernel_def, sub_self, hφ_eval 0, hφ_eval 1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, Complex.ofReal_one, one_pow, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    norm_num
  have hden_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hC_pd : (ecfCovMatrix φ u).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_ecfCovMatrix (μ := gaussianReal 0 1) (fun _ ↦ rfl) u) fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hvv : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [show star v ⬝ᵥ (ecfCovMatrix φ u *ᵥ v) = (((1 - Real.exp (-1)) * ‖v 0‖ ^ 2 : ℝ) : ℂ) by
      simp only [dotProduct, mulVec, Fin.sum_univ_one, ecfCovMatrix_apply, u, hker, Pi.star_apply]
      rw [Complex.ofReal_mul, ← hvv]; ring]
    exact Complex.zero_lt_real.mpr (mul_pos hden_pos (sq_pos_of_pos (norm_pos_iff.mpr hv0)))
  have hg_ne : ecfLocationDeriv φ u ≠ 0 := by
    intro h0; have h00 := congr_fun h0 0
    simp only [ecfLocationDeriv_apply, Pi.zero_apply, u, hφ_eval 1, one_pow, Complex.ofReal_one,
      mul_one] at h00
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h00
  have hCinv : (ecfCovMatrix φ u)⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (((1 - Real.exp (-1))⁻¹ : ℝ) : ℂ) := by
    refine inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, ecfCovMatrix_apply, u, hker, Matrix.of_apply,
      Matrix.one_apply_eq, ← Complex.ofReal_mul, mul_inv_cancel₀ hden_pos.ne', Complex.ofReal_one]
  have hquad_eval : gmmQuadForm (ecfCovMatrix φ u) (ecfLocationDeriv φ u) =
      Real.exp (-1) * (1 - Real.exp (-1))⁻¹ := by
    rw [gmmQuadForm_def, hCinv]
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, ecfLocationDeriv_apply, u,
      hφ_eval 1, one_pow, Complex.ofReal_one, mul_one, Matrix.of_apply]
    have hexp2 : (Real.exp (-(1 / 2 : ℝ)) : ℂ) * (Real.exp (-(1 / 2 : ℝ)) : ℂ) =
        (Real.exp (-1) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; norm_num
    rw [show star (Complex.I * (Real.exp (-(1 / 2 : ℝ)) : ℂ)) *
          ((((1 - Real.exp (-1))⁻¹ : ℝ) : ℂ) * (Complex.I * (Real.exp (-(1 / 2 : ℝ)) : ℂ))) =
        ((Real.exp (-1) * (1 - Real.exp (-1))⁻¹ : ℝ) : ℂ) by
      rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      calc
        -Complex.I * (Real.exp (-(1 / 2 : ℝ)) : ℂ) *
            ((((1 - Real.exp (-1))⁻¹ : ℝ) : ℂ) * (Complex.I * (Real.exp (-(1 / 2 : ℝ)) : ℂ)))
          = -(Complex.I * Complex.I) *
              ((Real.exp (-(1 / 2 : ℝ)) : ℂ) * (Real.exp (-(1 / 2 : ℝ)) : ℂ)) *
              (((1 - Real.exp (-1))⁻¹ : ℝ) : ℂ) := by ring
        _ = ((Real.exp (-1) * (1 - Real.exp (-1))⁻¹ : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, neg_neg, one_mul, hexp2, Complex.ofReal_mul],
      Complex.ofReal_re]
  refine ⟨hC_pd, gmmQuadForm_pos hC_pd hg_ne, ?_⟩
  rw [hquad_eval, InformationTheory.locationFisherInfo_gaussianReal]
  simp only [ENNReal.coe_one, inv_one, ENNReal.toReal_one]
  rw [← div_eq_mul_inv, div_lt_one hden_pos]
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have he_inv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity)]; linarith
  linarith

end Witnesses

end ProbabilityTheory
