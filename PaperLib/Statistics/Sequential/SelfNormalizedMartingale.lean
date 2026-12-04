module

public import PaperLib.Statistics.Sequential.EllipticalPotential
public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Moments.Azuma

/-!
# Self-Normalized Vector Martingales and Ridge Confidence Ellipsoids

This module formalizes the method-of-mixtures exponential supermartingale for vector-valued
martingale transforms with conditionally sub-Gaussian noise and the resulting anytime
self-normalized concentration bound and ridge regression confidence ellipsoid
(Abbasi-Yadkori, Pál, and Szepesvári 2011, Theorems 1 and 2; Lattimore and Szepesvári 2020,
Chapter 20) under standard Lean axioms:

1. **Gaussian Laplace-quadratic identities**:
   `ProbabilityTheory.gaussianReal_exp_linear_sub_quad_integral` and
   `ProbabilityTheory.gaussianMixture_ridge_integral` evaluate the exact one-dimensional and
   multivariate Gaussian Laplace-quadratic mixture integrals over positive-semidefinite quadratic
   forms by spectral diagonalization of the standard Gaussian measure.
2. **Self-normalized ridge mixture e-process and anytime concentration**:
   `ProbabilityTheory.selfNormalizedNoiseSum` and `ProbabilityTheory.selfNormalizedRidgeProcess`
   define the vector noise martingale transform $S_t = \sum_{s=0}^{t-1} \eta_s x_s$ and the
   closed-form Gaussian mixture process built from `ProbabilityTheory.ridgeDesignPrecision`.
   Using conditional expectation kernels and Tonelli's theorem (`lintegral_lintegral_swap`) with
   zero boundedness assumptions on the predictable feature sequence, we prove that
   `selfNormalizedRidgeProcess` is a test supermartingale and hence an e-process, yielding both
   the precision-scaled (`selfNormalizedRidge_confidence_bound`) and unscaled
   (`selfNormalizedRidge_unscaled_confidence_bound`) time-uniform tail bounds.
3. **Ridge regression parameter confidence ellipsoid and linear prediction bound**:
   `ProbabilityTheory.ridgeRadius` and `ProbabilityTheory.ridgeEstimator` define the anytime
   confidence radius and $\ell_2$-regularized least-squares estimator, and
   `ProbabilityTheory.ridgeEstimator_confidence_ellipsoid` establishes joint time-uniform
   ellipsoidal parameter concentration and uniform linear prediction bounds.
4. **Base-case evaluation and sharpness witnesses**:
   exact $t = 0$ evaluation of the ridge estimation error, a nontrivial adaptive Bernoulli
   witness on `Bool` realizing strict supermartingale excursion, and a sharpness witness proving
   that the regularization bias term $\sqrt{\lambda} S_\theta$ in `ridgeRadius` cannot be omitted.

## Main declarations

- `ProbabilityTheory.gaussianReal_exp_linear_sub_quad_integral`,
  `ProbabilityTheory.gaussianMixture_ridge_integral`.
- `ProbabilityTheory.selfNormalizedNoiseSum`, `ProbabilityTheory.selfNormalizedRidgeProcess`.
- `ProbabilityTheory.isTestSupermartingale_selfNormalizedRidgeProcess`,
  `ProbabilityTheory.isEProcess_selfNormalizedRidgeProcess`,
  `ProbabilityTheory.selfNormalizedRidge_confidence_bound`,
  `ProbabilityTheory.selfNormalizedRidge_unscaled_confidence_bound`.
- `ProbabilityTheory.ridgeRadius`, `ProbabilityTheory.ridgeEstimator`,
  `ProbabilityTheory.ridgeEstimator_confidence_ellipsoid`.
- `ProbabilityTheory.ridgeEstimator_sq_norm_zero`,
  `ProbabilityTheory.exists_selfNormalizedRidgeProcess_nontrivial_witness`,
  `ProbabilityTheory.exists_ridgeRadius_bias_term_sharp`.

## Source correspondence

- Reference: Y. Abbasi-Yadkori, D. Pál, and Cs. Szepesvári (2011), *Improved Algorithms for
  Linear Stochastic Bandits*, Adv. Neural Inf. Process. Syst. 24, Theorems 1 and 2; T. Lattimore
  and Cs. Szepesvári (2020), *Bandit Algorithms*, Cambridge University Press, Chapter 20.
-/

public section

open Filter Finset Function Matrix MeasureTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### One-dimensional and multivariate Gaussian Laplace-quadratic identities -/

section GaussianLaplaceQuadratic

/-- **One-dimensional Gaussian Laplace-quadratic identity**: for any linear tilt $b \in \mathbb{R}$
and nonnegative quadratic penalty $\nu \ge 0$,
$\int_{\mathbb{R}} \exp(b x - \frac{\nu}{2} x^2) \, d\mathcal{N}(0, 1)(x) =
(1 + \nu)^{-1/2} \exp(\frac{b^2}{2(1 + \nu)})$. -/
theorem gaussianReal_exp_linear_sub_quad_integral (b : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ x : ℝ, Real.exp (b * x - (ν / 2) * x ^ 2) ∂gaussianReal 0 1 =
      (1 + ν) ^ (-(1 / 2 : ℝ)) * Real.exp (b ^ 2 / (2 * (1 + ν))) := by
  have h1 : 0 < 1 + ν := by linarith
  have hcomplete (x : ℝ) :
      -(x - 0) ^ 2 / 2 + (b * x - (ν / 2) * x ^ 2) =
        -((1 + ν) / 2) * (x - b / (1 + ν)) ^ 2 + b ^ 2 / (2 * (1 + ν)) := by
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul]
  simp_rw [mul_assoc, ← Real.exp_add, hcomplete, Real.exp_add]
  rw [integral_const_mul, integral_mul_const]
  have hshift :
      (∫ x : ℝ, Real.exp (-((1 + ν) / 2) * (x - b / (1 + ν)) ^ 2)) =
        Real.sqrt (Real.pi / ((1 + ν) / 2)) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self
        (fun x : ℝ ↦ Real.exp (-((1 + ν) / 2) * x ^ 2))
        (-(b / (1 + ν)))).trans (integral_gaussian _)
  rw [hshift]
  have hfactor :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 + ν) / 2)) =
        (1 + ν) ^ (-(1 / 2 : ℝ)) := by
    have hdiv : Real.pi / ((1 + ν) / 2) = 2 * Real.pi / (1 + ν) := by field_simp
    rw [hdiv, Real.sqrt_div (by positivity), Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
    have hp : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp
  rw [← mul_assoc, hfactor]

private lemma prod_one_add_eigenvalues_eq_det_div {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef) :
    let hB := (hW.smul (inv_nonneg.mpr hlam.le)).isHermitian
    ∏ j : Fin d, (1 + hB.eigenvalues j) =
      (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + W).det / lam ^ d := by
  intro hB
  have hdet := hB.det_one_sub_smul (-1 : ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq, neg_mul, one_mul, sub_neg_eq_add] at hdet
  rw [← hdet]
  have hmat :
      (1 : Matrix (Fin d) (Fin d) ℝ) - (-1 : ℝ) • (lam⁻¹ • W) =
        lam⁻¹ • (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + W) := by
    rw [neg_one_smul, sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, inv_pow, inv_mul_eq_div]

private lemma sum_eigenvector_sq_div_eq_quad_inv {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef) (S : Fin d → ℝ) :
    let hB := (hW.smul (inv_nonneg.mpr hlam.le)).isHermitian
    let sVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 S
    ∑ j : Fin d,
        ⟪hB.eigenvectorBasis j, (Real.sqrt lam)⁻¹ • sVec⟫ ^ 2 / (1 + hB.eigenvalues j) =
      dotProduct S ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) + W)⁻¹ *ᵥ S) := by
  intro hB sVec
  have hB_psd : (lam⁻¹ • W).PosSemidef := hW.smul (inv_nonneg.mpr hlam.le)
  set V : Matrix (Fin d) (Fin d) ℝ := lam • 1 + W
  have hV_pd : V.PosDef := (Matrix.PosDef.one.smul hlam).add_posSemidef hW
  let e := hB.eigenvectorBasis
  let w : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin d, (⟪e j, sVec⟫ / (lam * (1 + hB.eigenvalues j))) • e j
  have hV_eq : V = lam • (1 + lam⁻¹ • W) := by
    simp [V, smul_add, smul_smul, hlam.ne']
  have h1_lin : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id :=
    Matrix.toLpLin_one 2
  have he_eig : ∀ j : Fin d,
      (lam⁻¹ • W).toEuclideanLin (e j) = hB.eigenvalues j • e j := fun j ↦ by
    simpa [e] using hB.toEuclideanLin_eigenvectorBasis j
  have hVw : V.toEuclideanLin w = sVec := by
    rw [hV_eq, map_smul, map_add, h1_lin]
    simp only [w, map_sum, LinearMap.map_smul, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, he_eig]
    have hterm : ∀ j : Fin d,
        lam • ((⟪e j, sVec⟫ / (lam * (1 + hB.eigenvalues j))) • e j +
            (⟪e j, sVec⟫ / (lam * (1 + hB.eigenvalues j))) • hB.eigenvalues j • e j) =
          ⟪e j, sVec⟫ • e j := by
      intro j
      have h1 : 0 < 1 + hB.eigenvalues j := by linarith [hB_psd.eigenvalues_nonneg j]
      have h1_smul : e j + hB.eigenvalues j • e j = (1 + hB.eigenvalues j) • e j := by
        rw [add_smul, one_smul]
      rw [← smul_add, h1_smul, smul_smul, smul_smul]
      congr 1
      field_simp [h1.ne', hlam.ne']
    simp_rw [hterm]
    exact e.sum_repr' sVec
  have hVw_vec : V *ᵥ w.ofLp = S := by
    have := congrArg WithLp.ofLp hVw
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sVec] using this
  have hw_inv : V⁻¹ *ᵥ S = w.ofLp := by
    rw [← hVw_vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV_pd.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  rw [hw_inv]
  have hdot : dotProduct S w.ofLp = ⟪w, sVec⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, sVec]
  rw [hdot]
  simp only [w, sum_inner, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hlam.le]
  have h1 : 0 < 1 + hB.eigenvalues j := by linarith [hB_psd.eigenvalues_nonneg j]
  calc
    ((Real.sqrt lam)⁻¹ * ⟪e j, sVec⟫) ^ 2 / (1 + hB.eigenvalues j)
        = ((Real.sqrt lam)⁻¹) ^ 2 * ⟪e j, sVec⟫ ^ 2 / (1 + hB.eigenvalues j) := by ring
    _ = lam⁻¹ * ⟪e j, sVec⟫ ^ 2 / (1 + hB.eigenvalues j) := by rw [hsq]
    _ = ⟪e j, sVec⟫ / (lam * (1 + hB.eigenvalues j)) * ⟪e j, sVec⟫ := by
      field_simp

/-- **Multivariate Gaussian Laplace-quadratic ridge identity**: for $\lambda > 0$,
positive-semidefinite $W \in \mathbb{R}^{d \times d}$, and $S \in \mathbb{R}^d$, with
$V = \lambda I + W$,
$$\int_{\mathbb{R}^d} \exp\bigl(u^\top S - \tfrac{1}{2} u^\top W u\bigr) \,
d\mathcal{N}(0, \lambda^{-1} I)(u) =
\left(\frac{\det V}{\lambda^d}\right)^{-1/2} \exp\bigl(\tfrac{1}{2} S^\top V^{-1} S\bigr).$$ -/
theorem gaussianMixture_ridge_integral {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef) (S : Fin d → ℝ) :
    ∫ u : Fin d → ℝ,
      Real.exp (dotProduct u S - (1 / 2 : ℝ) * dotProduct u (W *ᵥ u))
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) =
      ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) + W).det / lam ^ d) ^ (-(1 / 2 : ℝ)) *
        Real.exp ((1 / 2 : ℝ) *
          dotProduct S ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) + W)⁻¹ *ᵥ S)) := by
  let c : ℝ := (Real.sqrt lam)⁻¹
  have hc_sq : c ^ 2 = lam⁻¹ := by simp [c, inv_pow, Real.sq_sqrt hlam.le]
  have h1d_map :
      (gaussianReal 0 1).map (c * ·) = gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · apply NNReal.coe_injective
      change c ^ 2 * 1 = lam⁻¹
      rw [mul_one, hc_sq]
  have hpi_map :
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) =
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun g i ↦ c * g i) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    simp_rw [h1d_map]
  rw [hpi_map, integral_map (Measurable.aemeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by continuity))]
  set B : Matrix (Fin d) (Fin d) ℝ := lam⁻¹ • W
  have hB_psd : B.PosSemidef := hW.smul (inv_nonneg.mpr hlam.le)
  let hB : B.IsHermitian := hB_psd.isHermitian
  let sVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 S
  have hquad_eq : ∀ g : Fin d → ℝ,
      Real.exp (dotProduct (fun i ↦ c * g i) S -
          (1 / 2 : ℝ) * dotProduct (fun i ↦ c * g i) (W *ᵥ fun i ↦ c * g i)) =
        Real.exp (⟪WithLp.toLp 2 g, c • sVec⟫ -
          (1 / 2 : ℝ) * ⟪WithLp.toLp 2 g, B.toEuclideanLin (WithLp.toLp 2 g)⟫) := by
    intro g
    congr 1
    have hcg : (fun i ↦ c * g i) = c • g := rfl
    rw [hcg, smul_dotProduct, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc c c, ← sq, hc_sq]
    have hlin : c * dotProduct g S = ⟪WithLp.toLp 2 g, c • sVec⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, sVec, dotProduct_comm]
    have hq : lam⁻¹ * dotProduct g (W *ᵥ g) =
        ⟪WithLp.toLp 2 g, B.toEuclideanLin (WithLp.toLp 2 g)⟫ := by
      simp [B, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [hlin, hq]
  simp_rw [hquad_eq]
  have hstd :
      (∫ g : Fin d → ℝ,
          Real.exp (⟪WithLp.toLp 2 g, c • sVec⟫ -
            (1 / 2 : ℝ) * ⟪WithLp.toLp 2 g, B.toEuclideanLin (WithLp.toLp 2 g)⟫)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          Real.exp (⟪x, c • sVec⟫ - (1 / 2 : ℝ) * ⟪x, B.toEuclideanLin x⟫)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← map_pi_eq_stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by continuity))]
  rw [hstd, stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by continuity))]
  have hdiag : ∀ z : Fin d → ℝ,
      Real.exp (⟪∑ j, z j • hB.eigenvectorBasis j, c • sVec⟫ -
          (1 / 2 : ℝ) * ⟪∑ j, z j • hB.eigenvectorBasis j,
            B.toEuclideanLin (∑ j, z j • hB.eigenvectorBasis j)⟫) =
        ∏ j : Fin d, Real.exp (⟪hB.eigenvectorBasis j, c • sVec⟫ * z j -
          (hB.eigenvalues j / 2) * z j ^ 2) := by
    intro z
    rw [sum_inner, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    simp only [real_inner_smul_left, RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  simp_rw [hdiag]
  rw [integral_fintype_prod_eq_prod (fun j (y : ℝ) ↦
    Real.exp (⟪hB.eigenvectorBasis j, c • sVec⟫ * y - (hB.eigenvalues j / 2) * y ^ 2))]
  have h1d : ∀ j : Fin d,
      (∫ x : ℝ, Real.exp (⟪hB.eigenvectorBasis j, c • sVec⟫ * x -
          (hB.eigenvalues j / 2) * x ^ 2) ∂gaussianReal 0 1) =
        (1 + hB.eigenvalues j) ^ (-(1 / 2 : ℝ)) *
          Real.exp (⟪hB.eigenvectorBasis j, c • sVec⟫ ^ 2 / (2 * (1 + hB.eigenvalues j))) :=
    fun j ↦ gaussianReal_exp_linear_sub_quad_integral _ (hB_psd.eigenvalues_nonneg j)
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun j _ ↦ by linarith [hB_psd.eigenvalues_nonneg j]),
    ← Real.exp_sum]
  have hexp_sum :
      ∑ j : Fin d, ⟪hB.eigenvectorBasis j, c • sVec⟫ ^ 2 / (2 * (1 + hB.eigenvalues j)) =
        (1 / 2 : ℝ) * ∑ j : Fin d,
          ⟪hB.eigenvectorBasis j, c • sVec⟫ ^ 2 / (1 + hB.eigenvalues j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : 0 < 1 + hB.eigenvalues j := by linarith [hB_psd.eigenvalues_nonneg j]
    field_simp
  rw [hexp_sum, prod_one_add_eigenvalues_eq_det_div hlam hW,
    sum_eigenvector_sq_div_eq_quad_inv hlam hW S]

private lemma integrable_gaussianMixture_ridge {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef) (S : Fin d → ℝ) :
    Integrable
      (fun u : Fin d → ℝ ↦ Real.exp (dotProduct u S - (1 / 2 : ℝ) * dotProduct u (W *ᵥ u)))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) := by
  have hprod :
      Integrable (fun u : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (S i * u i))
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) :=
    Integrable.fintype_prod fun i ↦ integrable_exp_mul_gaussianReal _
  refine hprod.mono' (Continuous.aestronglyMeasurable (by continuity)) (Eventually.of_forall ?_)
  intro u
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ i : Fin d, S i * u i = dotProduct u S := by
    simp [dotProduct, mul_comm]
  rw [hsum]
  have hnn : 0 ≤ dotProduct u (W *ᵥ u) := by simpa using hW.dotProduct_mulVec_nonneg u
  linarith

end GaussianLaplaceQuadratic

/-! ### Self-normalized ridge mixture process and anytime concentration -/

section SelfNormalizedRidge

/-- Cumulative noise-weighted feature sum
$S_t(\omega) = \sum_{s=0}^{t-1} \eta_s(\omega) x_s(\omega)$
for a feature process $x : \mathbb{N} \to \Omega \to \mathbb{R}^d$ and scalar noise process
$\eta : \mathbb{N} \to \Omega \to \mathbb{R}$. -/
@[expose] noncomputable def selfNormalizedNoiseSum {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  ∑ s ∈ Finset.range t, η s ω • (x s ω).ofLp

/-- Unfolding formula for `ProbabilityTheory.selfNormalizedNoiseSum`. -/
lemma selfNormalizedNoiseSum_def {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedNoiseSum x η t ω = ∑ s ∈ Finset.range t, η s ω • (x s ω).ofLp :=
  rfl

/-- At time $t = 0$, `ProbabilityTheory.selfNormalizedNoiseSum` vanishes. -/
@[simp, grind =]
lemma selfNormalizedNoiseSum_zero {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormalizedNoiseSum x η 0 ω = 0 := by
  simp [selfNormalizedNoiseSum_def]

/-- One-step additive update for `ProbabilityTheory.selfNormalizedNoiseSum`. -/
@[simp, grind =]
lemma selfNormalizedNoiseSum_succ {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedNoiseSum x η (t + 1) ω =
      selfNormalizedNoiseSum x η t ω + η t ω • (x t ω).ofLp := by
  simp [selfNormalizedNoiseSum_def, Finset.sum_range_succ]

/-- Closed-form Gaussian method-of-mixtures process associated with
`ProbabilityTheory.ridgeDesignPrecision`:
$$E_t(\omega) = \left(\frac{\det V_t(\omega)}{\lambda^d}\right)^{-1/2}
\exp\left(\frac{1}{2 \sigma^4} S_t(\omega)^\top V_t(\omega)^{-1} S_t(\omega)\right),$$
where $V_t = \lambda I + \sigma^{-2} \sum_{s < t} x_s x_s^\top$. -/
@[expose] noncomputable def selfNormalizedRidgeProcess {Ω : Type*} {d : ℕ} (lam σ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t).det / lam ^ d) ^ (-(1 / 2 : ℝ)) *
    Real.exp ((1 / (2 * σ ^ 4)) *
      dotProduct (selfNormalizedNoiseSum x η t ω)
        ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t)⁻¹ *ᵥ
          selfNormalizedNoiseSum x η t ω))

/-- Unfolding formula for `ProbabilityTheory.selfNormalizedRidgeProcess`. -/
lemma selfNormalizedRidgeProcess_def {Ω : Type*} {d : ℕ} (lam σ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedRidgeProcess lam σ x η t ω =
      ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t).det / lam ^ d) ^ (-(1 / 2 : ℝ)) *
        Real.exp ((1 / (2 * σ ^ 4)) *
          dotProduct (selfNormalizedNoiseSum x η t ω)
            ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t)⁻¹ *ᵥ
              selfNormalizedNoiseSum x η t ω)) :=
  rfl

/-- At time $t = 0$, `ProbabilityTheory.selfNormalizedRidgeProcess` equals $1$ when
$\lambda > 0$. -/
@[simp]
lemma selfNormalizedRidgeProcess_zero {Ω : Type*} {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormalizedRidgeProcess lam σ x η 0 ω = 1 := by
  have hpow : lam ^ d ≠ 0 := pow_ne_zero d hlam.ne'
  simp [selfNormalizedRidgeProcess_def, ridgeDesignPrecision_zero, hpow]

/-- Strict positivity of `ProbabilityTheory.selfNormalizedRidgeProcess` when $\lambda > 0$. -/
theorem selfNormalizedRidgeProcess_pos {Ω : Type*} {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 < selfNormalizedRidgeProcess lam σ x η t ω := by
  rw [selfNormalizedRidgeProcess_def]
  have hdet : 0 < (ridgeDesignPrecision lam σ (fun s ↦ x s ω) t).det :=
    det_ridgeDesignPrecision_pos hlam σ (fun s ↦ x s ω) t
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hdet (pow_pos hlam d)) _) (Real.exp_pos _)

/-- Pointwise nonnegativity of `ProbabilityTheory.selfNormalizedRidgeProcess` when $\lambda > 0$. -/
lemma selfNormalizedRidgeProcess_nonneg {Ω : Type*} {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ selfNormalizedRidgeProcess lam σ x η t ω :=
  (selfNormalizedRidgeProcess_pos hlam σ x η t ω).le

private noncomputable def unitTiltProcess {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ)
    (u : Fin d → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (dotProduct u (selfNormalizedNoiseSum x η t ω) -
    (1 / 2 : ℝ) * ∑ s ∈ Finset.range t, (dotProduct u (x s ω).ofLp) ^ 2)

private lemma unitTiltProcess_pos {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ)
    (u : Fin d → ℝ) (t : ℕ) (ω : Ω) :
    0 < unitTiltProcess x η u t ω :=
  Real.exp_pos _

private lemma unitTiltProcess_succ {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ)
    (u : Fin d → ℝ) (t : ℕ) (ω : Ω) :
    unitTiltProcess x η u (t + 1) ω =
      unitTiltProcess x η u t ω *
        Real.exp (dotProduct u (x t ω).ofLp * η t ω -
          (1 / 2 : ℝ) * (dotProduct u (x t ω).ofLp) ^ 2) := by
  simp only [unitTiltProcess, selfNormalizedNoiseSum_succ, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Finset.sum_range_succ, ← Real.exp_add]
  congr 1
  ring

private lemma ofReal_selfNormalizedRidgeProcess_unit_eq_lintegral {Ω : Type*} {d : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    ENNReal.ofReal (selfNormalizedRidgeProcess lam 1 x η t ω) =
      ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (unitTiltProcess x η u t ω)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) := by
  let W : Matrix (Fin d) (Fin d) ℝ :=
    ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s ω).ofLp (x s ω).ofLp
  have hW : W.PosSemidef := by
    dsimp [W]
    induction t with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (Matrix.vecMulVec (x k ω).ofLp (x k ω).ofLp).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (x k ω).ofLp
      exact ih.add hk
  have hV : lam • (1 : Matrix (Fin d) (Fin d) ℝ) + W =
      ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t := by
    simp [ridgeDesignPrecision_def, W]
  have hquad : ∀ u : Fin d → ℝ,
      dotProduct u (W *ᵥ u) = ∑ s ∈ Finset.range t, (dotProduct u (x s ω).ofLp) ^ 2 := by
    intro u
    simp only [W, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      sq, mul_assoc, mul_left_comm, mul_comm]
  have heq : selfNormalizedRidgeProcess lam 1 x η t ω =
      ∫ u : Fin d → ℝ, unitTiltProcess x η u t ω
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩) := by
    have hint := gaussianMixture_ridge_integral hlam hW (selfNormalizedNoiseSum x η t ω)
    simp_rw [hquad, hV] at hint
    have h14 : (1 : ℝ) / (2 * (1 : ℝ) ^ 4) = 1 / 2 := by norm_num
    rw [selfNormalizedRidgeProcess_def, h14, ← hint]
    simp [unitTiltProcess]
  rw [heq, ofReal_integral_eq_lintegral_ofReal]
  · refine (integrable_gaussianMixture_ridge hlam hW (selfNormalizedNoiseSum x η t ω)).congr ?_
    exact Eventually.of_forall fun u ↦ by simp [unitTiltProcess, hquad]
  · exact Eventually.of_forall fun u ↦ (unitTiltProcess_pos x η u t ω).le

private lemma measurable_dotProduct_ofLp_aux {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable (fun ω ↦ (y ω).ofLp)) (u : Fin d → ℝ) :
    Measurable (fun ω ↦ dotProduct u (y ω).ofLp) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp hy)

private lemma measurable_prod_unitTiltProcess_aux {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η : ℕ → Ω → ℝ} {t : ℕ}
    (hx : ∀ s ∈ Finset.range t, Measurable (fun ω ↦ (x s ω).ofLp))
    (hη : ∀ s ∈ Finset.range t, Measurable (η s)) :
    Measurable (fun p : (Fin d → ℝ) × Ω ↦ ENNReal.ofReal (unitTiltProcess x η p.1 t p.2)) := by
  refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
  refine Measurable.sub ?_ (Measurable.const_mul ?_ _)
  · simp only [selfNormalizedNoiseSum_def, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.measurable_sum (Finset.range t) fun s hs ↦ ?_
    refine Measurable.mul ((hη s hs).comp measurable_snd) ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst).mul
      (((measurable_pi_apply i).comp (hx s hs)).comp measurable_snd)
  · refine Finset.measurable_sum (Finset.range t) fun s hs ↦ ?_
    refine Measurable.pow_const ?_ 2
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst).mul
      (((measurable_pi_apply i).comp (hx s hs)).comp measurable_snd)

private lemma measurable_unitTiltProcess_aux {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η : ℕ → Ω → ℝ} {t : ℕ}
    (hx : ∀ s ∈ Finset.range t, Measurable (fun ω ↦ (x s ω).ofLp))
    (hη : ∀ s ∈ Finset.range t, Measurable (η s)) (u : Fin d → ℝ) :
    Measurable (fun ω ↦ ENNReal.ofReal (unitTiltProcess x η u t ω)) :=
  Measurable.comp (f := fun ω ↦ (u, ω))
    (measurable_prod_unitTiltProcess_aux hx hη)
    ((measurable_const (a := u)).prodMk measurable_id)

private lemma measurable_stepFactor_aux {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {g : Ω₁ → ℝ≥0∞} {α : Ω₁ → ℝ} {η : Ω₂ → ℝ}
    (hg : Measurable g) (hα : Measurable α) (hη : Measurable η) :
    Measurable (fun p : Ω₁ × Ω₂ ↦
      g p.1 * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (α p.1) ^ 2)) *
        ENNReal.ofReal (Real.exp (α p.1 * η p.2))) := by
  refine ((hg.comp measurable_fst).mul ?_).mul ?_
  · exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hα.comp measurable_fst).pow_const 2))).ennreal_ofReal
  · exact (Real.continuous_exp.measurable.comp
      ((hα.comp measurable_fst).mul (hη.comp measurable_snd))).ennreal_ofReal

private lemma stronglyMeasurable_toReal_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    StronglyMeasurable (fun ω ↦ (f ω).toReal) :=
  hf.ennreal_toReal.stronglyMeasurable

private lemma measurable_prod_unitTiltProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k)) (t : ℕ) :
    @Measurable ((Fin d → ℝ) × Ω) ℝ≥0∞
      (MeasurableSpace.prod inferInstance (ℱ t)) inferInstance
      (fun p ↦ ENNReal.ofReal (unitTiltProcess x η p.1 t p.2)) := by
  refine @measurable_prod_unitTiltProcess_aux Ω (ℱ t) d x η t ?_ ?_
  · intro s hs
    have hsm : StronglyMeasurable[ℱ t] (x s) :=
      (hx_meas s).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hs)))
    exact (PiLp.continuous_ofLp 2 _).measurable.comp hsm.measurable
  · intro s hs
    exact ((hη_meas s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).measurable

private lemma setLIntegral_unitTiltProcess_succ_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) 1 P)
    (u : Fin d → ℝ) (k : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    ∫⁻ ω in A, ENNReal.ofReal (unitTiltProcess x η u (k + 1) ω) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (unitTiltProcess x η u k ω) ∂P := by
  have hm : ℱ k ≤ mΩ := ℱ.le k
  have hA_mΩ : MeasurableSet[mΩ] A := hm _ hA
  let α : Ω → ℝ := fun ω ↦ dotProduct u (x k ω).ofLp
  have hα_meas : @Measurable Ω ℝ (ℱ k) _ α := by
    have hx_k : @Measurable Ω (Fin d → ℝ) (ℱ k) _ (fun ω ↦ (x k ω).ofLp) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp (hx_meas k).measurable
    exact @measurable_dotProduct_ofLp_aux Ω (ℱ k) d (x k) hx_k u
  have hMk_meas : @Measurable Ω ℝ≥0∞ (ℱ k) _
      (fun ω ↦ ENNReal.ofReal (unitTiltProcess x η u k ω)) := by
    refine @measurable_unitTiltProcess_aux Ω (ℱ k) d x η k ?_ ?_ u
    · intro s hs
      have hsm : StronglyMeasurable[ℱ k] (x s) :=
        (hx_meas s).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hs)))
      exact (PiLp.continuous_ofLp 2 _).measurable.comp hsm.measurable
    · intro s hs
      exact ((hη_meas s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).measurable
  have hη_mΩ : Measurable[mΩ] (η k) :=
    ((hη_meas k).mono (ℱ.le (k + 1))).measurable
  let g : Ω → ℝ≥0∞ :=
    A.indicator (fun ω ↦ ENNReal.ofReal (unitTiltProcess x η u k ω))
  have hg_meas : @Measurable Ω ℝ≥0∞ (ℱ k) _ g := hMk_meas.indicator hA
  let F : Ω × Ω → ℝ≥0∞ := fun p ↦
    g p.1 * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (α p.1) ^ 2)) *
      ENNReal.ofReal (Real.exp (α p.1 * η k p.2))
  have hF_meas : @Measurable (Ω × Ω) ℝ≥0∞ ((ℱ k).prod mΩ) _ F :=
    @measurable_stepFactor_aux Ω Ω (ℱ k) mΩ g α (η k) hg_meas hα_meas hη_mΩ
  have hdiag_meas : @Measurable Ω (Ω × Ω) mΩ ((ℱ k).prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hPointwise : ∀ ω : Ω,
      A.indicator (fun ω' ↦ ENNReal.ofReal (unitTiltProcess x η u (k + 1) ω')) ω =
        F (Function.diag ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [F, g, Function.diag, Set.indicator_of_mem hω, unitTiltProcess_succ]
      rw [ENNReal.ofReal_mul (unitTiltProcess_pos x η u k ω).le, mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      dsimp [α]
      ring
    · simp [F, g, Function.diag, Set.indicator_of_notMem hω]
  rw [← lintegral_indicator hA_mΩ, ← lintegral_indicator hA_mΩ]
  simp_rw [hPointwise]
  have hmap :
      (∫⁻ ω, F (Function.diag ω) ∂P) =
        ∫⁻ p, F p ∂(@Measure.map Ω (Ω × Ω) mΩ ((ℱ k).prod mΩ) Function.diag P) := by
    symm
    exact @lintegral_map Ω (Ω × Ω) mΩ ((ℱ k).prod mΩ) P F Function.diag hF_meas hdiag_meas
  rw [hmap, ← compProd_trim_condExpKernel hm]
  have hcomp :
      (∫⁻ p, F p ∂(P.trim hm ⊗ₘ condExpKernel P (ℱ k))) =
        ∫⁻ ω₁, (∫⁻ ω₂, F (ω₁, ω₂) ∂condExpKernel P (ℱ k) ω₁) ∂P.trim hm :=
    @Measure.lintegral_compProd Ω Ω (ℱ k) mΩ (P.trim hm) (condExpKernel (mΩ := mΩ) P (ℱ k)) _ _
      F hF_meas
  rw [hcomp]
  have hsub := hη_subG k
  have hae_int := Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul hsub
  have hae_mgf := hsub.mgf_le
  have hle_ae :
      ∀ᵐ ω₁ ∂P.trim hm,
        (∫⁻ ω₂, F (ω₁, ω₂) ∂condExpKernel P (ℱ k) ω₁) ≤ g ω₁ := by
    filter_upwards [hae_int, hae_mgf] with ω₁ hint hmgf
    dsimp [F]
    have hmeas_exp :
        Measurable (fun ω₂ ↦ ENNReal.ofReal (Real.exp (α ω₁ * η k ω₂))) :=
      (Real.continuous_exp.measurable.comp (hη_mΩ.const_mul (α ω₁))).ennreal_ofReal
    rw [lintegral_const_mul _ hmeas_exp]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint (α ω₁))
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    have hmgf_α : ∫ y, Real.exp (α ω₁ * η k y) ∂condExpKernel P (ℱ k) ω₁ ≤
        Real.exp ((α ω₁) ^ 2 / 2) := by
      simpa [mgf] using hmgf (α ω₁)
    calc
      g ω₁ * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (α ω₁) ^ 2)) *
          ENNReal.ofReal (∫ y, Real.exp (α ω₁ * η k y) ∂condExpKernel P (ℱ k) ω₁)
          ≤ g ω₁ * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (α ω₁) ^ 2)) *
              ENNReal.ofReal (Real.exp ((α ω₁) ^ 2 / 2)) := by
        gcongr
      _ = g ω₁ * ENNReal.ofReal
            (Real.exp (-(1 / 2 : ℝ) * (α ω₁) ^ 2) * Real.exp ((α ω₁) ^ 2 / 2)) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ = g ω₁ := by
        rw [← Real.exp_add]
        have hz : -(1 / 2 : ℝ) * (α ω₁) ^ 2 + (α ω₁) ^ 2 / 2 = 0 := by ring
        rw [hz]
        simp
  calc
    (∫⁻ ω₁, (∫⁻ ω₂, F (ω₁, ω₂) ∂condExpKernel P (ℱ k) ω₁) ∂P.trim hm)
        ≤ ∫⁻ ω₁, g ω₁ ∂P.trim hm := lintegral_mono_ae hle_ae
    _ = ∫⁻ ω₁, g ω₁ ∂P := lintegral_trim hm hg_meas

private lemma isTestSupermartingale_selfNormalizedRidgeProcess_unit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) 1 P) :
    IsTestSupermartingale (selfNormalizedRidgeProcess lam 1 x η) ℱ P := by
  let Q : Measure (Fin d → ℝ) :=
    Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩
  have : IsProbabilityMeasure Q :=
    @Measure.pi.instIsProbabilityMeasure (Fin d) (fun _ ↦ ℝ) _ _ _
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 _)
  set E := selfNormalizedRidgeProcess lam 1 x η
  have hE_ofReal : ∀ t ω,
      ENNReal.ofReal (E t ω) = ∫⁻ u, ENNReal.ofReal (unitTiltProcess x η u t ω) ∂Q :=
    ofReal_selfNormalizedRidgeProcess_unit_eq_lintegral hlam x η
  have hE_adp : StronglyAdapted ℱ E := by
    intro t
    have hprod := measurable_prod_unitTiltProcess hx_meas hη_meas t
    have hlint : @Measurable Ω ℝ≥0∞ (ℱ t) _
        (fun ω ↦ ∫⁻ u, ENNReal.ofReal (unitTiltProcess x η u t ω) ∂Q) :=
      @Measurable.lintegral_prod_left' (Fin d → ℝ) Ω _ (ℱ t) Q inferInstance _ hprod
    have hE_eq : E t =
        fun ω ↦ (∫⁻ u, ENNReal.ofReal (unitTiltProcess x η u t ω) ∂Q).toReal := by
      ext ω
      rw [← hE_ofReal t ω, ENNReal.toReal_ofReal (selfNormalizedRidgeProcess_nonneg hlam 1 x η t ω)]
    rw [hE_eq]
    exact @stronglyMeasurable_toReal_of_measurable Ω (ℱ t) _ hlint
  have hset_lintegral : ∀ k : ℕ, ∀ A : Set Ω, MeasurableSet[ℱ k] A →
      ∫⁻ ω in A, ENNReal.ofReal (E (k + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (E k ω) ∂P := by
    intro k A hA
    have hm_prod : ∀ t : ℕ,
        Measurable (fun p : Ω × (Fin d → ℝ) ↦
          ENNReal.ofReal (unitTiltProcess x η p.2 t p.1)) := by
      intro t
      have ht := (measurable_prod_unitTiltProcess hx_meas hη_meas t).mono
        (MeasurableSpace.prod_mono le_rfl (ℱ.le t)) le_rfl
      exact Measurable.comp (f := Prod.swap) ht measurable_swap
    have hswap : ∀ t : ℕ,
        (∫⁻ ω in A, ∫⁻ u, ENNReal.ofReal (unitTiltProcess x η u t ω) ∂Q ∂P) =
          ∫⁻ u, ∫⁻ ω in A, ENNReal.ofReal (unitTiltProcess x η u t ω) ∂P ∂Q :=
      fun t ↦ lintegral_lintegral_swap (hm_prod t).aemeasurable
    simp_rw [hE_ofReal]
    rw [hswap (k + 1), hswap k]
    exact lintegral_mono fun u ↦
      setLIntegral_unitTiltProcess_succ_le hx_meas hη_meas hη_subG u k hA
  have hlintegral_le_one : ∀ t : ℕ, ∫⁻ ω, ENNReal.ofReal (E t ω) ∂P ≤ 1 := by
    intro t
    induction t with
    | zero =>
      simp [E, selfNormalizedRidgeProcess_zero hlam]
    | succ k ih =>
      have hk := hset_lintegral k Set.univ (@MeasurableSet.univ Ω (ℱ k))
      simp only [Measure.restrict_univ] at hk
      exact hk.trans ih
  have hE_int : ∀ t : ℕ, Integrable (E t) P := by
    intro t
    refine ⟨((hE_adp t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (selfNormalizedRidgeProcess_nonneg hlam 1 x η t))]
    exact lt_of_le_of_lt (hlintegral_le_one t) ENNReal.one_lt_top
  have hsuper : Supermartingale E ℱ P := by
    refine supermartingale_of_setIntegral_succ_le hE_adp hE_int fun k A hA ↦ ?_
    have hk := hset_lintegral k A hA
    rw [← ofReal_integral_eq_lintegral_ofReal (hE_int (k + 1)).integrableOn
      (Eventually.of_forall (selfNormalizedRidgeProcess_nonneg hlam 1 x η (k + 1))),
      ← ofReal_integral_eq_lintegral_ofReal (hE_int k).integrableOn
      (Eventually.of_forall (selfNormalizedRidgeProcess_nonneg hlam 1 x η k))] at hk
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le k _ hA)
      fun ω _ ↦ selfNormalizedRidgeProcess_nonneg hlam 1 x η k ω)).mp hk
  rw [isTestSupermartingale_iff]
  refine ⟨hsuper, fun n ↦ Eventually.of_forall (selfNormalizedRidgeProcess_nonneg hlam 1 x η n), ?_⟩
  simp [E, selfNormalizedRidgeProcess_zero hlam]

/-- **Method-of-mixtures ridge supermartingale theorem** (Abbasi-Yadkori, Pál, and Szepesvári
2011, Lemma 9 / Theorem 1): if $(x_k)$ is predictable ($\mathcal{F}_k$-measurable) and $(\eta_k)$
is $\mathcal{F}_{k+1}$-measurable and conditionally $\sigma^2$-sub-Gaussian given $\mathcal{F}_k$,
then `ProbabilityTheory.selfNormalizedRidgeProcess` is a test supermartingale. -/
theorem isTestSupermartingale_selfNormalizedRidgeProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    IsTestSupermartingale (selfNormalizedRidgeProcess lam σ x η) ℱ P := by
  let x' : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ σ⁻¹ • x k ω
  let η' : ℕ → Ω → ℝ := fun k ω ↦ σ⁻¹ * η k ω
  have hx'_meas : ∀ k, StronglyMeasurable[ℱ k] (x' k) :=
    fun k ↦ (hx_meas k).const_smul σ⁻¹
  have hη'_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η' k) :=
    fun k ↦ (hη_meas k).const_mul σ⁻¹
  have hη'_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η' k) 1 P := by
    intro k
    have hparam : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg σ⁻¹) * ⟨σ ^ 2, sq_nonneg σ⟩ = 1 := by
      apply NNReal.coe_injective
      change σ⁻¹ ^ 2 * σ ^ 2 = 1
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
    exact hparam ▸ Kernel.HasSubgaussianMGF.const_mul (hη_subG k) σ⁻¹
  have hunit :=
    isTestSupermartingale_selfNormalizedRidgeProcess_unit hlam hx'_meas hη'_meas hη'_subG
  have heq : selfNormalizedRidgeProcess lam 1 x' η' = selfNormalizedRidgeProcess lam σ x η := by
    ext t ω
    have hV : ridgeDesignPrecision lam 1 (fun s ↦ x' s ω) t =
        ridgeDesignPrecision lam σ (fun s ↦ x s ω) t := by
      simp only [ridgeDesignPrecision_def, x', inv_one, one_pow, one_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [WithLp.ofLp_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, sq]
    have hS : selfNormalizedNoiseSum x' η' t ω =
        (σ⁻¹ ^ 2) • selfNormalizedNoiseSum x η t ω := by
      simp only [selfNormalizedNoiseSum_def, x', η', Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [WithLp.ofLp_smul, smul_smul, smul_smul]
      congr 1
      ring
    rw [selfNormalizedRidgeProcess_def, selfNormalizedRidgeProcess_def, hV, hS]
    congr 2
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  rwa [← heq]

/-- Under the hypotheses of `isTestSupermartingale_selfNormalizedRidgeProcess`,
`ProbabilityTheory.selfNormalizedRidgeProcess` is an e-process. -/
theorem isEProcess_selfNormalizedRidgeProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    IsEProcess (selfNormalizedRidgeProcess lam σ x η) ℱ P :=
  (isTestSupermartingale_selfNormalizedRidgeProcess hlam hσ hx_meas hη_meas hη_subG).isEProcess

/-- **Self-normalized vector martingale anytime bound** (precision-scaled form): for $\lambda > 0$,
$\sigma > 0$, and $\delta > 0$, with probability at least $1 - \delta$,
$S_t^\top V_t^{-1} S_t \le \sigma^4 (2 \log(1 / \delta) + \log(\det(V_t) / \lambda^d))$
simultaneously for all $t \in \mathbb{N}$, where
$V_t = \lambda I + \sigma^{-2} \sum_{s < t} x_s x_s^\top$. -/
theorem selfNormalizedRidge_confidence_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {lam σ δ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hδ : 0 < δ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      dotProduct (selfNormalizedNoiseSum x η t ω)
        ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t)⁻¹ *ᵥ
          selfNormalizedNoiseSum x η t ω) ≤
        σ ^ 4 * (2 * Real.log (1 / δ) +
          Real.log ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t).det / lam ^ d))} := by
  have hE := isEProcess_selfNormalizedRidgeProcess hlam hσ hx_meas hη_meas hη_subG
  have htail := hE.measureReal_exists_one_div_le hδ
  set B : Set Ω := {ω | ∃ t : ℕ, 1 / δ ≤ selfNormalizedRidgeProcess lam σ x η t ω}
  have hB_meas : MeasurableSet B := by
    have hB_eq : B = ⋃ t : ℕ, {ω | 1 / δ ≤ selfNormalizedRidgeProcess lam σ x η t ω} := by
      ext ω; simp [B]
    rw [hB_eq]
    exact MeasurableSet.iUnion fun t ↦
      measurableSet_Ici.preimage (((hE.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hsub : Bᶜ ⊆ {ω | ∀ t : ℕ,
      dotProduct (selfNormalizedNoiseSum x η t ω)
        ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t)⁻¹ *ᵥ
          selfNormalizedNoiseSum x η t ω) ≤
        σ ^ 4 * (2 * Real.log (1 / δ) +
          Real.log ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t).det / lam ^ d))} := by
    intro ω hω t
    by_contra! hgt
    apply hω
    refine ⟨t, ?_⟩
    set r := (ridgeDesignPrecision lam σ (fun s ↦ x s ω) t).det / lam ^ d
    have hr_pos : 0 < r :=
      div_pos (det_ridgeDesignPrecision_pos hlam σ (fun s ↦ x s ω) t) (pow_pos hlam d)
    set q := dotProduct (selfNormalizedNoiseSum x η t ω)
      ((ridgeDesignPrecision lam σ (fun s ↦ x s ω) t)⁻¹ *ᵥ selfNormalizedNoiseSum x η t ω)
    have hlog_lt : Real.log (1 / δ) < (1 / (2 * σ ^ 4)) * q - (1 / 2 : ℝ) * Real.log r := by
      have hdiv : 2 * Real.log (1 / δ) + Real.log r < q / σ ^ 4 :=
        (lt_div_iff₀' (by positivity)).mpr hgt
      have hhalf : Real.log (1 / δ) < (1 / 2 : ℝ) * (q / σ ^ 4) - (1 / 2 : ℝ) * Real.log r := by
        linarith
      refine hhalf.trans_eq ?_
      ring
    have hexp_le : 1 / δ ≤ Real.exp ((1 / (2 * σ ^ 4)) * q - (1 / 2 : ℝ) * Real.log r) := by
      rw [← Real.exp_log (one_div_pos.mpr hδ)]
      exact (Real.exp_lt_exp.mpr hlog_lt).le
    refine hexp_le.trans_eq ?_
    rw [selfNormalizedRidgeProcess_def, sub_eq_neg_add, Real.exp_add, ← neg_mul,
      mul_comm (-(1 / 2 : ℝ))]
    have hrpow : Real.exp (Real.log r * -(1 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_def_of_pos hr_pos]
    rw [hrpow]
  calc
    1 - δ ≤ 1 - P.real B := by linarith [htail]
    _ = P.real Bᶜ := (probReal_compl_eq_one_sub hB_meas).symm
    _ ≤ P.real _ := measureReal_mono hsub

/-- **Self-normalized vector martingale anytime bound** (Abbasi-Yadkori, Pál, and Szepesvári
2011, Theorem 1, unscaled design form): with $\bar{V}_t = \lambda I + \sum_{s < t} x_s x_s^\top$,
for $\lambda > 0$, $\sigma > 0$, and $\delta > 0$, with probability at least $1 - \delta$,
$S_t^\top \bar{V}_t^{-1} S_t \le \sigma^2 (2 \log(1 / \delta) + \log(\det(\bar{V}_t) / \lambda^d))$
simultaneously for all $t \in \mathbb{N}$. -/
theorem selfNormalizedRidge_unscaled_confidence_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {lam σ δ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hδ : 0 < δ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      dotProduct (selfNormalizedNoiseSum x η t ω)
        ((ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t)⁻¹ *ᵥ
          selfNormalizedNoiseSum x η t ω) ≤
        σ ^ 2 * (2 * Real.log (1 / δ) +
          Real.log ((ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t).det / lam ^ d))} := by
  let η' : ℕ → Ω → ℝ := fun k ω ↦ σ⁻¹ * η k ω
  have hη'_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η' k) :=
    fun k ↦ (hη_meas k).const_mul σ⁻¹
  have hη'_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η' k) ⟨1 ^ 2, sq_nonneg 1⟩ P := by
    intro k
    have hparam : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg σ⁻¹) * ⟨σ ^ 2, sq_nonneg σ⟩ =
        ⟨1 ^ 2, sq_nonneg 1⟩ := by
      apply NNReal.coe_injective
      change σ⁻¹ ^ 2 * σ ^ 2 = 1 ^ 2
      rw [one_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
    exact hparam ▸ Kernel.HasSubgaussianMGF.const_mul (hη_subG k) σ⁻¹
  have h1 := selfNormalizedRidge_confidence_bound hlam one_pos hδ hx_meas hη'_meas hη'_subG
  refine h1.trans (measureReal_mono ?_)
  intro ω hω t
  have hS : selfNormalizedNoiseSum x η' t ω = σ⁻¹ • selfNormalizedNoiseSum x η t ω := by
    simp [selfNormalizedNoiseSum_def, η', Finset.smul_sum, smul_smul]
  have ht := hω t
  rw [hS, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    one_pow, one_mul] at ht
  have hmul := mul_le_mul_of_nonneg_left ht (sq_nonneg σ)
  calc
    dotProduct (selfNormalizedNoiseSum x η t ω)
        ((ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t)⁻¹ *ᵥ selfNormalizedNoiseSum x η t ω)
        = σ ^ 2 * (σ⁻¹ * (σ⁻¹ * dotProduct (selfNormalizedNoiseSum x η t ω)
            ((ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t)⁻¹ *ᵥ
              selfNormalizedNoiseSum x η t ω))) := by
      field_simp
    _ ≤ σ ^ 2 * (2 * Real.log (1 / δ) +
          Real.log ((ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t).det / lam ^ d)) := hmul

end SelfNormalizedRidge

/-! ### Ridge regression parameter confidence ellipsoid and linear prediction bound -/

section RidgeConfidenceEllipsoid

/-- Anytime ridge confidence radius
$\beta_t(\delta) = \sqrt{\lambda} S_\theta + \sqrt{2 \log(1/\delta) + \log(\det(V_t) / \lambda^d)}$
for unit-scale noise ($\sigma = 1$). -/
@[expose] noncomputable def ridgeRadius {d : ℕ} (lam Sθ δ : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  Real.sqrt lam * Sθ +
    Real.sqrt (2 * Real.log (1 / δ) + Real.log ((ridgeDesignPrecision lam 1 xs t).det / lam ^ d))

/-- Unfolding formula for `ProbabilityTheory.ridgeRadius`. -/
lemma ridgeRadius_def {d : ℕ} (lam Sθ δ : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ridgeRadius lam Sθ δ xs t =
      Real.sqrt lam * Sθ +
        Real.sqrt (2 * Real.log (1 / δ) +
          Real.log ((ridgeDesignPrecision lam 1 xs t).det / lam ^ d)) :=
  rfl

/-- At $t = 0$, `ProbabilityTheory.ridgeRadius` evaluates to
$\sqrt{\lambda} S_\theta + \sqrt{2 \log(1 / \delta)}$ when $\lambda > 0$. -/
@[simp]
lemma ridgeRadius_zero {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (Sθ δ : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) :
    ridgeRadius lam Sθ δ xs 0 = Real.sqrt lam * Sθ + Real.sqrt (2 * Real.log (1 / δ)) := by
  have hpow : lam ^ d ≠ 0 := pow_ne_zero d hlam.ne'
  simp [ridgeRadius_def, ridgeDesignPrecision_zero, hpow]

/-- Nonnegativity of `ProbabilityTheory.ridgeRadius` when $S_\theta \ge 0$. -/
theorem ridgeRadius_nonneg {d : ℕ} (lam : ℝ) {Sθ : ℝ} (hSθ : 0 ≤ Sθ) (δ : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ ridgeRadius lam Sθ δ xs t := by
  rw [ridgeRadius_def]
  exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hSθ) (Real.sqrt_nonneg _)

/-- $\ell_2$-regularized ridge regression estimator
$\hat{\theta}_t(\omega) = V_t(\omega)^{-1} \sum_{s=0}^{t-1} Y_s(\omega) x_s(\omega)$
at unit observation noise scale ($\sigma = 1$). -/
@[expose] noncomputable def ridgeEstimator {Ω : Type*} {d : ℕ} (lam : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  (ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t)⁻¹ *ᵥ
    ∑ s ∈ Finset.range t, Y s ω • (x s ω).ofLp

/-- Unfolding formula for `ProbabilityTheory.ridgeEstimator`. -/
lemma ridgeEstimator_def {Ω : Type*} {d : ℕ} (lam : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ridgeEstimator lam x Y t ω =
      (ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t)⁻¹ *ᵥ
        ∑ s ∈ Finset.range t, Y s ω • (x s ω).ofLp :=
  rfl

/-- At $t = 0$, `ProbabilityTheory.ridgeEstimator` equals $0$. -/
@[simp, grind =]
lemma ridgeEstimator_zero {Ω : Type*} {d : ℕ} (lam : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    ridgeEstimator lam x Y 0 ω = 0 := by
  simp [ridgeEstimator_def]

private lemma dotProduct_mulVec_cauchy_schwarz {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (a b : Fin d → ℝ) :
    |dotProduct a (M *ᵥ b)| ≤
      Real.sqrt (dotProduct a (M *ᵥ a)) * Real.sqrt (dotProduct b (M *ᵥ b)) := by
  have hsymm : M.IsSymm := hM.isHermitian
  have hquad : ∀ r : ℝ,
      0 ≤ dotProduct a (M *ᵥ a) + 2 * dotProduct a (M *ᵥ b) * r +
        dotProduct b (M *ᵥ b) * r ^ 2 := by
    intro r
    have hnn : 0 ≤ dotProduct (a + r • b) (M *ᵥ (a + r • b)) := by
      simpa using hM.dotProduct_mulVec_nonneg (a + r • b)
    have hba : dotProduct b (M *ᵥ a) = dotProduct a (M *ᵥ b) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm.eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hba] at hnn
    linarith
  set A := dotProduct a (M *ᵥ a)
  set B := dotProduct a (M *ᵥ b)
  set C := dotProduct b (M *ᵥ b)
  have hA : 0 ≤ A := hM.dotProduct_mulVec_nonneg a
  have hC : 0 ≤ C := hM.dotProduct_mulVec_nonneg b
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · by_cases hB0 : B = 0
      · simp [hB0, ← hC0]
      · exfalso
        have hq := hquad (-(A + 1) / (2 * B))
        rw [← hC0, zero_mul, add_zero] at hq
        have hcalc : A + 2 * B * (-(A + 1) / (2 * B)) = -1 := by
          field_simp
          ring
        linarith
    · have hq := hquad (-B / C)
      have hmul := mul_le_mul_of_nonneg_right hq hCpos.le
      have hcalc : (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) * C = A * C - B ^ 2 := by
        field_simp
        ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt hsq

private lemma dotProduct_inv_ridgeDesignPrecision_le {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (z : Fin d → ℝ) :
    dotProduct z ((ridgeDesignPrecision lam 1 xs t)⁻¹ *ᵥ z) ≤ lam⁻¹ * dotProduct z z := by
  set V := ridgeDesignPrecision lam 1 xs t
  set W : Matrix (Fin d) (Fin d) ℝ :=
    ∑ s ∈ Finset.range t, Matrix.vecMulVec (xs s).ofLp (xs s).ofLp
  have hW : W.PosSemidef := by
    dsimp [W]
    induction t with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (Matrix.vecMulVec (xs k).ofLp (xs k).ofLp).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (xs k).ofLp
      exact ih.add hk
  have hV_pd : V.PosDef := ridgeDesignPrecision_posDef hlam 1 xs t
  set w := V⁻¹ *ᵥ z
  set u := W *ᵥ w
  have hz : z = lam • w + u := by
    have hVw : V *ᵥ w = z := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_pd.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    have hV_eq : V = lam • 1 + W := by simp [V, ridgeDesignPrecision_def, W]
    rw [← hVw, hV_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hwu : 0 ≤ dotProduct w u := hW.dotProduct_mulVec_nonneg w
  have huu : 0 ≤ dotProduct u u := dotProduct_self_star_nonneg u
  have hdiff : 0 ≤ dotProduct z z - lam * dotProduct z w := by
    rw [hz]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm u w]
    nlinarith
  have hzw : dotProduct z (V⁻¹ *ᵥ z) = dotProduct z w := rfl
  rw [hzw, le_inv_mul_iff₀' hlam]
  linarith

/-- **Ridge regression confidence ellipsoid and uniform linear prediction bound**
(Abbasi-Yadkori, Pál, and Szepesvári 2011, Theorem 2): if $Y_s = \langle x_s, \theta_\star \rangle
+ \eta_s$ with $\|\theta_\star\|_2 \le S_\theta$, predictable $(x_k)$, and conditionally
$1$-sub-Gaussian noise $(\eta_k)$, then for $\lambda > 0$ and $\delta > 0$, with
probability at least $1 - \delta$, simultaneously for all $t \in \mathbb{N}$:
1. $\|\hat{\theta}_t - \theta_\star\|_{V_t}^2 \le \beta_t(\delta)^2$, and
2. $|\langle \hat{\theta}_t - \theta_\star, v \rangle| \le \beta_t(\delta) \sqrt{v^\top V_t^{-1} v}$
   for every $v \in \mathbb{R}^d$. -/
theorem ridgeEstimator_confidence_ellipsoid
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {lam Sθ δ : ℝ} (hlam : 0 < lam) (hSθ : 0 ≤ Sθ) (hδ0 : 0 < δ)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθ : ‖θStar‖ ≤ Sθ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    {η Y : ℕ → Ω → ℝ} (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) 1 P)
    (hY : ∀ s ω, Y s ω = ⟪x s ω, θStar⟫ + η s ω) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      dotProduct (ridgeEstimator lam x Y t ω - θStar.ofLp)
        (ridgeDesignPrecision lam 1 (fun s ↦ x s ω) t *ᵥ
          (ridgeEstimator lam x Y t ω - θStar.ofLp)) ≤
        (ridgeRadius lam Sθ δ (fun s ↦ x s ω) t) ^ 2 ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        |dotProduct (ridgeEstimator lam x Y t ω - θStar.ofLp) v.ofLp| ≤
          ridgeRadius lam Sθ δ (fun s ↦ x s ω) t *
            Real.sqrt (ellipticalVariance lam 1 (fun s ↦ x s ω) t v)} := by
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := by
    apply NNReal.coe_injective
    change (1 : ℝ) = 1 ^ 2
    norm_num
  have hη_subG' : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) ⟨1 ^ 2, sq_nonneg 1⟩ P :=
    fun k ↦ h1 ▸ hη_subG k
  have hnoise := selfNormalizedRidge_confidence_bound hlam one_pos hδ0 hx_meas hη_meas hη_subG'
  refine hnoise.trans (measureReal_mono ?_)
  intro ω hω t
  set xs : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ x s ω
  set V := ridgeDesignPrecision lam 1 xs t
  set S_t := selfNormalizedNoiseSum x η t ω
  set Δ := ridgeEstimator lam x Y t ω - θStar.ofLp
  have hV_pd : V.PosDef := ridgeDesignPrecision_posDef hlam 1 xs t
  have hV_inv_psd : V⁻¹.PosSemidef := hV_pd.inv.posSemidef
  have hdecomp : V *ᵥ Δ = S_t - lam • θStar.ofLp := by
    have hsumY :
        ∑ s ∈ Finset.range t, Y s ω • (xs s).ofLp =
          (V - lam • 1) *ᵥ θStar.ofLp + S_t := by
      simp only [hY, add_smul, Finset.sum_add_distrib, S_t, selfNormalizedNoiseSum_def, xs]
      congr 1
      have hV_sub : V - lam • 1 =
          ∑ s ∈ Finset.range t, Matrix.vecMulVec (xs s).ofLp (xs s).ofLp := by
        simp [V, ridgeDesignPrecision_def]
      rw [hV_sub, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ext i
      simp [xs, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    dsimp [Δ]
    rw [Matrix.mulVec_sub, ridgeEstimator_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv V hV_pd.det_pos.ne'.isUnit, Matrix.one_mulVec, hsumY,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have hΔ_inv : Δ = V⁻¹ *ᵥ (V *ᵥ Δ) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV_pd.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hquad_Δ : dotProduct Δ (V *ᵥ Δ) =
      dotProduct (S_t - lam • θStar.ofLp) (V⁻¹ *ᵥ (S_t - lam • θStar.ofLp)) := by
    nth_rw 1 [hΔ_inv]
    rw [hdecomp, dotProduct_comm]
  have hcs := dotProduct_mulVec_cauchy_schwarz hV_inv_psd S_t (-(lam • θStar.ofLp))
  have hsymm_inv : V⁻¹.IsSymm := hV_inv_psd.isHermitian
  have htri :
      dotProduct (S_t - lam • θStar.ofLp) (V⁻¹ *ᵥ (S_t - lam • θStar.ofLp)) ≤
        (Real.sqrt (dotProduct S_t (V⁻¹ *ᵥ S_t)) +
          Real.sqrt (dotProduct (-(lam • θStar.ofLp)) (V⁻¹ *ᵥ (-(lam • θStar.ofLp))))) ^ 2 := by
    have hexp :
        dotProduct (S_t - lam • θStar.ofLp) (V⁻¹ *ᵥ (S_t - lam • θStar.ofLp)) =
          dotProduct S_t (V⁻¹ *ᵥ S_t) +
            2 * dotProduct S_t (V⁻¹ *ᵥ (-(lam • θStar.ofLp))) +
            dotProduct (-(lam • θStar.ofLp)) (V⁻¹ *ᵥ (-(lam • θStar.ofLp))) := by
      have hba : dotProduct (-(lam • θStar.ofLp)) (V⁻¹ *ᵥ S_t) =
          dotProduct S_t (V⁻¹ *ᵥ (-(lam • θStar.ofLp))) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm_inv.eq]
      rw [sub_eq_add_neg, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hba]
      ring
    have hS_nn : 0 ≤ dotProduct S_t (V⁻¹ *ᵥ S_t) := by
      simpa using hV_inv_psd.dotProduct_mulVec_nonneg S_t
    have hB_nn : 0 ≤ dotProduct (-(lam • θStar.ofLp)) (V⁻¹ *ᵥ (-(lam • θStar.ofLp))) := by
      simpa using hV_inv_psd.dotProduct_mulVec_nonneg (-(lam • θStar.ofLp))
    rw [hexp, add_sq, Real.sq_sqrt hS_nn, Real.sq_sqrt hB_nn]
    linarith [le_abs_self (dotProduct S_t (V⁻¹ *ᵥ (-(lam • θStar.ofLp)))), hcs]
  have hbias_sq :
      dotProduct (-(lam • θStar.ofLp)) (V⁻¹ *ᵥ (-(lam • θStar.ofLp))) ≤
        (Real.sqrt lam * Sθ) ^ 2 := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hinv_le := dotProduct_inv_ridgeDesignPrecision_le hlam xs t θStar.ofLp
    have hnorm_sq : dotProduct θStar.ofLp θStar.ofLp = ‖θStar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [dotProduct, Real.norm_eq_abs, sq]
    calc
      lam * (lam * dotProduct θStar.ofLp (V⁻¹ *ᵥ θStar.ofLp))
          ≤ lam * (lam * (lam⁻¹ * dotProduct θStar.ofLp θStar.ofLp)) := by
        gcongr
      _ = lam * ‖θStar‖ ^ 2 := by
        rw [hnorm_sq]
        field_simp
      _ ≤ lam * Sθ ^ 2 := by
        gcongr
      _ = (Real.sqrt lam * Sθ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlam.le]
  have hbias :
      Real.sqrt (dotProduct (-(lam • θStar.ofLp)) (V⁻¹ *ᵥ (-(lam • θStar.ofLp)))) ≤
        Real.sqrt lam * Sθ := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hSθ)]
    exact Real.sqrt_le_sqrt hbias_sq
  have hnoise_t :
      Real.sqrt (dotProduct S_t (V⁻¹ *ᵥ S_t)) ≤
        Real.sqrt (2 * Real.log (1 / δ) + Real.log (V.det / lam ^ d)) := by
    have ht := hω t
    simp only [one_pow, one_mul] at ht
    exact Real.sqrt_le_sqrt ht
  have hellipsoid : dotProduct Δ (V *ᵥ Δ) ≤ (ridgeRadius lam Sθ δ xs t) ^ 2 := by
    rw [hquad_Δ]
    refine htri.trans ?_
    rw [ridgeRadius_def, add_comm (Real.sqrt lam * Sθ)]
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_le_add hnoise_t hbias) 2
  refine ⟨hellipsoid, fun v ↦ ?_⟩
  have hlin_eq : dotProduct Δ v.ofLp = dotProduct v.ofLp (V⁻¹ *ᵥ (V *ᵥ Δ)) := by
    rw [← hΔ_inv, dotProduct_comm]
  rw [hlin_eq]
  have hcs_v := dotProduct_mulVec_cauchy_schwarz hV_inv_psd v.ofLp (V *ᵥ Δ)
  have hv_eq : dotProduct (V *ᵥ Δ) (V⁻¹ *ᵥ (V *ᵥ Δ)) = dotProduct Δ (V *ᵥ Δ) := by
    rw [← hΔ_inv, dotProduct_comm]
  rw [hv_eq] at hcs_v
  have hrad_nn : 0 ≤ ridgeRadius lam Sθ δ xs t := ridgeRadius_nonneg lam hSθ δ xs t
  have hsqrt_Δ : Real.sqrt (dotProduct Δ (V *ᵥ Δ)) ≤ ridgeRadius lam Sθ δ xs t := by
    rw [← Real.sqrt_sq hrad_nn]
    exact Real.sqrt_le_sqrt hellipsoid
  calc
    |dotProduct v.ofLp (V⁻¹ *ᵥ (V *ᵥ Δ))|
        ≤ Real.sqrt (dotProduct v.ofLp (V⁻¹ *ᵥ v.ofLp)) *
            Real.sqrt (dotProduct Δ (V *ᵥ Δ)) := hcs_v
    _ ≤ Real.sqrt (ellipticalVariance lam 1 xs t v) * ridgeRadius lam Sθ δ xs t :=
      mul_le_mul_of_nonneg_left hsqrt_Δ (Real.sqrt_nonneg _)
    _ = ridgeRadius lam Sθ δ xs t * Real.sqrt (ellipticalVariance lam 1 xs t v) := mul_comm _ _

end RidgeConfidenceEllipsoid

/-! ### Base-case evaluation and sharpness witnesses -/

section Witnesses

/-- Exact $t = 0$ identity for the ridge estimation error: since $\hat{\theta}_0 = 0$ and
$V_0 = \lambda I$, the initial $V_0$-weighted squared error equals
$\lambda \|\theta_\star\|_2^2$. -/
theorem ridgeEstimator_sq_norm_zero {Ω : Type*} {d : ℕ} (lam : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    dotProduct (ridgeEstimator lam x Y 0 ω - θStar.ofLp)
      (ridgeDesignPrecision lam 1 (fun s ↦ x s ω) 0 *ᵥ
        (ridgeEstimator lam x Y 0 ω - θStar.ofLp)) =
      lam * ‖θStar‖ ^ 2 := by
  rw [ridgeEstimator_zero, zero_sub, ridgeDesignPrecision_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct_neg, neg_dotProduct, neg_neg, smul_eq_mul,
    PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Nontrivial adaptive Bernoulli witness on `Bool` for
`ProbabilityTheory.selfNormalizedRidgeProcess`: under a two-stage filtration $(\bot, \top, \dots)$
and asymmetric Bernoulli law $\mathbb{P}(\mathrm{true}) = 1/4$ with $\eta_0 \in \{3/2, -1/2\}$,
the ridge mixture process is a genuine test supermartingale whose step-1 value exceeds $1$ on
`true` and varies across sample paths. -/
theorem exists_selfNormalizedRidgeProcess_nontrivial_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (P : Measure Bool) (x : ℕ → Bool → EuclideanSpace ℝ (Fin 1))
      (η : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      IsTestSupermartingale (selfNormalizedRidgeProcess 1 1 x η) ℱ P ∧
      x 1 true ≠ x 1 false ∧
      1 < selfNormalizedRidgeProcess 1 1 x η 1 true := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ match n with | 0 => ⊥ | _ + 1 => ⊤
      mono' := by
        intro i j hij
        cases i with
        | zero => exact bot_le
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact le_rfl
      le' := fun n ↦ le_top }
  let P : Measure Bool := bernoulliMeasure true false ⟨4⁻¹, by constructor <;> norm_num⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun n b ↦
    match n with
    | 0 => e₀
    | _ + 1 => if b then e₀ else 0
  let η : ℕ → Bool → ℝ := fun n b ↦
    match n with
    | 0 => if b then (3 / 2 : ℝ) else -(1 / 2)
    | _ + 1 => 0
  have hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k) := by
    intro k
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable[⊤] (x (k + 1))
      exact measurable_from_top.stronglyMeasurable
  have hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k) := by
    intro k
    change StronglyMeasurable[⊤] (η k)
    exact measurable_from_top.stronglyMeasurable
  have hη_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (η k) ⟨1 ^ 2, sq_nonneg 1⟩ P := by
    intro k
    have hparam : ((‖(3 / 2 : ℝ) - -(1 / 2)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨1 ^ 2, sq_nonneg 1⟩ := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat]
      change (‖(3 / 2 : ℝ) - -(1 / 2)‖ / 2) ^ 2 = (1 : ℝ) ^ 2
      norm_num
    rw [← hparam]
    refine TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
      (ℱ.le k) (Measurable.of_discrete)
      (Eventually.of_forall fun b ↦ by cases k <;> cases b <;> norm_num [η]) ?_
    cases k with
    | zero =>
      have hbot : ℱ 0 = ⊥ := rfl
      rw [hbot, condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      simp [P, integral_bernoulliMeasure, η]
      norm_num
    | succ k =>
      have h0 : η (k + 1) = 0 := rfl
      rw [h0, condExp_zero]
  have htsm := isTestSupermartingale_selfNormalizedRidgeProcess one_pos one_pos
    hx_meas hη_meas hη_subG
  have hx_ne : x 1 true ≠ x 1 false := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x, e₀] at h0
  have hgt1 : 1 < selfNormalizedRidgeProcess 1 1 x η 1 true := by
    have hV1 : ridgeDesignPrecision 1 1 (fun s ↦ x s true) 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [ridgeDesignPrecision_def, x, e₀, Matrix.vecMulVec_apply]
      norm_num
    have hV1_inv : (ridgeDesignPrecision 1 1 (fun s ↦ x s true) 1)⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hV1]
      ext i j; fin_cases i; fin_cases j; simp
    have hS1 : selfNormalizedNoiseSum x η 1 true = ![3 / 2] := by
      ext i; fin_cases i
      simp [selfNormalizedNoiseSum_def, x, η, e₀]
    rw [selfNormalizedRidgeProcess_def, hV1_inv, hV1, hS1]
    simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, pow_one, mul_one, one_pow,
      div_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct ![3 / 2] (![3 / 2] : Fin 1 → ℝ) = 9 / 4 := by
      simp [dotProduct]
      norm_num
    rw [hdot]
    have hexp_sq :
        (1 : ℝ) < (2 ^ (-(1 / 2 : ℝ)) * Real.exp ((1 / (2 * 1)) * (2⁻¹ * (9 / 4)))) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.exp_nat_mul]
      norm_num
      have h12 : (17 / 8 : ℝ) < Real.exp (9 / 8) := by
        linarith [Real.add_one_lt_exp (show (9 / 8 : ℝ) ≠ 0 by norm_num)]
      linarith
    have hpos :
        0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp ((1 / (2 * 1)) * (2⁻¹ * (9 / 4))) := by
      positivity
    nlinarith
  exact ⟨ℱ, P, x, η, inferInstance, htsm, hx_ne, hgt1⟩

/-- **Sharpness of the regularization bias term $\sqrt{\lambda} S_\theta$**: there exist
$\lambda > 0$, $S_\theta > 0$, $\delta \in (0, 1)$, $\theta_\star \in \mathbb{R}^1$ with
$\|\theta_\star\|_2 \le S_\theta$, and noiseless observations
$Y_s = \langle x_s, \theta_\star \rangle$
such that at $t = 0$ the squared ridge error strictly exceeds the unregularized confidence radius
$2 \log(1 / \delta) + \log(\det(V_0) / \lambda^1)$ lacking the $\sqrt{\lambda} S_\theta$ term. -/
theorem exists_ridgeRadius_bias_term_sharp :
    ∃ (lam Sθ δ : ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (x : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (Y : ℕ → Unit → ℝ),
      0 < lam ∧ 0 < Sθ ∧ 0 < δ ∧ δ < 1 ∧ ‖θStar‖ ≤ Sθ ∧
      (∀ s u, Y s u = ⟪x s u, θStar⟫) ∧
      (Real.sqrt (2 * Real.log (1 / δ) +
          Real.log ((ridgeDesignPrecision lam 1 (fun s ↦ x s ()) 0).det / lam ^ 1))) ^ 2 <
        dotProduct (ridgeEstimator lam x Y 0 () - θStar.ofLp)
          (ridgeDesignPrecision lam 1 (fun s ↦ x s ()) 0 *ᵥ
            (ridgeEstimator lam x Y 0 () - θStar.ofLp)) := by
  let θStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Y : ℕ → Unit → ℝ := fun s u ↦ ⟪x s u, θStar⟫
  have hθ_norm : ‖θStar‖ = 1 := by simp [θStar]
  refine ⟨1, 1, Real.exp (-(1 / 4 : ℝ)), θStar, x, Y, one_pos, one_pos, Real.exp_pos _, ?_,
    hθ_norm.le, fun _ _ ↦ rfl, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (by norm_num)
  · rw [ridgeEstimator_sq_norm_zero, hθ_norm]
    simp only [ridgeDesignPrecision_zero, one_smul, Matrix.det_one, pow_one, div_one, Real.log_one,
      add_zero, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

end Witnesses

end ProbabilityTheory
