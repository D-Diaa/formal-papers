module

public import PaperLib.Probability.Distributions.ComplexWishart.Divergence
public import PaperLib.Probability.Distributions.ComplexWishart.Estimation
public import PaperLib.Statistics.Asymptotic.MultivariateSalicru

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Fisher Information and Multivariate Salicrú Quadratic Expansions on the Complex Disk

Layer 3 Fisher information and off-diagonal quadratic-remainder expansions for the standardized
$2 \times 2$ scaled complex Wishart model
$\rho \mapsto \mathcal{W}_2^{\mathrm{sc}}(L, \Sigma(1, 1, \rho))$ parametrized across the entire
open unit disk $\mathbb{D}$ (including $\rho_0 = 0$), together with the signed-real submodel
$r_0 \in (-1, 1)$:

1. **Fisher information & inverse duality**: `stdComplexWishartCorrFisherMatrix` ($I_L(\rho_c)$)
   and `stdRealWishartCorrFisherInfo` ($i_L^{\mathbb{R}}(r)$), symmetry, positive definiteness,
   exact matrix/scalar inverse identities with `stdComplexWishartCorrAsympCov` /
   `stdRealWishartCorrAsympVar`, and closed-form Mahalanobis quadratic form
   `mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (complexEuclideanEquiv δ)`.
2. **Exact unit-variance formulas**: rational expression for symmetrized KL
   (`densitySymKL_scaledComplexWishart2_corrCovMatrix2_one_eq`), power affinity
   (`densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq`), and Hellinger affinity
   (`integral_sqrt_scaledComplexWishart2_corrCovMatrix2_one_eq`) across $\mathbb{D} \times
   \mathbb{D}$.
3. **Multivariate off-diagonal quadratic expansions across $\mathbb{D}$**: for every $L > 1$ and
   $\rho_0 \in \mathbb{D}$ (including $\rho_0 = 0$), all four Salicrú distances (`densitySymKL`,
   `densitySymRenyi` for $\beta \in (0, 1)$, `densityBhattacharyya`, `densityHellingerContrast`)
   satisfy the multivariate off-diagonal quadratic-remainder limit with covariance matrix
   `stdComplexWishartCorrAsympCov L ρ₀` and Salicrú constants $(1, \beta^{-1}, 4, 4)$.
4. **Signed-real univariate specialization and isotropic/anisotropic witnesses**: signed-real
   univariate limits on $(-1, 1)$ (including $r_0 = 0$) and explicit $L = 2$ witnesses at
   $\rho_0 = 0$ and $\rho_0 = (3 + 4 i) / 10$.

## Main declarations

- `ProbabilityTheory.stdComplexWishartCorrFisherMatrix`,
  `ProbabilityTheory.stdRealWishartCorrFisherInfo`
- `ProbabilityTheory.isSymm_stdComplexWishartCorrFisherMatrix`,
  `ProbabilityTheory.posDef_stdComplexWishartCorrFisherMatrix`,
  `ProbabilityTheory.stdComplexWishartCorrFisherMatrix_mul_asympCov`,
  `ProbabilityTheory.stdComplexWishartCorrAsympCov_mul_fisherMatrix`,
  `ProbabilityTheory.mahalanobisForm_stdComplexWishartCorrAsympCov_eq`
- `ProbabilityTheory.densitySymKL_scaledComplexWishart2_corrCovMatrix2_one_eq`,
  `ProbabilityTheory.densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq`,
  `ProbabilityTheory.integral_sqrt_scaledComplexWishart2_corrCovMatrix2_one_eq`
- `ProbabilityTheory.tendsto_densitySymKL_scaledComplexWishart2_sub_mahalanobis`,
  `ProbabilityTheory.tendsto_densitySymRenyi_scaledComplexWishart2_sub_mahalanobis`,
  `ProbabilityTheory.tendsto_densityBhattacharyya_scaledComplexWishart2_sub_mahalanobis`,
  `ProbabilityTheory.tendsto_densityHellingerContrast_scaledComplexWishart2_sub_mahalanobis`
- `ProbabilityTheory.tendsto_densitySymKL_scaledComplexWishart2_ofReal_div_sq`,
  `ProbabilityTheory.tendsto_densitySymRenyi_scaledComplexWishart2_ofReal_div_sq`,
  `ProbabilityTheory.tendsto_densityBhattacharyya_scaledComplexWishart2_ofReal_div_sq`,
  `ProbabilityTheory.tendsto_densityHellingerContrast_scaledComplexWishart2_ofReal_div_sq`
- `ProbabilityTheory.exists_complexWishart_fisher_witness`
-/

@[expose] public section

namespace ProbabilityTheory

open Filter InformationTheory Matrix MeasureTheory Real Set
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

/-! ### Section 1: Fisher Information Matrix, Inverse Duality, and Mahalanobis Form -/

/-- Standardized $2 \times 2$ complex Wishart correlation Fisher information matrix
$I_L(\rho_c) \in M_2(\mathbb{R})$ with respect to $(\mathrm{Re}\,\rho_c, \mathrm{Im}\,\rho_c)$. -/
noncomputable def stdComplexWishartCorrFisherMatrix (L : ℝ) (ρc : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((2 * L) / (1 - ‖ρc‖ ^ 2) ^ 2) •
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 + ρc.re ^ 2 - ρc.im ^ 2 else 2 * ρc.re * ρc.im)
      else (if j = 0 then 2 * ρc.re * ρc.im else 1 - ρc.re ^ 2 + ρc.im ^ 2)

lemma stdComplexWishartCorrFisherMatrix_def (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrFisherMatrix L ρc =
      ((2 * L) / (1 - ‖ρc‖ ^ 2) ^ 2) •
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 + ρc.re ^ 2 - ρc.im ^ 2 else 2 * ρc.re * ρc.im)
          else (if j = 0 then 2 * ρc.re * ρc.im else 1 - ρc.re ^ 2 + ρc.im ^ 2) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrFisherMatrix_apply_zero_zero (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrFisherMatrix L ρc 0 0 =
      ((2 * L) / (1 - ‖ρc‖ ^ 2) ^ 2) * (1 + ρc.re ^ 2 - ρc.im ^ 2) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrFisherMatrix_apply_zero_one (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrFisherMatrix L ρc 0 1 =
      ((2 * L) / (1 - ‖ρc‖ ^ 2) ^ 2) * (2 * ρc.re * ρc.im) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrFisherMatrix_apply_one_zero (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrFisherMatrix L ρc 1 0 =
      ((2 * L) / (1 - ‖ρc‖ ^ 2) ^ 2) * (2 * ρc.re * ρc.im) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrFisherMatrix_apply_one_one (L : ℝ) (ρc : ℂ) :
    stdComplexWishartCorrFisherMatrix L ρc 1 1 =
      ((2 * L) / (1 - ‖ρc‖ ^ 2) ^ 2) * (1 - ρc.re ^ 2 + ρc.im ^ 2) := rfl

@[simp, grind =]
lemma stdComplexWishartCorrFisherMatrix_zero (L : ℝ) :
    stdComplexWishartCorrFisherMatrix L 0 = (2 * L) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar signed-real Fisher information $i_L^{\mathbb{R}}(r) = 2 L (1 + r^2) / (1 - r^2)^2$
of $\mathcal{W}_2^{\mathrm{sc}}(L, \Sigma(1, 1, r))$. -/
noncomputable def stdRealWishartCorrFisherInfo (L r : ℝ) : ℝ :=
  2 * L * (1 + r ^ 2) / (1 - r ^ 2) ^ 2

lemma stdRealWishartCorrFisherInfo_def (L r : ℝ) :
    stdRealWishartCorrFisherInfo L r = 2 * L * (1 + r ^ 2) / (1 - r ^ 2) ^ 2 := rfl

@[simp, grind =]
lemma stdRealWishartCorrFisherInfo_zero (L : ℝ) :
    stdRealWishartCorrFisherInfo L 0 = 2 * L := by
  simp [stdRealWishartCorrFisherInfo_def]

/-- Strict positivity of `stdRealWishartCorrFisherInfo L r` for $L > 0$ and $|r| < 1$. -/
theorem stdRealWishartCorrFisherInfo_pos {L r : ℝ} (hL : 0 < L) (hr : |r| < 1) :
    0 < stdRealWishartCorrFisherInfo L r := by
  have hd : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
  rw [stdRealWishartCorrFisherInfo_def]
  positivity

/-- Exact scalar inverse identity $i_L^{\mathbb{R}}(r) \sigma_{\mathrm{MLE}}^2(L, r) = 1$
for $L > 0$ and $|r| < 1$. -/
theorem stdRealWishartCorrFisherInfo_mul_asympVar {L r : ℝ} (hL : 0 < L) (hr : |r| < 1) :
    stdRealWishartCorrFisherInfo L r * stdRealWishartCorrAsympVar L r = 1 := by
  have hd : 1 - r ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hr]
  have h1 : 1 + r ^ 2 ≠ 0 := by positivity
  rw [stdRealWishartCorrFisherInfo_def, stdRealWishartCorrAsympVar_def]
  field_simp [hL.ne', hd, h1]

/-- Symmetry of `stdComplexWishartCorrFisherMatrix L ρc`. -/
theorem isSymm_stdComplexWishartCorrFisherMatrix (L : ℝ) (ρc : ℂ) :
    (stdComplexWishartCorrFisherMatrix L ρc).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact matrix inverse identity $I_L(\rho_0) \Sigma_{\mathrm{MLE}}(L, \rho_0) = I_2$ for
$L > 0$ and $\lVert \rho_0 \rVert < 1$. -/
theorem stdComplexWishartCorrFisherMatrix_mul_asympCov {L : ℝ} (hL : 0 < L) {ρ₀ : ℂ}
    (hρ : ‖ρ₀‖ < 1) :
    stdComplexWishartCorrFisherMatrix L ρ₀ * stdComplexWishartCorrAsympCov L ρ₀ = 1 := by
  have hnorm : ‖ρ₀‖ ^ 2 = ρ₀.re ^ 2 + ρ₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd : 1 - ‖ρ₀‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ρ₀]
  have h1 : 1 + ‖ρ₀‖ ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        stdComplexWishartCorrFisherMatrix_apply_zero_zero,
        stdComplexWishartCorrFisherMatrix_apply_zero_one,
        stdComplexWishartCorrFisherMatrix_apply_one_zero,
        stdComplexWishartCorrFisherMatrix_apply_one_one,
        stdComplexWishartCorrAsympCov_apply_zero_zero,
        stdComplexWishartCorrAsympCov_apply_zero_one,
        stdComplexWishartCorrAsympCov_apply_one_zero,
        stdComplexWishartCorrAsympCov_apply_one_one]
      rw [hnorm]
      have hd' : 1 - (ρ₀.re ^ 2 + ρ₀.im ^ 2) ≠ 0 := hnorm ▸ hd
      have h1' : 1 + (ρ₀.re ^ 2 + ρ₀.im ^ 2) ≠ 0 := hnorm ▸ h1
      field_simp [hL.ne', hd', h1']; ring

/-- Matrix inverse formula
`(stdComplexWishartCorrAsympCov L ρ₀)⁻¹ = stdComplexWishartCorrFisherMatrix L ρ₀`. -/
theorem inv_stdComplexWishartCorrAsympCov_eq {L : ℝ} (hL : 0 < L) {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1) :
    (stdComplexWishartCorrAsympCov L ρ₀)⁻¹ = stdComplexWishartCorrFisherMatrix L ρ₀ :=
  Matrix.inv_eq_left_inv (stdComplexWishartCorrFisherMatrix_mul_asympCov hL hρ)

/-- Exact matrix inverse identity $\Sigma_{\mathrm{MLE}}(L, \rho_0) I_L(\rho_0) = I_2$ for
$L > 0$ and $\lVert \rho_0 \rVert < 1$. -/
theorem stdComplexWishartCorrAsympCov_mul_fisherMatrix {L : ℝ} (hL : 0 < L) {ρ₀ : ℂ}
    (hρ : ‖ρ₀‖ < 1) :
    stdComplexWishartCorrAsympCov L ρ₀ * stdComplexWishartCorrFisherMatrix L ρ₀ = 1 := by
  rw [← inv_stdComplexWishartCorrAsympCov_eq hL hρ]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_stdComplexWishartCorrAsympCov hL hρ).isUnit)

private lemma stdComplexWishartCorrFisherMatrix_quadForm (L : ℝ) (ρ₀ δ : ℂ) :
    star (complexEuclideanEquiv δ).ofLp ⬝ᵥ
        (stdComplexWishartCorrFisherMatrix L ρ₀ *ᵥ (complexEuclideanEquiv δ).ofLp) =
      (2 * L / (1 - ‖ρ₀‖ ^ 2) ^ 2) *
        (‖δ‖ ^ 2 * (1 - ‖ρ₀‖ ^ 2) + 2 * (star ρ₀ * δ).re ^ 2) := by
  have hnρ : ‖ρ₀‖ ^ 2 = ρ₀.re ^ 2 + ρ₀.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnδ : ‖δ‖ ^ 2 = δ.re ^ 2 + δ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : (star ρ₀ * δ).re = ρ₀.re * δ.re + ρ₀.im * δ.im := by
    simp [RCLike.star_def, Complex.mul_re]
  have hu0 : (complexEuclideanEquiv δ).ofLp 0 = δ.re := rfl
  have hu1 : (complexEuclideanEquiv δ).ofLp 1 = δ.im := rfl
  rw [hre, hnρ, hnδ]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    conj_trivial, hu0, hu1, stdComplexWishartCorrFisherMatrix_apply_zero_zero,
    stdComplexWishartCorrFisherMatrix_apply_zero_one,
    stdComplexWishartCorrFisherMatrix_apply_one_zero,
    stdComplexWishartCorrFisherMatrix_apply_one_one, hnρ]
  ring

/-- Positive definiteness of `stdComplexWishartCorrFisherMatrix L ρ₀` for $L > 0$ and
$\lVert \rho_0 \rVert < 1$. -/
theorem posDef_stdComplexWishartCorrFisherMatrix {L : ℝ} (hL : 0 < L) {ρ₀ : ℂ} (hρ : ‖ρ₀‖ < 1) :
    (stdComplexWishartCorrFisherMatrix L ρ₀).PosDef := by
  rw [← inv_stdComplexWishartCorrAsympCov_eq hL hρ]
  exact (posDef_stdComplexWishartCorrAsympCov hL hρ).inv

/-- **Exact Mahalanobis--Fisher form identity** on $\mathbb{C} \simeq \mathbb{R}^2$:
`mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (complexEuclideanEquiv δ) =
(2 * L / (1 - ‖ρ₀‖ ^ 2) ^ 2) * (‖δ‖ ^ 2 * (1 - ‖ρ₀‖ ^ 2) + 2 * (star ρ₀ * δ).re ^ 2)`. -/
theorem mahalanobisForm_stdComplexWishartCorrAsympCov_eq {L : ℝ} (hL : 0 < L) {ρ₀ : ℂ}
    (hρ : ‖ρ₀‖ < 1) (δ : ℂ) :
    mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (complexEuclideanEquiv δ) =
      (2 * L / (1 - ‖ρ₀‖ ^ 2) ^ 2) *
        (‖δ‖ ^ 2 * (1 - ‖ρ₀‖ ^ 2) + 2 * (star ρ₀ * δ).re ^ 2) := by
  rw [mahalanobisForm_def, inv_stdComplexWishartCorrAsympCov_eq hL hρ]
  have hid : inner ℝ (complexEuclideanEquiv δ)
      ((stdComplexWishartCorrFisherMatrix L ρ₀).toEuclideanLin (complexEuclideanEquiv δ)) =
      star (complexEuclideanEquiv δ).ofLp ⬝ᵥ
        (stdComplexWishartCorrFisherMatrix L ρ₀ *ᵥ (complexEuclideanEquiv δ).ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two]
    ring
  rw [hid, stdComplexWishartCorrFisherMatrix_quadForm]

/-- Real-axis specialization of `mahalanobisForm_stdComplexWishartCorrAsympCov_eq`: at
$\rho_0 = r_0$ and $\delta = h \in \mathbb{R}$, `mahalanobisForm` equals
$i_L^{\mathbb{R}}(r_0) h^2 = h^2 / \sigma_{\mathrm{MLE}}^2(L, r_0)$. -/
theorem mahalanobisForm_stdComplexWishartCorrAsympCov_ofReal {L r₀ : ℝ} (hL : 0 < L)
    (hr : |r₀| < 1) (h : ℝ) :
    mahalanobisForm (stdComplexWishartCorrAsympCov L (r₀ : ℂ)) (complexEuclideanEquiv (h : ℂ)) =
      stdRealWishartCorrFisherInfo L r₀ * h ^ 2 := by
  have hρ : ‖(r₀ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr
  rw [mahalanobisForm_stdComplexWishartCorrAsympCov_eq hL hρ (h : ℂ),
    stdRealWishartCorrFisherInfo_def]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ### Section 2: Exact Unit-Variance KL and Power-Affinity Formulas Across $\mathbb{D}$ -/

/-- Exact rational symmetrized KL formula for standardized complex Wishart densities on
$\mathbb{D} \times \mathbb{D}$:
$d_{\mathrm{KL}} = \frac{L}{2} \frac{(\lVert \rho_1 \rVert^2 - \lVert \rho_2 \rVert^2)^2 +
(2 - \lVert \rho_1 \rVert^2 - \lVert \rho_2 \rVert^2) \lVert \rho_1 - \rho_2 \rVert^2}
{(1 - \lVert \rho_1 \rVert^2)(1 - \lVert \rho_2 \rVert^2)}$. -/
theorem densitySymKL_scaledComplexWishart2_corrCovMatrix2_one_eq {L : ℝ} (hL : 1 < L)
    {ρ₁ ρ₂ : ℂ} (hρ₁ : ‖ρ₁‖ < 1) (hρ₂ : ‖ρ₂‖ < 1) :
    densitySymKL volume
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ₁))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ₂)) =
      (L / 2) *
        (((‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 +
            (2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2) /
          ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2))) := by
  have hS₁ : (corrCovMatrix2 1 1 ρ₁).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 ρ₁).mpr ⟨zero_lt_one, zero_lt_one, hρ₁⟩
  have hS₂ : (corrCovMatrix2 1 1 ρ₂).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 ρ₂).mpr ⟨zero_lt_one, zero_lt_one, hρ₂⟩
  rw [densitySymKL_scaledComplexWishart2_same_looks_eq hL hS₁ hS₂]
  have htr : ∀ a b : ℂ,
      ((corrCovMatrix2 1 1 a)⁻¹ * corrCovMatrix2 1 1 b).trace.re =
        (2 - 2 * (star a * b).re) / (1 - ‖a‖ ^ 2) := fun a b ↦ by
    rw [inv_corrCovMatrix2 zero_le_one zero_le_one a, corrCovMatrix2_def 1 1 b, Matrix.smul_mul,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have htr_herm : (hermitianFin2 ((1, 1), -a) * hermitianFin2 ((1, 1), b)).trace.re =
        2 - 2 * (star a * b).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        hermitianFin2_apply_zero_zero, hermitianFin2_apply_zero_one, hermitianFin2_apply_one_zero,
        hermitianFin2_apply_one_one, star_neg, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        RCLike.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp only [mul_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    rw [htr_herm, div_eq_inv_mul]
  have hd₁ : 1 - ‖ρ₁‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ρ₁]
  have hd₂ : 1 - ‖ρ₂‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ρ₂]
  have hnorm_sub : ‖ρ₁ - ρ₂‖ ^ 2 = ‖ρ₁‖ ^ 2 + ‖ρ₂‖ ^ 2 - 2 * (star ρ₁ * ρ₂).re := by
    have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hn (ρ₁ - ρ₂), hn ρ₁, hn ρ₂]
    simp [RCLike.star_def]; ring
  have hstar_comm : (star ρ₁ * ρ₂).re = (star ρ₂ * ρ₁).re := by
    simp [RCLike.star_def, Complex.mul_re]; ring
  rw [htr ρ₂ ρ₁, htr ρ₁ ρ₂, ← hstar_comm, hnorm_sub]
  field_simp [hd₁, hd₂]; ring

/-- Exact power-affinity formula for standardized complex Wishart densities on
$\mathbb{D} \times \mathbb{D}$ for $\beta \in [0, 1]$: setting $d_k = 1 - \lVert \rho_k \rVert^2$,
$\int f_{L, \rho_1}^\beta f_{L, \rho_2}^{1 - \beta} =
(((1 - \beta) d_1 + \beta d_2 + \beta (1 - \beta) \lVert \rho_1 - \rho_2 \rVert^2) /
(d_1^{1 - \beta} d_2^\beta))^{-L}$. -/
theorem densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq {β L : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hL : 1 < L) {ρ₁ ρ₂ : ℂ} (hρ₁ : ‖ρ₁‖ < 1) (hρ₂ : ‖ρ₂‖ < 1) :
    densityPowerAffinity volume β
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ₁))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ₂)) =
      (((1 - β) * (1 - ‖ρ₁‖ ^ 2) + β * (1 - ‖ρ₂‖ ^ 2) + β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2) /
        ((1 - ‖ρ₁‖ ^ 2) ^ (1 - β) * (1 - ‖ρ₂‖ ^ 2) ^ β)) ^ (-L) := by
  have hS₁ : (corrCovMatrix2 1 1 ρ₁).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 ρ₁).mpr ⟨zero_lt_one, zero_lt_one, hρ₁⟩
  have hS₂ : (corrCovMatrix2 1 1 ρ₂).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 ρ₂).mpr ⟨zero_lt_one, zero_lt_one, hρ₂⟩
  have hd₁_pos : 0 < 1 - ‖ρ₁‖ ^ 2 := by nlinarith [norm_nonneg ρ₁]
  have hd₂_pos : 0 < 1 - ‖ρ₂‖ ^ 2 := by nlinarith [norm_nonneg ρ₂]
  have hcomb_det : (β • (corrCovMatrix2 1 1 ρ₁)⁻¹ + (1 - β) • (corrCovMatrix2 1 1 ρ₂)⁻¹).det.re =
      ((1 - β) * (1 - ‖ρ₁‖ ^ 2) + β * (1 - ‖ρ₂‖ ^ 2) + β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2) /
        ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2)) := by
    rw [inv_corrCovMatrix2 zero_le_one zero_le_one ρ₁,
      inv_corrCovMatrix2 zero_le_one zero_le_one ρ₂]
    set d₁ := 1 - ‖ρ₁‖ ^ 2
    set d₂ := 1 - ‖ρ₂‖ ^ 2
    set c₁ := β / d₁
    set c₂ := (1 - β) / d₂
    have hm : β • ((1 * 1 * d₁)⁻¹ •
          hermitianFin2 ((1, 1), -(((√(1 * 1) : ℝ) : ℂ) * ρ₁))) +
        (1 - β) • ((1 * 1 * d₂)⁻¹ •
          hermitianFin2 ((1, 1), -(((√(1 * 1) : ℝ) : ℂ) * ρ₂))) =
        hermitianFin2 ((c₁ + c₂, c₁ + c₂), -(↑c₁ * ρ₁ + ↑c₂ * ρ₂)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Complex.real_smul, c₁, c₂, d₁, d₂] <;> ring
    rw [hm, re_det_hermitianFin2]
    dsimp only
    rw [norm_neg]
    have hnorm_lin : ‖↑c₁ * ρ₁ + ↑c₂ * ρ₂‖ ^ 2 =
        c₁ ^ 2 * ‖ρ₁‖ ^ 2 + 2 * c₁ * c₂ * (star ρ₁ * ρ₂).re + c₂ ^ 2 * ‖ρ₂‖ ^ 2 := by
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hn, hn ρ₁, hn ρ₂]
      simp [RCLike.star_def]; ring
    have hnorm_sub : 2 * (star ρ₁ * ρ₂).re = ‖ρ₁‖ ^ 2 + ‖ρ₂‖ ^ 2 - ‖ρ₁ - ρ₂‖ ^ 2 := by
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hn (ρ₁ - ρ₂), hn ρ₁, hn ρ₂]
      simp [RCLike.star_def]; ring
    rw [hnorm_lin]
    have hfac : (c₁ + c₂) * (c₁ + c₂) -
        (c₁ ^ 2 * ‖ρ₁‖ ^ 2 + 2 * c₁ * c₂ * (star ρ₁ * ρ₂).re + c₂ ^ 2 * ‖ρ₂‖ ^ 2) =
        c₁ ^ 2 * d₁ + c₂ ^ 2 * d₂ + c₁ * c₂ * (d₁ + d₂ + ‖ρ₁ - ρ₂‖ ^ 2) := by
      rw [show 2 * c₁ * c₂ * (star ρ₁ * ρ₂).re = c₁ * c₂ * (2 * (star ρ₁ * ρ₂).re) by ring,
        hnorm_sub]
      dsimp only [d₁, d₂]; ring
    rw [hfac]
    dsimp only [c₁, c₂]
    field_simp [hd₁_pos.ne', hd₂_pos.ne']; ring
  have hd_combo_pos : 0 < (1 - β) * (1 - ‖ρ₁‖ ^ 2) + β * (1 - ‖ρ₂‖ ^ 2) +
      β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2 := by
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
    have hlin : 0 < (1 - β) * (1 - ‖ρ₁‖ ^ 2) + β * (1 - ‖ρ₂‖ ^ 2) := by
      rcases hβ₀.eq_or_lt with rfl | hβ_pos
      · simpa using hd₁_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1β hd₁_pos.le) (mul_pos hβ_pos hd₂_pos)
    linarith [mul_nonneg (mul_nonneg hβ₀ h1β) (sq_nonneg ‖ρ₁ - ρ₂‖)]
  rw [scaledComplexWishart2PowerAffinity_same_looks_eq hβ₀ hβ₁ hL hS₁ hS₂,
    re_det_corrCovMatrix2 zero_le_one zero_le_one ρ₁,
    re_det_corrCovMatrix2 zero_le_one zero_le_one ρ₂, hcomb_det]
  simp only [one_mul]
  set d₁ := 1 - ‖ρ₁‖ ^ 2
  set d₂ := 1 - ‖ρ₂‖ ^ 2
  set num := (1 - β) * d₁ + β * d₂ + β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2
  have hdiv_pos : 0 < num / (d₁ ^ (1 - β) * d₂ ^ β) :=
    div_pos hd_combo_pos (mul_pos (rpow_pos_of_pos hd₁_pos _) (rpow_pos_of_pos hd₂_pos _))
  rw [rpow_neg hdiv_pos.le, one_div]
  congr 1
  rw [div_rpow hd_combo_pos.le (mul_pos hd₁_pos hd₂_pos).le,
    div_rpow hd_combo_pos.le (mul_pos (rpow_pos_of_pos hd₁_pos _) (rpow_pos_of_pos hd₂_pos _)).le,
    mul_rpow hd₁_pos.le hd₂_pos.le,
    mul_rpow (rpow_nonneg hd₁_pos.le _) (rpow_nonneg hd₂_pos.le _),
    ← rpow_mul hd₁_pos.le, ← rpow_mul hd₂_pos.le]
  have hd₁_id : d₁ ^ (β * L) * d₁ ^ ((1 - β) * L) = d₁ ^ L := by
    rw [← rpow_add hd₁_pos]; congr 1; ring
  have hd₂_id : d₂ ^ ((1 - β) * L) * d₂ ^ (β * L) = d₂ ^ L := by
    rw [← rpow_add hd₂_pos]; congr 1; ring
  rw [mul_div_assoc',
    eq_div_iff (mul_pos (rpow_pos_of_pos hd₁_pos _) (rpow_pos_of_pos hd₂_pos _)).ne']
  calc d₁ ^ (β * L) * d₂ ^ ((1 - β) * L) * num ^ L / (d₁ ^ L * d₂ ^ L) *
        (d₁ ^ ((1 - β) * L) * d₂ ^ (β * L))
      = ((d₁ ^ (β * L) * d₁ ^ ((1 - β) * L)) * (d₂ ^ ((1 - β) * L) * d₂ ^ (β * L))) /
          (d₁ ^ L * d₂ ^ L) * num ^ L := by ring
    _ = num ^ L := by
        rw [hd₁_id, hd₂_id, div_self (mul_pos (rpow_pos_of_pos hd₁_pos _)
          (rpow_pos_of_pos hd₂_pos _)).ne', one_mul]

/-- Exact Hellinger affinity formula for standardized complex Wishart densities on
$\mathbb{D} \times \mathbb{D}$. -/
theorem integral_sqrt_scaledComplexWishart2_corrCovMatrix2_one_eq {L : ℝ} (hL : 1 < L)
    {ρ₁ ρ₂ : ℂ} (hρ₁ : ‖ρ₁‖ < 1) (hρ₂ : ‖ρ₂‖ < 1) :
    ∫ x, √(scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ₁) x *
        scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 ρ₂) x) =
      (((1 / 2) * (1 - ‖ρ₁‖ ^ 2) + (1 / 2) * (1 - ‖ρ₂‖ ^ 2) + (1 / 4) * ‖ρ₁ - ρ₂‖ ^ 2) /
        √((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2))) ^ (-L) := by
  have hd₁_pos : 0 < 1 - ‖ρ₁‖ ^ 2 := by nlinarith [norm_nonneg ρ₁]
  have haff := densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq (β := 1 / 2)
    (by norm_num) (by norm_num) hL hρ₁ hρ₂
  rw [densityPowerAffinity_half_eq_integral_sqrt
    (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L _))
    (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L _))] at haff
  rw [haff]
  congr 1
  have h14 : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h14, h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hd₁_pos.le]

/-! ### Section 3: Multivariate Off-Diagonal Quadratic Expansions Across $\mathbb{D}$ -/

section MultivariateQuadraticExpansions

private noncomputable def mahlC (L : ℝ) (ρ₀ δ : ℂ) : ℝ :=
  (2 * L / (1 - ‖ρ₀‖ ^ 2) ^ 2) * (‖δ‖ ^ 2 * (1 - ‖ρ₀‖ ^ 2) + 2 * (star ρ₀ * δ).re ^ 2)

private noncomputable def stdWishartQ (β : ℝ) (ρ₁ ρ₂ : ℂ) : ℝ :=
  ((1 - β) * (1 - ‖ρ₁‖ ^ 2) + β * (1 - ‖ρ₂‖ ^ 2) + β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2) /
    ((1 - ‖ρ₁‖ ^ 2) ^ (1 - β) * (1 - ‖ρ₂‖ ^ 2) ^ β)

private noncomputable def stdWishartProdExcess (β : ℝ) (ρ₁ ρ₂ : ℂ) : ℝ :=
  β * (1 - β) *
      (((‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 + (2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2) /
        ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2))) +
    β ^ 2 * (1 - β) ^ 2 * ‖ρ₁ - ρ₂‖ ^ 4 / ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2))

private lemma one_le_stdWishartQ {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {ρ₁ ρ₂ : ℂ}
    (hρ₁ : ‖ρ₁‖ < 1) (hρ₂ : ‖ρ₂‖ < 1) : 1 ≤ stdWishartQ β ρ₁ ρ₂ := by
  have hd₁ : 0 < 1 - ‖ρ₁‖ ^ 2 := by nlinarith [norm_nonneg ρ₁]
  have hd₂ : 0 < 1 - ‖ρ₂‖ ^ 2 := by nlinarith [norm_nonneg ρ₂]
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1β hβ₀ hd₁.le hd₂.le (by ring)
  have hden : 0 < (1 - ‖ρ₁‖ ^ 2) ^ (1 - β) * (1 - ‖ρ₂‖ ^ 2) ^ β :=
    mul_pos (rpow_pos_of_pos hd₁ _) (rpow_pos_of_pos hd₂ _)
  rw [stdWishartQ, one_le_div hden]
  linarith [mul_nonneg (mul_nonneg hβ₀ h1β) (sq_nonneg ‖ρ₁ - ρ₂‖)]

private lemma stdWishartQ_mul_swap_eq {β : ℝ} {ρ₁ ρ₂ : ℂ} (hρ₁ : ‖ρ₁‖ < 1) (hρ₂ : ‖ρ₂‖ < 1) :
    stdWishartQ β ρ₁ ρ₂ * stdWishartQ β ρ₂ ρ₁ = 1 + stdWishartProdExcess β ρ₁ ρ₂ := by
  set d₁ := 1 - ‖ρ₁‖ ^ 2
  set d₂ := 1 - ‖ρ₂‖ ^ 2
  have hd₁ : 0 < d₁ := by dsimp [d₁]; nlinarith [norm_nonneg ρ₁]
  have hd₂ : 0 < d₂ := by dsimp [d₂]; nlinarith [norm_nonneg ρ₂]
  have hden : (d₁ ^ (1 - β) * d₂ ^ β) * (d₂ ^ (1 - β) * d₁ ^ β) = d₁ * d₂ := by
    have h1 : d₁ ^ (1 - β) * d₁ ^ β = d₁ := by rw [← rpow_add hd₁]; norm_num
    have h2 : d₂ ^ β * d₂ ^ (1 - β) = d₂ := by rw [← rpow_add hd₂]; norm_num
    calc (d₁ ^ (1 - β) * d₂ ^ β) * (d₂ ^ (1 - β) * d₁ ^ β)
        = (d₁ ^ (1 - β) * d₁ ^ β) * (d₂ ^ β * d₂ ^ (1 - β)) := by ring
      _ = d₁ * d₂ := by rw [h1, h2]
  have hsub : ‖ρ₂ - ρ₁‖ = ‖ρ₁ - ρ₂‖ := norm_sub_rev ρ₂ ρ₁
  have hd_diff : (‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 = (d₁ - d₂) ^ 2 := by dsimp [d₁, d₂]; ring
  have hd_sum : 2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2 = d₁ + d₂ := by dsimp [d₁, d₂]; ring
  rw [stdWishartQ, stdWishartQ, stdWishartProdExcess, hsub, div_mul_div_comm]
  change (((1 - β) * d₁ + β * d₂ + β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2) *
      ((1 - β) * d₂ + β * d₁ + β * (1 - β) * ‖ρ₁ - ρ₂‖ ^ 2)) /
      ((d₁ ^ (1 - β) * d₂ ^ β) * (d₂ ^ (1 - β) * d₁ ^ β)) = _
  rw [hden, hd_diff, hd_sum]
  change _ = 1 + (β * (1 - β) * (((d₁ - d₂) ^ 2 + (d₁ + d₂) * ‖ρ₁ - ρ₂‖ ^ 2) / (d₁ * d₂)) +
    β ^ 2 * (1 - β) ^ 2 * ‖ρ₁ - ρ₂‖ ^ 4 / (d₁ * d₂))
  field_simp [hd₁.ne', hd₂.ne']; ring

private lemma stdWishartProdExcess_bounds {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {ρ₀ ρ₁ ρ₂ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) (hρ₁ : ‖ρ₁‖ < 1) (hρ₂ : ‖ρ₂‖ < 1)
    (hlb₁ : (1 - ‖ρ₀‖ ^ 2) / 2 ≤ 1 - ‖ρ₁‖ ^ 2) (hlb₂ : (1 - ‖ρ₀‖ ^ 2) / 2 ≤ 1 - ‖ρ₂‖ ^ 2)
    (hδ1 : ‖ρ₁ - ρ₂‖ ^ 2 ≤ 1) :
    0 ≤ stdWishartProdExcess β ρ₁ ρ₂ ∧
      stdWishartProdExcess β ρ₁ ρ₂ ≤ (28 / (1 - ‖ρ₀‖ ^ 2) ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2 := by
  have hd₀ : 0 < 1 - ‖ρ₀‖ ^ 2 := by nlinarith [norm_nonneg ρ₀]
  have hd₁ : 0 < 1 - ‖ρ₁‖ ^ 2 := by nlinarith [norm_nonneg ρ₁]
  have hd₂ : 0 < 1 - ‖ρ₂‖ ^ 2 := by nlinarith [norm_nonneg ρ₂]
  have hd_sum_pos : 0 < 2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2 := by linarith
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hβ_prod_nn : 0 ≤ β * (1 - β) := mul_nonneg hβ₀ h1β
  have hβ_prod_le : β * (1 - β) ≤ 1 := by nlinarith
  refine ⟨by rw [stdWishartProdExcess]; positivity, ?_⟩
  have hdiff_abs : |‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2| ≤ 2 * ‖ρ₁ - ρ₂‖ := by
    have htri := abs_norm_sub_norm_le ρ₁ ρ₂
    have hadd : ‖ρ₁‖ + ‖ρ₂‖ ≤ 2 := by linarith
    rw [show ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2 = (‖ρ₁‖ - ‖ρ₂‖) * (‖ρ₁‖ + ‖ρ₂‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg ρ₁) (norm_nonneg ρ₂))]
    calc |‖ρ₁‖ - ‖ρ₂‖| * (‖ρ₁‖ + ‖ρ₂‖) ≤ ‖ρ₁ - ρ₂‖ * 2 :=
          mul_le_mul htri hadd (add_nonneg (norm_nonneg ρ₁) (norm_nonneg ρ₂)) (norm_nonneg _)
      _ = 2 * ‖ρ₁ - ρ₂‖ := by ring
  have hsq_bd : (‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 ≤ 4 * ‖ρ₁ - ρ₂‖ ^ 2 := by
    rw [← sq_abs (‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2)]
    nlinarith [abs_nonneg (‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2), norm_nonneg (ρ₁ - ρ₂)]
  have hnum_nn : 0 ≤ ((‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 + (2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2) /
      ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2)) := by positivity
  have hnum1 : (‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 + (2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2 ≤
      6 * ‖ρ₁ - ρ₂‖ ^ 2 := by
    have h2 : 2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2 ≤ 2 := by linarith [sq_nonneg ‖ρ₁‖, sq_nonneg ‖ρ₂‖]
    nlinarith [sq_nonneg ‖ρ₁ - ρ₂‖]
  have h4_bd : β ^ 2 * (1 - β) ^ 2 * ‖ρ₁ - ρ₂‖ ^ 4 ≤ ‖ρ₁ - ρ₂‖ ^ 2 := by
    have hβ_sq : β ^ 2 * (1 - β) ^ 2 ≤ 1 := by rw [← mul_pow]; nlinarith
    have h4 : ‖ρ₁ - ρ₂‖ ^ 4 ≤ ‖ρ₁ - ρ₂‖ ^ 2 := by nlinarith [sq_nonneg ‖ρ₁ - ρ₂‖]
    nlinarith [pow_nonneg (norm_nonneg (ρ₁ - ρ₂)) 4]
  have hprod_lb : (1 - ‖ρ₀‖ ^ 2) ^ 2 / 4 ≤ (1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2) := by nlinarith
  rw [stdWishartProdExcess]
  have ht1 : β * (1 - β) *
      (((‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 + (2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2) /
        ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2))) ≤
      (6 * ‖ρ₁ - ρ₂‖ ^ 2) / ((1 - ‖ρ₀‖ ^ 2) ^ 2 / 4) := by
    calc _ ≤ 1 * (((‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) ^ 2 +
            (2 - ‖ρ₁‖ ^ 2 - ‖ρ₂‖ ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2) / ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right hβ_prod_le hnum_nn
      _ ≤ _ := by
          rw [one_mul]
          exact div_le_div₀ (by positivity) hnum1 (by positivity) hprod_lb
  have ht2 : β ^ 2 * (1 - β) ^ 2 * ‖ρ₁ - ρ₂‖ ^ 4 / ((1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2)) ≤
      ‖ρ₁ - ρ₂‖ ^ 2 / ((1 - ‖ρ₀‖ ^ 2) ^ 2 / 4) :=
    div_le_div₀ (sq_nonneg _) h4_bd (by positivity) hprod_lb
  calc _ ≤ (6 * ‖ρ₁ - ρ₂‖ ^ 2) / ((1 - ‖ρ₀‖ ^ 2) ^ 2 / 4) +
          ‖ρ₁ - ρ₂‖ ^ 2 / ((1 - ‖ρ₀‖ ^ 2) ^ 2 / 4) := add_le_add ht1 ht2
    _ = (28 / (1 - ‖ρ₀‖ ^ 2) ^ 2) * ‖ρ₁ - ρ₂‖ ^ 2 := by field_simp [hd₀.ne']; ring

private lemma log_one_add_sub_bound {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.log (1 + t) ∧ t - Real.log (1 + t) ≤ t ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]), ?_⟩
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - u + u ^ 2 / 2
  have hf_hasDeriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt f ((1 + u)⁻¹ - 1 + u) u := fun u hu0 ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
      ((hasDerivAt_id' u).const_add (1 : ℝ)).log (by linarith)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * u) / 2) u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    exact ((h1.sub (hasDerivAt_id' u)).add h2).congr_deriv (by ring)
  have hderiv : ∀ u ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv f u := fun u hu ↦ by
    have hu0 : 0 < u := by simpa using hu
    rw [(hf_hasDeriv u hu0.le).deriv, show (1 + u)⁻¹ - 1 + u = u ^ 2 / (1 + u) by
      field_simp [(by linarith : 1 + u ≠ 0)]; ring]
    positivity
  have hcont : ContinuousOn f (Ici 0) := fun u hu ↦
    (hf_hasDeriv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) := fun u hu ↦
    (hf_hasDeriv u (show 0 < u by simpa using hu).le).differentiableAt.differentiableWithinAt
  have hf0 : f 0 ≤ f t := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
    (le_refl 0) ht ht
  dsimp [f] at hf0
  linarith [Real.log_one]

private lemma abs_exp_neg_sub_one_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |(1 - Real.exp (-t)) - t| ≤ t ^ 2 / 2 := by
  have hexp_ge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h0 : 0 ≤ t - (1 - Real.exp (-t)) := by linarith
  have hbd : t - (1 - Real.exp (-t)) ≤ t ^ 2 / 2 := by
    let f : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)
    have hf_hasDeriv : ∀ u : ℝ, HasDerivAt f (-Real.exp (-u) - (-1 + u)) u := fun u ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_id' u).neg.exp
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) ((0 - 1) + (2 * u) / 2) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
          (by simpa using (hasDerivAt_pow 2 u).div_const 2)
      exact (h1.sub h2).congr_deriv (by ring)
    have hderiv : ∀ u ∈ interior (Ici (0 : ℝ)), deriv f u ≤ 0 := fun u _ ↦ by
      rw [(hf_hasDeriv u).deriv]
      linarith [Real.add_one_le_exp (-u)]
    have hcont : ContinuousOn f (Ici 0) := fun u _ ↦ (hf_hasDeriv u).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) := fun u _ ↦
      (hf_hasDeriv u).differentiableAt.differentiableWithinAt
    have hf0 : f t ≤ f 0 := antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hderiv
      (le_refl 0) ht ht
    dsimp [f] at hf0
    linarith [Real.exp_zero]
  rw [show (1 - Real.exp (-t)) - t = -(t - (1 - Real.exp (-t))) by ring, abs_neg,
    abs_of_nonneg h0]
  exact hbd

private lemma log_cosh_bounds (y : ℝ) :
    0 ≤ Real.log (Real.cosh y) ∧ Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by
  have hy_pos : 0 < Real.exp y := Real.exp_pos y
  have h1 : 1 ≤ Real.cosh y := by
    rw [Real.cosh_eq, Real.exp_neg]
    have h2 : 0 ≤ (Real.exp y - 1) ^ 2 := sq_nonneg _
    have h3 : (Real.exp y)⁻¹ * Real.exp y = 1 := inv_mul_cancel₀ hy_pos.ne'
    have h4 : 2 * Real.exp y ≤ Real.exp y ^ 2 + 1 := by linarith
    have h5 : 2 ≤ Real.exp y + (Real.exp y)⁻¹ := by
      rw [le_iff_lt_or_eq]
      have hmul : 2 * Real.exp y ≤ (Real.exp y + (Real.exp y)⁻¹) * Real.exp y := by
        calc 2 * Real.exp y ≤ Real.exp y ^ 2 + 1 := h4
          _ = (Real.exp y + (Real.exp y)⁻¹) * Real.exp y := by rw [add_mul, h3]; ring
      exact (le_of_mul_le_mul_right hmul hy_pos).lt_or_eq
    linarith
  have hpos : 0 < Real.cosh y := lt_of_lt_of_le zero_lt_one h1
  exact ⟨Real.log_nonneg h1,
    (Real.log_le_log hpos (Real.cosh_le_exp_half_sq y)).trans_eq (Real.log_exp _)⟩

private lemma complex_disk_nhds {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (ρ₀, ρ₀),
      ‖q.1‖ < 1 ∧ ‖q.2‖ < 1 ∧
        (1 - ‖ρ₀‖ ^ 2) / 2 ≤ 1 - ‖q.1‖ ^ 2 ∧
        (1 - ‖ρ₀‖ ^ 2) / 2 ≤ 1 - ‖q.2‖ ^ 2 ∧
        ‖q.1 - q.2‖ ^ 2 ≤ 1 := by
  have hd₀ : 0 < 1 - ‖ρ₀‖ ^ 2 := by nlinarith [norm_nonneg ρ₀]
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (ρ₀, ρ₀), ‖q.1‖ < 1 :=
    IsOpen.mem_nhds (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const) hρ₀
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (ρ₀, ρ₀), ‖q.2‖ < 1 :=
    IsOpen.mem_nhds (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) hρ₀
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (ρ₀, ρ₀), (1 - ‖ρ₀‖ ^ 2) / 2 < 1 - ‖q.1‖ ^ 2 :=
    IsOpen.mem_nhds (isOpen_lt continuous_const
      (continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2))) (half_lt_self hd₀)
  have h4 : ∀ᶠ q : ℂ × ℂ in 𝓝 (ρ₀, ρ₀), (1 - ‖ρ₀‖ ^ 2) / 2 < 1 - ‖q.2‖ ^ 2 :=
    IsOpen.mem_nhds (isOpen_lt continuous_const
      (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))) (half_lt_self hd₀)
  have h5 : ∀ᶠ q : ℂ × ℂ in 𝓝 (ρ₀, ρ₀), ‖q.1 - q.2‖ ^ 2 < 1 :=
    IsOpen.mem_nhds (isOpen_lt (((continuous_fst.sub continuous_snd).norm).pow 2)
      continuous_const) (by simp)
  filter_upwards [h1, h2, h3, h4, h5] with q hq1 hq2 hq3 hq4 hq5
  exact ⟨hq1, hq2, hq3.le, hq4.le, hq5.le⟩

private lemma tendsto_const_mul_norm_sub_sq (K : ℝ) (ρ₀ : ℂ) :
    Tendsto (fun q : ℂ × ℂ ↦ K * ‖q.1 - q.2‖ ^ 2) (𝓝 (ρ₀, ρ₀)) (𝓝 0) := by
  have hc : Continuous (fun q : ℂ × ℂ ↦ K * ‖q.1 - q.2‖ ^ 2) := by fun_prop
  simpa using hc.tendsto (ρ₀, ρ₀)

private lemma tendsto_complex_to_euclidean {L : ℝ} {ρ₀ : ℂ} (v : ℝ) (D : ℂ → ℂ → ℝ)
    (hL : 0 < L) (hρ₀ : ‖ρ₀‖ < 1)
    (hlim : Tendsto (fun q : ℂ × ℂ ↦ (D q.1 q.2 - (2 * v)⁻¹ * mahlC L ρ₀ (q.1 - q.2)) /
        ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0)) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (D (complexEuclideanEquiv.symm p.1) (complexEuclideanEquiv.symm p.2) -
        (2 * v)⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (p.1 - p.2)) /
          ‖p.1 - p.2‖ ^ 2)
      (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 0) := by
  let ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ × ℂ :=
    fun p ↦ (complexEuclideanEquiv.symm p.1, complexEuclideanEquiv.symm p.2)
  have hψ_cont : Continuous ψ :=
    (complexEuclideanEquiv.symm.continuous.comp continuous_fst).prodMk
      (complexEuclideanEquiv.symm.continuous.comp continuous_snd)
  have hψ_lim0 : Tendsto ψ (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀))
      (𝓝 (ρ₀, ρ₀)) := by
    simpa [ψ] using hψ_cont.tendsto (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀)
  have hψ_tend : Tendsto ψ
      (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) := by
    refine tendsto_inf.mpr ⟨hψ_lim0.mono_left inf_le_left, tendsto_principal.mpr ?_⟩
    rw [Filter.eventually_inf_principal]
    exact Eventually.of_forall fun p hp h ↦ hp (complexEuclideanEquiv.symm.injective h)
  refine (hlim.comp hψ_tend).congr fun p ↦ ?_
  dsimp only [Function.comp_def, ψ]
  have hp_sub : p.1 - p.2 =
      complexEuclideanEquiv (complexEuclideanEquiv.symm p.1 - complexEuclideanEquiv.symm p.2) := by
    rw [map_sub, complexEuclideanEquiv.apply_symm_apply, complexEuclideanEquiv.apply_symm_apply]
  have hp_norm : ‖complexEuclideanEquiv.symm p.1 - complexEuclideanEquiv.symm p.2‖ =
      ‖p.1 - p.2‖ := by
    rw [hp_sub, complexEuclideanEquiv.norm_map]
  rw [hp_sub, mahalanobisForm_stdComplexWishartCorrAsympCov_eq hL hρ₀, ← hp_sub, mahlC, hp_norm]

private lemma tendsto_symKL_complex {L : ℝ} (hL : 1 < L) {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun q : ℂ × ℂ ↦
      (densitySymKL volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        (2 * (1 : ℝ))⁻¹ * mahlC L ρ₀ (q.1 - q.2)) / ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0) := by
  have hd₀ : 0 < 1 - ‖ρ₀‖ ^ 2 := by nlinarith [norm_nonneg ρ₀]
  let B : ℂ × ℂ → ℝ := fun q ↦
    (L / 2) *
      (‖q.1 + q.2 - 2 * ρ₀‖ * (‖q.1 + q.2‖ + 2 * ‖ρ₀‖) / ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2)) +
        4 * ‖ρ₀‖ ^ 2 * |(1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2) - (1 - ‖ρ₀‖ ^ 2) ^ 2| /
          ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2) * (1 - ‖ρ₀‖ ^ 2) ^ 2) +
        |((1 - ‖q.1‖ ^ 2) + (1 - ‖q.2‖ ^ 2)) / ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2)) -
          2 / (1 - ‖ρ₀‖ ^ 2)|)
  have hB_cont : ContinuousAt B (ρ₀, ρ₀) := by
    dsimp [B]
    have hden1 : (1 - ‖ρ₀‖ ^ 2) * (1 - ‖ρ₀‖ ^ 2) ≠ 0 := (mul_pos hd₀ hd₀).ne'
    have hden2 : (1 - ‖ρ₀‖ ^ 2) * (1 - ‖ρ₀‖ ^ 2) * (1 - ‖ρ₀‖ ^ 2) ^ 2 ≠ 0 :=
      (mul_pos (mul_pos hd₀ hd₀) (sq_pos_of_pos hd₀)).ne'
    have hd0_ne : 1 - ‖ρ₀‖ ^ 2 ≠ 0 := hd₀.ne'
    fun_prop (disch := assumption)
  have hB0 : B (ρ₀, ρ₀) = 0 := by
    dsimp [B]
    have h1 : ρ₀ + ρ₀ - 2 * ρ₀ = 0 := by ring
    have h2 : (1 - ‖ρ₀‖ ^ 2) * (1 - ‖ρ₀‖ ^ 2) - (1 - ‖ρ₀‖ ^ 2) ^ 2 = 0 := by ring
    have h3 : (1 - ‖ρ₀‖ ^ 2 + (1 - ‖ρ₀‖ ^ 2)) / ((1 - ‖ρ₀‖ ^ 2) * (1 - ‖ρ₀‖ ^ 2)) -
        2 / (1 - ‖ρ₀‖ ^ 2) = 0 := by field_simp [hd₀.ne']; ring
    rw [h1, h2, h3]; simp
  have hB_lim : Tendsto B (𝓝 (ρ₀, ρ₀)) (𝓝 0) := hB0 ▸ hB_cont.tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hB_lim.mono_left inf_le_left)
  rw [Filter.eventually_inf_principal]
  filter_upwards [complex_disk_nhds hρ₀] with q ⟨hq1, hq2, _, _, _⟩ hqne
  set δ := q.1 - q.2
  set d₁ := 1 - ‖q.1‖ ^ 2
  set d₂ := 1 - ‖q.2‖ ^ 2
  set d₀ := 1 - ‖ρ₀‖ ^ 2
  have hd₁ : 0 < d₁ := by dsimp [d₁]; nlinarith [norm_nonneg q.1]
  have hd₂ : 0 < d₂ := by dsimp [d₂]; nlinarith [norm_nonneg q.2]
  have hδ : 0 < ‖δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqne)
  have hdiff_sq : ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2 = (star (q.1 + q.2) * δ).re := by
    have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hn q.1, hn q.2]; simp [δ, RCLike.star_def]; ring
  have hdecomp : (densitySymKL volume
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
      (2 * (1 : ℝ))⁻¹ * mahlC L ρ₀ δ) / ‖δ‖ ^ 2 =
      (L / 2) *
        (((((star (q.1 + q.2) * δ).re) ^ 2 - (2 * (star ρ₀ * δ).re) ^ 2) / ‖δ‖ ^ 2) / (d₁ * d₂) +
          (4 * ((star ρ₀ * δ).re) ^ 2 / ‖δ‖ ^ 2) * (1 / (d₁ * d₂) - 1 / d₀ ^ 2) +
          ((d₁ + d₂) / (d₁ * d₂) - 2 / d₀)) := by
    rw [densitySymKL_scaledComplexWishart2_corrCovMatrix2_one_eq hL hq1 hq2, hdiff_sq, mahlC,
      show 2 - ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2 = d₁ + d₂ by dsimp [d₁, d₂]; ring]
    change (((L / 2) * (((star (q.1 + q.2) * δ).re ^ 2 + (d₁ + d₂) * ‖δ‖ ^ 2) / (d₁ * d₂)) -
        (2 * (1 : ℝ))⁻¹ * ((2 * L / d₀ ^ 2) * (‖δ‖ ^ 2 * d₀ + 2 * (star ρ₀ * δ).re ^ 2))) /
          ‖δ‖ ^ 2) = _
    field_simp [hδ.ne', hd₁.ne', hd₂.ne', hd₀.ne']; ring
  have hterm1 :
      |((((star (q.1 + q.2) * δ).re) ^ 2 - (2 * (star ρ₀ * δ).re) ^ 2) / ‖δ‖ ^ 2) / (d₁ * d₂)| ≤
        ‖q.1 + q.2 - 2 * ρ₀‖ * (‖q.1 + q.2‖ + 2 * ‖ρ₀‖) / (d₁ * d₂) := by
    have hsq : ((star (q.1 + q.2) * δ).re) ^ 2 - (2 * (star ρ₀ * δ).re) ^ 2 =
        (star (q.1 + q.2 - 2 * ρ₀) * δ).re * (star (q.1 + q.2 + 2 * ρ₀) * δ).re := by
      simp [RCLike.star_def, Complex.mul_re]; ring
    rw [abs_div, abs_of_pos (mul_pos hd₁ hd₂)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hd₁ hd₂).le
    rw [abs_div, abs_of_pos (sq_pos_of_pos hδ), hsq, abs_mul, div_le_iff₀ (sq_pos_of_pos hδ)]
    have hc1 : |(star (q.1 + q.2 - 2 * ρ₀) * δ).re| ≤ ‖q.1 + q.2 - 2 * ρ₀‖ * ‖δ‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hc2 : |(star (q.1 + q.2 + 2 * ρ₀) * δ).re| ≤ (‖q.1 + q.2‖ + 2 * ‖ρ₀‖) * ‖δ‖ := by
      calc |(star (q.1 + q.2 + 2 * ρ₀) * δ).re|
          ≤ ‖q.1 + q.2 + 2 * ρ₀‖ * ‖δ‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
        _ ≤ (‖q.1 + q.2‖ + ‖2 * ρ₀‖) * ‖δ‖ :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) hδ.le
        _ = (‖q.1 + q.2‖ + 2 * ‖ρ₀‖) * ‖δ‖ := by rw [norm_mul]; norm_num
    calc _ ≤ (‖q.1 + q.2 - 2 * ρ₀‖ * ‖δ‖) * ((‖q.1 + q.2‖ + 2 * ‖ρ₀‖) * ‖δ‖) :=
          mul_le_mul hc1 hc2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hterm2 :
      |(4 * ((star ρ₀ * δ).re) ^ 2 / ‖δ‖ ^ 2) * (1 / (d₁ * d₂) - 1 / d₀ ^ 2)| ≤
        4 * ‖ρ₀‖ ^ 2 * |d₁ * d₂ - d₀ ^ 2| / (d₁ * d₂ * d₀ ^ 2) := by
    have hca : |(star ρ₀ * δ).re| ≤ ‖ρ₀‖ * ‖δ‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hsq : (star ρ₀ * δ).re ^ 2 ≤ ‖ρ₀‖ ^ 2 * ‖δ‖ ^ 2 := by
      rw [← sq_abs ((star ρ₀ * δ).re)]
      nlinarith [abs_nonneg (star ρ₀ * δ).re, mul_nonneg (norm_nonneg ρ₀) hδ.le]
    have hrat : 4 * (star ρ₀ * δ).re ^ 2 / ‖δ‖ ^ 2 ≤ 4 * ‖ρ₀‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)
    have hinv : |1 / (d₁ * d₂) - 1 / d₀ ^ 2| = |d₁ * d₂ - d₀ ^ 2| / (d₁ * d₂ * d₀ ^ 2) := by
      rw [show 1 / (d₁ * d₂) - 1 / d₀ ^ 2 = -(d₁ * d₂ - d₀ ^ 2) / (d₁ * d₂ * d₀ ^ 2) by
        field_simp [hd₁.ne', hd₂.ne', hd₀.ne']; ring,
        abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hd₁ hd₂) (sq_pos_of_pos hd₀))]
    rw [abs_mul, abs_of_nonneg (by positivity), hinv]
    calc _ ≤ (4 * ‖ρ₀‖ ^ 2) * (|d₁ * d₂ - d₀ ^ 2| / (d₁ * d₂ * d₀ ^ 2)) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = _ := by ring
  rw [Real.norm_eq_abs, sub_zero, hdecomp, abs_mul, abs_of_pos (by linarith : 0 < L / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) (le_refl _))

/-- **Multivariate quadratic-remainder expansion of `densitySymKL`** for standardized complex
Wishart densities across the entire open unit disk $\mathbb{D}$ (including $\rho_0 = 0$). -/
theorem tendsto_densitySymKL_scaledComplexWishart2_sub_mahalanobis {L : ℝ} (hL : 1 < L)
    {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (densitySymKL volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
        (2 * (1 : ℝ))⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (p.1 - p.2)) /
          ‖p.1 - p.2‖ ^ 2)
      (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 0) :=
  tendsto_complex_to_euclidean 1
    (fun a b ↦ densitySymKL volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hρ₀ (tendsto_symKL_complex hL hρ₀)

private lemma renyi_scalar_error_bound {β L E x₁ x₂ R δ_sq C₀ B_R : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL0 : 0 < L) (hδ_pos : 0 < δ_sq)
    (hx₁_nn : 0 ≤ x₁) (hx₂_nn : 0 ≤ x₂) (hE_nn : 0 ≤ E) (hR_nn : 0 ≤ R)
    (hprod_log : x₁ + x₂ = L * Real.log (1 + E))
    (hE_bd : E ≤ C₀ * δ_sq) (hR_bd : R ≤ B_R * δ_sq ^ 2) :
    |((L / (2 * (1 - β))) * Real.log (1 + E) -
          (1 / (1 - β)) * Real.log (Real.cosh ((x₁ - x₂) / 2)) -
        ((L / (2 * (1 - β))) * E - (L * β ^ 2 * (1 - β) / 2) * R)) / δ_sq| ≤
      ((L / (2 * (1 - β))) * (C₀ ^ 2 / 2) +
        (L * β ^ 2 * (1 - β) / 2) * B_R +
        (1 / (1 - β)) * (L ^ 2 * C₀ ^ 2 / 8)) * δ_sq := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  obtain ⟨hlog_nn, hlog_bd⟩ := log_one_add_sub_bound hE_nn
  obtain ⟨hcosh_nn, hcosh_half⟩ := log_cosh_bounds ((x₁ - x₂) / 2)
  have hlog_le : Real.log (1 + E) ≤ E := by linarith
  have habs_x : |x₁ - x₂| ≤ L * E := by
    have hsum_le : |x₁ - x₂| ≤ x₁ + x₂ := by
      rcases le_total x₂ x₁ with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    exact hsum_le.trans (hprod_log.trans_le (mul_le_mul_of_nonneg_left hlog_le hL0.le))
  have hcosh_bd : Real.log (Real.cosh ((x₁ - x₂) / 2)) ≤ L ^ 2 * E ^ 2 / 8 := by
    have hsq_le : (x₁ - x₂) ^ 2 ≤ (L * E) ^ 2 := by
      rw [← sq_abs (x₁ - x₂)]; nlinarith [abs_nonneg (x₁ - x₂)]
    linarith
  have hE_sq : E ^ 2 ≤ C₀ ^ 2 * δ_sq ^ 2 := by
    calc E ^ 2 ≤ (C₀ * δ_sq) ^ 2 := by nlinarith
      _ = C₀ ^ 2 * δ_sq ^ 2 := by ring
  rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
  set L_log := E - Real.log (1 + E)
  set C_log := Real.log (Real.cosh ((x₁ - x₂) / 2))
  have hlin : (L / (2 * (1 - β))) * Real.log (1 + E) - (1 / (1 - β)) * C_log -
      ((L / (2 * (1 - β))) * E - (L * β ^ 2 * (1 - β) / 2) * R) =
      -((L / (2 * (1 - β))) * L_log) + (L * β ^ 2 * (1 - β) / 2) * R +
        -((1 / (1 - β)) * C_log) := by
    dsimp only [L_log]; ring
  rw [hlin]
  have hc1 : 0 ≤ L / (2 * (1 - β)) := by positivity
  have hc2 : 0 ≤ L * β ^ 2 * (1 - β) / 2 := by positivity
  have hc3 : 0 ≤ 1 / (1 - β) := by positivity
  have hb1 : (L / (2 * (1 - β))) * L_log ≤ (L / (2 * (1 - β))) * (C₀ ^ 2 / 2) * δ_sq ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (hlog_bd.trans (show E ^ 2 / 2 ≤ C₀ ^ 2 * δ_sq ^ 2 / 2 by linarith)) hc1).trans_eq (by ring)
  have hb2 : (L * β ^ 2 * (1 - β) / 2) * R ≤ (L * β ^ 2 * (1 - β) / 2) * B_R * δ_sq ^ 2 :=
    (mul_le_mul_of_nonneg_left hR_bd hc2).trans_eq (by ring)
  have hb3 : (1 / (1 - β)) * C_log ≤ (1 / (1 - β)) * (L ^ 2 * C₀ ^ 2 / 8) * δ_sq ^ 2 :=
    (mul_le_mul_of_nonneg_left (hcosh_bd.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_sq (sq_nonneg L)) (by norm_num)))
      hc3).trans_eq (by ring)
  calc |-(L / (2 * (1 - β)) * L_log) + L * β ^ 2 * (1 - β) / 2 * R + -(1 / (1 - β) * C_log)|
      ≤ (L / (2 * (1 - β))) * L_log + (L * β ^ 2 * (1 - β) / 2) * R + (1 / (1 - β)) * C_log := by
          refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans_eq ?_
          rw [abs_neg, abs_neg, abs_of_nonneg (mul_nonneg hc1 hlog_nn),
            abs_of_nonneg (mul_nonneg hc2 hR_nn), abs_of_nonneg (mul_nonneg hc3 hcosh_nn)]
    _ ≤ _ := add_le_add (add_le_add hb1 hb2) hb3
    _ = _ := by ring

private lemma renyi_sub_symKL_bound {β L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 1 < L)
    {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) {q : ℂ × ℂ}
    (hq1 : ‖q.1‖ < 1) (hq2 : ‖q.2‖ < 1)
    (hlb1 : (1 - ‖ρ₀‖ ^ 2) / 2 ≤ 1 - ‖q.1‖ ^ 2)
    (hlb2 : (1 - ‖ρ₀‖ ^ 2) / 2 ≤ 1 - ‖q.2‖ ^ 2)
    (hδ1 : ‖q.1 - q.2‖ ^ 2 ≤ 1) (hqne : q.1 ≠ q.2) :
    |(densitySymRenyi volume β
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        β * densitySymKL volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2))) / ‖q.1 - q.2‖ ^ 2| ≤
      ((L / (2 * (1 - β))) * ((28 / (1 - ‖ρ₀‖ ^ 2) ^ 2) ^ 2 / 2) +
        (L * β ^ 2 * (1 - β) / 2) * (4 / (1 - ‖ρ₀‖ ^ 2) ^ 2) +
        (1 / (1 - β)) * (L ^ 2 * (28 / (1 - ‖ρ₀‖ ^ 2) ^ 2) ^ 2 / 8)) * ‖q.1 - q.2‖ ^ 2 := by
  have hd₀ : 0 < 1 - ‖ρ₀‖ ^ 2 := by nlinarith [norm_nonneg ρ₀]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hL0 : 0 < L := by linarith
  have hδ_pos : 0 < ‖q.1 - q.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqne))
  have hQ₁_ge : 1 ≤ stdWishartQ β q.1 q.2 := one_le_stdWishartQ hβ₀.le hβ₁.le hq1 hq2
  have hQ₂_ge : 1 ≤ stdWishartQ β q.2 q.1 := one_le_stdWishartQ hβ₀.le hβ₁.le hq2 hq1
  obtain ⟨hE_nn, hE_bd⟩ := stdWishartProdExcess_bounds hβ₀.le hβ₁.le hρ₀ hq1 hq2 hlb1 hlb2 hδ1
  let x₁ := L * Real.log (stdWishartQ β q.1 q.2)
  let x₂ := L * Real.log (stdWishartQ β q.2 q.1)
  have hprod_log : x₁ + x₂ = L * Real.log (1 + stdWishartProdExcess β q.1 q.2) := by
    dsimp only [x₁, x₂]
    rw [← mul_add, ← Real.log_mul (lt_of_lt_of_le zero_lt_one hQ₁_ge).ne'
      (lt_of_lt_of_le zero_lt_one hQ₂_ge).ne', stdWishartQ_mul_swap_eq hq1 hq2]
  have hrenyi_eq : densitySymRenyi volume β
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) =
      (L / (2 * (1 - β))) * Real.log (1 + stdWishartProdExcess β q.1 q.2) -
        (1 / (1 - β)) * Real.log (Real.cosh ((x₁ - x₂) / 2)) := by
    have haff1 : densityPowerAffinity volume β
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) = Real.exp (-x₁) := by
      rw [densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq hβ₀.le hβ₁.le hL hq1 hq2]
      change (stdWishartQ β q.1 q.2) ^ (-L) = _
      rw [rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hQ₁_ge)]
      dsimp only [x₁]; congr 1; ring
    have haff2 : densityPowerAffinity volume β
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1)) = Real.exp (-x₂) := by
      rw [densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq hβ₀.le hβ₁.le hL hq2 hq1]
      change (stdWishartQ β q.2 q.1) ^ (-L) = _
      rw [rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hQ₂_ge)]
      dsimp only [x₂]; congr 1; ring
    have hcosh_id : (1 / 2 : ℝ) * (Real.exp (-x₁) + Real.exp (-x₂)) =
        Real.exp (-(x₁ + x₂) / 2) * Real.cosh ((x₁ - x₂) / 2) := by
      rw [Real.cosh_eq]
      have he1 : Real.exp (-(x₁ + x₂) / 2) * Real.exp ((x₁ - x₂) / 2) = Real.exp (-x₂) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(x₁ + x₂) / 2) * Real.exp (-((x₁ - x₂) / 2)) = Real.exp (-x₁) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 / 2 : ℝ) * (Real.exp (-x₁) + Real.exp (-x₂))
          = (Real.exp (-(x₁ + x₂) / 2) * Real.exp ((x₁ - x₂) / 2) +
              Real.exp (-(x₁ + x₂) / 2) * Real.exp (-((x₁ - x₂) / 2))) / 2 := by
                rw [he1, he2]; ring
        _ = Real.exp (-(x₁ + x₂) / 2) * ((Real.exp ((x₁ - x₂) / 2) +
              Real.exp (-((x₁ - x₂) / 2))) / 2) := by ring
    rw [densitySymRenyi_def, haff1, haff2, hcosh_id,
      Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, hprod_log]
    field_simp [(by linarith : β - 1 ≠ 0), h1β.ne']; ring
  have hKL_rel : β * densitySymKL volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) =
      (L / (2 * (1 - β))) * stdWishartProdExcess β q.1 q.2 -
        (L * β ^ 2 * (1 - β) / 2) *
          (‖q.1 - q.2‖ ^ 4 / ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2))) := by
    rw [densitySymKL_scaledComplexWishart2_corrCovMatrix2_one_eq hL hq1 hq2, stdWishartProdExcess]
    have h1 : 0 < 1 - ‖q.1‖ ^ 2 := by nlinarith [norm_nonneg q.1]
    have h2 : 0 < 1 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
    field_simp [h1β.ne', (mul_pos h1 h2).ne']; ring
  have hR_bd : ‖q.1 - q.2‖ ^ 4 / ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2)) ≤
      (4 / (1 - ‖ρ₀‖ ^ 2) ^ 2) * (‖q.1 - q.2‖ ^ 2) ^ 2 := by
    have hprod_lb : (1 - ‖ρ₀‖ ^ 2) ^ 2 / 4 ≤ (1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2) := by nlinarith
    calc ‖q.1 - q.2‖ ^ 4 / ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2))
        ≤ ‖q.1 - q.2‖ ^ 4 / ((1 - ‖ρ₀‖ ^ 2) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_lb
      _ = (4 / (1 - ‖ρ₀‖ ^ 2) ^ 2) * (‖q.1 - q.2‖ ^ 2) ^ 2 := by field_simp [hd₀.ne']
  have hR_nn : 0 ≤ ‖q.1 - q.2‖ ^ 4 / ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2)) := by
    have h1 : 0 < 1 - ‖q.1‖ ^ 2 := by nlinarith [norm_nonneg q.1]
    have h2 : 0 < 1 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
    positivity
  rw [hrenyi_eq, hKL_rel]
  exact renyi_scalar_error_bound hβ₀ hβ₁ hL0 hδ_pos
    (mul_nonneg hL0.le (Real.log_nonneg hQ₁_ge))
    (mul_nonneg hL0.le (Real.log_nonneg hQ₂_ge))
    hE_nn hR_nn hprod_log hE_bd hR_bd

private lemma tendsto_symRenyi_complex {β L : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 1 < L)
    {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun q : ℂ × ℂ ↦
      (densitySymRenyi volume β
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        (2 * β⁻¹)⁻¹ * mahlC L ρ₀ (q.1 - q.2)) / ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0) := by
  have hKL := tendsto_symKL_complex hL hρ₀
  let K : ℝ := (L / (2 * (1 - β))) * ((28 / (1 - ‖ρ₀‖ ^ 2) ^ 2) ^ 2 / 2) +
    (L * β ^ 2 * (1 - β) / 2) * (4 / (1 - ‖ρ₀‖ ^ 2) ^ 2) +
    (1 / (1 - β)) * (L ^ 2 * (28 / (1 - ‖ρ₀‖ ^ 2) ^ 2) ^ 2 / 8)
  have hdiff_tend : Tendsto (fun q : ℂ × ℂ ↦
      (densitySymRenyi volume β
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        β * densitySymKL volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2))) / ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_mul_norm_sub_sq K ρ₀).mono_left inf_le_left)
    rw [Filter.eventually_inf_principal]
    filter_upwards [complex_disk_nhds hρ₀] with q ⟨hq1, hq2, hlb1, hlb2, hδ1⟩ hqne
    rw [Real.norm_eq_abs, sub_zero]
    exact renyi_sub_symKL_bound hβ₀ hβ₁ hL hρ₀ hq1 hq2 hlb1 hlb2 hδ1 hqne
  have hsum := hdiff_tend.add (hKL.const_mul β)
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr fun q ↦ ?_
  have hβ_inv : (2 * β⁻¹)⁻¹ = β * (2 * (1 : ℝ))⁻¹ := by field_simp [hβ₀.ne']
  change _ = _
  rw [hβ_inv]; ring

/-- **Multivariate quadratic-remainder expansion of `densitySymRenyi`** of order $\beta \in (0, 1)$
for standardized complex Wishart densities across the entire open unit disk $\mathbb{D}$
(including $\rho_0 = 0$). -/
theorem tendsto_densitySymRenyi_scaledComplexWishart2_sub_mahalanobis {β L : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 1 < L) {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (densitySymRenyi volume β
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
        (2 * β⁻¹)⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (p.1 - p.2)) /
          ‖p.1 - p.2‖ ^ 2)
      (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 0) :=
  tendsto_complex_to_euclidean β⁻¹
    (fun a b ↦ densitySymRenyi volume β
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hρ₀ (tendsto_symRenyi_complex hβ₀ hβ₁ hL hρ₀)

private lemma tendsto_bhattacharyya_complex {L : ℝ} (hL : 1 < L) {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun q : ℂ × ℂ ↦
      (densityBhattacharyya volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        (2 * (4 : ℝ))⁻¹ * mahlC L ρ₀ (q.1 - q.2)) / ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0) := by
  have hR := (tendsto_symRenyi_complex (β := 1 / 2) (by norm_num) (by norm_num) hL hρ₀).const_mul
    (1 / 2 : ℝ)
  rw [mul_zero] at hR
  refine hR.congr fun q ↦ ?_
  have h2 : 2 * densityBhattacharyya volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) =
      densitySymRenyi volume (1 / 2)
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) :=
    two_mul_densityBhattacharyya_eq_densitySymRenyi_half
      (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L _))
      (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L _))
  change (1 / 2 : ℝ) * _ = _
  rw [← h2]; norm_num; ring

/-- **Multivariate quadratic-remainder expansion of `densityBhattacharyya`** for standardized
complex Wishart densities across the entire open unit disk $\mathbb{D}$ (including $\rho_0 = 0$). -/
theorem tendsto_densityBhattacharyya_scaledComplexWishart2_sub_mahalanobis {L : ℝ} (hL : 1 < L)
    {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (densityBhattacharyya volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
        (2 * (4 : ℝ))⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (p.1 - p.2)) /
          ‖p.1 - p.2‖ ^ 2)
      (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 0) :=
  tendsto_complex_to_euclidean 4
    (fun a b ↦ densityBhattacharyya volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hρ₀ (tendsto_bhattacharyya_complex hL hρ₀)

private lemma tendsto_hellinger_complex {L : ℝ} (hL : 1 < L) {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun q : ℂ × ℂ ↦
      (densityHellingerContrast volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        (2 * (4 : ℝ))⁻¹ * mahlC L ρ₀ (q.1 - q.2)) / ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0) := by
  have hBA := tendsto_bhattacharyya_complex hL hρ₀
  let K : ℝ := (2 * (4 : ℝ))⁻¹ * ((2 * L / (1 - ‖ρ₀‖ ^ 2) ^ 2) * 3) + 1
  have hBA_lim := hBA.eventually (Metric.ball_mem_nhds 0 one_pos)
  rw [Filter.eventually_inf_principal] at hBA_lim
  have hdiff_tend : Tendsto (fun q : ℂ × ℂ ↦
      (densityHellingerContrast volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) -
        densityBhattacharyya volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2))) / ‖q.1 - q.2‖ ^ 2)
      (𝓝 (ρ₀, ρ₀) ⊓ 𝓟 {q : ℂ × ℂ | q.1 ≠ q.2}) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_mul_norm_sub_sq (K ^ 2 / 2) ρ₀).mono_left inf_le_left)
    rw [Filter.eventually_inf_principal]
    filter_upwards [complex_disk_nhds hρ₀, hBA_lim] with q ⟨hq1, hq2, _, _, _⟩ hba hqne
    have hδ_pos : 0 < ‖q.1 - q.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqne))
    set t := densityBhattacharyya volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2))
    have ht_nn : 0 ≤ t := densityBhattacharyya_nonneg
      (isProbDensity_scaledComplexWishart2PDFReal hL
        ((posDef_corrCovMatrix2_iff 1 1 q.1).mpr ⟨zero_lt_one, zero_lt_one, hq1⟩))
      (isProbDensity_scaledComplexWishart2PDFReal hL
        ((posDef_corrCovMatrix2_iff 1 1 q.2).mpr ⟨zero_lt_one, zero_lt_one, hq2⟩))
    have haff_pos : 0 < ∫ x, √(scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1) x *
        scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2) x) := by
      rw [← densityPowerAffinity_half_eq_integral_sqrt
        (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L _))
        (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L _)),
        densityPowerAffinity_scaledComplexWishart2_corrCovMatrix2_one_eq
          (by norm_num) (by norm_num) hL hq1 hq2]
      exact rpow_pos_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_stdWishartQ (by norm_num) (by norm_num) hq1 hq2)) _
    have hH_eq : densityHellingerContrast volume
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.1))
        (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 q.2)) = 1 - Real.exp (-t) := by
      dsimp [t]
      rw [densityHellingerContrast_def, densityBhattacharyya_def, neg_neg, Real.exp_log haff_pos]
    have ht_bd : t ≤ K * ‖q.1 - q.2‖ ^ 2 := by
      have hdist := hba hqne
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ_pos, div_lt_iff₀ hδ_pos, one_mul] at hdist
      have hsub_le := (abs_lt.mp hdist).2
      have hmahl_le : mahlC L ρ₀ (q.1 - q.2) ≤
          (2 * L / (1 - ‖ρ₀‖ ^ 2) ^ 2) * 3 * ‖q.1 - q.2‖ ^ 2 := by
        rw [mahlC]
        have hcs : (star ρ₀ * (q.1 - q.2)).re ^ 2 ≤ ‖ρ₀‖ ^ 2 * ‖q.1 - q.2‖ ^ 2 := by
          have h1 := (Complex.abs_re_le_norm (star ρ₀ * (q.1 - q.2))).trans_eq
            (by rw [norm_mul, norm_star])
          rw [← sq_abs ((star ρ₀ * (q.1 - q.2)).re)]
          nlinarith [abs_nonneg (star ρ₀ * (q.1 - q.2)).re,
            mul_nonneg (norm_nonneg ρ₀) (norm_nonneg (q.1 - q.2))]
        have hinner : ‖q.1 - q.2‖ ^ 2 * (1 - ‖ρ₀‖ ^ 2) + 2 * (star ρ₀ * (q.1 - q.2)).re ^ 2 ≤
            3 * ‖q.1 - q.2‖ ^ 2 := by
          have hρ_sq : ‖ρ₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ρ₀]
          nlinarith
        exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
      dsimp [K]; linarith
    rw [Real.norm_eq_abs, sub_zero, hH_eq, abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
    calc |(1 - Real.exp (-t)) - t| ≤ t ^ 2 / 2 := abs_exp_neg_sub_one_sub_le ht_nn
      _ ≤ (K * ‖q.1 - q.2‖ ^ 2) ^ 2 / 2 := by nlinarith [ht_nn, ht_bd]
      _ = (K ^ 2 / 2) * ‖q.1 - q.2‖ ^ 2 * ‖q.1 - q.2‖ ^ 2 := by ring
  have hsum := hdiff_tend.add hBA
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring

/-- **Multivariate quadratic-remainder expansion of `densityHellingerContrast`** for standardized
complex Wishart densities across the entire open unit disk $\mathbb{D}$ (including $\rho_0 = 0$). -/
theorem tendsto_densityHellingerContrast_scaledComplexWishart2_sub_mahalanobis {L : ℝ} (hL : 1 < L)
    {ρ₀ : ℂ} (hρ₀ : ‖ρ₀‖ < 1) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (densityHellingerContrast volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
        (2 * (4 : ℝ))⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov L ρ₀) (p.1 - p.2)) /
          ‖p.1 - p.2‖ ^ 2)
      (𝓝 (complexEuclideanEquiv ρ₀, complexEuclideanEquiv ρ₀) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 0) :=
  tendsto_complex_to_euclidean 4
    (fun a b ↦ densityHellingerContrast volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hρ₀ (tendsto_hellinger_complex hL hρ₀)

end MultivariateQuadraticExpansions

/-! ### Section 4: Signed-Real Univariate Limits and Isotropic/Anisotropic Witnesses -/

private lemma tendsto_ofReal_div_sq_of_sub_mahalanobis {L r₀ : ℝ} (v : ℝ) (D : ℂ → ℂ → ℝ)
    (hL : 0 < L) (hr₀ : |r₀| < 1) (hv : v ≠ 0)
    (hlim : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (D (complexEuclideanEquiv.symm p.1) (complexEuclideanEquiv.symm p.2) -
        (2 * v)⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov L (r₀ : ℂ)) (p.1 - p.2)) /
          ‖p.1 - p.2‖ ^ 2)
      (𝓝 (complexEuclideanEquiv (r₀ : ℂ), complexEuclideanEquiv (r₀ : ℂ)) ⊓ 𝓟 {p | p.1 ≠ p.2})
      (𝓝 0)) :
    Tendsto (fun q : ℝ × ℝ ↦ D (q.1 : ℂ) (q.2 : ℂ) / (q.1 - q.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {q : ℝ × ℝ | q.1 ≠ q.2})
      (𝓝 (1 / (2 * v * stdRealWishartCorrAsympVar L r₀))) := by
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (complexEuclideanEquiv (q.1 : ℂ), complexEuclideanEquiv (q.2 : ℂ))
  have hφ_cont : Continuous φ :=
    (complexEuclideanEquiv.continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).prodMk
      (complexEuclideanEquiv.continuous.comp (Complex.continuous_ofReal.comp continuous_snd))
  have hφ_lim0 : Tendsto φ (𝓝 (r₀, r₀))
      (𝓝 (complexEuclideanEquiv (r₀ : ℂ), complexEuclideanEquiv (r₀ : ℂ))) := by
    simpa [φ] using hφ_cont.tendsto (r₀, r₀)
  have hφ_tend : Tendsto φ (𝓝 (r₀, r₀) ⊓ 𝓟 {q : ℝ × ℝ | q.1 ≠ q.2})
      (𝓝 (complexEuclideanEquiv (r₀ : ℂ), complexEuclideanEquiv (r₀ : ℂ)) ⊓ 𝓟 {p | p.1 ≠ p.2}) := by
    refine tendsto_inf.mpr ⟨hφ_lim0.mono_left inf_le_left, tendsto_principal.mpr ?_⟩
    rw [Filter.eventually_inf_principal]
    exact Eventually.of_forall fun q hq h ↦
      hq (Complex.ofReal_injective (complexEuclideanEquiv.injective h))
  have hsub := hlim.comp hφ_tend
  have hconst : (2 * v)⁻¹ * stdRealWishartCorrFisherInfo L r₀ =
      1 / (2 * v * stdRealWishartCorrAsympVar L r₀) := by
    have hvar_pos := stdRealWishartCorrAsympVar_pos hL hr₀
    have hmul := stdRealWishartCorrFisherInfo_mul_asympVar hL hr₀
    field_simp [hv, hvar_pos.ne']
    linarith
  have hadd := hsub.add (tendsto_const_nhds (x := 1 / (2 * v * stdRealWishartCorrAsympVar L r₀)))
  rw [zero_add] at hadd
  refine Tendsto.congr' ?_ hadd
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  exact Eventually.of_forall fun q hq ↦ by
    dsimp only [Function.comp_def, φ]
    rw [complexEuclideanEquiv.symm_apply_apply, complexEuclideanEquiv.symm_apply_apply]
    have hdiff : complexEuclideanEquiv (q.1 : ℂ) - complexEuclideanEquiv (q.2 : ℂ) =
        complexEuclideanEquiv ((q.1 - q.2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, map_sub]
    have hnorm : ‖complexEuclideanEquiv ((q.1 - q.2 : ℝ) : ℂ)‖ ^ 2 = (q.1 - q.2) ^ 2 := by
      rw [complexEuclideanEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hdiff, mahalanobisForm_stdComplexWishartCorrAsympCov_ofReal hL hr₀ (q.1 - q.2), hnorm,
      ← hconst]
    generalize hsq_def : (q.1 - q.2) ^ 2 = sq_q
    have hsq_ne : sq_q ≠ 0 := hsq_def ▸ pow_ne_zero 2 (sub_ne_zero.mpr hq)
    field_simp [hsq_ne]; ring

/-- Signed-real univariate quadratic limit of `densitySymKL` across $(-1, 1)$ (including
$r_0 = 0$). -/
theorem tendsto_densitySymKL_scaledComplexWishart2_ofReal_div_sq {L r₀ : ℝ} (hL : 1 < L)
    (hr₀ : |r₀| < 1) :
    Tendsto (fun q : ℝ × ℝ ↦
      densitySymKL volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.1 : ℂ)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.2 : ℂ))) / (q.1 - q.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {q : ℝ × ℝ | q.1 ≠ q.2})
      (𝓝 (1 / (2 * (1 : ℝ) * stdRealWishartCorrAsympVar L r₀))) :=
  tendsto_ofReal_div_sq_of_sub_mahalanobis 1
    (fun a b ↦ densitySymKL volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hr₀ one_ne_zero
    (tendsto_densitySymKL_scaledComplexWishart2_sub_mahalanobis hL
      (show ‖(r₀ : ℂ)‖ < 1 by simpa [Complex.norm_real] using hr₀))

/-- Signed-real univariate quadratic limit of `densitySymRenyi` of order $\beta \in (0, 1)$ across
$(-1, 1)$ (including $r_0 = 0$). -/
theorem tendsto_densitySymRenyi_scaledComplexWishart2_ofReal_div_sq {β L r₀ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 1 < L) (hr₀ : |r₀| < 1) :
    Tendsto (fun q : ℝ × ℝ ↦
      densitySymRenyi volume β
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.1 : ℂ)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.2 : ℂ))) / (q.1 - q.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {q : ℝ × ℝ | q.1 ≠ q.2})
      (𝓝 (1 / (2 * β⁻¹ * stdRealWishartCorrAsympVar L r₀))) :=
  tendsto_ofReal_div_sq_of_sub_mahalanobis β⁻¹
    (fun a b ↦ densitySymRenyi volume β
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hr₀ (inv_ne_zero hβ₀.ne')
    (tendsto_densitySymRenyi_scaledComplexWishart2_sub_mahalanobis hβ₀ hβ₁ hL
      (show ‖(r₀ : ℂ)‖ < 1 by simpa [Complex.norm_real] using hr₀))

/-- Signed-real univariate quadratic limit of `densityBhattacharyya` across $(-1, 1)$ (including
$r_0 = 0$). -/
theorem tendsto_densityBhattacharyya_scaledComplexWishart2_ofReal_div_sq {L r₀ : ℝ} (hL : 1 < L)
    (hr₀ : |r₀| < 1) :
    Tendsto (fun q : ℝ × ℝ ↦
      densityBhattacharyya volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.1 : ℂ)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.2 : ℂ))) / (q.1 - q.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {q : ℝ × ℝ | q.1 ≠ q.2})
      (𝓝 (1 / (2 * (4 : ℝ) * stdRealWishartCorrAsympVar L r₀))) :=
  tendsto_ofReal_div_sq_of_sub_mahalanobis 4
    (fun a b ↦ densityBhattacharyya volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hr₀ (by norm_num)
    (tendsto_densityBhattacharyya_scaledComplexWishart2_sub_mahalanobis hL
      (show ‖(r₀ : ℂ)‖ < 1 by simpa [Complex.norm_real] using hr₀))

/-- Signed-real univariate quadratic limit of `densityHellingerContrast` across $(-1, 1)$
(including $r_0 = 0$). -/
theorem tendsto_densityHellingerContrast_scaledComplexWishart2_ofReal_div_sq {L r₀ : ℝ}
    (hL : 1 < L) (hr₀ : |r₀| < 1) :
    Tendsto (fun q : ℝ × ℝ ↦
      densityHellingerContrast volume
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.1 : ℂ)))
          (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 (q.2 : ℂ))) / (q.1 - q.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {q : ℝ × ℝ | q.1 ≠ q.2})
      (𝓝 (1 / (2 * (4 : ℝ) * stdRealWishartCorrAsympVar L r₀))) :=
  tendsto_ofReal_div_sq_of_sub_mahalanobis 4
    (fun a b ↦ densityHellingerContrast volume
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 a))
      (scaledComplexWishart2PDFReal L (corrCovMatrix2 1 1 b)))
    (show 0 < L by linarith) hr₀ (by norm_num)
    (tendsto_densityHellingerContrast_scaledComplexWishart2_sub_mahalanobis hL
      (show ‖(r₀ : ℂ)‖ < 1 by simpa [Complex.norm_real] using hr₀))

/-- **Isotropic ($\rho_0 = 0$) and non-real anisotropic ($\rho_0 = (3 + 4 i) / 10$) Fisher
witnesses** at $L = 2$: $I_2(0) = 4 I_2$ is isotropic whereas $I_2((3 + 4 i) / 10)$ has nonzero
off-diagonal entry $128 / 75 \ne 0$, and all four multivariate quadratic-remainder limits hold at
both points. -/
theorem exists_complexWishart_fisher_witness :
    let ρ₀ : ℂ := ⟨3 / 10, 4 / 10⟩
    stdComplexWishartCorrFisherMatrix 2 0 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (stdComplexWishartCorrFisherMatrix 2 ρ₀).PosDef ∧
    stdComplexWishartCorrFisherMatrix 2 ρ₀ 0 1 = 128 / 75 ∧
    stdComplexWishartCorrFisherMatrix 2 ρ₀ 0 1 ≠ 0 ∧
    (∀ z ∈ ({0, ρ₀} : Set ℂ),
      Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (densitySymKL volume
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
          (2 * (1 : ℝ))⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov 2 z) (p.1 - p.2)) /
            ‖p.1 - p.2‖ ^ 2)
        (𝓝 (complexEuclideanEquiv z, complexEuclideanEquiv z) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0) ∧
      Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (densitySymRenyi volume (1 / 2)
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
          (2 * (1 / 2 : ℝ)⁻¹)⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov 2 z) (p.1 - p.2)) /
            ‖p.1 - p.2‖ ^ 2)
        (𝓝 (complexEuclideanEquiv z, complexEuclideanEquiv z) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0) ∧
      Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (densityBhattacharyya volume
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
          (2 * (4 : ℝ))⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov 2 z) (p.1 - p.2)) /
            ‖p.1 - p.2‖ ^ 2)
        (𝓝 (complexEuclideanEquiv z, complexEuclideanEquiv z) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0) ∧
      Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (densityHellingerContrast volume
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.1)))
            (scaledComplexWishart2PDFReal 2 (corrCovMatrix2 1 1 (complexEuclideanEquiv.symm p.2))) -
          (2 * (4 : ℝ))⁻¹ * mahalanobisForm (stdComplexWishartCorrAsympCov 2 z) (p.1 - p.2)) /
            ‖p.1 - p.2‖ ^ 2)
        (𝓝 (complexEuclideanEquiv z, complexEuclideanEquiv z) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) := by
  intro ρ₀
  have hρ_sq : ‖ρ₀‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [ρ₀]; norm_num
  have hρ_lt : ‖ρ₀‖ < 1 := by
    have hnn := norm_nonneg ρ₀
    nlinarith
  have hL : (1 : ℝ) < 2 := by norm_num
  have h01 : stdComplexWishartCorrFisherMatrix 2 ρ₀ 0 1 = 128 / 75 := by
    rw [stdComplexWishartCorrFisherMatrix_apply_zero_one, hρ_sq]
    dsimp [ρ₀]; norm_num
  refine ⟨by simp [show (2 : ℝ) * 2 = 4 by norm_num],
    posDef_stdComplexWishartCorrFisherMatrix (by norm_num) hρ_lt, h01, by rw [h01]; norm_num,
    fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := by
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · simp
    · rwa [Set.mem_singleton_iff.mp hz']
  exact ⟨tendsto_densitySymKL_scaledComplexWishart2_sub_mahalanobis hL hz_lt,
    tendsto_densitySymRenyi_scaledComplexWishart2_sub_mahalanobis (by norm_num) (by norm_num) hL
      hz_lt,
    tendsto_densityBhattacharyya_scaledComplexWishart2_sub_mahalanobis hL hz_lt,
    tendsto_densityHellingerContrast_scaledComplexWishart2_sub_mahalanobis hL hz_lt⟩

end ProbabilityTheory
