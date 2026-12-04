module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Hermitian Mahalanobis Quadratic Forms and Proper Complex Gaussian Calibration

This module develops reusable multivariate theory for complex Hermitian Mahalanobis quadratic forms
and their exact chi-squared, moment, and equivariance properties under centered proper complex
Gaussian measures on `ι → ℂ`:

1. **Complex Hermitian Mahalanobis quadratic form (`complexMahalanobisForm`)**:
   `complexMahalanobisForm S y = (star y ⬝ᵥ S⁻¹ *ᵥ y).re`, with zero, negation, complex and real
   vector-scaling homogeneity, matrix-scaling reciprocity, Euclidean norm-squared specialization at
   `S = 1`, nonnegativity (`S.PosSemidef`), strict definiteness (`S.PosDef`), congruence
   invariance under invertible matrices `L`, continuity, and measurability.
2. **Exact chi-squared calibration of proper complex Gaussian quadratic forms**:
   pushing `TauCeti.Probability.properComplexGaussianMeasure 0 S` (`S.PosDef`) forward along
   `y ↦ 2 * complexMahalanobisForm S y` yields `TauCeti.Probability.chiSquaredMeasure (2 * |ι|)`,
   hence `complexMahalanobisForm S y ~ (1 / 2) χ²_{2 |ι|}` (and
   `∑ i, ‖y i‖ ^ 2 ~ (1 / 2) χ²_{2 |ι|}` at `S = 1`), with exact expectation transfer to
   `chiSquaredMeasure (2 * |ι|)` and its Lebesgue density on `(0, ∞)`.
3. **Gaussian consistency, second-moment calibration, and radially weighted second moments**:
   exact Gaussian consistency `|ι|⁻¹ * 𝔼[complexMahalanobisForm S y] = 1`, normalized second-moment
   calibration `𝔼[(complexMahalanobisForm S y) ^ 2] / (|ι| * (|ι| + 1)) = 1`, and the affine
   equivariance identity
   `𝔼[u(complexMahalanobisForm S y) * y_i * conj(y_j)] = (|ι|⁻¹ * 𝔼[t * u(t)]) * S_{i j}`
   for measurable functions `u : ℝ → ℝ` bounded on `[0, ∞)`.
4. **Nontrivial `Fin 2` witness**:
   non-diagonal complex Hermitian positive-definite matrix `S` (`S 0 1 = I ≠ 0`, `Re(det S) = 3`)
   with exact evaluation `complexMahalanobisForm S y = 2` and Gaussian consistency verification.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.complexMahalanobisForm`, `ProbabilityTheory.complexMahalanobisForm_def`,
  `ProbabilityTheory.complexMahalanobisForm_zero`, `ProbabilityTheory.complexMahalanobisForm_neg`,
  `ProbabilityTheory.complexMahalanobisForm_smul`,
  `ProbabilityTheory.complexMahalanobisForm_real_smul`,
  `ProbabilityTheory.complexMahalanobisForm_smul_left`,
  `ProbabilityTheory.complexMahalanobisForm_one`,
  `ProbabilityTheory.complexMahalanobisForm_nonneg`,
  `ProbabilityTheory.complexMahalanobisForm_pos_of_ne_zero`,
  `ProbabilityTheory.complexMahalanobisForm_eq_zero_iff`,
  `ProbabilityTheory.complexMahalanobisForm_conjTranspose_mul_mul`,
  `ProbabilityTheory.continuous_complexMahalanobisForm`,
  `ProbabilityTheory.measurable_complexMahalanobisForm`.
* `ProbabilityTheory.map_two_mul_complexMahalanobisForm_properComplexGaussian`,
  `ProbabilityTheory.hasLaw_two_mul_complexMahalanobisForm_properComplexGaussian`,
  `ProbabilityTheory.map_complexMahalanobisForm_properComplexGaussian`,
  `ProbabilityTheory.hasLaw_complexMahalanobisForm_properComplexGaussian`,
  `ProbabilityTheory.map_sum_norm_sq_properComplexGaussian`,
  `ProbabilityTheory.hasLaw_sum_norm_sq_properComplexGaussian`,
  `ProbabilityTheory.integral_comp_complexMahalanobisForm_properComplexGaussian`,
  `ProbabilityTheory.integral_comp_complexMahalanobisForm_properComplexGaussian_eq_Ioi`.
* `ProbabilityTheory.gaussConsistency_properComplexGaussian`,
  `ProbabilityTheory.psi1_properComplexGaussian`,
  `ProbabilityTheory.integrable_weighted_mul_conj_properComplexGaussian`,
  `ProbabilityTheory.integral_weighted_mul_conj_properComplexGaussian`.
* `ProbabilityTheory.exists_fin2_complexMahalanobisForm_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Real Set
open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Complex Hermitian Mahalanobis Quadratic Form -/

section ComplexMahalanobisForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **complex Hermitian Mahalanobis quadratic form** `(star y ⬝ᵥ S⁻¹ *ᵥ y).re` of a complex
vector `y : ι → ℂ` with respect to `S : Matrix ι ι ℂ`. -/
def complexMahalanobisForm (S : Matrix ι ι ℂ) (y : ι → ℂ) : ℝ :=
  (star y ⬝ᵥ S⁻¹ *ᵥ y).re

/-- Unfolding lemma for `complexMahalanobisForm`. -/
theorem complexMahalanobisForm_def (S : Matrix ι ι ℂ) (y : ι → ℂ) :
    complexMahalanobisForm S y = (star y ⬝ᵥ S⁻¹ *ᵥ y).re := rfl

/-- Evaluating `complexMahalanobisForm` at the zero vector yields `0`. -/
@[simp, grind =]
theorem complexMahalanobisForm_zero (S : Matrix ι ι ℂ) :
    complexMahalanobisForm S 0 = 0 := by
  simp [complexMahalanobisForm]

/-- `complexMahalanobisForm` is even: `complexMahalanobisForm S (-y) = complexMahalanobisForm S y`.
-/
@[simp, grind =]
theorem complexMahalanobisForm_neg (S : Matrix ι ι ℂ) (y : ι → ℂ) :
    complexMahalanobisForm S (-y) = complexMahalanobisForm S y := by
  simp [complexMahalanobisForm, Matrix.mulVec_neg]

/-- Complex scalar homogeneity of degree $2$ for `complexMahalanobisForm`. -/
@[simp, grind =]
theorem complexMahalanobisForm_smul (S : Matrix ι ι ℂ) (c : ℂ) (y : ι → ℂ) :
    complexMahalanobisForm S (c • y) = ‖c‖ ^ 2 * complexMahalanobisForm S y := by
  rw [complexMahalanobisForm_def, star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← complexMahalanobisForm_def]

/-- Real scalar homogeneity of degree $2$ for `complexMahalanobisForm`. -/
@[simp, grind =]
theorem complexMahalanobisForm_real_smul (S : Matrix ι ι ℂ) (r : ℝ) (y : ι → ℂ) :
    complexMahalanobisForm S (r • y) = r ^ 2 * complexMahalanobisForm S y := by
  have hsmul : r • y = (r : ℂ) • y := by ext i; simp [Complex.real_smul]
  rw [hsmul, complexMahalanobisForm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Positive scalar scaling of `S` scales `complexMahalanobisForm` by the reciprocal `c⁻¹`. -/
theorem complexMahalanobisForm_smul_left {c : ℝ} (hc : 0 < c) (S : Matrix ι ι ℂ) (y : ι → ℂ) :
    complexMahalanobisForm ((c : ℂ) • S) y = c⁻¹ * complexMahalanobisForm S y := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hinv : ((c : ℂ) • S)⁻¹ = (c : ℂ)⁻¹ • S⁻¹ := by
    by_cases hS : IsUnit S.det
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hcC, one_smul, Matrix.nonsing_inv_mul _ hS]
    · have hcS : ¬ IsUnit ((c : ℂ) • S).det := by
        rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
        exact Or.inr fun h ↦ hS (isUnit_iff_ne_zero.mpr h)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hcS, Matrix.nonsing_inv_apply_not_isUnit _ hS,
        smul_zero]
  rw [complexMahalanobisForm_def, hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← complexMahalanobisForm_def]

/-- At the identity matrix `S = 1`, `complexMahalanobisForm` equals `∑ i, ‖y i‖ ^ 2`. -/
@[simp, grind =]
theorem complexMahalanobisForm_one (y : ι → ℂ) :
    complexMahalanobisForm (1 : Matrix ι ι ℂ) y = ∑ i, ‖y i‖ ^ 2 := by
  rw [complexMahalanobisForm_def, inv_one, Matrix.one_mulVec, dotProduct]
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  simp_rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Nonnegativity of `complexMahalanobisForm` for any positive semidefinite matrix `S`. -/
theorem complexMahalanobisForm_nonneg {S : Matrix ι ι ℂ} (hS : S.PosSemidef) (y : ι → ℂ) :
    0 ≤ complexMahalanobisForm S y := by
  simpa only [complexMahalanobisForm_def, RCLike.re_eq_complex_re] using
    hS.inv.re_dotProduct_nonneg y

/-- For positive definite `S` and nonzero `y`, `0 < complexMahalanobisForm S y`. -/
theorem complexMahalanobisForm_pos_of_ne_zero {S : Matrix ι ι ℂ} (hS : S.PosDef) {y : ι → ℂ}
    (hy : y ≠ 0) : 0 < complexMahalanobisForm S y := by
  simpa only [complexMahalanobisForm_def, RCLike.re_eq_complex_re] using
    hS.inv.re_dotProduct_pos hy

/-- For positive definite `S`, `complexMahalanobisForm S y = 0` holds if and only if `y = 0`. -/
@[simp, grind =]
theorem complexMahalanobisForm_eq_zero_iff {S : Matrix ι ι ℂ} (hS : S.PosDef) (y : ι → ℂ) :
    complexMahalanobisForm S y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hy
  exact (complexMahalanobisForm_pos_of_ne_zero hS hy).ne' h

/-- **Congruence invariance of `complexMahalanobisForm`**: for any invertible matrix `L`
(`IsUnit L.det`), transforming `y ↦ L *ᵥ y` and `S ↦ L * S * Lᴴ` leaves `complexMahalanobisForm`
invariant. -/
theorem complexMahalanobisForm_conjTranspose_mul_mul {L S : Matrix ι ι ℂ} (hL : IsUnit L.det)
    (y : ι → ℂ) :
    complexMahalanobisForm (L * S * Lᴴ) (L *ᵥ y) = complexMahalanobisForm S y := by
  have hLH : IsUnit Lᴴ.det := by simpa [Matrix.det_conjTranspose, isUnit_iff_ne_zero] using hL
  have hinv_aux : (L * S * Lᴴ)⁻¹ = Lᴴ⁻¹ * S⁻¹ * L⁻¹ := by
    by_cases hS : IsUnit S.det
    · refine Matrix.inv_eq_left_inv ?_
      calc
        (Lᴴ⁻¹ * S⁻¹ * L⁻¹) * (L * S * Lᴴ) = Lᴴ⁻¹ * (S⁻¹ * (L⁻¹ * L) * S) * Lᴴ := by
          simp only [Matrix.mul_assoc]
        _ = Lᴴ⁻¹ * (S⁻¹ * S) * Lᴴ := by rw [Matrix.nonsing_inv_mul _ hL, Matrix.mul_one]
        _ = Lᴴ⁻¹ * Lᴴ := by rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul _ hLH
    · have hLSL : ¬ IsUnit (L * S * Lᴴ).det := by
        simp only [Matrix.det_mul, Matrix.det_conjTranspose, isUnit_iff_ne_zero, mul_ne_zero_iff,
          not_and_or]
        exact Or.inl (Or.inr fun h ↦ hS (isUnit_iff_ne_zero.mpr h))
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hLSL,
        Matrix.nonsing_inv_apply_not_isUnit _ hS, Matrix.mul_zero, Matrix.zero_mul]
  have hinv : (L * S * Lᴴ)⁻¹ = (L⁻¹)ᴴ * S⁻¹ * L⁻¹ := by rwa [Matrix.conjTranspose_nonsing_inv]
  have hmul : Lᴴ * ((L⁻¹)ᴴ * S⁻¹) * L⁻¹ * L = S⁻¹ := by
    have h1 : Lᴴ * (L⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hL, Matrix.conjTranspose_one]
    calc
      Lᴴ * ((L⁻¹)ᴴ * S⁻¹) * L⁻¹ * L = (Lᴴ * (L⁻¹)ᴴ) * S⁻¹ * (L⁻¹ * L) := by
        simp only [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [h1, Matrix.one_mul, Matrix.nonsing_inv_mul _ hL, Matrix.mul_one]
  rw [complexMahalanobisForm_def, hinv, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, hmul, ← complexMahalanobisForm_def]

/-- Continuity of `complexMahalanobisForm S`. -/
@[fun_prop]
theorem continuous_complexMahalanobisForm (S : Matrix ι ι ℂ) :
    Continuous (complexMahalanobisForm S) := by
  have hcont : Continuous (fun y : ι → ℂ ↦ star y ⬝ᵥ S⁻¹ *ᵥ y) := by
    simp only [dotProduct]
    fun_prop
  exact Complex.continuous_re.comp hcont

/-- Measurability of `complexMahalanobisForm S`. -/
@[fun_prop]
theorem measurable_complexMahalanobisForm (S : Matrix ι ι ℂ) :
    Measurable (complexMahalanobisForm S) :=
  (continuous_complexMahalanobisForm S).measurable

end ComplexMahalanobisForm

/-! ### 2. Exact Chi-Squared Calibration of Proper Complex Gaussian Forms -/

section ComplexGaussianChiSquared

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mahalanobisForm_complexGaussianRealCovariance {S : Matrix ι ι ℂ} (hS : S.PosDef)
    (y : ι → ℂ) :
    mahalanobisForm (complexGaussianRealCovariance S) (complexToRealEuclidean ι y) =
      2 * complexMahalanobisForm S y := by
  have hinv : (complexGaussianRealCovariance S)⁻¹ = (2 : ℝ) • (S⁻¹).realify := by
    refine Matrix.inv_eq_left_inv ?_
    rw [complexGaussianRealCovariance_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.realify_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
    norm_num
  have hy : (complexToRealEuclidean ι y).ofLp =
      Sum.elim (fun i ↦ (y i).re) (fun i ↦ (y i).im) := by ext j; simp
  rw [mahalanobisForm_def, hinv, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial, hy]
  rw [dotProduct_comm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    complexMahalanobisForm_def, ← RCLike.re_eq_complex_re]
  exact congrArg (fun x : ℝ ↦ 2 * x) (Matrix.dotProduct_realify_mulVec S⁻¹ y)

/-- **Exact chi-squared law of the doubled complex Mahalanobis form**: for `S.PosDef`, pushing
`properComplexGaussianMeasure 0 S` forward along `y ↦ 2 * complexMahalanobisForm S y` yields
`chiSquaredMeasure (2 * Fintype.card ι : ℝ)`. -/
theorem map_two_mul_complexMahalanobisForm_properComplexGaussian {S : Matrix ι ι ℂ}
    (hS : S.PosDef) :
    (properComplexGaussianMeasure 0 S).map (fun y ↦ 2 * complexMahalanobisForm S y) =
      chiSquaredMeasure (2 * Fintype.card ι : ℝ) := by
  have hSR : (complexGaussianRealCovariance S).PosDef :=
    (posDef_complexGaussianRealCovariance_iff S).mpr hS
  have hcomp : (fun y : ι → ℂ ↦ 2 * complexMahalanobisForm S y) =
      mahalanobisForm (complexGaussianRealCovariance S) ∘ complexToRealEuclidean ι :=
    funext fun y ↦ (mahalanobisForm_complexGaussianRealCovariance hS y).symm
  have hm : Measurable (mahalanobisForm (complexGaussianRealCovariance S)) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hSR)]
    fun_prop
  have hmap0 := map_complexToRealEuclidean_properComplexGaussianMeasure (0 : ι → ℂ) S
  rw [map_zero] at hmap0
  rw [hcomp, ← Measure.map_map hm (by fun_prop), hmap0,
    map_mahalanobisForm_multivariateGaussian_zero hSR]
  congr 1
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_two_mul_complexMahalanobisForm_properComplexGaussian`. -/
theorem hasLaw_two_mul_complexMahalanobisForm_properComplexGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ} {S : Matrix ι ι ℂ} (hS : S.PosDef)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 S) P) :
    HasLaw (fun ω ↦ 2 * complexMahalanobisForm S (Y ω))
      (chiSquaredMeasure (2 * Fintype.card ι : ℝ)) P :=
  (HasLaw.mk (measurable_const.mul (measurable_complexMahalanobisForm S)).aemeasurable
    (map_two_mul_complexMahalanobisForm_properComplexGaussian hS)).fun_comp hY

/-- **Half chi-squared law of the complex Mahalanobis form**: for `S.PosDef`, pushing
`properComplexGaussianMeasure 0 S` forward along `complexMahalanobisForm S` yields
`(chiSquaredMeasure (2 * Fintype.card ι : ℝ)).map (· / 2)`. -/
theorem map_complexMahalanobisForm_properComplexGaussian {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    (properComplexGaussianMeasure 0 S).map (complexMahalanobisForm S) =
      (chiSquaredMeasure (2 * Fintype.card ι : ℝ)).map (· / 2) := by
  have hcomp : complexMahalanobisForm S =
      (· / 2) ∘ (fun y : ι → ℂ ↦ 2 * complexMahalanobisForm S y) := by
    funext y; simp only [Function.comp_apply]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_two_mul_complexMahalanobisForm_properComplexGaussian hS]

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_complexMahalanobisForm_properComplexGaussian`. -/
theorem hasLaw_complexMahalanobisForm_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℂ} {S : Matrix ι ι ℂ} (hS : S.PosDef)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 S) P) :
    HasLaw (fun ω ↦ complexMahalanobisForm S (Y ω))
      ((chiSquaredMeasure (2 * Fintype.card ι : ℝ)).map (· / 2)) P :=
  (HasLaw.mk (measurable_complexMahalanobisForm S).aemeasurable
    (map_complexMahalanobisForm_properComplexGaussian hS)).fun_comp hY

/-- **Standard proper complex Gaussian squared norm law**: pushing
`properComplexGaussianMeasure 0 1` forward along `y ↦ ∑ i, ‖y i‖ ^ 2` yields
`(chiSquaredMeasure (2 * Fintype.card ι : ℝ)).map (· / 2)`. -/
theorem map_sum_norm_sq_properComplexGaussian :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun y ↦ ∑ i, ‖y i‖ ^ 2) =
      (chiSquaredMeasure (2 * Fintype.card ι : ℝ)).map (· / 2) := by
  have hfun : (fun y : ι → ℂ ↦ ∑ i, ‖y i‖ ^ 2) = complexMahalanobisForm (1 : Matrix ι ι ℂ) :=
    funext fun y ↦ (complexMahalanobisForm_one y).symm
  rw [hfun]
  exact map_complexMahalanobisForm_properComplexGaussian Matrix.PosDef.one

/-- Random-vector `HasLaw` form of
`ProbabilityTheory.map_sum_norm_sq_properComplexGaussian`. -/
theorem hasLaw_sum_norm_sq_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℂ} (hY : HasLaw Y (properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω ↦ ∑ i, ‖Y ω i‖ ^ 2)
      ((chiSquaredMeasure (2 * Fintype.card ι : ℝ)).map (· / 2)) P :=
  (HasLaw.mk (by fun_prop : Measurable (fun y : ι → ℂ ↦ ∑ i, ‖y i‖ ^ 2)).aemeasurable
    map_sum_norm_sq_properComplexGaussian).fun_comp hY

/-- **Expectation transfer for complex Gaussian quadratic statistics**: for `S.PosDef` and any
measurable `ψ : ℝ → ℝ`, the expectation of `ψ (complexMahalanobisForm S y)` under
`properComplexGaussianMeasure 0 S` equals `∫ t, ψ (t / 2) ∂chiSquaredMeasure (2 * |ι|)`. -/
theorem integral_comp_complexMahalanobisForm_properComplexGaussian {S : Matrix ι ι ℂ}
    (hS : S.PosDef) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫ y, ψ (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S =
      ∫ t, ψ (t / 2) ∂chiSquaredMeasure (2 * Fintype.card ι : ℝ) := by
  have hi := integral_map (μ := properComplexGaussianMeasure 0 S)
    (φ := fun y : ι → ℂ ↦ 2 * complexMahalanobisForm S y) (f := fun t : ℝ ↦ ψ (t / 2))
    (by fun_prop) (hψ.comp (measurable_id.div_const 2)).aestronglyMeasurable
  rw [map_two_mul_complexMahalanobisForm_properComplexGaussian hS] at hi
  have hcongr : ∫ y, ψ (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S =
      ∫ x, ψ (2 * complexMahalanobisForm S x / 2) ∂properComplexGaussianMeasure 0 S :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero])
  rw [hcongr, ← hi]

/-- **Density expectation transfer on `(0, ∞)`**: when `0 < Fintype.card ι` and `S.PosDef`,
the expectation of `ψ (complexMahalanobisForm S y)` under `properComplexGaussianMeasure 0 S`
equals `∫ t in Set.Ioi (0 : ℝ), ψ (t / 2) * chiSquaredPDFReal (2 * Fintype.card ι) t`. -/
theorem integral_comp_complexMahalanobisForm_properComplexGaussian_eq_Ioi
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℂ} (hS : S.PosDef) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) :
    ∫ y, ψ (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S =
      ∫ t in Set.Ioi (0 : ℝ), ψ (t / 2) * chiSquaredPDFReal (2 * Fintype.card ι : ℝ) t := by
  have hk : (0 : ℝ) < 2 * Fintype.card ι := by positivity
  rw [integral_comp_complexMahalanobisForm_properComplexGaussian hS hψ,
    chiSquaredMeasure_eq_withDensity hk,
    show chiSquaredPDF (2 * Fintype.card ι : ℝ) =
      fun t ↦ ENNReal.ofReal (chiSquaredPDFReal (2 * Fintype.card ι : ℝ) t)
      from funext (chiSquaredPDF_eq_ofReal _),
    integral_withDensity_ofReal (measurable_chiSquaredPDFReal _).aemeasurable
      (ae_of_all _ (chiSquaredPDFReal_nonneg hk.le))]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  · filter_upwards [Measure.ae_ne volume 0] with t ht0 ht
    have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp ht) ht0
    rw [chiSquaredPDFReal_of_neg hneg, smul_eq_mul, zero_mul]

end ComplexGaussianChiSquared

/-! ### 3. Gaussian Consistency, Kurtosis Calibration, and Radially Weighted Second Moments -/

section GaussianMomentsAndEquivariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gaussian consistency calibration of the complex Mahalanobis form**: for `0 < Fintype.card ι`
and `S.PosDef`, the normalized expectation of `complexMahalanobisForm S y` under
`properComplexGaussianMeasure 0 S` equals `1`. -/
theorem gaussConsistency_properComplexGaussian (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℂ}
    (hS : S.PosDef) :
    (Fintype.card ι : ℝ)⁻¹ *
        ∫ y, complexMahalanobisForm S y ∂properComplexGaussianMeasure 0 S = 1 := by
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hk : (0 : ℝ) ≤ 2 * Fintype.card ι := by positivity
  rw [show (∫ y, complexMahalanobisForm S y ∂properComplexGaussianMeasure 0 S) =
      ∫ y, id (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S from rfl,
    integral_comp_complexMahalanobisForm_properComplexGaussian hS measurable_id]
  simp only [id_eq, integral_div, integral_id_chiSquaredMeasure hk]
  field_simp

/-- **Normalized second moment ($\psi_1$) of the complex Mahalanobis form** under a proper complex
Gaussian law: for `0 < Fintype.card ι` and `S.PosDef`,
`(∫ y, (complexMahalanobisForm S y) ^ 2 ∂properComplexGaussianMeasure 0 S) / (|ι| * (|ι| + 1))`
equals `1`. -/
theorem psi1_properComplexGaussian (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℂ}
    (hS : S.PosDef) :
    (∫ y, (complexMahalanobisForm S y) ^ 2 ∂properComplexGaussianMeasure 0 S) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) = 1 := by
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hk : (0 : ℝ) < 2 * Fintype.card ι := by positivity
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2
  have hψ : Measurable ψ := measurable_id.pow_const 2
  rw [show (∫ y, (complexMahalanobisForm S y) ^ 2 ∂properComplexGaussianMeasure 0 S) =
      ∫ y, ψ (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S from rfl,
    integral_comp_complexMahalanobisForm_properComplexGaussian hS hψ,
    chiSquaredMeasure_eq_gammaMeasure hk,
    show (2 * (Fintype.card ι : ℝ)) / 2 = (Fintype.card ι : ℝ) by ring]
  have hdiv : (fun t : ℝ ↦ ψ (t / 2)) = fun t : ℝ ↦ (t ^ 2) / 4 := by
    funext t; dsimp only [ψ]; ring
  rw [hdiv, integral_div, integral_sq_gammaMeasure hN_pos one_half_pos]
  field_simp
  norm_num

/-- **Integrability of radially weighted outer-product entries** under a centered proper complex
Gaussian measure: for `S.PosSemidef` and any measurable `u : ℝ → ℝ` bounded on `[0, ∞)`,
`y ↦ (u (complexMahalanobisForm S y) : ℂ) * (y i * star (y j))` is integrable under
`properComplexGaussianMeasure 0 S`. -/
theorem integrable_weighted_mul_conj_properComplexGaussian {S : Matrix ι ι ℂ}
    (hS : S.PosSemidef) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |u t| ≤ M) (i j : ι) :
    Integrable (fun y : ι → ℂ ↦ (u (complexMahalanobisForm S y) : ℂ) * (y i * star (y j)))
      (properComplexGaussianMeasure 0 S) := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hbase : Integrable (fun y : ι → ℂ ↦ y i * star (y j))
      (properComplexGaussianMeasure 0 S) := by
    simpa using integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) S i j
  have hmeas : Measurable
      (fun y : ι → ℂ ↦ (u (complexMahalanobisForm S y) : ℂ) * (y i * star (y j))) :=
    (Complex.continuous_ofReal.measurable.comp
      (hu_meas.comp (measurable_complexMahalanobisForm S))).mul (by fun_prop)
  refine Integrable.mono' (hbase.norm.const_mul M) hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hbound : |u (complexMahalanobisForm S y)| ≤ M :=
    hM _ (complexMahalanobisForm_nonneg hS y)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

private lemma integral_weighted_mul_conj_properComplexGaussian_one_of_ne
    {u : ℝ → ℝ} (hu_meas : Measurable u) {i j : ι} (hij : i ≠ j) :
    ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z j))
      ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 = 0 := by
  let μ₀ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 1
  let L : Matrix ι ι ℂ := Matrix.diagonal fun k : ι ↦ if k = i then (-1 : ℂ) else 1
  have hL : L * (1 : Matrix ι ι ℂ) * Lᴴ = 1 := by
    rw [Matrix.mul_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext k
    by_cases hk : k = i <;> simp [hk]
  have hmap : μ₀.map (fun z : ι → ℂ ↦ L *ᵥ z) = μ₀ := by
    have haff := map_affine_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosSemidef.one L 0
    simpa only [add_zero, Matrix.mulVec_zero, hL] using haff
  let F : (ι → ℂ) → ℂ := fun z ↦ (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z j))
  have hF_meas : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp
      (hu_meas.comp (measurable_complexMahalanobisForm 1))).mul (by fun_prop)
  have hFL : ∀ z : ι → ℂ, F (L *ᵥ z) = -F z := by
    intro z
    have hnorm : complexMahalanobisForm 1 (L *ᵥ z) = complexMahalanobisForm 1 z := by
      simp only [complexMahalanobisForm_one, L, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = i <;> simp [hk]
    have hi : (L *ᵥ z) i = -z i := by simp [L, Matrix.mulVec_diagonal]
    have hj : (L *ᵥ z) j = z j := by simp [L, Matrix.mulVec_diagonal, hij.symm]
    dsimp only [F]
    rw [hnorm, hi, hj]
    ring
  have hneg : ∫ z, F z ∂μ₀ = -∫ z, F z ∂μ₀ := by
    calc
      ∫ z, F z ∂μ₀ = ∫ z, F z ∂(μ₀.map (fun z : ι → ℂ ↦ L *ᵥ z)) := by rw [hmap]
      _ = ∫ z, F (L *ᵥ z) ∂μ₀ := integral_map (by fun_prop) hF_meas.aestronglyMeasurable
      _ = ∫ z, -F z ∂μ₀ := integral_congr_ae (Filter.Eventually.of_forall hFL)
      _ = -∫ z, F z ∂μ₀ := integral_neg F
  have hsum : (∫ z, F z ∂μ₀) + ∫ z, F z ∂μ₀ = 0 := by
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  have htwo : (2 : ℂ) * ∫ z, F z ∂μ₀ = 0 := by rw [two_mul, hsum]
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma integral_weighted_mul_conj_properComplexGaussian_one_diag
    (hι : 0 < Fintype.card ι) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |u t| ≤ M) (i : ι) :
    ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z i))
        ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      (((Fintype.card ι : ℝ)⁻¹ *
        ∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z)
          ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 : ℝ) : ℂ) := by
  let μ₀ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 1
  have hswap_eq : ∀ k : ι,
      ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z i)) ∂μ₀ =
        ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z k * star (z k)) ∂μ₀ := by
    intro k
    let σ : ι ≃ ι := Equiv.swap i k
    have hsub : (1 : Matrix ι ι ℂ).submatrix σ σ = 1 := by
      ext a b; simp [Matrix.one_apply, σ.injective.eq_iff]
    have h0comp : (0 : ι → ℂ) ∘ σ = 0 := rfl
    have hmap : μ₀.map (fun z : ι → ℂ ↦ z ∘ σ) = μ₀ := by
      have hc := map_comp_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosSemidef.one σ
      rwa [h0comp, hsub] at hc
    have hcomp_meas : Measurable fun z : ι → ℂ ↦ z ∘ σ :=
      Measurable.of_eval fun a ↦ measurable_pi_apply (σ a)
    let Fi : (ι → ℂ) → ℂ := fun z ↦ (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z i))
    have hFi : Measurable Fi :=
      (Complex.continuous_ofReal.measurable.comp
        (hu_meas.comp (measurable_complexMahalanobisForm 1))).mul (by fun_prop)
    calc
      ∫ z, Fi z ∂μ₀ = ∫ z, Fi z ∂(μ₀.map (fun z : ι → ℂ ↦ z ∘ σ)) := by rw [hmap]
      _ = ∫ z, Fi (z ∘ σ) ∂μ₀ := integral_map hcomp_meas.aemeasurable hFi.aestronglyMeasurable
      _ = ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z k * star (z k)) ∂μ₀ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        have hform : complexMahalanobisForm 1 (z ∘ σ) = complexMahalanobisForm 1 z := by
          simp only [complexMahalanobisForm_one, Function.comp_apply]
          exact Equiv.sum_comp σ fun a ↦ ‖z a‖ ^ 2
        dsimp only [Fi, Function.comp_apply]
        rw [hform, Equiv.swap_apply_left]
  have hsum_lhs : (∑ k : ι, ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z k * star (z k)) ∂μ₀) =
      (Fintype.card ι : ℂ) *
        ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z i)) ∂μ₀ := by
    trans ∑ _k : ι, ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z i)) ∂μ₀
    · exact Finset.sum_congr rfl fun k _ ↦ (hswap_eq k).symm
    · simp
  have hsum_rhs : (∑ k : ι, ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z k * star (z k)) ∂μ₀) =
      ((∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z) ∂μ₀ : ℝ) : ℂ) := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦
      integrable_weighted_mul_conj_properComplexGaussian Matrix.PosSemidef.one hu_meas hu_bdd k k]
    have hpt : ∀ z : ι → ℂ,
        (∑ k : ι, (u (complexMahalanobisForm 1 z) : ℂ) * (z k * star (z k))) =
          ((complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z) : ℝ) : ℂ) := by
      intro z
      rw [← Finset.mul_sum]
      have hzk : (∑ k : ι, z k * star (z k)) = ((complexMahalanobisForm 1 z : ℝ) : ℂ) := by
        rw [complexMahalanobisForm_one, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hzk, ← Complex.ofReal_mul, mul_comm]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact integral_complex_ofReal
  have hN_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have heq : (Fintype.card ι : ℂ) *
        ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z i)) ∂μ₀ =
      ((∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z) ∂μ₀ : ℝ) : ℂ) :=
    hsum_lhs.symm.trans hsum_rhs
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, ← heq,
    inv_mul_cancel_left₀ hN_ne]

private lemma integral_weighted_mul_conj_properComplexGaussian_one
    (hι : 0 < Fintype.card ι) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |u t| ≤ M) (i j : ι) :
    ∫ z, (u (complexMahalanobisForm 1 z) : ℂ) * (z i * star (z j))
        ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      (((Fintype.card ι : ℝ)⁻¹ *
        ∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z)
          ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 : ℝ) : ℂ) *
        (1 : Matrix ι ι ℂ) i j := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    exact integral_weighted_mul_conj_properComplexGaussian_one_diag hι hu_meas hu_bdd i
  · rw [Matrix.one_apply_ne hij, mul_zero]
    exact integral_weighted_mul_conj_properComplexGaussian_one_of_ne hu_meas hij

/-- **Affine equivariance of radially weighted second moments** under a centered proper complex
Gaussian measure: for `0 < Fintype.card ι`, `S.PosDef`, any measurable `u : ℝ → ℝ` bounded on
`[0, ∞)`, and any indices `i j : ι`,
`∫ y, u(complexMahalanobisForm S y) * (y i * star (y j)) ∂properComplexGaussianMeasure 0 S`
equals `(|ι|⁻¹ * ∫ y, complexMahalanobisForm S y * u(complexMahalanobisForm S y) ∂(...)) * S i j`.
-/
theorem integral_weighted_mul_conj_properComplexGaussian
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℂ} (hS : S.PosDef) {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hu_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |u t| ≤ M) (i j : ι) :
    ∫ y, (u (complexMahalanobisForm S y) : ℂ) * (y i * star (y j))
        ∂properComplexGaussianMeasure 0 S =
      (((Fintype.card ι : ℝ)⁻¹ *
        ∫ y, complexMahalanobisForm S y * u (complexMahalanobisForm S y)
          ∂properComplexGaussianMeasure 0 S : ℝ) : ℂ) * S i j := by
  let μ₀ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 1
  let R : Matrix ι ι ℂ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRRH : R * (1 : Matrix ι ι ℂ) * Rᴴ = S := by rw [Matrix.mul_one, hR_herm.eq, hRR]
  have hR_det : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos
    rw [← hRR, Matrix.det_mul, h, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hmap : μ₀.map (fun z : ι → ℂ ↦ R *ᵥ z) = properComplexGaussianMeasure 0 S := by
    simpa only [add_zero, Matrix.mulVec_zero, hRRH] using
      map_affine_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosSemidef.one R 0
  have hform : ∀ z : ι → ℂ, complexMahalanobisForm S (R *ᵥ z) = complexMahalanobisForm 1 z := by
    intro z
    rw [← hRRH]
    exact complexMahalanobisForm_conjTranspose_mul_mul hR_det z
  have hscalar : ∫ y, complexMahalanobisForm S y * u (complexMahalanobisForm S y)
        ∂properComplexGaussianMeasure 0 S =
      ∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z) ∂μ₀ := by
    have hgm : Measurable fun y : ι → ℂ ↦
        complexMahalanobisForm S y * u (complexMahalanobisForm S y) :=
      (measurable_complexMahalanobisForm S).mul
        (hu_meas.comp (measurable_complexMahalanobisForm S))
    rw [← hmap, integral_map (by fun_prop) hgm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hform z])
  let c₀ : ℂ := (((Fintype.card ι : ℝ)⁻¹ *
    ∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z) ∂μ₀ : ℝ) : ℂ)
  rw [hscalar, show (((Fintype.card ι : ℝ)⁻¹ *
      ∫ z, complexMahalanobisForm 1 z * u (complexMahalanobisForm 1 z) ∂μ₀ : ℝ) : ℂ) = c₀ from rfl]
  have hF_meas : Measurable fun y : ι → ℂ ↦
      (u (complexMahalanobisForm S y) : ℂ) * (y i * star (y j)) :=
    (Complex.continuous_ofReal.measurable.comp
      (hu_meas.comp (measurable_complexMahalanobisForm S))).mul (by fun_prop)
  rw [← hmap, integral_map (by fun_prop) hF_meas.aestronglyMeasurable]
  have hexpand : ∀ z : ι → ℂ,
      (u (complexMahalanobisForm S (R *ᵥ z)) : ℂ) * ((R *ᵥ z) i * star ((R *ᵥ z) j)) =
        ∑ a : ι, ∑ b : ι, (R i a * star (R j b)) *
          ((u (complexMahalanobisForm 1 z) : ℂ) * (z a * star (z b))) := by
    intro z
    rw [hform z, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, star_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [star_mul']
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand)]
  have hint_ab : ∀ a b : ι, Integrable
      (fun z : ι → ℂ ↦ (R i a * star (R j b)) *
        ((u (complexMahalanobisForm 1 z) : ℂ) * (z a * star (z b)))) μ₀ :=
    fun a b ↦ (integrable_weighted_mul_conj_properComplexGaussian Matrix.PosSemidef.one
      hu_meas hu_bdd a b).const_mul (R i a * star (R j b))
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
  have hcollapse : (∑ a : ι, ∫ z, ∑ b : ι, (R i a * star (R j b)) *
        ((u (complexMahalanobisForm 1 z) : ℂ) * (z a * star (z b))) ∂μ₀) =
      c₀ * ∑ a : ι, R i a * star (R j a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
    trans ∑ b : ι, (R i a * star (R j b)) * (c₀ * (1 : Matrix ι ι ℂ) a b)
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul,
        integral_weighted_mul_conj_properComplexGaussian_one hι hu_meas hu_bdd a b]
    · rw [Finset.sum_eq_single a]
      · rw [Matrix.one_apply_eq, mul_one, mul_comm]
      · intro b _ hba
        rw [Matrix.one_apply_ne hba.symm, mul_zero, mul_zero]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
  rw [hcollapse]
  have hRHS : (∑ a : ι, R i a * star (R j a)) = S i j := by
    calc
      (∑ a : ι, R i a * star (R j a)) = (R * Rᴴ) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.conjTranspose_apply]
      _ = S i j := by rw [hR_herm.eq, hRR]
  rw [hRHS]

end GaussianMomentsAndEquivariance

/-! ### 4. Nontrivial `Fin 2` Complex Hermitian Witness -/

section NonVacuityWitness

/-- Concrete two-dimensional witness on `Fin 2 → ℂ`: exhibits a non-diagonal complex Hermitian
positive-definite matrix `S` (`S 0 1 = Complex.I ≠ 0`, `S.det.re = 3`) and a nonzero vector `y`,
verifying `S.PosDef`, `complexMahalanobisForm S y = 2`, and exact Gaussian consistency under
`properComplexGaussianMeasure 0 S`. -/
theorem exists_fin2_complexMahalanobisForm_witness :
    Nontrivial (Fin 2 → ℂ) ∧
      ∃ (S : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ),
        S.PosDef ∧ S 0 1 ≠ 0 ∧ y ≠ 0 ∧
        S.det.re = 3 ∧
        complexMahalanobisForm S y = 2 ∧
        (Fintype.card (Fin 2) : ℝ)⁻¹ *
          ∫ z, complexMahalanobisForm S z ∂properComplexGaussianMeasure 0 S = 1 := by
  have hnt : Nontrivial (Fin 2 → ℂ) :=
    ⟨0, (fun _ ↦ 1), fun h ↦ zero_ne_one (congrFun h 0)⟩
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then Complex.I else -Complex.I
  have hSherm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hquad : ∀ x : Fin 2 → ℂ,
      star x ⬝ᵥ S *ᵥ x =
        ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hre : (star x ⬝ᵥ S *ᵥ x).re =
        ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Matrix.mulVec,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [S]
      ring
    have him : (star x ⬝ᵥ S *ᵥ x).im = 0 :=
      Complex.conj_eq_iff_im.mp (hSherm.star_dotProduct_mulVec_comm x x)
    exact Complex.ext (hre.trans (Complex.ofReal_re _).symm)
      (him.trans (Complex.ofReal_im _).symm)
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSherm fun x hx ↦ ?_
    rw [hquad x, Complex.pos_iff]
    refine ⟨?_, Complex.ofReal_im (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2)⟩
    rw [Complex.ofReal_re]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i; fin_cases i
      · exact h0.1
      · exact h0.2
    rcases hne with h0 | h1
    · have : 0 < ‖x 0‖ := norm_pos_iff.mpr h0
      positivity
    · have : 0 < ‖x 1‖ := norm_pos_iff.mpr h1
      positivity
  let Sinv : Matrix (Fin 2) (Fin 2) ℂ :=
    (3⁻¹ : ℂ) • Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then -Complex.I else Complex.I
  have hSinv : S⁻¹ = Sinv := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sinv, S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> norm_num
  let y : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else Complex.I
  have hy : y ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [y] at h0
  have hS01 : S 0 1 ≠ 0 := by simp [S, Complex.I_ne_zero]
  have hdet : S.det.re = 3 := by
    rw [Matrix.det_fin_two]
    simp [S]
    norm_num
  have hform : complexMahalanobisForm S y = 2 := by
    rw [complexMahalanobisForm_def, hSinv]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Sinv, y]
    norm_num
  have hcons : (Fintype.card (Fin 2) : ℝ)⁻¹ *
      ∫ z, complexMahalanobisForm S z ∂properComplexGaussianMeasure 0 S = 1 :=
    gaussConsistency_properComplexGaussian (by decide) hS_pd
  exact ⟨hnt, S, y, hS_pd, hS01, hy, hdet, hform, hcons⟩

end NonVacuityWitness

end ProbabilityTheory

end
