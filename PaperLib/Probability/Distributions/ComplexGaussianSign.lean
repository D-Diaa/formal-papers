module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Support
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Complex One-Bit Gaussian Quantization, Bussgang Gain, and Arcsine Covariance

One-bit complex quantization, Bussgang's cross-covariance theorem, and Van Vleck's arcsine
covariance law for centered proper complex Gaussian random vectors
`ProbabilityTheory.properComplexGaussianMeasure 0 C`.

Given a power scale `η : ℝ` and a vector `b : ι → ℂ`, the **one-bit complex quantizer**
`ProbabilityTheory.oneBitQuant η b` applies `Real.sign` independently to each real and imaginary
component scaled by `√(η / 2)`:
`oneBitQuant η b i = √(η / 2) * (Real.sign (b i).re + I * Real.sign (b i).im)`.
When `z` is drawn from `properComplexGaussianMeasure 0 C` with Hermitian positive-semidefinite
covariance `C` having positive diagonal entries `(C i i).re > 0`:
1. Almost surely `(z i).re ≠ 0` and `(z i).im ≠ 0`, so when `0 ≤ η` each quantized vector has
   constant squared Euclidean norm `∑ i, ‖oneBitQuant η z i‖ ^ 2 = (Fintype.card ι : ℝ) * η`.
2. **Complex Bussgang identity**: the cross-covariance matrix
   `(i, j) ↦ ∫ z, oneBitQuant η z i * star (z j) ∂properComplexGaussianMeasure 0 C` equals
   `oneBitBussgangGain η C * C`, where `oneBitBussgangGain η C` is the diagonal matrix with
   entries `√((2 / π) * η) / √((C i i).re)`.
3. **Complex arcsine law**: the covariance matrix
   `(i, j) ↦ ∫ z, oneBitQuant η z i * star (oneBitQuant η z j) ∂properComplexGaussianMeasure 0 C`
   equals `oneBitArcsineCov η C`, whose `(i, j)` entry is
   `((2 / π) * η) * (arcsin ((C i j).re / √((C i i).re * (C j j).re)) + I * arcsin (...im...))`.
4. **Positivity**: `oneBitArcsineCov η C` is positive semidefinite whenever `C.PosSemidef`,
   `0 ≤ η`, and `∀ i, 0 < (C i i).re`, and is strictly positive definite whenever `C.PosDef` and
   `0 < η`.

## Main declarations

* `ProbabilityTheory.oneBitQuant`, `ProbabilityTheory.oneBitBussgangGain`,
  `ProbabilityTheory.oneBitArcsineCov`: one-bit complex quantizer, Bussgang diagonal gain matrix,
  and arcsine covariance matrix, with `_def`, `@[simp, grind =] _apply`, Hermiticity, positivity,
  measurability (`@[fun_prop]`), and norm bounds.
* `ProbabilityTheory.integrable_sign_inner_mul_inner_stdGaussian`,
  `ProbabilityTheory.integral_sign_inner_mul_inner_stdGaussian`: real-Gaussian Bussgang helper
  computing `∫ g, Real.sign ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ ∂stdGaussian E = √(2 / π) * (⟪u, v⟫_ℝ / ‖u‖)`.
* `ProbabilityTheory.ae_re_im_ne_zero_properComplexGaussianMeasure`,
  `ProbabilityTheory.sum_norm_sq_oneBitQuant_ae_properComplexGaussianMeasure`: almost-sure
  nonvanishing of components and constant-modulus quantization identity.
* `ProbabilityTheory.integrable_oneBitQuant_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_oneBitQuant_properComplexGaussianMeasure`: integrability and zero
  expectation of `oneBitQuant`.
* `ProbabilityTheory.integrable_oneBitQuant_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_oneBitQuant_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.matrix_crossCov_oneBitQuant_properComplexGaussianMeasure`: complex Bussgang
  cross-covariance theorem.
* `ProbabilityTheory.integrable_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure`,
  `ProbabilityTheory.matrix_cov_oneBitQuant_properComplexGaussianMeasure`: complex Van Vleck
  arcsine covariance theorem.
* `ProbabilityTheory.posSemidef_oneBitArcsineCov`, `ProbabilityTheory.posDef_oneBitArcsineCov`:
  positive semidefiniteness and strict positive definiteness of `oneBitArcsineCov η C`.
* `ProbabilityTheory.HasLaw.integral_oneBitQuant`,
  `ProbabilityTheory.HasLaw.integral_oneBitQuant_mul_conj`,
  `ProbabilityTheory.HasLaw.integral_oneBitQuant_mul_conj_oneBitQuant`: `HasLaw` transfer lemmas.
* `ProbabilityTheory.complexGaussianSign_fin_two_witness`,
  `ProbabilityTheory.complexGaussianSign_fin_two_zero_var_witness`: concrete `Fin 2` positive and
  zero-variance sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Definitions and Basic Properties -/

section Defs

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma sign_sq_le_one (r : ℝ) : Real.sign r ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma sign_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> simp [h]

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]
    ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr]
    ring

/-- One-bit complex quantization of `b : ι → ℂ` at power level `η : ℝ`, applying `Real.sign`
to each real and imaginary coordinate scaled by `√(η / 2)`. -/
@[expose]
def oneBitQuant {ι : Type*} (η : ℝ) (b : ι → ℂ) : ι → ℂ :=
  fun i ↦ ((Real.sqrt (η / 2) : ℝ) : ℂ) *
    ((Real.sign (b i).re : ℂ) + Complex.I * (Real.sign (b i).im : ℂ))

/-- Definitional unfolding of `oneBitQuant`. -/
theorem oneBitQuant_def {ι : Type*} (η : ℝ) (b : ι → ℂ) :
    oneBitQuant η b = fun i ↦ ((Real.sqrt (η / 2) : ℝ) : ℂ) *
      ((Real.sign (b i).re : ℂ) + Complex.I * (Real.sign (b i).im : ℂ)) :=
  rfl

/-- Coordinatewise evaluation of `oneBitQuant`. -/
@[simp, grind =]
theorem oneBitQuant_apply {ι : Type*} (η : ℝ) (b : ι → ℂ) (i : ι) :
    oneBitQuant η b i = ((Real.sqrt (η / 2) : ℝ) : ℂ) *
      ((Real.sign (b i).re : ℂ) + Complex.I * (Real.sign (b i).im : ℂ)) :=
  rfl

/-- Real part of a coordinate of `oneBitQuant η b`. -/
theorem oneBitQuant_apply_re {ι : Type*} (η : ℝ) (b : ι → ℂ) (i : ι) :
    (oneBitQuant η b i).re = Real.sqrt (η / 2) * Real.sign (b i).re := by
  simp [oneBitQuant_apply, Complex.mul_re]

/-- Imaginary part of a coordinate of `oneBitQuant η b`. -/
theorem oneBitQuant_apply_im {ι : Type*} (η : ℝ) (b : ι → ℂ) (i : ι) :
    (oneBitQuant η b i).im = Real.sqrt (η / 2) * Real.sign (b i).im := by
  simp [oneBitQuant_apply, Complex.mul_im]

/-- `oneBitQuant η` is Borel measurable on `ι → ℂ`. -/
@[fun_prop]
theorem measurable_oneBitQuant {ι : Type*} (η : ℝ) : Measurable (oneBitQuant (ι := ι) η) := by
  rw [measurable_pi_iff]
  intro i
  simp only [oneBitQuant_apply]
  have hre : Measurable fun b : ι → ℂ ↦ (b i).re :=
    Complex.continuous_re.measurable.comp (measurable_pi_apply i)
  have him : Measurable fun b : ι → ℂ ↦ (b i).im :=
    Complex.continuous_im.measurable.comp (measurable_pi_apply i)
  refine measurable_const.mul ?_
  exact (Complex.continuous_ofReal.measurable.comp (TauCeti.measurable_real_sign.comp hre)).add
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (TauCeti.measurable_real_sign.comp him)))

/-- Each quantized coordinate has norm at most `√η`. -/
theorem norm_oneBitQuant_apply_le {ι : Type*} (η : ℝ) (b : ι → ℂ) (i : ι) :
    ‖oneBitQuant η b i‖ ≤ Real.sqrt η := by
  rcases le_or_gt η 0 with hη | hη
  · have hsqrt0 : Real.sqrt (η / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp [oneBitQuant_apply, hsqrt0, Real.sqrt_nonneg]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, oneBitQuant_apply_re,
      oneBitQuant_apply_im]
    have hsq : Real.sqrt (η / 2) * Real.sqrt (η / 2) = η / 2 :=
      Real.mul_self_sqrt (by positivity)
    have hre_sq : Real.sign (b i).re * Real.sign (b i).re ≤ 1 := by
      simpa only [sq] using sign_sq_le_one (b i).re
    have him_sq : Real.sign (b i).im * Real.sign (b i).im ≤ 1 := by
      simpa only [sq] using sign_sq_le_one (b i).im
    nlinarith

/-- When `0 ≤ η` and both real and imaginary parts of `b i` are nonzero,
`‖oneBitQuant η b i‖ ^ 2 = η`. -/
theorem norm_sq_oneBitQuant_apply_of_ne_zero {ι : Type*} {η : ℝ} (hη : 0 ≤ η)
    {b : ι → ℂ} {i : ι} (hre : (b i).re ≠ 0) (him : (b i).im ≠ 0) :
    ‖oneBitQuant η b i‖ ^ 2 = η := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, oneBitQuant_apply_re,
    oneBitQuant_apply_im]
  have hsq : Real.sqrt (η / 2) * Real.sqrt (η / 2) = η / 2 :=
    Real.mul_self_sqrt (by positivity)
  have hre_sq : Real.sign (b i).re * Real.sign (b i).re = 1 := by
    simpa only [sq] using sign_sq_of_ne_zero hre
  have him_sq : Real.sign (b i).im * Real.sign (b i).im = 1 := by
    simpa only [sq] using sign_sq_of_ne_zero him
  calc
    Real.sqrt (η / 2) * Real.sign (b i).re * (Real.sqrt (η / 2) * Real.sign (b i).re) +
        Real.sqrt (η / 2) * Real.sign (b i).im * (Real.sqrt (η / 2) * Real.sign (b i).im) =
      (Real.sqrt (η / 2) * Real.sqrt (η / 2)) *
        (Real.sign (b i).re * Real.sign (b i).re + Real.sign (b i).im * Real.sign (b i).im) := by
      ring
    _ = (η / 2) * (1 + 1) := by rw [hsq, hre_sq, him_sq]
    _ = η := by ring

/-- When `0 ≤ η` and every coordinate of `b` has nonzero real and imaginary parts, the total
squared Euclidean norm of `oneBitQuant η b` equals `Fintype.card ι * η`. -/
theorem sum_norm_sq_oneBitQuant_of_ne_zero {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 ≤ η)
    {b : ι → ℂ} (hb : ∀ i, (b i).re ≠ 0 ∧ (b i).im ≠ 0) :
    ∑ i : ι, ‖oneBitQuant η b i‖ ^ 2 = (Fintype.card ι : ℝ) * η := by
  simp_rw [fun i ↦ norm_sq_oneBitQuant_apply_of_ne_zero hη (hb i).1 (hb i).2]
  simp

/-- Diagonal Bussgang gain matrix `diag_i (√((2 / π) * η) * (√(C i i).re)⁻¹)` associated with
one-bit quantization of a proper complex Gaussian with covariance `C`. -/
@[expose]
def oneBitBussgangGain {ι : Type*} [DecidableEq ι] (η : ℝ) (C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ ((Real.sqrt ((2 / Real.pi) * η) * (Real.sqrt (C i i).re)⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `oneBitBussgangGain`. -/
theorem oneBitBussgangGain_def {ι : Type*} [DecidableEq ι] (η : ℝ) (C : Matrix ι ι ℂ) :
    oneBitBussgangGain η C = Matrix.diagonal fun i ↦
      ((Real.sqrt ((2 / Real.pi) * η) * (Real.sqrt (C i i).re)⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `oneBitBussgangGain`. -/
@[simp, grind =]
theorem oneBitBussgangGain_apply {ι : Type*} [DecidableEq ι] (η : ℝ) (C : Matrix ι ι ℂ)
    (i j : ι) :
    oneBitBussgangGain η C i j =
      if i = j then
        ((Real.sqrt ((2 / Real.pi) * η) * (Real.sqrt (C i i).re)⁻¹ : ℝ) : ℂ)
      else 0 := by
  simp [oneBitBussgangGain_def, Matrix.diagonal_apply]

/-- `oneBitBussgangGain η C` is always Hermitian because it is a real-valued diagonal matrix. -/
theorem oneBitBussgangGain_isHermitian {ι : Type*} [DecidableEq ι] (η : ℝ) (C : Matrix ι ι ℂ) :
    (oneBitBussgangGain η C).IsHermitian := by
  rw [oneBitBussgangGain_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)

/-- `oneBitBussgangGain η C` is positive semidefinite for all `η : ℝ` (vanishing when `η ≤ 0`). -/
theorem oneBitBussgangGain_posSemidef {ι : Type*} [DecidableEq ι] (η : ℝ)
    (C : Matrix ι ι ℂ) :
    (oneBitBussgangGain η C).PosSemidef := by
  rw [oneBitBussgangGain_def, Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.zero_le_real]
  exact mul_nonneg (Real.sqrt_nonneg ((2 / Real.pi) * η))
    (inv_nonneg.mpr (Real.sqrt_nonneg (C i i).re))

/-- `oneBitBussgangGain η C` is positive definite whenever `0 < η` and every diagonal entry of `C`
has strictly positive real part. -/
theorem oneBitBussgangGain_posDef {ι : Type*} [DecidableEq ι] {η : ℝ} (hη : 0 < η)
    {C : Matrix ι ι ℂ} (hdiag : ∀ i, 0 < (C i i).re) :
    (oneBitBussgangGain η C).PosDef := by
  rw [oneBitBussgangGain_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  rw [Complex.zero_lt_real]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (inv_pos.mpr (Real.sqrt_pos.mpr (hdiag i)))

/-- Complex Van Vleck arcsine covariance matrix of `oneBitQuant η z` for `z ~ CN(0, C)`. -/
@[expose]
def oneBitArcsineCov {ι : Type*} (η : ℝ) (C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (((2 / Real.pi) * η : ℝ) : ℂ) *
    ((Real.arcsin ((C i j).re / Real.sqrt ((C i i).re * (C j j).re)) : ℂ) +
      Complex.I * (Real.arcsin ((C i j).im / Real.sqrt ((C i i).re * (C j j).re)) : ℂ))

/-- Definitional unfolding of `oneBitArcsineCov`. -/
theorem oneBitArcsineCov_def {ι : Type*} (η : ℝ) (C : Matrix ι ι ℂ) :
    oneBitArcsineCov η C = Matrix.of fun i j ↦ (((2 / Real.pi) * η : ℝ) : ℂ) *
      ((Real.arcsin ((C i j).re / Real.sqrt ((C i i).re * (C j j).re)) : ℂ) +
        Complex.I * (Real.arcsin ((C i j).im / Real.sqrt ((C i i).re * (C j j).re)) : ℂ)) :=
  rfl

/-- Entrywise evaluation of `oneBitArcsineCov`. -/
@[simp, grind =]
theorem oneBitArcsineCov_apply {ι : Type*} (η : ℝ) (C : Matrix ι ι ℂ) (i j : ι) :
    oneBitArcsineCov η C i j = (((2 / Real.pi) * η : ℝ) : ℂ) *
      ((Real.arcsin ((C i j).re / Real.sqrt ((C i i).re * (C j j).re)) : ℂ) +
        Complex.I * (Real.arcsin ((C i j).im / Real.sqrt ((C i i).re * (C j j).re)) : ℂ)) :=
  rfl

/-- When `C` is Hermitian and `0 < (C i i).re`, the `(i, i)` diagonal entry of
`oneBitArcsineCov η C` equals `(η : ℂ)`. -/
theorem oneBitArcsineCov_diag {ι : Type*} (η : ℝ) {C : Matrix ι ι ℂ} (hC : C.IsHermitian)
    {i : ι} (hi : 0 < (C i i).re) :
    oneBitArcsineCov η C i i = (η : ℂ) := by
  have him : (C i i).im = 0 := Complex.conj_eq_iff_im.mp (by simpa using hC.apply i i)
  have hsqrt : Real.sqrt ((C i i).re * (C i i).re) = (C i i).re :=
    Real.sqrt_mul_self hi.le
  rw [oneBitArcsineCov_apply, hsqrt, div_self hi.ne', him, zero_div, Real.arcsin_one,
    Real.arcsin_zero]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Whenever `C` is Hermitian, `oneBitArcsineCov η C` is Hermitian. -/
theorem oneBitArcsineCov_isHermitian {ι : Type*} (η : ℝ) {C : Matrix ι ι ℂ}
    (hC : C.IsHermitian) :
    (oneBitArcsineCov η C).IsHermitian := by
  ext i j
  have hji : star (C j i) = C i j := hC.apply i j
  have hre : (C j i).re = (C i j).re := by
    have := congrArg Complex.re hji
    simpa using this
  have him : (C j i).im = -(C i j).im := by
    have := congrArg Complex.im hji
    have hconj : -(C j i).im = (C i j).im := by simpa using this
    linarith
  simp only [Matrix.conjTranspose_apply, oneBitArcsineCov_apply, Complex.star_def, map_mul,
    map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, hre, him,
    mul_comm (C j j).re (C i i).re, neg_div, Real.arcsin_neg, Complex.ofReal_neg]
  ring

end Defs

/-! ### 2. Real-Gaussian Bussgang Helper -/

section RealBussgang

/-- Product of `Real.sign ⟪u, g⟫_ℝ` and `⟪v, g⟫_ℝ` is integrable under `stdGaussian E`. -/
theorem integrable_sign_inner_mul_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u v : E) :
    Integrable (fun g ↦ Real.sign ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ) (stdGaussian E) := by
  have hv_int : Integrable (fun g ↦ ⟪v, g⟫_ℝ) (stdGaussian E) :=
    (innerSL ℝ v).integrable_comp IsGaussian.integrable_id
  have hmeas : Measurable (fun g ↦ Real.sign ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ) :=
    (TauCeti.measurable_real_sign.comp (continuous_const.inner continuous_id).measurable).mul
      (continuous_const.inner continuous_id).measurable
  refine hv_int.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le_one _)

/-- **Real Gaussian Bussgang helper**: for `u ≠ 0` and any `v : E`,
`∫ g, Real.sign ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ ∂stdGaussian E = √(2 / π) * (⟪u, v⟫_ℝ / ‖u‖)`. -/
theorem integral_sign_inner_mul_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : u ≠ 0) (v : E) :
    ∫ g, Real.sign ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ ∂stdGaussian E =
      Real.sqrt (2 / Real.pi) * (⟪u, v⟫_ℝ / ‖u‖) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let c : ℝ := ⟪u, v⟫_ℝ / ‖u‖ ^ 2
  let w : E := v - c • u
  have huw : ⟪u, w⟫_ℝ = 0 := by
    dsimp only [w, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
    ring
  have hsplit : (fun g : E ↦ Real.sign ⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ) =
      fun g ↦ c * (Real.sign ⟪u, g⟫_ℝ * ⟪u, g⟫_ℝ) + Real.sign ⟪u, g⟫_ℝ * ⟪w, g⟫_ℝ := by
    funext g
    have hv : v = c • u + w := by simp [w]
    conv_lhs => rw [hv, inner_add_left, real_inner_smul_left]
    ring
  have h1_int : Integrable (fun g ↦ c * (Real.sign ⟪u, g⟫_ℝ * ⟪u, g⟫_ℝ)) (stdGaussian E) :=
    (integrable_sign_inner_mul_inner_stdGaussian u u).const_mul c
  have h2_int : Integrable (fun g ↦ Real.sign ⟪u, g⟫_ℝ * ⟪w, g⟫_ℝ) (stdGaussian E) :=
    integrable_sign_inner_mul_inner_stdGaussian u w
  have hmap_u : (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 (‖u‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hint_abs : ∫ g, Real.sign ⟪u, g⟫_ℝ * ⟪u, g⟫_ℝ ∂stdGaussian E =
      Real.sqrt (2 / Real.pi) * ‖u‖ := by
    have habs : (fun g : E ↦ Real.sign ⟪u, g⟫_ℝ * ⟪u, g⟫_ℝ) = fun g ↦ |⟪u, g⟫_ℝ| :=
      funext fun g ↦ sign_mul_self ⟪u, g⟫_ℝ
    rw [habs]
    have hpull : ∫ g, |⟪u, g⟫_ℝ| ∂stdGaussian E =
        ∫ x : ℝ, |x| ∂((stdGaussian E).map (innerSL ℝ u)) := by
      rw [integral_map (innerSL ℝ u).continuous.measurable.aemeasurable
        (continuous_abs.measurable.aestronglyMeasurable)]
      simp [innerSL_apply_apply]
    rw [hpull, hmap_u, TauCeti.Probability.integral_abs_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg ‖u‖), show 2 * ‖u‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖u‖ ^ 2
        by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hu_pos.le]
  have hint_orth : ∫ g, Real.sign ⟪u, g⟫_ℝ * ⟪w, g⟫_ℝ ∂stdGaussian E = 0 := by
    let L : E →L[ℝ] ℝ × ℝ := (innerSL ℝ u).prod (innerSL ℝ w)
    have hgauss : HasGaussianLaw (fun g : E ↦ (⟪u, g⟫_ℝ, ⟪w, g⟫_ℝ)) (stdGaussian E) := by
      simpa [L, ContinuousLinearMap.prod_apply, innerSL_apply_apply] using
        (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun L
    have hcov : cov[fun g : E ↦ ⟪u, g⟫_ℝ, fun g ↦ ⟪w, g⟫_ℝ; stdGaussian E] = 0 := by
      have hc0 := covarianceBilin_apply_eq_cov (μ := stdGaussian E) IsGaussian.memLp_two_id u w
      rw [covarianceBilin_stdGaussian, innerSL_apply_apply, huw] at hc0
      exact hc0.symm
    have hind : IndepFun (fun g : E ↦ ⟪u, g⟫_ℝ) (fun g ↦ ⟪w, g⟫_ℝ) (stdGaussian E) :=
      hgauss.indepFun_of_covariance_eq_zero hcov
    have hind_sign : IndepFun (fun g : E ↦ Real.sign ⟪u, g⟫_ℝ) (fun g ↦ ⟪w, g⟫_ℝ)
        (stdGaussian E) :=
      hind.comp TauCeti.measurable_real_sign measurable_id
    have hm1 : AEStronglyMeasurable (fun g : E ↦ Real.sign ⟪u, g⟫_ℝ) (stdGaussian E) :=
      (TauCeti.measurable_real_sign.comp
        (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun g : E ↦ ⟪w, g⟫_ℝ) (stdGaussian E) :=
      (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_sign hm1 hm2,
      integral_sign_inner_stdGaussian u, zero_mul]
  rw [hsplit, integral_add h1_int h2_int, integral_const_mul, hint_abs, hint_orth, add_zero]
  dsimp only [c]
  field_simp [hu_pos.ne']

end RealBussgang

/-! ### 3. Pushforward Decomposition for Proper Complex Gaussians -/

section ProperComplexGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def complexGaussianPushforward (C : Matrix ι ι ℂ) :
    EuclideanSpace ℝ (ι ⊕ ι) → (ι → ℂ) :=
  fun g ↦ (complexToRealEuclidean ι).symm
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C)) g)

private lemma continuous_complexGaussianPushforward (C : Matrix ι ι ℂ) :
    Continuous (complexGaussianPushforward C) := by
  unfold complexGaussianPushforward
  fun_prop

private lemma map_complexGaussianPushforward_stdGaussian (C : Matrix ι ι ℂ) :
    (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map (complexGaussianPushforward C) =
      properComplexGaussianMeasure 0 C := by
  have hcomp : complexGaussianPushforward C =
      (complexToRealEuclidean ι).symm ∘
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C))) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    properComplexGaussianMeasure_def, map_zero]

private def complexGaussianRowVec (C : Matrix ι ι ℂ) (a : ι ⊕ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C))
    (EuclideanSpace.basisFun (ι ⊕ ι) ℝ a)

private lemma inner_complexGaussianRowVec (C : Matrix ι ι ℂ) (a : ι ⊕ ι)
    (g : EuclideanSpace ℝ (ι ⊕ ι)) :
    ⟪complexGaussianRowVec C a, g⟫_ℝ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (complexGaussianRealCovariance C)) g a := by
  let R := CFC.sqrt (complexGaussianRealCovariance C)
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  dsimp only [complexGaussianRowVec]
  rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hR_herm.eq]
  simp [PiLp.inner_apply, R]

private lemma complexGaussianPushforward_re (C : Matrix ι ι ℂ) (g : EuclideanSpace ℝ (ι ⊕ ι))
    (i : ι) :
    (complexGaussianPushforward C g i).re = ⟪complexGaussianRowVec C (Sum.inl i), g⟫_ℝ := by
  rw [complexGaussianPushforward, TauCeti.complexToRealEuclidean_symm_apply_re,
    inner_complexGaussianRowVec]

private lemma complexGaussianPushforward_im (C : Matrix ι ι ℂ) (g : EuclideanSpace ℝ (ι ⊕ ι))
    (i : ι) :
    (complexGaussianPushforward C g i).im = ⟪complexGaussianRowVec C (Sum.inr i), g⟫_ℝ := by
  rw [complexGaussianPushforward, TauCeti.complexToRealEuclidean_symm_apply_im,
    inner_complexGaussianRowVec]

private lemma inner_complexGaussianRowVec_self {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (a b : ι ⊕ ι) :
    ⟪complexGaussianRowVec C a, complexGaussianRowVec C b⟫_ℝ =
      complexGaussianRealCovariance C a b := by
  let S := complexGaussianRealCovariance C
  let R := CFC.sqrt S
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff C).mpr hC
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hRR : Rᴴ * R = S := by
    rw [hR_herm.eq]
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  dsimp only [complexGaussianRowVec]
  rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmat : (Matrix.toEuclideanLin Rᴴ)
      ((Matrix.toEuclideanLin R) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ b)) =
      Matrix.toEuclideanLin S (EuclideanSpace.basisFun (ι ⊕ ι) ℝ b) := by
    ext k
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hRR]
  rw [hmat]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.mulVec, dotProduct,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S]

private lemma norm_complexGaussianRowVec_inl {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ‖complexGaussianRowVec C (Sum.inl i)‖ = Real.sqrt ((C i i).re / 2) := by
  have hsq : ‖complexGaussianRowVec C (Sum.inl i)‖ ^ 2 = (C i i).re / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_complexGaussianRowVec_self hC,
      complexGaussianRealCovariance_inl_inl]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_complexGaussianRowVec_inr {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ‖complexGaussianRowVec C (Sum.inr i)‖ = Real.sqrt ((C i i).re / 2) := by
  have hsq : ‖complexGaussianRowVec C (Sum.inr i)‖ ^ 2 = (C i i).re / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_complexGaussianRowVec_self hC,
      complexGaussianRealCovariance_inr_inr]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma complexGaussianRowVec_ne_zero_of_pos {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    {i : ι} (hi : 0 < (C i i).re) :
    complexGaussianRowVec C (Sum.inl i) ≠ 0 ∧ complexGaussianRowVec C (Sum.inr i) ≠ 0 := by
  have hnorm_pos : 0 < Real.sqrt ((C i i).re / 2) := Real.sqrt_pos.mpr (half_pos hi)
  refine ⟨norm_ne_zero_iff.mp ?_, norm_ne_zero_iff.mp ?_⟩
  · rw [norm_complexGaussianRowVec_inl hC]
    exact hnorm_pos.ne'
  · rw [norm_complexGaussianRowVec_inr hC]
    exact hnorm_pos.ne'

/-! ### 4. Almost-Sure Nonvanishing and Zero Expectation -/

/-- When `C` is positive semidefinite and `(C i i).re > 0`, the real and imaginary parts of
coordinate `i` are almost surely nonzero under `properComplexGaussianMeasure 0 C`. -/
theorem ae_re_im_ne_zero_properComplexGaussianMeasure {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    {i : ι} (hi : 0 < (C i i).re) :
    ∀ᵐ z ∂properComplexGaussianMeasure 0 C, (z i).re ≠ 0 ∧ (z i).im ≠ 0 := by
  obtain ⟨hre_ne, him_ne⟩ := complexGaussianRowVec_ne_zero_of_pos hC hi
  have hae_std : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)),
      (complexGaussianPushforward C g i).re ≠ 0 ∧
        (complexGaussianPushforward C g i).im ≠ 0 := by
    filter_upwards [ae_inner_ne_zero_stdGaussian hre_ne,
      ae_inner_ne_zero_stdGaussian him_ne] with g hgr hgi
    rw [complexGaussianPushforward_re, complexGaussianPushforward_im]
    exact ⟨hgr, hgi⟩
  rw [← map_complexGaussianPushforward_stdGaussian C]
  have hset : MeasurableSet ({z : ι → ℂ | (z i).re ≠ 0} ∩ {z : ι → ℂ | (z i).im ≠ 0}) := by
    refine MeasurableSet.inter ?_ ?_
    · exact (measurableSet_singleton 0).compl.preimage
        (Complex.continuous_re.measurable.comp (measurable_pi_apply i))
    · exact (measurableSet_singleton 0).compl.preimage
        (Complex.continuous_im.measurable.comp (measurable_pi_apply i))
  simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using
    (ae_map_iff (continuous_complexGaussianPushforward C).measurable.aemeasurable hset).mpr hae_std

/-- When `C.PosSemidef`, `0 ≤ η`, and `∀ i, 0 < (C i i).re`, the total squared Euclidean norm
of `oneBitQuant η z` equals `(Fintype.card ι : ℝ) * η` almost surely under
`properComplexGaussianMeasure 0 C`. -/
theorem sum_norm_sq_oneBitQuant_ae_properComplexGaussianMeasure {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) (hdiag : ∀ i, 0 < (C i i).re) :
    ∀ᵐ z ∂properComplexGaussianMeasure 0 C,
      ∑ i : ι, ‖oneBitQuant η z i‖ ^ 2 = (Fintype.card ι : ℝ) * η := by
  have hae : ∀ᵐ z ∂properComplexGaussianMeasure 0 C, ∀ i, (z i).re ≠ 0 ∧ (z i).im ≠ 0 :=
    ae_all_iff.mpr fun i ↦ ae_re_im_ne_zero_properComplexGaussianMeasure hC (hdiag i)
  filter_upwards [hae] with z hz
  exact sum_norm_sq_oneBitQuant_of_ne_zero hη hz

/-- `oneBitQuant η` is Bochner integrable under `properComplexGaussianMeasure 0 C`. -/
theorem integrable_oneBitQuant_properComplexGaussianMeasure (η : ℝ) (C : Matrix ι ι ℂ) :
    Integrable (oneBitQuant η) (properComplexGaussianMeasure 0 C) := by
  refine Integrable.of_bound (measurable_oneBitQuant (ι := ι) η).aestronglyMeasurable
    (Real.sqrt η) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg η)]
  exact fun i ↦ norm_oneBitQuant_apply_le η z i

/-- Every centered proper complex Gaussian quantized vector `oneBitQuant η z` has mean zero. -/
theorem integral_oneBitQuant_properComplexGaussianMeasure (η : ℝ) (C : Matrix ι ι ℂ) :
    ∫ z, oneBitQuant η z ∂properComplexGaussianMeasure 0 C = 0 := by
  have hodd : Function.Odd (oneBitQuant (ι := ι) η) := fun z ↦ by
    ext i
    apply Complex.ext
    · simp only [oneBitQuant_apply_re, Pi.neg_apply, Complex.neg_re, Real.sign_neg]
      ring
    · simp only [oneBitQuant_apply_im, Pi.neg_apply, Complex.neg_im, Real.sign_neg]
      ring
  have h := IsGaussian.integral_comp_sub_eq_zero_of_odd (properComplexGaussianMeasure 0 C) hodd
  simpa only [id_eq, integral_id_properComplexGaussianMeasure, sub_zero] using h

/-! ### 5. Complex Bussgang Cross-Covariance Theorem -/

/-- The cross-covariance integrand `z ↦ oneBitQuant η z i * star (z j)` is Bochner integrable
under `properComplexGaussianMeasure 0 C`. -/
theorem integrable_oneBitQuant_mul_conj_properComplexGaussianMeasure (η : ℝ)
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ oneBitQuant η z i * star (z j)) (properComplexGaussianMeasure 0 C) := by
  have hzj : Integrable (fun z : ι → ℂ ↦ z j) (properComplexGaussianMeasure 0 C) :=
    (memLp_apply_properComplexGaussianMeasure 0 C j 1 (by simp)).integrable le_rfl
  have hm : AEStronglyMeasurable (fun z : ι → ℂ ↦ oneBitQuant η z i * star (z j))
      (properComplexGaussianMeasure 0 C) := by
    have h1 : Measurable fun z : ι → ℂ ↦ oneBitQuant η z i :=
      (measurable_pi_apply i).comp (measurable_oneBitQuant η)
    have h2 : Measurable fun z : ι → ℂ ↦ star (z j) :=
      continuous_star.measurable.comp (measurable_pi_apply j)
    exact (h1.mul h2).aestronglyMeasurable
  refine (hzj.norm.const_mul (Real.sqrt η)).mono' hm (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (norm_oneBitQuant_apply_le η z i) (norm_nonneg _)

/-- **Complex one-bit Bussgang cross-covariance (entrywise)**: for `C.PosSemidef`, `0 ≤ η`, and
`0 < (C i i).re`,
`∫ z, oneBitQuant η z i * star (z j) ∂properComplexGaussianMeasure 0 C =`
`(√((2 / π) * η) * (√(C i i).re)⁻¹ : ℂ) * C i j`. -/
theorem integral_oneBitQuant_mul_conj_properComplexGaussianMeasure {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) {i : ι} (hi : 0 < (C i i).re) (j : ι) :
    ∫ z, oneBitQuant η z i * star (z j) ∂properComplexGaussianMeasure 0 C =
      ((Real.sqrt ((2 / Real.pi) * η) * (Real.sqrt (C i i).re)⁻¹ : ℝ) : ℂ) * C i j := by
  have hmap_int : ∫ z, oneBitQuant η z i * star (z j) ∂properComplexGaussianMeasure 0 C =
      ∫ g, oneBitQuant η (complexGaussianPushforward C g) i *
        star (complexGaussianPushforward C g j) ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)) := by
    rw [← map_complexGaussianPushforward_stdGaussian C, integral_map]
    · exact (continuous_complexGaussianPushforward C).measurable.aemeasurable
    · rw [map_complexGaussianPushforward_stdGaussian C]
      exact (integrable_oneBitQuant_mul_conj_properComplexGaussianMeasure η C i j).1
  have hint_g : Integrable (fun g : EuclideanSpace ℝ (ι ⊕ ι) ↦
      oneBitQuant η (complexGaussianPushforward C g) i *
        star (complexGaussianPushforward C g j)) (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
    have h := integrable_oneBitQuant_mul_conj_properComplexGaussianMeasure η C i j
    rw [← map_complexGaussianPushforward_stdGaussian C] at h
    exact (integrable_map_measure h.1
      (continuous_complexGaussianPushforward C).measurable.aemeasurable).mp h
  let uR := complexGaussianRowVec C (Sum.inl i)
  let uI := complexGaussianRowVec C (Sum.inr i)
  let vR := complexGaussianRowVec C (Sum.inl j)
  let vI := complexGaussianRowVec C (Sum.inr j)
  obtain ⟨huR_ne, huI_ne⟩ := complexGaussianRowVec_ne_zero_of_pos hC hi
  let c : ℝ := Real.sqrt (η / 2)
  have hc_sq : c = Real.sqrt η / Real.sqrt 2 := Real.sqrt_div hη 2
  have hRR_int : Integrable (fun g ↦ Real.sign ⟪uR, g⟫_ℝ * ⟪vR, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_inner_stdGaussian uR vR
  have hII_int : Integrable (fun g ↦ Real.sign ⟪uI, g⟫_ℝ * ⟪vI, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_inner_stdGaussian uI vI
  have hIR_int : Integrable (fun g ↦ Real.sign ⟪uI, g⟫_ℝ * ⟪vR, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_inner_stdGaussian uI vR
  have hRI_int : Integrable (fun g ↦ Real.sign ⟪uR, g⟫_ℝ * ⟪vI, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_inner_stdGaussian uR vI
  have hre_pt : ∀ g, (oneBitQuant η (complexGaussianPushforward C g) i *
      star (complexGaussianPushforward C g j)).re =
      c * (Real.sign ⟪uR, g⟫_ℝ * ⟪vR, g⟫_ℝ + Real.sign ⟪uI, g⟫_ℝ * ⟪vI, g⟫_ℝ) := fun g ↦ by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      oneBitQuant_apply_re, oneBitQuant_apply_im, complexGaussianPushforward_re,
      complexGaussianPushforward_im, uR, uI, vR, vI, c]
    ring
  have him_pt : ∀ g, (oneBitQuant η (complexGaussianPushforward C g) i *
      star (complexGaussianPushforward C g j)).im =
      c * (Real.sign ⟪uI, g⟫_ℝ * ⟪vR, g⟫_ℝ - Real.sign ⟪uR, g⟫_ℝ * ⟪vI, g⟫_ℝ) := fun g ↦ by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      oneBitQuant_apply_re, oneBitQuant_apply_im, complexGaussianPushforward_re,
      complexGaussianPushforward_im, uR, uI, vR, vI, c]
    ring
  have huR_norm : ‖uR‖ = Real.sqrt ((C i i).re / 2) := norm_complexGaussianRowVec_inl hC i
  have huI_norm : ‖uI‖ = Real.sqrt ((C i i).re / 2) := norm_complexGaussianRowVec_inr hC i
  have huv_RR : ⟪uR, vR⟫_ℝ = (C i j).re / 2 := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inl_inl]
  have huv_II : ⟪uI, vI⟫_ℝ = (C i j).re / 2 := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inr_inr]
  have huv_IR : ⟪uI, vR⟫_ℝ = (C i j).im / 2 := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inr_inl]
  have huv_RI : ⟪uR, vI⟫_ℝ = -(C i j).im / 2 := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inl_inr]
  have hfactor : c * (Real.sqrt (2 / Real.pi) * (Real.sqrt ((C i i).re / 2))⁻¹) =
      Real.sqrt ((2 / Real.pi) * η) * (Real.sqrt (C i i).re)⁻¹ := by
    rw [hc_sq, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two Real.pi,
      Real.sqrt_div hi.le 2]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have ha : Real.sqrt (C i i).re ≠ 0 := Real.sqrt_ne_zero'.mpr hi
    field_simp
  rw [hmap_int]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint_g, RCLike.re_eq_complex_re]
    simp_rw [hre_pt]
    rw [integral_const_mul, integral_add hRR_int hII_int,
      integral_sign_inner_mul_inner_stdGaussian huR_ne vR,
      integral_sign_inner_mul_inner_stdGaussian huI_ne vI,
      huR_norm, huI_norm, huv_RR, huv_II]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hfactor]
    ring
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint_g, RCLike.im_eq_complex_im]
    simp_rw [him_pt]
    rw [integral_const_mul, integral_sub hIR_int hRI_int,
      integral_sign_inner_mul_inner_stdGaussian huI_ne vR,
      integral_sign_inner_mul_inner_stdGaussian huR_ne vI,
      huI_norm, huR_norm, huv_IR, huv_RI]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← hfactor]
    ring

/-- **Complex one-bit Bussgang cross-covariance (matrix form)**: when `C.PosSemidef`, `0 ≤ η`,
and `∀ i, 0 < (C i i).re`,
`Matrix.of (fun i j ↦ ∫ z, oneBitQuant η z i * star (z j) ∂properComplexGaussianMeasure 0 C) =`
`oneBitBussgangGain η C * C`. -/
theorem matrix_crossCov_oneBitQuant_properComplexGaussianMeasure {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) (hdiag : ∀ i, 0 < (C i i).re) :
    Matrix.of (fun i j ↦ ∫ z, oneBitQuant η z i * star (z j) ∂properComplexGaussianMeasure 0 C) =
      oneBitBussgangGain η C * C := by
  ext i j
  rw [Matrix.of_apply, oneBitBussgangGain_def, Matrix.diagonal_mul,
    integral_oneBitQuant_mul_conj_properComplexGaussianMeasure hC hη (hdiag i) j]

/-! ### 6. Complex Van Vleck Arcsine Covariance Theorem -/

/-- The arcsine covariance integrand `z ↦ oneBitQuant η z i * star (oneBitQuant η z j)` is
Bochner integrable under `properComplexGaussianMeasure 0 C`. -/
theorem integrable_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure (η : ℝ)
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ oneBitQuant η z i * star (oneBitQuant η z j))
      (properComplexGaussianMeasure 0 C) := by
  have hm : AEStronglyMeasurable
      (fun z : ι → ℂ ↦ oneBitQuant η z i * star (oneBitQuant η z j))
      (properComplexGaussianMeasure 0 C) := by
    have h1 : Measurable fun z : ι → ℂ ↦ oneBitQuant η z i :=
      (measurable_pi_apply i).comp (measurable_oneBitQuant η)
    have h2 : Measurable fun z : ι → ℂ ↦ star (oneBitQuant η z j) :=
      continuous_star.measurable.comp ((measurable_pi_apply j).comp (measurable_oneBitQuant η))
    exact (h1.mul h2).aestronglyMeasurable
  refine Integrable.of_bound hm (Real.sqrt η * Real.sqrt η) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul (norm_oneBitQuant_apply_le η z i) (norm_oneBitQuant_apply_le η z j)
    (norm_nonneg _) (Real.sqrt_nonneg η)

/-- **Complex Van Vleck arcsine covariance (entrywise)**: for `C.PosSemidef`, `0 ≤ η`,
`0 < (C i i).re`, and `0 < (C j j).re`,
`∫ z, oneBitQuant η z i * star (oneBitQuant η z j) ∂properComplexGaussianMeasure 0 C =`
`oneBitArcsineCov η C i j`. -/
theorem integral_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) {i j : ι} (hi : 0 < (C i i).re)
    (hj : 0 < (C j j).re) :
    ∫ z, oneBitQuant η z i * star (oneBitQuant η z j) ∂properComplexGaussianMeasure 0 C =
      oneBitArcsineCov η C i j := by
  have hmap_int :
      ∫ z, oneBitQuant η z i * star (oneBitQuant η z j) ∂properComplexGaussianMeasure 0 C =
        ∫ g, oneBitQuant η (complexGaussianPushforward C g) i *
          star (oneBitQuant η (complexGaussianPushforward C g) j)
          ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)) := by
    rw [← map_complexGaussianPushforward_stdGaussian C, integral_map]
    · exact (continuous_complexGaussianPushforward C).measurable.aemeasurable
    · rw [map_complexGaussianPushforward_stdGaussian C]
      exact (integrable_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure η C i j).1
  have hint_g : Integrable (fun g : EuclideanSpace ℝ (ι ⊕ ι) ↦
      oneBitQuant η (complexGaussianPushforward C g) i *
        star (oneBitQuant η (complexGaussianPushforward C g) j))
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
    have h := integrable_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure η C i j
    rw [← map_complexGaussianPushforward_stdGaussian C] at h
    exact (integrable_map_measure h.1
      (continuous_complexGaussianPushforward C).measurable.aemeasurable).mp h
  let uR := complexGaussianRowVec C (Sum.inl i)
  let uI := complexGaussianRowVec C (Sum.inr i)
  let vR := complexGaussianRowVec C (Sum.inl j)
  let vI := complexGaussianRowVec C (Sum.inr j)
  obtain ⟨huR_ne, huI_ne⟩ := complexGaussianRowVec_ne_zero_of_pos hC hi
  obtain ⟨hvR_ne, hvI_ne⟩ := complexGaussianRowVec_ne_zero_of_pos hC hj
  let c : ℝ := Real.sqrt (η / 2)
  have hc_sq : c ^ 2 = η / 2 := Real.sq_sqrt (by positivity)
  have hRR_int : Integrable (fun g ↦ Real.sign ⟪uR, g⟫_ℝ * Real.sign ⟪vR, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_sign_inner_stdGaussian uR vR
  have hII_int : Integrable (fun g ↦ Real.sign ⟪uI, g⟫_ℝ * Real.sign ⟪vI, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_sign_inner_stdGaussian uI vI
  have hIR_int : Integrable (fun g ↦ Real.sign ⟪uI, g⟫_ℝ * Real.sign ⟪vR, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_sign_inner_stdGaussian uI vR
  have hRI_int : Integrable (fun g ↦ Real.sign ⟪uR, g⟫_ℝ * Real.sign ⟪vI, g⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    integrable_sign_inner_mul_sign_inner_stdGaussian uR vI
  have hre_pt : ∀ g, (oneBitQuant η (complexGaussianPushforward C g) i *
      star (oneBitQuant η (complexGaussianPushforward C g) j)).re =
      c ^ 2 * (Real.sign ⟪uR, g⟫_ℝ * Real.sign ⟪vR, g⟫_ℝ +
        Real.sign ⟪uI, g⟫_ℝ * Real.sign ⟪vI, g⟫_ℝ) := fun g ↦ by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      oneBitQuant_apply_re, oneBitQuant_apply_im, complexGaussianPushforward_re,
      complexGaussianPushforward_im, uR, uI, vR, vI, c]
    ring
  have him_pt : ∀ g, (oneBitQuant η (complexGaussianPushforward C g) i *
      star (oneBitQuant η (complexGaussianPushforward C g) j)).im =
      c ^ 2 * (Real.sign ⟪uI, g⟫_ℝ * Real.sign ⟪vR, g⟫_ℝ -
        Real.sign ⟪uR, g⟫_ℝ * Real.sign ⟪vI, g⟫_ℝ) := fun g ↦ by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      oneBitQuant_apply_re, oneBitQuant_apply_im, complexGaussianPushforward_re,
      complexGaussianPushforward_im, uR, uI, vR, vI, c]
    ring
  have hnorm_prod : Real.sqrt ((C i i).re / 2) * Real.sqrt ((C j j).re / 2) =
      Real.sqrt ((C i i).re * (C j j).re) / 2 := by
    rw [← Real.sqrt_mul (by positivity), show ((C i i).re / 2) * ((C j j).re / 2) =
        ((C i i).re * (C j j).re) / 4 by ring,
      Real.sqrt_div (mul_nonneg hi.le hj.le) 4, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hratio_RR : ⟪uR, vR⟫_ℝ / (‖uR‖ * ‖vR‖) =
      (C i j).re / Real.sqrt ((C i i).re * (C j j).re) := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inl_inl,
      norm_complexGaussianRowVec_inl hC, norm_complexGaussianRowVec_inl hC, hnorm_prod]
    ring
  have hratio_II : ⟪uI, vI⟫_ℝ / (‖uI‖ * ‖vI‖) =
      (C i j).re / Real.sqrt ((C i i).re * (C j j).re) := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inr_inr,
      norm_complexGaussianRowVec_inr hC, norm_complexGaussianRowVec_inr hC, hnorm_prod]
    ring
  have hratio_IR : ⟪uI, vR⟫_ℝ / (‖uI‖ * ‖vR‖) =
      (C i j).im / Real.sqrt ((C i i).re * (C j j).re) := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inr_inl,
      norm_complexGaussianRowVec_inr hC, norm_complexGaussianRowVec_inl hC, hnorm_prod]
    ring
  have hratio_RI : ⟪uR, vI⟫_ℝ / (‖uR‖ * ‖vI‖) =
      -((C i j).im / Real.sqrt ((C i i).re * (C j j).re)) := by
    rw [inner_complexGaussianRowVec_self hC, complexGaussianRealCovariance_inl_inr,
      norm_complexGaussianRowVec_inl hC, norm_complexGaussianRowVec_inr hC, hnorm_prod]
    ring
  rw [hmap_int]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint_g, RCLike.re_eq_complex_re]
    simp_rw [hre_pt]
    rw [integral_const_mul, integral_add hRR_int hII_int,
      integral_sign_inner_mul_sign_inner_stdGaussian huR_ne hvR_ne,
      integral_sign_inner_mul_sign_inner_stdGaussian huI_ne hvI_ne,
      hratio_RR, hratio_II, hc_sq]
    simp only [oneBitArcsineCov_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]
    ring
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint_g, RCLike.im_eq_complex_im]
    simp_rw [him_pt]
    rw [integral_const_mul, integral_sub hIR_int hRI_int,
      integral_sign_inner_mul_sign_inner_stdGaussian huI_ne hvR_ne,
      integral_sign_inner_mul_sign_inner_stdGaussian huR_ne hvI_ne,
      hratio_IR, hratio_RI, Real.arcsin_neg, hc_sq]
    simp only [oneBitArcsineCov_apply, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul]
    ring

/-- **Complex Van Vleck arcsine covariance (matrix form)**: when `C.PosSemidef`, `0 ≤ η`, and
`∀ i, 0 < (C i i).re`,
`Matrix.of (fun i j ↦ ∫ z, oneBitQuant η z i * star (oneBitQuant η z j)`
`  ∂properComplexGaussianMeasure 0 C) = oneBitArcsineCov η C`. -/
theorem matrix_cov_oneBitQuant_properComplexGaussianMeasure {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) (hdiag : ∀ i, 0 < (C i i).re) :
    Matrix.of (fun i j ↦
        ∫ z, oneBitQuant η z i * star (oneBitQuant η z j) ∂properComplexGaussianMeasure 0 C) =
      oneBitArcsineCov η C := by
  ext i j
  rw [Matrix.of_apply,
    integral_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure
      hC hη (hdiag i) (hdiag j)]

end ProperComplexGaussian

/-! ### 7. Positive Semidefiniteness and Positive Definiteness of `oneBitArcsineCov` -/

section Positivity

private lemma star_dotProduct_mulVec_oneBitArcsineCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) (hdiag : ∀ i, 0 < (C i i).re)
    (v : ι → ℂ) :
    star v ⬝ᵥ (oneBitArcsineCov η C *ᵥ v) =
      ((∫ z, ‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 ∂properComplexGaussianMeasure 0 C : ℝ) : ℂ) := by
  have hint : ∀ i j : ι, Integrable (fun z : ι → ℂ ↦
      (star (v i) * v j) * (oneBitQuant η z i * star (oneBitQuant η z j)))
      (properComplexGaussianMeasure 0 C) := fun i j ↦
    (integrable_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure η C i j).const_mul _
  have hnorm_sq : ∀ z : ι → ℂ, ((‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : ι, ∑ j : ι, (star (v i) * v j) * (oneBitQuant η z i * star (oneBitQuant η z j)) := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [Complex.star_def, dotProduct, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Pi.star_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    star v ⬝ᵥ (oneBitArcsineCov η C *ᵥ v)
      = ∑ i : ι, ∑ j : ι, (star (v i) * v j) *
          ∫ z, oneBitQuant η z i * star (oneBitQuant η z j) ∂properComplexGaussianMeasure 0 C := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
          integral_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure
            hC hη (hdiag _) (hdiag _)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ i : ι, ∑ j : ι,
          ∫ z, (star (v i) * v j) * (oneBitQuant η z i * star (oneBitQuant η z j))
            ∂properComplexGaussianMeasure 0 C := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul]
    _ = ∫ z, ∑ i : ι, ∑ j : ι,
          (star (v i) * v j) * (oneBitQuant η z i * star (oneBitQuant η z j))
            ∂properComplexGaussianMeasure 0 C := by
        simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    _ = ∫ z, ((‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 : ℝ) : ℂ) ∂properComplexGaussianMeasure 0 C := by
        simp_rw [hnorm_sq]
    _ = ((∫ z, ‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 ∂properComplexGaussianMeasure 0 C : ℝ) : ℂ) :=
        integral_ofReal

/-- `oneBitArcsineCov η C` is positive semidefinite whenever `C.PosSemidef`, `0 ≤ η`, and
`∀ i, 0 < (C i i).re`. -/
theorem posSemidef_oneBitArcsineCov {ι : Type*} [Finite ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) (hdiag : ∀ i, 0 < (C i i).re) :
    (oneBitArcsineCov η C).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (oneBitArcsineCov_isHermitian η hC.isHermitian) fun v ↦ ?_
  rw [star_dotProduct_mulVec_oneBitArcsineCov hC hη hdiag v, Complex.zero_le_real]
  exact integral_nonneg fun z ↦ sq_nonneg _

private lemma support_properComplexGaussianMeasure_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (properComplexGaussianMeasure 0 C).support = Set.univ := by
  have hS : (complexGaussianRealCovariance C).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C).mpr hC
  have hrange : LinearMap.range (Matrix.toEuclideanLin (complexGaussianRealCovariance C)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨WithLp.toLp 2 ((complexGaussianRealCovariance C)⁻¹ *ᵥ y.ofLp), ?_⟩
    have hunit : IsUnit (complexGaussianRealCovariance C).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
    ext a
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit]
  rw [support_properComplexGaussianMeasure hC.posSemidef 0, hrange]
  ext z
  simp

private lemma sign_eq_of_bool_mul_pos {t : Bool} {r : ℝ}
    (hr : 0 < (if t then (1 : ℝ) else -1) * r) :
    Real.sign r = if t then 1 else -1 := by
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_pos] at hr
    simpa using Real.sign_of_neg hr
  · simp only [↓reduceIte, one_mul] at hr
    simpa using Real.sign_of_pos hr

/-- `oneBitArcsineCov η C` is strictly positive definite whenever `C.PosDef` and `0 < η`. -/
theorem posDef_oneBitArcsineCov {ι : Type*} [Finite ι] {C : Matrix ι ι ℂ} (hC : C.PosDef)
    {η : ℝ} (hη : 0 < η) :
    (oneBitArcsineCov η C).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have hdiag : ∀ i, 0 < (C i i).re := fun i ↦ (Complex.pos_iff.mp (hC.diag_pos (i := i))).1
  have hpsd := posSemidef_oneBitArcsineCov hC.posSemidef hη.le hdiag
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) (Ne.symm fun hzero ↦ hv ?_)
  have hint_zero :
      ∫ z, ‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 ∂properComplexGaussianMeasure 0 C = 0 := by
    have h := star_dotProduct_mulVec_oneBitArcsineCov hC.posSemidef hη.le hdiag v
    rw [hzero, eq_comm, Complex.ofReal_eq_zero] at h
    exact h
  have hint_sq :
      Integrable (fun z ↦ ‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2)
        (properComplexGaussianMeasure 0 C) := by
    have hmeas : Measurable fun z : ι → ℂ ↦ ‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 := by
      have hm1 : Measurable fun z : ι → ℂ ↦ star v ⬝ᵥ oneBitQuant η z :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp (measurable_oneBitQuant η))
      exact (continuous_norm.measurable.comp hm1).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((∑ i : ι, ‖v i‖ * Real.sqrt η) ^ 2) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖star v ⬝ᵥ oneBitQuant η z‖ ≤ ∑ i : ι, ‖v i‖ * Real.sqrt η := by
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simp only [Pi.star_apply, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (norm_oneBitQuant_apply_le η z i) (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hae_sq :
      ∀ᵐ z ∂properComplexGaussianMeasure 0 C, ‖star v ⬝ᵥ oneBitQuant η z‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint_zero
  have hae : ∀ᵐ z ∂properComplexGaussianMeasure 0 C, star v ⬝ᵥ oneBitQuant η z = 0 := by
    filter_upwards [hae_sq] with z hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  let sgn : Bool → ℝ := fun t ↦ if t then 1 else -1
  have hpattern : ∀ a b : ι → Bool,
      ∑ i : ι, star (v i) * ((Real.sqrt (η / 2) : ℝ) : ℂ) *
        ((sgn (a i) : ℂ) + Complex.I * (sgn (b i) : ℂ)) = 0 := by
    intro a b
    let O : Set (ι → ℂ) :=
      (⋂ i : ι, {z : ι → ℂ | 0 < sgn (a i) * (z i).re}) ∩
        (⋂ i : ι, {z : ι → ℂ | 0 < sgn (b i) * (z i).im})
    have hO_open : IsOpen O := by
      refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_)
        (isOpen_iInter_of_finite fun i ↦ ?_)
      · exact isOpen_lt continuous_const
          (continuous_const.mul (Complex.continuous_re.comp (continuous_apply i)))
      · exact isOpen_lt continuous_const
          (continuous_const.mul (Complex.continuous_im.comp (continuous_apply i)))
    let z₀ : ι → ℂ := fun i ↦ (sgn (a i) : ℂ) + Complex.I * (sgn (b i) : ℂ)
    have hz₀ : z₀ ∈ O := by
      have hsgn_sq : ∀ t : Bool, 0 < sgn t * sgn t := fun t ↦ by cases t <;> simp [sgn]
      exact ⟨Set.mem_iInter.mpr fun i ↦ by simpa [z₀] using hsgn_sq (a i),
        Set.mem_iInter.mpr fun i ↦ by simpa [z₀] using hsgn_sq (b i)⟩
    have hO_pos : 0 < (properComplexGaussianMeasure 0 C) O := by
      have hsupp : z₀ ∈ (properComplexGaussianMeasure 0 C).support := by
        rw [support_properComplexGaussianMeasure_of_posDef hC]
        exact Set.mem_univ z₀
      rw [Measure.support_eq_forall_isOpen] at hsupp
      exact hsupp O hz₀ hO_open
    have hex : ∃ z ∈ O, star v ⬝ᵥ oneBitQuant η z = 0 := by
      by_contra hno
      push Not at hno
      have hsub : O ⊆ {z : ι → ℂ | star v ⬝ᵥ oneBitQuant η z ≠ 0} := hno
      exact hO_pos.ne' (measure_mono_null hsub hae)
    obtain ⟨z, hzO, hzdot⟩ := hex
    have hquant : ∀ i, oneBitQuant η z i = ((Real.sqrt (η / 2) : ℝ) : ℂ) *
        ((sgn (a i) : ℂ) + Complex.I * (sgn (b i) : ℂ)) := fun i ↦ by
      have hre := sign_eq_of_bool_mul_pos (Set.mem_iInter.mp hzO.1 i)
      have him := sign_eq_of_bool_mul_pos (Set.mem_iInter.mp hzO.2 i)
      simp only [oneBitQuant_apply, sgn, hre, him]
    rw [← hzdot]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hquant i]
    ring
  ext i₀
  have h1 := hpattern (fun _ ↦ true) (fun _ ↦ true)
  have h2 := hpattern (fun i ↦ if i = i₀ then false else true) (fun _ ↦ true)
  have hdiff :
      (∑ i : ι, star (v i) * ((Real.sqrt (η / 2) : ℝ) : ℂ) *
        ((sgn true : ℂ) + Complex.I * (sgn true : ℂ))) -
      (∑ i : ι, star (v i) * ((Real.sqrt (η / 2) : ℝ) : ℂ) *
        ((sgn (if i = i₀ then false else true) : ℂ) + Complex.I * (sgn true : ℂ))) =
      star (v i₀) * ((Real.sqrt (η / 2) : ℝ) : ℂ) * 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp [sgn]
      ring
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact (hmem (Finset.mem_univ i₀)).elim
  rw [h1, h2, sub_zero] at hdiff
  have hsqrt_ne : ((Real.sqrt (η / 2) : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (half_pos hη)).ne'
  have hstar : star (v i₀) = 0 := by
    by_contra hne
    exact (mul_ne_zero (mul_ne_zero hne hsqrt_ne) two_ne_zero) hdiff.symm
  simpa using congrArg star hstar

end Positivity

/-! ### 8. `HasLaw` Transfer Lemmas -/

section HasLawTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any random vector `Z ~ CN(0, C)` satisfies `∫ ω, oneBitQuant η (Z ω) ∂P = 0`. -/
theorem HasLaw.integral_oneBitQuant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P)
    (η : ℝ) :
    ∫ ω, oneBitQuant η (Z ω) ∂P = 0 := by
  have hcomp := hZ.integral_comp (f := oneBitQuant η)
    (measurable_oneBitQuant (ι := ι) η).aestronglyMeasurable
  simpa only [Function.comp_def, integral_oneBitQuant_properComplexGaussianMeasure] using hcomp

/-- `HasLaw` wrapper for the complex one-bit Bussgang cross-covariance formula. -/
theorem HasLaw.integral_oneBitQuant_mul_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η) {i : ι} (hi : 0 < (C i i).re) (j : ι) :
    ∫ ω, oneBitQuant η (Z ω) i * star (Z ω j) ∂P =
      ((Real.sqrt ((2 / Real.pi) * η) * (Real.sqrt (C i i).re)⁻¹ : ℝ) : ℂ) * C i j := by
  have hm : AEStronglyMeasurable (fun z : ι → ℂ ↦ oneBitQuant η z i * star (z j))
      (properComplexGaussianMeasure 0 C) :=
    (integrable_oneBitQuant_mul_conj_properComplexGaussianMeasure η C i j).1
  have hcomp := hZ.integral_comp (f := fun z : ι → ℂ ↦ oneBitQuant η z i * star (z j)) hm
  simpa only [Function.comp_def,
    integral_oneBitQuant_mul_conj_properComplexGaussianMeasure hC hη hi j] using hcomp

/-- `HasLaw` wrapper for the complex Van Vleck arcsine covariance formula. -/
theorem HasLaw.integral_oneBitQuant_mul_conj_oneBitQuant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) {η : ℝ} (hη : 0 ≤ η)
    {i j : ι} (hi : 0 < (C i i).re) (hj : 0 < (C j j).re) :
    ∫ ω, oneBitQuant η (Z ω) i * star (oneBitQuant η (Z ω) j) ∂P = oneBitArcsineCov η C i j := by
  have hm : AEStronglyMeasurable (fun z : ι → ℂ ↦ oneBitQuant η z i * star (oneBitQuant η z j))
      (properComplexGaussianMeasure 0 C) :=
    (integrable_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure η C i j).1
  have hcomp := hZ.integral_comp
    (f := fun z : ι → ℂ ↦ oneBitQuant η z i * star (oneBitQuant η z j)) hm
  simpa only [Function.comp_def,
    integral_oneBitQuant_mul_conj_oneBitQuant_properComplexGaussianMeasure hC hη hi hj] using hcomp

end HasLawTransfer

/-! ### 9. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: for the non-diagonal Hermitian positive-definite
covariance `C = !![1, (1/2 : ℂ) + (1/2) * I; (1/2 : ℂ) - (1/2) * I, 1]` at `η = 2`,
`C.PosDef` holds, `(oneBitArcsineCov 2 C).PosDef` holds, the quantized squared norm is `4`
almost surely, the Bussgang cross-covariance and arcsine covariance matrix identities hold, and
`oneBitArcsineCov 2 C` evaluates explicitly to `!![2, 2/3 + (2/3) * I; 2/3 - (2/3) * I, 2]`. -/
theorem complexGaussianSign_fin_two_witness :
    let α : ℂ := (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), α; star α, (1 : ℂ)]
    C.PosDef ∧
      (oneBitArcsineCov 2 C).PosDef ∧
      (∀ᵐ z ∂properComplexGaussianMeasure 0 C,
        ∑ i : Fin 2, ‖oneBitQuant 2 z i‖ ^ 2 = 4) ∧
      Matrix.of (fun i j ↦
          ∫ z, oneBitQuant 2 z i * star (z j) ∂properComplexGaussianMeasure 0 C) =
        oneBitBussgangGain 2 C * C ∧
      Matrix.of (fun i j ↦
          ∫ z, oneBitQuant 2 z i * star (oneBitQuant 2 z j) ∂properComplexGaussianMeasure 0 C) =
        oneBitArcsineCov 2 C ∧
      oneBitArcsineCov 2 C 0 0 = 2 ∧
      oneBitArcsineCov 2 C 0 1 = (2 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.I := by
  intro α C
  have hCherm : C.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.conjTranspose_apply]
  have hCpd : C.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hCherm fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (C *ᵥ v) =
        ((‖v 0 + α * v 1‖ ^ 2 + (1 / 2 : ℝ) * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      have h0 : ‖v 0 + α * v 1‖ ^ 2 =
          ‖v 0‖ ^ 2 + ‖α‖ ^ 2 * ‖v 1‖ ^ 2 + 2 * (star (v 0) * (α * v 1)).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hre_id : (2 : ℂ) * ((star (v 0) * (α * v 1)).re : ℂ) =
          star (v 0) * α * v 1 + star (v 1) * star α * v 0 := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      have hnorm_c : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
      have hlhs : star v ⬝ᵥ (C *ᵥ v) =
          star (v 0) * v 0 + star (v 0) * (α * v 1) + star (v 1) * (star α * v 0) +
            star (v 1) * v 1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
        have h00 : C 0 0 = 1 := by simp [C]
        have h01 : C 0 1 = α := by simp [C]
        have h10 : C 1 0 = star α := by simp [C]
        have h11 : C 1 1 = 1 := by simp [C]
        rw [h00, h01, h10, h11]
        ring
      have hα_mul : star α * α = 1 / 2 := by
        apply Complex.ext <;> simp [α, Complex.mul_re, Complex.mul_im]; norm_num
      rw [hlhs, h0]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      rw [hnorm_c, hnorm_c, hnorm_c]
      push_cast
      rw [hre_id, hα_mul]
      ring
    rw [hquad, Complex.zero_lt_real]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i <;> simp [h, hv1])
      simp [hv1, norm_pos_iff.mpr hv0]
    · have h1pos : 0 < (1 / 2 : ℝ) * ‖v 1‖ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos
        (norm_pos_iff.mpr hv1))
      linarith [sq_nonneg ‖v 0 + α * v 1‖]
  have hdiag : ∀ i : Fin 2, 0 < (C i i).re := fun i ↦ by fin_cases i <;> simp [C]
  have harc_pd : (oneBitArcsineCov 2 C).PosDef := posDef_oneBitArcsineCov hCpd two_pos
  have hae_norm := sum_norm_sq_oneBitQuant_ae_properComplexGaussianMeasure hCpd.posSemidef
    zero_le_two hdiag
  have hae_norm' : ∀ᵐ z ∂properComplexGaussianMeasure 0 C,
      ∑ i : Fin 2, ‖oneBitQuant 2 z i‖ ^ 2 = 4 := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hae_norm
  have hcross := matrix_crossCov_oneBitQuant_properComplexGaussianMeasure hCpd.posSemidef
    zero_le_two hdiag
  have hcov := matrix_cov_oneBitQuant_properComplexGaussianMeasure hCpd.posSemidef
    zero_le_two hdiag
  have h00 : oneBitArcsineCov 2 C 0 0 = 2 := by
    simpa using oneBitArcsineCov_diag 2 hCherm (hdiag 0)
  have h01 : oneBitArcsineCov 2 C 0 1 = (2 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.I := by
    have harcsin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    have hre01 : (C 0 1).re = 1 / 2 := by simp [C, α]
    have him01 : (C 0 1).im = 1 / 2 := by simp [C, α]
    have h00re : (C 0 0).re = 1 := by simp [C]
    have h11re : (C 1 1).re = 1 := by simp [C]
    rw [oneBitArcsineCov_apply, hre01, him01, h00re, h11re, mul_one, Real.sqrt_one, div_one,
      harcsin]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  exact ⟨hCpd, harc_pd, hae_norm', hcross, hcov, h00, h01⟩

/-- Zero-variance sharpness witness on `Fin 2`: for `C = !![1, 0; 0, 0]`, `C.PosSemidef` holds
while `C.PosDef` fails, coordinate `1` vanishes almost surely under
`properComplexGaussianMeasure 0 C`, the quantized squared-norm sum equals `2 ≠ 4` almost surely,
`oneBitArcsineCov 2 C 1 1 = 0 ≠ 2`, and neither `oneBitArcsineCov 2 C` nor
`oneBitBussgangGain 2 C` is positive definite. -/
theorem complexGaussianSign_fin_two_zero_var_witness :
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, (0 : ℂ)]
    C.PosSemidef ∧
      ¬ C.PosDef ∧
      ¬ (∀ᵐ z ∂properComplexGaussianMeasure 0 C, (z 1).re ≠ 0 ∧ (z 1).im ≠ 0) ∧
      (∀ᵐ z ∂properComplexGaussianMeasure 0 C,
        ∑ i : Fin 2, ‖oneBitQuant 2 z i‖ ^ 2 = 2) ∧
      ¬ (∀ᵐ z ∂properComplexGaussianMeasure 0 C,
        ∑ i : Fin 2, ‖oneBitQuant 2 z i‖ ^ 2 = (Fintype.card (Fin 2) : ℝ) * 2) ∧
      oneBitArcsineCov 2 C 1 1 = 0 ∧
      ¬ (oneBitArcsineCov 2 C).PosDef ∧
      ¬ (oneBitBussgangGain 2 C).PosDef := by
  intro C
  have hCdiag : C = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCpsd : C.PosSemidef := by
    rw [hCdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  have hnot_pd : ¬ C.PosDef := by
    intro hpd
    have := hpd.diag_pos (i := (1 : Fin 2))
    simp [C] at this
  have hz1_re : ∀ᵐ z ∂properComplexGaussianMeasure 0 C, (z 1).re = 0 := by
    have hS : (complexGaussianRealCovariance C).PosSemidef :=
      (posSemidef_complexGaussianRealCovariance_iff C).mpr hCpsd
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) hS (i := Sum.inl (1 : Fin 2))
    have hvar0 : (complexGaussianRealCovariance C (Sum.inl (1 : Fin 2))
        (Sum.inl (1 : Fin 2))).toNNReal = 0 := by
      simp [C]
    rw [hvar0, gaussianReal_zero_var] at hmp
    have hae_mv : ∀ᵐ x ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
        (complexGaussianRealCovariance C), x (Sum.inl (1 : Fin 2)) = 0 :=
      (hmp.hasLaw).ae_eq_of_dirac
    have hae_cc : ∀ᵐ z ∂(properComplexGaussianMeasure 0 C).map (complexToRealEuclidean (Fin 2)),
        z (Sum.inl (1 : Fin 2)) = 0 := by
      simpa [map_complexToRealEuclidean_properComplexGaussianMeasure] using hae_mv
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) |
        x (Sum.inl (1 : Fin 2)) = 0} :=
      (measurableSet_singleton 0).preimage (PiLp.continuous_apply 2 _ _).measurable
    have hae' := (ae_map_iff (complexToRealEuclidean (Fin 2)).continuous.measurable.aemeasurable
      hset).mp hae_cc
    simpa [complexToRealEuclidean_apply] using hae'
  have hz1_im : ∀ᵐ z ∂properComplexGaussianMeasure 0 C, (z 1).im = 0 := by
    have hS : (complexGaussianRealCovariance C).PosSemidef :=
      (posSemidef_complexGaussianRealCovariance_iff C).mpr hCpsd
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) hS (i := Sum.inr (1 : Fin 2))
    have hvar0 : (complexGaussianRealCovariance C (Sum.inr (1 : Fin 2))
        (Sum.inr (1 : Fin 2))).toNNReal = 0 := by
      simp [C]
    rw [hvar0, gaussianReal_zero_var] at hmp
    have hae_mv : ∀ᵐ x ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
        (complexGaussianRealCovariance C), x (Sum.inr (1 : Fin 2)) = 0 :=
      (hmp.hasLaw).ae_eq_of_dirac
    have hae_cc : ∀ᵐ z ∂(properComplexGaussianMeasure 0 C).map (complexToRealEuclidean (Fin 2)),
        z (Sum.inr (1 : Fin 2)) = 0 := by
      simpa [map_complexToRealEuclidean_properComplexGaussianMeasure] using hae_mv
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) |
        x (Sum.inr (1 : Fin 2)) = 0} :=
      (measurableSet_singleton 0).preimage (PiLp.continuous_apply 2 _ _).measurable
    have hae' := (ae_map_iff (complexToRealEuclidean (Fin 2)).continuous.measurable.aemeasurable
      hset).mp hae_cc
    simpa [complexToRealEuclidean_apply] using hae'
  have hnot_nz1 : ¬ (∀ᵐ z ∂properComplexGaussianMeasure 0 C, (z 1).re ≠ 0 ∧ (z 1).im ≠ 0) := by
    intro h
    have hfalse : ∀ᵐ _ ∂properComplexGaussianMeasure 0 C, False := by
      filter_upwards [h, hz1_re] with z hz h0
      exact hz.1 h0
    have huniv : {a : Fin 2 → ℂ | ¬False} = Set.univ := by ext; simp
    rw [ae_iff, huniv, measure_univ] at hfalse
    exact one_ne_zero hfalse
  have hC00 : 0 < (C 0 0).re := by simp [C]
  have hae0 := ae_re_im_ne_zero_properComplexGaussianMeasure hCpsd hC00
  have hae_sum2 : ∀ᵐ z ∂properComplexGaussianMeasure 0 C,
      ∑ i : Fin 2, ‖oneBitQuant 2 z i‖ ^ 2 = 2 := by
    filter_upwards [hae0, hz1_re, hz1_im] with z hz0 h1r h1i
    rw [Fin.sum_univ_two, norm_sq_oneBitQuant_apply_of_ne_zero zero_le_two hz0.1 hz0.2]
    simp [oneBitQuant_apply, h1r, h1i]
  have hnot_sum4 : ¬ (∀ᵐ z ∂properComplexGaussianMeasure 0 C,
      ∑ i : Fin 2, ‖oneBitQuant 2 z i‖ ^ 2 = (Fintype.card (Fin 2) : ℝ) * 2) := by
    intro h
    have hfalse : ∀ᵐ _ ∂properComplexGaussianMeasure 0 C, False := by
      filter_upwards [h, hae_sum2] with z h4 h2
      rw [h2] at h4
      norm_num at h4
    have huniv : {a : Fin 2 → ℂ | ¬False} = Set.univ := by ext; simp
    rw [ae_iff, huniv, measure_univ] at hfalse
    exact one_ne_zero hfalse
  have harc11 : oneBitArcsineCov 2 C 1 1 = 0 := by
    simp [oneBitArcsineCov_apply, C]
  have hnot_arc_pd : ¬ (oneBitArcsineCov 2 C).PosDef := by
    intro hpd
    have := hpd.diag_pos (i := (1 : Fin 2))
    rw [harc11] at this
    exact lt_irrefl (0 : ℂ) this
  have hnot_gain_pd : ¬ (oneBitBussgangGain 2 C).PosDef := by
    intro hpd
    have := hpd.diag_pos (i := (1 : Fin 2))
    simp [C] at this
  exact ⟨hCpsd, hnot_pd, hnot_nz1, hae_sum2, hnot_sum4, harc11, hnot_arc_pd, hnot_gain_pd⟩

end Witnesses

end ProbabilityTheory
