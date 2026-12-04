module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.Basic
import PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.ScalarGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Quadratic Rate–Distortion Theory for Circularly Symmetric Complex Gaussian Sources

This module develops the closed-form quadratic rate–distortion function, distortion–rate
function, real–imaginary independent Gaussian decomposition, converse bound, and Gaussian
achievability theorem for centered circularly symmetric complex Gaussian (CSCG) sources
`PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq` ($\mathcal{CN}(0, \sigma^2)$) under
squared Euclidean error distortion `(x, x̂) ↦ ‖x - x̂‖ ^ 2`:

1. **Closed-form distortion–rate and rate–distortion functions in bits**:
   `PaperLib.InformationTheory.complexGaussianDistortionRateBits` ($D(R) = \sigma^2 2^{-R}$) and
   `PaperLib.InformationTheory.complexGaussianRateDistortionBits`
   ($R(D) = \max\{0, \log_2(\sigma^2 / D)\}$), including definitional unfoldings, natural-number
   rate specializations, monotonicity, and Galois reciprocity.
2. **Real–imaginary Gaussian coordinate decomposition**:
   `PaperLib.ProbabilityTheory.map_re_complexScalarRayleighLaw`,
   `PaperLib.ProbabilityTheory.map_im_complexScalarRayleighLaw`,
   `PaperLib.ProbabilityTheory.indepFun_re_im_complexScalarRayleighLaw`, and
   `PaperLib.ProbabilityTheory.map_re_im_complexScalarRayleighLaw`, showing that
   $\mathcal{CN}(0, \sigma^2)$ decomposes into two independent real $\mathcal{N}(0, \sigma^2 / 2)$
   components.
3. **Quadratic rate–distortion converse for CSCG sources**:
   `PaperLib.InformationTheory.mutualInfoRV_bits_ge_of_complexScalarRayleigh` and
   `PaperLib.InformationTheory.complexGaussianDistortionRateBits_le_of_mutualInfoRV`, proved via
   coordinate-wise mutual information superadditivity, the scalar real Gaussian rate–distortion
   lower bound on each quadrature component, and convexity of $d \mapsto \frac{1}{2}\log(\sigma^2 /
   (2d))$.
4. **Quadratic rate–distortion achievability**:
   `PaperLib.InformationTheory.exists_complexScalarRayleigh_achieving_distortionRate`, constructing
   an explicit additive complex Gaussian test channel attaining equality in both expected squared
   distortion and mutual information for every $\sigma^2 > 0$ and $R \ge 0$.

## Main declarations

* `PaperLib.InformationTheory.complexGaussianDistortionRateBits`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_def`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_apply`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_nonneg`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_pos`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_le_self`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_zero`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_natCast`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_anti_right`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_mono_left`:
  distortion–rate function $D(R) = \sigma^2 2^{-R}$ in bits and its algebraic and monotonicity
  properties.
* `PaperLib.InformationTheory.complexGaussianRateDistortionBits`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_def`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_apply`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_nonneg`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_eq_zero_of_le`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_of_le`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_anti_right`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_mono_left`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_distortionRateBits`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_rateDistortionBits_le`,
  `PaperLib.InformationTheory.complexGaussianRateDistortionBits_le_iff`:
  rate–distortion function $R(D) = \max\{0, \log_2(\sigma^2 / D)\}$ in bits, monotonicity, and
  Galois reciprocity with $D(R)$.
* `PaperLib.ProbabilityTheory.map_re_complexScalarRayleighLaw`,
  `PaperLib.ProbabilityTheory.map_im_complexScalarRayleighLaw`,
  `PaperLib.ProbabilityTheory.indepFun_re_im_complexScalarRayleighLaw`,
  `PaperLib.ProbabilityTheory.map_re_im_complexScalarRayleighLaw`,
  `PaperLib.ProbabilityTheory.HasLaw.re_of_complexScalarRayleigh`,
  `PaperLib.ProbabilityTheory.HasLaw.im_of_complexScalarRayleigh`,
  `PaperLib.ProbabilityTheory.HasLaw.indepFun_re_im_of_complexScalarRayleigh`,
  `PaperLib.ProbabilityTheory.HasLaw.prod_re_im_of_complexScalarRayleigh`:
  independent $\mathcal{N}(0, \sigma^2 / 2)$ decomposition of $\mathcal{CN}(0, \sigma^2)$.
* `PaperLib.InformationTheory.mutualInfoRV_bits_ge_of_complexScalarRayleigh`,
  `PaperLib.InformationTheory.complexGaussianDistortionRateBits_le_of_mutualInfoRV`:
  quadratic rate–distortion and distortion–rate converse theorems for CSCG sources.
* `PaperLib.InformationTheory.exists_complexScalarRayleigh_achieving_distortionRate`:
  exact quadratic distortion–rate achievability for CSCG sources for all $\sigma^2 > 0$ and
  $R \ge 0$.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Chapter 10 (Theorem 10.3.2).
* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University Press,
  2005, Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory Real Set _root_.InformationTheory PaperLib.InformationTheory
  PaperLib.ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal

namespace PaperLib.InformationTheory

/-! ### Closed-Form CSCG Distortion–Rate and Rate–Distortion Functions -/

section ClosedFormFunctions

private lemma log_two_pos_cg : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Distortion–rate function (in squared-error units) for a circularly symmetric complex Gaussian
source $\mathcal{CN}(0, \sigma^2)$ at rate $R$ bits per complex symbol:
$D(R) = \sigma^2 2^{-R}$. -/
@[expose] noncomputable def complexGaussianDistortionRateBits (sigmaSq R : ℝ) : ℝ :=
  sigmaSq * (2 : ℝ) ^ (-R)

/-- Definitional unfolding of `PaperLib.InformationTheory.complexGaussianDistortionRateBits`. -/
theorem complexGaussianDistortionRateBits_def (sigmaSq R : ℝ) :
    complexGaussianDistortionRateBits sigmaSq R = sigmaSq * (2 : ℝ) ^ (-R) := rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.complexGaussianDistortionRateBits`. -/
theorem complexGaussianDistortionRateBits_apply (sigmaSq R : ℝ) :
    complexGaussianDistortionRateBits sigmaSq R = sigmaSq * (2 : ℝ) ^ (-R) := rfl

/-- Nonnegativity of `complexGaussianDistortionRateBits` for `0 ≤ sigmaSq`. -/
theorem complexGaussianDistortionRateBits_nonneg {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) (R : ℝ) :
    0 ≤ complexGaussianDistortionRateBits sigmaSq R := by
  rw [complexGaussianDistortionRateBits_def]
  exact mul_nonneg hσ (Real.rpow_nonneg (by norm_num) _)

/-- Strict positivity of `complexGaussianDistortionRateBits` for `0 < sigmaSq`. -/
theorem complexGaussianDistortionRateBits_pos {sigmaSq : ℝ} (hσ : 0 < sigmaSq) (R : ℝ) :
    0 < complexGaussianDistortionRateBits sigmaSq R := by
  rw [complexGaussianDistortionRateBits_def]
  exact mul_pos hσ (Real.rpow_pos_of_pos (by norm_num) _)

/-- For `0 ≤ sigmaSq` and `0 ≤ R`, the distortion–rate function does not exceed `sigmaSq`. -/
theorem complexGaussianDistortionRateBits_le_self {sigmaSq R : ℝ} (hσ : 0 ≤ sigmaSq) (hR : 0 ≤ R) :
    complexGaussianDistortionRateBits sigmaSq R ≤ sigmaSq := by
  rw [complexGaussianDistortionRateBits_def]
  have hpow : (2 : ℝ) ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  simpa using mul_le_mul_of_nonneg_left hpow hσ

/-- At zero rate `R = 0`, `complexGaussianDistortionRateBits sigmaSq 0 = sigmaSq`. -/
@[simp]
theorem complexGaussianDistortionRateBits_zero (sigmaSq : ℝ) :
    complexGaussianDistortionRateBits sigmaSq 0 = sigmaSq := by
  simp [complexGaussianDistortionRateBits_def]

/-- Integer-bit specialization: for any natural number `b : ℕ`,
`complexGaussianDistortionRateBits sigmaSq (b : ℝ) = sigmaSq * (2 : ℝ) ^ (-(b : ℤ))`. -/
theorem complexGaussianDistortionRateBits_natCast (sigmaSq : ℝ) (b : ℕ) :
    complexGaussianDistortionRateBits sigmaSq (b : ℝ) = sigmaSq * (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [complexGaussianDistortionRateBits_def, ← Real.rpow_intCast]
  norm_cast

/-- Antitonicity of `complexGaussianDistortionRateBits` in the rate argument `R` for
`0 ≤ sigmaSq`. -/
theorem complexGaussianDistortionRateBits_anti_right {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    complexGaussianDistortionRateBits sigmaSq R₂ ≤
      complexGaussianDistortionRateBits sigmaSq R₁ := by
  rw [complexGaussianDistortionRateBits_def, complexGaussianDistortionRateBits_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hσ

/-- Monotonicity of `complexGaussianDistortionRateBits` in the variance `sigmaSq`. -/
theorem complexGaussianDistortionRateBits_mono_left {sigmaSq₁ sigmaSq₂ : ℝ}
    (hσ : sigmaSq₁ ≤ sigmaSq₂) (R : ℝ) :
    complexGaussianDistortionRateBits sigmaSq₁ R ≤
      complexGaussianDistortionRateBits sigmaSq₂ R := by
  rw [complexGaussianDistortionRateBits_def, complexGaussianDistortionRateBits_def]
  exact mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg (by norm_num) _)

/-- Rate–distortion function (in bits per complex symbol) for a circularly symmetric complex
Gaussian source $\mathcal{CN}(0, \sigma^2)$ at squared-error distortion $D$:
$R(D) = \max\{0, \log_2(\sigma^2 / D)\}$. -/
@[expose] noncomputable def complexGaussianRateDistortionBits (sigmaSq D : ℝ) : ℝ :=
  max 0 (Real.logb 2 (sigmaSq / D))

/-- Definitional unfolding of `PaperLib.InformationTheory.complexGaussianRateDistortionBits`. -/
theorem complexGaussianRateDistortionBits_def (sigmaSq D : ℝ) :
    complexGaussianRateDistortionBits sigmaSq D = max 0 (Real.logb 2 (sigmaSq / D)) := rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.complexGaussianRateDistortionBits`. -/
theorem complexGaussianRateDistortionBits_apply (sigmaSq D : ℝ) :
    complexGaussianRateDistortionBits sigmaSq D = max 0 (Real.logb 2 (sigmaSq / D)) := rfl

/-- Nonnegativity of `complexGaussianRateDistortionBits`. -/
theorem complexGaussianRateDistortionBits_nonneg (sigmaSq D : ℝ) :
    0 ≤ complexGaussianRateDistortionBits sigmaSq D :=
  le_max_left 0 _

/-- Above the variance threshold (`0 ≤ sigmaSq`, `0 < D`, and `sigmaSq ≤ D`), the
rate–distortion function vanishes. -/
theorem complexGaussianRateDistortionBits_eq_zero_of_le {sigmaSq D : ℝ} (hσ : 0 ≤ sigmaSq)
    (hD : 0 < D) (h : sigmaSq ≤ D) :
    complexGaussianRateDistortionBits sigmaSq D = 0 := by
  rw [complexGaussianRateDistortionBits_def, max_eq_left_iff]
  exact Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (div_nonneg hσ hD.le) ((div_le_one hD).mpr h)

/-- In the active regime `0 < D ≤ sigmaSq`, `complexGaussianRateDistortionBits sigmaSq D` equals
`Real.logb 2 (sigmaSq / D)`. -/
theorem complexGaussianRateDistortionBits_of_le {sigmaSq D : ℝ} (hD : 0 < D) (h : D ≤ sigmaSq) :
    complexGaussianRateDistortionBits sigmaSq D = Real.logb 2 (sigmaSq / D) := by
  rw [complexGaussianRateDistortionBits_def, max_eq_right_iff]
  exact Real.logb_nonneg (by norm_num) ((one_le_div hD).mpr h)

/-- Antitonicity of `complexGaussianRateDistortionBits` in the distortion budget `D` on
`(0, ∞)` for `0 ≤ sigmaSq`. -/
theorem complexGaussianRateDistortionBits_anti_right {sigmaSq D₁ D₂ : ℝ} (hσ : 0 ≤ sigmaSq)
    (hD₁ : 0 < D₁) (hD : D₁ ≤ D₂) :
    complexGaussianRateDistortionBits sigmaSq D₂ ≤
      complexGaussianRateDistortionBits sigmaSq D₁ := by
  rw [complexGaussianRateDistortionBits_def, complexGaussianRateDistortionBits_def]
  refine max_le_max_left 0 ?_
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp
  · exact Real.logb_le_logb_of_le (by norm_num) (div_pos hσ_pos (hD₁.trans_le hD))
      (div_le_div_of_nonneg_left hσ hD₁ hD)

/-- Monotonicity of `complexGaussianRateDistortionBits` in the variance `sigmaSq` on `[0, ∞)`
for `0 < D`. -/
theorem complexGaussianRateDistortionBits_mono_left {sigmaSq₁ sigmaSq₂ D : ℝ}
    (hσ₁ : 0 ≤ sigmaSq₁) (hσ : sigmaSq₁ ≤ sigmaSq₂) (hD : 0 < D) :
    complexGaussianRateDistortionBits sigmaSq₁ D ≤
      complexGaussianRateDistortionBits sigmaSq₂ D := by
  rcases hσ₁.eq_or_lt with rfl | hσ₁_pos
  · rw [complexGaussianRateDistortionBits_def, zero_div, Real.logb_zero, max_self]
    exact complexGaussianRateDistortionBits_nonneg sigmaSq₂ D
  · rw [complexGaussianRateDistortionBits_def, complexGaussianRateDistortionBits_def]
    exact max_le_max_left 0
      (Real.logb_le_logb_of_le (by norm_num) (div_pos hσ₁_pos hD)
        (div_le_div_of_nonneg_right hσ hD.le))

/-- Right-inverse identity: evaluating `complexGaussianRateDistortionBits` at
`D = complexGaussianDistortionRateBits sigmaSq R` recovers `R` whenever `0 < sigmaSq` and
`0 ≤ R`. -/
theorem complexGaussianRateDistortionBits_distortionRateBits {sigmaSq R : ℝ}
    (hσ : 0 < sigmaSq) (hR : 0 ≤ R) :
    complexGaussianRateDistortionBits sigmaSq
      (complexGaussianDistortionRateBits sigmaSq R) = R := by
  rw [complexGaussianRateDistortionBits_def, complexGaussianDistortionRateBits_def]
  have hdiv : sigmaSq / (sigmaSq * (2 : ℝ) ^ (-R)) = (2 : ℝ) ^ R := by
    rw [div_mul_eq_div_div, div_self hσ.ne', one_div, ← Real.rpow_neg (by norm_num), neg_neg]
  rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num), max_eq_right hR]

/-- Left-inverse inequality: `complexGaussianDistortionRateBits sigmaSq
(complexGaussianRateDistortionBits sigmaSq D) ≤ D` for all `0 < sigmaSq` and `0 < D`. -/
theorem complexGaussianDistortionRateBits_rateDistortionBits_le {sigmaSq D : ℝ}
    (hσ : 0 < sigmaSq) (hD : 0 < D) :
    complexGaussianDistortionRateBits sigmaSq
      (complexGaussianRateDistortionBits sigmaSq D) ≤ D := by
  rw [complexGaussianDistortionRateBits_def, complexGaussianRateDistortionBits_def]
  by_cases hle : sigmaSq ≤ D
  · have hlog : Real.logb 2 (sigmaSq / D) ≤ 0 :=
      Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (div_nonneg hσ.le hD.le)
        ((div_le_one hD).mpr hle)
    rw [max_eq_left hlog, neg_zero, Real.rpow_zero, mul_one]
    exact hle
  · push Not at hle
    have hlog : 0 ≤ Real.logb 2 (sigmaSq / D) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hD).mpr hle.le)
    rw [max_eq_right hlog, Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos hσ hD), inv_div,
      mul_div_cancel₀ _ hσ.ne']

/-- Galois sublevel reciprocity between `complexGaussianRateDistortionBits` and
`complexGaussianDistortionRateBits` for `0 < sigmaSq`, `0 < D`, and `0 ≤ R`. -/
theorem complexGaussianRateDistortionBits_le_iff {sigmaSq D R : ℝ}
    (hσ : 0 < sigmaSq) (hD : 0 < D) (hR : 0 ≤ R) :
    complexGaussianRateDistortionBits sigmaSq D ≤ R ↔
      complexGaussianDistortionRateBits sigmaSq R ≤ D := by
  constructor
  · intro h
    calc complexGaussianDistortionRateBits sigmaSq R
        ≤ complexGaussianDistortionRateBits sigmaSq
            (complexGaussianRateDistortionBits sigmaSq D) :=
          complexGaussianDistortionRateBits_anti_right (R₂ := R) hσ.le h
      _ ≤ D := complexGaussianDistortionRateBits_rateDistortionBits_le hσ hD
  · intro h
    calc complexGaussianRateDistortionBits sigmaSq D
        ≤ complexGaussianRateDistortionBits sigmaSq
            (complexGaussianDistortionRateBits sigmaSq R) :=
          complexGaussianRateDistortionBits_anti_right hσ.le
            (complexGaussianDistortionRateBits_pos hσ R) h
      _ = R := complexGaussianRateDistortionBits_distortionRateBits hσ hR

end ClosedFormFunctions

end PaperLib.InformationTheory

/-! ### Independent Real and Imaginary Gaussian Decomposition of CSCG Laws -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open TauCeti TauCeti.Probability

section RealImagDecomposition

private lemma posSemidef_scalarComplexCov {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) :
    ((sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
  have hdiag : ((sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (sigmaSq : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal (fun _ ↦ Complex.zero_le_real.mpr hσ)

/-- The real part of a centered circularly symmetric complex Gaussian scalar random variable
$\mathcal{CN}(0, \sigma^2)$ (`0 ≤ sigmaSq`) has univariate real Gaussian law
$\mathcal{N}(0, \sigma^2 / 2)$. -/
theorem map_re_complexScalarRayleighLaw {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) :
    (complexScalarRayleighLaw sigmaSq).map Complex.re =
      gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩ := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := (sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC : C.PosSemidef := posSemidef_scalarComplexCov hσ
  let q : Fin 1 → ℂ := fun _ ↦ 1
  have hmap := map_re_dotProduct_properComplexGaussianMeasure (0 : Fin 1 → ℂ) q hC
  have hobs : (fun z : Fin 1 → ℂ ↦ (star q ⬝ᵥ z).re) =
      Complex.re ∘ (fun z : Fin 1 → ℂ ↦ z 0) := by
    ext z
    simp [q, dotProduct]
  have hvar : ((star q ⬝ᵥ C *ᵥ q).re / 2).toNNReal =
      ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩ := by
    ext
    simp [q, C, dotProduct, Matrix.mulVec,
      Real.toNNReal_of_nonneg (div_nonneg hσ zero_le_two)]
    rfl
  rw [complexScalarRayleighLaw_def,
    Measure.map_map Complex.measurable_re (measurable_pi_apply (0 : Fin 1)),
    ← hobs, hmap, hvar]
  simp [q, dotProduct]

/-- The imaginary part of a centered circularly symmetric complex Gaussian scalar random variable
$\mathcal{CN}(0, \sigma^2)$ (`0 ≤ sigmaSq`) has univariate real Gaussian law
$\mathcal{N}(0, \sigma^2 / 2)$. -/
theorem map_im_complexScalarRayleighLaw {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) :
    (complexScalarRayleighLaw sigmaSq).map Complex.im =
      gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩ := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := (sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC : C.PosSemidef := posSemidef_scalarComplexCov hσ
  let q : Fin 1 → ℂ := fun _ ↦ Complex.I
  have hmap := map_re_dotProduct_properComplexGaussianMeasure (0 : Fin 1 → ℂ) q hC
  have hobs : (fun z : Fin 1 → ℂ ↦ (star q ⬝ᵥ z).re) =
      Complex.im ∘ (fun z : Fin 1 → ℂ ↦ z 0) := by
    ext z
    simp [q, dotProduct]
  have hvar : ((star q ⬝ᵥ C *ᵥ q).re / 2).toNNReal =
      ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩ := by
    ext
    simp [q, C, dotProduct, Matrix.mulVec,
      Real.toNNReal_of_nonneg (div_nonneg hσ zero_le_two)]
    rfl
  rw [complexScalarRayleighLaw_def,
    Measure.map_map Complex.measurable_im (measurable_pi_apply (0 : Fin 1)),
    ← hobs, hmap, hvar]
  simp [q, dotProduct]

/-- The real and imaginary parts of $\mathcal{CN}(0, \sigma^2)$ (`0 ≤ sigmaSq`) are independent
under `complexScalarRayleighLaw sigmaSq`. -/
theorem indepFun_re_im_complexScalarRayleighLaw {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) :
    IndepFun Complex.re Complex.im (complexScalarRayleighLaw sigmaSq) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := (sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC : C.PosSemidef := posSemidef_scalarComplexCov hσ
  let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := complexGaussianRealCovariance C
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hsub : S.submatrix Sum.inl Sum.inr = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [S, C]
  have hind_mv := (indepFun_sumEquivProd_multivariateGaussian_iff
    (complexToRealEuclidean (Fin 1) 0) hS).2 hsub
  have hcoord_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) := by fun_prop
  have hind_coord :
      IndepFun
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (EuclideanSpace.sumEquivProd x).1.ofLp 0)
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (EuclideanSpace.sumEquivProd x).2.ofLp 0)
        (multivariateGaussian (complexToRealEuclidean (Fin 1) 0) S) :=
    hind_mv.comp hcoord_meas hcoord_meas
  let μC : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure (0 : Fin 1 → ℂ) C
  have hre0 : Measurable (fun z : Fin 1 → ℂ ↦ (z 0).re) :=
    Complex.measurable_re.comp (measurable_pi_apply (0 : Fin 1))
  have him0 : Measurable (fun z : Fin 1 → ℂ ↦ (z 0).im) :=
    Complex.measurable_im.comp (measurable_pi_apply (0 : Fin 1))
  have hcoord_re : Measurable (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (EuclideanSpace.sumEquivProd x).1.ofLp 0) := by fun_prop
  have hcoord_im : Measurable (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (EuclideanSpace.sumEquivProd x).2.ofLp 0) := by fun_prop
  have hind_z : IndepFun (fun z : Fin 1 → ℂ ↦ (z 0).re) (fun z : Fin 1 → ℂ ↦ (z 0).im) μC := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hre0.aemeasurable him0.aemeasurable]
    have hev : (fun z : Fin 1 → ℂ ↦ ((z 0).re, (z 0).im)) =
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          ((EuclideanSpace.sumEquivProd x).1.ofLp 0, (EuclideanSpace.sumEquivProd x).2.ofLp 0)) ∘
          complexToRealEuclidean (Fin 1) := by
      ext z
      · simp [TauCeti.complexToRealEuclidean_apply]
      · simp [TauCeti.complexToRealEuclidean_apply]
    have hre_eq : (fun z : Fin 1 → ℂ ↦ (z 0).re) =
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          (EuclideanSpace.sumEquivProd x).1.ofLp 0) ∘ complexToRealEuclidean (Fin 1) := by
      ext z
      simp [TauCeti.complexToRealEuclidean_apply]
    have him_eq : (fun z : Fin 1 → ℂ ↦ (z 0).im) =
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          (EuclideanSpace.sumEquivProd x).2.ofLp 0) ∘ complexToRealEuclidean (Fin 1) := by
      ext z
      simp [TauCeti.complexToRealEuclidean_apply]
    rw [hev, hre_eq, him_eq,
      ← Measure.map_map (hcoord_re.prodMk hcoord_im)
        (complexToRealEuclidean (Fin 1)).continuous.measurable,
      ← Measure.map_map hcoord_re (complexToRealEuclidean (Fin 1)).continuous.measurable,
      ← Measure.map_map hcoord_im (complexToRealEuclidean (Fin 1)).continuous.measurable,
      map_complexToRealEuclidean_properComplexGaussianMeasure]
    exact (indepFun_iff_map_prod_eq_prod_map_map hcoord_re.aemeasurable
      hcoord_im.aemeasurable).1 hind_coord
  rw [indepFun_iff_map_prod_eq_prod_map_map Complex.measurable_re.aemeasurable
    Complex.measurable_im.aemeasurable, complexScalarRayleighLaw_def,
    Measure.map_map (Complex.measurable_re.prodMk Complex.measurable_im)
      (measurable_pi_apply (0 : Fin 1)),
    Measure.map_map Complex.measurable_re (measurable_pi_apply (0 : Fin 1)),
    Measure.map_map Complex.measurable_im (measurable_pi_apply (0 : Fin 1))]
  exact (indepFun_iff_map_prod_eq_prod_map_map hre0.aemeasurable him0.aemeasurable).1 hind_z

/-- Joint real–imaginary product law of `complexScalarRayleighLaw sigmaSq` (`0 ≤ sigmaSq`):
pushing $\mathcal{CN}(0, \sigma^2)$ forward along `z ↦ (z.re, z.im)` yields the product of two
independent real $\mathcal{N}(0, \sigma^2 / 2)$ laws. -/
theorem map_re_im_complexScalarRayleighLaw {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) :
    (complexScalarRayleighLaw sigmaSq).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩).prod
        (gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩) := by
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map Complex.measurable_re.aemeasurable
    Complex.measurable_im.aemeasurable).1 (indepFun_re_im_complexScalarRayleighLaw hσ)
  rw [map_re_complexScalarRayleighLaw hσ, map_im_complexScalarRayleighLaw hσ] at h1
  exact h1

/-- The real part of a random variable `X ~ complexScalarRayleighLaw sigmaSq` (`0 ≤ sigmaSq`) has
law `gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩`. -/
theorem HasLaw.re_of_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {sigmaSq : ℝ} (hX : HasLaw X (complexScalarRayleighLaw sigmaSq) P)
    (hσ : 0 ≤ sigmaSq) :
    HasLaw (fun ω ↦ (X ω).re) (gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩) P := by
  rw [← map_re_complexScalarRayleighLaw hσ]
  exact (hasLaw_map Complex.measurable_re.aemeasurable).comp hX

/-- The imaginary part of a random variable `X ~ complexScalarRayleighLaw sigmaSq` (`0 ≤ sigmaSq`)
has law `gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩`. -/
theorem HasLaw.im_of_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {sigmaSq : ℝ} (hX : HasLaw X (complexScalarRayleighLaw sigmaSq) P)
    (hσ : 0 ≤ sigmaSq) :
    HasLaw (fun ω ↦ (X ω).im) (gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩) P := by
  rw [← map_im_complexScalarRayleighLaw hσ]
  exact (hasLaw_map Complex.measurable_im.aemeasurable).comp hX

/-- The real–imaginary pair `(X.re, X.im)` of a random variable
`X ~ complexScalarRayleighLaw sigmaSq` (`0 ≤ sigmaSq`) has product Gaussian law
`(gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩).prod
(gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩)`. -/
theorem HasLaw.prod_re_im_of_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {sigmaSq : ℝ}
    (hX : HasLaw X (complexScalarRayleighLaw sigmaSq) P) (hσ : 0 ≤ sigmaSq) :
    HasLaw (fun ω ↦ ((X ω).re, (X ω).im))
      ((gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩).prod
        (gaussianReal 0 ⟨sigmaSq / 2, div_nonneg hσ zero_le_two⟩)) P := by
  rw [← map_re_im_complexScalarRayleighLaw hσ]
  exact (hasLaw_map (Complex.measurable_re.prodMk Complex.measurable_im).aemeasurable).comp hX

/-- The real and imaginary parts of a random variable `X ~ complexScalarRayleighLaw sigmaSq`
(`0 ≤ sigmaSq`) are independent under `P`. -/
theorem HasLaw.indepFun_re_im_of_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {sigmaSq : ℝ}
    (hX : HasLaw X (complexScalarRayleighLaw sigmaSq) P) (hσ : 0 ≤ sigmaSq) :
    IndepFun (fun ω ↦ (X ω).re) (fun ω ↦ (X ω).im) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hre_ae : AEMeasurable (fun ω ↦ (X ω).re) P :=
    Complex.measurable_re.comp_aemeasurable hX.aemeasurable
  have him_ae : AEMeasurable (fun ω ↦ (X ω).im) P :=
    Complex.measurable_im.comp_aemeasurable hX.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hre_ae him_ae]
  exact (HasLaw.prod_re_im_of_complexScalarRayleigh hX hσ).map_eq.trans
    (congrArg₂ Measure.prod (HasLaw.re_of_complexScalarRayleigh hX hσ).map_eq.symm
      (HasLaw.im_of_complexScalarRayleigh hX hσ).map_eq.symm)

end RealImagDecomposition

end PaperLib.ProbabilityTheory

/-! ### Quadratic Rate–Distortion Converse and Achievability for CSCG Sources -/

namespace PaperLib.InformationTheory

section Converse

private lemma complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right
    ext i; fin_cases i <;> simp [h0, h1]
  · right; left
    ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left
    ext i; fin_cases i <;> simp [h0, h1]
  · left
    ext i; fin_cases i <;> simp [h0, h1]

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have hemp : IsEmpty Ω := not_nonempty_iff.mp h
  have h0 : P Set.univ = 0 := by
    rw [Set.univ_eq_empty_iff.mpr hemp, measure_empty]
  exact one_ne_zero (measure_univ.symm.trans h0)

private lemma mutualInfoRV_pair_ge_add_of_indepFun {Ω α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → β₁} {Y₂ : Ω → β₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hind : IndepFun X₁ X₂ P) :
    mutualInfoRV X₁ Y₁ P + mutualInfoRV X₂ Y₂ P ≤
      mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P := by
  let U : Fin 2 → Ω → (Unit ⊕ α₁) ⊕ (Unit ⊕ α₂) := fun i ω ↦
    if i = 0 then Sum.inl (Sum.inr (X₁ ω)) else Sum.inr (Sum.inr (X₂ ω))
  let V : Fin 2 → Ω → (Unit ⊕ β₁) ⊕ (Unit ⊕ β₂) := fun i ω ↦
    if i = 0 then Sum.inl (Sum.inr (Y₁ ω)) else Sum.inr (Sum.inr (Y₂ ω))
  have hU : ∀ i : Fin 2, Measurable (U i) := by
    intro i; fin_cases i
    · exact measurable_inl.comp (measurable_inr.comp hX₁)
    · exact measurable_inr.comp (measurable_inr.comp hX₂)
  have hV : ∀ i : Fin 2, Measurable (V i) := by
    intro i; fin_cases i
    · exact measurable_inl.comp (measurable_inr.comp hY₁)
    · exact measurable_inr.comp (measurable_inr.comp hY₂)
  have hindU : iIndepFun U P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), U i ⁻¹' sets i) =
          (U 0 ⁻¹' sets 0) ∩ (U 1 ⁻¹' sets 1) := by
        ext ω; simp
      rw [Finset.prod_pair hne, hinter]
      have h0 : U 0 ⁻¹' sets 0 = X₁ ⁻¹' ((fun a ↦ Sum.inl (Sum.inr a)) ⁻¹' sets 0) := by
        ext ω; simp [U]
      have h1 : U 1 ⁻¹' sets 1 = X₂ ⁻¹' ((fun a ↦ Sum.inr (Sum.inr a)) ⁻¹' sets 1) := by
        ext ω; simp [U]
      rw [h0, h1]
      exact hind.measure_inter_preimage_eq_mul _ _
        ((hsets 0 (by simp)).preimage (measurable_inl.comp measurable_inr))
        ((hsets 1 (by simp)).preimage (measurable_inr.comp measurable_inr))
  have htsum := tsum_mutualInfoRV_le_of_iIndepFun hU hV hindU
  rw [tsum_fintype, Fin.sum_univ_two] at htsum
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hmi_0 : mutualInfoRV (U 0) (V 0) P = mutualInfoRV X₁ Y₁ P := by
    refine le_antisymm ?_ ?_
    · have h0X : U 0 = (fun a ↦ Sum.inl (Sum.inr a)) ∘ X₁ := by ext ω; simp [U]
      have h0Y : V 0 = (fun b ↦ Sum.inl (Sum.inr b)) ∘ Y₁ := by ext ω; simp [V]
      rw [h0X, h0Y]
      exact mutualInfoRV_comp_le hX₁.aemeasurable hY₁.aemeasurable
        (measurable_inl.comp measurable_inr) (measurable_inl.comp measurable_inr)
    · let f₁ : (Unit ⊕ α₁) ⊕ (Unit ⊕ α₂) → Unit ⊕ α₁ :=
        Sum.elim id (fun _ ↦ Sum.inl ())
      let g₁ : (Unit ⊕ β₁) ⊕ (Unit ⊕ β₂) → Unit ⊕ β₁ :=
        Sum.elim id (fun _ ↦ Sum.inl ())
      have hf₁ : Measurable f₁ := Measurable.sumElim measurable_id measurable_const
      have hg₁ : Measurable g₁ := Measurable.sumElim measurable_id measurable_const
      have h1 : (fun ω ↦ (Sum.inr (X₁ ω) : Unit ⊕ α₁)) = f₁ ∘ U 0 := by ext ω; simp [U, f₁]
      have h2 : (fun ω ↦ (Sum.inr (Y₁ ω) : Unit ⊕ β₁)) = g₁ ∘ V 0 := by ext ω; simp [V, g₁]
      let bX : Unit ⊕ α₁ → α₁ := Sum.elim (fun _ ↦ X₁ ω₀) id
      let bY : Unit ⊕ β₁ → β₁ := Sum.elim (fun _ ↦ Y₁ ω₀) id
      have hbX : Measurable bX := Measurable.sumElim measurable_const measurable_id
      have hbY : Measurable bY := Measurable.sumElim measurable_const measurable_id
      have h1' : X₁ = bX ∘ (fun ω ↦ (Sum.inr (X₁ ω) : Unit ⊕ α₁)) := rfl
      have h2' : Y₁ = bY ∘ (fun ω ↦ (Sum.inr (Y₁ ω) : Unit ⊕ β₁)) := rfl
      have hsome : mutualInfoRV X₁ Y₁ P ≤
          mutualInfoRV (fun ω ↦ (Sum.inr (X₁ ω) : Unit ⊕ α₁))
            (fun ω ↦ (Sum.inr (Y₁ ω) : Unit ⊕ β₁)) P := by
        conv_lhs => rw [h1', h2']
        exact mutualInfoRV_comp_le (measurable_inr.comp hX₁).aemeasurable
          (measurable_inr.comp hY₁).aemeasurable hbX hbY
      refine hsome.trans ?_
      rw [h1, h2]
      exact mutualInfoRV_comp_le (hU 0).aemeasurable (hV 0).aemeasurable hf₁ hg₁
  have hmi_1 : mutualInfoRV (U 1) (V 1) P = mutualInfoRV X₂ Y₂ P := by
    refine le_antisymm ?_ ?_
    · have h1X : U 1 = (fun a ↦ Sum.inr (Sum.inr a)) ∘ X₂ := by ext ω; simp [U]
      have h1Y : V 1 = (fun b ↦ Sum.inr (Sum.inr b)) ∘ Y₂ := by ext ω; simp [V]
      rw [h1X, h1Y]
      exact mutualInfoRV_comp_le hX₂.aemeasurable hY₂.aemeasurable
        (measurable_inr.comp measurable_inr) (measurable_inr.comp measurable_inr)
    · let f₂ : (Unit ⊕ α₁) ⊕ (Unit ⊕ α₂) → Unit ⊕ α₂ :=
        Sum.elim (fun _ ↦ Sum.inl ()) id
      let g₂ : (Unit ⊕ β₁) ⊕ (Unit ⊕ β₂) → Unit ⊕ β₂ :=
        Sum.elim (fun _ ↦ Sum.inl ()) id
      have hf₂ : Measurable f₂ := Measurable.sumElim measurable_const measurable_id
      have hg₂ : Measurable g₂ := Measurable.sumElim measurable_const measurable_id
      have h1 : (fun ω ↦ (Sum.inr (X₂ ω) : Unit ⊕ α₂)) = f₂ ∘ U 1 := by ext ω; simp [U, f₂]
      have h2 : (fun ω ↦ (Sum.inr (Y₂ ω) : Unit ⊕ β₂)) = g₂ ∘ V 1 := by ext ω; simp [V, g₂]
      let bX : Unit ⊕ α₂ → α₂ := Sum.elim (fun _ ↦ X₂ ω₀) id
      let bY : Unit ⊕ β₂ → β₂ := Sum.elim (fun _ ↦ Y₂ ω₀) id
      have hbX : Measurable bX := Measurable.sumElim measurable_const measurable_id
      have hbY : Measurable bY := Measurable.sumElim measurable_const measurable_id
      have h1' : X₂ = bX ∘ (fun ω ↦ (Sum.inr (X₂ ω) : Unit ⊕ α₂)) := rfl
      have h2' : Y₂ = bY ∘ (fun ω ↦ (Sum.inr (Y₂ ω) : Unit ⊕ β₂)) := rfl
      have hsome : mutualInfoRV X₂ Y₂ P ≤
          mutualInfoRV (fun ω ↦ (Sum.inr (X₂ ω) : Unit ⊕ α₂))
            (fun ω ↦ (Sum.inr (Y₂ ω) : Unit ⊕ β₂)) P := by
        conv_lhs => rw [h1', h2']
        exact mutualInfoRV_comp_le (measurable_inr.comp hX₂).aemeasurable
          (measurable_inr.comp hY₂).aemeasurable hbX hbY
      refine hsome.trans ?_
      rw [h1, h2]
      exact mutualInfoRV_comp_le (hU 1).aemeasurable (hV 1).aemeasurable hf₂ hg₂
  have hdp_pair :
      mutualInfoRV (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P ≤
        mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P := by
    let φX : α₁ × α₂ → (Fin 2 → (Unit ⊕ α₁) ⊕ (Unit ⊕ α₂)) := fun p i ↦
      if i = 0 then Sum.inl (Sum.inr p.1) else Sum.inr (Sum.inr p.2)
    let φY : β₁ × β₂ → (Fin 2 → (Unit ⊕ β₁) ⊕ (Unit ⊕ β₂)) := fun p i ↦
      if i = 0 then Sum.inl (Sum.inr p.1) else Sum.inr (Sum.inr p.2)
    have hφX : Measurable φX := Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_inl.comp (measurable_inr.comp measurable_fst)
      · exact measurable_inr.comp (measurable_inr.comp measurable_snd)
    have hφY : Measurable φY := Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_inl.comp (measurable_inr.comp measurable_fst)
      · exact measurable_inr.comp (measurable_inr.comp measurable_snd)
    have h1 : (fun ω i ↦ U i ω) = φX ∘ (fun ω ↦ (X₁ ω, X₂ ω)) := by ext ω i; rfl
    have h2 : (fun ω i ↦ V i ω) = φY ∘ (fun ω ↦ (Y₁ ω, Y₂ ω)) := by ext ω i; rfl
    rw [h1, h2]
    exact mutualInfoRV_comp_le (hX₁.prodMk hX₂).aemeasurable (hY₁.prodMk hY₂).aemeasurable
      hφX hφY
  rw [hmi_0, hmi_1] at htsum
  exact htsum.trans hdp_pair

private lemma mutualInfoRV_complex_eq_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X XHat : Ω → ℂ} (hX : Measurable X) (hXHat : Measurable XHat) :
    mutualInfoRV (fun ω ↦ ((X ω).re, (X ω).im)) (fun ω ↦ ((XHat ω).re, (XHat ω).im)) P =
      mutualInfoRV X XHat P := by
  let e := Complex.measurableEquivRealProd
  refine le_antisymm ?_ ?_
  · exact mutualInfoRV_comp_le hX.aemeasurable hXHat.aemeasurable e.measurable e.measurable
  · have h1 : X = e.symm ∘ (fun ω ↦ ((X ω).re, (X ω).im)) :=
      funext fun ω ↦ (e.symm_apply_apply (X ω)).symm
    have h2 : XHat = e.symm ∘ (fun ω ↦ ((XHat ω).re, (XHat ω).im)) :=
      funext fun ω ↦ (e.symm_apply_apply (XHat ω)).symm
    conv_lhs => rw [h1, h2]
    exact mutualInfoRV_comp_le (e.measurable.comp hX).aemeasurable
      (e.measurable.comp hXHat).aemeasurable e.symm.measurable e.symm.measurable

private lemma scalarGaussian_rd_converse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V)
    {lam : ℝ≥0} (hlam : 0 < (lam : ℝ)) (hU : HasLaw U (gaussianReal 0 lam) P)
    {d : ℝ} (hd : 0 ≤ d) (hint : Integrable (fun ω ↦ (U ω - V ω) ^ 2) P)
    (hmse : ∫ ω, (U ω - V ω) ^ 2 ∂P ≤ d) :
    scalarGaussianRdpfFormula d (max (lam : ℝ) d) lam ≤ mutualInfoRV U V P := by
  let P_U : Measure ℝ := gaussianReal 0 lam
  let ρ : Measure (ℝ × ℝ) := P.map (fun ω ↦ (U ω, V ω))
  have _ : AEMeasurable (fun ω ↦ (U ω, V ω)) P := (hU_meas.prodMk hV_meas).aemeasurable
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hfst : ρ.fst = P_U := by
    rw [Measure.fst, Measure.map_map measurable_fst (hU_meas.prodMk hV_meas)]
    exact hU.map_eq
  have hdist_lint : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ^ 2 ∂ρ ≤ ENNReal.ofReal d := by
    rw [lintegral_map (by fun_prop) (hU_meas.prodMk hV_meas)]
    have hcongr : ∀ ω : Ω, ‖U ω - V ω‖ₑ ^ 2 = ENNReal.ofReal ((U ω - V ω) ^ 2) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [hcongr]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmse
  have hperc_lint :
      TauCeti.wassersteinEDist 2 P_U ρ.snd ^ (2 : ℝ) ≤ ENNReal.ofReal (max (lam : ℝ) d) := by
    have hd_meas : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := measurable_edist
    have hcoup : TauCeti.IsCoupling ρ P_U ρ.snd := ⟨hfst, rfl⟩
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
      TauCeti.wassersteinEDist_rpow_eq_transportCost hd_meas two_ne_zero ENNReal.ofNat_ne_top]
    refine (TauCeti.transportCost_le_lintegral hcoup _).trans ?_
    have hcost : ∀ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal = ‖z.1 - z.2‖ₑ ^ 2 := fun z ↦ by
      rw [eDist_eq_eNorm_sub, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    simp_rw [hcost]
    exact hdist_lint.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hperc_nn : 0 ≤ max (lam : ℝ) d := le_trans hlam.le (le_max_left _ _)
  rw [← rdpf_gaussianReal_eq 0 hd hperc_nn, rdpf_eq_iInf_joint, mutualInfoRV_def]
  exact iInf₂_le_of_le ρ hρ_prob
    (iInf₂_le_of_le hfst hdist_lint (iInf_le_of_le hperc_lint le_rfl))

/-- **Quadratic Rate–Distortion Converse for CSCG Sources**: for any circularly symmetric complex
Gaussian source $X \sim \mathcal{CN}(0, \sigma^2)$ ($\sigma^2 > 0$) and any measurable
reconstruction $\hat{X}$ with $\mathbb{E}[\|X - \hat{X}\|^2] \le D$ ($D > 0$), the mutual
information in bits satisfies $I(X; \hat{X}) / \ln 2 \ge R(D) = \max\{0, \log_2(\sigma^2 / D)\}$. -/
theorem mutualInfoRV_bits_ge_of_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X XHat : Ω → ℂ} {sigmaSq D : ℝ}
    (hX_meas : Measurable X) (hXHat_meas : Measurable XHat)
    (hX : HasLaw X (PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq) P)
    (hσ : 0 < sigmaSq) (hD : 0 < D)
    (hint : Integrable (fun ω ↦ ‖X ω - XHat ω‖ ^ 2) P)
    (hmse : ∫ ω, ‖X ω - XHat ω‖ ^ 2 ∂P ≤ D) :
    ENNReal.ofReal (complexGaussianRateDistortionBits sigmaSq D) ≤
      mutualInfoRV X XHat P / ENNReal.ofReal (Real.log 2) := by
  let lam : ℝ≥0 := ⟨sigmaSq / 2, div_nonneg hσ.le zero_le_two⟩
  have hlam : 0 < (lam : ℝ) := half_pos hσ
  have hX_re : HasLaw (fun ω ↦ (X ω).re) (gaussianReal 0 lam) P :=
    PaperLib.ProbabilityTheory.HasLaw.re_of_complexScalarRayleigh hX hσ.le
  have hX_im : HasLaw (fun ω ↦ (X ω).im) (gaussianReal 0 lam) P :=
    PaperLib.ProbabilityTheory.HasLaw.im_of_complexScalarRayleigh hX hσ.le
  have hind : IndepFun (fun ω ↦ (X ω).re) (fun ω ↦ (X ω).im) P :=
    PaperLib.ProbabilityTheory.HasLaw.indepFun_re_im_of_complexScalarRayleigh hX hσ.le
  have hdecomp : ∀ ω : Ω,
      ‖X ω - XHat ω‖ ^ 2 = ((X ω).re - (XHat ω).re) ^ 2 + ((X ω).im - (XHat ω).im) ^ 2 :=
    fun ω ↦ complex_norm_sq_eq_re_sq_add_im_sq (X ω - XHat ω)
  have hint_re : Integrable (fun ω ↦ ((X ω).re - (XHat ω).re) ^ 2) P :=
    hint.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), hdecomp ω]
      linarith [sq_nonneg ((X ω).im - (XHat ω).im)])
  have hint_im : Integrable (fun ω ↦ ((X ω).im - (XHat ω).im) ^ 2) P :=
    hint.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), hdecomp ω]
      linarith [sq_nonneg ((X ω).re - (XHat ω).re)])
  set d₁ : ℝ := ∫ ω, ((X ω).re - (XHat ω).re) ^ 2 ∂P
  set d₂ : ℝ := ∫ ω, ((X ω).im - (XHat ω).im) ^ 2 ∂P
  have hd₁_nn : 0 ≤ d₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hd₂_nn : 0 ≤ d₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hd_sum : d₁ + d₂ ≤ D := by
    rw [← integral_add hint_re hint_im]
    simpa only [← hdecomp] using hmse
  have hmi_add :
      mutualInfoRV (fun ω ↦ (X ω).re) (fun ω ↦ (XHat ω).re) P +
        mutualInfoRV (fun ω ↦ (X ω).im) (fun ω ↦ (XHat ω).im) P ≤
      mutualInfoRV X XHat P :=
    (mutualInfoRV_pair_ge_add_of_indepFun
      (Complex.measurable_re.comp hX_meas) (Complex.measurable_im.comp hX_meas)
      (Complex.measurable_re.comp hXHat_meas) (Complex.measurable_im.comp hXHat_meas)
      hind).trans_eq (mutualInfoRV_complex_eq_re_im hX_meas hXHat_meas)
  have hlb₁ := scalarGaussian_rd_converse
    (Complex.measurable_re.comp hX_meas) (Complex.measurable_re.comp hXHat_meas)
    hlam hX_re hd₁_nn hint_re le_rfl
  have hlb₂ := scalarGaussian_rd_converse
    (Complex.measurable_im.comp hX_meas) (Complex.measurable_im.comp hXHat_meas)
    hlam hX_im hd₂_nn hint_im le_rfl
  rcases hd₁_nn.eq_or_lt with hd₁_zero | hd₁_pos
  · rw [← hd₁_zero, scalarGaussianRdpfFormula_zero_left hlam, top_le_iff] at hlb₁
    have htop : mutualInfoRV X XHat P = ⊤ :=
      top_unique ((hlb₁ ▸ le_self_add : ⊤ ≤ _).trans hmi_add)
    rw [htop, ENNReal.top_div]
    simp [ENNReal.ofReal_ne_top]
  rcases hd₂_nn.eq_or_lt with hd₂_zero | hd₂_pos
  · rw [← hd₂_zero, scalarGaussianRdpfFormula_zero_left hlam, top_le_iff] at hlb₂
    have htop : mutualInfoRV X XHat P = ⊤ :=
      top_unique ((hlb₂ ▸ le_add_self : ⊤ ≤ _).trans hmi_add)
    rw [htop, ENNReal.top_div]
    simp [ENNReal.ofReal_ne_top]
  have hform_eq : ∀ {d : ℝ}, 0 < d →
      scalarGaussianRdpfFormula d (max (lam : ℝ) d) lam =
        ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((lam : ℝ) / d))) := by
    intro d hd_pos
    by_cases hle : (lam : ℝ) ≤ d
    · have hmax : max (lam : ℝ) d = d := max_eq_right hle
      rw [hmax, scalarGaussianRdpfFormula_of_ge_dMax
        (by rw [scalarGaussianDMax_eq_self_of_le hle]; exact hle)]
      have hlog_np : 2⁻¹ * Real.log ((lam : ℝ) / d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Real.log_nonpos (div_nonneg hlam.le hd_pos.le) ((div_le_one hd_pos).mpr hle))
      rw [max_eq_left hlog_np, ENNReal.ofReal_zero]
    · push Not at hle
      have hmax : max (lam : ℝ) d = (lam : ℝ) := max_eq_left hle.le
      have hlt_dmax : d < scalarGaussianDMax (lam : ℝ) lam := by
        rw [scalarGaussianDMax_eq_self_of_le le_rfl]; exact hle
      have hrd : d ≤ (lam : ℝ) ∧ √(lam : ℝ) - √((lam : ℝ) - d) ≤ √(lam : ℝ) :=
        ⟨hle.le, sub_le_self _ (Real.sqrt_nonneg _)⟩
      rw [hmax, scalarGaussianRdpfFormula_of_pos_lt_dMax_rd hd_pos hlt_dmax hrd]
      have hlog_nn : 0 ≤ 2⁻¹ * Real.log ((lam : ℝ) / d) :=
        mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hd_pos).mpr hle.le))
      rw [max_eq_right hlog_nn]
  rw [hform_eq hd₁_pos] at hlb₁
  rw [hform_eq hd₂_pos] at hlb₂
  have hlog2_pos : 0 < ENNReal.ofReal (Real.log 2) := ENNReal.ofReal_pos.mpr log_two_pos_cg
  rw [ENNReal.le_div_iff_mul_le (Or.inl hlog2_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  have hnat_mul :
      ENNReal.ofReal (complexGaussianRateDistortionBits sigmaSq D) * ENNReal.ofReal (Real.log 2) =
        ENNReal.ofReal (max 0 (Real.log (sigmaSq / D))) := by
    rw [← ENNReal.ofReal_mul (complexGaussianRateDistortionBits_nonneg sigmaSq D),
      complexGaussianRateDistortionBits_def, max_mul_of_nonneg _ _ log_two_pos_cg.le, zero_mul,
      Real.logb, div_mul_cancel₀ _ log_two_pos_cg.ne']
  rw [hnat_mul]
  have hsum_enn :
      ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((lam : ℝ) / d₁)) +
        max 0 (2⁻¹ * Real.log ((lam : ℝ) / d₂))) ≤ mutualInfoRV X XHat P := by
    rw [ENNReal.ofReal_add (le_max_left 0 _) (le_max_left 0 _)]
    exact (add_le_add hlb₁ hlb₂).trans hmi_add
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsum_enn
  have hamgm : 4 * (d₁ * d₂) ≤ D ^ 2 := by
    nlinarith [sq_nonneg (d₁ - d₂)]
  have hratio_le : (sigmaSq / D) ^ 2 ≤ ((lam : ℝ) / d₁) * ((lam : ℝ) / d₂) := by
    have hlam_val : (lam : ℝ) = sigmaSq / 2 := rfl
    rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (sq_pos_of_pos hD)
      (mul_pos hd₁_pos hd₂_pos)]
    have hid : sigmaSq ^ 2 * (d₁ * d₂) = ((lam : ℝ) * (lam : ℝ)) * (4 * (d₁ * d₂)) := by
      rw [hlam_val]; ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hamgm (mul_nonneg hlam.le hlam.le)
  have hlog_ge : Real.log (sigmaSq / D) ≤
      2⁻¹ * Real.log ((lam : ℝ) / d₁) + 2⁻¹ * Real.log ((lam : ℝ) / d₂) := by
    have hlog_sq : Real.log ((sigmaSq / D) ^ 2) = 2 * Real.log (sigmaSq / D) := by
      rw [Real.log_pow]; norm_num
    have hlog_prod :
        Real.log (((lam : ℝ) / d₁) * ((lam : ℝ) / d₂)) =
          Real.log ((lam : ℝ) / d₁) + Real.log ((lam : ℝ) / d₂) :=
      Real.log_mul (div_pos hlam hd₁_pos).ne' (div_pos hlam hd₂_pos).ne'
    have hmon := Real.log_le_log (sq_pos_of_pos (div_pos hσ hD)) hratio_le
    rw [hlog_sq, hlog_prod] at hmon
    linarith
  calc max 0 (Real.log (sigmaSq / D))
      ≤ max 0 (2⁻¹ * Real.log ((lam : ℝ) / d₁) + 2⁻¹ * Real.log ((lam : ℝ) / d₂)) :=
        max_le_max_left 0 hlog_ge
    _ ≤ max 0 (2⁻¹ * Real.log ((lam : ℝ) / d₁)) + max 0 (2⁻¹ * Real.log ((lam : ℝ) / d₂)) :=
        max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
          (add_le_add (le_max_right 0 _) (le_max_right 0 _))

/-- **Quadratic Distortion–Rate Converse for CSCG Sources**: if a measurable reconstruction
$\hat{X}$ of $X \sim \mathcal{CN}(0, \sigma^2)$ ($\sigma^2 > 0$) has finite mutual information
$I(X; \hat{X}) / \ln 2 \le R$ bits and expected squared distortion at most $D > 0$, then
$D \ge D(R) = \sigma^2 2^{-R}$. -/
theorem complexGaussianDistortionRateBits_le_of_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X XHat : Ω → ℂ} {sigmaSq D R : ℝ}
    (hX_meas : Measurable X) (hXHat_meas : Measurable XHat)
    (hX : HasLaw X (PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq) P)
    (hσ : 0 < sigmaSq) (hD : 0 < D)
    (hint : Integrable (fun ω ↦ ‖X ω - XHat ω‖ ^ 2) P)
    (hmse : ∫ ω, ‖X ω - XHat ω‖ ^ 2 ∂P ≤ D)
    (hI_ne_top : mutualInfoRV X XHat P ≠ ⊤)
    (hR : (mutualInfoRV X XHat P).toReal / Real.log 2 ≤ R) :
    complexGaussianDistortionRateBits sigmaSq R ≤ D := by
  have hconv := mutualInfoRV_bits_ge_of_complexScalarRayleigh hX_meas hXHat_meas hX hσ hD hint hmse
  have hlog2_pos : 0 < ENNReal.ofReal (Real.log 2) := ENNReal.ofReal_pos.mpr log_two_pos_cg
  have hdiv_ne_top : mutualInfoRV X XHat P / ENNReal.ofReal (Real.log 2) ≠ ⊤ :=
    ENNReal.div_ne_top hI_ne_top hlog2_pos.ne'
  have htoReal := ENNReal.toReal_mono hdiv_ne_top hconv
  rw [ENNReal.toReal_ofReal (complexGaussianRateDistortionBits_nonneg sigmaSq D),
    ENNReal.toReal_div, ENNReal.toReal_ofReal log_two_pos_cg.le] at htoReal
  have hR_nn : 0 ≤ R :=
    (complexGaussianRateDistortionBits_nonneg sigmaSq D).trans (htoReal.trans hR)
  exact (complexGaussianRateDistortionBits_le_iff hσ hD hR_nn).1 (htoReal.trans hR)

end Converse

section Achievability

private lemma mutualInfo_linearGaussian_prod {lam v₀ : ℝ≥0} (a : ℝ) (hv₀ : v₀ ≠ 0) :
    mutualInfo (((gaussianReal 0 lam).prod (gaussianReal 0 v₀)).map
        fun p : ℝ × ℝ ↦ (p.1, a * p.1 + p.2)) =
      ENNReal.ofReal (2⁻¹ * Real.log ((a ^ 2 * (lam : ℝ) + v₀) / v₀)) := by
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 lam).prod (gaussianReal 0 v₀)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, a * p.1 + p.2)
  have hΦ : Measurable Φ := by fun_prop
  let κ : Kernel ℝ ℝ :=
    (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v₀)).map fun p : ℝ × ℝ ↦ a * p.1 + p.2
  have _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hκ_apply : ∀ x : ℝ, κ x = gaussianReal (a * x) v₀ := fun x ↦ by
    have hm : Measurable fun p : ℝ × ℝ ↦ a * p.1 + p.2 := by fun_prop
    rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
    have hfun : ((fun p : ℝ × ℝ ↦ a * p.1 + p.2) ∘ Prod.mk x) = ((a * x) + ·) := by ext z; simp
    rw [hfun, gaussianReal_map_const_add, zero_add]
  have hcomp_eq : gaussianReal 0 lam ⊗ₘ κ = P₀.map Φ := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs)]
    congr 1 with x
    have hshift : Measurable fun z : ℝ ↦ a * x + z := by fun_prop
    rw [hκ_apply, ← zero_add (a * x), ← gaussianReal_map_const_add,
      Measure.map_apply hshift (measurable_prodMk_left hs)]
    rfl
  let aSq : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩
  let ν_nn : ℝ≥0 := aSq * lam + v₀
  have hν_ne : ν_nn ≠ 0 := fun h0 ↦ hv₀ (le_antisymm (h0 ▸ le_add_left le_rfl) zero_le)
  have hsnd_eq : κ ∘ₘ gaussianReal 0 lam = gaussianReal 0 ν_nn := by
    rw [← Measure.snd_compProd, hcomp_eq, Measure.snd, Measure.map_map measurable_snd hΦ]
    have hind₀ : IndepFun Prod.fst Prod.snd P₀ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [P₀, show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from funext Prod.eta]
    have hind : IndepFun (fun p : ℝ × ℝ ↦ a * p.1) Prod.snd P₀ :=
      hind₀.comp (by fun_prop) measurable_id
    have h1 : HasLaw (fun p : ℝ × ℝ ↦ a * p.1) (gaussianReal 0 (aSq * lam)) P₀ := by
      have h := gaussianReal_const_mul (⟨measurable_fst.aemeasurable, by simp [P₀]⟩ :
        HasLaw Prod.fst (gaussianReal 0 lam) P₀) a
      rwa [mul_zero] at h
    have h2 : HasLaw Prod.snd (gaussianReal 0 v₀) P₀ := ⟨measurable_snd.aemeasurable, by simp [P₀]⟩
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
    rwa [add_zero] at hsum
  rw [← hcomp_eq, mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd, hsnd_eq,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  let g : ℝ → ℝ := fun x ↦ 2⁻¹ * (Real.log ((ν_nn : ℝ) / v₀) + ((v₀ : ℝ) + (a * x) ^ 2) / ν_nn - 1)
  have hfiber : ∀ x : ℝ,
      klDiv (κ x) (Kernel.const ℝ (gaussianReal 0 ν_nn) x) = ENNReal.ofReal (g x) := fun x ↦ by
    rw [hκ_apply, Kernel.const_apply, klDiv_gaussianReal _ _ hv₀ hν_ne]
    congr 1; dsimp [g]; ring
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    have htr := toReal_klDiv_gaussianReal (a * x) 0 hv₀ hν_ne
    simp only [sub_zero] at htr
    have hnn := ENNReal.toReal_nonneg (a := klDiv (gaussianReal (a * x) v₀) (gaussianReal 0 ν_nn))
    rw [htr] at hnn; dsimp [g]; linarith
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 lam) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hexp : g = fun x ↦ 2⁻¹ * (Real.log ((ν_nn : ℝ) / v₀) - 1 + (v₀ : ℝ) / ν_nn) +
      (2⁻¹ * a ^ 2 / ν_nn) * x ^ 2 := by ext x; dsimp [g]; ring
  have hint_g : Integrable g (gaussianReal 0 lam) := by
    rw [hexp]; exact (integrable_const _).add (hint_sq.const_mul _)
  rw [lintegral_congr hfiber, ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nn)]
  congr 1; rw [hexp]
  rw [integral_add (integrable_const _) (hint_sq.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    TauCeti.Probability.integral_sq_gaussianReal]
  have hν_pos : (0 : ℝ) < ν_nn := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hν_ne)
  have hν_coe : (ν_nn : ℝ) = a ^ 2 * (lam : ℝ) + v₀ := rfl
  rw [hν_coe] at hν_pos ⊢
  field_simp [hν_pos.ne']; ring

private lemma integral_linearGaussian_err_sq (lam v₀ : ℝ≥0) (a : ℝ) :
    let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 lam).prod (gaussianReal 0 v₀)
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - (a * p.1 + p.2)) ^ 2) P₀ ∧
      ∫ p : ℝ × ℝ, (p.1 - (a * p.1 + p.2)) ^ 2 ∂P₀ = (1 - a) ^ 2 * (lam : ℝ) + (v₀ : ℝ) := by
  intro P₀
  have hfst : MemLp Prod.fst 2 P₀ := by
    change MemLp (id ∘ Prod.fst) 2 P₀
    rw [← memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable]
    simpa [P₀] using memLp_id_gaussianReal (μ := 0) (v := lam) 2
  have hsnd : MemLp Prod.snd 2 P₀ := by
    change MemLp (id ∘ Prod.snd) 2 P₀
    rw [← memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable]
    simpa [P₀] using memLp_id_gaussianReal (μ := 0) (v := v₀) 2
  have hexp : ∀ p : ℝ × ℝ, (p.1 - (a * p.1 + p.2)) ^ 2 =
      ((1 - a) ^ 2 * p.1 ^ 2 - 2 * (1 - a) * (p.1 * p.2)) + p.2 ^ 2 := fun _ ↦ by ring
  have hint_p1_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) P₀ := hfst.integrable_sq
  have hint_p2_sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P₀ := hsnd.integrable_sq
  have hint_cross : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) P₀ := hfst.integrable_mul hsnd
  have hint_sub : Integrable (fun p : ℝ × ℝ ↦ (1 - a) ^ 2 * p.1 ^ 2 - 2 * (1 - a) * (p.1 * p.2))
      P₀ :=
    (hint_p1_sq.const_mul _).sub (hint_cross.const_mul _)
  have hint_all : Integrable (fun p : ℝ × ℝ ↦ (p.1 - (a * p.1 + p.2)) ^ 2) P₀ := by
    simp_rw [hexp]
    exact hint_sub.add hint_p2_sq
  refine ⟨hint_all, ?_⟩
  simp_rw [hexp]
  rw [integral_add hint_sub hint_p2_sq,
    integral_sub (hint_p1_sq.const_mul _) (hint_cross.const_mul _),
    integral_const_mul, integral_const_mul]
  have hcross_eq : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P₀ = 0 := by
    dsimp [P₀]
    rw [integral_prod (fun p : ℝ × ℝ ↦ p.1 * p.2) hint_cross]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, (x, y).1 * (x, y).2 ∂gaussianReal 0 v₀ = 0 := fun x ↦ by
      change ∫ y : ℝ, x * y ∂gaussianReal 0 v₀ = 0
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    simp [hinner]
  have hv1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P₀ = (lam : ℝ) := by
    dsimp [P₀]
    rw [integral_prod (fun p : ℝ × ℝ ↦ p.1 ^ 2) hint_p1_sq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 lam
  have hv2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P₀ = (v₀ : ℝ) := by
    dsimp [P₀]
    rw [integral_prod_symm (fun p : ℝ × ℝ ↦ p.2 ^ 2) hint_p2_sq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v₀
  rw [hcross_eq, mul_zero, sub_zero, hv1, hv2]

private lemma measurable_complex_mk {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ (⟨f x, g x⟩ : ℂ)) :=
  Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk hg)

private lemma mutualInfoRV_const_right {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    (hX : Measurable X) (y₀ : β) :
    mutualInfoRV X (fun _ ↦ y₀) P = 0 := by
  rw [mutualInfoRV_def, mutualInfo_def]
  have _ : IsProbabilityMeasure (P.map X) := inferInstance
  have hmap : (P.map fun ω ↦ (X ω, y₀)) = (P.map X).prod (Measure.dirac y₀) := by
    refine (Measure.prod_eq (μ := P.map X) (ν := Measure.dirac y₀) fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (hX.prodMk measurable_const) (hs.prod ht),
      Measure.map_apply hX hs, Measure.dirac_apply' _ ht]
    by_cases hy : y₀ ∈ t
    · have hpre : (fun ω ↦ (X ω, y₀)) ⁻¹' (s ×ˢ t) = X ⁻¹' s := by
        ext ω; simp [hy]
      rw [hpre, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    · have hpre : (fun ω ↦ (X ω, y₀)) ⁻¹' (s ×ˢ t) = ∅ := by
        ext ω; simp [hy]
      rw [hpre, measure_empty, Set.indicator_of_notMem hy, mul_zero]
  rw [hmap, Measure.fst_prod, Measure.snd_prod, klDiv_self]

/-- **Quadratic Rate–Distortion Achievability for CSCG Sources**: for every $\sigma^2 > 0$ and
$R \ge 0$, setting $D := \sigma^2 2^{-R}$, there exist a probability space $(\Omega, P)$ and
measurable complex random variables $X, \hat{X} : \Omega \to \mathbb{C}$ such that
$X \sim \mathcal{CN}(0, \sigma^2)$, $\|X - \hat{X}\|^2 \in L^1(P)$,
$\mathbb{E}[\|X - \hat{X}\|^2] = D$, $I(X; \hat{X}) < \infty$, and $I(X; \hat{X}) / \ln 2 = R$. -/
theorem exists_complexScalarRayleigh_achieving_distortionRate {sigmaSq R : ℝ}
    (hσ : 0 < sigmaSq) (hR : 0 ≤ R) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X XHat : Ω → ℂ),
      Measurable X ∧ Measurable XHat ∧
      HasLaw X (PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq) P ∧
      Integrable (fun ω ↦ ‖X ω - XHat ω‖ ^ 2) P ∧
      ∫ ω, ‖X ω - XHat ω‖ ^ 2 ∂P = complexGaussianDistortionRateBits sigmaSq R ∧
      mutualInfoRV X XHat P ≠ ⊤ ∧
      (mutualInfoRV X XHat P).toReal / Real.log 2 = R := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · refine ⟨ℂ, inferInstance, PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq,
      inferInstance, id, fun _ ↦ 0, measurable_id, measurable_const,
      HasLaw.id (μ := PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq),
      ?_, ?_, ?_, ?_⟩
    · have hint0 : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0 - 0‖ ^ 2)
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
            ((sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) :=
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ 0
      rw [PaperLib.ProbabilityTheory.complexScalarRayleighLaw_def]
      exact (integrable_map_measure (f := fun z : Fin 1 → ℂ ↦ z 0)
        (g := fun ω : ℂ ↦ ‖id ω - (fun _ : ℂ ↦ (0 : ℂ)) ω‖ ^ 2)
        (by fun_prop) (measurable_pi_apply (0 : Fin 1)).aemeasurable).2 hint0
    · have hC : ((sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
        have hdiag : ((sigmaSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
            Matrix.diagonal (fun _ : Fin 1 ↦ (sigmaSq : ℂ)) := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [hdiag]
        exact Matrix.PosSemidef.diagonal (fun _ ↦ Complex.zero_le_real.mpr hσ.le)
      rw [PaperLib.ProbabilityTheory.complexScalarRayleighLaw_def,
        integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable (by fun_prop)]
      change ∫ x : Fin 1 → ℂ, ‖x 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 ∂_ = _
      rw [TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC 0,
        complexGaussianDistortionRateBits_zero]
      simp
    · rw [mutualInfoRV_const_right measurable_id (0 : ℂ)]
      exact ENNReal.zero_ne_top
    · rw [mutualInfoRV_const_right measurable_id (0 : ℂ), ENNReal.toReal_zero, zero_div]
  · let lam : ℝ≥0 := ⟨sigmaSq / 2, div_nonneg hσ.le zero_le_two⟩
    have hlam_pos : 0 < (lam : ℝ) := half_pos hσ
    let q : ℝ := (2 : ℝ) ^ (-R)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    let a : ℝ := 1 - q
    have ha_pos : 0 < a := sub_pos.mpr hq_lt_one
    let v₀ : ℝ≥0 := ⟨(lam : ℝ) * q * a, mul_nonneg (mul_nonneg hlam_pos.le hq_pos.le) ha_pos.le⟩
    have hv₀_pos : 0 < (v₀ : ℝ) := mul_pos (mul_pos hlam_pos hq_pos) ha_pos
    have hv₀_ne : v₀ ≠ 0 := NNReal.coe_ne_zero.mp hv₀_pos.ne'
    let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 lam).prod (gaussianReal 0 v₀)
    let P : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := P₀.prod P₀
    let X : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ω ↦ ⟨ω.1.1, ω.2.1⟩
    let XHat : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ω ↦ ⟨a * ω.1.1 + ω.1.2, a * ω.2.1 + ω.2.2⟩
    have hX_meas : Measurable X :=
      measurable_complex_mk (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)
    have hXHat_meas : Measurable XHat :=
      measurable_complex_mk
        ((measurable_const.mul (measurable_fst.comp measurable_fst)).add
          (measurable_snd.comp measurable_fst))
        ((measurable_const.mul (measurable_fst.comp measurable_snd)).add
          (measurable_snd.comp measurable_snd))
    have hX_law : HasLaw X (PaperLib.ProbabilityTheory.complexScalarRayleighLaw sigmaSq) P := by
      refine ⟨hX_meas.aemeasurable, ?_⟩
      let e := Complex.measurableEquivRealProd
      refine MeasurableEquiv.map_measurableEquiv_injective e ?_
      have he_eq : (e : ℂ → ℝ × ℝ) = fun z ↦ (z.re, z.im) := rfl
      rw [Measure.map_map e.measurable hX_meas, he_eq,
        PaperLib.ProbabilityTheory.map_re_im_complexScalarRayleighLaw hσ.le]
      have hcomp : (fun z : ℂ ↦ (z.re, z.im)) ∘ X = Prod.map Prod.fst Prod.fst := by ext ω <;> rfl
      rw [hcomp, ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
      simp only [P₀, Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    obtain ⟨hint_1d, hmse_1d⟩ := integral_linearGaussian_err_sq lam v₀ a
    have hmp_fst : MeasurePreserving Prod.fst P P₀ := measurePreserving_fst
    have hmp_snd : MeasurePreserving Prod.snd P P₀ := measurePreserving_snd
    have hint_re :
        Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1.1 - (a * ω.1.1 + ω.1.2)) ^ 2) P :=
      (hmp_fst.integrable_comp hint_1d.aestronglyMeasurable).2 hint_1d
    have hint_im :
        Integrable (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.2.1 - (a * ω.2.1 + ω.2.2)) ^ 2) P :=
      (hmp_snd.integrable_comp hint_1d.aestronglyMeasurable).2 hint_1d
    have hnorm_eq : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ‖X ω - XHat ω‖ ^ 2) =
        fun ω ↦ (ω.1.1 - (a * ω.1.1 + ω.1.2)) ^ 2 + (ω.2.1 - (a * ω.2.1 + ω.2.2)) ^ 2 := by
      ext ω
      rw [complex_norm_sq_eq_re_sq_add_im_sq]
      rfl
    have hint_all : Integrable (fun ω ↦ ‖X ω - XHat ω‖ ^ 2) P := by
      rw [hnorm_eq]; exact hint_re.add hint_im
    have hmse_all : ∫ ω, ‖X ω - XHat ω‖ ^ 2 ∂P = complexGaussianDistortionRateBits sigmaSq R := by
      have h1 : ∫ ω : (ℝ × ℝ) × (ℝ × ℝ), (ω.1.1 - (a * ω.1.1 + ω.1.2)) ^ 2 ∂P =
          (1 - a) ^ 2 * (lam : ℝ) + (v₀ : ℝ) := by
        rw [← hmse_1d]
        dsimp [P]
        rw [integral_prod _ hint_re]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rfl
      have h2 : ∫ ω : (ℝ × ℝ) × (ℝ × ℝ), (ω.2.1 - (a * ω.2.1 + ω.2.2)) ^ 2 ∂P =
          (1 - a) ^ 2 * (lam : ℝ) + (v₀ : ℝ) := by
        rw [← hmse_1d]
        dsimp [P]
        rw [integral_prod_symm _ hint_im]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rfl
      rw [hnorm_eq, integral_add hint_re hint_im, h1, h2, complexGaussianDistortionRateBits_def]
      have h1a : 1 - a = q := by dsimp [a]; ring
      have hlam_val : (lam : ℝ) = sigmaSq / 2 := rfl
      have hv₀_val : (v₀ : ℝ) = (lam : ℝ) * q * a := rfl
      rw [h1a, hv₀_val, hlam_val]
      dsimp [a]
      ring
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, a * p.1 + p.2)
    have hΦ : Measurable Φ := by fun_prop
    have hmi_1d : mutualInfo (P₀.map Φ) = ENNReal.ofReal (2⁻¹ * (R * Real.log 2)) := by
      rw [mutualInfo_linearGaussian_prod a hv₀_ne]
      congr 2
      have hv₀_val : (v₀ : ℝ) = (lam : ℝ) * q * a := rfl
      have hnum : a ^ 2 * (lam : ℝ) + (v₀ : ℝ) = a * (lam : ℝ) := by
        rw [hv₀_val]; dsimp [a]; ring
      rw [hnum, hv₀_val,
        show (a * (lam : ℝ)) / ((lam : ℝ) * q * a) = q⁻¹ by
          field_simp [ha_pos.ne', hlam_pos.ne', hq_pos.ne']]
      dsimp [q]
      rw [← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
    have hind_pairs :
        IndepFun (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((X ω).re, (XHat ω).re))
          (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((X ω).im, (XHat ω).im)) P := by
      have hind₀ : IndepFun (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) Prod.snd P := by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable]
        simp [P, show (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ (ω.1, ω.2)) = id from funext Prod.eta]
      exact hind₀.comp hΦ hΦ
    have hmi_pair_eq :
        mutualInfoRV (fun ω ↦ ((X ω).re, (X ω).im)) (fun ω ↦ ((XHat ω).re, (XHat ω).im)) P =
          mutualInfoRV (fun ω ↦ (X ω).re) (fun ω ↦ (XHat ω).re) P +
            mutualInfoRV (fun ω ↦ (X ω).im) (fun ω ↦ (XHat ω).im) P := by
      let U : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun i ω ↦
        if i = 0 then (X ω).re else (X ω).im
      let V : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun i ω ↦
        if i = 0 then (XHat ω).re else (XHat ω).im
      have hU : ∀ i : Fin 2, Measurable (U i) := by
        intro i; fin_cases i
        · exact Complex.measurable_re.comp hX_meas
        · exact Complex.measurable_im.comp hX_meas
      have hV : ∀ i : Fin 2, Measurable (V i) := by
        intro i; fin_cases i
        · exact Complex.measurable_re.comp hXHat_meas
        · exact Complex.measurable_im.comp hXHat_meas
      have hindUV : iIndepFun (fun i ω ↦ (U i ω, V i ω)) P := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets hsets
        rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · have hne : (0 : Fin 2) ≠ 1 := by decide
          have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), (fun ω ↦ (U i ω, V i ω)) ⁻¹' sets i) =
              ((fun ω ↦ (U 0 ω, V 0 ω)) ⁻¹' sets 0) ∩ ((fun ω ↦ (U 1 ω, V 1 ω)) ⁻¹' sets 1) := by
            ext ω; simp
          rw [Finset.prod_pair hne, hinter]
          exact hind_pairs.measure_inter_preimage_eq_mul _ _
            (hsets 0 (by simp)) (hsets 1 (by simp))
      have heq := mutualInfoRV_eq_tsum_of_iIndepFun hU hV hindUV
      rw [tsum_fintype, Fin.sum_univ_two] at heq
      let eFin2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
        { toFun := fun f ↦ (f 0, f 1)
          invFun := fun p i ↦ if i = 0 then p.1 else p.2
          left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
          measurable_invFun := Measurable.of_eval fun i ↦ by
            fin_cases i
            · exact measurable_fst
            · exact measurable_snd }
      have hmap_back :
          mutualInfoRV (fun ω ↦ ((X ω).re, (X ω).im)) (fun ω ↦ ((XHat ω).re, (XHat ω).im)) P =
            mutualInfoRV (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P := by
        refine le_antisymm ?_ ?_
        · exact mutualInfoRV_comp_le (Measurable.of_eval hU).aemeasurable
            (Measurable.of_eval hV).aemeasurable eFin2.measurable eFin2.measurable
        · have h1 : (fun ω i ↦ U i ω) = eFin2.symm ∘ (fun ω ↦ ((X ω).re, (X ω).im)) := by
            ext ω i; fin_cases i <;> rfl
          have h2 : (fun ω i ↦ V i ω) = eFin2.symm ∘ (fun ω ↦ ((XHat ω).re, (XHat ω).im)) := by
            ext ω i; fin_cases i <;> rfl
          conv_lhs => rw [h1, h2]
          exact mutualInfoRV_comp_le (eFin2.measurable.comp (Measurable.of_eval hU)).aemeasurable
            (eFin2.measurable.comp (Measurable.of_eval hV)).aemeasurable
            eFin2.symm.measurable eFin2.symm.measurable
      rw [hmap_back, heq]
      rfl
    have hmi_re : mutualInfoRV (fun ω ↦ (X ω).re) (fun ω ↦ (XHat ω).re) P =
        ENNReal.ofReal (2⁻¹ * (R * Real.log 2)) := by
      rw [mutualInfoRV_def,
        show (P.map fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((X ω).re, (XHat ω).re)) = P₀.map Φ by
          have hcomp : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((X ω).re, (XHat ω).re)) = Φ ∘ Prod.fst := rfl
          rw [hcomp, ← Measure.map_map hΦ measurable_fst]
          simp [P],
        hmi_1d]
    have hmi_im : mutualInfoRV (fun ω ↦ (X ω).im) (fun ω ↦ (XHat ω).im) P =
        ENNReal.ofReal (2⁻¹ * (R * Real.log 2)) := by
      rw [mutualInfoRV_def,
        show (P.map fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((X ω).im, (XHat ω).im)) = P₀.map Φ by
          have hcomp : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((X ω).im, (XHat ω).im)) = Φ ∘ Prod.snd := rfl
          rw [hcomp, ← Measure.map_map hΦ measurable_snd]
          simp [P],
        hmi_1d]
    have hmi_full : mutualInfoRV X XHat P = ENNReal.ofReal (R * Real.log 2) := by
      rw [← mutualInfoRV_complex_eq_re_im hX_meas hXHat_meas, hmi_pair_eq, hmi_re, hmi_im,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    refine ⟨((ℝ × ℝ) × (ℝ × ℝ)), inferInstance, P, inferInstance, X, XHat,
      hX_meas, hXHat_meas, hX_law, hint_all, hmse_all, ?_, ?_⟩
    · rw [hmi_full]; exact ENNReal.ofReal_ne_top
    · rw [hmi_full, ENNReal.toReal_ofReal (by positivity),
        mul_div_cancel_right₀ _ log_two_pos_cg.ne']

end Achievability

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness evaluating `complexGaussianDistortionRateBits` at variance `4` and rates
`2` bits (`D = 1`) and `0` bits (`D = 4`), together with the integer-exponent specialization. -/
private theorem complexGaussianDistortionRateBits_witness :
    complexGaussianDistortionRateBits 4 2 = 1 ∧
      complexGaussianDistortionRateBits 4 0 = 4 ∧
      complexGaussianDistortionRateBits 4 ((2 : ℕ) : ℝ) = 4 * (2 : ℝ) ^ (-(2 : ℤ)) := by
  refine ⟨?_, complexGaussianDistortionRateBits_zero 4,
    complexGaussianDistortionRateBits_natCast 4 2⟩
  rw [complexGaussianDistortionRateBits_def, Real.rpow_neg (by norm_num)]
  norm_num

/-- Concrete witness evaluating `complexGaussianRateDistortionBits` at variance `4` in both the
active distortion regime `D = 1` (`R = 2` bits) and the inactive regime `D = 8` (`R = 0` bits). -/
private theorem complexGaussianRateDistortionBits_witness :
    complexGaussianRateDistortionBits 4 1 = 2 ∧
      complexGaussianRateDistortionBits 4 8 = 0 := by
  refine ⟨?_, complexGaussianRateDistortionBits_eq_zero_of_le (by norm_num) (by norm_num)
    (by norm_num)⟩
  rw [complexGaussianRateDistortionBits_of_le (by norm_num) (by norm_num),
    show (4 : ℝ) / 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
  norm_num

end Witnesses

end PaperLib.InformationTheory
