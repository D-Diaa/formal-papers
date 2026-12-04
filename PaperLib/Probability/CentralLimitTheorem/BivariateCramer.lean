module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bivariate Cramér Condition and One-Dimensional $C_c^2$ Fourier Inversion

Reusable Fourier-analytic infrastructure for bivariate characteristic functions
(`ProbabilityTheory.bivCharFun`, `ProbabilityTheory.HasBivariateCramerCondition`,
`ProbabilityTheory.HasSqPairCramerCondition`), Gaussian non-vacuity, variance positivity,
standardization invariance, covariance lower bounds, combined modulus decay, and $C_c^2$
Fourier inversion (`ProbabilityTheory.fourierWeight`).

## Main declarations

* `ProbabilityTheory.bivCharFun`, `ProbabilityTheory.bivCharFunTailSup`,
  `ProbabilityTheory.HasBivariateCramerCondition`, `ProbabilityTheory.HasSqPairCramerCondition`,
  `ProbabilityTheory.hasBivariateCramerCondition_iff_limsup_lt_one`,
  `ProbabilityTheory.norm_bivCharFun_gaussianReal_zero_one_sq`,
  `ProbabilityTheory.hasSqPairCramerCondition_gaussianReal_zero_one`.
* `ProbabilityTheory.variance_pos_of_hasSqPairCramerCondition`,
  `ProbabilityTheory.hasBivariateCramerCondition_standardize_sqPair`,
  `ProbabilityTheory.norm_bivCharFun_lt_one_of_ne_zero`,
  `ProbabilityTheory.exists_cov_sqPair_lower_bound`,
  `ProbabilityTheory.bivariate_cramer_charFun_decay`,
  `ProbabilityTheory.bivariate_cramer_charFun_max_bound`.
* `ProbabilityTheory.fourierWeight`,
  `ProbabilityTheory.fourierInv_fourier_of_compact_support_contDiff_two`,
  `ProbabilityTheory.eq_integral_fourierWeight_cexp`,
  `ProbabilityTheory.integral_norm_fourierWeight_le_of_support_Icc`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal FourierTransform NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bivariate Characteristic Function and Cramér Condition -/

/-- The bivariate characteristic function
`φ_{(X, Y)}(s₁, s₂) = E[exp(i (s₁ X + s₂ Y))]` of a pair of real random variables `(X, Y)`
with respect to a measure `P`. -/
noncomputable def bivCharFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (s₁ s₂ : ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((s₁ : ℂ) * (X ω : ℂ) + (s₂ : ℂ) * (Y ω : ℂ))) ∂P

/-- Definitional unfolding of `ProbabilityTheory.bivCharFun`. -/
theorem bivCharFun_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (s₁ s₂ : ℝ) :
    bivCharFun P X Y s₁ s₂ =
      ∫ ω, Complex.exp (Complex.I * ((s₁ : ℂ) * (X ω : ℂ) + (s₂ : ℂ) * (Y ω : ℂ))) ∂P := rfl

/-- Evaluation of `ProbabilityTheory.bivCharFun` at `(0, 0)`. -/
@[simp, grind =]
theorem bivCharFun_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    bivCharFun P X Y 0 0 = (P.real Set.univ : ℂ) := by simp [bivCharFun]

private lemma norm_cexp_I_lin (s₁ s₂ x y : ℝ) :
    ‖Complex.exp (Complex.I * ((s₁ : ℂ) * (x : ℂ) + (s₂ : ℂ) * (y : ℂ)))‖ = 1 := by
  rw [show Complex.I * ((s₁ : ℂ) * (x : ℂ) + (s₂ : ℂ) * (y : ℂ)) =
    (((s₁ * x + s₂ * y : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- On a probability space, the modulus of `bivCharFun P X Y s₁ s₂` is at most `1`. -/
theorem norm_bivCharFun_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (s₁ s₂ : ℝ) :
    ‖bivCharFun P X Y s₁ s₂‖ ≤ 1 := by
  rw [bivCharFun]; refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_cexp_I_lin]; simp

/-- Scaling `(s₁, s₂)` by `t : ℝ` turns `bivCharFun P X Y (t * s₁) (t * s₂)` into the
one-dimensional characteristic function of `s₁ * X + s₂ * Y` evaluated at `t`. -/
theorem bivCharFun_mul_eq_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (s₁ s₂ t : ℝ) :
    bivCharFun P X Y (t * s₁) (t * s₂) =
      charFun (P.map fun ω ↦ s₁ * X ω + s₂ * Y ω) t := by
  have hm : AEMeasurable (fun ω ↦ s₁ * X ω + s₂ * Y ω) P :=
    (hX.const_mul s₁).add (hY.const_mul s₂)
  rw [bivCharFun, charFun_apply_real,
    integral_map hm (f := fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)) (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; congr 1; push_cast; ring)

/-- Tail supremum modulus `sup_{s₁² + s₂² ≥ R²} ‖bivCharFun P X Y s₁ s₂‖` at radius `R`. -/
noncomputable def bivCharFunTailSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (R : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ s₁ s₂ : ℝ, R ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 ∧ r = ‖bivCharFun P X Y s₁ s₂‖ }

/-- A pair of real random variables `(X, Y)` on `(Ω, P)` satisfies the bivariate Cramér
condition if there exist `R₀ > 0` and `θ < 1` such that `‖bivCharFun P X Y s₁ s₂‖ ≤ θ`
whenever `R₀ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2`. -/
def HasBivariateCramerCondition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : Prop :=
  ∃ R₀ > 0, ∃ θ < 1, ∀ s₁ s₂ : ℝ, R₀ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 → ‖bivCharFun P X Y s₁ s₂‖ ≤ θ

/-- Characterization of `ProbabilityTheory.HasBivariateCramerCondition`. -/
@[simp, grind =]
theorem hasBivariateCramerCondition_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) :
    HasBivariateCramerCondition P X Y ↔
      ∃ R₀ > 0, ∃ θ < 1, ∀ s₁ s₂ : ℝ, R₀ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 →
        ‖bivCharFun P X Y s₁ s₂‖ ≤ θ := Iff.rfl

/-- A real random variable `X` on `(Ω, P)` satisfies the squared-pair bivariate Cramér
condition if `(X, X ^ 2)` satisfies `HasBivariateCramerCondition P X (fun ω ↦ X ω ^ 2)`. -/
def HasSqPairCramerCondition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  HasBivariateCramerCondition P X (fun ω ↦ X ω ^ 2)

/-- Characterization of `ProbabilityTheory.HasSqPairCramerCondition`. -/
@[simp, grind =]
theorem hasSqPairCramerCondition_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    HasSqPairCramerCondition P X ↔
      ∃ R₀ > 0, ∃ θ < 1, ∀ s₁ s₂ : ℝ, R₀ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 →
        ‖bivCharFun P X (fun ω ↦ X ω ^ 2) s₁ s₂‖ ≤ θ := Iff.rfl

private lemma bivCharFunTailSup_nonneg_and_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X Y : Ω → ℝ) (R : ℝ) :
    0 ≤ bivCharFunTailSup P X Y R ∧ bivCharFunTailSup P X Y R ≤ 1 := by
  let S : Set ℝ :=
    { r : ℝ | ∃ s₁ s₂ : ℝ, R ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 ∧ r = ‖bivCharFun P X Y s₁ s₂‖ }
  have hbdd : BddAbove S :=
    ⟨1, by rintro r ⟨s₁, s₂, _, rfl⟩; exact norm_bivCharFun_le_one X Y s₁ s₂⟩
  exact ⟨(norm_nonneg _).trans (le_csSup hbdd ⟨R, 0, by simp, rfl⟩),
    csSup_le ⟨‖bivCharFun P X Y R 0‖, R, 0, by simp, rfl⟩
      fun r ⟨s₁, s₂, _, hr⟩ ↦ hr ▸ norm_bivCharFun_le_one X Y s₁ s₂⟩

/-- On a probability space, `HasBivariateCramerCondition P X Y` holds if and only if
`limsup_{R → ∞} sup_{s₁² + s₂² ≥ R²} ‖bivCharFun P X Y s₁ s₂‖ < 1`. -/
theorem hasBivariateCramerCondition_iff_limsup_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    HasBivariateCramerCondition P X Y ↔
      Filter.limsup (bivCharFunTailSup P X Y) Filter.atTop < 1 := by
  have h_cobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop (bivCharFunTailSup P X Y) :=
    ⟨0, fun a ha ↦ by
      obtain ⟨R, hR⟩ := (Filter.eventually_map.mp ha).exists
      exact (bivCharFunTailSup_nonneg_and_le_one X Y R).1.trans hR⟩
  have h_bdd : IsBoundedUnder (· ≤ ·) Filter.atTop (bivCharFunTailSup P X Y) :=
    ⟨1, Filter.eventually_map.mpr
      (Filter.Eventually.of_forall fun R ↦ (bivCharFunTailSup_nonneg_and_le_one X Y R).2)⟩
  constructor
  · rintro ⟨R₀, hR₀, θ, hθ, hbound⟩
    have hev : ∀ᶠ R : ℝ in Filter.atTop, bivCharFunTailSup P X Y R ≤ θ := by
      refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩
      refine csSup_le ⟨‖bivCharFun P X Y R 0‖, R, 0, by simp, rfl⟩ ?_
      rintro r ⟨s₁, s₂, hs, rfl⟩
      exact hbound s₁ s₂ ((sq_le_sq₀ hR₀.le (hR₀.le.trans hR)).mpr hR |>.trans hs)
    exact (Filter.limsup_le_of_le h_cobdd hev).trans_lt hθ
  · intro hlim
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlim h_bdd)
    let R₀ : ℝ := max R₁ 1
    refine ⟨R₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      bivCharFunTailSup P X Y R₀, hR₁ R₀ (le_max_left _ _), fun s₁ s₂ hs ↦ ?_⟩
    exact le_csSup ⟨1, by rintro r ⟨a, b, _, rfl⟩; exact norm_bivCharFun_le_one X Y a b⟩
      ⟨s₁, s₂, hs, rfl⟩

/-! ### 2. Gaussian Non-Vacuity Witness -/

/-- Exact modulus of the bivariate characteristic function of `(X, X ^ 2)` for `X ~ N(0, 1)`:
`‖E[exp(i (s₁ X + s₂ X ^ 2))]‖ = (√(1 + 4 s₂ ^ 2)) ^ (-1/2) * exp(-s₁ ^ 2 / (2 (1 + 4 s₂ ^ 2)))`. -/
theorem norm_bivCharFun_gaussianReal_zero_one_sq (s₁ s₂ : ℝ) :
    ‖bivCharFun (gaussianReal 0 1) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x ^ 2) s₁ s₂‖ =
      (√(1 + 4 * s₂ ^ 2)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-s₁ ^ 2 / (2 * (1 + 4 * s₂ ^ 2))) := by
  let b : ℂ := (1 / 2 : ℂ) - Complex.I * (s₂ : ℂ)
  have hb_re : 0 < b.re := by simp [b]
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb_re
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint_eq : bivCharFun (gaussianReal 0 1) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x ^ 2) s₁ s₂ =
      ((√(2 * Real.pi))⁻¹ : ℂ) * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-(s₁ : ℂ) ^ 2 / (4 * b)) := by
    rw [bivCharFun, integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    have hcongr : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
        Complex.exp (Complex.I * ((s₁ : ℂ) * (x : ℂ) + (s₂ : ℂ) * ((x ^ 2 : ℝ) : ℂ)))) =
        fun x : ℝ ↦ ((√(2 * Real.pi))⁻¹ : ℂ) *
          (Complex.exp (Complex.I * (s₁ : ℂ) * (x : ℂ)) * Complex.exp (-b * (x : ℂ) ^ 2)) := by
      ext x; rw [Complex.real_smul, gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; dsimp only [b]; ring
    rw [hcongr, integral_const_mul, fourierIntegral_gaussian hb_re (s₁ : ℂ), mul_assoc]
  rw [hint_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_of_ne_zero (div_ne_zero hpi_ne hb_ne), norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div]
  norm_num
  have hnormSq_b : Complex.normSq b = (1 + 4 * s₂ ^ 2) / 4 := by
    simp only [b, Complex.normSq_apply, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_self, sub_zero, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
      zero_div, Complex.mul_im, one_mul, zero_sub]; ring
  have hnorm_b : ‖b‖ = √(1 + 4 * s₂ ^ 2) / 2 := by
    rw [Complex.norm_def, hnormSq_b, Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hre_exp : (-(s₁ : ℂ) ^ 2 / (4 * b)).re = -s₁ ^ 2 / (2 * (1 + 4 * s₂ ^ 2)) := by
    have h4b_re : (4 * b).re = 2 := by
      simp only [b, Complex.mul_re, Complex.re_ofNat, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_self, sub_zero, Complex.im_ofNat]; norm_num
    have hnormSq_4b : Complex.normSq (4 * b) = 4 * (1 + 4 * s₂ ^ 2) := by
      rw [map_mul, hnormSq_b]
      have : Complex.normSq (4 : ℂ) = 16 := by norm_num [Complex.normSq_apply]
      rw [this]; ring
    rw [show -(s₁ : ℂ) ^ 2 = ((-s₁ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero, hnormSq_4b, h4b_re]
    have hpos : 1 + 4 * s₂ ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [hre_exp]; congr 1
  have hq_pos : 0 < √(1 + 4 * s₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hnorm_b, div_div_eq_mul_div,
    Real.rpow_neg hq_pos.le, Real.rpow_div_two_eq_sqrt _ hq_pos.le,
    Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  field_simp [hq_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  simp only [Real.rpow_one]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq_pos).ne'

/-- The standard Gaussian law `gaussianReal 0 1` satisfies `HasSqPairCramerCondition`,
establishing non-vacuity on a canonical continuous probability distribution. -/
theorem hasSqPairCramerCondition_gaussianReal_zero_one :
    HasSqPairCramerCondition (gaussianReal 0 1) (fun x : ℝ ↦ x) := by
  let θ : ℝ := max (1 / √2) (Real.exp (-3 / 10))
  have hθ_lt : θ < 1 := by
    refine max_lt ?_ (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨2, by norm_num, θ, hθ_lt, fun s₁ s₂ hs ↦ ?_⟩
  rw [norm_bivCharFun_gaussianReal_zero_one_sq]
  have hq_ge : 1 ≤ √(1 + 4 * s₂ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s₂])
  have hpow_le_one : (√(1 + 4 * s₂ ^ 2)) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq_ge (by norm_num)
  have hexp_le_one : Real.exp (-s₁ ^ 2 / (2 * (1 + 4 * s₂ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg s₁])
      (by positivity))
  rcases le_or_gt 1 (s₂ ^ 2) with hs2 | hs2
  · have hq_ge_two : 2 ≤ √(1 + 4 * s₂ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hpow_le : (√(1 + 4 * s₂ ^ 2)) ^ (-(1 / 2 : ℝ)) ≤ 1 / √2 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity)]
      simp only [Real.rpow_one, ← one_div]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_le_sqrt hq_ge_two)
    exact (mul_le_of_le_one_right (by positivity) hexp_le_one).trans
      (hpow_le.trans (le_max_left _ _))
  · have hs1 : 3 ≤ s₁ ^ 2 := by nlinarith
    have hden : 2 * (1 + 4 * s₂ ^ 2) ≤ 10 := by linarith
    have hexp_le : Real.exp (-s₁ ^ 2 / (2 * (1 + 4 * s₂ ^ 2))) ≤ Real.exp (-3 / 10) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) hpow_le_one).trans
      (hexp_le.trans (le_max_right _ _))

/-! ### 3. Variance Positivity and Affine Standardization Invariance -/

/-- Any square-integrable random variable satisfying `HasSqPairCramerCondition` has strictly
positive variance. -/
theorem variance_pos_of_hasSqPairCramerCondition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (hcramer : HasSqPairCramerCondition P X) :
    0 < Var[X; P] := by
  refine lt_of_le_of_ne (variance_nonneg X P) (fun h0 ↦ ?_)
  let μ : ℝ := P[X]
  have hae : X =ᵐ[P] fun _ ↦ μ := ae_eq_integral_of_variance_eq_zero hX h0.symm
  obtain ⟨R₀, _, θ, hθ, hbound⟩ := hcramer
  let c₀ : ℂ := Complex.exp (Complex.I * ((R₀ : ℂ) * (μ : ℂ)))
  have hconst : bivCharFun P X (fun ω ↦ X ω ^ 2) R₀ 0 = c₀ := by
    rw [bivCharFun, show c₀ = ∫ _ : Ω, c₀ ∂P by simp [integral_const]]
    refine integral_congr_ae (hae.mono fun ω hω ↦ ?_)
    simp only [c₀, hω, Complex.ofReal_zero, zero_mul, add_zero]
  have hnorm : ‖bivCharFun P X (fun ω ↦ X ω ^ 2) R₀ 0‖ = 1 := by
    rw [hconst]; simpa [c₀] using norm_cexp_I_lin R₀ 0 μ 0
  linarith [hbound R₀ 0 (by simp)]

/-- Affine standardization preserves the bivariate Cramér condition: if `X ∈ L²(P)` satisfies
`HasSqPairCramerCondition P X` and `Y ω = (X ω - P[X]) / √Var[X; P]`, then `(Y, Y ^ 2 - 1)`
satisfies `HasBivariateCramerCondition`. -/
theorem hasBivariateCramerCondition_standardize_sqPair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (hcramer : HasSqPairCramerCondition P X) :
    let Y : Ω → ℝ := fun ω ↦ (X ω - P[X]) / √Var[X; P]
    HasBivariateCramerCondition P Y (fun ω ↦ Y ω ^ 2 - 1) := by
  intro Y
  have hvar_pos : 0 < Var[X; P] := variance_pos_of_hasSqPairCramerCondition hX hcramer
  have hσ_ne : √Var[X; P] ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
  obtain ⟨R₀, hR₀, θ, hθ, hbound⟩ := hcramer
  let μ : ℝ := P[X]
  let σ : ℝ := √Var[X; P]
  let C : ℝ := 2 * σ ^ 2 + 8 * μ ^ 2 * σ ^ 2 + σ ^ 4
  have hC_pos : 0 < C := by positivity
  refine ⟨R₀ * √C, mul_pos hR₀ (Real.sqrt_pos.mpr hC_pos), θ, hθ, fun t₁ t₂ ht ↦ ?_⟩
  let s₁ : ℝ := t₁ / σ - 2 * μ * t₂ / σ ^ 2
  let s₂ : ℝ := t₂ / σ ^ 2
  let c : ℝ := -(t₁ * μ / σ) + t₂ * (μ ^ 2 / σ ^ 2 - 1)
  have hlin : ∀ ω : Ω, t₁ * Y ω + t₂ * (Y ω ^ 2 - 1) = s₁ * X ω + s₂ * X ω ^ 2 + c := fun ω ↦ by
    dsimp only [Y, s₁, s₂, c, μ, σ]; field_simp [hσ_ne]; ring
  have hnorm_eq : ‖bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) t₁ t₂‖ =
      ‖bivCharFun P X (fun ω ↦ X ω ^ 2) s₁ s₂‖ := by
    have hmul : bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) t₁ t₂ =
        Complex.exp (((c : ℝ) : ℂ) * Complex.I) * bivCharFun P X (fun ω ↦ X ω ^ 2) s₁ s₂ := by
      rw [bivCharFun, bivCharFun, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [← Complex.exp_add]; congr 1
      have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (hlin ω)
      push_cast at h1 ⊢; linear_combination Complex.I * h1
    rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have ht_le : t₁ ^ 2 + t₂ ^ 2 ≤ C * (s₁ ^ 2 + s₂ ^ 2) := by
    have ht2 : t₂ = σ ^ 2 * s₂ := by dsimp only [s₂]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 hσ_ne)]
    have ht1 : t₁ = σ * s₁ + 2 * μ * σ * s₂ := by
      dsimp only [s₁, s₂]
      rw [mul_sub, mul_div_cancel₀ _ hσ_ne,
        show σ * (2 * μ * t₂ / σ ^ 2) = 2 * μ * σ * (t₂ / σ ^ 2) by ring]; ring
    rw [ht1, ht2]; dsimp only [C]
    have hid : (σ * s₁ + 2 * μ * σ * s₂) ^ 2 + (σ * s₁ - 2 * μ * σ * s₂) ^ 2 =
        2 * σ ^ 2 * s₁ ^ 2 + 8 * μ ^ 2 * σ ^ 2 * s₂ ^ 2 := by ring
    have hexp : (2 * σ ^ 2 + 8 * μ ^ 2 * σ ^ 2 + σ ^ 4) * (s₁ ^ 2 + s₂ ^ 2) =
        2 * σ ^ 2 * s₁ ^ 2 + 8 * μ ^ 2 * σ ^ 2 * s₂ ^ 2 + (σ ^ 2 * s₂) ^ 2 +
          (2 * σ ^ 2 * s₂ ^ 2 + 8 * μ ^ 2 * σ ^ 2 * s₁ ^ 2 + σ ^ 4 * s₁ ^ 2) := by ring
    have hnn : 0 ≤ 2 * σ ^ 2 * s₂ ^ 2 + 8 * μ ^ 2 * σ ^ 2 * s₁ ^ 2 + σ ^ 4 * s₁ ^ 2 := by
      positivity
    linarith [sq_nonneg (σ * s₁ - 2 * μ * σ * s₂)]
  have hs_ge : R₀ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 := by
    have hsq : (R₀ * √C) ^ 2 = C * R₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC_pos.le]; ring
    nlinarith
  exact hnorm_eq.trans_le (hbound s₁ s₂ hs_ge)

/-! ### 4. Covariance Non-Degeneracy and Combined Characteristic Modulus Decay -/

/-- Under `HasBivariateCramerCondition P Y Z` on a probability space, `‖bivCharFun P Y Z s₁ s₂‖ = 1`
forces `(s₁, s₂) = (0, 0)`. -/
theorem eq_zero_of_norm_bivCharFun_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hcramer : HasBivariateCramerCondition P Y Z) {s₁ s₂ : ℝ}
    (h1 : ‖bivCharFun P Y Z s₁ s₂‖ = 1) :
    s₁ = 0 ∧ s₂ = 0 := by
  by_contra hne
  have hs_pos : 0 < s₁ ^ 2 + s₂ ^ 2 := by
    by_contra hle
    exact hne ⟨sq_eq_zero_iff.mp (by nlinarith [not_lt.mp hle, sq_nonneg s₁, sq_nonneg s₂]),
      sq_eq_zero_iff.mp (by nlinarith [not_lt.mp hle, sq_nonneg s₁, sq_nonneg s₂])⟩
  let z : ℂ := bivCharFun P Y Z s₁ s₂
  let f : Ω → ℂ := fun ω ↦
    Complex.exp (Complex.I * ((s₁ : ℂ) * (Y ω : ℂ) + (s₂ : ℂ) * (Z ω : ℂ)))
  have hf_int : Integrable f P := by
    by_contra hnot; have : z = 0 := integral_undef hnot; simp [z, this] at h1
  have hnorm_zf : ∀ ω : Ω, ‖star z * f ω‖ = 1 := fun ω ↦ by
    rw [norm_mul, norm_star, h1, one_mul]; exact norm_cexp_I_lin s₁ s₂ (Y ω) (Z ω)
  have hre_int : ∫ ω, (1 - (star z * f ω).re) ∂P = 0 := by
    have h2_int : Integrable (fun ω : Ω ↦ (star z * f ω).re) P := (hf_int.const_mul (star z)).re
    rw [integral_sub (integrable_const 1) h2_int, integral_const, probReal_univ, one_smul]
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm (hf_int.const_mul (star z)), integral_const_mul,
      Complex.reCLM_apply]
    change 1 - (star z * z).re = 0
    rw [RCLike.star_def, Complex.conj_mul', h1, Complex.ofReal_one, one_pow, Complex.one_re,
      sub_self]
  have hae_re : ∀ᵐ ω ∂P, (star z * f ω).re = 1 := by
    have hae_sub := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ by
      change 0 ≤ 1 - (star z * f ω).re
      linarith [Complex.re_le_norm (star z * f ω), hnorm_zf ω])
      ((integrable_const 1).sub (hf_int.const_mul (star z)).re)).mp hre_int
    exact hae_sub.mono fun ω hω ↦ (sub_eq_zero.mp hω).symm
  have hae_f : ∀ᵐ ω ∂P, f ω = z := by
    filter_upwards [hae_re] with ω hω
    have hw_eq : star z * f ω = 1 := by
      apply Complex.ext hω
      have hsq : (star z * f ω).re ^ 2 + (star z * f ω).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_zf ω, one_pow]
      rw [hω, one_pow] at hsq; simp only [Complex.one_im]; nlinarith
    calc f ω = (z * star z) * f ω := by
          rw [RCLike.star_def, Complex.mul_conj', h1, Complex.ofReal_one, one_pow, one_mul]
      _ = z * (star z * f ω) := by ring
      _ = z := by rw [hw_eq, mul_one]
  obtain ⟨R₀, hR₀, θ, hθ, hbound⟩ := hcramer
  obtain ⟨k, hk⟩ := exists_nat_gt (R₀ / √(s₁ ^ 2 + s₂ ^ 2))
  have hk_sq : R₀ ^ 2 ≤ ((k : ℝ) * s₁) ^ 2 + ((k : ℝ) * s₂) ^ 2 := by
    have hk' : R₀ ≤ (k : ℝ) * √(s₁ ^ 2 + s₂ ^ 2) :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr hs_pos)).mp hk |>.le
    calc R₀ ^ 2 ≤ ((k : ℝ) * √(s₁ ^ 2 + s₂ ^ 2)) ^ 2 :=
          sq_le_sq₀ hR₀.le (by positivity) |>.mpr hk'
      _ = ((k : ℝ) * s₁) ^ 2 + ((k : ℝ) * s₂) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
  have hpow_eq : bivCharFun P Y Z ((k : ℝ) * s₁) ((k : ℝ) * s₂) = z ^ k := by
    rw [bivCharFun, show z ^ k = ∫ _ : Ω, z ^ k ∂P by simp [integral_const]]
    refine integral_congr_ae (hae_f.mono fun ω hω ↦ ?_)
    dsimp only; rw [← hω]; dsimp only [f]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hnorm_k : ‖bivCharFun P Y Z ((k : ℝ) * s₁) ((k : ℝ) * s₂)‖ = 1 := by
    rw [hpow_eq, norm_pow, h1, one_pow]
  linarith [hbound ((k : ℝ) * s₁) ((k : ℝ) * s₂) hk_sq]

/-- Strict sub-unit modulus away from `(0, 0)` under `HasBivariateCramerCondition`. -/
theorem norm_bivCharFun_lt_one_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hcramer : HasBivariateCramerCondition P Y Z) {s₁ s₂ : ℝ} (hne : (s₁, s₂) ≠ (0, 0)) :
    ‖bivCharFun P Y Z s₁ s₂‖ < 1 := by
  refine lt_of_le_of_ne (norm_bivCharFun_le_one Y Z s₁ s₂) fun h1 ↦ hne ?_
  obtain ⟨h01, h02⟩ := eq_zero_of_norm_bivCharFun_eq_one hcramer h1
  exact Prod.ext h01 h02

private lemma memLp_sq_of_memLp_mul_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {p : ℝ≥0∞} (hY : MemLp Y (p * 2) P) :
    MemLp (fun ω ↦ Y ω ^ 2) p P := by
  have h := hY.norm_rpow_div 2
  rw [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at h
  exact (memLp_norm_iff (hY.aestronglyMeasurable.pow 2)).mp
    (h.ae_eq (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]))

/-- Non-degeneracy of the covariance form of `(Y, Y ^ 2 - 1)` for a unit-second-moment variable `Y`
satisfying `HasBivariateCramerCondition P Y (fun ω ↦ Y ω ^ 2 - 1)`: for every `(s₁, s₂) ≠ (0, 0)`,
`0 < ∫ ω, (s₁ * Y ω + s₂ * (Y ω ^ 2 - 1)) ^ 2 ∂P`. -/
theorem cov_sqPair_quadratic_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY4 : MemLp Y 4 P) (hvar : ∫ ω, Y ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P Y (fun ω ↦ Y ω ^ 2 - 1))
    {s₁ s₂ : ℝ} (hne : (s₁, s₂) ≠ (0, 0)) :
    0 < ∫ ω, (s₁ * Y ω + s₂ * (Y ω ^ 2 - 1)) ^ 2 ∂P := by
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hZ2 : MemLp (fun ω ↦ Y ω ^ 2 - 1) 2 P :=
    (memLp_sq_of_memLp_mul_two (p := 2)
      (by rwa [show (2 : ℝ≥0∞) * 2 = 4 by norm_num])).sub (memLp_const 1)
  have hlin2 : MemLp (fun ω ↦ s₁ * Y ω + s₂ * (Y ω ^ 2 - 1)) 2 P :=
    (hY2.const_mul s₁).add (hZ2.const_mul s₂)
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have hae_lin : ∀ᵐ ω ∂P, s₁ * Y ω + s₂ * (Y ω ^ 2 - 1) = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hlin2.integrable_sq).mp h0.symm).mono fun _ hω ↦ sq_eq_zero_iff.mp hω
  by_cases hs2 : s₂ = 0
  · subst hs2
    have hs1 : s₁ ≠ 0 := fun h ↦ hne (Prod.ext h rfl)
    have hae_Y : ∀ᵐ ω ∂P, Y ω = 0 := hae_lin.mono fun _ hω ↦ by simpa [hs1] using hω
    have hvar0 : ∫ ω, Y ω ^ 2 ∂P = 0 := by
      rw [integral_congr_ae (hae_Y.mono fun ω hω ↦ show Y ω ^ 2 = 0 by simp [hω]), integral_zero]
    linarith
  · let γ : ℝ := -s₁ / s₂
    have hae_quad : ∀ᵐ ω ∂P, Y ω ^ 2 - γ * Y ω - 1 = 0 := hae_lin.mono fun ω hω ↦ by
      have hdiv : (s₁ * Y ω + s₂ * (Y ω ^ 2 - 1)) / s₂ = 0 := by rw [hω, zero_div]
      dsimp only [γ]; field_simp [hs2] at hdiv ⊢; linarith
    let Δ : ℝ := √(γ ^ 2 + 4)
    let r₁ : ℝ := (γ + Δ) / 2
    let r₂ : ℝ := (γ - Δ) / 2
    have hΔ_sq : Δ ^ 2 = γ ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hr_factor : ∀ y : ℝ, y ^ 2 - γ * y - 1 = (y - r₁) * (y - r₂) := fun y ↦ by
      dsimp only [r₁, r₂]
      linarith [show (y - (γ + Δ) / 2) * (y - (γ - Δ) / 2) =
        y ^ 2 - γ * y + (γ ^ 2 - Δ ^ 2) / 4 by ring]
    let w₁ : ℝ := -((r₂ ^ 2 - 1) - (r₁ ^ 2 - 1))
    let w₂ : ℝ := r₂ - r₁
    have hw_ne : w₁ ^ 2 + w₂ ^ 2 ≠ 0 := by
      have hdiff : r₂ - r₁ = -Δ := by dsimp only [r₁, r₂]; ring
      have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
      have hw2_ne : w₂ ≠ 0 := by dsimp only [w₂]; linarith
      positivity
    obtain ⟨R₀, hR₀, θ, hθ, hbound⟩ := hcramer
    let t : ℝ := R₀ / √(w₁ ^ 2 + w₂ ^ 2)
    have ht_sq : R₀ ^ 2 ≤ (t * w₁) ^ 2 + (t * w₂) ^ 2 := by
      have hw_pos : 0 < √(w₁ ^ 2 + w₂ ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hw_ne.symm)
      calc R₀ ^ 2 = (t * √(w₁ ^ 2 + w₂ ^ 2)) ^ 2 := by rw [div_mul_cancel₀ _ hw_pos.ne']
        _ ≤ (t * w₁) ^ 2 + (t * w₂) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            linarith [show t ^ 2 * (w₁ ^ 2 + w₂ ^ 2) = (t * w₁) ^ 2 + (t * w₂) ^ 2 by ring]
    have horth : (t * w₁) * r₁ + (t * w₂) * (r₁ ^ 2 - 1) =
        (t * w₁) * r₂ + (t * w₂) * (r₂ ^ 2 - 1) := by dsimp only [w₁, w₂]; ring
    let c₀ : ℝ := (t * w₁) * r₁ + (t * w₂) * (r₁ ^ 2 - 1)
    let z₀ : ℂ := Complex.exp (((c₀ : ℝ) : ℂ) * Complex.I)
    have hconst : bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) (t * w₁) (t * w₂) = z₀ := by
      rw [bivCharFun, show z₀ = ∫ _ : Ω, z₀ ∂P by simp [integral_const]]
      refine integral_congr_ae (hae_quad.mono fun ω hω ↦ ?_)
      dsimp only [z₀, c₀]; rw [hr_factor, mul_eq_zero] at hω
      rcases hω with h1 | h2
      · rw [sub_eq_zero.mp h1]; congr 1; push_cast; ring
      · rw [sub_eq_zero.mp h2]
        have hcast : ((t * w₁ * r₂ + t * w₂ * (r₂ ^ 2 - 1) : ℝ) : ℂ) =
            ((t * w₁ : ℝ) : ℂ) * (r₂ : ℂ) + ((t * w₂ : ℝ) : ℂ) * ((r₂ ^ 2 - 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [← horth] at hcast; congr 1; rw [← hcast]; ring
    have hnorm : ‖bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) (t * w₁) (t * w₂)‖ = 1 := by
      rw [hconst]; exact Complex.norm_exp_ofReal_mul_I c₀
    linarith [hbound (t * w₁) (t * w₂) ht_sq]

/-- Uniform positive-definite quadratic lower bound for `(Y, Y ^ 2 - 1)` under
`HasBivariateCramerCondition`: there exists `λ_min > 0` such that for all `s₁, s₂ : ℝ`,
`λ_min * (s₁ ^ 2 + s₂ ^ 2) ≤ ∫ ω, (s₁ * Y ω + s₂ * (Y ω ^ 2 - 1)) ^ 2 ∂P`. -/
theorem exists_cov_sqPair_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY4 : MemLp Y 4 P) (hvar : ∫ ω, Y ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P Y (fun ω ↦ Y ω ^ 2 - 1)) :
    ∃ lam > 0, ∀ s₁ s₂ : ℝ,
      lam * (s₁ ^ 2 + s₂ ^ 2) ≤ ∫ ω, (s₁ * Y ω + s₂ * (Y ω ^ 2 - 1)) ^ 2 ∂P := by
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hZ2 : MemLp (fun ω ↦ Y ω ^ 2 - 1) 2 P :=
    (memLp_sq_of_memLp_mul_two (p := 2)
      (by rwa [show (2 : ℝ≥0∞) * 2 = 4 by norm_num])).sub (memLp_const 1)
  let Z : Ω → ℝ := fun ω ↦ Y ω ^ 2 - 1
  let γ : ℝ := ∫ ω, Y ω * Z ω ∂P
  let D : ℝ := ∫ ω, (Z ω - γ * Y ω) ^ 2 ∂P
  have hYZ_int : Integrable (fun ω ↦ Y ω * Z ω) P := hY2.integrable_mul hZ2
  have hdecomp : ∀ s₁ s₂ : ℝ,
      ∫ ω, (s₁ * Y ω + s₂ * Z ω) ^ 2 ∂P = (s₁ + γ * s₂) ^ 2 + D * s₂ ^ 2 := fun s₁ s₂ ↦ by
    let f1 : Ω → ℝ := fun ω ↦ (s₁ + γ * s₂) ^ 2 * Y ω ^ 2
    let f2 : Ω → ℝ := fun ω ↦ 2 * (s₁ + γ * s₂) * s₂ * (Y ω * Z ω - γ * Y ω ^ 2)
    let f3 : Ω → ℝ := fun ω ↦ s₂ ^ 2 * (Z ω - γ * Y ω) ^ 2
    have hpt : (fun ω ↦ (s₁ * Y ω + s₂ * Z ω) ^ 2) = fun ω ↦ (f1 + f2) ω + f3 ω := by
      ext ω; simp only [Pi.add_apply, f1, f2, f3]; ring
    have hcross : ∫ ω, (Y ω * Z ω - γ * Y ω ^ 2) ∂P = 0 := by
      rw [integral_sub hYZ_int (hY2.integrable_sq.const_mul γ), integral_const_mul, hvar]
      dsimp only [γ]; ring
    have hi1 : Integrable f1 P := hY2.integrable_sq.const_mul _
    have hi2 : Integrable f2 P := (hYZ_int.sub (hY2.integrable_sq.const_mul γ)).const_mul _
    have hi3 : Integrable f3 P := (hZ2.sub (hY2.const_mul γ)).integrable_sq.const_mul _
    rw [hpt, integral_add (hi1.add hi2) hi3]; simp_rw [Pi.add_apply]; rw [integral_add hi1 hi2]
    dsimp only [f1, f2, f3, D]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hvar, hcross]; ring
  have hD_pos : 0 < D := by
    have hpos := cov_sqPair_quadratic_pos hY4 hvar hcramer (s₁ := -γ) (s₂ := 1) (by simp)
    have hdecomp1 := hdecomp (-γ) 1; dsimp only [Z] at hdecomp1; linarith
  let lam : ℝ := min 1 D / (2 * (1 + γ ^ 2))
  have hlam_pos : 0 < lam := by positivity
  refine ⟨lam, hlam_pos, fun s₁ s₂ ↦ ?_⟩
  rw [hdecomp]
  have hs1_le : s₁ ^ 2 ≤ 2 * (s₁ + γ * s₂) ^ 2 + 2 * γ ^ 2 * s₂ ^ 2 := by
    nlinarith [sq_nonneg (s₁ + 2 * γ * s₂)]
  have h1 : 2 * lam ≤ 1 := by
    dsimp only [lam]; rw [← mul_div_assoc, div_le_one (by positivity)]
    nlinarith [min_le_left (1 : ℝ) D, sq_nonneg γ]
  have h2 : lam * (2 * γ ^ 2 + 1) ≤ D := by
    dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [min_le_right (1 : ℝ) D, sq_nonneg γ]
  have ha : (2 * lam) * (s₁ + γ * s₂) ^ 2 ≤ (s₁ + γ * s₂) ^ 2 := by
    nlinarith [sq_nonneg (s₁ + γ * s₂)]
  have hb : (lam * (2 * γ ^ 2 + 1)) * s₂ ^ 2 ≤ D * s₂ ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg s₂)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hs1_le (s₂ ^ 2)) hlam_pos.le
  linarith [show lam * (2 * (s₁ + γ * s₂) ^ 2 + 2 * γ ^ 2 * s₂ ^ 2 + s₂ ^ 2) =
    (2 * lam) * (s₁ + γ * s₂) ^ 2 + (lam * (2 * γ ^ 2 + 1)) * s₂ ^ 2 by ring]

private lemma abs_linear_comb_cube_le {u₁ u₂ y z : ℝ} (hu : u₁ ^ 2 + u₂ ^ 2 = 1) :
    |u₁ * y + u₂ * z| ^ 3 ≤ 4 * (|y| ^ 3 + |z| ^ 3) := by
  have hu1 : |u₁| ≤ 1 :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [hu, sq_nonneg u₂]) zero_le_one)
  have hu2 : |u₂| ≤ 1 :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [hu, sq_nonneg u₁]) zero_le_one)
  have htri : |u₁ * y + u₂ * z| ≤ |y| + |z| :=
    (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu1)
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu2))
  exact (pow_le_pow_left₀ (abs_nonneg _) htri 3).trans
    (by linarith [mul_nonneg (by positivity : 0 ≤ 3 * (|y| + |z|)) (sq_nonneg (|y| - |z|))])

/-- Combined local Gaussian-type decay and global uniform sub-unit bound for the bivariate
characteristic function of `(Y, Y ^ 2 - 1)` under `HasBivariateCramerCondition` and `L⁶(P)`
integrability. -/
theorem bivariate_cramer_charFun_decay {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY6 : MemLp Y 6 P) (hmean : ∫ ω, Y ω ∂P = 0) (hvar : ∫ ω, Y ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P Y (fun ω ↦ Y ω ^ 2 - 1)) :
    ∃ δ > 0, ∃ c₀ > 0, ∃ ρ < 1, 0 ≤ ρ ∧
      ∀ s₁ s₂ : ℝ,
        (s₁ ^ 2 + s₂ ^ 2 < δ ^ 2 →
          ‖bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) s₁ s₂‖ ≤ Real.exp (-c₀ * (s₁ ^ 2 + s₂ ^ 2))) ∧
        (δ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 →
          ‖bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) s₁ s₂‖ ≤ ρ) := by
  have hY4 : MemLp Y 4 P := hY6.mono_exponent (by norm_num)
  have hY3 : MemLp Y 3 P := hY6.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY6.mono_exponent (by norm_num)
  let Z : Ω → ℝ := fun ω ↦ Y ω ^ 2 - 1
  have hZ3 : MemLp Z 3 P :=
    (memLp_sq_of_memLp_mul_two (p := 3)
      (by rwa [show (3 : ℝ≥0∞) * 2 = 6 by norm_num])).sub (memLp_const 1)
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    rw [integral_sub hY2.integrable_sq (integrable_const 1), hvar, integral_const, probReal_univ,
      one_smul, sub_self]
  have hY_abs3 : Integrable (fun ω ↦ |Y ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using
      (hY3.norm_rpow (by norm_num) ENNReal.ofNat_ne_top).integrable le_rfl
  have hZ_abs3 : Integrable (fun ω ↦ |Z ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using
      (hZ3.norm_rpow (by norm_num) ENNReal.ofNat_ne_top).integrable le_rfl
  obtain ⟨lam, hlam, hcov⟩ := exists_cov_sqPair_lower_bound hY4 hvar hcramer
  let M₃ : ℝ := 4 * ((∫ ω, |Y ω| ^ 3 ∂P) + ∫ ω, |Z ω| ^ 3 ∂P)
  have hM₃_nn : 0 ≤ M₃ := by
    have h1 : 0 ≤ ∫ ω, |Y ω| ^ 3 ∂P := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    have h2 : 0 ≤ ∫ ω, |Z ω| ^ 3 ∂P := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    dsimp only [M₃]; positivity
  let δ : ℝ := min 1 (3 * lam / (8 * (M₃ + 1)))
  let c₀ : ℝ := lam / 4
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hc₀_pos : 0 < c₀ := by positivity
  have hlocal : ∀ s₁ s₂ : ℝ, s₁ ^ 2 + s₂ ^ 2 < δ ^ 2 →
      ‖bivCharFun P Y Z s₁ s₂‖ ≤ Real.exp (-c₀ * (s₁ ^ 2 + s₂ ^ 2)) := by
    intro s₁ s₂ hs
    by_cases h0 : s₁ = 0 ∧ s₂ = 0
    · obtain ⟨rfl, rfl⟩ := h0; simp
    · have hr_sq_pos : 0 < s₁ ^ 2 + s₂ ^ 2 := by
        by_contra hle
        exact h0 ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg s₁, sq_nonneg s₂]),
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg s₁, sq_nonneg s₂])⟩
      let r : ℝ := √(s₁ ^ 2 + s₂ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
      have hr_lt : r < δ := by
        have h1 : r ^ 2 < δ ^ 2 := by rwa [Real.sq_sqrt hr_sq_pos.le]
        by_contra hge
        exact not_le_of_gt h1
          ((sq_le_sq₀ hδ_pos.le (hδ_pos.le.trans (not_lt.mp hge))).mpr (not_lt.mp hge))
      let u₁ : ℝ := s₁ / r
      let u₂ : ℝ := s₂ / r
      have hu_unit : u₁ ^ 2 + u₂ ^ 2 = 1 := by
        dsimp only [u₁, u₂]
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr_pos.ne')]
        exact (Real.sq_sqrt hr_sq_pos.le).symm
      let W : Ω → ℝ := fun ω ↦ u₁ * Y ω + u₂ * Z ω
      have hW_aem : AEMeasurable W P :=
        (hY6.aemeasurable.const_mul u₁).add (hZ3.aemeasurable.const_mul u₂)
      let μW : Measure ℝ := P.map W
      have hμW_prob : IsProbabilityMeasure μW :=
        (Measure.isProbabilityMeasure_map_iff hW_aem).mpr inferInstance
      have hW_abs3 : Integrable (fun ω ↦ |W ω| ^ 3) P := by
        refine ((hY_abs3.add hZ_abs3).const_mul 4).mono'
          ((continuous_abs.pow 3).measurable.comp_aemeasurable hW_aem).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        dsimp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs, W]
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact abs_linear_comb_cube_le (y := Y ω) (z := Z ω) hu_unit
      have hμW_abs3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μW :=
        (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
          hW_aem).mpr hW_abs3
      have hμW_mean : ∫ x : ℝ, x ∂μW = 0 := by
        rw [integral_map hW_aem (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable]
        dsimp only [W]
        rw [integral_add ((hY3.integrable (by norm_num)).const_mul u₁)
          ((hZ3.integrable (by norm_num)).const_mul u₂),
          integral_const_mul, integral_const_mul, hmean, hZ_mean]; ring
      have hμW_sq : lam ≤ ∫ x : ℝ, x ^ 2 ∂μW := by
        rw [integral_map hW_aem (f := fun x : ℝ ↦ x ^ 2)
          (measurable_id.pow_const 2).aestronglyMeasurable]
        simpa [W, Z, hu_unit] using hcov u₁ u₂
      have hμW_cube : ∫ x : ℝ, |x| ^ 3 ∂μW ≤ M₃ := by
        rw [integral_map hW_aem (f := fun x : ℝ ↦ |x| ^ 3)
          (continuous_abs.pow 3).measurable.aestronglyMeasurable]
        refine (integral_mono hW_abs3 ((hY_abs3.add hZ_abs3).const_mul 4) fun ω ↦
          abs_linear_comb_cube_le (y := Y ω) (z := Z ω) hu_unit).trans_eq ?_
        rw [integral_const_mul]; congr 1; exact integral_add hY_abs3 hZ_abs3
      have hbridge : bivCharFun P Y Z s₁ s₂ = charFun μW r := by
        have h1 : s₁ = r * u₁ := by dsimp only [u₁]; rw [mul_div_cancel₀ _ hr_pos.ne']
        have h2 : s₂ = r * u₂ := by dsimp only [u₂]; rw [mul_div_cancel₀ _ hr_pos.ne']
        conv_lhs => rw [h1, h2]
        exact bivCharFun_mul_eq_charFun hY6.aemeasurable hZ3.aemeasurable u₁ u₂ r
      rw [hbridge]
      refine (norm_charFun_le_exp_of_integral_eq_zero hμW_abs3 hμW_mean r).trans
        (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hr_pos]
      have hr_bound : (2 / 3 : ℝ) * r * M₃ ≤ lam / 4 := by
        have h2 : r * (8 * (M₃ + 1)) ≤ 3 * lam :=
          (le_div_iff₀ (by positivity)).mp (hr_lt.le.trans (min_le_right _ _))
        have h1 : (2 / 3 : ℝ) * r * (M₃ + 1) ≤ lam / 4 :=
          (le_div_iff₀ (by norm_num)).mpr (by linarith)
        nlinarith
      have hterm1 : -((r ^ 2 * ∫ x : ℝ, x ^ 2 ∂μW) / 2) ≤ -(lam / 2) * r ^ 2 := by
        nlinarith [sq_nonneg r]
      have hterm2 : (2 / 3 : ℝ) * r ^ 3 * (∫ x : ℝ, |x| ^ 3 ∂μW) ≤ (2 / 3 : ℝ) * r ^ 3 * M₃ :=
        mul_le_mul_of_nonneg_left hμW_cube (by positivity)
      have hterm3 : (2 / 3 : ℝ) * r ^ 3 * M₃ ≤ (lam / 4) * r ^ 2 :=
        (show (2 / 3 : ℝ) * r ^ 3 * M₃ = ((2 / 3 : ℝ) * r * M₃) * r ^ 2 by ring).trans_le
          (mul_le_mul_of_nonneg_right hr_bound (sq_nonneg r))
      have hterm4 : -(lam / 4) * r ^ 2 = -(lam / 4) * (s₁ ^ 2 + s₂ ^ 2) := by
        rw [Real.sq_sqrt hr_sq_pos.le]
      dsimp only [c₀]; linarith
  rcases id hcramer with ⟨R₀, hR₀, θ, hθ, hbound⟩
  let R : ℝ := max δ R₀
  have hR_nn : 0 ≤ R := hδ_pos.le.trans (le_max_left _ _)
  let K : Set (ℝ × ℝ) := { p : ℝ × ℝ | δ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 }
  have hK_closed : IsClosed K :=
    (isClosed_le (f := fun _ : ℝ × ℝ ↦ δ ^ 2) (g := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      continuous_const (by fun_prop)).inter
      (isClosed_le (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (g := fun _ : ℝ × ℝ ↦ R ^ 2)
        (by fun_prop) continuous_const)
  have hK_bdd : Bornology.IsBounded K :=
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).isBounded.subset
      fun p hp ↦ ⟨abs_le_of_sq_le_sq' (by nlinarith [hp.2, sq_nonneg p.2]) hR_nn,
        abs_le_of_sq_le_sq' (by nlinarith [hp.2, sq_nonneg p.1]) hR_nn⟩
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨(δ, 0), ⟨by simp, by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact (sq_le_sq₀ hδ_pos.le hR_nn).mpr (le_max_left _ _)⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖bivCharFun P Y Z p.1 p.2‖) := by
    refine Continuous.norm (continuous_of_dominated
      (F := fun (p : ℝ × ℝ) (ω : Ω) ↦
        Complex.exp (Complex.I * ((p.1 : ℂ) * (Y ω : ℂ) + (p.2 : ℂ) * (Z ω : ℂ))))
      (bound := fun _ ↦ (1 : ℝ)) ?_
      (fun p ↦ ae_of_all _ fun ω ↦ (norm_cexp_I_lin p.1 p.2 (Y ω) (Z ω)).le)
      (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop))
    intro p
    have hm := (hY6.aemeasurable.const_mul p.1).add (hZ3.aemeasurable.const_mul p.2)
    simp_rw [show ∀ ω, Complex.I * ((p.1 : ℂ) * (Y ω : ℂ) + (p.2 : ℂ) * (Z ω : ℂ)) =
      Complex.I * ((p.1 * Y ω + p.2 * Z ω : ℝ) : ℂ) by intro ω; push_cast; ring]
    exact (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable).comp_aemeasurable
      hm).aestronglyMeasurable
  obtain ⟨p₀, hp₀K, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont.continuousOn
  have hp₀_ne : p₀ ≠ (0, 0) := fun h0 ↦
    not_lt_of_ge (by simpa [K, h0] using hp₀K.1) (sq_pos_of_pos hδ_pos)
  let ρ : ℝ := max θ ‖bivCharFun P Y Z p₀.1 p₀.2‖
  have hρ_lt : ρ < 1 := max_lt hθ (norm_bivCharFun_lt_one_of_ne_zero hcramer hp₀_ne)
  have hρ_nn : 0 ≤ ρ := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨δ, hδ_pos, c₀, hc₀_pos, ρ, hρ_lt, hρ_nn, fun s₁ s₂ ↦ ⟨hlocal s₁ s₂, fun hs ↦ ?_⟩⟩
  rcases le_or_gt (R ^ 2) (s₁ ^ 2 + s₂ ^ 2) with hlarge | hmid
  · have hR₀_le : R₀ ^ 2 ≤ s₁ ^ 2 + s₂ ^ 2 :=
      ((sq_le_sq₀ hR₀.le (hR₀.le.trans (le_max_right _ _))).mpr (le_max_right _ _)).trans hlarge
    exact (hbound s₁ s₂ hR₀_le).trans (le_max_left _ _)
  · exact (hp₀_max (a := (s₁, s₂)) ⟨hs, hmid.le⟩).trans (le_max_right _ _)

/-- Single-expression maximum decay bound
`‖bivCharFun P Y (Y ^ 2 - 1) s₁ s₂‖ ≤ max (exp (-c₀ s₁ ^ 2)) ρ`
valid uniformly for all `(s₁, s₂) ∈ ℝ × ℝ`. -/
theorem bivariate_cramer_charFun_max_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY6 : MemLp Y 6 P) (hmean : ∫ ω, Y ω ∂P = 0) (hvar : ∫ ω, Y ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P Y (fun ω ↦ Y ω ^ 2 - 1)) :
    ∃ c₀ > 0, ∃ ρ < 1, 0 ≤ ρ ∧ ∀ s₁ s₂ : ℝ,
      ‖bivCharFun P Y (fun ω ↦ Y ω ^ 2 - 1) s₁ s₂‖ ≤ max (Real.exp (-c₀ * s₁ ^ 2)) ρ := by
  obtain ⟨δ, _, c₀, hc₀, ρ, hρ_lt, hρ_nn, hdecay⟩ :=
    bivariate_cramer_charFun_decay hY6 hmean hvar hcramer
  refine ⟨c₀, hc₀, ρ, hρ_lt, hρ_nn, fun s₁ s₂ ↦ ?_⟩
  rcases lt_or_ge (s₁ ^ 2 + s₂ ^ 2) (δ ^ 2) with hlt | hge
  · exact ((hdecay s₁ s₂).1 hlt).trans
      ((Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s₂])).trans (le_max_left _ _))
  · exact ((hdecay s₁ s₂).2 hge).trans (le_max_right _ _)

/-! ### 5. One-Dimensional $C_c^2$ Fourier Inversion and $L^1$ Bounds -/

/-- Scaled Fourier weight `w(u) = (2π)⁻¹ (𝓕 g)(u / (2π))` for `g(v) = ∫ u, w(u) e^{i u v}`. -/
noncomputable def fourierWeight (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * 𝓕 g (u / (2 * Real.pi))

/-- Definitional unfolding of `ProbabilityTheory.fourierWeight`. -/
theorem fourierWeight_def (g : ℝ → ℂ) (u : ℝ) :
    fourierWeight g u = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * 𝓕 g (u / (2 * Real.pi)) := rfl

private lemma hasCompactSupport_iteratedDeriv {g : ℝ → ℂ} (hsupp : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) :=
  HasCompactSupport.intro hsupp fun _ hx ↦ by
    simpa using (Set.EqOn.iteratedDeriv_of_isOpen (g := (0 : ℝ → ℂ))
      (fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy) (isClosed_tsupport g).isOpen_compl k) hx

private lemma integrable_iteratedDeriv_of_compact_support_contDiff_two {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) {k : ℕ} (hk : k ≤ 2) :
    Integrable (iteratedDeriv k g) :=
  (hg.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv hsupp k)

private lemma norm_fourier_le_mul_inv_one_add_sq {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) (u : ℝ) :
    ‖𝓕 g u‖ ≤ ((∫ x : ℝ, ‖g x‖) +
      (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 g x‖) * (1 + u ^ 2)⁻¹ := by
  have hint : ∀ k ≤ 2, Integrable (iteratedDeriv k g) := fun _ hk ↦
    integrable_iteratedDeriv_of_compact_support_contDiff_two hg hsupp hk
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le hg hint u

/-- The Fourier transform `𝓕 g` of a `C²` compactly supported function `g : ℝ → ℂ` is
integrable on `ℝ`. -/
theorem integrable_fourier_of_compact_support_contDiff_two {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) : Integrable (𝓕 g) := by
  have hint0 : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsupp
  have hcont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint0
  exact (integrable_inv_one_add_sq.const_mul
    ((∫ x : ℝ, ‖g x‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 g x‖)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ norm_fourier_le_mul_inv_one_add_sq hg hsupp u)

/-- One-dimensional Fourier inversion `𝓕⁻ (𝓕 g) v = g v` for every `v : ℝ` when `g : ℝ → ℂ`
is `C²` with compact support. -/
theorem fourierInv_fourier_of_compact_support_contDiff_two {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) (v : ℝ) : 𝓕⁻ (𝓕 g) v = g v :=
  congrFun (hg.continuous.fourierInv_fourier_eq
    (hg.continuous.integrable_of_hasCompactSupport hsupp)
    (integrable_fourier_of_compact_support_contDiff_two hg hsupp)) v

/-- Explicit $L^1$ bound on `𝓕 g` for a `C²` compactly supported function `g : ℝ → ℂ`:
`∫ u, ‖𝓕 g u‖ ≤ π * ∫ x, ‖g x‖ + (4π)⁻¹ * ∫ x, ‖iteratedDeriv 2 g x‖`. -/
theorem integral_norm_fourier_le_of_compact_support_contDiff_two {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    ∫ u : ℝ, ‖𝓕 g u‖ ≤
      Real.pi * (∫ x : ℝ, ‖g x‖) + (1 / (4 * Real.pi)) * (∫ x : ℝ, ‖iteratedDeriv 2 g x‖) := by
  let M : ℝ := (∫ x : ℝ, ‖g x‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 g x‖
  refine (integral_mono (integrable_fourier_of_compact_support_contDiff_two hg hsupp).norm
    (integrable_inv_one_add_sq.const_mul M)
    (norm_fourier_le_mul_inv_one_add_sq hg hsupp)).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]; dsimp only [M]
  field_simp [Real.pi_ne_zero]

/-- Fourier representation `g v = ∫ u, fourierWeight g u * exp (i u v)` with integrable weight
`fourierWeight g` and explicit $L^1$ norm bound for any `C²` compactly supported `g : ℝ → ℂ`. -/
theorem eq_integral_fourierWeight_cexp {g : ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    Integrable (fourierWeight g) ∧
      (∫ u : ℝ, ‖fourierWeight g u‖) ≤
        Real.pi * (∫ x : ℝ, ‖g x‖) + (1 / (4 * Real.pi)) * (∫ x : ℝ, ‖iteratedDeriv 2 g x‖) ∧
      ∀ v : ℝ, g v = ∫ u : ℝ, fourierWeight g u * Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) := by
  have h𝓕g := integrable_fourier_of_compact_support_contDiff_two hg hsupp
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
  have h2pi_c_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hw_int : Integrable (fourierWeight g) := by
    have hcomp : Integrable (fun u : ℝ ↦ 𝓕 g (u / (2 * Real.pi))) := by
      simpa [div_eq_inv_mul] using h𝓕g.comp_mul_left' (inv_ne_zero h2pi_ne)
    exact hcomp.const_mul ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  have hnorm_eq : ∫ u : ℝ, ‖fourierWeight g u‖ = ∫ u : ℝ, ‖𝓕 g u‖ := by
    have hpt : (fun u : ℝ ↦ ‖fourierWeight g u‖) =
        fun u : ℝ ↦ |(2 * Real.pi)⁻¹| * ‖𝓕 g ((2 * Real.pi)⁻¹ * u)‖ := by
      ext u; simp [fourierWeight, Complex.norm_real, div_eq_inv_mul]
    rw [hpt, integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖𝓕 g u‖) (2 * Real.pi)⁻¹]
    simp only [abs_inv, abs_of_pos h2pi_pos, inv_inv, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ h2pi_ne, one_mul]
  refine ⟨hw_int, hnorm_eq ▸ integral_norm_fourier_le_of_compact_support_contDiff_two hg hsupp,
    fun v ↦ ?_⟩
  rw [← fourierInv_fourier_of_compact_support_contDiff_two hg hsupp v]
  simp only [Real.fourierInv_eq, RCLike.inner_apply, conj_trivial]
  have hchange := Measure.integral_comp_mul_left (fun u : ℝ ↦ 𝐞 (v * u) • 𝓕 g u) (2 * Real.pi)⁻¹
  simp only [abs_of_pos h2pi_pos, inv_inv, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at hchange
  calc ∫ u : ℝ, 𝐞 (v * u) • 𝓕 g u
      = ((2 * (Real.pi : ℂ))⁻¹) * ((2 * (Real.pi : ℂ)) * ∫ u : ℝ, 𝐞 (v * u) • 𝓕 g u) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2pi_c_ne, one_mul]
    _ = ((2 * (Real.pi : ℂ))⁻¹) *
          ∫ u : ℝ, 𝐞 (v * ((2 * Real.pi)⁻¹ * u)) • 𝓕 g ((2 * Real.pi)⁻¹ * u) := by rw [hchange]
    _ = ∫ u : ℝ, fourierWeight g u * Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only [fourierWeight]; rw [Circle.smul_def, Real.fourierChar_apply]
          have hexp_eq :
              Complex.exp (((2 * Real.pi * (v * ((2 * Real.pi)⁻¹ * u)) : ℝ) : ℂ) * Complex.I) =
                Complex.exp (Complex.I * (u : ℂ) * (v : ℂ)) := by
            congr 1; push_cast; field_simp [h2pi_ne]
          rw [hexp_eq, div_eq_inv_mul]; push_cast; ring

/-- Explicit $L^1$ bound on `fourierWeight g` in terms of the support radius `R > 0` and
uniform bounds `M₀, M₂` on `‖g‖` and `‖iteratedDeriv 2 g‖` over `Set.Icc (-R) R`. -/
theorem integral_norm_fourierWeight_le_of_support_Icc {g : ℝ → ℂ} {R M₀ M₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hR : 0 < R) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hsupp : ∀ x : ℝ, R ≤ |x| → g x = 0)
    (hbdd0 : ∀ x ∈ Set.Icc (-R) R, ‖g x‖ ≤ M₀)
    (hbdd2 : ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv 2 g x‖ ≤ M₂) :
    ∫ u : ℝ, ‖fourierWeight g u‖ ≤ 2 * Real.pi * R * M₀ + (R / (2 * Real.pi)) * M₂ := by
  have hvan_compl : Set.EqOn g 0 (Set.Icc (-R) R)ᶜ := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · exact hsupp x (by rw [abs_of_neg (by linarith)]; linarith)
    · exact hsupp x (by rw [abs_of_pos (by linarith)]; linarith)
  have hcomp : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ hvan_compl hx
  have hint0 : Integrable g := hg.continuous.integrable_of_hasCompactSupport hcomp
  have hint2 : Integrable (iteratedDeriv 2 g) :=
    integrable_iteratedDeriv_of_compact_support_contDiff_two hg hcomp le_rfl
  have hsupp2 : ∀ x : ℝ, x ∉ Set.Icc (-R) R → iteratedDeriv 2 g x = 0 := fun x hx ↦ by
    simpa using (hvan_compl.iteratedDeriv_of_isOpen isClosed_Icc.isOpen_compl 2) hx
  have hbound_int : ∀ (f : ℝ → ℂ) (M : ℝ), Integrable f → 0 ≤ M →
      (∀ x ∈ Set.Icc (-R) R, ‖f x‖ ≤ M) → (∀ x : ℝ, x ∉ Set.Icc (-R) R → f x = 0) →
      ∫ x : ℝ, ‖f x‖ ≤ 2 * R * M := fun f M hf _ hfb hfs ↦ by
    have hset : ∫ x : ℝ, ‖f x‖ = ∫ x in Set.Icc (-R) R, ‖f x‖ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx, hfs x]
    rw [hset]
    refine (setIntegral_mono_on hf.norm.integrableOn (integrableOn_const (by simp))
      measurableSet_Icc hfb).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  have hi0 := hbound_int g M₀ hint0 hM₀ hbdd0 fun x hx ↦ hvan_compl hx
  have hi2 := hbound_int (iteratedDeriv 2 g) M₂ hint2 hM₂ hbdd2 hsupp2
  refine (eq_integral_fourierWeight_cexp hg hcomp).2.1.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hi0 Real.pi_pos.le
  have h2 := mul_le_mul_of_nonneg_left hi2 (by positivity : 0 ≤ 1 / (4 * Real.pi))
  have heq : Real.pi * (2 * R * M₀) + (1 / (4 * Real.pi)) * (2 * R * M₂) =
      2 * Real.pi * R * M₀ + (R / (2 * Real.pi)) * M₂ := by field_simp [Real.pi_ne_zero]; ring
  linarith

end ProbabilityTheory
