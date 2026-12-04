module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Measure-Theoretic Gaussian Mechanism and Isotropic Gaussian Norm Concentration

This module develops the measure-theoretic Gaussian mechanism for approximate
$(\varepsilon, \delta)$-differential privacy (Dwork and Roth, *The Algorithmic Foundations of
Differential Privacy*, 2014) together with exponential norm concentration for isotropic Euclidean
Gaussian noise:

1. **Standard Gaussian upper-tail bounds and Dwork--Roth calibration**: the classical Mills' ratio
   upper bound $\mathbb{P}(Z > t) < e^{-t^2 / 2} / (\sqrt{2\pi}\, t)$ for $t > 0$, together with
   the complete Dwork--Roth tail calibration across the full parameter range
   $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, $\Delta > 0$, and
   $\sigma \ge \Delta \sqrt{2 \ln(5 / (4\delta))} / \varepsilon$.
2. **Isotropic Euclidean Gaussian noise**: `InformationTheory.gaussianEuclideanMeasure` defined on
   `EuclideanSpace ℝ ι` as `ProbabilityTheory.multivariateGaussian μ (σ ^ 2 • 1)`, with
   `IsGaussian` and `IsProbabilityMeasure` instances, zero-scale Dirac
   degeneration, sign invariance in $\sigma$, affine pushforward from the standard Gaussian, mean
   $\mu$, nondegenerate Lebesgue density presentation, and exact expected squared $\ell_2$-norm
   $|\iota| \sigma^2$.
3. **Approximate indistinguishability and differential privacy of the Gaussian mechanism**:
   coordinate-free tail-calibrated $(\varepsilon, \delta)$-indistinguishability for isotropic
   Euclidean and scalar Gaussian laws, the Dwork--Roth $(\varepsilon, \delta)$-indistinguishability
   and differential privacy theorems for $\ell_2$-sensitivity queries on `EuclideanSpace ℝ ι` and
   scalar queries on $\mathbb{R}$, plus concrete positive and zero-noise negative sharpness
   witnesses.
4. **Isotropic Euclidean Gaussian norm concentration**: exact $\chi^2_{|\iota|}$ Chernoff tail
   bounds for `gaussianEuclideanMeasure 0 σ`, yielding both the general exponential-moment bound
   $\mathbb{P}(\|X\| \ge r \sigma) \le 2^{|\iota| / 2} e^{-r^2 / 4}$ and the dimension-scaled
   concentration bounds
   $\mathbb{P}(\|X\| \ge (\sqrt{2} + 2 b)\sqrt{|\iota|}\,\sigma) \le e^{-b^2} \le e^{-b^2 / 3}$
   for $b \ge 0$ and $|\iota| > 0$.

## Main declarations

- `InformationTheory.gaussianReal_Ioi_lt_mills`, `InformationTheory.gaussianReal_Ioi_le_mills`,
  `InformationTheory.gaussianReal_Ioi_le_of_dworkRoth`: Mills' ratio upper tail bounds and the
  Dwork--Roth calibration inequality on $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$.
- `InformationTheory.gaussianEuclideanMeasure`, `InformationTheory.gaussianEuclideanMeasure_def`,
  `InformationTheory.isGaussian_gaussianEuclideanMeasure`,
  `InformationTheory.isProbabilityMeasure_gaussianEuclideanMeasure`,
  `InformationTheory.gaussianEuclideanMeasure_zero_scale`,
  `InformationTheory.gaussianEuclideanMeasure_neg_scale`,
  `InformationTheory.gaussianEuclideanMeasure_eq_map_stdGaussian`,
  `InformationTheory.integral_id_gaussianEuclideanMeasure`,
  `InformationTheory.gaussianEuclideanMeasure_eq_withDensity`,
  `InformationTheory.integral_norm_sq_sub_gaussianEuclideanMeasure`,
  `InformationTheory.integral_norm_sq_gaussianEuclideanMeasure`:
  isotropic Euclidean Gaussian distribution, density, and moments.
- `InformationTheory.isApproxIndistinguishable_gaussianEuclideanMeasure_of_tail`,
  `InformationTheory.isApproxIndistinguishable_gaussianEuclideanMeasure`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal_of_tail`,
  `InformationTheory.isDifferentiallyPrivate_gaussianEuclideanMechanism`:
  tail-calibrated and Dwork--Roth $(\varepsilon, \delta)$-indistinguishability and differential
  privacy for the isotropic Euclidean Gaussian mechanism (and tail-calibrated scalar transfer).
- `InformationTheory.gaussianEuclideanMeasure_norm_ge_le_exp_sq`,
  `InformationTheory.gaussianEuclideanMeasure_norm_ge_le_exp_neg_sq`,
  `InformationTheory.gaussianEuclideanMeasure_norm_ge_le`:
  Chernoff upper-tail concentration bounds for isotropic Euclidean Gaussian norms.
- `InformationTheory.isDifferentiallyPrivate_bool_gaussianEuclideanMechanism`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianEuclideanMeasure_zero`,
  `InformationTheory.not_isDifferentiallyPrivate_bool_gaussianEuclideanMechanism_zero`:
  positive and zero-noise negative sharpness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Standard Gaussian upper-tail bounds and Dwork--Roth calibration -/

section GaussianTailBounds

/-- Strict Mills' ratio upper bound for the standard Gaussian upper tail: for every $t > 0$,
$\mathbb{P}(Z > t) < \exp(-t^2 / 2) / (\sqrt{2\pi}\, t)$. -/
theorem gaussianReal_Ioi_lt_mills {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Set.Ioi t) <
      Real.exp (-(t ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * t) := by
  rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  have hφ : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
  calc
    millsRatio t * gaussianPDFReal 0 1 t < t⁻¹ * gaussianPDFReal 0 1 t :=
      mul_lt_mul_of_pos_right (millsRatio_lt_inv ht) hφ
    _ = Real.exp (-(t ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * t) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have harg : -(t ^ 2 / 2) = -(t ^ 2) / 2 := by ring
      rw [harg]
      ring

/-- Mills' ratio upper bound for the standard Gaussian upper tail: for every $t > 0$,
$\mathbb{P}(Z > t) \le \exp(-t^2 / 2) / (\sqrt{2\pi}\, t)$. -/
theorem gaussianReal_Ioi_le_mills {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Set.Ioi t) ≤
      Real.exp (-(t ^ 2) / 2) / (Real.sqrt (2 * Real.pi) * t) :=
  (gaussianReal_Ioi_lt_mills ht).le

private lemma sqrt_two_pi_gt_twelve_fifths : (12 / 5 : ℝ) < Real.sqrt (2 * Real.pi) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith

private lemma exp_half_lt_thirtythree_twentieths : Real.exp (1 / 2 : ℝ) < 33 / 20 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma gaussianQ_le_half_add_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    gaussianQ u ≤ 1 / 2 + (-u) / Real.sqrt (2 * Real.pi) := by
  rw [gaussianQ_eq_half_sub_intervalIntegral, intervalIntegral.integral_symm u 0]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by fun_prop
  have hint : (∫ s in u..0, Real.exp (-s ^ 2 / 2)) ≤ ∫ _ in u..0, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable u 0)
      intervalIntegrable_const fun s _ ↦ ?_
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_sub] at hint
  have hinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hint hinv
  have hdiv : (-u) / Real.sqrt (2 * Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ * (-u) := by ring
  rw [mul_neg, sub_neg_eq_add]
  linarith

/-- Dwork--Roth Gaussian tail calibration: for all $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$,
$\Delta > 0$, and $\sigma \ge \Delta \sqrt{2 \ln(5 / (4\delta))} / \varepsilon$, the standard
Gaussian upper tail satisfies
$\mathbb{P}(Z > \varepsilon \sigma / \Delta - \Delta / (2\sigma)) \le \delta$. -/
theorem gaussianReal_Ioi_le_of_dworkRoth {ε δ Δ σ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hΔ : 0 < Δ)
    (hσ : Δ * Real.sqrt (2 * Real.log (5 / (4 * δ))) / ε ≤ σ) :
    (gaussianReal 0 1).real (Set.Ioi (ε * σ / Δ - Δ / (2 * σ))) ≤ δ := by
  set L : ℝ := 5 / (4 * δ)
  have hL_gt_one : 1 < L := by
    dsimp only [L]
    rw [one_lt_div (by positivity)]
    linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt_one
  set c : ℝ := Real.sqrt (2 * Real.log L)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * Real.log L := Real.sq_sqrt (by positivity)
  set r : ℝ := σ / Δ
  have hr_ge_div : c / ε ≤ r := by
    dsimp only [r]
    rw [le_div_iff₀ hΔ]
    calc
      c / ε * Δ = Δ * c / ε := by ring
      _ ≤ σ := hσ
  have hc_le_r : c ≤ r := by
    have h1 : c ≤ c / ε := (le_div_iff₀ hε).mpr (by nlinarith)
    exact h1.trans hr_ge_div
  have hr_pos : 0 < r := hc_pos.trans_le hc_le_r
  have hσ_pos : 0 < σ := by
    have : 0 < σ / Δ := hr_pos
    exact (div_pos_iff_of_pos_right hΔ).mp this
  set u : ℝ := c - 1 / (2 * c)
  have hu_le : u ≤ ε * σ / Δ - Δ / (2 * σ) := by
    have h1 : c ≤ ε * r := (div_le_iff₀ hε).mp hr_ge_div |>.trans_eq (mul_comm r ε)
    have h2 : 1 / (2 * r) ≤ 1 / (2 * c) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hrew : ε * σ / Δ - Δ / (2 * σ) = ε * r - 1 / (2 * r) := by
      dsimp only [r]
      field_simp [hΔ.ne', hσ_pos.ne']
    rw [hrew]
    linarith
  rw [← gaussianQ_eq_measureReal_Ioi]
  refine (antitone_gaussianQ hu_le).trans ?_
  by_cases hδ_small : δ ≤ 5 / 8
  · have hL_ge_two : 2 ≤ L := by
      dsimp only [L]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hc_gt : (117 / 100 : ℝ) < c := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log zero_lt_two hL_ge_two
      have hc2 : (117 / 100 : ℝ) ^ 2 < c ^ 2 := by
        rw [hc_sq]
        linarith
      nlinarith
    have hu_gt : (74 / 100 : ℝ) < u := by
      dsimp only [u]
      have hinv : 1 / (2 * c) < 1 / (2 * (117 / 100 : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    have hu_pos : 0 < u := by linarith
    rw [gaussianQ_eq_measureReal_Ioi]
    refine (gaussianReal_Ioi_le_mills hu_pos).trans ?_
    have hu_sq : Real.log L - 1 / 2 ≤ u ^ 2 / 2 := by
      have hid : u ^ 2 / 2 = c ^ 2 / 2 - 1 / 2 + 1 / (8 * c ^ 2) := by
        dsimp only [u]
        field_simp [hc_pos.ne']
        ring
      rw [hid, hc_sq]
      have hnonneg : 0 ≤ 1 / (8 * (2 * Real.log L)) := by positivity
      linarith
    have hexp_le : Real.exp (-(u ^ 2) / 2) ≤ (4 / 5) * Real.exp (1 / 2 : ℝ) * δ := by
      have h1 : -(u ^ 2) / 2 ≤ -(Real.log L - 1 / 2) := by linarith
      calc
        Real.exp (-(u ^ 2) / 2) ≤ Real.exp (-(Real.log L - 1 / 2)) :=
          Real.exp_le_exp.mpr h1
        _ = Real.exp (1 / 2 : ℝ) * (Real.exp (Real.log L))⁻¹ := by
          rw [show -(Real.log L - 1 / 2) = 1 / 2 + -(Real.log L) by ring, Real.exp_add,
            Real.exp_neg]
        _ = Real.exp (1 / 2 : ℝ) * L⁻¹ := by rw [Real.exp_log (by linarith)]
        _ = (4 / 5) * Real.exp (1 / 2 : ℝ) * δ := by
          dsimp only [L]
          field_simp [hδ.ne']
    have hden_gt : (4 / 5) * Real.exp (1 / 2 : ℝ) < Real.sqrt (2 * Real.pi) * u := by
      have hsqrt : (12 / 5 : ℝ) < Real.sqrt (2 * Real.pi) := sqrt_two_pi_gt_twelve_fifths
      have hexp : Real.exp (1 / 2 : ℝ) < 33 / 20 := exp_half_lt_thirtythree_twentieths
      nlinarith
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * u := by positivity
    rw [div_le_iff₀ hden_pos]
    calc
      Real.exp (-(u ^ 2) / 2) ≤ (4 / 5) * Real.exp (1 / 2 : ℝ) * δ := hexp_le
      _ ≤ δ * (Real.sqrt (2 * Real.pi) * u) := by nlinarith
  · push Not at hδ_small
    by_cases hu_nonneg : 0 ≤ u
    · calc
        gaussianQ u ≤ gaussianQ 0 := antitone_gaussianQ hu_nonneg
        _ = 1 / 2 := gaussianQ_zero
        _ ≤ δ := by linarith
    · push Not at hu_nonneg
      have hL_gt : (5 / 4 : ℝ) < L := by
        dsimp only [L]
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hlogL : (1 / 5 : ℝ) < Real.log L := by
        have h1 : (1 : ℝ) - (5 / 4 : ℝ)⁻¹ ≤ Real.log (5 / 4 : ℝ) :=
          Real.one_sub_inv_le_log_of_pos (by norm_num)
        have h2 : Real.log (5 / 4 : ℝ) < Real.log L := Real.log_lt_log (by norm_num) hL_gt
        norm_num at h1
        linarith
      have hc_gt : (63 / 100 : ℝ) < c := by
        have hc2 : (63 / 100 : ℝ) ^ 2 < c ^ 2 := by
          rw [hc_sq]
          linarith
        nlinarith
      have hu_gt : -(17 / 100 : ℝ) < u := by
        dsimp only [u]
        have hinv : 1 / (2 * c) < 1 / (2 * (63 / 100 : ℝ)) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      have hsqrt : (12 / 5 : ℝ) < Real.sqrt (2 * Real.pi) := sqrt_two_pi_gt_twelve_fifths
      have hdiv_le : (-u) / Real.sqrt (2 * Real.pi) ≤ (17 / 100 : ℝ) / (12 / 5 : ℝ) := by
        have hnum : -u ≤ 17 / 100 := by linarith
        have h1 : (-u) / Real.sqrt (2 * Real.pi) ≤ (17 / 100 : ℝ) / Real.sqrt (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h2 : (17 / 100 : ℝ) / Real.sqrt (2 * Real.pi) ≤ (17 / 100 : ℝ) / (12 / 5 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt.le
        exact h1.trans h2
      calc
        gaussianQ u ≤ 1 / 2 + (-u) / Real.sqrt (2 * Real.pi) :=
          gaussianQ_le_half_add_of_nonpos hu_nonneg.le
        _ ≤ 1 / 2 + (17 / 100 : ℝ) / (12 / 5 : ℝ) := by linarith
        _ ≤ δ := by linarith

end GaussianTailBounds

/-! ### Isotropic Euclidean Gaussian measure, density, and moments -/

section IsotropicEuclideanGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic Euclidean Gaussian distribution $\mathcal{N}(\mu, \sigma^2 I)$ on
`EuclideanSpace ℝ ι` with mean $\mu$ and coordinate standard deviation $|\sigma|$. -/
@[expose] noncomputable def gaussianEuclideanMeasure (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))

/-- Unfolding formula for `InformationTheory.gaussianEuclideanMeasure`. -/
lemma gaussianEuclideanMeasure_def (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    gaussianEuclideanMeasure μ σ = multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ)) := rfl

/-- `gaussianEuclideanMeasure μ σ` is a Gaussian measure on `EuclideanSpace ℝ ι`. -/
instance isGaussian_gaussianEuclideanMeasure (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    IsGaussian (gaussianEuclideanMeasure μ σ) := by
  rw [gaussianEuclideanMeasure_def]
  infer_instance

/-- `gaussianEuclideanMeasure μ σ` is a probability measure for every mean $\mu$ and scale
$\sigma \in \mathbb{R}$. -/
instance isProbabilityMeasure_gaussianEuclideanMeasure (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    IsProbabilityMeasure (gaussianEuclideanMeasure μ σ) := by
  rw [gaussianEuclideanMeasure_def]
  infer_instance

/-- At zero scale $\sigma = 0$, `gaussianEuclideanMeasure μ 0` degenerates to the point mass
$\delta_\mu$. -/
@[simp]
lemma gaussianEuclideanMeasure_zero_scale (μ : EuclideanSpace ℝ ι) :
    gaussianEuclideanMeasure μ 0 = Measure.dirac μ := by
  simp [gaussianEuclideanMeasure_def, TauCeti.Probability.multivariateGaussian_zero_right]

/-- Sign invariance in the scale parameter: `gaussianEuclideanMeasure μ (-σ)` equals
`gaussianEuclideanMeasure μ σ`. -/
@[simp]
lemma gaussianEuclideanMeasure_neg_scale (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    gaussianEuclideanMeasure μ (-σ) = gaussianEuclideanMeasure μ σ := by
  simp [gaussianEuclideanMeasure_def]

/-- Affine pushforward representation of `gaussianEuclideanMeasure μ σ` from the standard Gaussian
measure on `EuclideanSpace ℝ ι`. -/
theorem gaussianEuclideanMeasure_eq_map_stdGaussian (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    gaussianEuclideanMeasure μ σ =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + σ • z) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one μ σ
  simpa [gaussianEuclideanMeasure_def, multivariateGaussian_zero_one] using h.symm

/-- The Bochner mean of `gaussianEuclideanMeasure μ σ` equals $\mu$ for every $\sigma \in
\mathbb{R}$. -/
@[simp]
theorem integral_id_gaussianEuclideanMeasure (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    ∫ x, x ∂gaussianEuclideanMeasure μ σ = μ := by
  rw [gaussianEuclideanMeasure_def, integral_id_multivariateGaussian]

private lemma inv_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσ),
    one_smul]

omit [Fintype ι] in
private lemma posDef_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := by
  refine ⟨Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]), fun x hx ↦ ?_⟩
  have hpos : 0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (1 : Matrix ι ι ℝ) i j * xj :=
    Matrix.PosDef.one.2 hx
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (σ ^ 2 • (1 : Matrix ι ι ℝ)) i j * xj) =
      σ ^ 2 * x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (1 : Matrix ι ι ℝ) i j * xj := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
    ring
  rw [hsum]
  exact mul_pos (sq_pos_of_ne_zero hσ) hpos

/-- For every nonzero scale $\sigma \ne 0$, `gaussianEuclideanMeasure μ σ` is Lebesgue measure
weighted by `TauCeti.Probability.multivariateGaussianPDF μ (σ ^ 2 • 1)`. -/
theorem gaussianEuclideanMeasure_eq_withDensity {σ : ℝ} (hσ : σ ≠ 0)
    (μ : EuclideanSpace ℝ ι) :
    gaussianEuclideanMeasure μ σ =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_sq_smul_one hσ) μ

/-- The expected squared Euclidean deviation around the mean under `gaussianEuclideanMeasure μ σ`
equals $|\iota| \sigma^2$. -/
theorem integral_norm_sq_sub_gaussianEuclideanMeasure (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    ∫ x, ‖x - μ‖ ^ 2 ∂gaussianEuclideanMeasure μ σ = (Fintype.card ι : ℝ) * σ ^ 2 := by
  rw [gaussianEuclideanMeasure_eq_map_stdGaussian, ← multivariateGaussian_zero_one,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (ι → ℝ)),
    integral_map (by fun_prop) (by fun_prop)]
  have hfun : (fun y : ι → ℝ ↦ ‖(μ + σ • WithLp.toLp 2 y) - μ‖ ^ 2) =
      fun y : ι → ℝ ↦ σ ^ 2 * ∑ i : ι, (y i) ^ 2 := by
    funext y
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      EuclideanSpace.real_norm_sq_eq]
  change ∫ y : ι → ℝ, ‖(μ + σ • WithLp.toLp 2 y) - μ‖ ^ 2
      ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) = (Fintype.card ι : ℝ) * σ ^ 2
  rw [hfun, integral_const_mul]
  have hint : ∀ i : ι, Integrable (fun y : ι → ℝ ↦ (y i) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    intro i
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal (0 : ℝ) 1) i
    have h2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
      simpa using hm.integrable_sq
    rw [← hmp.map_eq] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp h2
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have heval : ∀ i : ι, (∫ y : ι → ℝ, (y i) ^ 2 ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal (0 : ℝ) 1) i
    have hmap : (∫ y : ι → ℝ, (y i) ^ 2 ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
        ∫ t : ℝ, t ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (Function.eval i) := by
      rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [hmap, hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  simp_rw [heval]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The expected squared Euclidean norm under the centered isotropic Gaussian law
`gaussianEuclideanMeasure 0 σ` equals $|\iota| \sigma^2$. -/
theorem integral_norm_sq_gaussianEuclideanMeasure (σ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂gaussianEuclideanMeasure (0 : EuclideanSpace ℝ ι) σ =
      (Fintype.card ι : ℝ) * σ ^ 2 := by
  simpa using integral_norm_sq_sub_gaussianEuclideanMeasure (0 : EuclideanSpace ℝ ι) σ

end IsotropicEuclideanGaussian

/-! ### Gaussian approximate indistinguishability and differential privacy -/

section GaussianMechanism

private lemma map_inner_div_gaussianEuclideanMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ) (hne : μ₁ ≠ μ₂) :
    (gaussianEuclideanMeasure μ₁ σ).map
        (fun x : EuclideanSpace ℝ ι ↦ ⟪μ₁ - μ₂, x - μ₁⟫ / (σ * ‖μ₁ - μ₂‖)) =
      gaussianReal 0 1 := by
  set d : ℝ := ‖μ₁ - μ₂‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hne
  set e : EuclideanSpace ℝ ι := d⁻¹ • (μ₁ - μ₂)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  rw [gaussianEuclideanMeasure_eq_map_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : EuclideanSpace ℝ ι ↦ ⟪μ₁ - μ₂, x - μ₁⟫ / (σ * d)) ∘
      fun z : EuclideanSpace ℝ ι ↦ μ₁ + σ • z) = ⇑(innerSL ℝ e) := by
    funext z
    simp only [Function.comp_apply, add_sub_cancel_left, real_inner_smul_right, innerSL_apply_apply,
      e, real_inner_smul_left]
    field_simp [hσ.ne', hd.ne']
  rw [hcomp, IsGaussian.map_eq_gaussianReal (innerSL ℝ e),
    integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hLnorm : ‖innerSL ℝ e‖ = 1 := by
    simp [he_norm]
  rw [hLnorm]
  norm_num

private lemma gaussianEuclideanMeasure_real_le_of_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {σ ε δ : ℝ} (hσ : 0 < σ) (hne : μ₁ ≠ μ₂)
    (htail : (gaussianReal 0 1).real
      (Set.Ioi (ε * σ / ‖μ₁ - μ₂‖ - ‖μ₁ - μ₂‖ / (2 * σ))) ≤ δ)
    {E : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) :
    (gaussianEuclideanMeasure μ₁ σ).real E ≤
      Real.exp ε * (gaussianEuclideanMeasure μ₂ σ).real E + δ := by
  set P := gaussianEuclideanMeasure μ₁ σ
  set Q := gaussianEuclideanMeasure μ₂ σ
  set d : ℝ := ‖μ₁ - μ₂‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hne
  set t : ℝ := ε * σ / d - d / (2 * σ)
  set f : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪μ₁ - μ₂, x - μ₁⟫ / (σ * d)
  have hf : Measurable f := by fun_prop
  set G : Set (EuclideanSpace ℝ ι) := f ⁻¹' Set.Iic t
  have hG : MeasurableSet G := measurableSet_Iic.preimage hf
  have hEG_meas : MeasurableSet (E ∩ G) := hE.inter hG
  have hEsG_meas : MeasurableSet (E \ G) := hE.diff hG
  have hsplit : P.real E = P.real (E ∩ G) + P.real (E \ G) := by
    have hdisj : Disjoint (E ∩ G) (E \ G) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    calc
      P.real E = P.real ((E ∩ G) ∪ (E \ G)) := by rw [Set.inter_union_sdiff]
      _ = P.real (E ∩ G) + P.real (E \ G) := measureReal_union hdisj hEsG_meas
  -- Bound the good event `E ∩ G` via the pointwise density ratio.
  have hgood : P.real (E ∩ G) ≤ Real.exp ε * Q.real E := by
    set S : Matrix ι ι ℝ := σ ^ 2 • (1 : Matrix ι ι ℝ)
    have hSinv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := inv_sq_smul_one hσ.ne'
    have hquad : ∀ m x : EuclideanSpace ℝ ι,
        ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = ‖x - m‖ ^ 2 / σ ^ 2 := by
      intro m x
      have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (x - m) = x - m := by
        ext i
        simp [Matrix.toEuclideanLin]
      rw [hSinv, map_smul, LinearMap.smul_apply, h1,
        real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
    have hpt : ∀ x ∈ E ∩ G,
        TauCeti.Probability.multivariateGaussianPDF μ₁ S x ≤
          ENNReal.ofReal (Real.exp ε) *
            TauCeti.Probability.multivariateGaussianPDF μ₂ S x := by
      intro x hx
      have hxG : ⟪μ₁ - μ₂, x - μ₁⟫ / (σ * d) ≤ ε * σ / d - d / (2 * σ) := hx.2
      have hmul : ⟪μ₁ - μ₂, x - μ₁⟫ / σ ^ 2 ≤ ε - d ^ 2 / (2 * σ ^ 2) := by
        have hstep := mul_le_mul_of_nonneg_right hxG (div_pos hd hσ).le
        have hlhs : ⟪μ₁ - μ₂, x - μ₁⟫ / (σ * d) * (d / σ) = ⟪μ₁ - μ₂, x - μ₁⟫ / σ ^ 2 := by
          field_simp [hσ.ne', hd.ne']
        have hrhs : (ε * σ / d - d / (2 * σ)) * (d / σ) = ε - d ^ 2 / (2 * σ ^ 2) := by
          field_simp [hσ.ne', hd.ne']
        linarith
      have hnorm_expand :
          ‖x - μ₂‖ ^ 2 = ‖x - μ₁‖ ^ 2 + 2 * ⟪x - μ₁, μ₁ - μ₂⟫ + d ^ 2 := by
        have hsub : x - μ₂ = (x - μ₁) + (μ₁ - μ₂) := by abel
        rw [hsub, norm_add_sq_real]
      have hexp_arg :
          -(‖x - μ₁‖ ^ 2 / σ ^ 2) / 2 ≤ ε + -(‖x - μ₂‖ ^ 2 / σ ^ 2) / 2 := by
        have hcomm : ⟪x - μ₁, μ₁ - μ₂⟫ = ⟪μ₁ - μ₂, x - μ₁⟫ := real_inner_comm _ _
        rw [hnorm_expand, hcomm]
        have hdiff :
            (‖x - μ₁‖ ^ 2 + 2 * ⟪μ₁ - μ₂, x - μ₁⟫ + d ^ 2) / σ ^ 2 / 2 -
              ‖x - μ₁‖ ^ 2 / σ ^ 2 / 2 =
              ⟪μ₁ - μ₂, x - μ₁⟫ / σ ^ 2 + d ^ 2 / (2 * σ ^ 2) := by
          field_simp [hσ.ne']
          ring
        linarith
      have hpdf_real : TauCeti.Probability.multivariateGaussianPDFReal μ₁ S x ≤
          Real.exp ε * TauCeti.Probability.multivariateGaussianPDFReal μ₂ S x := by
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def]
        dsimp only
        rw [hquad μ₁ x, hquad μ₂ x]
        have hpref : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            S.det ^ (-(1 : ℝ) / 2) := by
          have hdet : 0 < S.det := (posDef_sq_smul_one hσ.ne').det_pos
          positivity
        calc
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
              Real.exp (-(‖x - μ₁‖ ^ 2 / σ ^ 2) / 2)
              ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
                Real.exp (ε + -(‖x - μ₂‖ ^ 2 / σ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hpref
          _ = Real.exp ε * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
                S.det ^ (-(1 : ℝ) / 2) * Real.exp (-(‖x - μ₂‖ ^ 2 / σ ^ 2) / 2)) := by
            rw [Real.exp_add]
            ring
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDF_def]
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal hpdf_real
    have hmeas_le : P (E ∩ G) ≤ ENNReal.ofReal (Real.exp ε) * Q (E ∩ G) := by
      dsimp only [P, Q]
      rw [gaussianEuclideanMeasure_eq_withDensity hσ.ne' μ₁,
        gaussianEuclideanMeasure_eq_withDensity hσ.ne' μ₂,
        withDensity_apply _ hEG_meas, withDensity_apply _ hEG_meas,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' hEG_meas hpt
    have hfin : ENNReal.ofReal (Real.exp ε) * Q (E ∩ G) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q (E ∩ G))
    have hreal := ENNReal.toReal_mono hfin hmeas_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at hreal
    have hmono : Q.real (E ∩ G) ≤ Q.real E := measureReal_mono Set.inter_subset_left
    exact hreal.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg ε))
  -- Bound the bad event `E \ G` via the standard Gaussian upper tail.
  have hbad : P.real (E \ G) ≤ δ := by
    have hsub : E \ G ⊆ f ⁻¹' Set.Ioi t := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact lt_of_not_ge hx.2
    calc
      P.real (E \ G) ≤ P.real (f ⁻¹' Set.Ioi t) := measureReal_mono hsub
      _ = (P.map f).real (Set.Ioi t) := (map_measureReal_apply hf measurableSet_Ioi).symm
      _ = (gaussianReal 0 1).real (Set.Ioi t) := by
        rw [map_inner_div_gaussianEuclideanMeasure hσ hne]
      _ ≤ δ := htail
  linarith

/-- Tail-calibrated approximate indistinguishability for isotropic Euclidean Gaussian measures:
if $\sigma > 0$, $\varepsilon, \delta \ge 0$, and either $\mu_1 = \mu_2$ or the standard Gaussian
upper tail at $\varepsilon \sigma / \|\mu_1 - \mu_2\| - \|\mu_1 - \mu_2\| / (2\sigma)$ is at most
$\delta$, then $\mathcal{N}(\mu_1, \sigma^2 I) \approx_{\varepsilon, \delta}
\mathcal{N}(\mu_2, \sigma^2 I)$. -/
theorem isApproxIndistinguishable_gaussianEuclideanMeasure_of_tail
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₁ μ₂ : EuclideanSpace ℝ ι} {σ ε δ : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (htail : μ₁ = μ₂ ∨
      (gaussianReal 0 1).real (Set.Ioi (ε * σ / ‖μ₁ - μ₂‖ - ‖μ₁ - μ₂‖ / (2 * σ))) ≤ δ) :
    IsApproxIndistinguishable ε δ
      (gaussianEuclideanMeasure μ₁ σ) (gaussianEuclideanMeasure μ₂ σ) := by
  rcases htail with rfl | htail
  · exact isApproxIndistinguishable_refl _ hε hδ
  · by_cases hEq : μ₁ = μ₂
    · subst hEq
      exact isApproxIndistinguishable_refl _ hε hδ
    · rw [isApproxIndistinguishable_iff_forall]
      intro E hE
      rw [approxIndistinguishableReal_iff]
      refine ⟨gaussianEuclideanMeasure_real_le_of_tail hσ hEq htail hE, ?_⟩
      have htail' : (gaussianReal 0 1).real
          (Set.Ioi (ε * σ / ‖μ₂ - μ₁‖ - ‖μ₂ - μ₁‖ / (2 * σ))) ≤ δ := by
        simpa [norm_sub_rev] using htail
      exact gaussianEuclideanMeasure_real_le_of_tail hσ (Ne.symm hEq) htail' hE

private lemma gaussianReal_Ioi_le_of_dworkRoth_of_le {ε δ Δ σ d : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hΔ : 0 < Δ)
    (hd_pos : 0 < d) (hd_le : d ≤ Δ)
    (hσ : Δ * Real.sqrt (2 * Real.log (5 / (4 * δ))) / ε ≤ σ) :
    0 < σ ∧ (gaussianReal 0 1).real (Set.Ioi (ε * σ / d - d / (2 * σ))) ≤ δ := by
  have hL : 1 < 5 / (4 * δ) := by
    rw [one_lt_div (by positivity)]
    linarith
  have hlog_pos : 0 < Real.log (5 / (4 * δ)) := Real.log_pos hL
  have hσ_pos : 0 < σ :=
    lt_of_lt_of_le (div_pos (mul_pos hΔ (Real.sqrt_pos.mpr (by positivity))) hε) hσ
  refine ⟨hσ_pos, ?_⟩
  have hthr : ε * σ / Δ - Δ / (2 * σ) ≤ ε * σ / d - d / (2 * σ) := by
    have h1 : ε * σ / Δ ≤ ε * σ / d := div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
    have h2 : d / (2 * σ) ≤ Δ / (2 * σ) := div_le_div_of_nonneg_right hd_le (by positivity)
    linarith
  rw [← gaussianQ_eq_measureReal_Ioi]
  refine (antitone_gaussianQ hthr).trans ?_
  rw [gaussianQ_eq_measureReal_Ioi]
  exact gaussianReal_Ioi_le_of_dworkRoth hε hε1 hδ hδ1 hΔ hσ

/-- Dwork--Roth $(\varepsilon, \delta)$-indistinguishability for isotropic Euclidean Gaussian laws:
for $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, $\Delta > 0$, $\|\mu_1 - \mu_2\| \le \Delta$,
and $\sigma \ge \Delta \sqrt{2 \ln(5 / (4\delta))} / \varepsilon$, the laws
$\mathcal{N}(\mu_1, \sigma^2 I)$ and $\mathcal{N}(\mu_2, \sigma^2 I)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_gaussianEuclideanMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₁ μ₂ : EuclideanSpace ℝ ι} {σ ε δ Δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hΔ : 0 < Δ)
    (hdist : ‖μ₁ - μ₂‖ ≤ Δ)
    (hσ : Δ * Real.sqrt (2 * Real.log (5 / (4 * δ))) / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (gaussianEuclideanMeasure μ₁ σ) (gaussianEuclideanMeasure μ₂ σ) := by
  by_cases hEq : μ₁ = μ₂
  · subst hEq
    exact isApproxIndistinguishable_refl _ hε.le hδ.le
  · obtain ⟨hσ_pos, htail⟩ := gaussianReal_Ioi_le_of_dworkRoth_of_le hε hε1 hδ hδ1 hΔ
      (norm_sub_pos_iff.mpr hEq) hdist hσ
    exact isApproxIndistinguishable_gaussianEuclideanMeasure_of_tail hσ_pos hε.le hδ.le
      (Or.inr htail)

/-- Tail-calibrated approximate indistinguishability for scalar Gaussian distributions:
if $\sigma > 0$, $\varepsilon, \delta \ge 0$, and either $\mu_1 = \mu_2$ or the standard Gaussian
upper tail at $\varepsilon \sigma / |\mu_1 - \mu_2| - |\mu_1 - \mu_2| / (2\sigma)$ is at most
$\delta$, then $\mathcal{N}(\mu_1, \sigma^2) \approx_{\varepsilon, \delta}
\mathcal{N}(\mu_2, \sigma^2)$. -/
theorem isApproxIndistinguishable_gaussianReal_of_tail {μ₁ μ₂ σ ε δ : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (htail : μ₁ = μ₂ ∨
      (gaussianReal 0 1).real (Set.Ioi (ε * σ / |μ₁ - μ₂| - |μ₁ - μ₂| / (2 * σ))) ≤ δ) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ (σ ^ 2).toNNReal) (gaussianReal μ₂ (σ ^ 2).toNNReal) := by
  let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ μ₁
  let v₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ μ₂
  have hnorm : ‖v₁ - v₂‖ = |μ₁ - μ₂| := by
    have hsq : ‖v₁ - v₂‖ ^ 2 = |μ₁ - μ₂| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v₁, v₂, sq_abs]
    nlinarith [norm_nonneg (v₁ - v₂), abs_nonneg (μ₁ - μ₂)]
  have htail' : v₁ = v₂ ∨
      (gaussianReal 0 1).real (Set.Ioi (ε * σ / ‖v₁ - v₂‖ - ‖v₁ - v₂‖ / (2 * σ))) ≤ δ := by
    rcases htail with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by simpa [hnorm] using h)
  have hEuc := isApproxIndistinguishable_gaussianEuclideanMeasure_of_tail hσ hε hδ htail'
  have hS : (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    (posDef_sq_smul_one hσ.ne').posSemidef
  have hmap : ∀ μ : ℝ,
      (gaussianEuclideanMeasure (WithLp.toLp 2 fun _ : Fin 1 ↦ μ) σ).map (fun x ↦ x 0) =
        gaussianReal μ (σ ^ 2).toNNReal := fun μ ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := WithLp.toLp 2 fun _ : Fin 1 ↦ μ) hS (i := (0 : Fin 1))
    simpa [gaussianEuclideanMeasure_def] using hmp.map_eq
  have hmapped := hEuc.map (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (by fun_prop)
  simpa [v₁, v₂, hmap] using hmapped

/-- Euclidean Gaussian mechanism (Dwork--Roth): if $q : (\mathrm{Fin}\,n \to Z) \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has $\ell_2$-sensitivity at most $\Delta > 0$,
$\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, and
$\sigma \ge \Delta \sqrt{2 \ln(5 / (4\delta))} / \varepsilon$, then
$D \mapsto \mathcal{N}(q(D), \sigma^2 I)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianEuclideanMechanism {Z ι : Type*}
    [Fintype ι] [DecidableEq ι] {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι}
    {Δ ε δ σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hΔ : 0 < Δ)
    (hσ : Δ * Real.sqrt (2 * Real.log (5 / (4 * δ))) / ε ≤ σ)
    (hq : ∀ D D' : Fin n → Z, AdjacentDatasets D D' → ‖q D - q D'‖ ≤ Δ) :
    IsDifferentiallyPrivate (fun D ↦ gaussianEuclideanMeasure (q D) σ) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro D D' hAdj
  exact isApproxIndistinguishable_gaussianEuclideanMeasure hε hε1 hδ hδ1 hΔ (hq D D' hAdj) hσ

end GaussianMechanism

/-! ### Isotropic Euclidean Gaussian norm concentration -/

section GaussianNormConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential-moment Chernoff upper bound for the $\ell_2$-norm of centered isotropic Gaussian
noise: for every $\sigma > 0$ and $r \ge 0$,
$\mathbb{P}_{X \sim \mathcal{N}(0, \sigma^2 I)}(\|X\| \ge r \sigma) \le
(\sqrt{2})^{|\iota|} e^{-r^2 / 4}$. -/
theorem gaussianEuclideanMeasure_norm_ge_le_exp_sq {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (gaussianEuclideanMeasure (0 : EuclideanSpace ℝ ι) σ).real {x | r * σ ≤ ‖x‖} ≤
      (Real.sqrt 2) ^ (Fintype.card ι) * Real.exp (-(r ^ 2) / 4) := by
  set μ₀ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  set μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  -- Reduce to unit scale `σ = 1`.
  have hscale :
      (gaussianEuclideanMeasure (0 : EuclideanSpace ℝ ι) σ).real {x | r * σ ≤ ‖x‖} =
        μ₀.real {z | r ≤ ‖z‖} := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ ι | r * σ ≤ ‖x‖} :=
      measurableSet_Ici.preimage continuous_norm.measurable
    rw [gaussianEuclideanMeasure_eq_map_stdGaussian,
      map_measureReal_apply (by fun_prop) hset]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos hσ]
    exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hσ,
      fun h ↦ by nlinarith⟩
  rw [hscale]
  -- Compute the exponential moment `∫ exp (‖z‖^2 / 4) dμ₀ = (√2)^d` via `Measure.pi`.
  have hpi_mem : (1 / 4 : ℝ) ∈
      integrableExpSet (fun y : ι → ℝ ↦ ∑ i : ι, (1 : ℝ) * y i ^ 2) μ_pi := by
    rw [TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff]
    intro _
    norm_num
  have hpi_int : Integrable (fun y : ι → ℝ ↦ Real.exp ((1 / 4 : ℝ) * ∑ i : ι, y i ^ 2)) μ_pi := by
    simpa [integrableExpSet, one_mul] using hpi_mem
  have hpi_mgf : (∫ y : ι → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ i : ι, y i ^ 2) ∂μ_pi) =
      (Real.sqrt 2) ^ (Fintype.card ι) := by
    have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (ι := ι)
      (w := fun _ ↦ (1 : ℝ)) (t := 1 / 4) (fun _ ↦ by norm_num)
    simp only [mgf, one_mul] at hmgf
    rw [hmgf]
    have hfactor : (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      have hhalf : (1 - 2 * (1 / 4 : ℝ) * 1 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
    simp only [hfactor, Finset.prod_const, Finset.card_univ]
  have hμ₀_eq : μ₀ = μ_pi.map (WithLp.toLp 2) := by
    dsimp only [μ₀, μ_pi]
    rw [← multivariateGaussian_zero_one, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp
  have hf_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp (‖z‖ ^ 2 / 4)) μ₀ := by
    rw [hμ₀_eq,
      integrable_map_measure (by fun_prop) (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable]
    refine hpi_int.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
    congr 1
    ring
  have hf_integral : (∫ z : EuclideanSpace ℝ ι, Real.exp (‖z‖ ^ 2 / 4) ∂μ₀) =
      (Real.sqrt 2) ^ (Fintype.card ι) := by
    rw [hμ₀_eq, integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable (by fun_prop)]
    rw [← hpi_mgf]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [EuclideanSpace.real_norm_sq_eq]
    congr 1
    change (∑ i : ι, (y i) ^ 2) / 4 = (1 / 4 : ℝ) * ∑ i : ι, (y i) ^ 2
    ring
  -- Apply Markov's inequality to `z ↦ exp (‖z‖ ^ 2 / 4)`.
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ₀ fun z ↦ (Real.exp_pos _).le) hf_int (Real.exp (r ^ 2 / 4))
  have hset_eq : {z : EuclideanSpace ℝ ι | Real.exp (r ^ 2 / 4) ≤ Real.exp (‖z‖ ^ 2 / 4)} =
      {z : EuclideanSpace ℝ ι | r ≤ ‖z‖} := by
    ext z
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    constructor
    · intro h
      have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := by linarith
      nlinarith [norm_nonneg z]
    · intro h
      have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      linarith
  rw [hset_eq, hf_integral] at hmarkov
  have hexp_pos : 0 < Real.exp (r ^ 2 / 4) := Real.exp_pos _
  have hdiv : μ₀.real {z | r ≤ ‖z‖} ≤ (Real.sqrt 2) ^ (Fintype.card ι) / Real.exp (r ^ 2 / 4) :=
    (le_div_iff₀' hexp_pos).mpr hmarkov
  simpa [div_eq_mul_inv, ← Real.exp_neg, neg_div] using hdiv

/-- Sharp isotropic Euclidean Gaussian norm concentration: for every nonempty finite index type
($|\iota| > 0$), $\sigma > 0$, and $b \ge 0$,
$\mathbb{P}_{X \sim \mathcal{N}(0, \sigma^2 I)}(\|X\| \ge (\sqrt{2} + 2b)\sqrt{|\iota|}\,\sigma)
\le e^{-b^2}$. -/
theorem gaussianEuclideanMeasure_norm_ge_le_exp_neg_sq
    (hd : 0 < Fintype.card ι) {σ b : ℝ} (hσ : 0 < σ) (hb : 0 ≤ b) :
    (gaussianEuclideanMeasure (0 : EuclideanSpace ℝ ι) σ).real
        {x | (Real.sqrt 2 + 2 * b) * Real.sqrt (Fintype.card ι) * σ ≤ ‖x‖} ≤
      Real.exp (-(b ^ 2)) := by
  set d : ℕ := Fintype.card ι
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set r : ℝ := (Real.sqrt 2 + 2 * b) * Real.sqrt (d : ℝ)
  have hr : 0 ≤ r := by positivity
  refine (gaussianEuclideanMeasure_norm_ge_le_exp_sq hσ hr).trans ?_
  have hr_sq : -(r ^ 2) / 4 = (d : ℝ) * (-(1 / 2 : ℝ)) +
      (-(Real.sqrt 2 * b * (d : ℝ)) - b ^ 2 * (d : ℝ)) := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hr_sq, Real.exp_add, Real.exp_nat_mul, ← mul_assoc]
  change (Real.sqrt 2) ^ d * (Real.exp (-(1 / 2 : ℝ))) ^ d *
      Real.exp (-(Real.sqrt 2 * b * (d : ℝ)) - b ^ 2 * (d : ℝ)) ≤ Real.exp (-(b ^ 2))
  rw [← mul_pow]
  have hbase_le_one : Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ)) ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : (Real.sqrt 2) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), sq, ← Real.exp_add]
      norm_num
      exact he
    have hle : Real.sqrt 2 ≤ Real.exp (1 / 2 : ℝ) := by
      nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hle
  have hpow_le_one : (Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ))) ^ d ≤ 1 :=
    pow_le_one₀ (by positivity) hbase_le_one
  have hexp_le : Real.exp (-(Real.sqrt 2 * b * (d : ℝ)) - b ^ 2 * (d : ℝ)) ≤
      Real.exp (-(b ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 0 ≤ Real.sqrt 2 * b * (d : ℝ) := by positivity
    have h2 : b ^ 2 ≤ b ^ 2 * (d : ℝ) := le_mul_of_one_le_right (sq_nonneg b) hd_ge_one
    linarith
  calc
    (Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ))) ^ d *
        Real.exp (-(Real.sqrt 2 * b * (d : ℝ)) - b ^ 2 * (d : ℝ))
        ≤ 1 * Real.exp (-(b ^ 2)) :=
      mul_le_mul hpow_le_one hexp_le (Real.exp_nonneg _) zero_le_one
    _ = Real.exp (-(b ^ 2)) := one_mul _

/-- Isotropic Euclidean Gaussian norm concentration: for every nonempty finite index type
($|\iota| > 0$), $\sigma > 0$, and $b \ge 0$,
$\mathbb{P}_{X \sim \mathcal{N}(0, \sigma^2 I)}(\|X\| \ge (\sqrt{2} + 2b)\sqrt{|\iota|}\,\sigma)
\le e^{-b^2 / 3}$. -/
theorem gaussianEuclideanMeasure_norm_ge_le
    (hd : 0 < Fintype.card ι) {σ b : ℝ} (hσ : 0 < σ) (hb : 0 ≤ b) :
    (gaussianEuclideanMeasure (0 : EuclideanSpace ℝ ι) σ).real
        {x | (Real.sqrt 2 + 2 * b) * Real.sqrt (Fintype.card ι) * σ ≤ ‖x‖} ≤
      Real.exp (-(b ^ 2) / 3) := by
  refine (gaussianEuclideanMeasure_norm_ge_le_exp_neg_sq hd hσ hb).trans ?_
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg b]

end GaussianNormConcentration

/-! ### Positive and zero-noise negative sharpness witnesses -/

section GaussianMechanismWitnesses

/-- Positive witness: on `Fin 2 → Bool` with the first-coordinate indicator query into
`EuclideanSpace ℝ (Fin 1)` (which has $\ell_2$-sensitivity $1$), adding isotropic Gaussian noise
of scale $\sigma = 4$ achieves $(1 / 2, 1 / 4)$-differential privacy. -/
lemma isDifferentiallyPrivate_bool_gaussianEuclideanMechanism :
    IsDifferentiallyPrivate
      (fun (D : Fin 2 → Bool) ↦
        gaussianEuclideanMeasure
          (WithLp.toLp 2 fun _ : Fin 1 ↦ if D 0 then (1 : ℝ) else 0) 4)
      (1 / 2) (1 / 4) := by
  refine isDifferentiallyPrivate_gaussianEuclideanMechanism (Δ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one ?_ ?_
  · have h5 : (5 : ℝ) / (4 * (1 / 4 : ℝ)) = 5 := by norm_num
    rw [h5]
    have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      nlinarith
    have hlog5 : Real.log 5 ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) hexp2
    have hsqrt : Real.sqrt (2 * Real.log 5) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  · intro D D' _
    have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ if D 0 then (1 : ℝ) else 0) -
        (WithLp.toLp 2 fun _ : Fin 1 ↦ if D' 0 then (1 : ℝ) else 0)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply]
      cases D 0 <;> cases D' 0 <;> norm_num
    nlinarith [norm_nonneg ((WithLp.toLp 2 fun _ : Fin 1 ↦ if D 0 then (1 : ℝ) else 0) -
      (WithLp.toLp 2 fun _ : Fin 1 ↦ if D' 0 then (1 : ℝ) else 0))]

/-- Negative sharpness witness: at zero noise scale $\sigma = 0$, isotropic Euclidean Gaussian
distributions centered at $0$ and $1$ on `EuclideanSpace ℝ (Fin 1)` are Dirac point masses and
fail $(\varepsilon, \delta)$-indistinguishability for every $\varepsilon \in \mathbb{R}$ and every
$\delta < 1$. -/
lemma not_isApproxIndistinguishable_gaussianEuclideanMeasure_zero (ε : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ¬ IsApproxIndistinguishable ε δ
      (gaussianEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 1)) 0)
      (gaussianEuclideanMeasure (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by
  intro hInd
  let μ₀ : EuclideanSpace ℝ (Fin 1) := 0
  let μ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hne : μ₀ ≠ μ₁ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    norm_num [μ₀, μ₁] at h0
  rw [gaussianEuclideanMeasure_zero_scale, gaussianEuclideanMeasure_zero_scale] at hInd
  have hE := (hInd.approxIndistinguishableReal (MeasurableSet.singleton μ₀)).1
  simp [μ₀, μ₁, hne] at hE
  linarith

/-- Negative sharpness witness on `Fin 2 → Bool`: the zero-noise ($\sigma = 0$) first-coordinate
indicator mechanism into `EuclideanSpace ℝ (Fin 1)` fails $(\varepsilon, \delta)$-differential
privacy for every $\varepsilon \in \mathbb{R}$ and every $\delta < 1$. -/
lemma not_isDifferentiallyPrivate_bool_gaussianEuclideanMechanism_zero (ε : ℝ) {δ : ℝ}
    (hδ : δ < 1) :
    ¬ IsDifferentiallyPrivate
      (fun (D : Fin 2 → Bool) ↦
        gaussianEuclideanMeasure
          (WithLp.toLp 2 fun _ : Fin 1 ↦ if D 0 then (1 : ℝ) else 0) 0)
      ε δ := by
  intro hDP
  let D : Fin 2 → Bool := fun _ ↦ false
  let D' : Fin 2 → Bool := Function.update D 0 true
  have hInd := (isDifferentiallyPrivate_iff _ _ _).mp hDP D D' (adjacentDatasets_update D 0 true)
  have hzero : (WithLp.toLp 2 fun _ : Fin 1 ↦ if D 0 then (1 : ℝ) else 0) =
      (0 : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    simp [D]
  have hone : (WithLp.toLp 2 fun _ : Fin 1 ↦ if D' 0 then (1 : ℝ) else 0) =
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i
    simp [D']
  rw [hzero, hone] at hInd
  exact not_isApproxIndistinguishable_gaussianEuclideanMeasure_zero ε hδ hInd

end GaussianMechanismWitnesses

end InformationTheory
