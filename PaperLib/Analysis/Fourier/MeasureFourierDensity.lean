/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier Inversion and Continuous Densities of Finite Borel Measures

This module develops $L^1$ Fourier inversion for finite Borel measures on finite-dimensional
real inner product spaces and proves Mattila's theorem (P. Mattila, *Fourier Analysis and
Hausdorff Dimension*, Cambridge University Press, 2015, Theorem 5.4) under standard Lean axioms:
a finite Borel measure $\mu$ on a $d$-dimensional real inner product space $E$ ($d \in \mathbb{N}$,
in particular $d \ge 1$) whose Fourier--Stieltjes transform $\widehat{\mu}$ satisfies
$\int_E |\widehat{\mu}(\xi)|^2 \|\xi\|^t\,\mathrm{d}\xi < \infty$ for some $t > d$ is
absolutely continuous with respect to Lebesgue--Haar measure and admits a continuous, bounded,
nonnegative density given explicitly by Fourier inversion.

## Main definitions

* `PaperLib.Fourier.fourierStieltjes`: the $2\pi$-normalized Fourier--Stieltjes transform
  `∫ x, exp (-2πi ⟪ξ, x⟫) ∂μ` on any real inner product space `E`, bridged to
  `MeasureTheory.charFun`.
* `PaperLib.Fourier.fourierInversionDensity`: the real-valued Fourier inversion density
  `(𝓕⁻ (fourierStieltjes μ) x).re` on a finite-dimensional real inner product space `E`.
* `PaperLib.Fourier.gaussianKernel` and `PaperLib.Fourier.gaussianMollification`: the normalized
  Gaussian kernel `c ^ (d / 2) * exp (-π * c * ‖z‖ ^ 2)` and its convolution
  `∫ y, k_c (x - y) ∂μ`.
* `PaperLib.Fourier.gaussianDensityMeasure`: the normalized Gaussian probability measure
  `exp (-π ‖x‖^2) dx` on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `PaperLib.Fourier.tendsto_gaussianMollification`,
  `PaperLib.Fourier.ofReal_fourierInversionDensity_eq_fourierInv`,
  `PaperLib.Fourier.continuous_fourierInversionDensity`,
  `PaperLib.Fourier.integrable_fourierInversionDensity`: Gaussian mollification identity and
  $L^1$/continuity regularity of `fourierInversionDensity μ` when `fourierStieltjes μ ∈ L^1`.
* `PaperLib.Fourier.eq_withDensity_fourierInversionDensity_of_integrable`,
  `PaperLib.Fourier.integral_fourierInversionDensity_eq`,
  `PaperLib.Fourier.absolutelyContinuous_volume_of_integrable_fourierStieltjes`: $L^1$ Fourier
  inversion representation `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f_μ x))` and
  `μ ≪ volume`.
* `PaperLib.Fourier.eq_withDensity_fourierInversionDensity_of_integrable_charFun`,
  `PaperLib.Fourier.absolutelyContinuous_volume_of_integrable_charFun`: angular
  characteristic-function (`charFun μ`) form of $L^1$ inversion.
* `PaperLib.Fourier.integrableOn_norm_rpow_neg_compl_closedBall`,
  `PaperLib.Fourier.setIntegral_norm_rpow_neg_compl_closedBall_le`,
  `PaperLib.Fourier.integrable_fourierStieltjes_of_integrable_weighted_l2`,
  `PaperLib.Fourier.integral_norm_fourierStieltjes_le_of_weighted_l2`: exterior `‖ξ‖ ^ (-t)`
  integrability and Cauchy--Schwarz $L^1$ bound from weighted $L^2$ Fourier energy.
* `PaperLib.Fourier.mattila_continuous_bounded_density_of_weighted_l2`,
  `PaperLib.Fourier.mattila_absolutelyContinuous_of_weighted_l2`,
  `PaperLib.Fourier.mattila_of_weighted_l2_lintegral`,
  `PaperLib.Fourier.mattila_of_weighted_l2_charFun`,
  `PaperLib.Fourier.mattila_euclideanSpace_of_weighted_l2`: Mattila Theorem 5.4.
* `PaperLib.Fourier.isProbabilityMeasure_gaussianDensity`,
  `PaperLib.Fourier.integrable_weighted_l2_gaussianDensity`,
  `PaperLib.Fourier.not_absolutelyContinuous_dirac_volume`,
  `PaperLib.Fourier.lintegral_weighted_l2_dirac_eq_top`,
  `PaperLib.Fourier.memLp_two_fourierStieltjes_unitCube`,
  `PaperLib.Fourier.not_exists_continuous_density_unitCube`: non-vacuity and sharpness witnesses.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Studies in Advanced Mathematics
  150, Cambridge University Press, 2015, Theorem 5.4, DOI `10.1017/CBO9781316227619`.
-/

public section

noncomputable section

open Filter MeasureTheory Module Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace

namespace PaperLib.Fourier

/-! ### 1. Measure Fourier--Stieltjes Transform and Inversion Density -/

section FourierDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The `2π`-normalized Fourier--Stieltjes transform of a Borel measure `μ` on a real inner
product space `E`: `fourierStieltjes μ ξ = ∫ x, exp (-2πi ⟪ξ, x⟫) ∂μ`. -/
def fourierStieltjes (μ : Measure E) (ξ : E) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μ

/-- Definitional unfolding of `PaperLib.Fourier.fourierStieltjes`. -/
theorem fourierStieltjes_def (μ : Measure E) (ξ : E) :
    fourierStieltjes μ ξ =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μ := by
  rfl

/-- Relating `fourierStieltjes μ` to Mathlib's angular characteristic function `charFun μ`. -/
theorem fourierStieltjes_eq_charFun (μ : Measure E) (ξ : E) :
    fourierStieltjes μ ξ = charFun μ (-(2 * Real.pi) • ξ) := by
  rw [fourierStieltjes_def, charFun_apply]
  refine integral_congr_ae (ae_of_all μ fun x ↦ congr_arg Complex.exp ?_)
  simp only [inner_smul_right, real_inner_comm x ξ]
  push_cast
  ring

/-- Expressing Mathlib's `charFun μ` in terms of `fourierStieltjes μ`. -/
theorem charFun_eq_fourierStieltjes (μ : Measure E) (η : E) :
    charFun μ η = fourierStieltjes μ (-(2 * Real.pi)⁻¹ • η) := by
  rw [fourierStieltjes_eq_charFun, smul_smul]
  have h1 : -(2 * Real.pi) * -(2 * Real.pi)⁻¹ = 1 := by field_simp [Real.pi_ne_zero]
  rw [h1, one_smul]

/-- Uniform bound `‖fourierStieltjes μ ξ‖ ≤ μ.real Set.univ`. -/
theorem norm_fourierStieltjes_le (μ : Measure E) (ξ : E) :
    ‖fourierStieltjes μ ξ‖ ≤ μ.real Set.univ := by
  rw [fourierStieltjes_eq_charFun]
  exact norm_charFun_le _

/-- Continuity of `fourierStieltjes μ` for any finite Borel measure `μ`. -/
@[fun_prop]
theorem continuous_fourierStieltjes [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (fourierStieltjes μ) := by
  unfold fourierStieltjes
  refine continuous_of_dominated (fun ξ ↦ ?_) (fun ξ ↦ ae_of_all μ fun x ↦ ?_)
    (integrable_const (1 : ℝ)) (ae_of_all μ fun x ↦ by fun_prop)
  · exact (by fun_prop : Continuous fun x : E ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))).aestronglyMeasurable
  · have harg : -(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The Fourier inversion density of a Borel measure `μ` on a finite-dimensional real inner
product space `E`: `fourierInversionDensity μ x = (𝓕⁻ (fourierStieltjes μ) x).re`. -/
def fourierInversionDensity (μ : Measure E) (x : E) : ℝ :=
  (𝓕⁻ (fourierStieltjes μ) x).re

/-- Definitional unfolding of `PaperLib.Fourier.fourierInversionDensity`. -/
theorem fourierInversionDensity_def (μ : Measure E) (x : E) :
    fourierInversionDensity μ x = (𝓕⁻ (fourierStieltjes μ) x).re := by
  rfl

end FourierDensity

/-! ### 2. Gaussian Mollification and $L^1$ Inversion -/

section GaussianKernel

/-- Normalized Gaussian kernel `k_c(z) = c ^ (d / 2) * exp (-π * c * ‖z‖ ^ 2)` on a
real inner product space `E` of dimension `d = Module.finrank ℝ E`. -/
def gaussianKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (z : E) : ℝ :=
  c ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-Real.pi * c * ‖z‖ ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definitional unfolding of `PaperLib.Fourier.gaussianKernel`. -/
theorem gaussianKernel_def (c : ℝ) (z : E) :
    gaussianKernel E c z =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-Real.pi * c * ‖z‖ ^ 2) := by
  rfl

/-- Positivity of `gaussianKernel E c z` for `c > 0`. -/
theorem gaussianKernel_pos {c : ℝ} (hc : 0 < c) (z : E) : 0 < gaussianKernel E c z := by
  rw [gaussianKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos hc _) (Real.exp_pos _)

private lemma gaussianKernel_nonneg {c : ℝ} (hc : 0 ≤ c) (z : E) :
    0 ≤ gaussianKernel E c z := by
  rw [gaussianKernel_def]
  exact mul_nonneg (Real.rpow_nonneg hc _) (Real.exp_pos _).le

private lemma gaussianKernel_le {c : ℝ} (hc : 0 ≤ c) (z : E) :
    gaussianKernel E c z ≤ c ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  rw [gaussianKernel_def]
  have hexp : Real.exp (-Real.pi * c * ‖z‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [mul_nonneg (mul_nonneg Real.pi_pos.le hc) (sq_nonneg ‖z‖)]
  calc c ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-Real.pi * c * ‖z‖ ^ 2)
      ≤ c ^ ((Module.finrank ℝ E : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hc _)
    _ = c ^ ((Module.finrank ℝ E : ℝ) / 2) := mul_one _

@[fun_prop]
private lemma continuous_gaussianKernel (c : ℝ) : Continuous (gaussianKernel E c) := by
  unfold gaussianKernel
  fun_prop

end GaussianKernel

section GaussianMollification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Gaussian mollification `f_c(x) = ∫ y, gaussianKernel E c (x - y) ∂μ` of a Borel measure `μ`. -/
def gaussianMollification (μ : Measure E) (c : ℝ) (x : E) : ℝ :=
  ∫ y, gaussianKernel E c (x - y) ∂μ

/-- Definitional unfolding of `PaperLib.Fourier.gaussianMollification`. -/
theorem gaussianMollification_def (μ : Measure E) (c : ℝ) (x : E) :
    gaussianMollification μ c x = ∫ y, gaussianKernel E c (x - y) ∂μ := by
  rfl

/-- Nonnegativity of `gaussianMollification μ c` for `c > 0`. -/
theorem gaussianMollification_nonneg (μ : Measure E) {c : ℝ} (hc : 0 < c) (x : E) :
    0 ≤ gaussianMollification μ c x :=
  integral_nonneg fun y ↦ (gaussianKernel_pos hc (x - y)).le

/-- Pointwise upper bound `gaussianMollification μ c x ≤ c ^ (d / 2) * μ.real Set.univ`. -/
theorem gaussianMollification_le (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c)
    (x : E) :
    gaussianMollification μ c x ≤ c ^ ((Module.finrank ℝ E : ℝ) / 2) * μ.real Set.univ := by
  rw [gaussianMollification_def]
  calc ∫ y, gaussianKernel E c (x - y) ∂μ
      ≤ ∫ _ : E, c ^ ((Module.finrank ℝ E : ℝ) / 2) ∂μ :=
        integral_mono_of_nonneg (ae_of_all μ fun y ↦ (gaussianKernel_pos hc _).le)
          (integrable_const _) (ae_of_all μ fun y ↦ gaussianKernel_le hc.le _)
    _ = c ^ ((Module.finrank ℝ E : ℝ) / 2) * μ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

variable [BorelSpace E]

/-- Continuity of `gaussianMollification μ c` for `c > 0` and any finite Borel measure `μ`. -/
@[fun_prop]
theorem continuous_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) : Continuous (gaussianMollification μ c) := by
  unfold gaussianMollification
  have hcont : ∀ y : E, Continuous (fun x : E ↦ gaussianKernel E c (x - y)) := fun y ↦
    (continuous_gaussianKernel c).comp (continuous_id.sub continuous_const)
  have hmeas : ∀ x : E, AEStronglyMeasurable (fun y : E ↦ gaussianKernel E c (x - y)) μ :=
    fun _ ↦ ((continuous_gaussianKernel c).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine continuous_of_dominated hmeas (fun x ↦ ae_of_all μ fun y ↦ ?_)
    (integrable_const (c ^ ((Module.finrank ℝ E : ℝ) / 2))) (ae_of_all μ hcont)
  rw [Real.norm_of_nonneg (gaussianKernel_nonneg hc.le _)]
  exact gaussianKernel_le hc.le _

/-- Borel measurability of `gaussianMollification μ c` for `c > 0` and finite `μ`. -/
@[fun_prop]
theorem measurable_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) : Measurable (gaussianMollification μ c) :=
  (continuous_gaussianMollification μ hc).measurable

variable [FiniteDimensional ℝ E]

private lemma integrable_rexp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E ↦ Real.exp (-b * ‖v‖ ^ 2)) := by
  have hbC : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hbC 0 0).norm.congr
    (ae_of_all volume fun v ↦ ?_)
  dsimp only
  have h1 : -(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * (⟪(0 : E), v⟫_ℝ : ℂ) =
      ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_exp_ofReal]

/-- Unit integral `∫ w, gaussianKernel E c w = 1` for `c > 0`. -/
theorem integral_gaussianKernel {c : ℝ} (hc : 0 < c) : ∫ w : E, gaussianKernel E c w = 1 := by
  simp only [gaussianKernel_def, integral_const_mul]
  have hint : ∫ w : E, Real.exp (-Real.pi * c * ‖w‖ ^ 2) =
      (Real.pi / (Real.pi * c)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    simpa [neg_mul] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E)
      (mul_pos Real.pi_pos hc)
  have hdiv : Real.pi / (Real.pi * c) = c⁻¹ := by field_simp [Real.pi_ne_zero, hc.ne']
  rw [hint, hdiv, Real.inv_rpow hc.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne']

/-- Fourier representation of `gaussianKernel E c z` for `c > 0`. -/
theorem ofReal_gaussianKernel_eq_fourier {c : ℝ} (hc : 0 < c) (z : E) :
    (gaussianKernel E c z : ℂ) =
      ∫ ξ : E, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪z, ξ⟫_ℝ : ℂ)) *
        Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  have hb : (0 : ℝ) < (Real.pi / c : ℂ).re := by
    simp only [Complex.div_ofReal_re, Complex.ofReal_re]
    exact div_pos Real.pi_pos hc
  have hfg := fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi / c : ℂ)) hb z
  rw [Real.fourier_eq'] at hfg
  have hLHS :
      (∫ ξ : E, Complex.exp ((↑(-2 * Real.pi * ⟪ξ, z⟫_ℝ)) * Complex.I) •
        Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2)) =
      ∫ ξ : E, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪z, ξ⟫_ℝ : ℂ)) *
        Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    refine integral_congr_ae (ae_of_all volume fun ξ ↦ ?_)
    simp only [smul_eq_mul]
    congr 2
    rw [real_inner_comm ξ z]
    push_cast
    ring
  rw [hLHS] at hfg
  rw [hfg, gaussianKernel_def]
  have hdiv : (Real.pi : ℂ) / ((Real.pi : ℂ) / (c : ℂ)) = (c : ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hc.ne']
  have hpow : (c : ℂ) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      ((c ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((Module.finrank ℝ E : ℂ) / 2) =
        (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hc.le]
  have hexp_arg : -(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / ((Real.pi : ℂ) / (c : ℂ)) =
      ((-Real.pi * c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hc.ne']
    push_cast; ring
  rw [hdiv, hpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma lintegral_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) :
    ∫⁻ x : E, ENNReal.ofReal (gaussianMollification μ c x) = μ Set.univ := by
  have h2 : ∀ x : E, ENNReal.ofReal (gaussianMollification μ c x) =
      ∫⁻ y : E, ENNReal.ofReal (gaussianKernel E c (x - y)) ∂μ := fun x ↦ by
    have hint : Integrable (fun y : E ↦ gaussianKernel E c (x - y)) μ :=
      Integrable.of_bound ((continuous_gaussianKernel c).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
        (c ^ ((Module.finrank ℝ E : ℝ) / 2))
        (ae_of_all μ fun y ↦ by
          rw [Real.norm_of_nonneg (gaussianKernel_nonneg hc.le _)]
          exact gaussianKernel_le hc.le _)
    rw [gaussianMollification_def,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ fun y ↦ (gaussianKernel_pos hc _).le)]
  simp_rw [h2]
  have hmeas_prod :
      Measurable (fun p : E × E ↦ ENNReal.ofReal (gaussianKernel E c (p.fst - p.snd))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_gaussianKernel c).measurable.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hinner : ∀ y : E, ∫⁻ x : E, ENNReal.ofReal (gaussianKernel E c (x - y)) = 1 := fun y ↦ by
    have htrans : ∫⁻ x : E, ENNReal.ofReal (gaussianKernel E c (x - y)) =
        ∫⁻ w : E, ENNReal.ofReal (gaussianKernel E c w) := by
      simpa [sub_eq_add_neg] using
        lintegral_add_right_eq_self (fun w : E ↦ ENNReal.ofReal (gaussianKernel E c w)) (-y)
    have hker : gaussianKernel E c = fun w ↦
        c ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-Real.pi * c * ‖w‖ ^ 2) := rfl
    have hint_w : Integrable (gaussianKernel E c) := by
      rw [hker]
      simpa only [neg_mul] using
        (integrable_rexp_neg_mul_sq_norm (E := E) (mul_pos Real.pi_pos hc)).const_mul _
    rw [htrans, ← ofReal_integral_eq_lintegral_ofReal hint_w
      (ae_of_all volume fun w ↦ (gaussianKernel_pos hc w).le),
      integral_gaussianKernel hc, ENNReal.ofReal_one]
  simp_rw [hinner, lintegral_one]

/-- Integrability of `gaussianMollification μ c` on `E` for `c > 0`. -/
theorem integrable_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) : Integrable (gaussianMollification μ c) := by
  refine ⟨(measurable_gaussianMollification μ hc).aestronglyMeasurable (μ := volume), ?_⟩
  have h_enorm : ∀ x : E, ‖gaussianMollification μ c x‖ₑ =
      ENNReal.ofReal (gaussianMollification μ c x) := fun x ↦
    Real.eNorm_of_nonneg (gaussianMollification_nonneg μ hc x)
  rw [HasFiniteIntegral]
  simp_rw [h_enorm, lintegral_gaussianMollification μ hc]
  exact measure_lt_top μ Set.univ

/-- Total mass identity `∫ x, gaussianMollification μ c x = μ.real Set.univ` for `c > 0`. -/
theorem integral_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) : ∫ x : E, gaussianMollification μ c x = μ.real Set.univ := by
  rw [← ENNReal.toReal_ofReal (integral_nonneg (gaussianMollification_nonneg μ hc)),
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianMollification μ hc)
      (ae_of_all volume (gaussianMollification_nonneg μ hc)),
    lintegral_gaussianMollification μ hc, Measure.real]

/-- Spectral (Fubini) identity expressing `gaussianMollification μ c x` as a Gaussian-damped
Fourier inversion integral of `fourierStieltjes μ`. -/
theorem ofReal_gaussianMollification_eq (μ : Measure E) [IsFiniteMeasure μ] {c : ℝ}
    (hc : 0 < c) (x : E) :
    (gaussianMollification μ c x : ℂ) =
      ∫ ξ : E, fourierStieltjes μ ξ *
        Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
        Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  rw [gaussianMollification_def]
  change Complex.ofRealLI (∫ y, gaussianKernel E c (x - y) ∂μ) = _
  rw [← Complex.ofRealLI.integral_comp_comm]
  let F : E → E → ℂ := fun y ξ ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, y⟫_ℝ : ℂ)) *
      Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2)
  have hF_y : ∀ y : E, Complex.ofRealLI (gaussianKernel E c (x - y)) = ∫ ξ : E, F y ξ := fun y ↦ by
    have hsymm : gaussianKernel E c (x - y) = gaussianKernel E c (y - x) := by
      simp only [gaussianKernel_def, norm_sub_rev]
    change (gaussianKernel E c (x - y) : ℂ) = ∫ ξ : E, F y ξ
    rw [hsymm, ofReal_gaussianKernel_eq_fourier hc (y - x)]
    refine integral_congr_ae (ae_of_all volume fun ξ ↦ ?_)
    simp only [F]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    simp only [inner_sub_left, real_inner_comm y ξ, real_inner_comm x ξ]
    push_cast
    ring
  simp_rw [hF_y]
  have hb : (0 : ℝ) < (Real.pi / c : ℂ).re := by
    simp only [Complex.div_ofReal_re, Complex.ofReal_re]
    exact div_pos Real.pi_pos hc
  have hgauss_int : Integrable (fun ξ : E ↦ Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb 0 0
  have hF_cont : Continuous (Function.uncurry F) := by unfold Function.uncurry; fun_prop
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine Integrable.mono' (hgauss_int.norm.comp_snd (μ := μ))
      hF_cont.aestronglyMeasurable (ae_of_all (μ.prod volume) fun p ↦ ?_)
    simp only [Function.uncurry, F, norm_mul]
    rw [show ‖Complex.exp (2 * Real.pi * Complex.I * (⟪p.snd, x⟫_ℝ : ℂ))‖ = 1 by
        rw [show 2 * Real.pi * Complex.I * (⟪p.snd, x⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪p.snd, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I],
      show ‖Complex.exp (-(2 * Real.pi * Complex.I) * (⟪p.snd, p.fst⟫_ℝ : ℂ))‖ = 1 by
        rw [show -(2 * Real.pi * Complex.I) * (⟪p.snd, p.fst⟫_ℝ : ℂ) =
          ((-2 * Real.pi * ⟪p.snd, p.fst⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I],
      one_mul, one_mul]
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all volume fun ξ ↦ ?_)
  have hfactor : (fun y : E ↦ F y ξ) = fun y : E ↦
      (Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
        Complex.exp (-(Real.pi / c : ℂ) * (‖ξ‖ : ℂ) ^ 2)) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, y⟫_ℝ : ℂ)) := by ext y; simp only [F]; ring
  dsimp only; rw [hfactor, integral_const_mul, ← fourierStieltjes_def]; ring

/-- Pointwise convergence of the Gaussian mollifications `f_n(x)` to `𝓕⁻ (fourierStieltjes μ) x`
in `ℂ` when `fourierStieltjes μ` is integrable. -/
theorem tendsto_ofReal_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) (x : E) :
    Tendsto (fun n : ℕ ↦ (gaussianMollification μ n x : ℂ)) atTop
      (𝓝 (𝓕⁻ (fourierStieltjes μ) x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let G : ℕ → E → ℂ := fun n ξ ↦
    fourierStieltjes μ ξ * Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
      Complex.exp (-(Real.pi / ((n + 1 : ℕ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2)
  have h_eq : (fun n : ℕ ↦ (gaussianMollification μ (n + 1 : ℕ) x : ℂ)) =
      fun n : ℕ ↦ ∫ ξ : E, G n ξ :=
    funext fun n ↦ ofReal_gaussianMollification_eq μ (by positivity : (0 : ℝ) < (n + 1 : ℕ)) x
  have hinv_eq : 𝓕⁻ (fourierStieltjes μ) x =
      ∫ ξ : E, fourierStieltjes μ ξ * Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all volume fun ξ ↦ ?_)
    simp only [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  rw [h_eq, hinv_eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖fourierStieltjes μ ξ‖) ?_ hμ.norm ?_ ?_
  · exact fun _ ↦ ((continuous_fourierStieltjes μ).mul (by fun_prop) |>.mul
      (by fun_prop)).aestronglyMeasurable
  · refine fun n ↦ ae_of_all volume fun ξ ↦ ?_
    simp only [G, norm_mul]
    rw [show ‖Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 by
      rw [show 2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ) =
        ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I], mul_one]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [show -(Real.pi / ((n + 1 : ℕ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 =
        ((-(Real.pi / (n + 1 : ℕ)) * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    linarith [show 0 ≤ (Real.pi / (n + 1 : ℕ)) * ‖ξ‖ ^ 2 by positivity]
  · refine ae_of_all volume fun ξ ↦ ?_
    have h0r : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Complex.ofReal_inv] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0r
    have harg : Tendsto (fun n : ℕ ↦ -(Real.pi / ((n + 1 : ℕ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2)
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul h0).neg.mul tendsto_const_nhds
    have hlim : Tendsto
        (fun n : ℕ ↦ Complex.exp (-(Real.pi / ((n + 1 : ℕ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp harg
    simpa [G] using tendsto_const_nhds.mul hlim

/-- Pointwise convergence `gaussianMollification μ n x → fourierInversionDensity μ x`. -/
theorem tendsto_gaussianMollification (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) (x : E) :
    Tendsto (fun n : ℕ ↦ gaussianMollification μ n x) atTop (𝓝 (fourierInversionDensity μ x)) := by
  change Tendsto (fun n : ℕ ↦ ((gaussianMollification μ n x : ℂ)).re) atTop
    (𝓝 (𝓕⁻ (fourierStieltjes μ) x).re)
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_ofReal_gaussianMollification μ hμ x)

/-- When `fourierStieltjes μ` is integrable, the inverse Fourier integral `𝓕⁻ (fourierStieltjes μ)`
is purely real and equals `(fourierInversionDensity μ x : ℂ)` at every point `x : E`. -/
theorem ofReal_fourierInversionDensity_eq_fourierInv (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) (x : E) :
    (fourierInversionDensity μ x : ℂ) = 𝓕⁻ (fourierStieltjes μ) x := by
  have him : (𝓕⁻ (fourierStieltjes μ) x).im = 0 := by
    have ht := Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_ofReal_gaussianMollification μ hμ x)
    have hconst : (fun n : ℕ ↦ ((gaussianMollification μ n x : ℂ)).im) = fun _ ↦ (0 : ℝ) := by
      ext n; simp
    change Tendsto (fun n : ℕ ↦ ((gaussianMollification μ n x : ℂ)).im) atTop
      (𝓝 (𝓕⁻ (fourierStieltjes μ) x).im) at ht
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact Complex.ext (by simp [fourierInversionDensity_def]) (by simp [him])

/-- Nonnegativity of `fourierInversionDensity μ` when `fourierStieltjes μ ∈ L¹`. -/
theorem fourierInversionDensity_nonneg (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) (x : E) :
    0 ≤ fourierInversionDensity μ x := by
  refine ge_of_tendsto (tendsto_gaussianMollification μ hμ x) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact gaussianMollification_nonneg μ (Nat.cast_pos.mpr hn) x

/-- Pointwise bound `fourierInversionDensity μ x ≤ ∫ ξ, ‖fourierStieltjes μ ξ‖`. -/
theorem fourierInversionDensity_le_integral_norm (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) (x : E) :
    fourierInversionDensity μ x ≤ ∫ ξ : E, ‖fourierStieltjes μ ξ‖ := by
  have h1 : fourierInversionDensity μ x = ‖𝓕⁻ (fourierStieltjes μ) x‖ := by
    rw [← ofReal_fourierInversionDensity_eq_fourierInv μ hμ x, Complex.norm_real,
      Real.norm_of_nonneg (fourierInversionDensity_nonneg μ hμ x)]
  rw [h1, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm (fourierStieltjes μ) (-x)

/-- Continuity of `fourierInversionDensity μ` when `fourierStieltjes μ ∈ L¹`. -/
@[fun_prop]
theorem continuous_fourierInversionDensity (μ : Measure E) (hμ : Integrable (fourierStieltjes μ)) :
    Continuous (fourierInversionDensity μ) := by
  unfold fourierInversionDensity
  have hcont : Continuous (𝓕⁻ (fourierStieltjes μ)) := by
    have h_eq : 𝓕⁻ (fourierStieltjes μ) = fun x ↦ 𝓕 (fourierStieltjes μ) (-x) :=
      funext (Real.fourierInv_eq_fourier_neg (fourierStieltjes μ))
    rw [h_eq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hμ).comp continuous_neg
  exact Complex.continuous_re.comp hcont

private lemma lintegral_fourierInversionDensity_le (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) :
    ∫⁻ x : E, ENNReal.ofReal (fourierInversionDensity μ x) ≤ μ Set.univ := by
  have hlim : ∀ x : E, ENNReal.ofReal (fourierInversionDensity μ x) =
      liminf (fun n : ℕ ↦ ENNReal.ofReal (gaussianMollification μ (n + 1 : ℕ) x)) atTop := fun x ↦
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_gaussianMollification μ hμ x).comp (tendsto_add_atTop_nat 1))).liminf_eq.symm
  have hmeas_n : ∀ n : ℕ,
      Measurable (fun x : E ↦ ENNReal.ofReal (gaussianMollification μ (n + 1 : ℕ) x)) :=
    fun n ↦ ENNReal.measurable_ofReal.comp
      (measurable_gaussianMollification μ (by positivity : (0 : ℝ) < (n + 1 : ℕ)))
  calc ∫⁻ x : E, ENNReal.ofReal (fourierInversionDensity μ x)
      = ∫⁻ x : E, liminf (fun n : ℕ ↦ ENNReal.ofReal (gaussianMollification μ (n + 1 : ℕ) x))
          atTop := by simp_rw [hlim]
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x : E, ENNReal.ofReal (gaussianMollification μ (n + 1 : ℕ) x))
          atTop := lintegral_liminf_le hmeas_n
    _ ≤ liminf (fun _ : ℕ ↦ μ Set.univ) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        rw [lintegral_gaussianMollification μ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    _ = μ Set.univ := liminf_const _

/-- Integrability of `fourierInversionDensity μ` when `fourierStieltjes μ ∈ L¹`. -/
theorem integrable_fourierInversionDensity (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) :
    Integrable (fourierInversionDensity μ) := by
  refine ⟨(continuous_fourierInversionDensity μ hμ).aestronglyMeasurable (μ := volume), ?_⟩
  have h_enorm : ∀ x : E, ‖fourierInversionDensity μ x‖ₑ =
      ENNReal.ofReal (fourierInversionDensity μ x) := fun x ↦
    Real.eNorm_of_nonneg (fourierInversionDensity_nonneg μ hμ x)
  rw [HasFiniteIntegral]
  simp_rw [h_enorm]
  exact (lintegral_fourierInversionDensity_le μ hμ).trans_lt (measure_lt_top μ Set.univ)

/-- Integral upper bound `∫ x, fourierInversionDensity μ x ≤ μ.real Set.univ` when
`fourierStieltjes μ ∈ L¹`. -/
theorem integral_fourierInversionDensity_le (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) :
    ∫ x : E, fourierInversionDensity μ x ≤ μ.real Set.univ := by
  rw [← ENNReal.toReal_ofReal (integral_nonneg (fourierInversionDensity_nonneg μ hμ)),
    ofReal_integral_eq_lintegral_ofReal (integrable_fourierInversionDensity μ hμ)
      (ae_of_all volume (fourierInversionDensity_nonneg μ hμ))]
  exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (lintegral_fourierInversionDensity_le μ hμ)

/-- **$L^1$ Fourier Inversion for Finite Borel Measures**: if `μ` is a finite Borel measure on `E`
and `fourierStieltjes μ` is integrable, then
`μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x))`. -/
theorem eq_withDensity_fourierInversionDensity_of_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) :
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) := by
  let ν : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x))
  have hf_int := integrable_fourierInversionDensity μ hμ
  have hν_fin : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all volume (fourierInversionDensity_nonneg μ hμ))]
    exact ENNReal.ofReal_ne_top
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) :=
    ENNReal.measurable_ofReal.comp (continuous_fourierInversionDensity μ hμ).measurable
  have hFS_eq : fourierStieltjes ν = fourierStieltjes μ := by
    ext ξ
    rw [fourierStieltjes_def, integral_withDensity_eq_integral_toReal_smul hf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_integrand : (fun x : E ↦
        (ENNReal.ofReal (fourierInversionDensity μ x)).toReal •
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))) =
        fun x : E ↦ Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ)) * Complex.I) •
          𝓕⁻ (fourierStieltjes μ) x := by
      ext x
      rw [ENNReal.toReal_ofReal (fourierInversionDensity_nonneg μ hμ x), Complex.real_smul,
        ofReal_fourierInversionDensity_eq_fourierInv μ hμ x, smul_eq_mul, mul_comm]
      congr 2; rw [real_inner_comm x ξ]; push_cast; ring
    rw [h_integrand, ← Real.fourier_eq' (𝓕⁻ (fourierStieltjes μ)) ξ]
    have hF_int : Integrable (𝓕 (fourierStieltjes μ)) := by
      have h_eq : 𝓕 (fourierStieltjes μ) = fun x ↦ (fourierInversionDensity μ (-x) : ℂ) := by
        ext x
        rw [ofReal_fourierInversionDensity_eq_fourierInv μ hμ (-x), Real.fourierInv_eq_fourier_neg,
          neg_neg]
      rw [h_eq]
      exact (hf_int.comp_neg).ofReal
    exact congr_fun ((continuous_fourierStieltjes μ).fourier_fourierInv_eq hμ hF_int) ξ
  have hchar : charFun ν = charFun μ := by
    ext η; rw [charFun_eq_fourierStieltjes ν η, charFun_eq_fourierStieltjes μ η, hFS_eq]
  exact (Measure.ext_of_charFun hchar).symm

/-- Total integral equality `∫ x, fourierInversionDensity μ x = μ.real Set.univ` when
`fourierStieltjes μ ∈ L¹`. -/
theorem integral_fourierInversionDensity_eq (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : Integrable (fourierStieltjes μ)) :
    ∫ x : E, fourierInversionDensity μ x = μ.real Set.univ := by
  have hmeas_eq : μ Set.univ =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x))) Set.univ := by
    rw [← eq_withDensity_fourierInversionDensity_of_integrable μ hμ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_fourierInversionDensity μ hμ)
      (ae_of_all volume (fourierInversionDensity_nonneg μ hμ))] at hmeas_eq
  have hreal := congr_arg ENNReal.toReal hmeas_eq
  rw [ENNReal.toReal_ofReal (integral_nonneg (fourierInversionDensity_nonneg μ hμ))] at hreal
  exact hreal.symm

/-- Absolute continuity `μ ≪ volume` whenever `fourierStieltjes μ` is integrable. -/
theorem absolutelyContinuous_volume_of_integrable_fourierStieltjes (μ : Measure E)
    [IsFiniteMeasure μ] (hμ : Integrable (fourierStieltjes μ)) :
    μ ≪ volume := by
  rw [eq_withDensity_fourierInversionDensity_of_integrable μ hμ]
  exact withDensity_absolutelyContinuous _ _

/-- Equivalence of integrability between `fourierStieltjes μ` and `charFun μ`. -/
theorem integrable_fourierStieltjes_of_integrable_charFun (μ : Measure E)
    (hφ : Integrable (charFun μ)) : Integrable (fourierStieltjes μ) := by
  have h_eq : fourierStieltjes μ = fun ξ ↦ charFun μ (-(2 * Real.pi) • ξ) :=
    funext (fourierStieltjes_eq_charFun μ)
  rw [h_eq]
  have hne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  exact (integrable_comp_smul_iff volume (charFun μ) hne).mpr hφ

/-- Scaling relation `∫ ξ, ‖fourierStieltjes μ ξ‖ = (2π) ^ (-d) * ∫ η, ‖charFun μ η‖`. -/
theorem integral_norm_fourierStieltjes_eq_charFun (μ : Measure E) :
    ∫ ξ : E, ‖fourierStieltjes μ ξ‖ =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ η : E, ‖charFun μ η‖ := by
  have h_eq : (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖) =
      fun ξ ↦ ‖charFun μ (-(2 * Real.pi) • ξ)‖ := funext fun ξ ↦ by
    rw [fourierStieltjes_eq_charFun]
  rw [h_eq, Measure.integral_comp_smul volume (fun η : E ↦ ‖charFun μ η‖) (-(2 * Real.pi))]
  simp only [smul_eq_mul]
  congr 1
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos),
    ← Real.rpow_natCast, ← Real.rpow_neg (mul_pos two_pos Real.pi_pos).le]

/-- Expressing `fourierInversionDensity μ` directly in terms of Mathlib's `charFun μ`. -/
theorem fourierInversionDensity_eq_charFun (μ : Measure E) (x : E) :
    fourierInversionDensity μ x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        (∫ η : E, charFun μ η * Complex.exp (-(Complex.I * (⟪x, η⟫_ℝ : ℂ)))).re := by
  rw [fourierInversionDensity_def, Real.fourierInv_eq']
  have h_eq : (fun ξ : E ↦ Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫_ℝ)) * Complex.I) •
      fourierStieltjes μ ξ) =
      fun ξ : E ↦ (fun η : E ↦ charFun μ η * Complex.exp (-(Complex.I * (⟪x, η⟫_ℝ : ℂ))))
        (-(2 * Real.pi) • ξ) := by
    ext ξ
    rw [smul_eq_mul, mul_comm, fourierStieltjes_eq_charFun]
    congr 2; simp only [inner_smul_right, real_inner_comm ξ x]; push_cast; ring
  rw [h_eq, Measure.integral_comp_smul volume
    (fun η : E ↦ charFun μ η * Complex.exp (-(Complex.I * (⟪x, η⟫_ℝ : ℂ)))) (-(2 * Real.pi)),
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos),
    ← Real.rpow_natCast, ← Real.rpow_neg (mul_pos two_pos Real.pi_pos).le]

/-- Angular characteristic-function form of $L^1$ Fourier inversion: if `charFun μ ∈ L¹`,
then `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x))`. -/
theorem eq_withDensity_fourierInversionDensity_of_integrable_charFun (μ : Measure E)
    [IsFiniteMeasure μ] (hφ : Integrable (charFun μ)) :
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) :=
  eq_withDensity_fourierInversionDensity_of_integrable μ
    (integrable_fourierStieltjes_of_integrable_charFun μ hφ)

/-- Angular characteristic-function form of absolute continuity: `charFun μ ∈ L¹` implies
`μ ≪ volume`. -/
theorem absolutelyContinuous_volume_of_integrable_charFun (μ : Measure E) [IsFiniteMeasure μ]
    (hφ : Integrable (charFun μ)) : μ ≪ volume :=
  absolutelyContinuous_volume_of_integrable_fourierStieltjes μ
    (integrable_fourierStieltjes_of_integrable_charFun μ hφ)

end GaussianMollification

/-! ### 3. Weighted $L^2$ Fourier Integrability and Mattila Theorem 5.4 -/

section Mattila

private lemma compl_closedBall_eq_iUnion_annuli (E : Type*) [NormedAddCommGroup E] :
    (Metric.closedBall (0 : E) 1)ᶜ =
      ⋃ k : ℕ, {ξ : E | (2 : ℝ) ^ k < ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1)} := by
  ext ξ
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  constructor
  · intro hξ
    have hpow : ∃ n : ℕ, ‖ξ‖ ≤ (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, hn.le⟩
    let n := Nat.find hpow
    have hn_le : ‖ξ‖ ≤ (2 : ℝ) ^ n := Nat.find_spec hpow
    have hn_pos : 0 < n := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hn_le; linarith
    exact ⟨n - 1, lt_of_not_ge (Nat.find_min hpow (Nat.sub_lt hn_pos Nat.one_pos)),
      by rwa [Nat.sub_add_cancel hn_pos]⟩
  · rintro ⟨k, hk, _⟩
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private lemma pairwise_disjoint_annuli (E : Type*) [NormedAddCommGroup E] :
    Pairwise fun j k : ℕ ↦
      Disjoint {ξ : E | (2 : ℝ) ^ j < ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (j + 1)}
        {ξ : E | (2 : ℝ) ^ k < ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1)} := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro ξ ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h; linarith
  · have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) h; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_norm_rpow_neg_compl_closedBall_le
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t) :
    ∫⁻ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (‖ξ‖ ^ (-t)) ≤
      ENNReal.ofReal ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
        (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) := by
  let d := Module.finrank ℝ E
  let B : Set E := Metric.closedBall (0 : E) 1
  let A : ℕ → Set E := fun k ↦ {ξ : E | (2 : ℝ) ^ k < ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) - t) := Real.rpow_pos_of_pos two_pos _
  have hr_lt : (2 : ℝ) ^ ((d : ℝ) - t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr ht)
  have hB_lt_top : volume B < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hB_eq : ENNReal.ofReal (volume.real B) = volume B := ENNReal.ofReal_toReal hB_lt_top.ne
  rw [compl_closedBall_eq_iUnion_annuli E, lintegral_iUnion hA_meas (pairwise_disjoint_annuli E)]
  have hterm : ∀ k : ℕ,
      ∫⁻ ξ in A k, ENNReal.ofReal (‖ξ‖ ^ (-t)) ≤
        ENNReal.ofReal (2 ^ d * volume.real B) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - t))) ^ k := by
    intro k
    have hpt : ∀ ξ ∈ A k, ENNReal.ofReal (‖ξ‖ ^ (-t)) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) :=
      fun ξ ⟨hlo, _⟩ ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (pow_pos two_pos k) hlo.le (neg_nonpos.mpr ht_pos.le))
    calc ∫⁻ ξ in A k, ENNReal.ofReal (‖ξ‖ ^ (-t))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) := setLIntegral_mono' (hA_meas k) hpt
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) * volume (A k) := setLIntegral_const (A k) _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) *
            volume (Metric.closedBall (0 : E) ((2 : ℝ) ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (measure_mono fun ξ ⟨_, hhi⟩ ↦ by
            simpa [Metric.mem_closedBall, dist_zero_right] using hhi) (by positivity)
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t)) *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d) * volume B) := by
          rw [Measure.addHaar_closedBall' volume (0 : E) (pow_nonneg two_pos.le (k + 1))]
      _ = ENNReal.ofReal (2 ^ d * volume.real B) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - t))) ^ k := by
          rw [← hB_eq, ← ENNReal.ofReal_pow hr_pos.le k, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg two_pos.le k) _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (((2 : ℝ) ^ k) ^ (-t)) = (2 : ℝ) ^ (-(k : ℝ) * t) by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]; ring_nf,
            show (((2 : ℝ) ^ (k + 1)) ^ d) = 2 ^ d * (2 : ℝ) ^ ((k : ℝ) * d) by
              rw [pow_succ', mul_pow, ← Real.rpow_natCast (2 ^ k) d, ← Real.rpow_natCast (2 : ℝ) k,
                ← Real.rpow_mul two_pos.le],
            show ((2 : ℝ) ^ ((d : ℝ) - t)) ^ k = (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) - t)) by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - t)) k, ← Real.rpow_mul two_pos.le]
              ring_nf]
          calc (2 : ℝ) ^ (-(k : ℝ) * t) * ((2 ^ d * 2 ^ ((k : ℝ) * d)) * volume.real B)
              = (2 ^ d * volume.real B) * (2 ^ ((k : ℝ) * d) * 2 ^ (-(k : ℝ) * t)) := by ring
            _ = (2 ^ d * volume.real B) * (2 ^ ((k : ℝ) * ((d : ℝ) - t))) := by
                rw [← Real.rpow_add two_pos]; congr 2; ring
  calc ∑' k : ℕ, ∫⁻ ξ in A k, ENNReal.ofReal (‖ξ‖ ^ (-t))
      ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ d * volume.real B) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - t))) ^ k := tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 ^ d * volume.real B) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - t)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 ^ d * volume.real B) / (1 - (2 : ℝ) ^ ((d : ℝ) - t))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_pos.le,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt),
          ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

/-- Exterior integrability of `‖ξ‖ ^ (-t)` on `{ξ : E | 1 < ‖ξ‖}` for `finrank ℝ E < t`. -/
theorem integrableOn_norm_rpow_neg_compl_closedBall
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t) :
    IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-t)) (Metric.closedBall (0 : E) 1)ᶜ := by
  refine ⟨(continuous_norm.measurable.pow_const (-t)).aestronglyMeasurable, ?_⟩
  have h_enorm : ∀ ξ : E, ‖‖ξ‖ ^ (-t)‖ₑ = ENNReal.ofReal (‖ξ‖ ^ (-t)) := fun ξ ↦
    Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)
  rw [HasFiniteIntegral]
  simp_rw [h_enorm]
  exact (lintegral_norm_rpow_neg_compl_closedBall_le ht).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative bound on `∫ ξ in (closedBall 0 1)ᶜ, ‖ξ‖ ^ (-t)` for `finrank ℝ E < t`. -/
theorem setIntegral_norm_rpow_neg_compl_closedBall_le
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t) :
    ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖ξ‖ ^ (-t) ≤
      (2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
        (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t)) := by
  have hint := integrableOn_norm_rpow_neg_compl_closedBall (E := E) ht
  have hnonneg : ∀ ξ : E, 0 ≤ ‖ξ‖ ^ (-t) := fun ξ ↦ Real.rpow_nonneg (norm_nonneg ξ) _
  rw [← ENNReal.toReal_ofReal (integral_nonneg hnonneg),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
  calc (∫⁻ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (‖ξ‖ ^ (-t))).toReal
      ≤ (ENNReal.ofReal ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
          (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_norm_rpow_neg_compl_closedBall_le ht)
    _ = (2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
          (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t)) := by
        refine ENNReal.toReal_ofReal (div_nonneg (by positivity) ?_)
        linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr ht)]

/-- Equivalence between Bochner integrability and finiteness of the extended Lebesgue integral
for the nonnegative continuous function `ξ ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t` (`0 ≤ t`). -/
theorem integrable_weighted_norm_sq_fourierStieltjes_iff_lintegral_lt_top
    (μ : Measure E) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ↔
      (∫⁻ ξ : E, ENNReal.ofReal (‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) < ⊤ := by
  have hcont : Continuous (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) :=
    ((continuous_fourierStieltjes μ).norm.pow 2).mul (continuous_norm.rpow_const fun _ ↦ Or.inr ht)
  have heq : ∀ ξ : E, ‖‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t‖ₑ =
      ENNReal.ofReal (‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) := fun ξ ↦
    Real.eNorm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact ⟨fun h ↦ by simpa [HasFiniteIntegral, heq] using h.hasFiniteIntegral,
    fun h ↦ ⟨hcont.aestronglyMeasurable, by simpa [HasFiniteIntegral, heq] using h⟩⟩

private lemma integrableOn_norm_fourierStieltjes_compl_closedBall
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) :
    IntegrableOn (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖) (Metric.closedBall (0 : E) 1)ᶜ ∧
      ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖fourierStieltjes μ ξ‖ ≤
        ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
          (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) ^ (1 / 2 : ℝ) *
          (∫ ξ : E, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ^ (1 / 2 : ℝ) := by
  let Bc : Set E := (Metric.closedBall (0 : E) 1)ᶜ
  let ν : Measure E := volume.restrict Bc
  let g : E → ℝ := fun ξ ↦ ‖fourierStieltjes μ ξ‖ * ‖ξ‖ ^ (t / 2)
  let h : E → ℝ := fun ξ ↦ ‖ξ‖ ^ (-t / 2)
  have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  have hg_cont : Continuous g := (continuous_fourierStieltjes μ).norm.mul
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ t / 2))
  have hh_meas : Measurable h := continuous_norm.measurable.pow_const (-t / 2)
  have hg_sq : ∀ ξ : E, g ξ ^ 2 = ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t := fun ξ ↦ by
    simp only [g, mul_pow]; congr 1
    rw [← Real.rpow_natCast (‖ξ‖ ^ (t / 2)) 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hh_sq : ∀ ξ : E, h ξ ^ 2 = ‖ξ‖ ^ (-t) := fun ξ ↦ by
    simp only [h]
    rw [← Real.rpow_natCast (‖ξ‖ ^ (-t / 2)) 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hgh : ∀ ξ ∈ Bc, ‖fourierStieltjes μ ξ‖ = g ξ * h ξ := fun ξ hξ ↦ by
    have hnorm : 1 < ‖ξ‖ := by simpa [Bc, Metric.mem_closedBall, dist_zero_right] using hξ
    simp only [g, h, mul_assoc]
    rw [← Real.rpow_add (zero_lt_one.trans hnorm), show t / 2 + -t / 2 = 0 by ring, Real.rpow_zero,
      mul_one]
  have hg_memLp : MemLp g 2 ν := by
    rw [memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
    simp_rw [hg_sq]
    exact hIt.integrableOn
  have hh_memLp : MemLp h 2 ν := by
    rw [memLp_two_iff_integrable_sq hh_meas.aestronglyMeasurable]
    simp_rw [hh_sq]
    exact integrableOn_norm_rpow_neg_compl_closedBall ht
  have hBc_meas : MeasurableSet Bc := measurableSet_closedBall.compl
  have h_int_eq : IntegrableOn (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖) Bc :=
    IntegrableOn.congr_fun (hg_memLp.integrable_mul hh_memLp) (fun ξ hξ ↦ (hgh ξ hξ).symm)
      hBc_meas
  refine ⟨h_int_eq, ?_⟩
  rw [setIntegral_congr_fun hBc_meas hgh]
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq
    (ae_of_all ν fun ξ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (ae_of_all ν fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (by simpa [ENNReal.ofReal_ofNat] using hg_memLp)
    (by simpa [ENNReal.ofReal_ofNat] using hh_memLp)
  simp only [one_div] at hcs
  have hg_int_le : (∫ ξ in Bc, g ξ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ ≤
      (∫ ξ : E, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ^ (1 / 2 : ℝ) := by
    have heq_pow : (fun ξ : E ↦ g ξ ^ (2 : ℝ)) = fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t :=
      funext fun ξ ↦ by rw [Real.rpow_two, hg_sq]
    rw [heq_pow, one_div]
    exact Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (setIntegral_le_integral hIt
        (ae_of_all volume fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
      (by positivity)
  have hh_int_le : (∫ ξ in Bc, h ξ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ ≤
      ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
        (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) ^ (1 / 2 : ℝ) := by
    have heq_pow : (fun ξ : E ↦ h ξ ^ (2 : ℝ)) = fun ξ : E ↦ ‖ξ‖ ^ (-t) :=
      funext fun ξ ↦ by rw [Real.rpow_two, hh_sq]
    rw [heq_pow, one_div]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (setIntegral_norm_rpow_neg_compl_closedBall_le ht) (by positivity)
  calc ∫ ξ in Bc, g ξ * h ξ
      ≤ (∫ ξ in Bc, g ξ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ * (∫ ξ in Bc, h ξ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := hcs
    _ ≤ (∫ ξ : E, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ^ (1 / 2 : ℝ) *
          ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
            (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) ^ (1 / 2 : ℝ) :=
        mul_le_mul hg_int_le hh_int_le (by positivity) (by positivity)
    _ = ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
          (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) ^ (1 / 2 : ℝ) *
          (∫ ξ : E, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ^ (1 / 2 : ℝ) := mul_comm _ _

/-- **$L^1$ integrability of `fourierStieltjes μ`** from weighted $L^2$ Fourier energy
`∫ ξ, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t < ∞` (`finrank ℝ E < t`). -/
theorem integrable_fourierStieltjes_of_integrable_weighted_l2
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) :
    Integrable (fourierStieltjes μ) := by
  have hB : IntegrableOn (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖) (Metric.closedBall (0 : E) 1) :=
    (continuous_fourierStieltjes μ).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hBc := (integrableOn_norm_fourierStieltjes_compl_closedBall μ ht hIt).left
  have hnorm_int : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : E) 1)]
    exact hB.union hBc
  exact (integrable_norm_iff (continuous_fourierStieltjes μ).aestronglyMeasurable).mp hnorm_int

/-- Quantitative $L^1$ norm bound for `fourierStieltjes μ` from weighted $L^2$ Fourier energy. -/
theorem integral_norm_fourierStieltjes_le_of_weighted_l2
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) :
    ∫ ξ : E, ‖fourierStieltjes μ ξ‖ ≤
      μ.real Set.univ * volume.real (Metric.closedBall (0 : E) 1) +
        ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
          (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) ^ (1 / 2 : ℝ) *
          (∫ ξ : E, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ^ (1 / 2 : ℝ) := by
  have hnorm_int : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖) :=
    (integrable_fourierStieltjes_of_integrable_weighted_l2 μ ht hIt).norm
  have hB_le : ∫ ξ in Metric.closedBall (0 : E) 1, ‖fourierStieltjes μ ξ‖ ≤
      μ.real Set.univ * volume.real (Metric.closedBall (0 : E) 1) := by
    have hfin : volume (Metric.closedBall (0 : E) 1) < ⊤ :=
      (isCompact_closedBall (0 : E) 1).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E) 1)) := ⟨by simpa using hfin⟩
    calc ∫ ξ in Metric.closedBall (0 : E) 1, ‖fourierStieltjes μ ξ‖
        ≤ ∫ _ in Metric.closedBall (0 : E) 1, μ.real Set.univ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun ξ ↦ norm_fourierStieltjes_le μ ξ)
      _ = μ.real Set.univ * volume.real (Metric.closedBall (0 : E) 1) := by
          rw [integral_const, smul_eq_mul, mul_comm]; congr 1; simp [Measure.real]
  calc ∫ ξ : E, ‖fourierStieltjes μ ξ‖
      = (∫ ξ in Metric.closedBall (0 : E) 1, ‖fourierStieltjes μ ξ‖) +
          ∫ ξ in (Metric.closedBall (0 : E) 1)ᶜ, ‖fourierStieltjes μ ξ‖ :=
        (integral_add_compl
          (measurableSet_closedBall (x := (0 : E)) (ε := (1 : ℝ))) hnorm_int).symm
    _ ≤ μ.real Set.univ * volume.real (Metric.closedBall (0 : E) 1) +
          ((2 ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1)) /
            (1 - 2 ^ ((Module.finrank ℝ E : ℝ) - t))) ^ (1 / 2 : ℝ) *
            (∫ ξ : E, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) ^ (1 / 2 : ℝ) :=
        add_le_add hB_le (integrableOn_norm_fourierStieltjes_compl_closedBall μ ht hIt).right

/-- **Mattila Theorem 5.4 (Continuous Bounded Density & Absolute Continuity)**:
if `μ` is a finite Borel measure on a finite-dimensional real inner product space `E` of
dimension `d = finrank ℝ E` (in particular `d ≥ 1`) and
`∫ ξ, ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t < ∞` for some `t > d`, then `fourierInversionDensity μ`
is continuous, nonnegative, integrable, bounded by `∫ ξ, ‖fourierStieltjes μ ξ‖`, represents `μ`
via `volume.withDensity`, has total integral `μ.real Set.univ`, and satisfies `μ ≪ volume`. -/
theorem mattila_continuous_bounded_density_of_weighted_l2
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) :
    Continuous (fourierInversionDensity μ) ∧
      Integrable (fourierInversionDensity μ) ∧
      (∀ x : E, 0 ≤ fourierInversionDensity μ x ∧
        fourierInversionDensity μ x ≤ ∫ ξ : E, ‖fourierStieltjes μ ξ‖) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) ∧
      ∫ x : E, fourierInversionDensity μ x = μ.real Set.univ ∧
      μ ≪ volume := by
  have hμ := integrable_fourierStieltjes_of_integrable_weighted_l2 μ ht hIt
  exact ⟨continuous_fourierInversionDensity μ hμ, integrable_fourierInversionDensity μ hμ,
    fun x ↦ ⟨fourierInversionDensity_nonneg μ hμ x,
      fourierInversionDensity_le_integral_norm μ hμ x⟩,
    eq_withDensity_fourierInversionDensity_of_integrable μ hμ,
    integral_fourierInversionDensity_eq μ hμ,
    absolutelyContinuous_volume_of_integrable_fourierStieltjes μ hμ⟩

/-- **Mattila Theorem 5.4 (Absolute Continuity)**: `μ ≪ volume` under weighted $L^2$ Fourier
integrability `t > Module.finrank ℝ E`. -/
theorem mattila_absolutelyContinuous_of_weighted_l2
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) :
    μ ≪ volume :=
  absolutelyContinuous_volume_of_integrable_fourierStieltjes μ
    (integrable_fourierStieltjes_of_integrable_weighted_l2 μ ht hIt)

/-- **Mattila Theorem 5.4 (`lintegral` form)**: version taking
`∫⁻ ξ, ENNReal.ofReal (‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) < ⊤`. -/
theorem mattila_of_weighted_l2_lintegral
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : ∫⁻ ξ : E, ENNReal.ofReal (‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) < ⊤) :
    Continuous (fourierInversionDensity μ) ∧
      Integrable (fourierInversionDensity μ) ∧
      (∀ x : E, 0 ≤ fourierInversionDensity μ x ∧
        fourierInversionDensity μ x ≤ ∫ ξ : E, ‖fourierStieltjes μ ξ‖) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) ∧
      ∫ x : E, fourierInversionDensity μ x = μ.real Set.univ ∧
      μ ≪ volume := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.le
  exact mattila_continuous_bounded_density_of_weighted_l2 μ ht
    ((integrable_weighted_norm_sq_fourierStieltjes_iff_lintegral_lt_top μ ht0).mpr hIt)

/-- **Mattila Theorem 5.4 (Angular Characteristic-Function Form)**: if
`∫ η, ‖charFun μ η‖ ^ 2 * ‖η‖ ^ t < ∞` for some `t > Module.finrank ℝ E`, then `μ` has
continuous, bounded, nonnegative density `fourierInversionDensity μ` and `μ ≪ volume`. -/
theorem mattila_of_weighted_l2_charFun
    (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (Module.finrank ℝ E : ℝ) < t)
    (hIt : Integrable (fun η : E ↦ ‖charFun μ η‖ ^ 2 * ‖η‖ ^ t)) :
    Continuous (fourierInversionDensity μ) ∧
      Integrable (fourierInversionDensity μ) ∧
      (∀ x : E, 0 ≤ fourierInversionDensity μ x ∧
        fourierInversionDensity μ x ≤ ∫ ξ : E, ‖fourierStieltjes μ ξ‖) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) ∧
      ∫ x : E, fourierInversionDensity μ x = μ.real Set.univ ∧
      μ ≪ volume := by
  have h_eq : (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) =
      fun ξ : E ↦ (2 * Real.pi) ^ (-t) * (‖charFun μ (-(2 * Real.pi) • ξ)‖ ^ 2 *
        ‖-(2 * Real.pi) • ξ‖ ^ t) := by
    ext ξ
    rw [fourierStieltjes_eq_charFun, norm_smul, norm_neg,
      Real.norm_of_nonneg (mul_pos two_pos Real.pi_pos).le,
      Real.mul_rpow (mul_pos two_pos Real.pi_pos).le (norm_nonneg _),
      Real.rpow_neg (mul_pos two_pos Real.pi_pos).le]
    have hne : (2 * Real.pi) ^ t ≠ 0 := (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _).ne'
    field_simp [hne]
  have hne2pi : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hIt' : Integrable (fun ξ : E ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t) := by
    rw [h_eq]
    exact ((integrable_comp_smul_iff volume (fun η : E ↦ ‖charFun μ η‖ ^ 2 * ‖η‖ ^ t) hne2pi).mpr
      hIt).const_mul _
  exact mattila_continuous_bounded_density_of_weighted_l2 μ ht hIt'

/-- **Mattila Theorem 5.4 on `EuclideanSpace ℝ (Fin d)`**: explicit `ℝ^d` specialization (for all
`d : ℕ`, in particular `d ≥ 1`). -/
theorem mattila_euclideanSpace_of_weighted_l2 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {t : ℝ} (ht : (d : ℝ) < t)
    (hIt : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖fourierStieltjes μ ξ‖ ^ 2 * ‖ξ‖ ^ t)) :
    Continuous (fourierInversionDensity μ) ∧
      Integrable (fourierInversionDensity μ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ fourierInversionDensity μ x ∧
        fourierInversionDensity μ x ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierStieltjes μ ξ‖) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fourierInversionDensity μ x)) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), fourierInversionDensity μ x = μ.real Set.univ ∧
      μ ≪ volume := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [← hdim] at ht
  exact mattila_continuous_bounded_density_of_weighted_l2 μ ht hIt

end Mattila

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Standard normalized Gaussian probability measure `exp (-π ‖x‖^2) dx` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def gaussianDensityMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2)))

/-- `gaussianDensityMeasure d` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_gaussianDensity (d : ℕ) :
    IsProbabilityMeasure (gaussianDensityMeasure d) := by
  refine ⟨?_⟩
  rw [gaussianDensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm Real.pi_pos
  have hval : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-Real.pi * ‖x‖ ^ 2) = 1 := by
    simpa [gaussianKernel_def] using integral_gaussianKernel (E := EuclideanSpace ℝ (Fin d)) one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all volume fun x ↦ (Real.exp_pos _).le), hval, ENNReal.ofReal_one]

/-- The Fourier--Stieltjes transform of `gaussianDensityMeasure d` is `(exp (-π ‖ξ‖^2) : ℂ)`. -/
theorem fourierStieltjes_gaussianDensity (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierStieltjes (gaussianDensityMeasure d) ξ = (Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℂ) := by
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2))) =
      ENNReal.ofReal ∘ fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2) := rfl
  rw [fourierStieltjes_def, gaussianDensityMeasure, hcomp,
    integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp (by fun_prop))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  dsimp only [Function.comp_def]
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (Real.exp (-Real.pi * ‖x‖ ^ 2))).toReal •
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, mul_comm]
    congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h1]
  simpa [gaussianKernel_def] using
    (ofReal_gaussianKernel_eq_fourier (E := EuclideanSpace ℝ (Fin d)) one_pos ξ).symm

/-- For every `t > d`, `gaussianDensityMeasure d` satisfies the weighted $L^2$ Fourier
integrability hypothesis of Mattila Theorem 5.4. -/
theorem integrable_weighted_l2_gaussianDensity {d : ℕ} {t : ℝ} (ht : (d : ℝ) < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierStieltjes (gaussianDensityMeasure d) ξ‖ ^ 2 * ‖ξ‖ ^ t) := by
  have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  obtain ⟨m, hm⟩ := exists_nat_ge (t / 2)
  have h2m : t ≤ (2 * m : ℕ) := by push_cast; linarith
  let C : ℝ := max 1 (Real.pi⁻¹ ^ m * (m.factorial : ℝ))
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierStieltjes (gaussianDensityMeasure d) ξ‖ ^ 2 * ‖ξ‖ ^ t) := by
    simp_rw [fourierStieltjes_gaussianDensity, Complex.norm_real]
    exact (((continuous_const.mul (continuous_norm.pow 2)).rexp.norm).pow 2).mul
      (continuous_norm.rpow_const fun _ ↦ Or.inr ht_pos.le)
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      C * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm (E := EuclideanSpace ℝ (Fin d)) Real.pi_pos).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all volume fun ξ ↦ ?_)
  rw [fourierStieltjes_gaussianDensity, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
    sq, mul_assoc, mul_comm (Real.exp (-Real.pi * ‖ξ‖ ^ 2)) (‖ξ‖ ^ t), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases h1 : ‖ξ‖ ≤ 1
  · have hexp1 : Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖ξ‖)]
    exact (mul_le_mul hexp1 (Real.rpow_le_one (norm_nonneg _) h1 ht_pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul 1) |>.trans
      (le_max_left _ _)
  · push Not at h1
    have hr2m : ‖ξ‖ ^ t ≤ ‖ξ‖ ^ (2 * m : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1.le h2m
    have hpow_exp := (div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos m) : (0 : ℝ) < _)).mp
      (Real.pow_div_factorial_le_exp (Real.pi * ‖ξ‖ ^ 2) (by positivity) m)
    have hxi_pow : ‖ξ‖ ^ (2 * m) = Real.pi⁻¹ ^ m * (Real.pi * ‖ξ‖ ^ 2) ^ m := by
      rw [pow_mul, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.pi_ne_zero, one_pow,
        one_mul]
    calc Real.exp (-Real.pi * ‖ξ‖ ^ 2) * ‖ξ‖ ^ t
        ≤ Real.exp (-Real.pi * ‖ξ‖ ^ 2) * (Real.pi⁻¹ ^ m * (Real.pi * ‖ξ‖ ^ 2) ^ m) := by
          rw [← hxi_pow]; exact mul_le_mul_of_nonneg_left hr2m (Real.exp_pos _).le
      _ ≤ Real.exp (-Real.pi * ‖ξ‖ ^ 2) *
            (Real.pi⁻¹ ^ m * ((m.factorial : ℝ) * Real.exp (Real.pi * ‖ξ‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_exp (by positivity))
            (Real.exp_pos _).le
      _ = Real.pi⁻¹ ^ m * (m.factorial : ℝ) := by
          rw [show Real.exp (-Real.pi * ‖ξ‖ ^ 2) = (Real.exp (Real.pi * ‖ξ‖ ^ 2))⁻¹
            from by rw [← Real.exp_neg]; ring_nf]
          field_simp [(Real.exp_pos _).ne']
      _ ≤ C := le_max_right _ _

/-- Singular negative witness: the Dirac mass `Measure.dirac 0` on `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`) is not absolutely continuous with respect to Lebesgue measure. -/
theorem not_absolutelyContinuous_dirac_volume {d : ℕ} (hd : 1 ≤ d) :
    ¬ ((Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ≪ volume) := by
  intro hac
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hdirac : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) {0} = 0 := hac (measure_singleton 0)
  simp at hdirac

/-- Singular negative witness: for `d ≥ 1` and `t > d`, the weighted $L^2$ Fourier energy of
`Measure.dirac 0` diverges to `⊤`. -/
theorem lintegral_weighted_l2_dirac_eq_top {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : (d : ℝ) < t) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖fourierStieltjes (Measure.dirac 0) ξ‖ ^ 2 * ‖ξ‖ ^ t) = ⊤ := by
  have hfs : ∀ ξ : EuclideanSpace ℝ (Fin d), fourierStieltjes (Measure.dirac 0) ξ = 1 :=
    fun ξ ↦ by simp [fourierStieltjes_def]
  simp_rw [hfs, norm_one, one_pow, one_mul]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hd)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume 0 one_pos
  have hB_lt_top : volume B < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact (lt_irrefl ⊤ hc).elim
  let C : ℝ := c.toReal
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0) / volume.real B + 1)
  have hN_nonneg : (0 : ℝ) ≤ max C 0 / volume.real B := by positivity
  have hN0 : (0 : ℝ) < N := by linarith
  let R : ℝ := ((N : ℝ) + 1) ^ ((1 : ℝ) / d)
  have hR_gt : 1 < R := Real.one_lt_rpow (by linarith) (one_div_pos.mpr (Nat.cast_pos.mpr hd))
  have hR_pow : R ^ d = (N : ℝ) + 1 := by
    rw [← Real.rpow_natCast R d]; dsimp only [R]; rw [← Real.rpow_mul (by positivity)]
    simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)]
  let A_R : Set (EuclideanSpace ℝ (Fin d)) := {ξ | 1 < ‖ξ‖ ∧ ‖ξ‖ ≤ R}
  have hAR_meas : MeasurableSet A_R :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hAR_vol : volume A_R = ENNReal.ofReal ((R ^ d - 1) * volume.real B) := by
    have hdiff : A_R = Metric.closedBall 0 R \ B := by
      ext ξ
      simp only [A_R, B, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
        not_le, and_comm]
    rw [hdiff, measure_sdiff (Metric.closedBall_subset_closedBall hR_gt.le)
      measurableSet_closedBall.nullMeasurableSet hB_lt_top.ne,
      Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin d)) (by linarith),
      finrank_euclideanSpace_fin]
    have hB_eq : ENNReal.ofReal (volume.real B) = volume B := ENNReal.ofReal_toReal hB_lt_top.ne
    rw [← hB_eq, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) d), Measure.real,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    congr 1; ring
  have ht_nonneg : 0 ≤ t := le_trans (Nat.cast_nonneg d) ht.le
  have h_lint_ge : volume A_R ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖ξ‖ ^ t) :=
    calc volume A_R
        = ∫⁻ _ in A_R, (1 : ℝ≥0∞) := (setLIntegral_one A_R).symm
      _ ≤ ∫⁻ ξ in A_R, ENNReal.ofReal (‖ξ‖ ^ t) := setLIntegral_mono' hAR_meas fun ξ ⟨hlo, _⟩ ↦
          (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_rpow hlo.le ht_nonneg))
      _ ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖ξ‖ ^ t) :=
          setLIntegral_le_lintegral _ _
  rw [hAR_vol] at h_lint_ge
  have h_gt_c : c < ENNReal.ofReal ((R ^ d - 1) * volume.real B) := by
    rw [← ENNReal.ofReal_toReal hc_top, hR_pow, show (N : ℝ) + 1 - 1 = N by ring]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (lt_of_le_of_lt (le_max_left C 0) ((div_lt_iff₀ hB_real_pos).mp (by linarith)))
  exact lt_of_lt_of_le h_gt_c h_lint_ge

private def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1}

private lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  rw [show unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1
    from by ext x; simp [unitCube]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma volume_unitCube (d : ℕ) : volume (unitCube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  have hpre : unitCube d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [unitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Discontinuous-$L^2$-density contrast witness: restricting Lebesgue measure to `[-1, 1]^d`
gives a finite Borel measure `ν ≪ volume` with `fourierStieltjes ν ∈ L^2`. -/
theorem memLp_two_fourierStieltjes_unitCube (d : ℕ) :
    let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
    IsFiniteMeasure ν ∧ ν ≪ volume ∧ MemLp (fourierStieltjes ν) 2 volume := by
  intro Q ν
  have hQ_meas : MeasurableSet Q := measurableSet_unitCube d
  have hQ_fin : volume Q < ⊤ := by
    rw [show Q = unitCube d from rfl, volume_unitCube d]
    exact ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure ν := ⟨by simpa [ν] using hQ_fin⟩
  let ind : EuclideanSpace ℝ (Fin d) → ℂ := Q.indicator (fun _ ↦ (1 : ℂ))
  have hind_int : Integrable ind volume :=
    (integrable_indicator_iff hQ_meas).mpr (integrableOn_const (hs := hQ_fin.ne))
  have hind_memLp : MemLp ind 2 volume :=
    (memLp_indicator_iff_restrict hQ_meas.nullMeasurableSet).mpr (memLp_const (1 : ℂ))
  have hfs_eq : fourierStieltjes ν = 𝓕 ind := by
    ext ξ
    rw [fourierStieltjes_def, ← integral_indicator hQ_meas, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    by_cases hx : x ∈ Q
    · simp only [ind, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      congr 1; rw [real_inner_comm x ξ]; push_cast; ring
    · simp only [ind, Set.indicator_of_notMem hx, smul_zero]
  have h_memLp : MemLp (fourierStieltjes ν) 2 volume :=
    hfs_eq ▸ hind_int.memLp_fourier_two hind_memLp
  exact ⟨hfin, Measure.restrict_le_self.absolutelyContinuous, h_memLp⟩

private lemma continuous_eq_const_on_open_of_lintegral {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] {h : E → ℝ} (hcont : Continuous h)
    {U : Set E} (hU : IsOpen U) {c : ℝ} (hc_pos : 0 < c)
    (hc_eq : ∀ V : Set E, IsOpen V → V ⊆ U → volume V < ⊤ →
      ∫⁻ y in V, ENNReal.ofReal (h y) = ENNReal.ofReal c * volume V)
    (hV_fin : ∀ V : Set E, IsOpen V → V ⊆ U → volume V < ⊤)
    (hpos : ∀ V : Set E, IsOpen V → V.Nonempty → 0 < volume V) :
    ∀ x ∈ U, h x = c := by
  intro x hx; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let a : ℝ := (c + h x) / 2
    let V : Set E := U ∩ {y | h y < a}
    have hV_open : IsOpen V := hU.inter (isOpen_lt hcont continuous_const)
    have hV_pos : 0 < volume V := hpos V hV_open ⟨x, hx, by dsimp [a]; linarith⟩
    have hV_lt_top : volume V < ⊤ := hV_fin V hV_open Set.inter_subset_left
    have h_le : ∫⁻ y in V, ENNReal.ofReal (h y) ≤ ENNReal.ofReal a * volume V :=
      (setLIntegral_mono' hV_open.measurableSet fun y hy ↦
        ENNReal.ofReal_le_ofReal hy.right.le).trans_eq (setLIntegral_const V _)
    have hstrict := ENNReal.mul_lt_mul_right hV_pos.ne' hV_lt_top.ne
      ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (show a < c by dsimp [a]; linarith))
    rw [mul_comm (volume V), mul_comm (volume V),
      ← hc_eq V hV_open Set.inter_subset_left hV_lt_top] at hstrict
    exact (lt_of_le_of_lt h_le hstrict).false
  · let a : ℝ := (c + h x) / 2
    let V : Set E := U ∩ {y | a < h y}
    have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const hcont)
    have hV_pos : 0 < volume V := hpos V hV_open ⟨x, hx, by dsimp [a]; linarith⟩
    have hV_lt_top : volume V < ⊤ := hV_fin V hV_open Set.inter_subset_left
    have h_ge : ENNReal.ofReal a * volume V ≤ ∫⁻ y in V, ENNReal.ofReal (h y) :=
      (setLIntegral_const V _).symm.trans_le
        (setLIntegral_mono' hV_open.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.right.le)
    have hstrict := ENNReal.mul_lt_mul_right hV_pos.ne' hV_lt_top.ne
      ((ENNReal.ofReal_lt_ofReal_iff (show 0 < a by dsimp [a]; linarith)).mpr
        (show c < a by dsimp [a]; linarith))
    rw [mul_comm (volume V), mul_comm (volume V),
      ← hc_eq V hV_open Set.inter_subset_left hV_lt_top] at hstrict
    exact (lt_of_lt_of_le hstrict h_ge).false

/-- Discontinuous-$L^2$-density contrast witness: for `d ≥ 1`, `volume.restrict [-1, 1]^d`
admits no continuous density `h : ℝ^d → ℝ` with respect to Lebesgue measure. -/
theorem not_exists_continuous_density_unitCube {d : ℕ} (hd : 1 ≤ d) :
    let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
    ¬ ∃ h : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous h ∧ volume.restrict Q = volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
  intro Q ⟨h, hcont, heq⟩
  have hQ_vol : volume Q = ENNReal.ofReal ((2 : ℝ) ^ d) := volume_unitCube d
  have hle_eq : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s →
      volume (Q ∩ s) = ∫⁻ x in s, ENNReal.ofReal (h x) := fun s hs ↦ by
    simpa [Measure.restrict_apply hs, withDensity_apply _ hs, Set.inter_comm] using
      congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m s) heq
  let U₁ : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1}
  have hU₁_open : IsOpen U₁ := by
    rw [show U₁ = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioo (-1 : ℝ) 1
      from by ext x; simp [U₁]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hU₁_sub : U₁ ⊆ Q := fun x hx i ↦ Set.Ioo_subset_Icc_self (hx i)
  have h_one_on_U₁ : ∀ x ∈ U₁, h x = 1 :=
    continuous_eq_const_on_open_of_lintegral hcont hU₁_open zero_lt_one
      (fun V hV hVU _ ↦ by
        rw [ENNReal.ofReal_one, one_mul, ← hle_eq V hV.measurableSet,
          Set.inter_eq_right.mpr (hVU.trans hU₁_sub)])
      (fun V _ hVU ↦ (measure_mono (hVU.trans hU₁_sub)).trans_lt
        (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top))
      (fun V hV hne ↦ hV.measure_pos volume hne)
  have hQ_closed : IsClosed Q := by
    rw [show Q = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1
      from by ext x; simp [Q]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have h_nonpos_on_compl : ∀ x ∈ Qᶜ, h x ≤ 0 := by
    intro x hx; by_contra hpos; push Not at hpos
    let V : Set (EuclideanSpace ℝ (Fin d)) := Qᶜ ∩ {y | h x / 2 < h y}
    have hV_open : IsOpen V := hQ_closed.isOpen_compl.inter (isOpen_lt continuous_const hcont)
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, half_lt_self hpos⟩
    have hV_zero : ∫⁻ y in V, ENNReal.ofReal (h y) = 0 := by
      have hinter : Q ∩ V = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hyQ hyV ↦ hyV.left hyQ
      simpa [hinter] using (hle_eq V hV_open.measurableSet).symm
    have h_ge : ENNReal.ofReal (h x / 2) * volume V ≤ ∫⁻ y in V, ENNReal.ofReal (h y) :=
      (setLIntegral_const V _).symm.trans_le
        (setLIntegral_mono' hV_open.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.right.le)
    rw [hV_zero, nonpos_iff_eq_zero, mul_eq_zero] at h_ge
    exact h_ge.elim (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne' hV_pos.ne'
  let i₀ : Fin d := ⟨0, hd⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  let ySeq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (Pi.single i₀ (1 - (2 : ℝ)⁻¹ ^ (k + 1)))
  let zSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (Pi.single i₀ (1 + (2 : ℝ)⁻¹ ^ (k + 1)))
  have h_cont_toLp : Continuous (fun r : ℝ ↦ WithLp.toLp 2 (Pi.single i₀ r : Fin d → ℝ)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i = i₀
    · rw [show (fun r : ℝ ↦ (Pi.single i₀ r : Fin d → ℝ) i) = id from
        funext fun r ↦ by simp [hi]]
      exact continuous_id
    · rw [show (fun r : ℝ ↦ (Pi.single i₀ r : Fin d → ℝ) i) = fun _ ↦ 0 from
        funext fun r ↦ by simp [hi]]
      exact continuous_const
  have h_pow_tendsto : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hy_mem : ∀ k : ℕ, ySeq k ∈ U₁ := fun k i ↦ by
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := pow_pos (by positivity) _
    have hpow_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    by_cases hi : i = i₀
    · subst hi; simp only [ySeq, Pi.single_eq_same, Set.mem_Ioo]; constructor <;> linarith
    · simp [ySeq, Pi.single_eq_of_ne hi]
  have hz_mem : ∀ k : ℕ, zSeq k ∈ Qᶜ := fun k hmem ↦ by
    have hmem0 := hmem i₀
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := pow_pos (by positivity) _
    simp only [zSeq, Pi.single_eq_same, Set.mem_Icc] at hmem0; linarith
  have hy_lim : Tendsto ySeq atTop (𝓝 x₀) := h_cont_toLp.continuousAt.tendsto.comp
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_pow_tendsto)
  have hz_lim : Tendsto zSeq atTop (𝓝 x₀) := h_cont_toLp.continuousAt.tendsto.comp
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_pow_tendsto)
  have hx0_one : h x₀ = 1 := by
    have h1 : Tendsto (fun k : ℕ ↦ h (ySeq k)) atTop (𝓝 (h x₀)) :=
      hcont.continuousAt.tendsto.comp hy_lim
    rw [show (fun k : ℕ ↦ h (ySeq k)) = fun _ ↦ (1 : ℝ) from
      funext fun k ↦ h_one_on_U₁ (ySeq k) (hy_mem k)] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hx0_nonpos : h x₀ ≤ 0 := le_of_tendsto (hcont.continuousAt.tendsto.comp hz_lim)
    (Eventually.of_forall fun k ↦ h_nonpos_on_compl (zSeq k) (hz_mem k))
  linarith

end Witnesses

end PaperLib.Fourier
