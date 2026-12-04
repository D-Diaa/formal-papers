module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 1D Gaussian Weights and Lacunary Frequency-Shell Bounds

This module provides the elementary one-dimensional Gaussian weight integrals, sharp tail bounds,
and lacunary frequency-shell summation estimates (`k_m = 4^{m+1}`) used in the constructive
finite-time norm-inflation proof for the 3D incompressible Navier–Stokes equations
(`\label{thm:uhc-ns-well-ill-posed}`(ii)).

## Main declarations

* `MeasureTheory.gauss1D`, `MeasureTheory.gaussExpWeightConst`,
  `MeasureTheory.gaussAbsExpWeightConst`, `MeasureTheory.integral_gauss1D`,
  `MeasureTheory.integral_exp_mul_gauss1D`, `MeasureTheory.integral_abs_mul_exp_mul_gauss1D`,
  `MeasureTheory.setIntegral_gauss1D_tail_le`,
  `MeasureTheory.setIntegral_abs_mul_gauss1D_tail_le`,
  `MeasureTheory.integral_exp_mul_gauss1D_one_le`,
  `MeasureTheory.integral_abs_mul_exp_mul_gauss1D_one_le`.
* `MeasureTheory.shellFreq`, `MeasureTheory.sum_lacunary_min_le`,
  `MeasureTheory.sum_lacunary_sqrt_mul_exp_le`, `MeasureTheory.sum_lacunary_duhamel_exp_le`,
  `MeasureTheory.integral_sum_lacunary_sq_le`, `MeasureTheory.integral_sum_lacunary_cross_le`,
  `MeasureTheory.integral_exp_mul_gauss1D_shift_le`,
  `MeasureTheory.integral_abs_mul_exp_mul_gauss1D_shift_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace MeasureTheory

/-! ### 1. 1D Gaussian weights and lacunary frequency-shell bounds -/

section GaussianAndLacunary

/-- Normalized 1D Gaussian of width `β⁻¹`: `g_β(s) = β exp(-π (β s)²)`. -/
def gauss1D (β s : ℝ) : ℝ := β * Real.exp (-(Real.pi * (β * s) ^ 2))

theorem gauss1D_def (β s : ℝ) : gauss1D β s = β * Real.exp (-(Real.pi * (β * s) ^ 2)) := rfl

theorem gauss1D_pos {β : ℝ} (hβ : 0 < β) (s : ℝ) : 0 < gauss1D β s := by
  rw [gauss1D_def]; positivity

theorem gauss1D_nonneg {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) : 0 ≤ gauss1D β s := by
  rw [gauss1D_def]; positivity

@[simp] theorem gauss1D_neg (β s : ℝ) : gauss1D β (-s) = gauss1D β s := by
  simp [gauss1D_def]

/-- `∫ gauss1D β = 1` for every `β > 0`. -/
@[simp] theorem integral_gauss1D {β : ℝ} (hβ : 0 < β) : ∫ s : ℝ, gauss1D β s = 1 := by
  simp_rw [gauss1D_def]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-(Real.pi * u ^ 2))) β]
  simp only [abs_of_pos (inv_pos.mpr hβ), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  simpa [neg_mul] using integral_gaussian Real.pi

theorem integrable_gauss1D {β : ℝ} (hβ : 0 < β) : Integrable (gauss1D β) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_gauss1D hβ]; exact one_ne_zero)

/-- Exponentially weighted 1D Gaussian constant `∫ exp(2 |u| - π u²) du`. -/
def gaussExpWeightConst : ℝ := ∫ u : ℝ, Real.exp (2 * |u| - Real.pi * u ^ 2)

/-- First-moment exponentially weighted 1D Gaussian constant `∫ |u| exp(2 |u| - π u²) du`. -/
def gaussAbsExpWeightConst : ℝ := ∫ u : ℝ, |u| * Real.exp (2 * |u| - Real.pi * u ^ 2)

private lemma exp_two_abs_sub_pi_sq_le (u : ℝ) :
    Real.exp (2 * |u| - Real.pi * u ^ 2) ≤ Real.exp 1 * Real.exp (-(u ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  nlinarith [sq_nonneg (|u| - 1), hpi, hsq]

theorem integrable_exp_two_abs_sub_pi_sq :
    Integrable (fun u : ℝ ↦ Real.exp (2 * |u| - Real.pi * u ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp 1)).mono'
    (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).sub
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa using exp_two_abs_sub_pi_sq_le u

theorem integrable_abs_mul_exp_two_abs_sub_pi_sq :
    Integrable (fun u : ℝ ↦ |u| * Real.exp (2 * |u| - Real.pi * u ^ 2)) volume := by
  have hdom : Integrable (fun u : ℝ ↦ Real.exp 1 * Real.exp (-(1 / 2) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).const_mul (Real.exp 1)
  refine (hdom.const_mul 2).mono'
    (continuous_abs.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).sub
      (continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  have h1 := exp_two_abs_sub_pi_sq_le u
  have h2 : |u| * Real.exp (-(u ^ 2)) ≤ 2 * Real.exp (-(1 / 2) * u ^ 2) := by
    have he : |u| ≤ 2 * Real.exp (1 / 2 * u ^ 2) := by
      have hadd := Real.add_one_le_exp (1 / 2 * u ^ 2)
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      nlinarith [sq_nonneg (|u| - 1), hsq, hadd]
    have hsplit : Real.exp (-(u ^ 2)) =
        Real.exp (-(1 / 2 * u ^ 2)) * Real.exp (-(1 / 2) * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact he
  calc |u| * Real.exp (2 * |u| - Real.pi * u ^ 2)
    _ ≤ |u| * (Real.exp 1 * Real.exp (-(u ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = Real.exp 1 * (|u| * Real.exp (-(u ^ 2))) := by ring
    _ ≤ Real.exp 1 * (2 * Real.exp (-(1 / 2) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 2 * (Real.exp 1 * Real.exp (-(1 / 2) * u ^ 2)) := by ring

theorem gaussExpWeightConst_pos : 0 < gaussExpWeightConst := by
  have h1 : Real.exp (-Real.pi) ≤ ∫ u in Ioo (0 : ℝ) 1, Real.exp (2 * |u| - Real.pi * u ^ 2) := by
    have hconst : ∫ _u in Ioo (0 : ℝ) 1, Real.exp (-Real.pi) = Real.exp (-Real.pi) := by simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      integrable_exp_two_abs_sub_pi_sq.integrableOn measurableSet_Ioo fun u hu ↦
      Real.exp_le_exp.mpr ?_
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [abs_nonneg u, Real.pi_pos, hu2]
  exact (Real.exp_pos _).trans_le (h1.trans (setIntegral_le_integral
    integrable_exp_two_abs_sub_pi_sq (.of_forall fun _ ↦ (Real.exp_pos _).le)))

theorem gaussAbsExpWeightConst_nonneg : 0 ≤ gaussAbsExpWeightConst :=
  integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

/-- Scale-invariant exponentially weighted Gaussian integral:
`∫ exp(2 β |s|) g_β(s) ds = gaussExpWeightConst`, independent of `β > 0`. -/
theorem integral_exp_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    ∫ s : ℝ, Real.exp (2 * β * |s|) * gauss1D β s = gaussExpWeightConst := by
  have hfun : (fun s : ℝ ↦ Real.exp (2 * β * |s|) * gauss1D β s) =
      fun s ↦ β * Real.exp (2 * |β * s| - Real.pi * (β * s) ^ 2) := by
    ext s; rw [gauss1D_def, abs_mul, abs_of_pos hβ, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [hfun, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (2 * |u| - Real.pi * u ^ 2)) β]
  simp only [abs_of_pos (inv_pos.mpr hβ), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  rfl

/-- First-moment exponentially weighted Gaussian integral:
`∫ |s| exp(2 β |s|) g_β(s) ds = β⁻¹ * gaussAbsExpWeightConst`. -/
theorem integral_abs_mul_exp_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    ∫ s : ℝ, |s| * Real.exp (2 * β * |s|) * gauss1D β s = β⁻¹ * gaussAbsExpWeightConst := by
  have hfun : (fun s : ℝ ↦ |s| * Real.exp (2 * β * |s|) * gauss1D β s) =
      fun s ↦ |β * s| * Real.exp (2 * |β * s| - Real.pi * (β * s) ^ 2) := by
    ext s; rw [gauss1D_def, abs_mul, abs_of_pos hβ]
    calc |s| * Real.exp (2 * β * |s|) * (β * Real.exp (-(Real.pi * (β * s) ^ 2)))
      _ = (β * |s|) * (Real.exp (2 * β * |s|) * Real.exp (-(Real.pi * (β * s) ^ 2))) := by ring
      _ = β * |s| * Real.exp (2 * (β * |s|) - Real.pi * (β * s) ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hfun, Measure.integral_comp_mul_left
    (fun u : ℝ ↦ |u| * Real.exp (2 * |u| - Real.pi * u ^ 2)) β]
  simp [abs_of_pos (inv_pos.mpr hβ), gaussAbsExpWeightConst]

theorem integrable_abs_mul_gauss1D {β : ℝ} (hβ : 0 < β) :
    Integrable (fun s : ℝ ↦ |s| * gauss1D β s) volume := by
  have h1 : Integrable (fun s : ℝ ↦ |β * s| * Real.exp (2 * |β * s| - Real.pi * (β * s) ^ 2))
      volume := integrable_abs_mul_exp_two_abs_sub_pi_sq.comp_mul_left' hβ.ne'
  refine h1.mono'
    (by unfold gauss1D; fun_prop : Continuous fun s : ℝ ↦ |s| * gauss1D β s).aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg s) (gauss1D_nonneg hβ.le s)),
    gauss1D_def, abs_mul, abs_of_pos hβ]
  calc |s| * (β * Real.exp (-(Real.pi * (β * s) ^ 2)))
    _ = β * |s| * Real.exp (-(Real.pi * (β * s) ^ 2)) := by ring
    _ ≤ β * |s| * Real.exp (2 * (β * |s|) - Real.pi * (β * s) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s])) (by positivity)

/-- Sharp Gaussian tail bound: `∫_{|s| ≥ R} g_β(s) ds ≤ 2 exp(-(π / 2) (β R)²)` (`β > 0, R ≥ 0`). -/
theorem setIntegral_gauss1D_tail_le {β R : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) :
    ∫ s in {s : ℝ | R ≤ |s|}, gauss1D β s ≤ 2 * Real.exp (-(Real.pi / 2) * (β * R) ^ 2) := by
  have hhalf : Integrable (fun s : ℝ ↦ β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi / 2)).comp_mul_left'
      hβ.ne').const_mul β
  have hle : ∀ s ∈ {s : ℝ | R ≤ |s|}, gauss1D β s ≤
      Real.exp (-(Real.pi / 2) * (β * R) ^ 2) * (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) := by
    intro s hs
    rw [gauss1D_def, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have h1 : (β * R) ^ 2 ≤ (β * s) ^ 2 := by
      have : β * R ≤ |β * s| := by
        rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left hs hβ.le
      rw [← sq_abs (β * s)]
      exact pow_le_pow_left₀ (by positivity) this 2
    nlinarith [Real.pi_pos]
  calc ∫ s in {s : ℝ | R ≤ |s|}, gauss1D β s
    _ ≤ ∫ s in {s : ℝ | R ≤ |s|}, Real.exp (-(Real.pi / 2) * (β * R) ^ 2) *
          (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) :=
        setIntegral_mono_on (integrable_gauss1D hβ).integrableOn (hhalf.const_mul _).integrableOn
          (isClosed_le continuous_const continuous_abs).measurableSet hle
    _ ≤ ∫ s : ℝ, Real.exp (-(Real.pi / 2) * (β * R) ^ 2) *
          (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) :=
        setIntegral_le_integral (hhalf.const_mul _) (.of_forall fun _ ↦ by positivity)
    _ = Real.exp (-(Real.pi / 2) * (β * R) ^ 2) * Real.sqrt 2 := by
        rw [integral_const_mul, integral_const_mul,
          Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-(Real.pi / 2) * u ^ 2)) β]
        simp only [abs_of_pos (inv_pos.mpr hβ), smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hβ.ne', one_mul]
        rw [integral_gaussian (Real.pi / 2),
          show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_ne_zero]]
    _ ≤ 2 * Real.exp (-(Real.pi / 2) * (β * R) ^ 2) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.exp_pos _).le

/-- Sharp first-moment Gaussian tail bound:
`∫_{|s| ≥ R} |s| g_β(s) ds ≤ 2 β⁻¹ exp(-(π / 4) (β R)²)` (`β > 0, R ≥ 0`). -/
theorem setIntegral_abs_mul_gauss1D_tail_le {β R : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) :
    ∫ s in {s : ℝ | R ≤ |s|}, |s| * gauss1D β s ≤
      2 * β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2) := by
  have hhalf : Integrable (fun s : ℝ ↦ β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi / 2)).comp_mul_left'
      hβ.ne').const_mul β
  have hle : ∀ s ∈ {s : ℝ | R ≤ |s|}, |s| * gauss1D β s ≤
      (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) *
        (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) := by
    intro s hs
    have hu : |β * s| ≤ Real.exp ((Real.pi / 4) * (β * s) ^ 2) := by
      have hadd := Real.add_one_le_exp ((Real.pi / 4) * (β * s) ^ 2)
      have hsq : (β * s) ^ 2 = |β * s| ^ 2 := (sq_abs _).symm
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      nlinarith [sq_nonneg (|β * s| - 2 / 3), hsq, hpi, hadd]
    have hR2 : (β * R) ^ 2 ≤ (β * s) ^ 2 := by
      have : β * R ≤ |β * s| := by
        rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left hs hβ.le
      rw [← sq_abs (β * s)]
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [gauss1D_def]
    have hlhs : |s| * (β * Real.exp (-(Real.pi * (β * s) ^ 2))) =
        β⁻¹ * |β * s| * (β * Real.exp (-(Real.pi * (β * s) ^ 2))) := by
      rw [abs_mul, abs_of_pos hβ]; field_simp [hβ.ne']
    rw [hlhs]
    calc β⁻¹ * |β * s| * (β * Real.exp (-(Real.pi * (β * s) ^ 2)))
      _ ≤ β⁻¹ * Real.exp ((Real.pi / 4) * (β * s) ^ 2) *
            (β * Real.exp (-(Real.pi * (β * s) ^ 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
      _ = β⁻¹ * Real.exp (-(Real.pi / 4) * (β * s) ^ 2) *
            (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) := by
          have hexp : Real.exp ((Real.pi / 4) * (β * s) ^ 2) *
                Real.exp (-(Real.pi * (β * s) ^ 2)) =
              Real.exp (-(Real.pi / 4) * (β * s) ^ 2) *
                Real.exp (-(Real.pi / 2) * (β * s) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination (β⁻¹ * β) * hexp
      _ ≤ (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) *
            (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity)) (by positivity)
  calc ∫ s in {s : ℝ | R ≤ |s|}, |s| * gauss1D β s
    _ ≤ ∫ s in {s : ℝ | R ≤ |s|}, (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) *
          (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) :=
        setIntegral_mono_on (integrable_abs_mul_gauss1D hβ).integrableOn
          (hhalf.const_mul _).integrableOn
          (isClosed_le continuous_const continuous_abs).measurableSet hle
    _ ≤ ∫ s : ℝ, (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) *
          (β * Real.exp (-(Real.pi / 2) * (β * s) ^ 2)) :=
        setIntegral_le_integral (hhalf.const_mul _) (.of_forall fun _ ↦ by positivity)
    _ = (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) * Real.sqrt 2 := by
        rw [integral_const_mul, integral_const_mul,
          Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-(Real.pi / 2) * u ^ 2)) β]
        simp only [abs_of_pos (inv_pos.mpr hβ), smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hβ.ne', one_mul]
        rw [integral_gaussian (Real.pi / 2),
          show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_ne_zero]]
    _ ≤ 2 * β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2) := by
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        calc (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) * Real.sqrt 2
          _ ≤ (β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2)) * 2 :=
              mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = 2 * β⁻¹ * Real.exp (-(Real.pi / 4) * (β * R) ^ 2) := by ring

/-- Heat-damped unit Gaussian integral: `∫ exp(-4 π² t u²) g_1(u) du ≤ min 1 (2 √(π t))⁻¹`. -/
theorem integral_exp_mul_gauss1D_one_le {t : ℝ} (ht : 0 < t) :
    ∫ u : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u ≤
      min 1 (2 * Real.sqrt (Real.pi * t))⁻¹ := by
  have heq : (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u) =
      fun u ↦ Real.exp (-(Real.pi * (1 + 4 * Real.pi * t)) * u ^ 2) := by
    ext u; rw [gauss1D_def, one_mul, one_mul, ← Real.exp_add]; congr 1; ring
  rw [heq, integral_gaussian (Real.pi * (1 + 4 * Real.pi * t)),
    show Real.pi / (Real.pi * (1 + 4 * Real.pi * t)) = (1 + 4 * Real.pi * t)⁻¹ by
      field_simp [Real.pi_ne_zero]]
  refine le_min ?_ ?_
  · rw [Real.sqrt_le_one]
    exact inv_le_one_iff₀.mpr (Or.inr (by nlinarith [Real.pi_pos]))
  · rw [Real.sqrt_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [show 2 * Real.sqrt (Real.pi * t) = Real.sqrt (4 * Real.pi * t) by
      rw [show (4 : ℝ) * Real.pi * t = 4 * (Real.pi * t) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
    exact Real.sqrt_le_sqrt (by linarith)

/-- Heat-damped first moment of unit Gaussian:
`∫ |u| exp(-4 π² t u²) g_1(u) du ≤ 2 * min 1 (2 √(π t))⁻¹` for `t > 0`. -/
theorem integral_abs_mul_exp_mul_gauss1D_one_le {t : ℝ} (ht : 0 < t) :
    ∫ u : ℝ, |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u ≤
      2 * min 1 (2 * Real.sqrt (Real.pi * t))⁻¹ := by
  have hpt (u : ℝ) : |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u ≤
      Real.exp (-(Real.pi / 2 + 4 * Real.pi ^ 2 * t) * u ^ 2) := by
    rw [gauss1D_def, one_mul, one_mul]
    have hu : |u| ≤ Real.exp ((Real.pi / 2) * u ^ 2) := by
      have hadd := Real.add_one_le_exp ((Real.pi / 2) * u ^ 2)
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [sq_nonneg (|u| - 1 / 2), hsq, hpi, hadd]
    calc |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * Real.exp (-(Real.pi * u ^ 2))
      _ ≤ Real.exp ((Real.pi / 2) * u ^ 2) *
            Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * Real.exp (-(Real.pi * u ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-(Real.pi / 2 + 4 * Real.pi ^ 2 * t) * u ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hint_dom : Integrable (fun u : ℝ ↦
      Real.exp (-(Real.pi / 2 + 4 * Real.pi ^ 2 * t) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hint_lhs : Integrable (fun u : ℝ ↦
      |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u) volume :=
    hint_dom.mono' (by unfold gauss1D; fun_prop : Continuous fun u : ℝ ↦
      |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (gauss1D_nonneg zero_le_one _))]
        exact hpt u)
  calc ∫ u : ℝ, |u| * Real.exp (-(4 * Real.pi ^ 2 * t * u ^ 2)) * gauss1D 1 u
    _ ≤ ∫ u : ℝ, Real.exp (-(Real.pi / 2 + 4 * Real.pi ^ 2 * t) * u ^ 2) :=
        integral_mono hint_lhs hint_dom hpt
    _ = Real.sqrt (Real.pi / (Real.pi / 2 + 4 * Real.pi ^ 2 * t)) :=
        integral_gaussian (Real.pi / 2 + 4 * Real.pi ^ 2 * t)
    _ ≤ 2 * min 1 (2 * Real.sqrt (Real.pi * t))⁻¹ := by
        rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
        refine le_min ?_ ?_
        · rw [Real.sqrt_le_left (by norm_num)]
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
        · rw [show 2 * (2 * Real.sqrt (Real.pi * t))⁻¹ = (Real.sqrt (Real.pi * t))⁻¹ by ring,
            ← Real.sqrt_inv]
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]

/-- Lacunary frequency shells `k_m = 4 ^ (m + 1)`. -/
def shellFreq (m : ℕ) : ℝ := (4 : ℝ) ^ (m + 1)

theorem shellFreq_def (m : ℕ) : shellFreq m = (4 : ℝ) ^ (m + 1) := rfl

theorem shellFreq_pos (m : ℕ) : 0 < shellFreq m := by rw [shellFreq_def]; positivity

theorem four_le_shellFreq (m : ℕ) : (4 : ℝ) ≤ shellFreq m := by
  rw [shellFreq_def, pow_succ']
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

/-- Elementary lacunary sum bound: for every `a : ℝ` and `r : ℕ`,
`∑ m < r, min (a * 4^{m+1}) (a * 4^{m+1})⁻¹ ≤ 8 / 3`. -/
theorem sum_lacunary_min_le (a : ℝ) (r : ℕ) :
    ∑ m ∈ Finset.range r, min (a * shellFreq m) (a * shellFreq m)⁻¹ ≤ 8 / 3 := by
  set S_lo := (Finset.range r).filter (fun m ↦ a * shellFreq m ≤ 1)
  set S_hi := (Finset.range r).filter (fun m ↦ ¬ a * shellFreq m ≤ 1)
  have hsplit : ∑ m ∈ Finset.range r, min (a * shellFreq m) (a * shellFreq m)⁻¹ =
      (∑ m ∈ S_lo, min (a * shellFreq m) (a * shellFreq m)⁻¹) +
        (∑ m ∈ S_hi, min (a * shellFreq m) (a * shellFreq m)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgeom (n : ℕ) : ∑ j ∈ Finset.range n, ((1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    have hdiv : ((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ n) := by ring
    rw [hdiv]; linarith
  have hlo : ∑ m ∈ S_lo, min (a * shellFreq m) (a * shellFreq m)⁻¹ ≤ 4 / 3 := by
    by_cases hne : S_lo.Nonempty
    · set M := S_lo.max' hne
      have hM_le : a * shellFreq M ≤ 1 := (Finset.mem_filter.mp (Finset.max'_mem S_lo hne)).2
      calc ∑ m ∈ S_lo, min (a * shellFreq m) (a * shellFreq m)⁻¹
        _ ≤ ∑ m ∈ S_lo, (1 / 4 : ℝ) ^ (M - m) := by
            refine Finset.sum_le_sum fun m hm ↦ (min_le_left _ _).trans ?_
            have hmM : m ≤ M := Finset.le_max' S_lo m hm
            have hpow : shellFreq m = shellFreq M * (1 / 4 : ℝ) ^ (M - m) := by
              simp only [shellFreq_def, one_div, inv_pow]
              symm
              rw [mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add]
              congr 1; omega
            rw [hpow, ← mul_assoc]
            exact mul_le_of_le_one_left (by positivity) hM_le
        _ ≤ ∑ j ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ j := by
            have hsub : S_lo.image (fun m ↦ M - m) ⊆ Finset.range (M + 1) := by
              intro j hj; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
              exact Finset.mem_range.mpr (by omega)
            have hinj : Set.InjOn (fun m ↦ M - m) (S_lo : Set ℕ) := by
              intro m₁ hm₁ m₂ hm₂ heq
              have h1 : m₁ ≤ M := Finset.le_max' S_lo m₁ hm₁
              have h2 : m₂ ≤ M := Finset.le_max' S_lo m₂ hm₂
              dsimp only at heq; omega
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ 4 / 3 := hgeom (M + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  have hhi : ∑ m ∈ S_hi, min (a * shellFreq m) (a * shellFreq m)⁻¹ ≤ 4 / 3 := by
    by_cases hne : S_hi.Nonempty
    · set m₀ := S_hi.min' hne
      have hm₀_gt : 1 < a * shellFreq m₀ :=
        lt_of_not_ge (Finset.mem_filter.mp (Finset.min'_mem S_hi hne)).2
      calc ∑ m ∈ S_hi, min (a * shellFreq m) (a * shellFreq m)⁻¹
        _ ≤ ∑ m ∈ S_hi, (1 / 4 : ℝ) ^ (m - m₀) := by
            refine Finset.sum_le_sum fun m hm ↦ (min_le_right _ _).trans ?_
            have hm₀m : m₀ ≤ m := Finset.min'_le S_hi m hm
            have hpow : shellFreq m = shellFreq m₀ * (4 : ℝ) ^ (m - m₀) := by
              simp only [shellFreq_def, ← pow_add]; congr 1; omega
            rw [hpow, ← mul_assoc, mul_inv, one_div, inv_pow]
            exact mul_le_of_le_one_left (by positivity)
              ((inv_le_one_iff₀.mpr (Or.inr hm₀_gt.le)))
        _ ≤ ∑ j ∈ Finset.range (r + 1), (1 / 4 : ℝ) ^ j := by
            have hsub : S_hi.image (fun m ↦ m - m₀) ⊆ Finset.range (r + 1) := by
              intro j hj; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
              have hmr : m < r := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
              exact Finset.mem_range.mpr (by omega)
            have hinj : Set.InjOn (fun m ↦ m - m₀) (S_hi : Set ℕ) := by
              intro m₁ hm₁ m₂ hm₂ heq
              have h1 : m₀ ≤ m₁ := Finset.min'_le S_hi m₁ hm₁
              have h2 : m₀ ≤ m₂ := Finset.min'_le S_hi m₂ hm₂
              dsimp only at heq; omega
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ 4 / 3 := hgeom (r + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  linarith

/-- Uniform lacunary Besov sum bound:
`∑ m < r, √t * k_m * exp(-π² t k_m²) ≤ 8 / 3` for all `t > 0` and `r : ℕ`. -/
theorem sum_lacunary_sqrt_mul_exp_le {t : ℝ} (ht : 0 < t) (r : ℕ) :
    ∑ m ∈ Finset.range r,
      Real.sqrt t * shellFreq m * Real.exp (-(Real.pi ^ 2 * t * shellFreq m ^ 2)) ≤ 8 / 3 := by
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans (sum_lacunary_min_le (Real.sqrt t) r)
  set u := Real.sqrt t * shellFreq m
  have hu : 0 < u := mul_pos (Real.sqrt_pos.mpr ht) (shellFreq_pos m)
  have hu2 : t * shellFreq m ^ 2 = u ^ 2 := by
    simp only [u, mul_pow, Real.sq_sqrt ht.le]
  rw [mul_assoc (Real.pi ^ 2), hu2]
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_right hu.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  · have hpi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hexp : u ^ 2 ≤ Real.exp (Real.pi ^ 2 * u ^ 2) :=
      (le_mul_of_one_le_left (sq_nonneg u) hpi1).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc u = u⁻¹ * u ^ 2 := by field_simp [hu.ne']
      _ ≤ u⁻¹ * Real.exp (Real.pi ^ 2 * u ^ 2) := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Uniform lacunary Duhamel-weight integral bound:
`∑ m < r, ∫_0^t (t - s)^{-1/2} k_m exp(-π² s k_m²) ds ≤ 6` for all `0 < t` and `r : ℕ`. -/
theorem sum_lacunary_duhamel_exp_le {t : ℝ} (ht : 0 < t) (r : ℕ) :
    ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) t,
      (t - s) ^ (-1 / 2 : ℝ) * (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) ≤
      6 := by
  have hsingle (k : ℝ) (hk : 0 < k) :
      ∫ s in Ioo (0 : ℝ) t,
        (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2))) ≤
        2 * min (Real.sqrt t * k) (Real.sqrt t * k)⁻¹ := by
    have hpow_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) t) volume := by
      have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      have h0' : Integrable ((Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr h0
      have hsub := h0'.comp_sub_left t
      have heq : (fun s : ℝ ↦ (Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (t - s)) =
          (Ioo (0 : ℝ) t).indicator (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) := by
        ext s
        have hmem : t - s ∈ Ioo (0 : ℝ) t ↔ s ∈ Ioo (0 : ℝ) t := by
          simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hs : s ∈ Ioo (0 : ℝ) t
        · simp [hs, hmem.mpr hs]
        · simp [hs, mt hmem.mp hs]
      rw [heq, integrable_indicator_iff measurableSet_Ioo] at hsub
      exact hsub
    have hint_full : IntegrableOn (fun s : ℝ ↦
        (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2))))
        (Ioo (0 : ℝ) t) volume :=
      (hpow_int.mul_const k).mono'
        (((continuous_const.sub continuous_id).measurable.pow_const _).mul
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            ((measurable_const.mul measurable_id).mul measurable_const).neg))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (by positivity))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (by have := hs.1.le; positivity))))
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    have hint_rpow (a : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) :
        ∫ s in Ioo a t, (t - s) ^ (-1 / 2 : ℝ) = 2 * Real.sqrt (t - a) := by
      have hchg : ∫ s in Ioo a t, (t - s) ^ (-1 / 2 : ℝ) =
          ∫ u in Ioo (0 : ℝ) (t - a), u ^ (-1 / 2 : ℝ) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
          ← integral_sub_left_eq_self (fun u ↦ (Ioo (0 : ℝ) (t - a)).indicator
            (fun w ↦ w ^ (-1 / 2 : ℝ)) u) volume t]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        have hmem : t - s ∈ Ioo (0 : ℝ) (t - a) ↔ s ∈ Ioo a t := by
          simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hs : s ∈ Ioo a t
        · simp [hs, hmem.mpr hs]
        · simp [hs, mt hmem.mp hs]
      rw [hchg, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hat),
        integral_rpow (Or.inl (by norm_num)), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    rw [mul_min_of_nonneg _ _ zero_le_two]
    refine le_min ?_ ?_
    · calc ∫ s in Ioo (0 : ℝ) t,
            (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2)))
        _ ≤ ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-1 / 2 : ℝ) * k :=
            setIntegral_mono_on hint_full (hpow_int.mul_const k) measurableSet_Ioo fun s hs ↦
              mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.mpr
                  (neg_nonpos.mpr (by have := hs.1.le; positivity))))
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        _ = (2 * Real.sqrt t) * k := by rw [integral_mul_const, hint_rpow 0 le_rfl ht.le, sub_zero]
        _ = 2 * (Real.sqrt t * k) := by ring
    · have hsplit : Ioo (0 : ℝ) t = Ioo (0 : ℝ) (t / 2) ∪ Ico (t / 2) t := by
        ext s; simp only [mem_Ioo, mem_union, mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge s (t / 2)).imp (⟨h1, ·⟩) (⟨·, h2⟩),
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
      have hdisj : Disjoint (Ioo (0 : ℝ) (t / 2)) (Ico (t / 2) t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      rw [hsplit, setIntegral_union hdisj measurableSet_Ico
        (hint_full.mono_set (Ioo_subset_Ioo_right (by linarith)))
        (hint_full.mono_set (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩))]
      have hleft : ∫ s in Ioo (0 : ℝ) (t / 2),
          (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2))) ≤
          (Real.sqrt t * k)⁻¹ := by
        have ha_neg : -(Real.pi ^ 2 * k ^ 2) < 0 := neg_lt_zero.mpr (by positivity)
        have hdom_exp : IntegrableOn (fun s : ℝ ↦
            (t / 2) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * k ^ 2) * s)))
            (Ioi (0 : ℝ)) volume :=
          ((integrableOn_exp_mul_Ioi ha_neg 0).const_mul k).const_mul _
        calc ∫ s in Ioo (0 : ℝ) (t / 2),
              (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2)))
          _ ≤ ∫ s in Ioo (0 : ℝ) (t / 2),
                (t / 2) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * k ^ 2) * s)) :=
              setIntegral_mono_on (hint_full.mono_set (Ioo_subset_Ioo_right (by linarith)))
                (hdom_exp.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun s hs ↦ by
                  rw [show -(Real.pi ^ 2 * s * k ^ 2) = -(Real.pi ^ 2 * k ^ 2) * s by ring]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_nonpos (half_pos ht) (by linarith [hs.2]) (by norm_num))
                    (by positivity)
          _ ≤ ∫ s in Ioi (0 : ℝ),
                (t / 2) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * k ^ 2) * s)) :=
              setIntegral_mono_set hdom_exp (.of_forall fun _ ↦ by positivity)
                Ioo_subset_Ioi_self.eventuallySubset
          _ = (t / 2) ^ (-1 / 2 : ℝ) * (k * (Real.pi ^ 2 * k ^ 2)⁻¹) := by
              rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi ha_neg 0]
              simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
          _ ≤ (Real.sqrt t * k)⁻¹ := by
              rw [show (t / 2) ^ (-1 / 2 : ℝ) = Real.sqrt 2 * (Real.sqrt t)⁻¹ from by
                rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (half_pos ht).le,
                  ← Real.sqrt_eq_rpow, Real.sqrt_div ht.le, inv_div, div_eq_mul_inv]]
              have hpi : Real.sqrt 2 ≤ Real.pi ^ 2 :=
                (by rw [Real.sqrt_le_left (by norm_num)]; norm_num : Real.sqrt 2 ≤ 2).trans
                  (by nlinarith [Real.pi_gt_three])
              have heq : Real.sqrt 2 * (Real.sqrt t)⁻¹ * (k * (Real.pi ^ 2 * k ^ 2)⁻¹) =
                  (Real.sqrt 2 / Real.pi ^ 2) * (Real.sqrt t * k)⁻¹ := by
                field_simp [hk.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr ht).ne']
              rw [heq]
              exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hpi)
      have hright : ∫ s in Ico (t / 2) t,
          (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2))) ≤
          (Real.sqrt t * k)⁻¹ := by
        rw [integral_Ico_eq_integral_Ioo]
        have hdom_r : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
            (k * Real.exp (-(Real.pi ^ 2 * (t / 2) * k ^ 2)))) (Ioo (t / 2) t) volume :=
          (hpow_int.mono_set (Ioo_subset_Ioo_left (half_pos ht).le)).mul_const _
        calc ∫ s in Ioo (t / 2) t,
              (t - s) ^ (-1 / 2 : ℝ) * (k * Real.exp (-(Real.pi ^ 2 * s * k ^ 2)))
          _ ≤ ∫ s in Ioo (t / 2) t, (t - s) ^ (-1 / 2 : ℝ) *
                (k * Real.exp (-(Real.pi ^ 2 * (t / 2) * k ^ 2))) :=
              setIntegral_mono_on (hint_full.mono_set (Ioo_subset_Ioo_left (half_pos ht).le))
                hdom_r measurableSet_Ioo fun s hs ↦
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (neg_le_neg (by
                      have h1 := mul_le_mul_of_nonneg_left hs.1.le (sq_nonneg Real.pi)
                      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg k))))
                    hk.le) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          _ = 2 * Real.sqrt (t / 2) * (k * Real.exp (-(Real.pi ^ 2 * (t / 2) * k ^ 2))) := by
              rw [integral_mul_const, hint_rpow (t / 2) (half_pos ht).le (by linarith),
                show t - t / 2 = t / 2 by ring]
          _ ≤ (Real.sqrt t * k)⁻¹ := by
              have hexp : Real.exp (-(Real.pi ^ 2 * (t / 2) * k ^ 2)) ≤
                  (Real.pi ^ 2 * (t / 2) * k ^ 2)⁻¹ := by
                rw [Real.exp_neg]
                exact inv_anti₀ (by positivity)
                  ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
              calc 2 * Real.sqrt (t / 2) * (k * Real.exp (-(Real.pi ^ 2 * (t / 2) * k ^ 2)))
                _ ≤ 2 * Real.sqrt (t / 2) * (k * (Real.pi ^ 2 * (t / 2) * k ^ 2)⁻¹) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hk.le) (by positivity)
                _ = (2 * Real.sqrt 2 / Real.pi ^ 2) * (Real.sqrt t * k)⁻¹ := by
                    rw [Real.sqrt_div ht.le]
                    have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
                    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
                    field_simp [hk.ne', Real.pi_ne_zero, ht.ne', (Real.sqrt_pos.mpr ht).ne',
                      (Real.sqrt_pos.mpr zero_lt_two).ne']
                    nlinarith [hsqt, hsq2]
                _ ≤ (Real.sqrt t * k)⁻¹ :=
                    mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by
                      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
                      nlinarith [Real.pi_gt_three]))
      linarith
  calc ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) t,
        (t - s) ^ (-1 / 2 : ℝ) * (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))
    _ ≤ ∑ m ∈ Finset.range r, 2 * min (Real.sqrt t * shellFreq m) (Real.sqrt t * shellFreq m)⁻¹ :=
        Finset.sum_le_sum fun m _ ↦ hsingle (shellFreq m) (shellFreq_pos m)
    _ = 2 * ∑ m ∈ Finset.range r, min (Real.sqrt t * shellFreq m) (Real.sqrt t * shellFreq m)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (8 / 3) := mul_le_mul_of_nonneg_left (sum_lacunary_min_le (Real.sqrt t) r) zero_le_two
    _ ≤ 6 := by norm_num

/-- Squared lacunary `L²(0, 1)` integral bound:
`∫_0^1 (∑ m < r, k_m exp(-π² s k_m²))² ds ≤ r`. -/
theorem integral_sum_lacunary_sq_le (r : ℕ) :
    ∫ s in Ioo (0 : ℝ) 1,
      (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) ^ 2 ≤
      (r : ℝ) := by
  have hpair (m m' : ℕ) :
      ∫ s in Ioo (0 : ℝ) 1,
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          (shellFreq m' * Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))) ≤
        shellFreq m * shellFreq m' / (Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2)) := by
    set a := Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2)
    have ha : 0 < a := by positivity [shellFreq_pos m]
    have hrew : (fun s : ℝ ↦ (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          (shellFreq m' * Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2)))) =
        fun s ↦ (shellFreq m * shellFreq m') * Real.exp (-a * s) := by
      ext s; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; simp only [a]; ring
    rw [hrew, integral_const_mul]
    have hle : ∫ s in Ioo (0 : ℝ) 1, Real.exp (-a * s) ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
        (.of_forall fun _ ↦ (Real.exp_pos _).le) Ioo_subset_Ioi_self.eventuallySubset
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0] at hle
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at hle
    exact (mul_le_mul_of_nonneg_left hle
      (by positivity [shellFreq_pos m, shellFreq_pos m'])).trans_eq
      (by simp only [a, div_eq_mul_inv])
  have hexpand : (fun s : ℝ ↦ (∑ m ∈ Finset.range r,
        shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) ^ 2) =
      fun s ↦ ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          (shellFreq m' * Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))) := by
    ext s; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hint_term (m m' : ℕ) : IntegrableOn (fun s : ℝ ↦
      (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
        (shellFreq m' * Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))))
      (Ioo (0 : ℝ) 1) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [hexpand, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hint_term m m']
  calc ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) 1, ∑ m' ∈ Finset.range r,
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          (shellFreq m' * Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2)))
    _ = ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) 1,
          (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
            (shellFreq m' * Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))) :=
        Finset.sum_congr rfl fun m _ ↦ integral_finsetSum _ fun m' _ ↦ hint_term m m'
    _ ≤ ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
          shellFreq m * shellFreq m' / (Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2)) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun m' _ ↦ hpair m m'
    _ ≤ ∑ _m ∈ Finset.range r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hrow : ∑ m' ∈ Finset.range r,
              shellFreq m * shellFreq m' / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤ 8 / 3 := by
          have hterm (m' : ℕ) : shellFreq m * shellFreq m' / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤
              min ((shellFreq m)⁻¹ * shellFreq m') ((shellFreq m)⁻¹ * shellFreq m')⁻¹ := by
            have hm := shellFreq_pos m; have hm' := shellFreq_pos m'
            refine le_min ?_ ?_
            · rw [div_le_iff₀ (by positivity)]
              calc shellFreq m * shellFreq m'
                  = ((shellFreq m)⁻¹ * shellFreq m') * shellFreq m ^ 2 := by
                      field_simp [hm.ne']
                _ ≤ ((shellFreq m)⁻¹ * shellFreq m') * (shellFreq m ^ 2 + shellFreq m' ^ 2) :=
                    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
            · rw [mul_inv, inv_inv, div_le_iff₀ (by positivity)]
              calc shellFreq m * shellFreq m'
                  = (shellFreq m * (shellFreq m')⁻¹) * shellFreq m' ^ 2 := by
                      field_simp [hm'.ne']
                _ ≤ (shellFreq m * (shellFreq m')⁻¹) * (shellFreq m ^ 2 + shellFreq m' ^ 2) :=
                    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          exact (Finset.sum_le_sum fun m' _ ↦ hterm m').trans
            (sum_lacunary_min_le (shellFreq m)⁻¹ r)
        calc ∑ m' ∈ Finset.range r,
              shellFreq m * shellFreq m' / (Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2))
          _ = (Real.pi ^ 2)⁻¹ * ∑ m' ∈ Finset.range r,
                shellFreq m * shellFreq m' / (shellFreq m ^ 2 + shellFreq m' ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
          _ ≤ (Real.pi ^ 2)⁻¹ * (8 / 3) := mul_le_mul_of_nonneg_left hrow (by positivity)
          _ ≤ 1 := by
              rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    _ = (r : ℝ) := by simp

/-- Cross lacunary `L¹(0, 1)` integral bound (independent of `r`):
`∫_0^1 (∑ m < r, k_m exp(-π² s k_m²)) (∑ m' < r, exp(-π² s k_{m'}²)) ds ≤ 1`. -/
theorem integral_sum_lacunary_cross_le (r : ℕ) :
    ∫ s in Ioo (0 : ℝ) 1,
      (∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
        (∑ m' ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))) ≤ 1 := by
  have hpair (m m' : ℕ) :
      ∫ s in Ioo (0 : ℝ) 1,
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2)) ≤
        shellFreq m / (Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2)) := by
    set a := Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2)
    have ha : 0 < a := by positivity [shellFreq_pos m]
    have hrew : (fun s : ℝ ↦ (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))) =
        fun s ↦ shellFreq m * Real.exp (-a * s) := by
      ext s; rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [a]; ring
    rw [hrew, integral_const_mul]
    have hle : ∫ s in Ioo (0 : ℝ) 1, Real.exp (-a * s) ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
        (.of_forall fun _ ↦ (Real.exp_pos _).le) Ioo_subset_Ioi_self.eventuallySubset
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0] at hle
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at hle
    exact (mul_le_mul_of_nonneg_left hle (shellFreq_pos m).le).trans_eq
      (by simp only [a, div_eq_mul_inv])
  have hexpand : (fun s : ℝ ↦ (∑ m ∈ Finset.range r,
        shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
        (∑ m' ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2)))) =
      fun s ↦ ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2)) := by
    ext s; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hint_term (m m' : ℕ) : IntegrableOn (fun s : ℝ ↦
      (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
        Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))) (Ioo (0 : ℝ) 1) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [hexpand, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hint_term m m']
  have hle_sum : ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
        shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤ 4 := by
    have hsplit (m : ℕ) :
        ∑ m' ∈ Finset.range r, shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤
          ((m + 1 : ℝ) + 1) / shellFreq m := by
      set A := (Finset.range r).filter (fun m' ↦ m' ≤ m)
      set B := (Finset.range r).filter (fun m' ↦ ¬ m' ≤ m)
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun m' ↦ m' ≤ m)]
      have hA : ∑ m' ∈ A, shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤
          (m + 1 : ℝ) / shellFreq m := by
        calc ∑ m' ∈ A, shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2)
          _ ≤ ∑ _m' ∈ A, (shellFreq m)⁻¹ := Finset.sum_le_sum fun m' _ ↦ by
              rw [div_le_iff₀ (by positivity [shellFreq_pos m]), inv_mul_eq_div,
                le_div_iff₀ (shellFreq_pos m)]
              nlinarith [sq_nonneg (shellFreq m')]
          _ = (A.card : ℝ) * (shellFreq m)⁻¹ := by simp
          _ ≤ (m + 1 : ℝ) * (shellFreq m)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity [shellFreq_pos m])
              exact_mod_cast (Finset.card_le_card (show A ⊆ Finset.range (m + 1) from fun m' hm' ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm').2))).trans
                (by simp)
          _ = (m + 1 : ℝ) / shellFreq m := div_eq_mul_inv _ _
      have hB : ∑ m' ∈ B, shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤
          1 / shellFreq m := by
        calc ∑ m' ∈ B, shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2)
          _ ≤ ∑ m' ∈ B, (shellFreq m)⁻¹ * (1 / 4 : ℝ) ^ (m' - m) := by
              refine Finset.sum_le_sum fun m' hm' ↦ ?_
              have hlt : m < m' := lt_of_not_ge (Finset.mem_filter.mp hm').2
              have hpow : shellFreq m' = shellFreq m * (4 : ℝ) ^ (m' - m) := by
                simp only [shellFreq_def, ← pow_add]; congr 1; omega
              have hle1 : shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2) ≤
                  shellFreq m / shellFreq m' ^ 2 :=
                div_le_div_of_nonneg_left (shellFreq_pos m).le (by positivity [shellFreq_pos m'])
                  (by nlinarith [sq_nonneg (shellFreq m)])
              refine hle1.trans ?_
              rw [hpow, mul_pow, one_div, inv_pow,
                show shellFreq m / (shellFreq m ^ 2 * ((4 : ℝ) ^ (m' - m)) ^ 2) =
                  (shellFreq m)⁻¹ * (((4 : ℝ) ^ (m' - m))⁻¹ * ((4 : ℝ) ^ (m' - m))⁻¹) by
                    field_simp [(shellFreq_pos m).ne']]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity [shellFreq_pos m])
              exact mul_le_of_le_one_right (by positivity)
                (inv_le_one_iff₀.mpr (Or.inr (one_le_pow₀ (by norm_num))))
          _ = (shellFreq m)⁻¹ * ∑ m' ∈ B, (1 / 4 : ℝ) ^ (m' - m) := (Finset.mul_sum _ _ _).symm
          _ ≤ (shellFreq m)⁻¹ * (1 / 3) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity [shellFreq_pos m])
              have hsub : B.image (fun m' ↦ m' - m) ⊆ (Finset.range r).image (· + 1) := by
                intro j hj; obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hj
                have hlt : m < m' := lt_of_not_ge (Finset.mem_filter.mp hm').2
                have hmr : m' < r := Finset.mem_range.mp (Finset.mem_filter.mp hm').1
                exact Finset.mem_image.mpr ⟨m' - m - 1, Finset.mem_range.mpr (by omega), by omega⟩
              have hinj : Set.InjOn (fun m' ↦ m' - m) (B : Set ℕ) := by
                intro m₁ hm₁ m₂ hm₂ heq
                have h1 : m < m₁ := lt_of_not_ge (Finset.mem_filter.mp hm₁).2
                have h2 : m < m₂ := lt_of_not_ge (Finset.mem_filter.mp hm₂).2
                dsimp only at heq; omega
              rw [← Finset.sum_image hinj]
              calc ∑ j ∈ B.image (fun m' ↦ m' - m), (1 / 4 : ℝ) ^ j
                _ ≤ ∑ j ∈ (Finset.range r).image (· + 1), (1 / 4 : ℝ) ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
                _ = (1 / 4 : ℝ) * ∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j := by
                    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
                _ ≤ (1 / 4 : ℝ) * (4 / 3) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
                    have hdiv : ((1 / 4 : ℝ) ^ r - 1) / (1 / 4 - 1) =
                        (4 / 3) * (1 - (1 / 4 : ℝ) ^ r) := by ring
                    rw [hdiv]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r by positivity]
                _ = 1 / 3 := by norm_num
          _ ≤ 1 / shellFreq m := by
              rw [one_div (shellFreq m)]
              exact mul_le_of_le_one_right (inv_nonneg.mpr (shellFreq_pos m).le)
                (by norm_num : (1 / 3 : ℝ) ≤ 1)
      linarith [add_div (m + 1 : ℝ) 1 (shellFreq m)]
    have hlin (m : ℕ) : ((m + 1 : ℝ) + 1) / shellFreq m ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
      have hpow : (m + 2 : ℝ) ≤ 2 * (2 : ℝ) ^ (m + 1) := by
        induction m with
        | zero => norm_num
        | succ k ih =>
          rw [pow_succ]; push_cast at ih ⊢; nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) from
            one_le_pow₀ (by norm_num)]
      rw [shellFreq_def, show (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) from by
        rw [← mul_pow]; norm_num, one_div, inv_pow,
        div_le_iff₀ (by positivity)]
      calc ((m + 1 : ℝ) + 1) = (m + 2 : ℝ) := by ring
        _ ≤ 2 * (2 : ℝ) ^ (m + 1) := hpow
        _ = 2 * ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) := by
            field_simp [pow_ne_zero (m + 1) (two_ne_zero : (2 : ℝ) ≠ 0)]
    calc ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
          shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2)
      _ ≤ ∑ m ∈ Finset.range r, 2 * (1 / 2 : ℝ) ^ (m + 1) :=
          Finset.sum_le_sum fun m _ ↦ (hsplit m).trans (hlin m)
      _ = ∑ m ∈ Finset.range r, (1 / 2 : ℝ) ^ m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']; ring
      _ ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hdiv : ((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ r) := by ring
          rw [hdiv]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
      _ ≤ 4 := by norm_num
  calc ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) 1, ∑ m' ∈ Finset.range r,
        (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
          Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2))
    _ = ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) 1,
          (shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) *
            Real.exp (-(Real.pi ^ 2 * s * shellFreq m' ^ 2)) :=
        Finset.sum_congr rfl fun m _ ↦ integral_finsetSum _ fun m' _ ↦ hint_term m m'
    _ ≤ ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
          shellFreq m / (Real.pi ^ 2 * (shellFreq m ^ 2 + shellFreq m' ^ 2)) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun m' _ ↦ hpair m m'
    _ = (Real.pi ^ 2)⁻¹ * ∑ m ∈ Finset.range r, ∑ m' ∈ Finset.range r,
          shellFreq m / (shellFreq m ^ 2 + shellFreq m' ^ 2) := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
          fun _ _ ↦ ?_
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    _ ≤ (Real.pi ^ 2)⁻¹ * 4 := mul_le_mul_of_nonneg_left hle_sum (by positivity)
    _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]

/-- Shifted Gaussian shell bound without factor `|s|`:
for `β ≥ 1`, `k ≥ 4`, `t ≥ 0`:
`∫ exp(-4 π² t s²) g_β(s - k) ds ≤ exp(-π² t k²) + 2 * (β * k)⁻¹`. -/
theorem integral_exp_mul_gauss1D_shift_le {β k t : ℝ} (hβ : 1 ≤ β) (hk : 4 ≤ k) (ht : 0 ≤ t) :
    ∫ s : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * s ^ 2)) * gauss1D β (s - k) ≤
      Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) + 2 * (β * k)⁻¹ := by
  have hβ0 : 0 < β := by linarith
  have hk0 : 0 < k := by linarith
  have hchg : ∫ s : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * s ^ 2)) * gauss1D β (s - k) =
      ∫ u : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u := by
    simpa [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := volume)
        (fun u : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u) (-k)
  rw [hchg]
  set f : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u
  have hf_int : Integrable f volume :=
    (integrable_gauss1D hβ0).mono'
      (by unfold f gauss1D; fun_prop : Continuous f).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  set S : Set ℝ := {u : ℝ | k / 2 ≤ |u|}
  have hSm : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  rw [← integral_add_compl hSm hf_int]
  have htail : ∫ u in S, f u ≤ 2 * (β * k)⁻¹ := by
    have h1 : ∫ u in S, f u ≤ ∫ u in S, gauss1D β u :=
      setIntegral_mono_on hf_int.integrableOn (integrable_gauss1D hβ0).integrableOn hSm fun u _ ↦
        mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    refine h1.trans ((setIntegral_gauss1D_tail_le hβ0 (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [neg_mul, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have hadd := Real.add_one_le_exp ((Real.pi / 2) * (β * (k / 2)) ^ 2)
    have hbk : 4 ≤ β * k := by nlinarith
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    nlinarith [sq_nonneg (β * k)]
  have hmain : ∫ u in Sᶜ, f u ≤ Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) := by
    have hle : ∀ u ∈ Sᶜ, f u ≤ Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) * gauss1D β u := by
      intro u hu
      have hu' : |u| < k / 2 := not_le.mp hu
      have huk : k / 2 ≤ u + k := by linarith [(abs_lt.mp hu').1]
      have hsq : k ^ 2 / 4 ≤ (u + k) ^ 2 := by nlinarith
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gauss1D_nonneg hβ0.le _)
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * Real.pi ^ 2 * t)
      linarith
    calc ∫ u in Sᶜ, f u
      _ ≤ ∫ u in Sᶜ, Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) * gauss1D β u :=
          setIntegral_mono_on hf_int.integrableOn
            ((integrable_gauss1D hβ0).const_mul _).integrableOn hSm.compl hle
      _ ≤ ∫ u : ℝ, Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) * gauss1D β u :=
          setIntegral_le_integral ((integrable_gauss1D hβ0).const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
      _ = Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) := by
          rw [integral_const_mul, integral_gauss1D hβ0, mul_one]
  linarith

/-- Shifted Gaussian shell bound with factor `|s|`:
for `β ≥ 1`, `k ≥ 4`, `t ≥ 0`:
`∫ |s| exp(-4 π² t s²) g_β(s - k) ds ≤ (3 / 2) k exp(-π² t k²) + 4 * (β * k)⁻¹`. -/
theorem integral_abs_mul_exp_mul_gauss1D_shift_le {β k t : ℝ} (hβ : 1 ≤ β) (hk : 4 ≤ k)
    (ht : 0 ≤ t) :
    ∫ s : ℝ, |s| * Real.exp (-(4 * Real.pi ^ 2 * t * s ^ 2)) * gauss1D β (s - k) ≤
      (3 / 2) * k * Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) + 4 * (β * k)⁻¹ := by
  have hβ0 : 0 < β := by linarith
  have hk0 : 0 < k := by linarith
  have hchg : ∫ s : ℝ, |s| * Real.exp (-(4 * Real.pi ^ 2 * t * s ^ 2)) * gauss1D β (s - k) =
      ∫ u : ℝ, |u + k| * Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u := by
    simpa [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦
        |u + k| * Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u) (-k)
  rw [hchg]
  set f : ℝ → ℝ := fun u ↦ |u + k| * Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u
  have hdom_int : Integrable (fun u : ℝ ↦ (|u| + k) * gauss1D β u) volume :=
    ((integrable_abs_mul_gauss1D hβ0).add ((integrable_gauss1D hβ0).const_mul k)).congr
      (.of_forall fun _ ↦ by simp [add_mul])
  have hf_int : Integrable f volume :=
    hdom_int.mono'
      (by unfold f gauss1D; fun_prop : Continuous f).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (gauss1D_nonneg hβ0.le _))]
        calc |u + k| * Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) * gauss1D β u
          _ ≤ |u + k| * 1 * gauss1D β u :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (abs_nonneg _))
                (gauss1D_nonneg hβ0.le _)
          _ ≤ (|u| + k) * gauss1D β u := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right
                ((abs_add_le u k).trans_eq (by rw [abs_of_pos hk0])) (gauss1D_nonneg hβ0.le _))
  set S : Set ℝ := {u : ℝ | k / 2 ≤ |u|}
  have hSm : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  rw [← integral_add_compl hSm hf_int]
  have htail : ∫ u in S, f u ≤ 4 * (β * k)⁻¹ := by
    have h1 : ∫ u in S, f u ≤ ∫ u in S, (|u| * gauss1D β u + k * gauss1D β u) :=
      setIntegral_mono_on hf_int.integrableOn
        ((integrable_abs_mul_gauss1D hβ0).add ((integrable_gauss1D hβ0).const_mul k)).integrableOn
        hSm fun u _ ↦ by
          have hexp : Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          calc f u ≤ |u + k| * 1 * gauss1D β u :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
                  (gauss1D_nonneg hβ0.le _)
            _ ≤ (|u| + k) * gauss1D β u := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right
                  ((abs_add_le u k).trans_eq (by rw [abs_of_pos hk0])) (gauss1D_nonneg hβ0.le _)
            _ = |u| * gauss1D β u + k * gauss1D β u := add_mul _ _ _
    rw [integral_add (integrable_abs_mul_gauss1D hβ0).integrableOn
      ((integrable_gauss1D hβ0).const_mul k).integrableOn, integral_const_mul] at h1
    have ht1 : ∫ u in S, |u| * gauss1D β u ≤ 2 * (β * k)⁻¹ := by
      refine (setIntegral_abs_mul_gauss1D_tail_le hβ0 (by positivity)).trans ?_
      rw [mul_inv, show 2 * (β⁻¹ * k⁻¹) = 2 * β⁻¹ * k⁻¹ by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [neg_mul, Real.exp_neg]; refine inv_anti₀ hk0 ?_
      have hadd := Real.add_one_le_exp ((Real.pi / 4) * (β * (k / 2)) ^ 2)
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hbk : k ≤ β * k := le_mul_of_one_le_left hk0.le hβ
      nlinarith [sq_nonneg (β * k)]
    have ht2 : k * ∫ u in S, gauss1D β u ≤ 2 * (β * k)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left (setIntegral_gauss1D_tail_le hβ0 (by positivity))
        hk0.le).trans ?_
      rw [show k * (2 * Real.exp (-(Real.pi / 2) * (β * (k / 2)) ^ 2)) =
        2 * (k * Real.exp (-(Real.pi / 2) * (β * (k / 2)) ^ 2)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        show (β * k)⁻¹ * Real.exp ((Real.pi / 2) * (β * (k / 2)) ^ 2) =
          Real.exp ((Real.pi / 2) * (β * (k / 2)) ^ 2) / (β * k) by ring,
        le_div_iff₀ (by positivity)]
      have hadd := Real.add_one_le_exp ((Real.pi / 2) * (β * (k / 2)) ^ 2)
      have hexp2 : ((Real.pi / 2) * (β * (k / 2)) ^ 2) ^ 2 / 2 ≤
          Real.exp ((Real.pi / 2) * (β * (k / 2)) ^ 2) := by
        have hx : 0 ≤ (Real.pi / 2) * (β * (k / 2)) ^ 2 := by positivity
        have hsq := Real.sum_le_exp_of_nonneg hx 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsq
        linarith
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hbk : 4 ≤ β * k := by nlinarith
      have hk_le_bk : k ≤ β * k := le_mul_of_one_le_left hk0.le hβ
      have hsq_ge : (β * k) ^ 2 ≤ ((Real.pi / 2) * (β * (k / 2)) ^ 2) ^ 2 / 2 := by
        have hstep : 2 * (β * k) ^ 2 ≤ ((Real.pi / 2) * (β * (k / 2)) ^ 2) ^ 2 := by
          have h1 : (β * k) ^ 2 / 4 = (β * (k / 2)) ^ 2 := by ring
          rw [← h1]
          have h2 : (3 / 8 : ℝ) * (β * k) ^ 2 ≤ (Real.pi / 2) * ((β * k) ^ 2 / 4) := by
            nlinarith [sq_nonneg (β * k)]
          have h3 : (3 / 8 : ℝ) * (β * k) ^ 2 ≥ 0 := by positivity
          have h4 : (9 / 64 : ℝ) * ((β * k) ^ 2) ^ 2 ≤
              ((Real.pi / 2) * ((β * k) ^ 2 / 4)) ^ 2 := by nlinarith
          have h5 : (16 : ℝ) ≤ (β * k) ^ 2 := by nlinarith
          nlinarith
        linarith
      have hprod : k * (β * k) ≤ (β * k) ^ 2 := by nlinarith
      linarith
    linarith
  have hmain : ∫ u in Sᶜ, f u ≤ (3 / 2) * k * Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) := by
    have hle : ∀ u ∈ Sᶜ, f u ≤
        ((3 / 2) * k * Real.exp (-(Real.pi ^ 2 * t * k ^ 2))) * gauss1D β u := by
      intro u hu
      have hu' : |u| < k / 2 := not_le.mp hu
      have h1 : k / 2 ≤ u + k := by linarith [(abs_lt.mp hu').1]
      have h2 : u + k ≤ (3 / 2) * k := by linarith [(abs_lt.mp hu').2]
      have habs : |u + k| ≤ (3 / 2) * k := by rw [abs_of_nonneg (by linarith)]; exact h2
      have hsq : k ^ 2 / 4 ≤ (u + k) ^ 2 := by nlinarith
      have hexp : Real.exp (-(4 * Real.pi ^ 2 * t * (u + k) ^ 2)) ≤
          Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) :=
        Real.exp_le_exp.mpr (by
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * Real.pi ^ 2 * t)
          linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul habs hexp (Real.exp_pos _).le (by positivity)) (gauss1D_nonneg hβ0.le _)
    calc ∫ u in Sᶜ, f u
      _ ≤ ∫ u in Sᶜ, ((3 / 2) * k * Real.exp (-(Real.pi ^ 2 * t * k ^ 2))) * gauss1D β u :=
          setIntegral_mono_on hf_int.integrableOn
            ((integrable_gauss1D hβ0).const_mul _).integrableOn hSm.compl hle
      _ ≤ ∫ u : ℝ, ((3 / 2) * k * Real.exp (-(Real.pi ^ 2 * t * k ^ 2))) * gauss1D β u :=
          setIntegral_le_integral ((integrable_gauss1D hβ0).const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (by positivity) (gauss1D_nonneg hβ0.le _))
      _ = (3 / 2) * k * Real.exp (-(Real.pi ^ 2 * t * k ^ 2)) := by
          rw [integral_const_mul, integral_gauss1D hβ0, mul_one]
  linarith

end GaussianAndLacunary

end MeasureTheory
