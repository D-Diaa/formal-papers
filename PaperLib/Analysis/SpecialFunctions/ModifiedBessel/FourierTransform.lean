module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fourier Integrals of Rational Power Kernels and Modified Bessel Functions

Evaluates Fourier cosine, sine-moment, and complex exponential integrals of
`(x ^ 2 + a ^ 2) ^ (-α)` for half-integer powers `α ∈ {1 / 2, 3 / 2, 5 / 2}` (`0 < a`,
`ω ≠ 0`) in terms of Macdonald's modified Bessel function `Real.besselK` via Schwinger
parametrization, Fubini's theorem, the Gaussian Fourier transform, Basset–Macdonald scaling,
and integration by parts.

## Main declarations

* `Real.integrable_rpow_neg_three_halves`, `Real.integral_rpow_neg_three_halves_eq_two_div`,
  `Real.integrable_rpow_neg_five_halves`, `Real.integral_rpow_neg_five_halves_eq`:
  whole-line integrability and exact evaluations of `(x ^ 2 + a ^ 2) ^ (-3 / 2)` and
  `(x ^ 2 + a ^ 2) ^ (-5 / 2)`.
* `Real.integrable_cexp_rpow_neg_three_halves`, `Real.integrable_cos_rpow_neg_three_halves`,
  `Real.integral_cexp_rpow_neg_three_halves`, `Real.integral_cos_rpow_neg_three_halves`:
  Fourier transforms of `(x ^ 2 + a ^ 2) ^ (-3 / 2)` in terms of `besselK 1 (a * |ω|)`.
* `Real.integrable_cexp_rpow_neg_five_halves`, `Real.integrable_cos_rpow_neg_five_halves`,
  `Real.integral_cexp_rpow_neg_five_halves`,
  `Real.integral_cexp_rpow_neg_five_halves_eq_besselK_zero_add`,
  `Real.integral_cos_rpow_neg_five_halves`,
  `Real.integral_cos_rpow_neg_five_halves_eq_besselK_zero_add`:
  Fourier transforms of `(x ^ 2 + a ^ 2) ^ (-5 / 2)` in terms of `besselK 2 (a * |ω|)` and its
  contiguous `besselK 0` / `besselK 1` expansion.
* `Real.integrable_mul_sin_rpow_neg_three_halves`,
  `Real.integral_mul_sin_rpow_neg_three_halves`:
  Fourier sine-moment integral of `x * (x ^ 2 + a ^ 2) ^ (-3 / 2)` giving
  `2 * ω * besselK 0 (a * |ω|)`.
* `Real.tendsto_integral_cos_rpow_neg_one_half`,
  `Real.tendsto_integral_cexp_rpow_neg_one_half`,
  `Real.tendsto_integral_sq_mul_rpow_neg_three_halves_cos`,
  `Real.tendsto_integral_sq_mul_rpow_neg_three_halves_cexp`:
  symmetric improper Fourier integrals of `(x ^ 2 + a ^ 2) ^ (-1 / 2)` and
  `x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2)`.
* `Real.integrable_sq_mul_rpow_neg_five_halves`,
  `Real.integral_cexp_sq_mul_rpow_neg_five_halves`,
  `Real.integral_cos_sq_mul_rpow_neg_five_halves`:
  Fourier transforms of `x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2)`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Real

/-! ### Schwinger parametrization, Gaussian–Fourier integrals, and Basset scaling -/

private lemma gamma_three_halves : Gamma (3 / 2 : ℝ) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
  ring

private lemma gamma_five_halves : Gamma (5 / 2 : ℝ) = 3 * √π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0), gamma_three_halves]
  ring

private lemma rpow_neg_eq_schwinger {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (x : ℝ) :
    (x ^ 2 + a ^ 2) ^ (-α) =
      (Gamma α)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) := by
  have hr : 0 < x ^ 2 + a ^ 2 := by positivity
  have hGamma : 0 < Gamma α := Gamma_pos_of_pos hα
  have heval : (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) =
      (x ^ 2 + a ^ 2) ^ (-α) * Gamma α := by
    calc
      (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) =
          ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * exp (-((x ^ 2 + a ^ 2) * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [mul_assoc, ← exp_add]
        congr 1; congr 1; ring
      _ = (1 / (x ^ 2 + a ^ 2)) ^ α * Gamma α := integral_rpow_mul_exp_neg_mul_Ioi hα hr
      _ = (x ^ 2 + a ^ 2) ^ (-α) * Gamma α := by
        rw [one_div, inv_rpow hr.le, ← rpow_neg hr.le]
  rw [heval, mul_left_comm, inv_mul_cancel₀ hGamma.ne', mul_one]

private lemma integrable_schwinger_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a C : ℝ} (hα : 1 / 2 < α) (ha : 0 < a) {w : ℝ → E}
    (hw_meas : AEStronglyMeasurable w volume) (hw_bd : ∀ x : ℝ, ‖w x‖ ≤ C) :
    Integrable
      (Function.uncurry fun t x : ℝ ↦
        (t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hC : 0 ≤ C := (norm_nonneg (w 0)).trans (hw_bd 0)
  have hker_meas : Measurable fun p : ℝ × ℝ ↦
      p.1 ^ (α - 1) * exp (-a ^ 2 * p.1) * exp (-p.1 * p.2 ^ 2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t x : ℝ ↦
        (t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x)
      ((volume.restrict (Ioi 0)).prod volume) :=
    hker_meas.aestronglyMeasurable.smul hw_meas.comp_snd
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine (((integrable_exp_neg_mul_sq ht).const_mul (t ^ (α - 1) * exp (-a ^ 2 * t))).const_mul
      C).mono' (by fun_prop : AEStronglyMeasurable (fun x ↦ _ • w x) volume) ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * ‖w x‖ ≤
          t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * C :=
        mul_le_mul_of_nonneg_left (hw_bd x) (by positivity)
      _ = C * (t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) := by ring
  · have hmaj : IntegrableOn (fun t : ℝ ↦ C * √π * (t ^ (α - 3 / 2) * exp (-a ^ 2 * t)))
        (Ioi 0) := by
      have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1 / 2 - 1) * exp (-(a ^ 2 * t))) (Ioi 0) :=
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := α - 1 / 2) (r := a ^ 2)
          (by linarith) (sq_pos_of_pos ha)
      refine IntegrableOn.congr_fun (hbase.const_mul (C * √π)) (fun t _ ↦ ?_) measurableSet_Ioi
      rw [show α - 1 / 2 - 1 = α - 3 / 2 by ring, neg_mul]
    refine hmaj.mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    have hpt : ∀ x : ℝ,
        ‖(t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x‖ ≤
          C * (t ^ (α - 1) * exp (-a ^ 2 * t)) * exp (-t * x ^ 2) := by
      intro x
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * ‖w x‖ ≤
            t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * C :=
          mul_le_mul_of_nonneg_left (hw_bd x) (by positivity)
        _ = C * (t ^ (α - 1) * exp (-a ^ 2 * t)) * exp (-t * x ^ 2) := by ring
    have hint_x : Integrable fun x : ℝ ↦
        ‖(t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x‖ := by
      refine (((integrable_exp_neg_mul_sq ht).const_mul
        (C * (t ^ (α - 1) * exp (-a ^ 2 * t))))).mono' ?_ ?_
      · exact ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦
          t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2))).smul hw_meas).norm
      · refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt x
    calc
      (∫ x : ℝ, ‖(t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x‖) ≤
          ∫ x : ℝ, C * (t ^ (α - 1) * exp (-a ^ 2 * t)) * exp (-t * x ^ 2) :=
        integral_mono hint_x ((integrable_exp_neg_mul_sq ht).const_mul _) hpt
      _ = C * (t ^ (α - 1) * exp (-a ^ 2 * t)) * √(π / t) := by
        rw [integral_const_mul, integral_gaussian t]
      _ = C * √π * (t ^ (α - 3 / 2) * exp (-a ^ 2 * t)) := by
        rw [sqrt_div pi_nonneg, Real.sqrt_eq_rpow t, div_eq_mul_inv, ← rpow_neg_one,
          ← rpow_mul ht.le, show (1 / 2 * (-1 : ℝ)) = (-1 / 2 : ℝ) by norm_num]
        calc
          C * (t ^ (α - 1) * exp (-a ^ 2 * t)) * (√π * t ^ (-1 / 2 : ℝ)) =
              C * √π * (t ^ (α - 1) * t ^ (-1 / 2 : ℝ) * exp (-a ^ 2 * t)) := by ring
          _ = C * √π * (t ^ (α - 3 / 2) * exp (-a ^ 2 * t)) := by
            rw [← rpow_add ht, show α - 1 + (-1 / 2 : ℝ) = α - 3 / 2 by ring]

private lemma integrable_rpow_neg_smul_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α a C : ℝ} (hα : 1 / 2 < α) (ha : 0 < a) {w : ℝ → E}
    (hw_meas : AEStronglyMeasurable w volume) (hw_bd : ∀ x : ℝ, ‖w x‖ ≤ C) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-α) • w x) := by
  have hα0 : 0 < α := by linarith
  have hprod := integrable_schwinger_prod hα ha hw_meas hw_bd
  have hint := hprod.integral_prod_right
  refine (hint.smul (Gamma α)⁻¹).congr ?_
  filter_upwards with x
  dsimp only [Function.uncurry_apply_pair, Pi.smul_apply]
  rw [integral_smul_const, rpow_neg_eq_schwinger hα0 ha x, smul_smul]

private lemma integral_rpow_neg_smul_eq_schwinger {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α a C : ℝ} (hα : 1 / 2 < α) (ha : 0 < a) {w : ℝ → E}
    (hw_meas : AEStronglyMeasurable w volume) (hw_bd : ∀ x : ℝ, ‖w x‖ ≤ C) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-α) • w x =
      (Gamma α)⁻¹ •
        ∫ t in Ioi (0 : ℝ), (t ^ (α - 1) * exp (-a ^ 2 * t)) •
          ∫ x : ℝ, exp (-t * x ^ 2) • w x := by
  have hα0 : 0 < α := by linarith
  have hprod := integrable_schwinger_prod hα ha hw_meas hw_bd
  calc
    (∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-α) • w x) =
        ∫ x : ℝ, (Gamma α)⁻¹ •
          ∫ t in Ioi (0 : ℝ), (t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [integral_smul_const, rpow_neg_eq_schwinger hα0 ha x, smul_smul]
    _ = (Gamma α)⁻¹ •
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          (t ^ (α - 1) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) • w x := by
      rw [integral_smul, ← integral_integral_swap hprod]
    _ = (Gamma α)⁻¹ •
        ∫ t in Ioi (0 : ℝ), (t ^ (α - 1) * exp (-a ^ 2 * t)) •
          ∫ x : ℝ, exp (-t * x ^ 2) • w x := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← smul_smul]

private lemma integral_cexp_neg_mul_sq_mul_cexp (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) * Complex.exp (-Complex.I * ω * x) =
      ((√(π / t) * exp (-ω ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht) (-ω : ℂ)
  have hswap : (fun x : ℝ ↦
        Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) * Complex.exp (-Complex.I * ω * x)) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (-ω : ℂ) * x) * Complex.exp (-(t : ℂ) * x ^ 2) := by
    ext x
    rw [mul_comm]
    congr 2 <;> ring
  rw [hswap, h]
  have h1 : (π / (t : ℂ)) ^ (1 / 2 : ℂ) = (√(π / t) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (by positivity), sqrt_eq_rpow]
  have h2 : Complex.exp (-(-ω : ℂ) ^ 2 / (4 * (t : ℂ))) = (exp (-ω ^ 2 / (4 * t)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, h2, ← Complex.ofReal_mul]

private lemma integral_rpow_mul_exp_neg_sub_div_Ioi (ν : ℝ) {a ω : ℝ}
    (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t)) =
      (|ω| / (2 * a)) ^ ν * (2 * besselK ν (a * |ω|)) := by
  have hωabs : 0 < |ω| := abs_pos.mpr hω
  set c : ℝ := |ω| / (2 * a)
  have hc : 0 < c := by positivity
  have hx : 0 < a * |ω| := by positivity
  have hscale := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (ν - 1) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t))) 0 hc
  rw [mul_zero] at hscale
  rw [← hscale, besselK_eq_basset_integral ν hx]
  have hcongr : (∫ u in Ioi (0 : ℝ),
        (c * u) ^ (ν - 1) * exp (-a ^ 2 * (c * u) - ω ^ 2 / (4 * (c * u)))) =
      c ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(a * |ω| / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [mul_rpow hc.le hu.le]
    have hexp : -a ^ 2 * (c * u) - ω ^ 2 / (4 * (c * u)) = -(a * |ω| / 2) * (u + u⁻¹) := by
      have hω2 : ω ^ 2 = |ω| ^ 2 := (sq_abs ω).symm
      dsimp only [c]
      rw [hω2]
      field_simp [ha.ne', hωabs.ne', hu.ne']
      ring
    rw [hexp]
    ring
  rw [smul_eq_mul, hcongr]
  have hcpow : c * c ^ (ν - 1) = c ^ ν := by
    nth_rw 1 [← rpow_one c]
    rw [← rpow_add hc, add_sub_cancel]
  calc
    c * (c ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(a * |ω| / 2) * (u + u⁻¹))) =
        (c * c ^ (ν - 1)) *
          ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(a * |ω| / 2) * (u + u⁻¹)) := by
      ring
    _ = c ^ ν * (2 * ((1 / 2) *
          ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(a * |ω| / 2) * (u + u⁻¹)))) := by
      rw [hcpow]; ring

/-! ### Real whole-line integrals and Fourier transforms of `(-3 / 2)` and `(-5 / 2)` powers -/

/-- The function `x ↦ (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)` is integrable on `ℝ` for `0 < a`. -/
theorem integrable_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)) := by
  simpa only [smul_eq_mul, mul_one, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num] using
    integrable_rpow_neg_smul_of_bounded (α := 3 / 2) (C := 1) (w := fun _ : ℝ ↦ (1 : ℝ))
      (by norm_num) ha aestronglyMeasurable_const fun _ ↦ by norm_num

/-- Exact evaluation `∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) = 2 / a ^ 2` for `0 < a`. -/
theorem integral_rpow_neg_three_halves_eq_two_div {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) = 2 / a ^ 2 := by
  have hschw := integral_rpow_neg_smul_eq_schwinger (α := 3 / 2) (C := 1)
    (w := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) ha aestronglyMeasurable_const fun _ ↦ by norm_num
  simp only [smul_eq_mul, mul_one, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num] at hschw
  rw [hschw, gamma_three_halves]
  have hinner : (∫ t in Ioi (0 : ℝ),
        t ^ (3 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) * ∫ x : ℝ, exp (-t * x ^ 2)) =
      √π / a ^ 2 := by
    have hcongr : (∫ t in Ioi (0 : ℝ),
          t ^ (3 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) * ∫ x : ℝ, exp (-t * x ^ 2)) =
        √π * ∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * exp (-(a ^ 2 * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [integral_gaussian t, sqrt_div pi_nonneg, Real.sqrt_eq_rpow t,
        show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, sub_self, rpow_zero, one_mul, neg_mul]
      field_simp [(rpow_pos_of_pos ht (1 / 2)).ne']
    rw [hcongr, integral_rpow_mul_exp_neg_mul_Ioi one_pos (sq_pos_of_pos ha), Gamma_one, mul_one,
      rpow_one, one_div]
    ring
  rw [hinner]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi, ha.ne']

/-- The function `x ↦ (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)` is integrable on `ℝ` for `0 < a`. -/
theorem integrable_rpow_neg_five_halves {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)) := by
  simpa only [smul_eq_mul, mul_one, show -(5 / 2 : ℝ) = (-5 / 2 : ℝ) by norm_num] using
    integrable_rpow_neg_smul_of_bounded (α := 5 / 2) (C := 1) (w := fun _ : ℝ ↦ (1 : ℝ))
      (by norm_num) ha aestronglyMeasurable_const fun _ ↦ by norm_num

/-- Exact evaluation `∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) = 4 / (3 * a ^ 4)` for `0 < a`. -/
theorem integral_rpow_neg_five_halves_eq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) = 4 / (3 * a ^ 4) := by
  have hschw := integral_rpow_neg_smul_eq_schwinger (α := 5 / 2) (C := 1)
    (w := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) ha aestronglyMeasurable_const fun _ ↦ by norm_num
  simp only [smul_eq_mul, mul_one, show -(5 / 2 : ℝ) = (-5 / 2 : ℝ) by norm_num] at hschw
  rw [hschw, gamma_five_halves]
  have hinner : (∫ t in Ioi (0 : ℝ),
        t ^ (5 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) * ∫ x : ℝ, exp (-t * x ^ 2)) =
      √π / a ^ 4 := by
    have hcongr : (∫ t in Ioi (0 : ℝ),
          t ^ (5 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) * ∫ x : ℝ, exp (-t * x ^ 2)) =
        √π * ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * exp (-(a ^ 2 * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [integral_gaussian t, sqrt_div pi_nonneg, Real.sqrt_eq_rpow t,
        show (5 / 2 - 1 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add ht, rpow_one,
        show (2 - 1 : ℝ) = 1 by norm_num, rpow_one, neg_mul]
      field_simp [(rpow_pos_of_pos ht (1 / 2)).ne']
    rw [hcongr, integral_rpow_mul_exp_neg_mul_Ioi two_pos (sq_pos_of_pos ha),
      show Gamma 2 = 1 by simp, mul_one, one_div, inv_rpow (sq_nonneg a),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    ring
  rw [hinner]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi, ha.ne']

private lemma cexp_neg_I_mul_mul_re (ω x : ℝ) :
    (Complex.exp (-Complex.I * ω * x)).re = cos (ω * x) := by
  have h : -Complex.I * (ω : ℂ) * (x : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re, cos_neg]

private lemma norm_cexp_neg_I_mul_mul (ω x : ℝ) : ‖Complex.exp (-Complex.I * ω * x)‖ ≤ 1 := by
  have h : -Complex.I * (ω : ℂ) * (x : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.norm_exp, h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, exp_zero]

/-- Integrability of
`x ↦ (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)` on `ℝ` for
`0 < a`. -/
theorem integrable_cexp_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ω * x)) := by
  have hw_meas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)).aestronglyMeasurable
  have h := integrable_rpow_neg_smul_of_bounded (α := 3 / 2) (by norm_num) ha hw_meas
    (norm_cexp_neg_I_mul_mul ω)
  simpa only [Complex.real_smul, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num] using h

/-- Integrability of `x ↦ (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * Real.cos (ω * x)` on `ℝ` for
`0 < a`. -/
theorem integrable_cos_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x)) := by
  have h := (integrable_cexp_rpow_neg_three_halves ha ω).re
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [RCLike.re_to_complex]
  rw [Complex.re_ofReal_mul, cexp_neg_I_mul_mul_re]

/-- Fourier exponential integral of `(x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)`: for `0 < a` and `ω ≠ 0`,
`∫ x : ℝ, (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) =
  (2 * |ω| / a * besselK 1 (a * |ω|) : ℂ)`. -/
theorem integral_cexp_rpow_neg_three_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) =
      (2 * |ω| / a * besselK 1 (a * |ω|) : ℂ) := by
  have hw_meas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)).aestronglyMeasurable
  have hschw := integral_rpow_neg_smul_eq_schwinger (α := 3 / 2) (by norm_num) ha hw_meas
    (norm_cexp_neg_I_mul_mul ω)
  simp only [Complex.real_smul, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num] at hschw
  rw [hschw, gamma_three_halves]
  have hcongr : (∫ t in Ioi (0 : ℝ), ((t ^ (3 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) : ℝ) : ℂ) *
        ∫ x : ℝ, ((exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
      ((√π * ∫ t in Ioi (0 : ℝ), t ^ (1 - 1 : ℝ) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t)) : ℝ) :
        ℂ) := by
    have hset : (∫ t in Ioi (0 : ℝ), ((t ^ (3 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) : ℝ) : ℂ) *
          ∫ x : ℝ, ((exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
        ∫ t in Ioi (0 : ℝ),
          ((√π * (t ^ (1 - 1 : ℝ) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t))) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hexp_eq : (fun x : ℝ ↦
            ((exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
          fun x : ℝ ↦
            Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) * Complex.exp (-Complex.I * ω * x) := by
        ext x; rw [Complex.ofReal_exp]; congr 2; push_cast; ring
      rw [hexp_eq, integral_cexp_neg_mul_sq_mul_cexp ω ht, ← Complex.ofReal_mul]
      congr 1
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, sub_self, rpow_zero, one_mul,
        sqrt_div pi_nonneg, Real.sqrt_eq_rpow t, sub_eq_add_neg]
      have ht_pow : t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ) = 1 :=
        div_self (rpow_pos_of_pos ht (1 / 2)).ne'
      calc
        t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) *
            (√π / t ^ (1 / 2 : ℝ) * exp (-ω ^ 2 / (4 * t))) =
            √π * (t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ)) *
              (exp (-a ^ 2 * t) * exp (-ω ^ 2 / (4 * t))) := by
          ring
        _ = √π * exp (-a ^ 2 * t + -(ω ^ 2 / (4 * t))) := by
          rw [ht_pow, mul_one, ← exp_add, neg_div]
    rw [hset, integral_complex_ofReal, integral_const_mul]
  rw [hcongr, integral_rpow_mul_exp_neg_sub_div_Ioi 1 ha hω, rpow_one]
  push_cast
  have hpi : (√π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp [hpi, haC]

/-- Fourier cosine integral of `(x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)`: for `0 < a` and `ω ≠ 0`,
`∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * Real.cos (ω * x) =
  2 * |ω| / a * besselK 1 (a * |ω|)`. -/
theorem integral_cos_rpow_neg_three_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x) =
      2 * |ω| / a * besselK 1 (a * |ω|) := by
  have h := congrArg Complex.re (integral_cexp_rpow_neg_three_halves ha hω)
  rw [← RCLike.re_to_complex, ← integral_re (integrable_cexp_rpow_neg_three_halves ha ω)] at h
  simp only [RCLike.re_to_complex] at h
  have hlhs : (∫ x : ℝ, ((((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ω * x)).re) =
      ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.re_ofReal_mul, cexp_neg_I_mul_mul_re]
  have hrhs : (2 * ((|ω| : ℝ) : ℂ) / (a : ℂ) * (besselK 1 (a * |ω|) : ℂ)).re =
      2 * |ω| / a * besselK 1 (a * |ω|) := by
    rw [show (2 * ((|ω| : ℝ) : ℂ) / (a : ℂ) * (besselK 1 (a * |ω|) : ℂ)) =
        ((2 * |ω| / a * besselK 1 (a * |ω|) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [← hlhs, h, hrhs]

/-- Integrability of
`x ↦ (((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)` on `ℝ` for
`0 < a`. -/
theorem integrable_cexp_rpow_neg_five_halves {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ (((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ω * x)) := by
  have hw_meas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)).aestronglyMeasurable
  have h := integrable_rpow_neg_smul_of_bounded (α := 5 / 2) (by norm_num) ha hw_meas
    (norm_cexp_neg_I_mul_mul ω)
  simpa only [Complex.real_smul, show -(5 / 2 : ℝ) = (-5 / 2 : ℝ) by norm_num] using h

/-- Integrability of `x ↦ (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * Real.cos (ω * x)` on `ℝ` for
`0 < a`. -/
theorem integrable_cos_rpow_neg_five_halves {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * cos (ω * x)) := by
  have h := (integrable_cexp_rpow_neg_five_halves ha ω).re
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [RCLike.re_to_complex]
  rw [Complex.re_ofReal_mul, cexp_neg_I_mul_mul_re]

/-- Fourier exponential integral of `(x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)`: for `0 < a` and `ω ≠ 0`,
`∫ x : ℝ, (((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) =
  (2 * ω ^ 2 / (3 * a ^ 2) * besselK 2 (a * |ω|) : ℂ)`. -/
theorem integral_cexp_rpow_neg_five_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, (((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) =
      (2 * ω ^ 2 / (3 * a ^ 2) * besselK 2 (a * |ω|) : ℂ) := by
  have hw_meas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ω * x)).aestronglyMeasurable
  have hschw := integral_rpow_neg_smul_eq_schwinger (α := 5 / 2) (by norm_num) ha hw_meas
    (norm_cexp_neg_I_mul_mul ω)
  simp only [Complex.real_smul, show -(5 / 2 : ℝ) = (-5 / 2 : ℝ) by norm_num] at hschw
  rw [hschw, gamma_five_halves]
  have hcongr : (∫ t in Ioi (0 : ℝ), ((t ^ (5 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) : ℝ) : ℂ) *
        ∫ x : ℝ, ((exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
      ((√π * ∫ t in Ioi (0 : ℝ), t ^ (2 - 1 : ℝ) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t)) : ℝ) :
        ℂ) := by
    have hset : (∫ t in Ioi (0 : ℝ), ((t ^ (5 / 2 - 1 : ℝ) * exp (-a ^ 2 * t) : ℝ) : ℂ) *
          ∫ x : ℝ, ((exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
        ∫ t in Ioi (0 : ℝ),
          ((√π * (t ^ (2 - 1 : ℝ) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t))) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hexp_eq : (fun x : ℝ ↦
            ((exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
          fun x : ℝ ↦
            Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) * Complex.exp (-Complex.I * ω * x) := by
        ext x; rw [Complex.ofReal_exp]; congr 2; push_cast; ring
      rw [hexp_eq, integral_cexp_neg_mul_sq_mul_cexp ω ht, ← Complex.ofReal_mul]
      congr 1
      rw [show (5 / 2 - 1 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add ht, rpow_one,
        show (2 - 1 : ℝ) = 1 by norm_num, rpow_one, sqrt_div pi_nonneg, Real.sqrt_eq_rpow t,
        sub_eq_add_neg]
      have ht_pow : t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ) = 1 :=
        div_self (rpow_pos_of_pos ht (1 / 2)).ne'
      calc
        t * t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) *
            (√π / t ^ (1 / 2 : ℝ) * exp (-ω ^ 2 / (4 * t))) =
            √π * (t * (t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ))) *
              (exp (-a ^ 2 * t) * exp (-ω ^ 2 / (4 * t))) := by
          ring
        _ = √π * (t * exp (-a ^ 2 * t + -(ω ^ 2 / (4 * t)))) := by
          rw [ht_pow, mul_one, ← exp_add, neg_div]; ring
    rw [hset, integral_complex_ofReal, integral_const_mul]
  rw [hcongr, integral_rpow_mul_exp_neg_sub_div_Ioi 2 ha hω,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, div_pow, sq_abs]
  push_cast
  have hpi : (√π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp [hpi, haC]
  ring

/-- Expanded `K₀`–`K₁` form of the Fourier exponential integral of
`(x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)` for `0 < a` and `ω ≠ 0`. -/
theorem integral_cexp_rpow_neg_five_halves_eq_besselK_zero_add {a ω : ℝ}
    (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, (((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) =
      (2 * ω ^ 2 / (3 * a ^ 2) * besselK 0 (a * |ω|) +
        4 * |ω| / (3 * a ^ 3) * besselK 1 (a * |ω|) : ℂ) := by
  rw [integral_cexp_rpow_neg_five_halves ha hω]
  have hrec := besselK_add_one_sub_besselK_sub_one 1 (mul_pos ha (abs_pos.mpr hω))
  norm_num at hrec
  have hk2 : besselK 2 (a * |ω|) = besselK 0 (a * |ω|) + 2 / (a * |ω|) * besselK 1 (a * |ω|) := by
    linarith
  rw [hk2]
  have hω2 : (ω : ℂ) ^ 2 = ((|ω| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs ω).symm
  push_cast
  rw [hω2]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hωC : ((|ω| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hω).ne'
  field_simp [haC, hωC]
  ring

/-- Fourier cosine integral of `(x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)`: for `0 < a` and `ω ≠ 0`,
`∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * Real.cos (ω * x) =
  2 * ω ^ 2 / (3 * a ^ 2) * besselK 2 (a * |ω|)`. -/
theorem integral_cos_rpow_neg_five_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * cos (ω * x) =
      2 * ω ^ 2 / (3 * a ^ 2) * besselK 2 (a * |ω|) := by
  have h := congrArg Complex.re (integral_cexp_rpow_neg_five_halves ha hω)
  rw [← RCLike.re_to_complex, ← integral_re (integrable_cexp_rpow_neg_five_halves ha ω)] at h
  dsimp only [RCLike.re_to_complex] at h
  have hlhs : (∫ x : ℝ, ((((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ω * x)).re) =
      ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * cos (ω * x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.re_ofReal_mul, cexp_neg_I_mul_mul_re]
  have hrhs : (2 * (ω : ℂ) ^ 2 / (3 * (a : ℂ) ^ 2) * (besselK 2 (a * |ω|) : ℂ)).re =
      2 * ω ^ 2 / (3 * a ^ 2) * besselK 2 (a * |ω|) := by
    rw [show (2 * (ω : ℂ) ^ 2 / (3 * (a : ℂ) ^ 2) * (besselK 2 (a * |ω|) : ℂ)) =
        ((2 * ω ^ 2 / (3 * a ^ 2) * besselK 2 (a * |ω|) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [← hlhs, h, hrhs]

/-- Expanded `K₀`–`K₁` form of the Fourier cosine integral of `(x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)`
for `0 < a` and `ω ≠ 0`. -/
theorem integral_cos_rpow_neg_five_halves_eq_besselK_zero_add {a ω : ℝ}
    (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * cos (ω * x) =
      2 * ω ^ 2 / (3 * a ^ 2) * besselK 0 (a * |ω|) +
        4 * |ω| / (3 * a ^ 3) * besselK 1 (a * |ω|) := by
  rw [integral_cos_rpow_neg_five_halves ha hω]
  have hrec := besselK_add_one_sub_besselK_sub_one 1 (mul_pos ha (abs_pos.mpr hω))
  norm_num at hrec
  have hk2 : besselK 2 (a * |ω|) = besselK 0 (a * |ω|) + 2 / (a * |ω|) * besselK 1 (a * |ω|) := by
    linarith
  rw [hk2, ← sq_abs ω]
  field_simp [ha.ne', (abs_pos.mpr hω).ne']
  ring

/-! ### Sine-moment integral of `(x ^ 2 + a ^ 2) ^ (-3 / 2)` and improper `(-1 / 2)` transforms -/

private lemma continuous_sq_add_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Continuous fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ p :=
  (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + a ^ 2).rpow_const fun _ ↦ Or.inl (by positivity)

private lemma integral_exp_neg_mul_sq_mul_cos (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, exp (-t * x ^ 2) * cos (ω * x) = √(π / t) * exp (-ω ^ 2 / (4 * t)) := by
  have hint : Integrable fun x : ℝ ↦
      Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) * Complex.exp (-Complex.I * ω * x) := by
    refine (integrable_exp_neg_mul_sq ht).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) *
          Complex.exp (-Complex.I * ω * x)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      have he : Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) = (exp (-t * x ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (exp_pos _).le (norm_cexp_neg_I_mul_mul ω x)
  have h := congrArg Complex.re (integral_cexp_neg_mul_sq_mul_cexp ω ht)
  rw [← RCLike.re_to_complex, ← integral_re hint] at h
  dsimp only [RCLike.re_to_complex] at h
  have hcongr : (fun x : ℝ ↦
        (Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) * Complex.exp (-Complex.I * ω * x)).re) =
      fun x : ℝ ↦ exp (-t * x ^ 2) * cos (ω * x) := by
    ext x
    have he : Complex.exp (-((t : ℂ) * (x : ℂ) ^ 2)) = (exp (-t * x ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [he, Complex.re_ofReal_mul, cexp_neg_I_mul_mul_re]
  have hrhs : ((√(π / t) * exp (-ω ^ 2 / (4 * t)) : ℝ) : ℂ).re =
      √(π / t) * exp (-ω ^ 2 / (4 * t)) :=
    Complex.ofReal_re _
  rw [hcongr, hrhs] at h
  exact h

private lemma integral_mul_exp_neg_mul_sq_mul_sin (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, x * exp (-t * x ^ 2) * sin (ω * x) =
      ω / (2 * t) * √(π / t) * exp (-ω ^ 2 / (4 * t)) := by
  let u : ℝ → ℝ := fun x ↦ sin (ω * x)
  let u' : ℝ → ℝ := fun x ↦ ω * cos (ω * x)
  let v : ℝ → ℝ := fun x ↦ -exp (-t * x ^ 2) / (2 * t)
  let v' : ℝ → ℝ := fun x ↦ x * exp (-t * x ^ 2)
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    refine ((hasDerivAt_sin (ω * x)).comp x
      ((hasDerivAt_const x ω).mul (hasDerivAt_id x))).congr_deriv ?_
    dsimp only [u']
    ring
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ exp (-t * y ^ 2)) (-2 * t * x * exp (-t * x ^ 2)) x := by
      have harg : HasDerivAt (fun y : ℝ ↦ -t * y ^ 2) (-2 * t * x) x := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (-t)).congr_deriv (by ring)
      exact harg.exp.congr_deriv (by ring)
    refine (h1.neg.div_const (2 * t)).congr_deriv ?_
    dsimp only [v']
    field_simp [ht.ne']
  have hibp (R : ℝ) : ∫ x in (-R)..R, x * exp (-t * x ^ 2) * sin (ω * x) =
      -sin (ω * R) * exp (-t * R ^ 2) / t +
        (ω / (2 * t)) * ∫ x in (-R)..R, exp (-t * x ^ 2) * cos (ω * x) := by
    have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := R) (u := u) (u' := u') (v := v) (v' := v')
      (fun x _ ↦ hu x) (fun x _ ↦ hv x)
      ((by fun_prop : Continuous u').intervalIntegrable (-R) R)
      ((by fun_prop : Continuous v').intervalIntegrable (-R) R)
    have hL : (∫ x in (-R)..R, u x * v' x) =
        ∫ x in (-R)..R, x * exp (-t * x ^ 2) * sin (ω * x) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [u, v']; ring
    have hR : (∫ x in (-R)..R, u' x * v x) =
        -(ω / (2 * t)) * ∫ x in (-R)..R, exp (-t * x ^ 2) * cos (ω * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [u', v]; ring
    rw [hL, hR] at heq
    rw [heq]
    dsimp only [u, v]
    rw [mul_neg, sin_neg, neg_sq]
    ring
  have hLHS : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, x * exp (-t * x ^ 2) * sin (ω * x))
      atTop (𝓝 (∫ x : ℝ, x * exp (-t * x ^ 2) * sin (ω * x))) := by
    have hint : Integrable fun x : ℝ ↦ x * exp (-t * x ^ 2) * sin (ω * x) := by
      refine (integrable_mul_exp_neg_mul_sq ht).norm.mono' (by fun_prop)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    exact intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hbd : Tendsto (fun R : ℝ ↦ -sin (ω * R) * exp (-t * R ^ 2) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun R : ℝ ↦ exp (-t * R ^ 2) / t) (fun R ↦ ?_) ?_
    · rw [norm_div, norm_mul, norm_neg, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _)) ht.le
    · have hexp_lim : Tendsto (fun R : ℝ ↦ exp (-t * R ^ 2)) atTop (𝓝 0) := by
        have hneg : (fun R : ℝ ↦ exp (-t * R ^ 2)) = fun R : ℝ ↦ exp (-(t * R ^ 2)) := by
          ext R; rw [neg_mul]
        rw [hneg]
        exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_const_mul_atTop_of_pos ht).mpr (tendsto_pow_atTop two_ne_zero)))
      simpa using hexp_lim.div_const t
  have hcos : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, exp (-t * x ^ 2) * cos (ω * x))
      atTop (𝓝 (√(π / t) * exp (-ω ^ 2 / (4 * t)))) := by
    have hint : Integrable fun x : ℝ ↦ exp (-t * x ^ 2) * cos (ω * x) := by
      refine (integrable_exp_neg_mul_sq ht).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
    rw [← integral_exp_neg_mul_sq_mul_cos ω ht]
    exact intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hRHS : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, x * exp (-t * x ^ 2) * sin (ω * x))
      atTop (𝓝 (ω / (2 * t) * √(π / t) * exp (-ω ^ 2 / (4 * t)))) := by
    have hfun : (fun R : ℝ ↦ ∫ x in (-R)..R, x * exp (-t * x ^ 2) * sin (ω * x)) =
        fun R : ℝ ↦ -sin (ω * R) * exp (-t * R ^ 2) / t +
          (ω / (2 * t)) * ∫ x in (-R)..R, exp (-t * x ^ 2) * cos (ω * x) := funext hibp
    rw [hfun]
    simpa [mul_assoc] using hbd.add (hcos.const_mul (ω / (2 * t)))
  exact tendsto_nhds_unique hLHS hRHS

private lemma integral_abs_mul_exp_neg_mul_sq {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, |x| * exp (-t * x ^ 2) = t⁻¹ := by
  have h1 : (∫ x in Ioi (0 : ℝ), x * exp (-t * x ^ 2)) = (2 * t)⁻¹ := by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ ↦ -exp (-t * y ^ 2) / (2 * t))
        (x * exp (-t * x ^ 2)) x := fun x _ ↦ by
      have harg : HasDerivAt (fun y : ℝ ↦ -t * y ^ 2) (-2 * t * x) x := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (-t)).congr_deriv (by ring)
      refine (harg.exp.neg.div_const (2 * t)).congr_deriv ?_
      field_simp [ht.ne']
    have hint : IntegrableOn (fun x : ℝ ↦ x * exp (-t * x ^ 2)) (Ioi 0) :=
      (integrable_mul_exp_neg_mul_sq ht).integrableOn
    have hlim : Tendsto (fun x : ℝ ↦ -exp (-t * x ^ 2) / (2 * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun x : ℝ ↦ exp (-t * x ^ 2)) atTop (𝓝 0) := by
        have hneg : (fun x : ℝ ↦ exp (-t * x ^ 2)) = fun x : ℝ ↦ exp (-(t * x ^ 2)) := by
          ext x; rw [neg_mul]
        rw [hneg]
        exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_const_mul_atTop_of_pos ht).mpr (tendsto_pow_atTop two_ne_zero)))
      simpa using (hexp.neg.div_const (2 * t))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    simpa [sub_zero, neg_div, neg_neg, one_div] using hftc
  have habs := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-t * x ^ 2))
  have hcongr : (fun x : ℝ ↦ |x| * exp (-t * |x| ^ 2)) = fun x : ℝ ↦ |x| * exp (-t * x ^ 2) := by
    ext x; rw [sq_abs]
  rw [hcongr, h1] at habs
  rw [habs]
  field_simp [ht.ne']

private lemma integrable_schwinger_prod_mul_sin {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable
      (Function.uncurry fun t x : ℝ ↦
        t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x)))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t x : ℝ ↦
        t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x)))
      ((volume.restrict (Ioi 0)).prod volume) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      p.1 ^ (1 / 2 : ℝ) * exp (-a ^ 2 * p.1) * exp (-p.1 * p.2 ^ 2) *
        (p.2 * sin (ω * p.2))).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine ((integrable_mul_exp_neg_mul_sq ht).norm.const_mul
      (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t))).mono' (by fun_prop) ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg ht.le _), abs_of_pos (exp_pos _), abs_of_pos (exp_pos _),
      abs_mul]
    calc
      t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (|x| * |sin (ω * x)|) ≤
          t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (|x| * 1) := by
        gcongr
        exact abs_sin_le_one _
      _ = t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * |x * exp (-t * x ^ 2)| := by
        rw [abs_mul, abs_of_pos (exp_pos _)]; ring
  · have hmaj : IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 - 1 : ℝ) * exp (-(a ^ 2 * t))) (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := a ^ 2)
        (by norm_num) (sq_pos_of_pos ha)
    refine hmaj.mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    have hpt : ∀ x : ℝ,
        ‖t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x))‖ ≤
          (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t)) * (|x| * exp (-t * x ^ 2)) := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (rpow_nonneg ht.le _), abs_of_pos (exp_pos _), abs_of_pos (exp_pos _),
        abs_mul]
      calc
        t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (|x| * |sin (ω * x)|) ≤
            t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (|x| * 1) := by
          gcongr; exact abs_sin_le_one _
        _ = t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * (|x| * exp (-t * x ^ 2)) := by ring
    have hint_x : Integrable fun x : ℝ ↦
        ‖t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x))‖ := by
      refine ((integrable_mul_exp_neg_mul_sq ht).norm.const_mul
        (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t))).mono' (by fun_prop)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (hpt x).trans_eq ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hint_rhs : Integrable fun x : ℝ ↦
        (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t)) * (|x| * exp (-t * x ^ 2)) := by
      refine ((integrable_mul_exp_neg_mul_sq ht).norm.const_mul
        (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t))).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc
      (∫ x : ℝ, ‖t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x))‖) ≤
          ∫ x : ℝ, (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t)) * (|x| * exp (-t * x ^ 2)) :=
        integral_mono hint_x hint_rhs hpt
      _ = t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * t⁻¹ := by
        rw [integral_const_mul, integral_abs_mul_exp_neg_mul_sq ht]
      _ = t ^ (1 / 2 - 1 : ℝ) * exp (-(a ^ 2 * t)) := by
        rw [← rpow_neg_one t, mul_right_comm, ← rpow_add ht, neg_mul, sub_eq_add_neg]

/-- Integrability of `x ↦ x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * Real.sin (ω * x)` on `ℝ` for
`0 < a`. -/
theorem integrable_mul_sin_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x)) := by
  have hint := (integrable_schwinger_prod_mul_sin ha ω).integral_prod_right
  refine (hint.const_mul (Gamma (3 / 2))⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.uncurry_apply_pair]
  have hschw := rpow_neg_eq_schwinger (α := 3 / 2) (by norm_num) ha x
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num]
    at hschw
  have hcongr : (∫ t in Ioi (0 : ℝ),
        t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x))) =
      (∫ t in Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2)) *
        (x * sin (ω * x)) :=
    integral_mul_const _ _
  rw [hcongr, ← mul_assoc, ← hschw]
  ring

/-- Fourier sine-moment integral: for `0 < a` and `ω ≠ 0`,
`∫ x : ℝ, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * Real.sin (ω * x) = 2 * ω * besselK 0 (a * |ω|)`. -/
theorem integral_mul_sin_rpow_neg_three_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x) = 2 * ω * besselK 0 (a * |ω|) := by
  have hprod := integrable_schwinger_prod_mul_sin ha ω
  calc
    (∫ x : ℝ, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x)) =
        ∫ x : ℝ, (Gamma (3 / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ),
            t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hschw := rpow_neg_eq_schwinger (α := 3 / 2) (by norm_num) ha x
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num]
        at hschw
      rw [integral_mul_const, ← mul_assoc, ← hschw]
      ring
    _ = (Gamma (3 / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * exp (-t * x ^ 2) * (x * sin (ω * x)) := by
      rw [integral_const_mul, ← integral_integral_swap hprod]
    _ = (Gamma (3 / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t)) *
          ∫ x : ℝ, x * exp (-t * x ^ 2) * sin (ω * x) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    _ = (√π / 2)⁻¹ * (√π * ω / 2 *
          ∫ t in Ioi (0 : ℝ), t ^ (0 - 1 : ℝ) * exp (-a ^ 2 * t - ω ^ 2 / (4 * t))) := by
      rw [gamma_three_halves]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [integral_mul_exp_neg_mul_sq_mul_sin ω ht, sqrt_div pi_nonneg, Real.sqrt_eq_rpow t,
        show (0 - 1 : ℝ) = -1 by norm_num, rpow_neg_one, sub_eq_add_neg, exp_add, neg_div]
      have hsq : t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ) = 1 :=
        div_self (rpow_pos_of_pos ht (1 / 2)).ne'
      calc
        t ^ (1 / 2 : ℝ) * exp (-a ^ 2 * t) * (ω / (2 * t) * (√π / t ^ (1 / 2 : ℝ)) *
            exp (-(ω ^ 2 / (4 * t)))) =
            (√π * ω / 2) * (t ^ (1 / 2 : ℝ) / t ^ (1 / 2 : ℝ)) * t⁻¹ *
              (exp (-a ^ 2 * t) * exp (-(ω ^ 2 / (4 * t)))) := by
          ring
        _ = √π * ω / 2 * (t⁻¹ * (exp (-a ^ 2 * t) * exp (-(ω ^ 2 / (4 * t))))) := by
          rw [hsq, mul_one]; ring
    _ = 2 * ω * besselK 0 (a * |ω|) := by
      rw [integral_rpow_mul_exp_neg_sub_div_Ioi 0 ha hω, rpow_zero, one_mul]
      have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      field_simp [hpi]

/-- Symmetric improper Fourier cosine integral of `(x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ)`: for
`0 < a` and `ω ≠ 0`,
`Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * Real.cos (ω * x))
  atTop (𝓝 (2 * besselK 0 (a * |ω|)))`. -/
theorem tendsto_integral_cos_rpow_neg_one_half {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x))
      atTop (𝓝 (2 * besselK 0 (a * |ω|))) := by
  let u : ℝ → ℝ := fun x ↦ (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ)
  let u' : ℝ → ℝ := fun x ↦ -x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)
  let v : ℝ → ℝ := fun x ↦ sin (ω * x) / ω
  let v' : ℝ → ℝ := fun x ↦ cos (ω * x)
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hpos : x ^ 2 + a ^ 2 ≠ 0 := (by positivity : 0 < x ^ 2 + a ^ 2).ne'
    have hbase : HasDerivAt (fun y : ℝ ↦ y ^ 2 + a ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
    refine (hbase.rpow_const (Or.inl hpos)).congr_deriv ?_
    dsimp only [u']
    rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num]
    ring
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have hsin : HasDerivAt (fun y : ℝ ↦ sin (ω * y)) (ω * cos (ω * x)) x := by
      refine ((hasDerivAt_sin (ω * x)).comp x
        ((hasDerivAt_const x ω).mul (hasDerivAt_id x))).congr_deriv ?_
      ring
    refine (hsin.div_const ω).congr_deriv ?_
    dsimp only [v']
    field_simp [hω]
  have hibp (R : ℝ) :
      ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) =
        2 * (R ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * R) / ω +
          ω⁻¹ * ∫ x in (-R)..R, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x) := by
    have hcu' : Continuous u' :=
      continuous_id.neg.mul (continuous_sq_add_rpow ha (-3 / 2))
    have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := R) (u := u) (u' := u') (v := v) (v' := v')
      (fun x _ ↦ hu x) (fun x _ ↦ hv x)
      (hcu'.intervalIntegrable (-R) R)
      ((by fun_prop : Continuous v').intervalIntegrable (-R) R)
    have hR : (∫ x in (-R)..R, u' x * v x) =
        -(ω⁻¹ * ∫ x in (-R)..R, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [u', v]
      ring
    change ∫ x in (-R)..R, u x * v' x = _
    rw [heq, hR]
    dsimp only [u, v]
    rw [neg_sq, mul_neg, sin_neg]
    ring
  have hbd : Tendsto (fun R : ℝ ↦ 2 * (R ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * R) / ω)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ (2 / |ω|) * R⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_two,
        abs_of_pos (rpow_pos_of_pos (by positivity : 0 < R ^ 2 + a ^ 2) _)]
      have hle : (R ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) ≤ R⁻¹ := by
        calc
          (R ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) ≤ (R ^ 2) ^ (-1 / 2 : ℝ) :=
            rpow_le_rpow_of_nonpos (sq_pos_of_pos hR) (by linarith [sq_nonneg a]) (by norm_num)
          _ = R⁻¹ := by
            rw [← rpow_natCast R 2, ← rpow_mul hR.le]
            norm_num
            rw [rpow_neg_one]
      calc
        2 * (R ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * |sin (ω * R)| / |ω| ≤
            2 * R⁻¹ * 1 / |ω| := by
          gcongr
          exact abs_sin_le_one _
        _ = (2 / |ω|) * R⁻¹ := by ring
    · simpa using tendsto_inv_atTop_zero.const_mul (2 / |ω|)
  have hint_sin : Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x))
      atTop (𝓝 (2 * ω * besselK 0 (a * |ω|))) := by
    rw [← integral_mul_sin_rpow_neg_three_halves ha hω]
    exact intervalIntegral_tendsto_integral (integrable_mul_sin_rpow_neg_three_halves ha ω)
      tendsto_neg_atTop_atBot tendsto_id
  have hfun : (fun R : ℝ ↦ ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x)) =
      fun R : ℝ ↦ 2 * (R ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * R) / ω +
        ω⁻¹ * ∫ x in (-R)..R, x * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * sin (ω * x) := funext hibp
  rw [hfun]
  have hlim := hbd.add (hint_sin.const_mul ω⁻¹)
  rw [zero_add, show ω⁻¹ * (2 * ω * besselK 0 (a * |ω|)) = 2 * besselK 0 (a * |ω|) by
    field_simp [hω]] at hlim
  exact hlim

/-- Symmetric improper Fourier exponential integral of `(x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ)`: for
`0 < a` and `ω ≠ 0`,
`Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ω * x)) atTop (𝓝 (2 * besselK 0 (a * |ω|) : ℂ))`. -/
theorem tendsto_integral_cexp_rpow_neg_one_half {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
        (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x))
      atTop (𝓝 (2 * besselK 0 (a * |ω|) : ℂ)) := by
  have hsin_zero (R : ℝ) :
      ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * x) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (f := fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * x))
    rw [neg_neg] at hcomp
    have hneg : (∫ x in (-R)..R, ((-x) ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * (-x))) =
        -∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [neg_sq, mul_neg, sin_neg, mul_neg]
    linarith
  have heq (R : ℝ) :
      (∫ x in (-R)..R,
          (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
        ((∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) : ℝ) : ℂ) := by
    have hsplit : (fun x : ℝ ↦
          (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
        fun x : ℝ ↦ (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) : ℝ) : ℂ) -
          Complex.I * (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * x) : ℝ) : ℂ) := by
      ext x
      have harg : -Complex.I * (ω : ℂ) * (x : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        cos_neg, sin_neg]
      push_cast
      ring
    have hcont1 : IntervalIntegrable
        (fun x : ℝ ↦ (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) : ℝ) : ℂ))
        volume (-R) R :=
      (Complex.continuous_ofReal.comp
        ((continuous_sq_add_rpow ha (-1 / 2)).mul (by fun_prop))).intervalIntegrable _ _
    have hcont2 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.I * (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * sin (ω * x) : ℝ) : ℂ))
        volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_sq_add_rpow ha (-1 / 2)).mul (by fun_prop)))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hcont1 hcont2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero R,
      Complex.ofReal_zero, mul_zero, sub_zero]
  have hfun : (fun R : ℝ ↦ ∫ x in (-R)..R,
        (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
      fun R : ℝ ↦ ((∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) : ℝ) : ℂ) :=
    funext heq
  rw [hfun]
  have ht := (Complex.continuous_ofReal.tendsto (2 * besselK 0 (a * |ω|))).comp
    (tendsto_integral_cos_rpow_neg_one_half ha hω)
  rw [show (2 * besselK 0 (a * |ω|) : ℂ) = ((2 * besselK 0 (a * |ω|) : ℝ) : ℂ) by
    push_cast; ring]
  exact ht

/-- Symmetric improper Fourier cosine integral of `x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)`: for
`0 < a` and `ω ≠ 0`, the integral on `(-R)..R` converges to
`2 * besselK 0 (a * |ω|) - 2 * a * |ω| * besselK 1 (a * |ω|)`. -/
theorem tendsto_integral_sq_mul_rpow_neg_three_halves_cos {a ω : ℝ}
    (ha : 0 < a) (hω : ω ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
        x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x))
      atTop (𝓝 (2 * besselK 0 (a * |ω|) - 2 * a * |ω| * besselK 1 (a * |ω|))) := by
  have heq (R : ℝ) :
      (∫ x in (-R)..R, x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x)) =
        (∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x)) -
          a ^ 2 * ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x) := by
    have hsplit : (fun x : ℝ ↦ x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x)) =
        fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) -
          a ^ 2 * ((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x)) := by
      ext x
      have hr : 0 < x ^ 2 + a ^ 2 := by positivity
      have hpow : (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) =
          (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) := by
        nth_rw 1 [← rpow_one (x ^ 2 + a ^ 2)]
        rw [← rpow_add hr]
        norm_num
      calc
        x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x) =
            ((x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) -
              a ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)) * cos (ω * x) := by
          ring
        _ = (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x) -
              a ^ 2 * ((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x)) := by
          rw [hpow]; ring
    have hc1 : IntervalIntegrable
        (fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x)) volume (-R) R :=
      ((continuous_sq_add_rpow ha (-1 / 2)).mul (by fun_prop)).intervalIntegrable _ _
    have hc2 : IntervalIntegrable
        (fun x : ℝ ↦ a ^ 2 * ((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x))) volume (-R) R :=
      (continuous_const.mul ((continuous_sq_add_rpow ha (-3 / 2)).mul
        (by fun_prop))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul]
  have h1 := tendsto_integral_cos_rpow_neg_one_half ha hω
  have h2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x))
      atTop (𝓝 (2 * |ω| / a * besselK 1 (a * |ω|))) := by
    rw [← integral_cos_rpow_neg_three_halves ha hω]
    exact intervalIntegral_tendsto_integral (integrable_cos_rpow_neg_three_halves ha ω)
      tendsto_neg_atTop_atBot tendsto_id
  have hlim := h1.sub (h2.const_mul (a ^ 2))
  have hfun : (fun R : ℝ ↦ ∫ x in (-R)..R, x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x)) =
      fun R : ℝ ↦ (∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) * cos (ω * x)) -
        a ^ 2 * ∫ x in (-R)..R, (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) * cos (ω * x) := funext heq
  rw [hfun]
  have hval : 2 * besselK 0 (a * |ω|) - a ^ 2 * (2 * |ω| / a * besselK 1 (a * |ω|)) =
      2 * besselK 0 (a * |ω|) - 2 * a * |ω| * besselK 1 (a * |ω|) := by
    field_simp [ha.ne']
  rwa [hval] at hlim

/-- Symmetric improper Fourier exponential integral of `x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ)`:
for `0 < a` and `ω ≠ 0`, the integral on `(-R)..R` converges to
`(2 * besselK 0 (a * |ω|) - 2 * a * |ω| * besselK 1 (a * |ω|) : ℂ)`. -/
theorem tendsto_integral_sq_mul_rpow_neg_three_halves_cexp {a ω : ℝ}
    (ha : 0 < a) (hω : ω ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
        ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x))
      atTop (𝓝 (2 * besselK 0 (a * |ω|) - 2 * a * |ω| * besselK 1 (a * |ω|) : ℂ)) := by
  have heq (R : ℝ) :
      (∫ x in (-R)..R,
          ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
        (∫ x in (-R)..R,
          (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) -
          (a : ℂ) ^ 2 * ∫ x in (-R)..R,
            (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) := by
    have hsplit : (fun x : ℝ ↦
          ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
        fun x : ℝ ↦
          (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) -
            (a : ℂ) ^ 2 *
              ((((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ω * x)) := by
      ext x
      have hr : 0 < x ^ 2 + a ^ 2 := by positivity
      have hpow : (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) =
          (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) := by
        nth_rw 1 [← rpow_one (x ^ 2 + a ^ 2)]
        rw [← rpow_add hr]
        norm_num
      have hreal : x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) =
          (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) - a ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) := by
        calc
          x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) =
              (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) -
                a ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) := by ring
          _ = (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) - a ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) := by
            rw [hpow]
      rw [hreal]
      push_cast
      ring
    have hc1 : IntervalIntegrable (fun x : ℝ ↦
        (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x))
        volume (-R) R :=
      ((Complex.continuous_ofReal.comp (continuous_sq_add_rpow ha (-1 / 2))).mul
        (by fun_prop)).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun x : ℝ ↦
        (a : ℂ) ^ 2 * ((((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ω * x)))
        volume (-R) R :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_sq_add_rpow ha (-3 / 2))).mul (by fun_prop))).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul]
  have h1 := tendsto_integral_cexp_rpow_neg_one_half ha hω
  have h2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R,
        (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x))
      atTop (𝓝 (2 * |ω| / a * besselK 1 (a * |ω|) : ℂ)) := by
    rw [← integral_cexp_rpow_neg_three_halves ha hω]
    exact intervalIntegral_tendsto_integral (integrable_cexp_rpow_neg_three_halves ha ω)
      tendsto_neg_atTop_atBot tendsto_id
  have hlim := h1.sub (h2.const_mul ((a : ℂ) ^ 2))
  have hfun : (fun R : ℝ ↦ ∫ x in (-R)..R,
        ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
      fun R : ℝ ↦
        (∫ x in (-R)..R,
          (((x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) -
          (a : ℂ) ^ 2 * ∫ x in (-R)..R,
            (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) :=
    funext heq
  rw [hfun]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hval : (2 * besselK 0 (a * |ω|) : ℂ) -
        (a : ℂ) ^ 2 * (2 * |ω| / a * besselK 1 (a * |ω|) : ℂ) =
      (2 * besselK 0 (a * |ω|) - 2 * a * |ω| * besselK 1 (a * |ω|) : ℂ) := by
    field_simp [haC]
  rwa [hval] at hlim

/-- Integrability of `x ↦ x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)` on `ℝ` for `0 < a`. -/
theorem integrable_sq_mul_rpow_neg_five_halves {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)) := by
  have hcongr : (fun x : ℝ ↦ x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)) =
      fun x : ℝ ↦ (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) - a ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) := by
    ext x
    have hr : 0 < x ^ 2 + a ^ 2 := by positivity
    have hpow : (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) =
        (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) := by
      nth_rw 1 [← rpow_one (x ^ 2 + a ^ 2)]
      rw [← rpow_add hr]
      norm_num
    calc
      x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) =
          (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) -
            a ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) := by ring
      _ = (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) - a ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) := by
        rw [hpow]
  rw [hcongr]
  exact (integrable_rpow_neg_three_halves ha).sub
    ((integrable_rpow_neg_five_halves ha).const_mul _)

/-- Fourier exponential integral of `x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)` for `0 < a` and
`ω ≠ 0`. -/
theorem integral_cexp_sq_mul_rpow_neg_five_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ω * x) =
      (2 * |ω| / (3 * a) * besselK 1 (a * |ω|) - 2 * ω ^ 2 / 3 * besselK 0 (a * |ω|) : ℂ) := by
  have hcongr : (fun x : ℝ ↦
        ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) =
      fun x : ℝ ↦
        (((x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) -
          (a : ℂ) ^ 2 *
            ((((x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x)) := by
    ext x
    have hr : 0 < x ^ 2 + a ^ 2 := by positivity
    have hpow : (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) =
        (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) := by
      nth_rw 1 [← rpow_one (x ^ 2 + a ^ 2)]
      rw [← rpow_add hr]
      norm_num
    have hreal : x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) =
        (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) - a ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) := by
      calc
        x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) =
            (x ^ 2 + a ^ 2) * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) -
              a ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) := by ring
        _ = (x ^ 2 + a ^ 2) ^ (-3 / 2 : ℝ) - a ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) := by
          rw [hpow]
    rw [hreal]
    push_cast
    ring
  rw [hcongr, integral_sub (integrable_cexp_rpow_neg_three_halves ha ω)
      ((integrable_cexp_rpow_neg_five_halves ha ω).const_mul _),
    integral_const_mul, integral_cexp_rpow_neg_three_halves ha hω,
    integral_cexp_rpow_neg_five_halves_eq_besselK_zero_add ha hω]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp [haC]
  ring

/-- Fourier cosine integral of `x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ)` for `0 < a` and
`ω ≠ 0`. -/
theorem integral_cos_sq_mul_rpow_neg_five_halves {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    ∫ x : ℝ, x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * cos (ω * x) =
      2 * |ω| / (3 * a) * besselK 1 (a * |ω|) - 2 * ω ^ 2 / 3 * besselK 0 (a * |ω|) := by
  have hint : Integrable fun x : ℝ ↦
      ((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * x) := by
    refine (integrable_sq_mul_rpow_neg_five_halves ha).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp
        (continuous_id.pow 2 |>.mul (continuous_sq_add_rpow ha (-5 / 2)))).mul
        (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (rpow_nonneg (by positivity) _))]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (rpow_nonneg (by positivity) _))
        (norm_cexp_neg_I_mul_mul ω x)
  have h := congrArg Complex.re (integral_cexp_sq_mul_rpow_neg_five_halves ha hω)
  rw [← RCLike.re_to_complex, ← integral_re hint] at h
  dsimp only [RCLike.re_to_complex] at h
  have hcongr : (fun x : ℝ ↦
        (((x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ω * x)).re) =
      fun x : ℝ ↦ x ^ 2 * (x ^ 2 + a ^ 2) ^ (-5 / 2 : ℝ) * cos (ω * x) := by
    ext x
    rw [Complex.re_ofReal_mul, cexp_neg_I_mul_mul_re]
  have hrhs : (2 * ((|ω| : ℝ) : ℂ) / (3 * (a : ℂ)) * (besselK 1 (a * |ω|) : ℂ) -
        2 * (ω : ℂ) ^ 2 / 3 * (besselK 0 (a * |ω|) : ℂ)).re =
      2 * |ω| / (3 * a) * besselK 1 (a * |ω|) - 2 * ω ^ 2 / 3 * besselK 0 (a * |ω|) := by
    rw [show (2 * ((|ω| : ℝ) : ℂ) / (3 * (a : ℂ)) * (besselK 1 (a * |ω|) : ℂ) -
        2 * (ω : ℂ) ^ 2 / 3 * (besselK 0 (a * |ω|) : ℂ)) =
        ((2 * |ω| / (3 * a) * besselK 1 (a * |ω|) - 2 * ω ^ 2 / 3 * besselK 0 (a * |ω|) : ℝ) : ℂ)
      by push_cast; ring, Complex.ofReal_re]
  rw [hcongr, hrhs] at h
  exact h

end Real

end
