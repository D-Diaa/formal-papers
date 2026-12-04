module

public import PaperLib.Statistics.Estimation.Circular.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Series of Circular Chordal Distance and Measure Uniqueness

This module establishes the exact trigonometric integrals and uniformly convergent Fourier series
expansions of `|sin (φ / 2)|` and `PaperLib.Statistics.circularChordalDist`, together with measure
uniqueness theorems for Borel measures supported on `PaperLib.Statistics.circleDomain` (`[0, 2π)`):

1. **Half-angle trigonometric integrals and Fourier expansions**: exact interval integrals of
   `sin (φ / 2)`, `sin (φ / 2) * cos (r * φ)`, and `sin (φ / 2) * sin (r * φ)` on `[0, 2π]`, the
   continuous lift `PaperLib.Statistics.absSinHalfAddCircle` to `AddCircle (2 * π)`, uniform and
   pointwise `HasSum` Fourier series expansions of `|sin (φ / 2)|` and
   `PaperLib.Statistics.circularChordalDist`, and positive-frequency cosine series representations.
2. **Measure uniqueness on `[0, 2π)`**: pushforward invariance under
   `PaperLib.Statistics.circleWrap`, measure determination from pushforwards to `AddCircle (2 * π)`
   and along `PaperLib.Statistics.circleEmbed`, and uniqueness of finite measures on
   `PaperLib.Statistics.circleDomain` from their integer trigonometric moments
   `PaperLib.Statistics.circTrigMoment` via the Stone–Weierstrass theorem on `AddCircle (2 * π)`.

## Main declarations

- `PaperLib.Statistics.intervalIntegral_sin_half`,
  `PaperLib.Statistics.intervalIntegral_sin_half_mul_cos`,
  `PaperLib.Statistics.intervalIntegral_sin_half_mul_cos_nat`,
  `PaperLib.Statistics.intervalIntegral_sin_half_mul_sin`: exact half-angle trigonometric integrals
  on `[0, 2π]`.
- `PaperLib.Statistics.absSinHalfAddCircle`,
  `PaperLib.Statistics.fourierCoeff_absSinHalfAddCircle`,
  `PaperLib.Statistics.summable_fourierCoeff_absSinHalfAddCircle`,
  `PaperLib.Statistics.hasSum_fourier_absSinHalfAddCircle`: continuous lift of `|sin (φ / 2)|` to
  `AddCircle (2 * π)` and uniform convergence of its Fourier series.
- `PaperLib.Statistics.hasSum_abs_sin_half_complex`, `PaperLib.Statistics.hasSum_abs_sin_half_cos`,
  `PaperLib.Statistics.abs_sin_half_eq_tsum_cos`,
  `PaperLib.Statistics.hasSum_circularChordalDist_complex`,
  `PaperLib.Statistics.hasSum_circularChordalDist_cos`,
  `PaperLib.Statistics.circularChordalDist_eq_tsum_cos`: complex-exponential and cosine Fourier
  series of `|sin (φ / 2)|` and `circularChordalDist`.
- `PaperLib.Statistics.circTrigMoment_neg`, `PaperLib.Statistics.map_circleWrap_eq_self`,
  `PaperLib.Statistics.eq_of_map_addCircle_eq`, `PaperLib.Statistics.eq_of_circTrigMoment_eq`,
  `PaperLib.Statistics.eq_of_map_circleEmbed_eq`: moment conjugation and measure uniqueness on
  `[0, 2π)`.

## References

- S. Rao Jammalamadaka and Ashis SenGupta, *Topics in Circular Statistics*, World Scientific, 2001,
  doi:10.1142/4031.
- Kanti V. Mardia and Peter E. Jupp, *Directional Statistics*, Wiley, 1999,
  doi:10.1002/9780470316979.
- Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace PaperLib.Statistics

/-! ### Half-Angle Trigonometric Integrals on `[0, 2π]` -/

/-- Exact integral `∫_{0}^{2π} sin (φ / 2) dφ = 4`. -/
theorem intervalIntegral_sin_half :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (φ / 2) = 4 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -2 * Real.cos (t / 2)) (Real.sin (x / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    convert h1.cos.const_mul (-2 : ℝ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((by fun_prop : Continuous (fun t : ℝ ↦ Real.sin (t / 2))).intervalIntegrable
      0 (2 * Real.pi))]
  rw [mul_div_cancel_left₀ _ two_ne_zero, zero_div, Real.cos_pi, Real.cos_zero]
  norm_num

private lemma two_mul_add_one_ne_zero (r : ℤ) : ((r : ℝ) + 1 / 2 : ℝ) ≠ 0 := by
  have h2 : (2 * r + 1 : ℤ) ≠ 0 := by omega
  have h2r : (2 * (r : ℝ) + 1 : ℝ) ≠ 0 := by exact_mod_cast h2
  rw [show (r : ℝ) + 1 / 2 = (2 * (r : ℝ) + 1) / 2 by ring]
  exact div_ne_zero h2r two_ne_zero

private lemma two_mul_sub_one_ne_zero (r : ℤ) : ((r : ℝ) - 1 / 2 : ℝ) ≠ 0 := by
  have h2 : (2 * r - 1 : ℤ) ≠ 0 := by omega
  have h2r : (2 * (r : ℝ) - 1 : ℝ) ≠ 0 := by exact_mod_cast h2
  rw [show (r : ℝ) - 1 / 2 = (2 * (r : ℝ) - 1) / 2 by ring]
  exact div_ne_zero h2r two_ne_zero

/-- Exact trigonometric integral `∫_{0}^{2π} sin (φ / 2) * cos (r * φ) dφ = -4 / (4 r² - 1)`
for all `r : ℤ`. -/
theorem intervalIntegral_sin_half_mul_cos (r : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (φ / 2) * Real.cos ((r : ℝ) * φ) =
      -4 / (4 * (r : ℝ) ^ 2 - 1) := by
  set a : ℝ := (r : ℝ) + 1 / 2
  set b : ℝ := (r : ℝ) - 1 / 2
  have ha_ne : a ≠ 0 := two_mul_add_one_ne_zero r
  have hb_ne : b ≠ 0 := two_mul_sub_one_ne_zero r
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (-Real.cos (a * t) / a + Real.cos (b * t) / b))
        (Real.sin (x / 2) * Real.cos ((r : ℝ) * x)) x := by
    intro x
    have hlin_a : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hlin_b : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have hda : HasDerivAt (fun t : ℝ ↦ -Real.cos (a * t) / a) (Real.sin (a * x)) x := by
      convert hlin_a.cos.neg.div_const a using 1
      field_simp
    have hdb : HasDerivAt (fun t : ℝ ↦ Real.cos (b * t) / b) (-Real.sin (b * x)) x := by
      convert hlin_b.cos.div_const b using 1
      field_simp
    convert (hda.add hdb).const_mul (1 / 2 : ℝ) using 1
    have h1 : a * x = (r : ℝ) * x + x / 2 := by simp only [a]; ring
    have h2 : b * x = (r : ℝ) * x - x / 2 := by simp only [b]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((by fun_prop : Continuous
      (fun t : ℝ ↦ Real.sin (t / 2) * Real.cos ((r : ℝ) * t))).intervalIntegrable
      0 (2 * Real.pi))]
  have hcos_a : Real.cos (a * (2 * Real.pi)) = -1 := by
    rw [show a * (2 * Real.pi) = Real.pi + (r : ℝ) * (2 * Real.pi) by simp only [a]; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hcos_b : Real.cos (b * (2 * Real.pi)) = -1 := by
    rw [show b * (2 * Real.pi) = -Real.pi + (r : ℝ) * (2 * Real.pi) by simp only [b]; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi]
  rw [hcos_a, hcos_b]
  simp only [mul_zero, Real.cos_zero]
  have hden : (4 * (r : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
    rw [show 4 * (r : ℝ) ^ 2 - 1 = 4 * (a * b) by simp only [a, b]; ring]
    exact mul_ne_zero (by norm_num) (mul_ne_zero ha_ne hb_ne)
  have h2p : (2 * (r : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : (2 * r + 1 : ℤ) ≠ 0)
  have h2m : (2 * (r : ℝ) - 1) ≠ 0 := by exact_mod_cast (by omega : (2 * r - 1 : ℤ) ≠ 0)
  simp only [a, b]
  rw [eq_div_iff hden, show (r : ℝ) + 1 / 2 = (2 * (r : ℝ) + 1) / 2 by ring,
    show (r : ℝ) - 1 / 2 = (2 * (r : ℝ) - 1) / 2 by ring]
  field_simp [h2p, h2m]
  ring

/-- Natural-number form of `PaperLib.Statistics.intervalIntegral_sin_half_mul_cos`. -/
theorem intervalIntegral_sin_half_mul_cos_nat (k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (φ / 2) * Real.cos ((k : ℝ) * φ) =
      -4 / (4 * (k : ℝ) ^ 2 - 1) := by
  simpa using intervalIntegral_sin_half_mul_cos (k : ℤ)

/-- Exact trigonometric integral `∫_{0}^{2π} sin (φ / 2) * sin (r * φ) dφ = 0` for all `r : ℤ`. -/
theorem intervalIntegral_sin_half_mul_sin (r : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (φ / 2) * Real.sin ((r : ℝ) * φ) = 0 := by
  set a : ℝ := (r : ℝ) + 1 / 2
  set b : ℝ := (r : ℝ) - 1 / 2
  have ha_ne : a ≠ 0 := two_mul_add_one_ne_zero r
  have hb_ne : b ≠ 0 := two_mul_sub_one_ne_zero r
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sin (b * t) / b - Real.sin (a * t) / a))
        (Real.sin (x / 2) * Real.sin ((r : ℝ) * x)) x := by
    intro x
    have hlin_a : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hlin_b : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have hda : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / a) (Real.cos (a * x)) x := by
      convert hlin_a.sin.div_const a using 1
      field_simp
    have hdb : HasDerivAt (fun t : ℝ ↦ Real.sin (b * t) / b) (Real.cos (b * x)) x := by
      convert hlin_b.sin.div_const b using 1
      field_simp
    convert (hdb.sub hda).const_mul (1 / 2 : ℝ) using 1
    have h1 : a * x = (r : ℝ) * x + x / 2 := by simp only [a]; ring
    have h2 : b * x = (r : ℝ) * x - x / 2 := by simp only [b]; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((by fun_prop : Continuous
      (fun t : ℝ ↦ Real.sin (t / 2) * Real.sin ((r : ℝ) * t))).intervalIntegrable
      0 (2 * Real.pi))]
  have hsin_a : Real.sin (a * (2 * Real.pi)) = 0 := by
    rw [show a * (2 * Real.pi) = Real.pi + (r : ℝ) * (2 * Real.pi) by simp only [a]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi]
  have hsin_b : Real.sin (b * (2 * Real.pi)) = 0 := by
    rw [show b * (2 * Real.pi) = -Real.pi + (r : ℝ) * (2 * Real.pi) by simp only [b]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hsin_a, hsin_b]
  simp

/-! ### Uniformly Convergent Fourier Series of `|sin (φ / 2)|` and `circularChordalDist` -/

/-- Positivity of the period `2 * π` as a scoped `Fact` instance for `AddCircle` Fourier API. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def absSinHalfFun (φ : ℝ) : ℂ := ((|Real.sin (φ / 2)| : ℝ) : ℂ)

private lemma continuous_absSinHalfFun : Continuous absSinHalfFun :=
  Complex.continuous_ofReal.comp (continuous_abs.comp (Real.continuous_sin.comp
    (continuous_id.div_const 2)))

/-- Continuous lift of `φ ↦ (|sin (φ / 2)| : ℂ)` to `AddCircle (2 * Real.pi)`. -/
def absSinHalfAddCircle : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := AddCircle.liftIco (2 * Real.pi) 0 absSinHalfFun
  continuous_toFun := by
    refine AddCircle.liftIco_zero_continuous ?_ continuous_absSinHalfFun.continuousOn
    simp [absSinHalfFun]

@[simp]
theorem absSinHalfAddCircle_coe (φ : ℝ) :
    absSinHalfAddCircle (φ : AddCircle (2 * Real.pi)) = ((|Real.sin (φ / 2)| : ℝ) : ℂ) := by
  have hmem : circleWrap φ ∈ Set.Ico 0 (2 * Real.pi) :=
    (mem_circleDomain_iff _).mp (circleWrap_mem_circleDomain φ)
  have hdiv : φ = circleWrap φ + (toIcoDiv Real.two_pi_pos 0 φ : ℤ) * (2 * Real.pi) := by
    rw [circleWrap_def]
    exact (toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 φ).symm
  have hcoe : (φ : AddCircle (2 * Real.pi)) = (circleWrap φ : AddCircle (2 * Real.pi)) := by
    conv_lhs => rw [hdiv]
    rw [QuotientAddGroup.mk_add, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
    simp [AddCircle.coe_period]
  rw [hcoe]
  have hfn : absSinHalfAddCircle (circleWrap φ : AddCircle (2 * Real.pi)) =
      AddCircle.liftIco (2 * Real.pi) 0 absSinHalfFun
        (circleWrap φ : AddCircle (2 * Real.pi)) := rfl
  rw [hfn, AddCircle.liftIco_zero_coe_apply hmem]
  simp only [absSinHalfFun, Complex.ofReal_inj]
  have hhalf : φ / 2 = circleWrap φ / 2 + (toIcoDiv Real.two_pi_pos 0 φ : ℤ) * Real.pi := by
    conv_lhs => rw [hdiv]
    ring
  rw [hhalf, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Exact `r`-th Fourier coefficient of `PaperLib.Statistics.absSinHalfAddCircle` on
`AddCircle (2 * π)`. -/
theorem fourierCoeff_absSinHalfAddCircle (r : ℤ) :
    fourierCoeff absSinHalfAddCircle r =
      ((-2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  have hfn : (absSinHalfAddCircle : AddCircle (2 * Real.pi) → ℂ) =
      AddCircle.liftIco (2 * Real.pi) 0 absSinHalfFun := rfl
  rw [hfn, fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, add_sub_cancel_left, zero_add]
  have hint_eq :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        fourier (-r) (φ : AddCircle (2 * Real.pi)) • absSinHalfFun φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (((Real.sin (φ / 2) * Real.cos ((r : ℝ) * φ) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (φ / 2) * Real.sin ((r : ℝ) * φ) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr_Ioo_of_le Real.two_pi_pos.le fun φ hφ ↦ ?_
    have hsin_nonneg : 0 ≤ Real.sin (φ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    rw [smul_eq_mul, fourier_coe_apply]
    simp only [absSinHalfFun, abs_of_nonneg hsin_nonneg]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-r) * ↑φ / ↑(2 * Real.pi) =
        ((-((r : ℝ) * φ) : ℝ) : ℂ) * Complex.I := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast
      field_simp [hpi]
    rw [hexp, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hint_eq, intervalIntegral.integral_sub
    ((by fun_prop : Continuous
      (fun φ : ℝ ↦ ((Real.sin (φ / 2) * Real.cos ((r : ℝ) * φ) : ℝ) : ℂ))).intervalIntegrable
      _ _)
    ((by fun_prop : Continuous
      (fun φ : ℝ ↦ Complex.I *
        ((Real.sin (φ / 2) * Real.sin ((r : ℝ) * φ) : ℝ) : ℂ))).intervalIntegrable
      _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral_sin_half_mul_cos,
    intervalIntegral_sin_half_mul_sin]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma summable_inv_four_mul_sq_sub_one :
    Summable (fun r : ℤ ↦ (4 * (r : ℝ) ^ 2 - 1)⁻¹) := by
  have hbase : Summable (fun r : ℤ ↦ ((r : ℝ) ^ 2)⁻¹) := by
    simpa [one_div] using (Real.summable_one_div_int_pow.mpr one_lt_two)
  refine Summable.of_norm_bounded_eventually (hbase.mul_left (1 / 3 : ℝ)) ?_
  rw [Filter.eventually_cofinite]
  have hsub : {r : ℤ | ¬ ‖(4 * (r : ℝ) ^ 2 - 1)⁻¹‖ ≤ (1 / 3 : ℝ) * ((r : ℝ) ^ 2)⁻¹} ⊆
      ({0} : Set ℤ) := by
    intro r hr
    rw [Set.mem_ofPred_eq] at hr
    rw [Set.mem_singleton_iff]
    by_contra hr0
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have habsr : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
      nlinarith [sq_abs (r : ℝ)]
    have hpos : 0 < 4 * (r : ℝ) ^ 2 - 1 := by linarith
    have hinv : (4 * (r : ℝ) ^ 2 - 1)⁻¹ ≤ (3 * (r : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    apply hr
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      (4 * (r : ℝ) ^ 2 - 1)⁻¹ ≤ (3 * (r : ℝ) ^ 2)⁻¹ := hinv
      _ = (1 / 3 : ℝ) * ((r : ℝ) ^ 2)⁻¹ := by ring
  exact (Set.finite_singleton (0 : ℤ)).subset hsub

/-- Summability of the Fourier coefficients of `PaperLib.Statistics.absSinHalfAddCircle`. -/
theorem summable_fourierCoeff_absSinHalfAddCircle :
    Summable (fourierCoeff absSinHalfAddCircle) := by
  have hsum : Summable (fun r : ℤ ↦ (-2 / Real.pi) * (4 * (r : ℝ) ^ 2 - 1)⁻¹) :=
    summable_inv_four_mul_sq_sub_one.mul_left (-2 / Real.pi)
  have hcomp : Summable (fun r : ℤ ↦ (((-2 / Real.pi) * (4 * (r : ℝ) ^ 2 - 1)⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable hsum
  refine hcomp.congr fun r ↦ ?_
  rw [fourierCoeff_absSinHalfAddCircle r]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Uniform convergence of the Fourier series of `PaperLib.Statistics.absSinHalfAddCircle` in
`C(AddCircle (2 * π), ℂ)`. -/
theorem hasSum_fourier_absSinHalfAddCircle :
    HasSum (fun r : ℤ ↦ fourierCoeff absSinHalfAddCircle r • fourier r) absSinHalfAddCircle :=
  hasSum_fourier_series_of_summable summable_fourierCoeff_absSinHalfAddCircle

/-- Pointwise complex Fourier series expansion of `|sin (φ / 2)|` on `ℝ`. -/
theorem hasSum_abs_sin_half_complex (φ : ℝ) :
    HasSum
      (fun r : ℤ ↦ ((-2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * r * φ))
      ((|Real.sin (φ / 2)| : ℝ) : ℂ) := by
  have hpt := has_pointwise_sum_fourier_series_of_summable
    summable_fourierCoeff_absSinHalfAddCircle (φ : AddCircle (2 * Real.pi))
  rw [absSinHalfAddCircle_coe] at hpt
  refine hpt.congr_fun fun r ↦ ?_
  rw [fourierCoeff_absSinHalfAddCircle r, smul_eq_mul, fourier_coe_apply]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Pointwise real Fourier cosine series expansion of `|sin (φ / 2)|` over `ℤ`. -/
theorem hasSum_abs_sin_half_cos (φ : ℝ) :
    HasSum (fun r : ℤ ↦ (-2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) * Real.cos (r * φ))
      |Real.sin (φ / 2)| := by
  have hre := Complex.reCLM.hasSum (hasSum_abs_sin_half_complex φ)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun r ↦ ?_
  have hmul : Complex.I * (r : ℂ) * (φ : ℂ) = (((r : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma tsum_even_int_eq_zero_add_two_mul {f : ℤ → ℝ}
    (hf_even : ∀ r : ℤ, f (-r) = f r) (hf_sum : Summable f) :
    (∑' r : ℤ, f r) = f 0 + 2 * ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum, ← tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ ↦ f n)]
  simp [two_mul]

/-- Positive-frequency cosine series identity for `|sin (φ / 2)|`. -/
theorem abs_sin_half_eq_tsum_cos (φ : ℝ) :
    |Real.sin (φ / 2)| =
      2 / Real.pi -
        (4 / Real.pi) * ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * φ) /
          (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  have hs := hasSum_abs_sin_half_cos φ
  rw [← hs.tsum_eq]
  have heven : ∀ r : ℤ,
      (-2 / (Real.pi * (4 * ((-r : ℤ) : ℝ) ^ 2 - 1))) * Real.cos (((-r : ℤ) : ℝ) * φ) =
      (-2 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) * Real.cos ((r : ℝ) * φ) := by
    intro r
    push_cast
    rw [neg_sq, neg_mul, Real.cos_neg]
  rw [tsum_even_int_eq_zero_add_two_mul heven hs.summable]
  have h0 : (-2 / (Real.pi * (4 * ((0 : ℤ) : ℝ) ^ 2 - 1))) * Real.cos (((0 : ℤ) : ℝ) * φ) =
      2 / Real.pi := by
    norm_num
  rw [h0]
  have hterm : (fun k : ℕ ↦
      (-2 / (Real.pi * (4 * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 - 1))) *
        Real.cos ((((k + 1 : ℕ) : ℤ) : ℝ) * φ)) =
      fun k : ℕ ↦ (-2 / Real.pi) *
        (Real.cos (((k + 1 : ℕ) : ℝ) * φ) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    ext k
    simp only [Int.cast_natCast, div_eq_mul_inv, mul_inv]
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Pointwise complex Fourier series expansion of
`PaperLib.Statistics.circularChordalDist θ₁ θ₂`. -/
theorem hasSum_circularChordalDist_complex (θ₁ θ₂ : ℝ) :
    HasSum
      (fun r : ℤ ↦ ((-4 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * r * (θ₁ - θ₂)))
      ((circularChordalDist θ₁ θ₂ : ℝ) : ℂ) := by
  rw [circularChordalDist_eq_two_mul_abs_sin_half]
  have hmul := (hasSum_abs_sin_half_complex (θ₁ - θ₂)).mul_left (2 : ℂ)
  convert hmul using 1
  · ext r
    push_cast
    ring
  · push_cast
    ring

/-- Pointwise real Fourier cosine series expansion of
`PaperLib.Statistics.circularChordalDist θ₁ θ₂` over `ℤ`. -/
theorem hasSum_circularChordalDist_cos (θ₁ θ₂ : ℝ) :
    HasSum
      (fun r : ℤ ↦ (-4 / (Real.pi * (4 * (r : ℝ) ^ 2 - 1))) * Real.cos (r * (θ₁ - θ₂)))
      (circularChordalDist θ₁ θ₂) := by
  rw [circularChordalDist_eq_two_mul_abs_sin_half]
  have hmul := (hasSum_abs_sin_half_cos (θ₁ - θ₂)).mul_left (2 : ℝ)
  refine hmul.congr_fun fun r ↦ ?_
  ring

/-- Positive-frequency cosine series identity for
`PaperLib.Statistics.circularChordalDist θ₁ θ₂`. -/
theorem circularChordalDist_eq_tsum_cos (θ₁ θ₂ : ℝ) :
    circularChordalDist θ₁ θ₂ =
      4 / Real.pi -
        (8 / Real.pi) * ∑' k : ℕ, Real.cos (((k + 1 : ℕ) : ℝ) * (θ₁ - θ₂)) /
          (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  rw [circularChordalDist_eq_two_mul_abs_sin_half, abs_sin_half_eq_tsum_cos]
  ring

/-! ### Trigonometric Moment Conjugation and Measure Uniqueness on `[0, 2π)` -/

/-- Conjugation symmetry `ψ_μ(-r) = conj(ψ_μ(r))` of circular trigonometric moments. -/
@[simp]
theorem circTrigMoment_neg (μ : Measure ℝ) (r : ℤ) :
    circTrigMoment μ (-r) = star (circTrigMoment μ r) := by
  rw [circTrigMoment_def, circTrigMoment_def]
  have hcongr : (fun θ : ℝ ↦ Complex.exp (Complex.I * (-r : ℤ) * θ)) =
      fun θ : ℝ ↦ (starRingEnd ℂ) (Complex.exp (Complex.I * r * θ)) := by
    ext θ
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [hcongr, integral_conj, RCLike.star_def]

/-- Pushing a measure supported on `circleDomain` forward by `circleWrap` leaves it unchanged. -/
theorem map_circleWrap_eq_self {P : Measure ℝ} (hP : P circleDomainᶜ = 0) :
    P.map circleWrap = P := by
  have hae : circleWrap =ᵐ[P] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hP
    intro θ hθ hmem
    exact hθ (circleWrap_of_mem hmem)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Two measures on `ℝ` supported on `circleDomain` that induce the same pushforward on
`AddCircle (2 * π)` are equal. -/
theorem eq_of_map_addCircle_eq {P Q : Measure ℝ}
    (hP : P circleDomainᶜ = 0) (hQ : Q circleDomainᶜ = 0)
    (h : P.map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      Q.map ((↑) : ℝ → AddCircle (2 * Real.pi))) :
    P = Q := by
  let π : ℝ → AddCircle (2 * Real.pi) := (↑)
  let e : AddCircle (2 * Real.pi) ≃ᵐ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    AddCircle.measurableEquivIco (2 * Real.pi) 0
  have hmeas_π : Measurable π := (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hrestrict : ∀ (μ : Measure ℝ) (_ : μ circleDomainᶜ = 0) {s : Set ℝ},
      MeasurableSet s → μ s = μ (s ∩ circleDomain) := by
    intro μ hμ s _
    have hsplit := measure_inter_add_sdiff s measurableSet_circleDomain (μ := μ)
    have hnull : μ (s \ circleDomain) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ
    rw [hnull, add_zero] at hsplit
    exact hsplit.symm
  ext s hs
  let t : Set (AddCircle (2 * Real.pi)) := (Subtype.val ∘ e) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (measurable_subtype_coe.comp e.measurable)
  have hinter : (π ⁻¹' t) ∩ circleDomain = s ∩ circleDomain := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, t]
    refine and_congr_left fun hθ ↦ ?_
    rw [mem_circleDomain_iff] at hθ
    have hθ' : θ ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    have heq : (e (π θ) : ℝ) = θ := by
      change (AddCircle.equivIco (2 * Real.pi) 0 (θ : AddCircle (2 * Real.pi)) : ℝ) = θ
      rw [AddCircle.equivIco_coe_of_mem hθ']
    rw [heq]
  rw [hrestrict P hP hs, ← hinter, ← hrestrict P hP (hmeas_π ht), ← Measure.map_apply hmeas_π ht,
    h, Measure.map_apply hmeas_π ht, hrestrict Q hQ (hmeas_π ht), hinter, ← hrestrict Q hQ hs]

/-- Uniqueness of finite measures supported on `circleDomain` from trigonometric moments
`circTrigMoment P r = circTrigMoment Q r` (`r ∈ ℤ`). -/
theorem eq_of_circTrigMoment_eq {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P circleDomainᶜ = 0) (hQ : Q circleDomainᶜ = 0)
    (h : ∀ r : ℤ, circTrigMoment P r = circTrigMoment Q r) :
    P = Q := by
  let π : ℝ → AddCircle (2 * Real.pi) := (↑)
  have hmeas_π : Measurable π := (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  let fourierBCF : ℤ → BoundedContinuousFunction (AddCircle (2 * Real.pi)) ℂ :=
    fun r ↦ BoundedContinuousFunction.mkOfCompact (fourier r)
  let A : StarSubalgebra ℂ (BoundedContinuousFunction (AddCircle (2 * Real.pi)) ℂ) :=
    StarAlgebra.adjoin ℂ (Set.range fourierBCF)
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
    intro x y hxy
    refine ⟨⇑(fourier 1), ⟨fourier 1, StarSubalgebra.mem_map.mpr
      ⟨fourierBCF 1, StarAlgebra.subset_adjoin ℂ (Set.range fourierBCF) ⟨1, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · ext z
      rfl
    · rw [fourier_one, fourier_one]
      contrapose hxy
      rw [Circle.coe_inj] at hxy
      exact AddCircle.injective_toCircle Real.two_pi_pos.ne' hxy
  have hstar_mem : ∀ x ∈ Algebra.adjoin ℂ (Set.range fourierBCF),
      star x ∈ Algebra.adjoin ℂ (Set.range fourierBCF) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨r, rfl⟩ := hu
      have hstar : star (fourierBCF r) = fourierBCF (-r) := by
        ext z
        exact fourier_neg.symm
      rw [hstar]
      exact Algebra.subset_adjoin ⟨-r, rfl⟩
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one,
        ← Algebra.algebraMap_eq_smul_one]
      exact Subalgebra.algebraMap_mem _ _
    | add u v _ _ hu hv =>
      rw [star_add]
      exact Subalgebra.add_mem _ hu hv
    | mul u v _ _ hu hv =>
      rw [star_mul]
      exact Subalgebra.mul_mem _ hv hu
  have hspan : Subalgebra.toSubmodule A.toSubalgebra =
      Submodule.span ℂ (Set.range fourierBCF) := by
    have hadj : A.toSubalgebra = Algebra.adjoin ℂ (Set.range fourierBCF) := by
      refine le_antisymm ?_
        (Algebra.adjoin_le (StarAlgebra.subset_adjoin ℂ (Set.range fourierBCF)))
      intro g hg
      induction hg using StarAlgebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
      | star x _ hx => exact hstar_mem x hx
    rw [hadj]
    refine Algebra.adjoin_eq_span_of_subset ℂ (Subset.trans ?_ Submodule.subset_span)
    intro x hx
    refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_ hx
    · ext z
      exact fourier_zero
    · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨m + n, ?_⟩
      ext z
      exact fourier_add
  have hint_span : ∀ g ∈ Submodule.span ℂ (Set.range fourierBCF),
      ∫ z, (g : AddCircle (2 * Real.pi) → ℂ) z ∂(P.map π) =
        ∫ z, (g : AddCircle (2 * Real.pi) → ℂ) z ∂(Q.map π) := by
    intro g hg_span
    induction hg_span using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, rfl⟩ := hu
      have hint_map : ∀ μ : Measure ℝ,
          ∫ z, (fourierBCF r : AddCircle (2 * Real.pi) → ℂ) z ∂(μ.map π) =
            circTrigMoment μ r := by
        intro μ
        rw [integral_map hmeas_π.aemeasurable (fourierBCF r).continuous.aestronglyMeasurable,
          circTrigMoment_def]
        refine integral_congr_ae (ae_of_all μ fun θ ↦ ?_)
        change fourier r (θ : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * r * θ)
        rw [fourier_coe_apply]
        congr 1
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        push_cast
        field_simp [hpi]
      rw [hint_map P, hint_map Q, h r]
    | zero => simp
    | add u v _ _ ihu ihv =>
      have : IsFiniteMeasure (P.map π) := Measure.isFiniteMeasure_map P π
      have : IsFiniteMeasure (Q.map π) := Measure.isFiniteMeasure_map Q π
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (u.integrable _) (v.integrable _),
        integral_add (u.integrable _) (v.integrable _), ihu, ihv]
    | smul c u _ ihu =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, ihu]
  have hint_eq : ∀ g ∈ A, ∫ z, (g : AddCircle (2 * Real.pi) → ℂ) z ∂(P.map π) =
      ∫ z, (g : AddCircle (2 * Real.pi) → ℂ) z ∂(Q.map π) := by
    intro g hg
    have hg_span : g ∈ Submodule.span ℂ (Set.range fourierBCF) := by
      rw [← hspan]
      exact hg
    exact hint_span g hg_span
  have : IsFiniteMeasure (P.map π) := Measure.isFiniteMeasure_map P π
  have : IsFiniteMeasure (Q.map π) := Measure.isFiniteMeasure_map Q π
  exact eq_of_map_addCircle_eq hP hQ
    (ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep hint_eq)

/-- Uniqueness of measures supported on `circleDomain` from pushforward along `circleEmbed`. -/
theorem eq_of_map_circleEmbed_eq {P Q : Measure ℝ}
    (hP : P circleDomainᶜ = 0) (hQ : Q circleDomainᶜ = 0)
    (h : P.map circleEmbed = Q.map circleEmbed) :
    P = Q := by
  let invEmbed : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ circleWrap (Complex.arg ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)))
  have hmeas_inv : Measurable invEmbed := by
    have h0 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have h1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    exact measurable_circleWrap.comp (Complex.measurable_arg.comp
      (Complex.continuous_ofReal.measurable.comp h0 |>.add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))))
  have hleft : ∀ θ ∈ circleDomain, invEmbed (circleEmbed θ) = θ := by
    intro θ hθ
    simp only [invEmbed, circleEmbed_def, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hexp : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp, Complex.arg_exp_mul_I, circleWrap_def, toIcoMod_toIocMod, ← circleWrap_def]
    exact circleWrap_of_mem hθ
  have hae_P : (invEmbed ∘ circleEmbed) =ᵐ[P] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hP
    intro θ hθ hmem
    exact hθ (hleft θ hmem)
  have hae_Q : (invEmbed ∘ circleEmbed) =ᵐ[Q] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hQ
    intro θ hθ hmem
    exact hθ (hleft θ hmem)
  calc
    P = P.map id := Measure.map_id.symm
    _ = P.map (invEmbed ∘ circleEmbed) := (Measure.map_congr hae_P).symm
    _ = (P.map circleEmbed).map invEmbed :=
        (Measure.map_map hmeas_inv measurable_circleEmbed).symm
    _ = (Q.map circleEmbed).map invEmbed := by rw [h]
    _ = Q.map (invEmbed ∘ circleEmbed) := Measure.map_map hmeas_inv measurable_circleEmbed
    _ = Q.map id := Measure.map_congr hae_Q
    _ = Q := Measure.map_id

end PaperLib.Statistics
