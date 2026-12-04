module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Two-Dimensional Wave Green's Function, Sonine's Integral, and Modified Bessel Laplace Integral

This module establishes Sonine's Bessel–sine integral for `Real.besselJ 0`, defines the
two-dimensional free-space retarded wave Green's function `PaperLib.MeasureTheory.waveGreen2D` and
its radially windowed counterpart `PaperLib.MeasureTheory.waveGreen2DWindowed` on
`EuclideanSpace ℝ (Fin 2)`, proves their spatial `L¹` integrability and exact two-dimensional
Fourier–Hankel representations, and develops the half-line Laplace integral representation of
`(t ^ 2 - r ^ 2)⁻¹ᐟ²` against `Real.besselI 0 (r * lam)` together with exponential tail
truncation bounds and dyadic panel partitions, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.waveGreen2D`: the two-dimensional free-space retarded wave Green's
  function `G_2(x, t) = (2π √(t^2 - ‖x‖^2))⁻¹` inside the open forward light cone `‖x‖ < t` and
  `0` otherwise.
* `PaperLib.MeasureTheory.waveGreen2DWindowed`: the radially windowed two-dimensional retarded
  wave Green's function `w ‖x‖ * waveGreen2D x t`.

## Main results

* **Sonine's Bessel–sine integral** (`namespace PaperLib.Real`):
  `PaperLib.Real.integrableOn_mul_besselJ_zero_div_sqrt_sq_sub_sq`,
  `PaperLib.Real.intervalIntegrable_mul_besselJ_zero_div_sqrt_sq_sub_sq`,
  `PaperLib.Real.integral_Ioo_mul_besselJ_zero_div_sqrt_sq_sub_sq`,
  `PaperLib.Real.intervalIntegral_mul_besselJ_zero_div_sqrt_sq_sub_sq`.
* **2D retarded wave Green's function and Fourier–Hankel transform**
  (`namespace PaperLib.MeasureTheory`):
  `PaperLib.MeasureTheory.waveGreen2D_def`, `PaperLib.MeasureTheory.waveGreen2D_nonneg`,
  `PaperLib.MeasureTheory.waveGreen2D_of_le`, `PaperLib.MeasureTheory.waveGreen2D_of_lt`,
  `PaperLib.MeasureTheory.waveGreen2D_neg_left`,
  `PaperLib.MeasureTheory.waveGreen2DWindowed_def`,
  `PaperLib.MeasureTheory.waveGreen2DWindowed_const_one`,
  `PaperLib.MeasureTheory.integrable_waveGreen2D`,
  `PaperLib.MeasureTheory.integral_waveGreen2D`,
  `PaperLib.MeasureTheory.integral_waveGreen2D_cexp`,
  `PaperLib.MeasureTheory.integrable_waveGreen2DWindowed`,
  `PaperLib.MeasureTheory.integral_waveGreen2DWindowed_cexp`,
  `PaperLib.MeasureTheory.integral_waveGreen2DWindowed_cexp_of_support_le`,
  `PaperLib.MeasureTheory.intervalIntegral_dyadic_panel_split`.
* **Laplace integral of `I_0` and exponential tail bound** (`namespace PaperLib.Real`):
  `PaperLib.Real.integrableOn_exp_neg_mul_besselI_zero`,
  `PaperLib.Real.integrableOn_Ici_exp_neg_mul_besselI_zero`,
  `PaperLib.Real.integral_Ioi_exp_neg_mul_besselI_zero`,
  `PaperLib.Real.integral_Ici_exp_neg_mul_besselI_zero_nonneg`,
  `PaperLib.Real.integral_Ici_exp_neg_mul_besselI_zero_le`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  `doi:10.1007/978-3-642-61497-2`.
* S. Nelson, *On some solutions to the Klein-Gordon equation related to an integral of Sonine*,
  Trans. Amer. Math. Soc. 154 (1971), `doi:10.1090/s0002-9947-1971-0415049-9`.
* J. Dougall, *A Theorem of Sonine in Bessel Functions, with two Extensions to Spherical
  Harmonics*, Proc. Edinb. Math. Soc. 37 (1918), `doi:10.1017/s0013091500035380`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace

/-! ### Section 1: Sonine's Bessel–sine integral -/

namespace PaperLib.Real

open scoped _root_.Real

private lemma hasDerivAt_neg_sqrt_sq_sub_sq {t r : ℝ} (hr : r ∈ Ioo 0 t) :
    HasDerivAt (fun s : ℝ ↦ -_root_.Real.sqrt (t ^ 2 - s ^ 2))
      (r / _root_.Real.sqrt (t ^ 2 - r ^ 2)) r := by
  have hsub : 0 < t ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ t ^ 2 - s ^ 2) (-2 * r) r := by
    simpa [neg_mul] using ((hasDerivAt_pow 2 r).const_sub (t ^ 2))
  refine (hd_inner.sqrt hsub.ne').neg.congr_deriv ?_
  have hsqrt : _root_.Real.sqrt (t ^ 2 - r ^ 2) ≠ 0 := (_root_.Real.sqrt_pos.mpr hsub).ne'
  field_simp [hsqrt]

private lemma integrableOn_Ioo_div_sqrt_sq_sub_sq {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ r / _root_.Real.sqrt (t ^ 2 - r ^ 2)) (Ioo 0 t) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (by fun_prop : Continuous fun s : ℝ ↦ -_root_.Real.sqrt (t ^ 2 - s ^ 2)).continuousOn
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [min_eq_left ht.le, max_eq_right ht.le] at hr
    exact hasDerivAt_neg_sqrt_sq_sub_sq hr
  · rw [min_eq_left ht.le, max_eq_right ht.le] at hr
    exact div_nonneg hr.1.le (_root_.Real.sqrt_nonneg _)

/-- For `0 < t` and `κ : ℝ`, the singular radial kernel
`r ↦ r * Real.besselJ 0 (κ * r) / Real.sqrt (t ^ 2 - r ^ 2)` is integrable on `(0, t)`. -/
theorem integrableOn_mul_besselJ_zero_div_sqrt_sq_sub_sq {t : ℝ} (ht : 0 < t) (κ : ℝ) :
    IntegrableOn
      (fun r : ℝ ↦ r * _root_.Real.besselJ 0 (κ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2))
      (Set.Ioo 0 t) := by
  have hb0 : Continuous (_root_.Real.besselJ 0) := by
    simpa using _root_.Real.continuous_besselJ_int 0
  have hb_cont : Continuous fun r : ℝ ↦ _root_.Real.besselJ 0 (κ * r) :=
    hb0.comp (continuous_const.mul continuous_id)
  have hsqrt_cont : Continuous fun r : ℝ ↦ _root_.Real.sqrt (t ^ 2 - r ^ 2) := by fun_prop
  have hmeas : Measurable fun r : ℝ ↦
      r * _root_.Real.besselJ 0 (κ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) :=
    (measurable_id.mul hb_cont.measurable).div hsqrt_cont.measurable
  refine (integrableOn_Ioo_div_sqrt_sq_sub_sq ht).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 ≤ r := hr.1.le
  rw [_root_.Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr.1,
    abs_of_nonneg (_root_.Real.sqrt_nonneg _)]
  have hb : |_root_.Real.besselJ ((0 : ℤ) : ℝ) (κ * r)| ≤ 1 :=
    _root_.Real.abs_besselJ_int_le_one 0 (κ * r)
  simp only [Int.cast_zero] at hb
  calc r * |_root_.Real.besselJ 0 (κ * r)| / _root_.Real.sqrt (t ^ 2 - r ^ 2)
      ≤ r * 1 / _root_.Real.sqrt (t ^ 2 - r ^ 2) := by gcongr
    _ = r / _root_.Real.sqrt (t ^ 2 - r ^ 2) := by rw [mul_one]

/-- For `0 ≤ t` and `κ : ℝ`, `r ↦ r * Real.besselJ 0 (κ * r) / Real.sqrt (t ^ 2 - r ^ 2)` is
interval integrable on `[0, t]`. -/
theorem intervalIntegrable_mul_besselJ_zero_div_sqrt_sq_sub_sq {t : ℝ} (ht : 0 ≤ t) (κ : ℝ) :
    IntervalIntegrable
      (fun r : ℝ ↦ r * _root_.Real.besselJ 0 (κ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2))
      volume 0 t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    exact integrableOn_mul_besselJ_zero_div_sqrt_sq_sub_sq ht_pos κ

private lemma prod_wallis_odd (m : ℕ) :
    (∏ i ∈ Finset.range m, (2 * (i : ℝ) + 2) / (2 * i + 3)) =
      (2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) * (m.factorial : ℝ) /
        ((2 * m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hfac1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((2 * (k + 1) + 1).factorial : ℝ) =
        (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
    have hne1 : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have hne3 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    rw [hfac1, hfac2, hpow]
    field_simp [hne1, hne2, hne3]
    ring

private lemma integral_sin_pow_odd_pi_div_two (m : ℕ) :
    (∫ ψ in (0 : ℝ)..(π / 2), _root_.Real.sin ψ ^ (2 * m + 1)) =
      (2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) * (m.factorial : ℝ) /
        ((2 * m + 1).factorial : ℝ) := by
  have hcont : Continuous fun ψ : ℝ ↦ _root_.Real.sin ψ ^ (2 * m + 1) := by fun_prop
  have hsplit : (∫ ψ in (0 : ℝ)..π, _root_.Real.sin ψ ^ (2 * m + 1)) =
      (∫ ψ in (0 : ℝ)..(π / 2), _root_.Real.sin ψ ^ (2 * m + 1)) +
        ∫ ψ in (π / 2)..π, _root_.Real.sin ψ ^ (2 * m + 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) π)).symm
  have hsym : (∫ ψ in (π / 2)..π, _root_.Real.sin ψ ^ (2 * m + 1)) =
      ∫ ψ in (0 : ℝ)..(π / 2), _root_.Real.sin ψ ^ (2 * m + 1) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun ψ : ℝ ↦ _root_.Real.sin ψ ^ (2 * m + 1)) π (a := 0) (b := π / 2)
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun ψ _ ↦ by rw [_root_.Real.sin_pi_sub]
  have hfull : (∫ ψ in (0 : ℝ)..π, _root_.Real.sin ψ ^ (2 * m + 1)) =
      2 * ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) * (m.factorial : ℝ) /
        ((2 * m + 1).factorial : ℝ)) := by
    rw [integral_sin_pow_odd, prod_wallis_odd]
  linarith

private lemma hasSum_sinc_series (a : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * a ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
      (_root_.Real.sinc a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [_root_.Real.sinc_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hm.ne']
  · rw [_root_.Real.sinc_of_ne_zero ha, div_eq_mul_inv]
    refine ((_root_.Real.hasSum_sin a).mul_right a⁻¹).congr_fun fun m ↦ ?_
    rw [pow_succ]
    field_simp [ha]

private lemma integral_sin_mul_besselJ_zero_sin (a : ℝ) :
    (∫ ψ in (0 : ℝ)..(π / 2), _root_.Real.sin ψ * _root_.Real.besselJ 0 (a * _root_.Real.sin ψ)) =
      _root_.Real.sinc a := by
  let c : ℕ → ℝ := fun m ↦
    (-1 : ℝ) ^ m * (a / 2) ^ (2 * m) / ((m.factorial : ℝ) * (m.factorial : ℝ))
  let bound : ℕ → ℝ := fun m ↦
    (|a| / 2) ^ (2 * m) / ((m.factorial : ℝ) * (m.factorial : ℝ))
  have hbound_sum : Summable bound := by
    simpa [bound] using (_root_.Real.hasSum_besselI_natCast 0 |a|).summable
  have hdom : HasSum
      (fun m : ℕ ↦ ∫ ψ in (0 : ℝ)..(π / 2), c m * _root_.Real.sin ψ ^ (2 * m + 1))
      (∫ ψ in (0 : ℝ)..(π / 2),
        _root_.Real.sin ψ * _root_.Real.besselJ 0 (a * _root_.Real.sin ψ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ bound m) (fun m ↦ by fun_prop)
      (fun m ↦ ae_of_all _ fun ψ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hbound_sum)
      intervalIntegrable_const (ae_of_all _ fun ψ _ ↦ ?_)
    · rw [_root_.Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_pow, abs_div, abs_of_pos (zero_lt_two' ℝ), abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) * (m.factorial : ℝ))]
      calc (|a| / 2) ^ (2 * m) / ((m.factorial : ℝ) * (m.factorial : ℝ)) *
            |_root_.Real.sin ψ| ^ (2 * m + 1)
          ≤ (|a| / 2) ^ (2 * m) / ((m.factorial : ℝ) * (m.factorial : ℝ)) *
            1 ^ (2 * m + 1) := by
            gcongr; exact _root_.Real.abs_sin_le_one ψ
        _ = bound m := by simp [bound]
    · have hb := _root_.Real.hasSum_besselJ_natCast 0 (a * _root_.Real.sin ψ)
      simp only [Nat.cast_zero, add_zero] at hb
      refine (hb.mul_left (_root_.Real.sin ψ)).congr_fun fun m ↦ ?_
      dsimp only [c]
      rw [show a * _root_.Real.sin ψ / 2 = (a / 2) * _root_.Real.sin ψ by ring, mul_pow, pow_succ]
      ring
  have hterm (m : ℕ) :
      (∫ ψ in (0 : ℝ)..(π / 2), c m * _root_.Real.sin ψ ^ (2 * m + 1)) =
        (-1 : ℝ) ^ m * a ^ (2 * m) / ((2 * m + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_sin_pow_odd_pi_div_two]
    dsimp [c]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac2 : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow2 : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [div_pow]
    field_simp [hfac, hfac2, hpow2]
  simp_rw [hterm] at hdom
  exact hdom.unique (hasSum_sinc_series a)

/-- **Sonine's Bessel–sine integral** on the open interval `(0, t)`: for `0 < t` and `κ : ℝ`,
`∫ r in Ioo 0 t, r * J_0(κ * r) / √(t^2 - r^2) = t * sinc(κ * t)`. -/
theorem integral_Ioo_mul_besselJ_zero_div_sqrt_sq_sub_sq {t : ℝ} (ht : 0 < t) (κ : ℝ) :
    (∫ r in Set.Ioo 0 t,
        r * _root_.Real.besselJ 0 (κ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2)) =
      t * _root_.Real.sinc (κ * t) := by
  let φ : ℝ → ℝ := fun ψ ↦ t * _root_.Real.sin ψ
  have himg : φ '' Ioo 0 (π / 2) = Ioo 0 t := by
    ext r
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨ψ, ⟨hψ0, hψ1⟩, rfl⟩
      refine ⟨mul_pos ht (_root_.Real.sin_pos_of_pos_of_lt_pi hψ0
        (by linarith [_root_.Real.pi_pos])), ?_⟩
      have hsin1 : _root_.Real.sin ψ < 1 := by
        rw [← _root_.Real.sin_pi_div_two]
        exact _root_.Real.strictMonoOn_sin
          ⟨by linarith [_root_.Real.pi_pos], hψ1.le⟩
          ⟨by linarith [_root_.Real.pi_pos], le_rfl⟩ hψ1
      nlinarith
    · rintro ⟨hr0, hrt⟩
      have hrt1 : r / t < 1 := (div_lt_one ht).mpr hrt
      have hrt0 : 0 < r / t := div_pos hr0 ht
      refine ⟨_root_.Real.arcsin (r / t),
        ⟨_root_.Real.arcsin_pos.mpr hrt0, _root_.Real.arcsin_lt_pi_div_two.mpr hrt1⟩, ?_⟩
      rw [_root_.Real.sin_arcsin (by linarith) hrt1.le, mul_div_cancel₀ _ ht.ne']
  have hinj : InjOn φ (Ioo 0 (π / 2)) := by
    intro x hx y hy hxy
    have hsin : _root_.Real.sin x = _root_.Real.sin y := mul_left_cancel₀ ht.ne' hxy
    exact _root_.Real.strictMonoOn_sin.injOn
      ⟨by linarith [hx.1, _root_.Real.pi_pos], hx.2.le⟩
      ⟨by linarith [hy.1, _root_.Real.pi_pos], hy.2.le⟩ hsin
  have hderiv : ∀ ψ ∈ Ioo 0 (π / 2),
      HasDerivWithinAt φ (t * _root_.Real.cos ψ) (Ioo 0 (π / 2)) ψ :=
    fun ψ _ ↦ ((_root_.Real.hasDerivAt_sin ψ).const_mul t).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : (∫ ψ in Ioo 0 (π / 2), |t * _root_.Real.cos ψ| •
        (φ ψ * _root_.Real.besselJ 0 (κ * φ ψ) / _root_.Real.sqrt (t ^ 2 - φ ψ ^ 2))) =
      ∫ ψ in Ioo 0 (π / 2),
        t * (_root_.Real.sin ψ * _root_.Real.besselJ 0 (κ * t * _root_.Real.sin ψ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ψ hψ ↦ ?_
    have hcos : 0 < _root_.Real.cos ψ :=
      _root_.Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, _root_.Real.pi_pos], hψ.2⟩
    have htcos : 0 < t * _root_.Real.cos ψ := mul_pos ht hcos
    have hsq : _root_.Real.sqrt (t ^ 2 - (t * _root_.Real.sin ψ) ^ 2) =
        t * _root_.Real.cos ψ := by
      rw [show t ^ 2 - (t * _root_.Real.sin ψ) ^ 2 = (t * _root_.Real.cos ψ) ^ 2 by
        rw [mul_pow, _root_.Real.sin_sq]; ring,
        _root_.Real.sqrt_sq htcos.le]
    dsimp only [φ, smul_eq_mul]
    rw [abs_of_pos htcos, hsq,
      show κ * (t * _root_.Real.sin ψ) = κ * t * _root_.Real.sin ψ by ring]
    field_simp [htcos.ne']
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (half_pos _root_.Real.pi_pos).le,
    integral_sin_mul_besselJ_zero_sin]

/-- **Sonine's Bessel–sine integral** in oriented interval-integral form: for `0 ≤ t` and `κ : ℝ`,
`∫ r in 0..t, r * J_0(κ * r) / √(t^2 - r^2) = t * sinc(κ * t)`. -/
theorem intervalIntegral_mul_besselJ_zero_div_sqrt_sq_sub_sq {t : ℝ} (ht : 0 ≤ t) (κ : ℝ) :
    (∫ r in (0 : ℝ)..t,
        r * _root_.Real.besselJ 0 (κ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2)) =
      t * _root_.Real.sinc (κ * t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    exact integral_Ioo_mul_besselJ_zero_div_sqrt_sq_sub_sq ht_pos κ

end PaperLib.Real

/-! ### Section 2: 2D free-space retarded wave Green's function and Fourier–Hankel transform -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open scoped _root_.Real

/-- The two-dimensional free-space retarded wave Green's function
`G_2(x, t) = (2π √(t^2 - ‖x‖^2))⁻¹` inside the open forward light cone `‖x‖ < t` and `0`
otherwise. -/
def waveGreen2D (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if ‖x‖ < t then 1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - ‖x‖ ^ 2)) else 0

/-- Unfolding identity for `PaperLib.MeasureTheory.waveGreen2D`. -/
theorem waveGreen2D_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveGreen2D x t =
      if ‖x‖ < t then 1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - ‖x‖ ^ 2)) else 0 := by
  rw [waveGreen2D]

/-- Nonnegativity of the two-dimensional retarded wave Green's function `waveGreen2D`. -/
theorem waveGreen2D_nonneg (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ waveGreen2D x t := by
  rw [waveGreen2D_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Outside the open disk `‖x‖ < t` (i.e. when `t ≤ ‖x‖`), `waveGreen2D x t = 0`. -/
theorem waveGreen2D_of_le {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : t ≤ ‖x‖) :
    waveGreen2D x t = 0 := by
  simp [waveGreen2D_def, not_lt.mpr h]

/-- Inside the open forward light cone `‖x‖ < t`,
`waveGreen2D x t = 1 / (2 * π * √(t^2 - ‖x‖^2))`. -/
theorem waveGreen2D_of_lt {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : ‖x‖ < t) :
    waveGreen2D x t = 1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - ‖x‖ ^ 2)) := by
  simp [waveGreen2D_def, h]

@[simp]
theorem waveGreen2D_neg_left (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveGreen2D (-x) t = waveGreen2D x t := by
  simp [waveGreen2D_def]

/-- The radially windowed two-dimensional retarded wave Green's function
`G_{2,w}(x, t) = w ‖x‖ * G_2(x, t)`. -/
def waveGreen2DWindowed (w : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  w ‖x‖ * waveGreen2D x t

/-- Unfolding identity for `PaperLib.MeasureTheory.waveGreen2DWindowed`. -/
theorem waveGreen2DWindowed_def (w : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveGreen2DWindowed w x t = w ‖x‖ * waveGreen2D x t := by
  rw [waveGreen2DWindowed]

@[simp]
theorem waveGreen2DWindowed_const_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveGreen2DWindowed (fun _ ↦ 1) x t = waveGreen2D x t := by
  simp [waveGreen2DWindowed_def]

private lemma exists_polarVec2D_norm (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, k = polarVec2D ‖k‖ φ := by
  let z : ℂ := ⟨k 0, k 1⟩
  have hnorm : ‖k‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_mk]
    simp [sq]
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · simp [hnorm, Complex.norm_mul_cos_arg, z]
  · simp [hnorm, Complex.norm_mul_sin_arg, z]

private lemma integrableOn_Ioi_windowed_radial {w : ℝ → ℝ} (hw_meas : Measurable w) {M : ℝ}
    (hw_bdd : ∀ r, 0 ≤ r → |w r| ≤ M) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun r : ℝ ↦
        if r < t then r * (w r / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2))) else 0)
      (Ioi 0) := by
  let dom : ℝ → ℝ := (Ioo 0 t).indicator
    fun r ↦ M / (2 * _root_.Real.pi) * (r / _root_.Real.sqrt (t ^ 2 - r ^ 2))
  have hdom_int : Integrable dom := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (PaperLib.Real.integrableOn_Ioo_div_sqrt_sq_sub_sq ht).const_mul
      (M / (2 * _root_.Real.pi))
  have hsqrt_cont : Continuous fun r : ℝ ↦
      2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2) := by fun_prop
  have hmeas : Measurable fun r : ℝ ↦
      if r < t then r * (w r / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2))) else 0 :=
    Measurable.ite measurableSet_Iio (measurable_id.mul (hw_meas.div hsqrt_cont.measurable))
      measurable_const
  refine hdom_int.integrableOn.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.le
  dsimp only [dom]
  split_ifs with hrt
  · rw [indicator_of_mem (s := Ioo 0 t) ⟨hr, hrt⟩, _root_.Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos hr, abs_of_nonneg
        (by positivity : 0 ≤ 2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2))]
    calc r * (|w r| / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2)))
        ≤ r * (M / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2))) := by
          gcongr; exact hw_bdd r hr0
      _ = M / (2 * _root_.Real.pi) * (r / _root_.Real.sqrt (t ^ 2 - r ^ 2)) := by ring
  · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 t ↦ hrt h.2), norm_zero]

/-- For every bounded measurable radial profile `w : ℝ → ℝ` (bounded on `[0, ∞)`) and every
`t : ℝ`, the radially windowed Green's function `x ↦ waveGreen2DWindowed w x t` is integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_waveGreen2DWindowed {w : ℝ → ℝ} (hw_meas : Measurable w) {M : ℝ}
    (hw_bdd : ∀ r, 0 ≤ r → |w r| ≤ M) (t : ℝ) :
    Integrable (fun x ↦ waveGreen2DWindowed w x t) := by
  rcases le_or_gt t 0 with ht | ht
  · refine (integrable_zero (EuclideanSpace ℝ (Fin 2)) ℝ volume).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [waveGreen2DWindowed_def, waveGreen2D_of_le (ht.trans (norm_nonneg x)), mul_zero]
  · rw [integrable_polar_euclideanFinTwo_iff]
    have hrad := integrableOn_Ioi_windowed_radial hw_meas hw_bdd ht
    have hprod : IntegrableOn
        (fun p : ℝ × ℝ ↦
          (if p.1 < t then
            p.1 * (w p.1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - p.1 ^ 2)))
          else 0) * (1 : ℝ))
        (Ioi (0 : ℝ) ×ˢ Ioo (-_root_.Real.pi) _root_.Real.pi) volume := by
      change Integrable _ _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hrad.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine hprod.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    dsimp only [smul_eq_mul]
    rw [mul_one, waveGreen2DWindowed_def, waveGreen2D_def,
      norm_polarVec2D_of_nonneg hp.1.le p.2]
    split_ifs <;> ring

/-- Spatial `L¹` integrability of `x ↦ waveGreen2D x t` on `EuclideanSpace ℝ (Fin 2)` for every
`t : ℝ`. -/
theorem integrable_waveGreen2D (t : ℝ) : Integrable (fun x ↦ waveGreen2D x t) := by
  have h := integrable_waveGreen2DWindowed (w := fun _ ↦ 1) (M := 1) measurable_const
    (fun _ _ ↦ by norm_num) t
  simpa only [waveGreen2DWindowed_const_one] using h

/-- Two-dimensional Fourier–Hankel representation of the radially windowed wave Green's function:
for `0 ≤ t`, a measurable radial window `w` bounded on `[0, ∞)`, and any wavevector
`k : EuclideanSpace ℝ (Fin 2)`,
`∫ x, G_{2,w}(x, t) exp(i ⟪k, x⟫) = ∫ r in 0..t, r J_0(‖k‖ r) / √(t^2 - r^2) * w r`. -/
theorem integral_waveGreen2DWindowed_cexp {w : ℝ → ℝ} (hw_meas : Measurable w) {M : ℝ}
    (hw_bdd : ∀ r, 0 ≤ r → |w r| ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (k : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        (waveGreen2DWindowed w x t : ℂ) * Complex.exp (Complex.I * ⟪k, x⟫_ℝ)) =
      ((∫ r in (0 : ℝ)..t,
        r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r) : ℂ) := by
  rcases ht.eq_or_lt with rfl | _ht_pos
  · have hz : ∀ x : EuclideanSpace ℝ (Fin 2), waveGreen2DWindowed w x 0 = 0 := fun x ↦ by
      rw [waveGreen2DWindowed_def, waveGreen2D_of_le (norm_nonneg x), mul_zero]
    simp [hz]
  obtain ⟨φ, hφ⟩ := exists_polarVec2D_norm k
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (waveGreen2DWindowed w x t : ℂ) * Complex.exp (Complex.I * ⟪k, x⟫_ℝ)) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * ⟪k, x⟫_ℝ) := by fun_prop
    refine (integrable_waveGreen2DWindowed hw_meas hw_bdd t).ofReal.mul_bdd (c := 1)
      hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [integral_eq_polar_euclideanFinTwo hf_int]
  let g : ℝ → ℝ := fun r ↦
    r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r
  have hrad : (∫ r in Ioi (0 : ℝ), r • ∫ θ in (-_root_.Real.pi).._root_.Real.pi,
        (waveGreen2DWindowed w (polarVec2D r θ) t : ℂ) *
          Complex.exp (Complex.I * ⟪k, polarVec2D r θ⟫_ℝ)) =
      ∫ r in Ioi (0 : ℝ), (Ioo 0 t).indicator (fun s ↦ (g s : ℂ)) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hconst : ∀ θ : ℝ, waveGreen2DWindowed w (polarVec2D r θ) t =
        if r < t then
          w r * (1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2)))
        else 0 := fun θ ↦ by
      rw [waveGreen2DWindowed_def, waveGreen2D_def, norm_polarVec2D_of_nonneg hr.le]
      split_ifs <;> ring
    have hang : (∫ θ in (-_root_.Real.pi).._root_.Real.pi,
          (waveGreen2DWindowed w (polarVec2D r θ) t : ℂ) *
            Complex.exp (Complex.I * ⟪k, polarVec2D r θ⟫_ℝ)) =
        ((if r < t then
            w r * (1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2)))
          else 0 : ℝ) : ℂ) *
          (2 * (_root_.Real.pi : ℂ) * (_root_.Real.besselJ 0 (‖k‖ * r) : ℂ)) := by
      have hpull : (∫ θ in (-_root_.Real.pi).._root_.Real.pi,
            (waveGreen2DWindowed w (polarVec2D r θ) t : ℂ) *
              Complex.exp (Complex.I * ⟪k, polarVec2D r θ⟫_ℝ)) =
          ((if r < t then
              w r * (1 / (2 * _root_.Real.pi * _root_.Real.sqrt (t ^ 2 - r ^ 2)))
            else 0 : ℝ) : ℂ) *
            ∫ θ in (-_root_.Real.pi).._root_.Real.pi,
              Complex.exp (Complex.I *
                ((0 : ℤ) * (θ : ℂ) + ((‖k‖ * r : ℝ) : ℂ) * _root_.Real.cos (θ - φ))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [hconst θ]
        congr 1
        conv_lhs => rw [hφ, real_inner_comm, inner_polarVec2D]
        congr 1
        push_cast
        ring
      rw [hpull, Complex.integral_exp_angular_add_besselJ,
        ← _root_.Real.ofReal_besselJ_intCast]
      simp
    rw [hang, Complex.real_smul]
    split_ifs with hrt
    · rw [indicator_of_mem (s := Ioo 0 t) ⟨hr, hrt⟩]
      dsimp only [g]
      have h2pi : (2 * (_root_.Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr _root_.Real.pi_ne_zero)
      push_cast
      field_simp [h2pi]
    · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 t ↦ hrt h.2)]
      simp
  rw [hrad, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by dsimp [g]; push_cast; rfl

private lemma intervalIntegrable_sonine_windowed {w : ℝ → ℝ} (hw_meas : Measurable w) {M : ℝ}
    (hw_bdd : ∀ r, 0 ≤ r → |w r| ≤ M) {t : ℝ} (ht : 0 ≤ t) (κ : ℝ) :
    IntervalIntegrable
      (fun r : ℝ ↦ r * _root_.Real.besselJ 0 (κ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r)
      volume 0 t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    have hbase := PaperLib.Real.integrableOn_mul_besselJ_zero_div_sqrt_sq_sub_sq ht_pos κ
    refine hbase.mul_bdd (c := max M 0) hw_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hw_bdd r hr.1.le).trans (le_max_left M 0)

/-- Compact-support refinement of `PaperLib.MeasureTheory.integral_waveGreen2DWindowed_cexp`:
if `0 ≤ A`, `0 ≤ t`, and `w r = 0` for all `r ≥ A`, the radial Hankel integral truncates from
`[0, t]` to `[0, min A t]`. -/
theorem integral_waveGreen2DWindowed_cexp_of_support_le {w : ℝ → ℝ} (hw_meas : Measurable w)
    {M : ℝ} (hw_bdd : ∀ r, 0 ≤ r → |w r| ≤ M) {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hw_supp : ∀ r, A ≤ r → w r = 0) (k : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        (waveGreen2DWindowed w x t : ℂ) * Complex.exp (Complex.I * ⟪k, x⟫_ℝ)) =
      ((∫ r in (0 : ℝ)..min A t,
        r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r) : ℂ) := by
  rw [integral_waveGreen2DWindowed_cexp hw_meas hw_bdd ht k]
  norm_cast
  have hint := intervalIntegrable_sonine_windowed hw_meas hw_bdd ht ‖k‖
  have hint_min : IntervalIntegrable
      (fun r : ℝ ↦ r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r)
      volume 0 (min A t) :=
    hint.mono_set (by
      rw [uIcc_of_le (le_min hA ht), uIcc_of_le ht]
      exact Icc_subset_Icc_right (min_le_right A t))
  have hc1 := Complex.ofRealCLM.intervalIntegral_comp_comm hint
  have hc2 := Complex.ofRealCLM.intervalIntegral_comp_comm hint_min
  simp only [Complex.ofRealCLM_apply] at hc1 hc2
  rw [hc1, hc2]
  refine congrArg Complex.ofReal ?_
  rcases le_or_gt t A with htA | hAt
  · rw [min_eq_right htA]
  · rw [min_eq_left hAt.le]
    have hint1 : IntervalIntegrable
        (fun r : ℝ ↦
          r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r)
        volume 0 A :=
      hint.mono_set (by rw [uIcc_of_le hA, uIcc_of_le ht]; exact Icc_subset_Icc_right hAt.le)
    have hint2 : IntervalIntegrable
        (fun r : ℝ ↦
          r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r)
        volume A t :=
      hint.mono_set (by rw [uIcc_of_le hAt.le, uIcc_of_le ht]; exact Icc_subset_Icc_left hA)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have htail : (∫ r in A..t,
        r * _root_.Real.besselJ 0 (‖k‖ * r) / _root_.Real.sqrt (t ^ 2 - r ^ 2) * w r) = 0 := by
      rw [intervalIntegral.integral_of_le hAt.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [hw_supp r hr.1.le, mul_zero]
    rw [htail, add_zero]

/-- Spatial two-dimensional Fourier transform of the free-space retarded wave Green's function:
for `0 ≤ t` and `k : EuclideanSpace ℝ (Fin 2)`,
`∫ x, G_2(x, t) exp(i ⟪k, x⟫) = t * sinc(‖k‖ * t)`. -/
theorem integral_waveGreen2D_cexp {t : ℝ} (ht : 0 ≤ t) (k : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        (waveGreen2D x t : ℂ) * Complex.exp (Complex.I * ⟪k, x⟫_ℝ)) =
      (t * _root_.Real.sinc (‖k‖ * t) : ℂ) := by
  have h := integral_waveGreen2DWindowed_cexp (w := fun _ ↦ 1) (M := 1) measurable_const
    (fun _ _ ↦ by norm_num) ht k
  simp only [waveGreen2DWindowed_const_one] at h
  rw [h]
  norm_cast
  have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
    (PaperLib.Real.intervalIntegrable_mul_besselJ_zero_div_sqrt_sq_sub_sq ht ‖k‖)
  simp only [Complex.ofRealCLM_apply] at hcomm
  simp only [mul_one]
  rw [hcomm, PaperLib.Real.intervalIntegral_mul_besselJ_zero_div_sqrt_sq_sub_sq ht ‖k‖]

/-- Exact total spatial mass `∫ x, waveGreen2D x t = t` for `0 ≤ t`. -/
theorem integral_waveGreen2D {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, waveGreen2D x t) = t := by
  have h := integral_waveGreen2D_cexp ht 0
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    norm_zero, zero_mul, _root_.Real.sinc_zero, Complex.ofReal_one] at h
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_waveGreen2D t)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm] at h
  exact Complex.ofReal_injective h

/-- Dyadic panel partition of an interval integral on `[0, Λ]` (`0 ≤ Λ`):
`∫_0^Λ g = ∫_0^(Λ / 2^n) g + ∑_{k=0}^{n-1} ∫_(Λ / 2^(n-k))^(Λ / 2^(n-k-1)) g`. -/
theorem intervalIntegral_dyadic_panel_split {g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : IntervalIntegrable g volume 0 Λ) (n : ℕ) :
    (∫ lam in (0 : ℝ)..Λ, g lam) =
      (∫ lam in (0 : ℝ)..(Λ / 2 ^ n), g lam) +
        ∑ k ∈ Finset.range n, ∫ lam in (Λ / 2 ^ (n - k))..(Λ / 2 ^ (n - k - 1)), g lam := by
  have hsub (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbΛ : b ≤ Λ) :
      IntervalIntegrable g volume a b :=
    hg.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hΛ]; exact Icc_subset_Icc ha0 hbΛ)
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hpow1 : (0 : ℝ) ≤ Λ / 2 ^ (m + 1) := by positivity
    have hpow2 : Λ / 2 ^ (m + 1) ≤ Λ / 2 ^ m := by
      refine div_le_div_of_nonneg_left hΛ (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    have hpow3 : Λ / 2 ^ m ≤ Λ :=
      div_le_self hΛ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hsub 0 (Λ / 2 ^ (m + 1)) le_rfl hpow1 (hpow2.trans hpow3))
      (hsub (Λ / 2 ^ (m + 1)) (Λ / 2 ^ m) hpow1 hpow2 hpow3)
    linarith

end PaperLib.MeasureTheory

/-! ### Section 3: Laplace integral of `I_0` and exponential tail bound -/

namespace PaperLib.Real

open scoped _root_.Real

private lemma exp_neg_mul_besselI_zero_le {r t lam : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam) ≤
      _root_.Real.exp (-(t - r) * lam) := by
  have hb : _root_.Real.besselI 0 (r * lam) ≤ _root_.Real.exp (r * lam) := by
    calc _root_.Real.besselI 0 (r * lam)
        ≤ |_root_.Real.besselI 0 (r * lam)| := le_abs_self _
      _ ≤ _root_.Real.exp |r * lam| := _root_.Real.abs_besselI_zero_le_exp_abs (r * lam)
      _ = _root_.Real.exp (r * lam) := by rw [abs_of_nonneg (mul_nonneg hr hlam)]
  calc _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)
      ≤ _root_.Real.exp (-lam * t) * _root_.Real.exp (r * lam) := by gcongr
    _ = _root_.Real.exp (-(t - r) * lam) := by rw [← _root_.Real.exp_add]; congr 1; ring

private lemma continuous_exp_neg_mul_besselI_zero (r t : ℝ) :
    Continuous fun lam : ℝ ↦ _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam) := by
  have hb0 : Continuous (_root_.Real.besselI 0) := by
    simpa using _root_.Real.continuous_besselI_natCast 0
  exact (by fun_prop : Continuous fun lam : ℝ ↦ _root_.Real.exp (-lam * t)).mul
    (hb0.comp (continuous_const.mul continuous_id))

/-- For `0 ≤ r < t`, the Laplace integrand `lam ↦ exp(-lam * t) * I_0(r * lam)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_besselI_zero {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    IntegrableOn
      (fun lam : ℝ ↦ _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun lam : ℝ ↦ _root_.Real.exp (-(t - r) * lam)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -(t - r) < 0) 0
  refine hdom.mono' (continuous_exp_neg_mul_besselI_zero r t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  have hnonneg : 0 ≤ _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam) :=
    mul_nonneg (_root_.Real.exp_nonneg _)
      (zero_le_one.trans (_root_.Real.one_le_besselI_zero_left _))
  rw [_root_.Real.norm_of_nonneg hnonneg]
  exact exp_neg_mul_besselI_zero_le hr hlam.le

/-- For `0 ≤ r < t` and any threshold `Λ : ℝ`, `lam ↦ exp(-lam * t) * I_0(r * lam)` is integrable
on `[Λ, ∞)`. -/
theorem integrableOn_Ici_exp_neg_mul_besselI_zero {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t)
    (Λ : ℝ) :
    IntegrableOn
      (fun lam : ℝ ↦ _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam))
      (Set.Ici Λ) := by
  have hIci0 : IntegrableOn
      (fun lam : ℝ ↦ _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_neg_mul_besselI_zero hr hrt
  have hIcc : IntegrableOn
      (fun lam : ℝ ↦ _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)) (Icc Λ 0) :=
    (continuous_exp_neg_mul_besselI_zero r t).integrableOn_Icc
  refine (hIcc.union hIci0).mono_set fun lam hlam ↦ ?_
  rcases le_or_gt lam 0 with h0 | h0
  · exact Or.inl ⟨hlam, h0⟩
  · exact Or.inr h0.le

/-- Nonnegativity of the tail Laplace integral `∫ lam in Ici Λ, exp(-lam * t) * I_0(r * lam)` for
all `r, t, Λ : ℝ`. -/
theorem integral_Ici_exp_neg_mul_besselI_zero_nonneg (r t Λ : ℝ) :
    0 ≤ ∫ lam in Set.Ici Λ, _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam) :=
  setIntegral_nonneg measurableSet_Ici fun _ _ ↦
    mul_nonneg (_root_.Real.exp_nonneg _)
      (zero_le_one.trans (_root_.Real.one_le_besselI_zero_left _))

/-- Exponential tail truncation bound for the Laplace integral of `I_0`: for `0 ≤ r < t` and
`0 ≤ Λ`,
`∫ lam in Ici Λ, exp(-lam * t) * I_0(r * lam) ≤ exp(-Λ * (t - r)) / (t - r)`. -/
theorem integral_Ici_exp_neg_mul_besselI_zero_le {r t Λ : ℝ} (hr : 0 ≤ r) (hrt : r < t)
    (hΛ : 0 ≤ Λ) :
    (∫ lam in Set.Ici Λ, _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)) ≤
      _root_.Real.exp (-Λ * (t - r)) / (t - r) := by
  have hdom : IntegrableOn (fun lam : ℝ ↦ _root_.Real.exp (-(t - r) * lam)) (Ici Λ) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by linarith : -(t - r) < 0) Λ
  have hmono : (∫ lam in Ici Λ, _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)) ≤
      ∫ lam in Ici Λ, _root_.Real.exp (-(t - r) * lam) := by
    refine setIntegral_mono_on (integrableOn_Ici_exp_neg_mul_besselI_zero hr hrt Λ) hdom
      measurableSet_Ici fun lam hlam ↦ ?_
    exact exp_neg_mul_besselI_zero_le hr (hΛ.trans hlam)
  refine hmono.trans_eq ?_
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -(t - r) < 0) Λ]
  have htr : t - r ≠ 0 := by linarith
  rw [show -(t - r) * Λ = -Λ * (t - r) by ring]
  field_simp [htr]

private lemma integral_one_div_sub_mul_cos {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    (∫ θ in (0 : ℝ).._root_.Real.pi, 1 / (t - r * _root_.Real.cos θ)) =
      _root_.Real.pi / _root_.Real.sqrt (t ^ 2 - r ^ 2) := by
  have htr_add : 0 < t + r := by linarith
  have hsq_pos : 0 < t ^ 2 - r ^ 2 := by nlinarith
  let s : ℝ := _root_.Real.sqrt (t ^ 2 - r ^ 2)
  have hs_pos : 0 < s := _root_.Real.sqrt_pos.mpr hsq_pos
  have hs_sq : s ^ 2 = t ^ 2 - r ^ 2 := _root_.Real.sq_sqrt hsq_pos.le
  let α : ℝ := (t + r) / s
  have hα_pos : 0 < α := div_pos htr_add hs_pos
  let F : ℝ → ℝ := fun θ ↦ (2 / s) * _root_.Real.arctan (α * _root_.Real.tan (θ / 2))
  have hderiv : ∀ θ ∈ Ioo 0 _root_.Real.pi,
      HasDerivAt F (1 / (t - r * _root_.Real.cos θ)) θ := by
    intro θ hθ
    have hcos_pos : 0 < _root_.Real.cos (θ / 2) :=
      _root_.Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, _root_.Real.pi_pos], by linarith [hθ.2]⟩
    have hdiv : HasDerivAt (fun φ : ℝ ↦ φ / 2) (1 / 2) θ := (hasDerivAt_id' θ).div_const 2
    have hd_tan := (_root_.Real.hasDerivAt_tan hcos_pos.ne').comp θ hdiv
    have hd_F : HasDerivAt F _ θ := ((hd_tan.const_mul α).arctan).const_mul (2 / s)
    refine hd_F.congr_deriv ?_
    have hcos_θ : _root_.Real.cos θ =
        _root_.Real.cos (θ / 2) ^ 2 - _root_.Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, _root_.Real.cos_two_mul']
    have hdenom : 0 < t - r * _root_.Real.cos θ := by
      nlinarith [_root_.Real.cos_le_one θ]
    rw [Function.comp_apply, _root_.Real.tan_eq_sin_div_cos]
    dsimp only [α]
    field_simp [hs_pos.ne', hcos_pos.ne', hdenom.ne']
    rw [hs_sq, hcos_θ, _root_.Real.sin_sq]
    ring
  have hcont_integrand : Continuous fun θ : ℝ ↦ 1 / (t - r * _root_.Real.cos θ) := by
    refine continuous_const.div (by fun_prop) fun θ ↦ ?_
    have : 0 < t - r * _root_.Real.cos θ := by nlinarith [_root_.Real.cos_le_one θ]
    exact this.ne'
  have htend0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc0 : ContinuousAt F 0 := by
      dsimp only [F]
      refine continuousAt_const.mul (_root_.Real.continuous_arctan.continuousAt.comp ?_)
      refine continuousAt_const.mul ?_
      exact (_root_.Real.continuousAt_tan.mpr (by simp)).comp (by fun_prop)
    have hF0 : F 0 = 0 := by simp [F]
    simpa [hF0] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have htend_pi : Tendsto F (𝓝[<] _root_.Real.pi) (𝓝 (_root_.Real.pi / s)) := by
    have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2)
        (𝓝[<] _root_.Real.pi) (𝓝[<] (_root_.Real.pi / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id'.div_const 2).tendsto _root_.Real.pi).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < _root_.Real.pi)
      exact div_lt_div_of_pos_right hθ zero_lt_two
    have htan_top : Tendsto (fun θ : ℝ ↦ α * _root_.Real.tan (θ / 2))
        (𝓝[<] _root_.Real.pi) atTop :=
      Filter.Tendsto.const_mul_atTop hα_pos (_root_.Real.tendsto_tan_pi_div_two.comp hhalf)
    have harctan : Tendsto (fun θ : ℝ ↦ _root_.Real.arctan (α * _root_.Real.tan (θ / 2)))
        (𝓝[<] _root_.Real.pi) (𝓝 (_root_.Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin _root_.Real.tendsto_arctan_atTop).comp htan_top
    have hmul := harctan.const_mul (2 / s)
    rwa [show 2 / s * (_root_.Real.pi / 2) = _root_.Real.pi / s by ring] at hmul
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto _root_.Real.pi_pos hderiv
    (hcont_integrand.intervalIntegrable 0 _root_.Real.pi) htend0 htend_pi
  rwa [sub_zero] at heq

/-- **Laplace integral of `I_0`**: for `0 ≤ r < t`,
`∫ lam in Ioi 0, exp(-lam * t) * I_0(r * lam) = 1 / √(t^2 - r^2)`. -/
theorem integral_Ioi_exp_neg_mul_besselI_zero {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    (∫ lam in Set.Ioi (0 : ℝ),
        _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)) =
      1 / _root_.Real.sqrt (t ^ 2 - r ^ 2) := by
  let H : ℝ × ℝ → ℝ := fun p ↦ _root_.Real.exp (-(t - r * _root_.Real.cos p.2) * p.1)
  have hH_int : Integrable H
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 _root_.Real.pi))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ _root_.Real.exp (-(t - r) * p.1) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 _root_.Real.pi))) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(t - r) < 0) 0).mul_prod
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hH_cont : Continuous H := by fun_prop
    rw [Measure.prod_restrict] at hdom ⊢
    refine hdom.mono' hH_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hp1 : 0 < p.1 := hp.1
    rw [mul_one, _root_.Real.norm_of_nonneg (_root_.Real.exp_nonneg _)]
    refine _root_.Real.exp_le_exp.mpr ?_
    have hcos : r * _root_.Real.cos p.2 ≤ r := by nlinarith [_root_.Real.cos_le_one p.2]
    nlinarith
  have hlhs : (∫ lam in Ioi (0 : ℝ),
        _root_.Real.exp (-lam * t) * _root_.Real.besselI 0 (r * lam)) =
      (1 / _root_.Real.pi) * ∫ lam in Ioi (0 : ℝ), ∫ θ in Ioo 0 _root_.Real.pi, H (lam, θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    rw [_root_.Real.besselI_zero_eq_integral, mul_left_comm, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le _root_.Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [H]
    rw [← _root_.Real.exp_add]
    congr 1
    ring
  have hswap : (∫ lam in Ioi (0 : ℝ), ∫ θ in Ioo 0 _root_.Real.pi, H (lam, θ)) =
      ∫ θ in Ioo 0 _root_.Real.pi, ∫ lam in Ioi (0 : ℝ), H (lam, θ) :=
    (_root_.MeasureTheory.integral_prod H hH_int).symm.trans
      (_root_.MeasureTheory.integral_prod_symm H hH_int)
  rw [hlhs, hswap]
  have hinner : (∫ θ in Ioo 0 _root_.Real.pi, ∫ lam in Ioi (0 : ℝ), H (lam, θ)) =
      ∫ θ in (0 : ℝ).._root_.Real.pi, 1 / (t - r * _root_.Real.cos θ) := by
    rw [intervalIntegral.integral_of_le _root_.Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hc : -(t - r * _root_.Real.cos θ) < 0 := by nlinarith [_root_.Real.cos_le_one θ]
    dsimp only [H]
    rw [integral_exp_mul_Ioi hc 0, mul_zero, _root_.Real.exp_zero]
    have hne : t - r * _root_.Real.cos θ ≠ 0 := by linarith
    field_simp [hne]
  rw [hinner, integral_one_div_sub_mul_cos hr hrt]
  field_simp [_root_.Real.pi_ne_zero]

end PaperLib.Real

end
