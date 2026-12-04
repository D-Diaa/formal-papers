/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.CylindricalBesselSeries.SeriesJacobiAnger
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.ODE.BesselWronskianLommel.WronskianLommel
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Poisson and Sonine Integrals, Rayleigh Spherical Bessel Forms, and Decay Bounds

Classical analytical pillars for cylindrical and spherical Bessel functions under standard Lean
axioms: (1) complex, real `[-1, 1]`, symmetric `[0, 1]`, and trigonometric `[0, π / 2]` Poisson
integral representations (`-1 / 2 < ν.re`); (2) Sonine's first finite integral (`-1 < μ, ν`,
`0 < x`) and its `μ = -1 / 2` Poisson specialization; (3) real-part bridges for
`Complex.sphericalBesselJ`, `rayleighOp`, Rayleigh's formula for `j_n` and `J_{n + 1/2}`, and
half-integer closed forms `J_{±1/2}`, `J_{3/2}`; (4) uniform integer, Poisson-Gamma, complex strip,
Riccati-ODE Kapteyn, `2 / x` IBP tail, and Liouville-energy `O(x^{-1/2})` decay bounds with
sharpness at `ν = -1 / 2`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Analysis.CylindricalBesselLommel

/-! ### Section 1: Poisson Integral Representation (Complex and Real) -/

private lemma sq_image_Ioo_zero_one : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext u; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨t, ⟨_, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
    ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0,
      by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1⟩, Real.sq_sqrt hu0.le⟩⟩

private lemma sq_injOn_Ioo_zero_one : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) :=
  fun u hu v hv huv ↦ by nlinarith [sq_nonneg (u - v), hu.1, hv.1]

private lemma mul_sq_rpow_eq {t p : ℝ} (ht : 0 < t) : t * (t ^ 2) ^ p = t ^ (2 * p + 1) := by
  rw [← Real.rpow_two, ← Real.rpow_mul ht.le]; nth_rw 1 [← Real.rpow_one t]
  rw [← Real.rpow_add ht]; congr 1; ring

private lemma integral_neg_one_one_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntervalIntegrable g volume (-1) 1) (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t in (-1 : ℝ)..1, g t = (2 : ℝ) • ∫ t in (0 : ℝ)..1, g t := by
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
    rw [neg_zero] at h; rw [h]; exact intervalIntegral.integral_congr fun t _ ↦ heven t
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le])))
      (hg.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)),
    hsym, two_smul]

private lemma integrableOn_one_sub_sq_rpow {α : ℝ} (hα : -1 / 2 < α) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (α - 1 / 2)) (Ioo (-1) 1) := by
  convert TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := α + 1 / 2) (by linarith) using 3; ring

private lemma complex_Gamma_nat_add_half_eq_factorial (j : ℕ) :
    Complex.Gamma ((j : ℂ) + 1 / 2) = (((2 * j).factorial : ℂ) * (Real.sqrt Real.pi : ℂ)) /
      ((4 : ℂ) ^ j * (j.factorial : ℂ)) := by
  rw [show (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Real.Gamma_nat_add_half_eq_factorial j]; push_cast; ring

private lemma continuousOn_one_sub_sq_cpow (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ s) (Ioo (-1) 1) :=
  ContinuousOn.cpow_const (by fun_prop) fun t ht ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; nlinarith [ht.1, ht.2]))

private lemma integrableOn_one_sub_sq_cpow {ν : ℂ} (hν : -1 / 2 < ν.re) :
    IntegrableOn (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  refine (integrableOn_one_sub_sq_rpow hν).mono'
    ((continuousOn_one_sub_sq_cpow (ν - 1 / 2)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by nlinarith [ht.1, ht.2])]; simp [Complex.sub_re]

/-- Interval integrability of the complex Poisson integrand on `[-1, 1]` for `-1 / 2 < ν.re`. -/
theorem intervalIntegrable_complex_poissonBesselJ {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t))
      volume (-1) 1 :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (integrableOn_one_sub_sq_cpow hν)).mul_continuousOn (by fun_prop)

private lemma complex_integral_pow_even_mul_one_sub_sq_cpow (j : ℕ) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) =
      Complex.Gamma ((j : ℂ) + 1 / 2) * Complex.Gamma (ν + 1 / 2) /
        Complex.Gamma ((j : ℂ) + ν + 1) := by
  have ha : 0 < ((j : ℂ) + 1 / 2).re := by norm_num; positivity
  have hb : 0 < (ν + 1 / 2).re := by simp; linarith
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) sq_injOn_Ioo_zero_one
    (fun u : ℝ ↦ (u : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) * (1 - (u : ℂ)) ^ (ν + 1 / 2 - 1))
  rw [sq_image_Ioo_zero_one] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        (((t ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) * (1 - ((t ^ 2 : ℝ) : ℂ)) ^ (ν + 1 / 2 - 1)) =
      (2 : ℂ) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpow_c : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) = (t : ℂ) ^ (2 * j) := by
      rw [show (j : ℂ) + 1 / 2 - 1 = (((j : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (sq_nonneg t)]
      exact_mod_cast (by rw [mul_sq_rpow_eq ht.1, show 2 * ((j : ℝ) - 1 / 2) + 1 =
        ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] :
        t * (t ^ 2) ^ ((j : ℝ) - 1 / 2) = t ^ (2 * j))
    rw [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one, abs_of_pos (mul_pos two_pos ht.1),
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (1 - ((t ^ 2 : ℝ) : ℂ)) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    linear_combination (2 : ℂ) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * hpow_c
  have hbeta : ∫ u in Ioo (0 : ℝ) 1,
        (u : ℂ) ^ ((j : ℂ) + 1 / 2 - 1) * (1 - (u : ℂ)) ^ (ν + 1 / 2 - 1) =
      Complex.betaIntegral ((j : ℂ) + 1 / 2) (ν + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]; rfl
  rw [hbeta, hcongr, Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb] at hsub
  have hg_int : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 <|
      Integrable.mono (integrableOn_one_sub_sq_cpow hν)
        (((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ (2 * j)).aestronglyMeasurable).mul
          (integrableOn_one_sub_sq_cpow hν).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  rw [integral_neg_one_one_of_even hg_int fun t ↦ by
    rw [Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul, neg_sq],
    Complex.real_smul, Complex.ofReal_ofNat, ← hsub,
    show (j : ℂ) + 1 / 2 + (ν + 1 / 2) = (j : ℂ) + ν + 1 by ring]

/-- **Complex Poisson integral representation** for `-1 / 2 < ν.re` and all `z : ℂ`:
`J_ν(z) = (z / 2)^ν / (√π Γ(ν + 1/2)) ∫_{-1}^1 (1 - t^2)^(ν - 1/2) cos(z t) dt`. -/
theorem complex_besselJ_eq_poisson_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    Complex.besselJ ν z =
      (z / 2) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) *
        ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.besselJ_zero, zero_div]
    split_ifs with hν0
    · subst hν0
      have hcos : (∫ t in (-1 : ℝ)..1,
            ((1 - t ^ 2 : ℝ) : ℂ) ^ ((0 : ℂ) - 1 / 2) * Complex.cos (0 * (t : ℂ))) =
          (Real.sqrt Real.pi : ℂ) * Complex.Gamma (0 + 1 / 2) := by
        have hint := complex_integral_pow_even_mul_one_sub_sq_cpow 0 hν
        simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, Complex.Gamma_one,
          div_one] at hint
        rw [intervalIntegral.integral_congr fun t _ ↦ by rw [zero_mul, Complex.cos_zero, mul_one],
          hint, zero_add, Complex.Gamma_one_half_eq,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
      rw [hcos, Complex.cpow_zero, one_div, inv_mul_cancel₀ (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
        (Complex.Gamma_ne_zero_of_re_pos (by simp)))]
    · rw [Complex.zero_cpow hν0, zero_div, zero_mul]
  have hw_ioc := (integrableOn_one_sub_sq_rpow hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℂ := fun j t ↦
    ((-1 : ℂ) ^ j * (z * (t : ℂ)) ^ (2 * j) / (2 * j).factorial) *
      ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (‖z‖ ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν.re - 1 / 2)
  have hsum_z : Summable (fun j : ℕ ↦ ‖z‖ ^ (2 * j) / (2 * j).factorial) :=
    (Real.summable_pow_div_factorial ‖z‖).comp_injective (mul_right_injective₀ two_ne_zero)
  have hcpow_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (continuousOn_one_sub_sq_cpow (ν - 1 / 2)).aestronglyMeasurable measurableSet_Ioo
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (-1 : ℂ) ^ j * (z * (t : ℂ)) ^ (2 * j) /
      (2 * j).factorial).aestronglyMeasurable).mul hcpow_meas
  have hF_le (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F j t‖ ≤ bound j t := by
    have hmem : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), t ∈ Ioo (-1 : ℝ) 1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν.re - 1 / 2) := Real.rpow_nonneg hpos.le _
    have hzt : (‖z‖ * |t|) ^ (2 * j) ≤ ‖z‖ ^ (2 * j) := by
      rw [mul_pow]; exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
    have hnc : ‖((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)‖ = (1 - t ^ 2) ^ (ν.re - 1 / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp [Complex.sub_re]
    simp only [F, bound, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, hnc]; gcongr
  have hbound_int : Integrable (fun t ↦ ∑' j, bound j t) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    simpa [bound, tsum_mul_right] using
      hw_ioc.const_mul (∑' j : ℕ, ‖z‖ ^ (2 * j) / (2 * j).factorial)
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun j ↦ F j t) (((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t)) :=
    Eventually.of_forall fun t ↦ ((Complex.hasSum_cos (z * (t : ℂ))).mul_left
      (((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2))).congr_fun fun j ↦ by dsimp [F]; ring
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun _ ↦ hsum_z.mul_right _) hbound_int hlim).mul_left
    ((z / 2) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  have hJ := hasSum_besselJSeries ν z; rw [besselJSeries_eq_besselJ] at hJ
  refine hJ.unique (hdom.congr_fun fun j ↦ ?_)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    show F j = fun t : ℝ ↦ ((-1 : ℂ) ^ j * z ^ (2 * j) / (2 * j).factorial) *
      ((t : ℂ) ^ (2 * j) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) by
      ext t; dsimp [F]; rw [mul_pow]; ring,
    intervalIntegral.integral_const_mul, complex_integral_pow_even_mul_one_sub_sq_cpow j hν,
    show (z / 2) ^ (2 * (j : ℂ) + ν) = (z / 2) ^ ν * (z ^ (2 * j) / (4 : ℂ) ^ j) by
      rw [show 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ (div_ne_zero hz two_ne_zero), Complex.cpow_natCast, div_pow,
        pow_mul (2 : ℂ), show (2 : ℂ) ^ 2 = 4 by norm_num],
    complex_Gamma_nat_add_half_eq_factorial j, show ν + 1 / 2 = (2 * ν + 1) / 2 by ring]
  have hG1 : Complex.Gamma ((2 * ν + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [show (2 * ν + 1) / 2 = ν + 1 / 2 by ring, Complex.add_re]; norm_num; linarith)
  have hG2 : Complex.Gamma ((j : ℂ) + ν + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [j.cast_nonneg (α := ℝ)])
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne', hG1, hG2,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j)), pow_ne_zero j (by norm_num : (4 : ℂ) ≠ 0)]

/-- Interval integrability of the real Poisson integrand on `[-1, 1]` for `-1 / 2 < ν`. -/
theorem intervalIntegrable_real_poissonBesselJ {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)) volume (-1) 1 :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (integrableOn_one_sub_sq_rpow hν)).mul_continuousOn (by fun_prop)

/-- **Real Poisson integral representation** on `[-1, 1]` for `-1 / 2 < ν` and `0 < x`. -/
theorem real_besselJ_eq_poisson_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    Real.besselJ ν x = (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t) := by
  have hC := complex_besselJ_eq_poisson_integral (ν := (ν : ℂ)) (by simpa using hν) (x : ℂ)
  rw [← ofReal_besselJ_of_nonneg ν hx.le] at hC
  have hint_eq : (∫ t in (-1 : ℝ)..1,
        ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * Complex.cos ((x : ℂ) * (t : ℂ))) =
      ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by nlinarith [ht.1, ht.2]), ← Complex.ofReal_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  rw [hint_eq, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (half_pos hx).le,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at hC
  exact Complex.ofReal_injective (by simpa [← Complex.ofReal_mul, ← Complex.ofReal_div] using hC)

/-- **Symmetric real Poisson integral representation** on `[0, 1]` for `-1 / 2 < ν` and `0 < x`. -/
theorem real_besselJ_eq_poisson_integral_zero_one {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    Real.besselJ ν x = 2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t) := by
  rw [real_besselJ_eq_poisson_integral hν hx,
    integral_neg_one_one_of_even (intervalIntegrable_real_poissonBesselJ hν x)
      fun t ↦ by simp [Real.cos_neg], smul_eq_mul]; ring

/-- **Trigonometric Poisson integral representation** on `[0, π / 2]` for `-1 / 2 < ν`, `0 < x`. -/
theorem real_besselJ_eq_poisson_trig_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    Real.besselJ ν x = 2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * ν) * Real.cos (x * Real.cos θ) := by
  rw [real_besselJ_eq_poisson_integral_zero_one hν hx]; congr 1
  have hcos_img : Real.cos '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨θ, ⟨hθ0, hθ1⟩, hθt⟩ ↦ hθt ▸ ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩,
        (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hθ0.le, by linarith⟩ hθ0).trans_eq Real.cos_zero⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.arccos t, ⟨Real.arccos_pos.mpr ht1,
        Real.arccos_lt_pi_div_two.mpr ht0⟩, Real.cos_arccos (by linarith) ht1.le⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.mono fun θ (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) ↦
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩).injOn
    (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t))
  rw [hcos_img] at hsub
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hsub,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [smul_eq_mul, abs_neg, abs_of_pos hsin,
    show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    ← mul_assoc, mul_sq_rpow_eq hsin, show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]

/-- Headline summary of the **Poisson integral representation** in complex, real `[-1, 1]`,
real symmetric `[0, 1]`, and real trigonometric `[0, π / 2]` forms. -/
theorem besselJ_poissonIntegral_representation :
    (∀ (ν z : ℂ), -1 / 2 < ν.re →
      Complex.besselJ ν z =
        (z / 2) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) *
          ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t)) ∧
    (∀ (ν x : ℝ), -1 / 2 < ν → 0 < x →
      Real.besselJ ν x = (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)) ∧
    (∀ (ν x : ℝ), -1 / 2 < ν → 0 < x →
      Real.besselJ ν x = 2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)) ∧
    (∀ (ν x : ℝ), -1 / 2 < ν → 0 < x →
      Real.besselJ ν x = 2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * ν) * Real.cos (x * Real.cos θ)) :=
  ⟨fun _ z hν ↦ complex_besselJ_eq_poisson_integral hν z,
   fun _ _ hν hx ↦ real_besselJ_eq_poisson_integral hν hx,
   fun _ _ hν hx ↦ real_besselJ_eq_poisson_integral_zero_one hν hx,
   fun _ _ hν hx ↦ real_besselJ_eq_poisson_trig_integral hν hx⟩

/-! ### Section 2: Sonine's First Finite Integral (Fractional-Order Lifting) -/

private lemma integrableOn_sonine_weight {μ ν : ℝ} (hμ : -1 < μ) (hν : -1 < ν) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν) (Ioo (0 : ℝ) 1) := by
  have hbeta : IntegrableOn (fun u : ℝ ↦ u ^ (μ + 1 - 1) * (1 - u) ^ (ν + 1 - 1)) (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).2 ⟨by linarith, by linarith⟩
  rw [← sq_image_Ioo_zero_one] at hbeta
  have hpull := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) sq_injOn_Ioo_zero_one
    (g := fun u : ℝ ↦ u ^ (μ + 1 - 1) * (1 - u) ^ (ν + 1 - 1))).1 hbeta
  have hcongr : EqOn (fun t : ℝ ↦ (2 : ℝ) * (t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν))
      (fun t : ℝ ↦ |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ (μ + 1 - 1) * (1 - t ^ 2) ^ (ν + 1 - 1))) (Ioo (0 : ℝ) 1) := fun t ht ↦ by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht.1), add_sub_cancel_right]
    linear_combination 2 * (1 - t ^ 2) ^ ν * (mul_sq_rpow_eq ht.1).symm
  refine ((hpull.congr_fun hcongr.symm measurableSet_Ioo).const_mul (2 : ℝ)⁻¹).congr
    (Eventually.of_forall fun _ ↦ by ring)

private lemma integral_rpow_mul_one_sub_sq_rpow {a ν : ℝ} (ha : -1 < a) (hν : -1 < ν) :
    ∫ t in (0 : ℝ)..1, t ^ (2 * a + 1) * (1 - t ^ 2) ^ ν =
      (Real.Gamma (a + 1) * Real.Gamma (ν + 1)) / (2 * Real.Gamma (a + ν + 2)) := by
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) sq_injOn_Ioo_zero_one
    (fun u : ℝ ↦ u ^ (a + 1 - 1) * (1 - u) ^ (ν + 1 - 1))
  rw [sq_image_Ioo_zero_one] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ (a + 1 - 1) * (1 - t ^ 2) ^ (ν + 1 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * a + 1) * (1 - t ^ 2) ^ ν := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht.1), add_sub_cancel_right]
    linear_combination 2 * (1 - t ^ 2) ^ ν * mul_sq_rpow_eq ht.1
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, u ^ (a + 1 - 1) * (1 - u) ^ (ν + 1 - 1) =
      ProbabilityTheory.beta (a + 1) (ν + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)
  rw [hbeta, hcongr, ProbabilityTheory.beta, show a + 1 + (ν + 1) = a + ν + 2 by ring] at hsub
  linarith [show (Real.Gamma (a + 1) * Real.Gamma (ν + 1)) / (2 * Real.Gamma (a + ν + 2)) =
    (Real.Gamma (a + 1) * Real.Gamma (ν + 1) / Real.Gamma (a + ν + 2)) / 2 by ring]

private lemma gamma_nat_add_ge_min {μ : ℝ} (hμ : -1 < μ) (j : ℕ) :
    min 1 (μ + 1) * Real.Gamma (μ + 1) ≤ Real.Gamma ((j : ℝ) + μ + 1) := by
  induction j with
  | zero =>
    simpa using mul_le_of_le_one_left (Real.Gamma_pos_of_pos (by linarith)).le (min_le_left _ _)
  | succ k ih =>
    rw [Nat.cast_succ, show (k : ℝ) + 1 + μ + 1 = ((k : ℝ) + μ + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [k.cast_nonneg (α := ℝ)] : (k : ℝ) + μ + 1 ≠ 0)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.Gamma_pos_of_pos (by linarith)).le
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos (by linarith)).le (by linarith))

/-- **Sonine's first finite integral** (algebraic form on `[0, 1]`): for `-1 < μ`, `-1 < ν`,
and `0 < x`,
`J_{μ + ν + 1}(x) = x^(ν + 1) / (2^ν Γ(ν + 1)) ∫_0^1 J_μ(x t) t^(μ + 1) (1 - t^2)^ν dt`. -/
theorem besselJ_eq_sonine_integral {μ ν x : ℝ} (hμ : -1 < μ) (hν : -1 < ν) (hx : 0 < x) :
    Real.besselJ (μ + ν + 1) x =
      x ^ (ν + 1) / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)) *
        ∫ t in (0 : ℝ)..1, Real.besselJ μ (x * t) * t ^ (μ + 1) * (1 - t ^ 2) ^ ν := by
  have hw_ioc := (integrableOn_sonine_weight hμ hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let c : ℝ := min 1 (μ + 1) * Real.Gamma (μ + 1)
  have hc_pos : 0 < c :=
    mul_pos (lt_min zero_lt_one (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  let F : ℕ → ℝ → ℝ := fun j t ↦
    ((-1 : ℝ) ^ j * (x * t / 2) ^ (2 * (j : ℝ) + μ) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + μ + 1))) * (t ^ (μ + 1) * (1 - t ^ 2) ^ ν)
  let coeff : ℕ → ℝ := fun j ↦ c⁻¹ * (x / 2) ^ μ * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ))
  let bound : ℕ → ℝ → ℝ := fun j t ↦ coeff j * (t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν)
  have hsum_coeff : Summable coeff :=
    (Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left (c⁻¹ * (x / 2) ^ μ)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (F j) (Ioo (0 : ℝ) 1) :=
      (ContinuousOn.div (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (by fun_prop) fun t (ht : t ∈ Ioo 0 1) ↦
          Or.inl (div_pos (mul_pos hx ht.1) two_pos).ne')) continuousOn_const fun _ _ ↦
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
          (Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne').mul
        ((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioo 0 1) ↦ Or.inl ht.1.ne').mul
          (ContinuousOn.rpow_const (by fun_prop) fun t (ht : t ∈ Ioo 0 1) ↦
            Or.inl (by nlinarith [ht.1, ht.2])))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hF_le (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖F j t‖ ≤ bound j t := by
    have hmem : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with t ht
    have ht0 : 0 < t := ht.1; have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hGpos := Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] : 0 < (j : ℝ) + μ + 1)
    have hnum : (x * t / 2) ^ (2 * (j : ℝ) + μ) * (t ^ (μ + 1) * (1 - t ^ 2) ^ ν) =
        ((x / 2) ^ μ * ((x / 2) ^ 2) ^ j) * t ^ (2 * j) *
          (t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν) := by
      rw [show x * t / 2 = (x / 2) * t by ring, Real.mul_rpow (half_pos hx).le ht0.le,
        add_comm (2 * (j : ℝ)) μ, Real.rpow_add (half_pos hx), Real.rpow_add ht0,
        show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring]
      simp only [Real.rpow_natCast]; rw [pow_mul (x / 2) 2 j]
      have htp : t ^ μ * t ^ (μ + 1) = t ^ (2 * μ + 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      linear_combination ((x / 2) ^ μ * ((x / 2) ^ 2) ^ j) * t ^ (2 * j) * (1 - t ^ 2) ^ ν * htp
    have hinv_le := inv_anti₀ hc_pos (gamma_nat_add_ge_min hμ j)
    have ht2j : t ^ (2 * j) ≤ 1 := pow_le_one₀ ht0.le ht.2.le
    have hw_nonneg := mul_nonneg (Real.rpow_nonneg ht0.le (2 * μ + 1)) (Real.rpow_nonneg h1t.le ν)
    rw [Real.norm_eq_abs]
    simp only [F, bound, coeff, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_of_pos hGpos,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos (mul_pos hx ht0) two_pos) _),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (Real.rpow_pos_of_pos h1t _)]
    rw [div_mul_eq_mul_div, hnum, show ((x / 2) ^ μ * ((x / 2) ^ 2) ^ j * t ^ (2 * j) *
        (t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν)) / ((j.factorial : ℝ) *
          Real.Gamma ((j : ℝ) + μ + 1)) =
        (Real.Gamma ((j : ℝ) + μ + 1))⁻¹ * (x / 2) ^ μ * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) *
          (t ^ (2 * j) * (t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν)) by ring]
    calc _ ≤ c⁻¹ * (x / 2) ^ μ * (((x / 2) ^ 2) ^ j / (j.factorial : ℝ)) *
            (1 * (t ^ (2 * μ + 1) * (1 - t ^ 2) ^ ν)) := by gcongr
      _ = _ := by ring
  have hbound_int : Integrable (fun t ↦ ∑' j, bound j t) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    simpa [bound, tsum_mul_right] using hw_ioc.const_mul (∑' j : ℕ, coeff j)
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      HasSum (fun j ↦ F j t) (Real.besselJ μ (x * t) * t ^ (μ + 1) * (1 - t ^ 2) ^ ν) :=
    Eventually.of_forall fun t ↦ by
      simpa [F, mul_assoc] using (Real.hasSum_besselJ μ (x * t)).mul_right _
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun _ ↦ hsum_coeff.mul_right _) hbound_int hlim).mul_left
    (x ^ (ν + 1) / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)))
  rw [← intervalIntegral.integral_of_le zero_le_one] at hdom
  refine (Real.hasSum_besselJ (μ + ν + 1) x).unique (hdom.congr_fun fun j ↦ ?_)
  have hFj_eq : ∫ t in Ioc (0 : ℝ) 1, F j t =
      ((-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + μ) /
        ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + μ + 1))) *
        ∫ t in (0 : ℝ)..1, t ^ (2 * ((j : ℝ) + μ) + 1) * (1 - t ^ 2) ^ ν := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp [F]; rw [show x * t / 2 = (x / 2) * t by ring, Real.mul_rpow (half_pos hx).le ht.1.le]
    have htpow : t ^ (2 * (j : ℝ) + μ) * t ^ (μ + 1) = t ^ (2 * ((j : ℝ) + μ) + 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    linear_combination (-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + μ) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + μ + 1)) * (1 - t ^ 2) ^ ν * htpow
  rw [hFj_eq, integral_rpow_mul_one_sub_sq_rpow (by linarith [j.cast_nonneg (α := ℝ)]) hν,
    show (x / 2) ^ (2 * (j : ℝ) + (μ + ν + 1)) =
      (x / 2) ^ (2 * (j : ℝ) + μ) * (x ^ (ν + 1) / ((2 : ℝ) ^ ν * 2)) by
      rw [show (2 : ℝ) ^ ν * 2 = (2 : ℝ) ^ (ν + 1) by rw [Real.rpow_add two_pos, Real.rpow_one],
        ← Real.div_rpow hx.le two_pos.le, ← Real.rpow_add (half_pos hx)]; congr 1; ring,
    show (j : ℝ) + μ + ν + 2 = (j : ℝ) + (μ + ν + 1) + 1 by ring]
  field_simp [(Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] :
      0 < (j : ℝ) + μ + 1)).ne', (Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)] :
      0 < (j : ℝ) + (μ + ν + 1) + 1)).ne',
    (Real.rpow_pos_of_pos two_pos ν).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]

/-- **Sonine's first finite integral** (trigonometric form on `[0, π / 2]`). -/
theorem besselJ_eq_sonine_trig_integral {μ ν x : ℝ} (hμ : -1 < μ) (hν : -1 < ν) (hx : 0 < x) :
    Real.besselJ (μ + ν + 1) x =
      x ^ (ν + 1) / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.besselJ μ (x * Real.sin θ) * Real.sin θ ^ (μ + 1) *
            Real.cos θ ^ (2 * ν + 1) := by
  rw [besselJ_eq_sonine_integral hμ hν hx]; congr 1
  have hsin_img : Real.sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨θ, ⟨hθ0, hθ1⟩, hθt⟩ ↦ hθt ▸ ⟨Real.sin_pos_of_pos_of_lt_pi hθ0
        (by linarith [Real.pi_pos]), (Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], hθ1.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ1).trans_eq Real.sin_pi_div_two⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.arcsin t, ⟨Real.arcsin_pos.mpr ht0,
        Real.arcsin_lt_pi_div_two.mpr ht1⟩, Real.sin_arcsin (by linarith) ht1.le⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt)
    (Real.strictMonoOn_sin.mono fun θ (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) ↦
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩).injOn
    (fun t : ℝ ↦ Real.besselJ μ (x * t) * t ^ (μ + 1) * (1 - t ^ 2) ^ ν)
  rw [hsin_img] at hsub
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hsub,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [smul_eq_mul, abs_of_pos hcos,
    show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  linear_combination Real.besselJ μ (x * Real.sin θ) * Real.sin θ ^ (μ + 1) * mul_sq_rpow_eq hcos

/-- Specializing Sonine's first finite integral to `μ = -1 / 2` recovers the symmetric `[0, 1]`
Poisson integral representation for all `-1 / 2 < ν` and `0 < x`. -/
theorem sonine_besselJ_neg_one_half_eq_poisson {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    x ^ (ν + 1 / 2) / ((2 : ℝ) ^ (ν - 1 / 2) * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (0 : ℝ)..1,
          Real.besselJ (-1 / 2) (x * t) * t ^ (1 / 2 : ℝ) * (1 - t ^ 2) ^ (ν - 1 / 2) =
      2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t) := by
  have hson := besselJ_eq_sonine_integral (μ := -1 / 2) (ν := ν - 1 / 2)
    (by norm_num) (by linarith) hx
  rw [show (-1 / 2 : ℝ) + (ν - 1 / 2) + 1 = ν by ring, show (ν - 1 / 2 : ℝ) + 1 = ν + 1 / 2 by ring,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at hson
  rw [← hson, real_besselJ_eq_poisson_integral_zero_one hν hx]

/-! ### Section 3: Rayleigh's Closed Forms for Spherical and Half-Integer Bessel Functions -/

/-- Coercion compatibility: `((Complex.sphericalBesselJ n x).re : ℂ) = Complex.sphericalBesselJ n x`
for real `x : ℝ`. -/
theorem ofReal_re_sphericalBesselJ (n : ℕ) (x : ℝ) :
    ((Complex.sphericalBesselJ n (x : ℂ)).re : ℂ) = Complex.sphericalBesselJ n (x : ℂ) :=
  Complex.ext (by simp) (by simp [Complex.sphericalBesselJ_ofReal_im_eq_zero])

/-- Elementary formula `Re(j_0(x)) = sin x / x` for `x ≠ 0`. -/
theorem re_sphericalBesselJ_zero_eq {x : ℝ} (hx : x ≠ 0) :
    (Complex.sphericalBesselJ 0 (x : ℂ)).re = Real.sin x / x := Complex.ofReal_injective <| by
  rw [ofReal_re_sphericalBesselJ, Complex.sphericalBesselJ_zero_eq (Complex.ofReal_ne_zero.mpr hx)]
  push_cast; rfl

/-- Elementary formula `Re(j_1(x)) = sin x / x^2 - cos x / x` for `x ≠ 0`. -/
theorem re_sphericalBesselJ_one_eq {x : ℝ} (hx : x ≠ 0) :
    (Complex.sphericalBesselJ 1 (x : ℂ)).re = Real.sin x / x ^ 2 - Real.cos x / x :=
  Complex.ofReal_injective <| by
    rw [ofReal_re_sphericalBesselJ, Complex.sphericalBesselJ_one_eq (Complex.ofReal_ne_zero.mpr hx)]
    push_cast; rfl

/-- Derivative formula for `t ↦ Re(j_n(t))` on `ℝ \ {0}`. -/
theorem hasDerivAt_re_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (Complex.sphericalBesselJ n (t : ℂ)).re)
      ((n : ℝ) / x * (Complex.sphericalBesselJ n (x : ℂ)).re -
        (Complex.sphericalBesselJ (n + 1) (x : ℂ)).re) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((Complex.hasDerivAt_sphericalBesselJ n (Complex.ofReal_ne_zero.mpr hx)).comp_ofReal)
  refine hc.congr_deriv ?_
  rw [← ofReal_re_sphericalBesselJ n x, ← ofReal_re_sphericalBesselJ (n + 1) x,
    Complex.reCLM_apply,
    show ((n : ℂ) / (x : ℂ) * ((Complex.sphericalBesselJ n (x : ℂ)).re : ℂ) -
      ((Complex.sphericalBesselJ (n + 1) (x : ℂ)).re : ℂ)) =
      (((n : ℝ) / x * (Complex.sphericalBesselJ n (x : ℂ)).re -
        (Complex.sphericalBesselJ (n + 1) (x : ℂ)).re : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  simp only [Complex.ofReal_re]

/-- Half-integer cylindrical Bessel functions in terms of `Complex.sphericalBesselJ`:
`J_{n + 1/2}(x) = √(2 x / π) Re(j_n(x))` for all `n : ℕ` and `0 < x`. -/
theorem besselJ_nat_add_half_eq_sqrt_mul_re_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.besselJ ((n : ℝ) + 1 / 2) x =
      Real.sqrt (2 * x / Real.pi) * (Complex.sphericalBesselJ n (x : ℂ)).re := by
  have hs' : HasSum (fun k : ℕ ↦ Real.sqrt (2 * x / Real.pi) *
        (Complex.sphericalBesselJTerm n k (x : ℂ)).re)
      (Real.sqrt (2 * x / Real.pi) * (Complex.sphericalBesselJ n (x : ℂ)).re) :=
    ((Complex.hasSum_sphericalBesselJ n (x : ℂ)).map
      Complex.reCLM Complex.reCLM.continuous).mul_left (Real.sqrt (2 * x / Real.pi))
  refine (Real.hasSum_besselJ ((n : ℝ) + 1 / 2) x).unique (hs'.congr_fun fun k ↦ ?_)
  have hterm : (Complex.sphericalBesselJTerm n k (x : ℂ)).re =
      (-1 : ℝ) ^ k * x ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
    rw [Complex.sphericalBesselJTerm_def]; exact_mod_cast rfl
  have hG : Real.Gamma ((k : ℝ) + ((n : ℝ) + 1 / 2) + 1) =
      ((2 * (n + k) + 1)‼ : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (n + k + 1) := by
    have h := Real.Gamma_nat_add_half (n + k + 1)
    rw [show 2 * (n + k + 1) - 1 = 2 * (n + k) + 1 by omega] at h
    convert h using 2; push_cast; ring
  have hpow : (x / 2) ^ (2 * (k : ℝ) + ((n : ℝ) + 1 / 2)) =
      Real.sqrt (x / 2) * (x ^ (n + 2 * k) / (2 : ℝ) ^ (n + 2 * k)) := by
    rw [show 2 * (k : ℝ) + ((n : ℝ) + 1 / 2) = (1 / 2 : ℝ) + ((n + 2 * k : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_add (half_pos hx), ← Real.sqrt_eq_rpow, Real.rpow_natCast, div_pow]
  have hsq : Real.sqrt (2 * x / Real.pi) = 2 * Real.sqrt (x / 2) / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div hx.le, Real.sqrt_mul two_pos.le]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    linarith [Real.mul_self_sqrt two_pos.le]
  rw [hterm, hG, hpow, hsq]; push_cast
  have h2rel : (2 : ℝ) ^ (n + 2 * k) * 2 = (2 : ℝ) ^ (n + k + 1) * (2 : ℝ) ^ k := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne', pow_ne_zero _ two_ne_zero]
  linear_combination (-1 : ℝ) ^ k * x ^ (n + 2 * k) * Real.sqrt (x / 2) * h2rel.symm

/-- The `n`-th Rayleigh differential operator `(x⁻¹ d/dx)^n` acting on a real function `f`. -/
def rayleighOp : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n + 1, f, x => x⁻¹ * deriv (rayleighOp n f) x

/-- Defining recursion of `rayleighOp`. -/
theorem rayleighOp_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    rayleighOp n f x =
      match n with | 0 => f x | k + 1 => x⁻¹ * deriv (rayleighOp k f) x := by
  cases n <;> (delta rayleighOp; rfl)

/-- Base case `rayleighOp 0 f x = f x`. -/
@[simp] theorem rayleighOp_zero (f : ℝ → ℝ) (x : ℝ) :
    rayleighOp 0 f x = f x := by delta rayleighOp; rfl

/-- Inductive step `rayleighOp (n + 1) f x = x⁻¹ * deriv (rayleighOp n f) x`. -/
@[simp] theorem rayleighOp_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    rayleighOp (n + 1) f x = x⁻¹ * deriv (rayleighOp n f) x := by delta rayleighOp; rfl

/-- Local congruence: if `f =ᶠ[𝓝 x] g`, then `rayleighOp n f =ᶠ[𝓝 x] rayleighOp n g`. -/
theorem rayleighOp_congr_eventuallyEq {n : ℕ} {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    rayleighOp n f =ᶠ[𝓝 x] rayleighOp n g := by
  induction n with
  | zero => exact h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy; simp only [rayleighOp_succ, hy.deriv_eq]

/-- Linearity with respect to constant scalar multiplication. -/
theorem rayleighOp_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rayleighOp n (fun t ↦ c * f t) x = c * rayleighOp n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp only [rayleighOp_succ, show rayleighOp k (fun t ↦ c * f t) =
      fun t ↦ c * rayleighOp k f t from funext fun t ↦ ih t, deriv_const_mul_field]; ring

/-- Derivative ladder `d/dt (t^(-n) Re(j_n(t))) = -t^(-n) Re(j_{n + 1}(t))` on `ℝ \ {0}`. -/
theorem hasDerivAt_zpow_neg_mul_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℤ)) * (Complex.sphericalBesselJ n (t : ℂ)).re)
      (-(x ^ (-(n : ℤ)) * (Complex.sphericalBesselJ (n + 1) (x : ℂ)).re)) x := by
  refine ((hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)).mul
    (hasDerivAt_re_sphericalBesselJ n hx)).congr_deriv ?_
  rw [zpow_sub_one₀ hx, Int.cast_neg, Int.cast_natCast, div_eq_mul_inv]; ring

/-- Derivative ladder `d/dt (t^(-n) Re(j_n(t))) = -t^(-n) Re(j_{n + 1}(t))` in real-power form. -/
theorem hasDerivAt_rpow_neg_mul_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ)) * (Complex.sphericalBesselJ n (t : ℂ)).re)
      (-(x ^ (-(n : ℝ)) * (Complex.sphericalBesselJ (n + 1) (x : ℂ)).re)) x := by
  have hev : (fun t : ℝ ↦ t ^ (-(n : ℤ)) * (Complex.sphericalBesselJ n (t : ℂ)).re) =ᶠ[𝓝 x]
      fun t : ℝ ↦ t ^ (-(n : ℝ)) * (Complex.sphericalBesselJ n (t : ℂ)).re := by
    filter_upwards [eventually_gt_nhds hx] with t _
    rw [show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
  refine ((hasDerivAt_zpow_neg_mul_sphericalBesselJ n hx.ne').congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  rw [show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]

/-- Action of the `n`-th Rayleigh operator on `sin t / t` for `x ≠ 0`. -/
theorem rayleighOp_sin_div (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    rayleighOp n (fun t ↦ Real.sin t / t) x =
      (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * (Complex.sphericalBesselJ n (x : ℂ)).re := by
  induction n generalizing x with
  | zero => rw [rayleighOp_zero, re_sphericalBesselJ_zero_eq hx]; simp
  | succ k ih =>
    rw [rayleighOp_succ]
    have hev : rayleighOp k (fun t ↦ Real.sin t / t) =ᶠ[𝓝 x] fun t : ℝ ↦ (-1 : ℝ) ^ k *
        (t ^ (-(k : ℤ)) * (Complex.sphericalBesselJ k (t : ℂ)).re) := by
      filter_upwards [eventually_ne_nhds hx] with t ht using by rw [ih ht, mul_assoc]
    rw [hev.deriv_eq,
      ((hasDerivAt_zpow_neg_mul_sphericalBesselJ k hx).const_mul ((-1 : ℝ) ^ k)).deriv, pow_succ]
    have hzpow : x⁻¹ * x ^ (-(k : ℤ)) = x ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hx, zpow_neg_one, mul_comm]
    linear_combination (-1 : ℝ) ^ k * (-(Complex.sphericalBesselJ (k + 1) (x : ℂ)).re) * hzpow

/-- **Rayleigh's formula**: `Re(j_n(x)) = (-x)^n (x⁻¹ d/dx)^n (sin x / x)` for `n : ℕ`, `x ≠ 0`. -/
theorem sphericalBesselJ_eq_rayleighOp (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (Complex.sphericalBesselJ n (x : ℂ)).re =
      (-x) ^ n * rayleighOp n (fun t ↦ Real.sin t / t) x := by
  rw [rayleighOp_sin_div n hx, neg_eq_neg_one_mul, mul_pow]
  have hcancel : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hxpow : x ^ n * x ^ (-(n : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero n hx)]
  linear_combination
    -((Complex.sphericalBesselJ n (x : ℂ)).re * (x ^ n * x ^ (-(n : ℤ))) * hcancel) -
    (Complex.sphericalBesselJ n (x : ℂ)).re * hxpow

private lemma sqrt_two_mul_div_pi_div {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 * x / Real.pi) / x = Real.sqrt (2 / (Real.pi * x)) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_div two_pos.le, Real.sqrt_mul two_pos.le,
    Real.sqrt_mul Real.pi_pos.le]
  field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt hx.le]

/-- Half-integer closed form `J_{1/2}(x) = √(2 / (π x)) sin x` for `0 < x`. -/
theorem besselJ_one_half {x : ℝ} (hx : 0 < x) :
    Real.besselJ (1 / 2) x = Real.sqrt (2 / (Real.pi * x)) * Real.sin x := by
  have h := besselJ_nat_add_half_eq_sqrt_mul_re_sphericalBesselJ 0 hx
  simp only [Nat.cast_zero, zero_add, re_sphericalBesselJ_zero_eq hx.ne'] at h
  rw [h, ← sqrt_two_mul_div_pi_div hx]; ring

/-- Half-integer closed form `J_{3/2}(x) = √(2 / (π x)) (sin x / x - cos x)` for `0 < x`. -/
theorem besselJ_three_halves {x : ℝ} (hx : 0 < x) :
    Real.besselJ (3 / 2) x = Real.sqrt (2 / (Real.pi * x)) * (Real.sin x / x - Real.cos x) := by
  have h := besselJ_nat_add_half_eq_sqrt_mul_re_sphericalBesselJ 1 hx
  rw [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring, re_sphericalBesselJ_one_eq hx.ne'] at h
  rw [h, ← sqrt_two_mul_div_pi_div hx]; field_simp [hx.ne']

/-- Half-integer closed form `J_{-1/2}(x) = √(2 / (π x)) cos x` for `0 < x`. -/
theorem besselJ_neg_one_half {x : ℝ} (hx : 0 < x) :
    Real.besselJ (-1 / 2) x = Real.sqrt (2 / (Real.pi * x)) * Real.cos x := by
  have hrec := realBesselJ_two_mul_self (1 / 2 : ℝ) x
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    besselJ_one_half hx, besselJ_three_halves hx] at hrec
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]; field_simp [hx.ne'] at hrec
  apply mul_left_cancel₀ hx.ne'; linear_combination -hrec

/-- **Rayleigh's closed form for half-integer cylindrical Bessel functions**:
`J_{n + 1/2}(x) = √(2 x / π) (-x)^n (x⁻¹ d/dx)^n (sin x / x)` for all `n : ℕ` and `0 < x`. -/
theorem besselJ_nat_add_half_eq_rayleighOp (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.besselJ ((n : ℝ) + 1 / 2) x =
      Real.sqrt (2 * x / Real.pi) * (-x) ^ n * rayleighOp n (fun t ↦ Real.sin t / t) x := by
  rw [besselJ_nat_add_half_eq_sqrt_mul_re_sphericalBesselJ n hx,
    sphericalBesselJ_eq_rayleighOp n hx.ne', mul_assoc]

/-- Headline summary of **Rayleigh's elementary closed forms** for spherical and half-integer
Bessel functions. -/
theorem sphericalBesselJ_rayleigh_closedForm :
    (∀ (n : ℕ) (x : ℝ), x ≠ 0 →
      (Complex.sphericalBesselJ n (x : ℂ)).re =
        (-x) ^ n * rayleighOp n (fun t ↦ Real.sin t / t) x) ∧
    (∀ (n : ℕ) (x : ℝ), 0 < x →
      Real.besselJ ((n : ℝ) + 1 / 2) x =
        Real.sqrt (2 * x / Real.pi) * (-x) ^ n * rayleighOp n (fun t ↦ Real.sin t / t) x) ∧
    (∀ x : ℝ, 0 < x → Real.besselJ (1 / 2) x = Real.sqrt (2 / (Real.pi * x)) * Real.sin x) ∧
    (∀ x : ℝ, 0 < x → Real.besselJ (-1 / 2) x = Real.sqrt (2 / (Real.pi * x)) * Real.cos x) ∧
    (∀ x : ℝ, 0 < x →
      Real.besselJ (3 / 2) x = Real.sqrt (2 / (Real.pi * x)) * (Real.sin x / x - Real.cos x)) :=
  ⟨fun n _ hx ↦ sphericalBesselJ_eq_rayleighOp n hx,
   fun n _ hx ↦ besselJ_nat_add_half_eq_rayleighOp n hx,
   fun _ hx ↦ besselJ_one_half hx, fun _ hx ↦ besselJ_neg_one_half hx,
   fun _ hx ↦ besselJ_three_halves hx⟩

/-! ### Section 4: Uniform Bounds, Kapteyn's Inequality, IBP Tail, and `O(x^{-1/2})` Decay -/

/-- Uniform integer-order bound `|J_n(x)| ≤ 1` for every `n : ℤ` and `x : ℝ`. -/
theorem abs_besselJ_int_le_one (n : ℤ) (x : ℝ) : |Real.besselJ (n : ℝ) x| ≤ 1 := by
  rw [besselJ_int_eq_pi_inv_integral_cos n x, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hbound : |∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ - x * Real.sin θ)| ≤ Real.pi :=
    (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans <| by
      simpa using intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
        ((by fun_prop : Continuous fun θ : ℝ ↦
          |Real.cos ((n : ℝ) * θ - x * Real.sin θ)|).intervalIntegrable _ _)
        intervalIntegrable_const fun θ _ ↦ Real.abs_cos_le_one _
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
    (inv_mul_cancel₀ Real.pi_ne_zero)

private lemma norm_complex_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simpa using neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simpa using le_abs_self w.im)
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]

/-- **Complex Poisson strip bound**: for `-1 / 2 < ν` and all `z : ℂ`,
`‖J_ν(z)‖ ≤ (‖z‖ / 2)^ν exp(|Im z|) / Γ(ν + 1)`. -/
theorem norm_complex_besselJ_le_exp_im {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    ‖Complex.besselJ (ν : ℂ) z‖ ≤ (‖z‖ / 2) ^ ν * Real.exp |z.im| / Real.Gamma (ν + 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.besselJ_zero]; by_cases hν0 : ν = 0 <;> simp [hν0, Real.zero_rpow]
  have hν_re : -1 / 2 < (ν : ℂ).re := by simpa using hν
  rw [complex_besselJ_eq_poisson_integral hν_re z, norm_mul, norm_div,
    Complex.norm_cpow_of_ne_zero (div_ne_zero hz two_ne_zero) (ν : ℂ), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, norm_div, Complex.norm_ofNat, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos),
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
  have hint_le : ‖∫ t in (-1 : ℝ)..1,
        ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * Complex.cos (z * (t : ℂ))‖ ≤
      Real.exp |z.im| * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (by norm_num)).trans ?_
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (((intervalIntegrable_complex_poissonBesselJ hν_re z).norm).1.mono_set Ioo_subset_Ioc_self)
      ((integrableOn_one_sub_sq_rpow hν).const_mul _) measurableSet_Ioo fun t ht ↦ ?_
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hcos : ‖Complex.cos (z * (t : ℂ))‖ ≤ Real.exp |z.im| :=
      (norm_complex_cos_le_exp_abs_im (z * (t : ℂ))).trans (Real.exp_le_exp.mpr <| by
        rw [show (z * (t : ℂ)).im = z.im * t by simp, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z.im) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.ofReal_re,
      show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, mul_comm (Real.exp |z.im|)]
    exact mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg hpos.le _)
  have hw_eval : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      show ν - 1 / 2 = ν + 1 / 2 - 1 by ring,
      TauCeti.integral_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith),
      ProbabilityTheory.beta, Real.Gamma_one_half_eq, show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring]
  refine (mul_le_mul_of_nonneg_left hint_le (div_nonneg (Real.rpow_nonneg (by positivity) ν)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le))).trans_eq ?_
  rw [hw_eval, show ν + 1 / 2 = (2 * ν + 1) / 2 by ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (2 * ν + 1) / 2)).ne']

/-- Sharp Poisson-Gamma bound `|J_ν(x)| ≤ (x / 2)^ν / Γ(ν + 1)` for all `-1 / 2 ≤ ν` and `0 ≤ x`,
including both boundaries `ν = -1 / 2` and `x = 0`. -/
theorem abs_besselJ_le_div_Gamma {ν x : ℝ} (hν : -1 / 2 ≤ ν) (hx : 0 ≤ x) :
    |Real.besselJ ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Real.besselJ_zero, zero_div]; by_cases hν0 : ν = 0 <;> simp [hν0, Real.zero_rpow]
  rcases eq_or_lt_of_le hν with rfl | hνgt
  · rw [besselJ_neg_one_half hxpos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq,
      show (x / 2) ^ (-1 / 2 : ℝ) / Real.sqrt Real.pi = Real.sqrt (2 / (Real.pi * x)) by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (half_pos hxpos).le,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div,
          ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 / x)]; congr 1; ring]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one x)
  · simpa [← ofReal_besselJ_of_nonneg ν hxpos.le, abs_of_pos hxpos] using
      norm_complex_besselJ_le_exp_im hνgt (x : ℂ)

private lemma tendsto_rpow_neg_mul_besselJ_zero (μ : ℝ) :
    Tendsto (fun t : ℝ ↦ (t / 2) ^ (-μ) * Real.besselJ μ t) (𝓝[>] 0)
      (𝓝 (Real.Gamma (μ + 1))⁻¹) := by
  have hg_cont : Continuous (fun u : ℝ ↦ (μ + 1, -((u / 2) ^ 2))) :=
    continuous_const.prodMk (((continuous_id.div_const 2).pow 2).neg)
  have hF_cont : Continuous (fun u : ℝ ↦
      (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} (((-((u / 2) ^ 2) : ℝ) : ℂ))).re) := by
    change Continuous ((fun p : ℝ × ℝ ↦
      (Complex.regularizedHGFun 0 {(p.1 : ℂ)} (p.2 : ℂ)).re) ∘
        fun u : ℝ ↦ (μ + 1, -((u / 2) ^ 2)))
    exact Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp hg_cont
  have hev : (fun t : ℝ ↦ (t / 2) ^ (-μ) * Real.besselJ μ t) =ᶠ[𝓝[>] 0] fun u : ℝ ↦
      (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} (((-((u / 2) ^ 2) : ℝ) : ℂ))).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.besselJ_eq_rpow_mul, ← mul_assoc, ← Real.rpow_add (half_pos ht),
      neg_add_cancel, Real.rpow_zero, one_mul]
  refine Filter.Tendsto.congr' hev.symm ?_
  rw [← show (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)}
      (((-((0 / 2 : ℝ) ^ 2) : ℝ) : ℂ))).re = (Real.Gamma (μ + 1))⁻¹ by
      simpa using Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (μ + 1)]
  exact (hF_cont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma diffAt_deriv_realBesselJ (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv (Real.besselJ ν)) t := by
  have heq : deriv (Real.besselJ ν) =ᶠ[𝓝 t]
      fun u ↦ (Real.besselJ (ν - 1) u - Real.besselJ (ν + 1) u) / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu using (hasDerivAt_realBesselJ_div ν hu).deriv
  exact (((hasDerivAt_realBesselJ (ν - 1) ht).differentiableAt.sub
    (hasDerivAt_realBesselJ (ν + 1) ht).differentiableAt).div_const 2).congr_of_eventuallyEq heq

private lemma besselJ_pos_of_ne_zero_on {r b : ℝ} (hb : 0 < b)
    (hpos_near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.besselJ r t)
    (hne : ∀ u ∈ Ioc 0 b, Real.besselJ r u ≠ 0) :
    ∀ t ∈ Ioc 0 b, 0 < Real.besselJ r t := by
  intro t ht
  obtain ⟨a, ha_pos, ha_mem⟩ := (hpos_near.and (Ioo_mem_nhdsGT hb)).exists
  by_contra hnp; push Not at hnp
  have hlt : Real.besselJ r t < 0 := lt_of_le_of_ne hnp (hne t ht)
  have hsub : uIcc a t ⊆ Ioc 0 b := fun u hu ↦ by
    rw [mem_uIcc] at hu; rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ha_mem.1, ht.1], by linarith [ha_mem.2, ht.2]⟩
  have hcont : ContinuousOn (Real.besselJ r) (uIcc a t) :=
    fun u hu ↦ (hasDerivAt_realBesselJ r (hsub hu).1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcz⟩ := intermediate_value_uIcc hcont
    (by rw [mem_uIcc]; exact Or.inr ⟨hlt.le, ha_pos.le⟩)
  exact hne c (hsub hc) hcz

private lemma hasDerivAt_mul_deriv_realBesselJ (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u * deriv (Real.besselJ r) u)
      (((r ^ 2 - t ^ 2) / t) * Real.besselJ r t) t := by
  have hode := realBesselODEOp_besselJ r ht; simp only [realBesselODEOp_def] at hode
  refine ((hasDerivAt_id' t).mul (diffAt_deriv_realBesselJ r ht).hasDerivAt).congr_deriv ?_
  field_simp [ht.ne']; linear_combination hode

private lemma kapteyn_besselJ_pos_on_Ioc {r : ℝ} (hr : 1 ≤ r) :
    ∀ t ∈ Ioc 0 r, 0 < Real.besselJ r t := by
  have hr0 : 0 < r := by linarith
  have hpos_near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.besselJ r t := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_rpow_neg_mul_besselJ_zero r).eventually
      (lt_mem_nhds (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))))] with t ht hp using
      pos_of_mul_pos_right hp (Real.rpow_pos_of_pos (half_pos ht) _).le
  have hderiv_pos_near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t * deriv (Real.besselJ r) t := by
    have hzero : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((((continuous_id (X := ℝ)).pow 2).div_const 2).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim' := ((tendsto_rpow_neg_mul_besselJ_zero r).const_mul r).sub
      (hzero.mul (tendsto_rpow_neg_mul_besselJ_zero (r + 1)))
    rw [zero_mul, sub_zero] at hlim'
    filter_upwards [self_mem_nhdsWithin, hlim'.eventually
      (lt_mem_nhds (mul_pos hr0 (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))))] with t ht hp
    have hmul : (t / 2) ^ (-r) * (t * deriv (Real.besselJ r) t) =
        r * ((t / 2) ^ (-r) * Real.besselJ r t) -
          (t ^ 2 / 2) * ((t / 2) ^ (-(r + 1)) * Real.besselJ (r + 1) t) := by
      rw [(hasDerivAt_realBesselJ r ht).deriv, show -(r + 1) = -r - 1 by ring,
        Real.rpow_sub (half_pos ht), Real.rpow_one]; field_simp [ht.ne']
    rw [← hmul] at hp; exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos (half_pos ht) _).le
  obtain ⟨j, hj⟩ := besselJ_zero_sequence_exists
  obtain ⟨_, hpos, _, hzero, _, _⟩ :=
    besselJ_positiveZeros_sturmInterlacing (by linarith : -1 < r) j hj
  have hfirst_le : ∀ u > 0, Real.besselJ r u = 0 → j r 1 ≤ u := fun u hu hzu ↦ by
    rw [(hj r).2 0, (hj r).1]; exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hu, hzu⟩
  have hfirst_gt : r < j r 1 := by
    by_contra hle; push Not at hle
    set t₀ := j r 1
    have ht₀_pos := hpos 1 le_rfl
    have ht₀_zero := (hzero 1 le_rfl).1
    have hpos_ioo : ∀ t ∈ Ioo 0 t₀, 0 < Real.besselJ r t := fun t ht ↦
      besselJ_pos_of_ne_zero_on ht.1 hpos_near
        (fun u hu hzu ↦ by linarith [hfirst_le u hu.1 hzu, hu.2, ht.2]) t ⟨ht.1, le_rfl⟩
    obtain ⟨a, ⟨ha_J, ha_d⟩, ha_mem⟩ :=
      ((hpos_near.and hderiv_pos_near).and (Ioo_mem_nhdsGT ht₀_pos)).exists
    have htd_mono : MonotoneOn (fun u : ℝ ↦ u * deriv (Real.besselJ r) u) (Icc a t₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a t₀)
        (fun u hu ↦ (hasDerivAt_mul_deriv_realBesselJ r
          (lt_of_lt_of_le ha_mem.1 hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hasDerivAt_mul_deriv_realBesselJ r
            (lt_trans ha_mem.1 hu.1)).differentiableAt.differentiableWithinAt)
      intro u hu; rw [interior_Icc] at hu; have hu0 : 0 < u := lt_trans ha_mem.1 hu.1
      rw [(hasDerivAt_mul_deriv_realBesselJ r hu0).deriv]
      exact mul_nonneg (div_nonneg (by nlinarith [hu.2]) hu0.le) (hpos_ioo u ⟨hu0, hu.2⟩).le
    have hJ_mono : MonotoneOn (Real.besselJ r) (Icc a t₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a t₀)
        (fun u hu ↦ (hasDerivAt_realBesselJ r
          (lt_of_lt_of_le ha_mem.1 hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hasDerivAt_realBesselJ r
            (lt_trans ha_mem.1 hu.1)).differentiableAt.differentiableWithinAt)
      intro u hu; rw [interior_Icc] at hu
      exact (pos_of_mul_pos_right (lt_of_lt_of_le ha_d
        (htd_mono ⟨le_rfl, ha_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le))
        (lt_trans ha_mem.1 hu.1).le).le
    linarith [hJ_mono ⟨le_rfl, ha_mem.2.le⟩ ⟨ha_mem.2.le, le_rfl⟩ ha_mem.2.le]
  exact besselJ_pos_of_ne_zero_on hr0 hpos_near fun u hu hzu ↦ by
    linarith [hfirst_le u hu.1 hzu, hu.2]

private lemma kapteyn_pos_case {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) (hxm : x ≤ (m : ℝ)) :
    Real.besselJ (m : ℝ) x ≤
      ((x / (m : ℝ)) * Real.exp (Real.sqrt (1 - (x / (m : ℝ)) ^ 2)) /
        (1 + Real.sqrt (1 - (x / (m : ℝ)) ^ 2))) ^ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set r : ℝ := (m : ℝ); have hr0 : 0 < r := by linarith
  have hJ_pos : ∀ t ∈ Ioc 0 r, 0 < Real.besselJ r t := kapteyn_besselJ_pos_on_Ioc hm1
  let L : ℝ → ℝ := fun t ↦ t * deriv (Real.besselJ r) t / Real.besselJ r t
  let h : ℝ → ℝ := fun t ↦ L t - Real.sqrt (r ^ 2 - t ^ 2)
  have hL_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt L ((r ^ 2 - t ^ 2 - L t ^ 2) / t) t := fun t ht ↦ by
    have hJt := (hJ_pos t ⟨ht.1, ht.2.le⟩).ne'
    refine ((hasDerivAt_mul_deriv_realBesselJ r ht.1).div
      (hasDerivAt_realBesselJ r ht.1).differentiableAt.hasDerivAt hJt).congr_deriv ?_
    dsimp [L]; field_simp [ht.1.ne', hJt]
  have hh_deriv : ∀ t ∈ Ioo 0 r,
      HasDerivAt h ((r ^ 2 - t ^ 2 - L t ^ 2) / t + t / Real.sqrt (r ^ 2 - t ^ 2)) t :=
    fun t ht ↦ by
      have hsq_pos : 0 < r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hin : HasDerivAt (fun u : ℝ ↦ r ^ 2 - u ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (r ^ 2)).sub (hasDerivAt_pow 2 t) using 1; ring
      have hsq : HasDerivAt (fun u ↦ Real.sqrt (r ^ 2 - u ^ 2))
          (-(t / Real.sqrt (r ^ 2 - t ^ 2))) t :=
        (hin.sqrt hsq_pos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hsq_pos).ne'])
      exact ((hL_deriv t ht).sub hsq).congr_deriv (by ring)
  have hh_pos_near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h t := by
    have hlim1 : Tendsto (fun t : ℝ ↦ Real.besselJ (r + 1) t / (t * Real.besselJ r t)) (𝓝[>] 0)
        (𝓝 (1 / (2 * (r + 1)))) := by
      have hev : (fun t : ℝ ↦ Real.besselJ (r + 1) t / (t * Real.besselJ r t)) =ᶠ[𝓝[>] 0]
          fun t ↦ (1 / 2) * (((t / 2) ^ (-(r + 1)) * Real.besselJ (r + 1) t) /
            ((t / 2) ^ (-r) * Real.besselJ r t)) := by
        filter_upwards [Ioo_mem_nhdsGT hr0] with t ht
        rw [show -(r + 1) = -r - 1 by ring, Real.rpow_sub (half_pos ht.1), Real.rpow_one]
        field_simp [ht.1.ne', (hJ_pos t ⟨ht.1, ht.2.le⟩).ne',
          (Real.rpow_pos_of_pos (half_pos ht.1) (-r)).ne']
      refine Filter.Tendsto.congr' hev.symm ?_
      have hlimq := ((tendsto_rpow_neg_mul_besselJ_zero (r + 1)).div
        (tendsto_rpow_neg_mul_besselJ_zero r)
        (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne')).const_mul (1 / 2 : ℝ)
      rwa [show (1 / 2 : ℝ) * ((Real.Gamma (r + 1 + 1))⁻¹ / (Real.Gamma (r + 1))⁻¹) =
          1 / (2 * (r + 1)) by
        rw [Real.Gamma_add_one (by linarith : r + 1 ≠ 0)]
        field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < r + 1)).ne',
          (by linarith : r + 1 ≠ 0)]] at hlimq
    have hlim2 : Tendsto (fun t : ℝ ↦ 1 / (r + Real.sqrt (r ^ 2 - t ^ 2))) (𝓝[>] 0)
        (𝓝 (1 / (2 * r))) := by
      have h0 : 1 / (r + Real.sqrt (r ^ 2 - 0 ^ 2)) = 1 / (2 * r) := by
        rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hr0.le]; ring
      exact h0 ▸ (continuousAt_const.div (continuousAt_const.add
        ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
        (by dsimp; rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hr0.le]; linarith)
        ).tendsto.mono_left nhdsWithin_le_nhds
    have hdiff := (hlim2.sub hlim1).eventually
      (lt_mem_nhds (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))))
    filter_upwards [Ioo_mem_nhdsGT hr0, hdiff] with t ht hd
    have hJt := (hJ_pos t ⟨ht.1, ht.2.le⟩).ne'
    have hL_eq : L t = r - t ^ 2 * (Real.besselJ (r + 1) t / (t * Real.besselJ r t)) := by
      dsimp [L]; rw [(hasDerivAt_realBesselJ r ht.1).deriv]; field_simp [ht.1.ne', hJt]
    have hrt : r - Real.sqrt (r ^ 2 - t ^ 2) = t ^ 2 * (1 / (r + Real.sqrt (r ^ 2 - t ^ 2))) := by
      field_simp [(by linarith [Real.sqrt_nonneg (r ^ 2 - t ^ 2)] :
        r + Real.sqrt (r ^ 2 - t ^ 2) ≠ 0)]
      nlinarith [Real.sq_sqrt (by nlinarith [ht.1, ht.2] : 0 ≤ r ^ 2 - t ^ 2)]
    have hmul := mul_lt_mul_of_pos_left (sub_pos.mp hd) (sq_pos_of_pos ht.1)
    dsimp [h]; rw [hL_eq]; linarith
  have hh_nonneg : ∀ t ∈ Ioo 0 r, 0 ≤ h t := by
    intro t₁ ht₁; by_contra hlt; push Not at hlt
    obtain ⟨a, ha_pos, ha_mem⟩ := (hh_pos_near.and (Ioo_mem_nhdsGT ht₁.1)).exists
    let S : Set ℝ := {t ∈ Icc a t₁ | h t ≤ 0}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ha_mem.2.le, le_rfl⟩, hlt.le⟩
    have hS_bdd : BddBelow S := ⟨a, fun _ hu ↦ hu.1.1⟩
    set tstar := sInf S
    have htstar_ge : a ≤ tstar := le_csInf hS_ne fun _ hu ↦ hu.1.1
    have htstar_le : tstar ≤ t₁ := csInf_le hS_bdd ⟨⟨ha_mem.2.le, le_rfl⟩, hlt.le⟩
    have htstar_ioo : tstar ∈ Ioo 0 r :=
      ⟨lt_of_lt_of_le ha_mem.1 htstar_ge, lt_of_le_of_lt htstar_le ht₁.2⟩
    have hhtstar_le : h tstar ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hh_deriv tstar htstar_ioo).continuousAt.eventually (lt_mem_nhds hpos))
      obtain ⟨u, huS, hult⟩ := Real.lt_sInf_add_pos hS_ne hδ
      exact absurd (hball
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd huS))]; linarith))
        (not_lt.mpr huS.2)
    have hgt_a : a < tstar := lt_of_le_of_ne htstar_ge fun heq ↦ by linarith [heq ▸ hhtstar_le]
    have hpos_left : ∀ u ∈ Ico a tstar, 0 < h u := fun u hu ↦ by
      by_contra hle; push Not at hle
      exact (not_le_of_gt hu.2) (csInf_le hS_bdd ⟨⟨hu.1, le_trans hu.2.le htstar_le⟩, hle⟩)
    have hhtstar_eq : h tstar = 0 := le_antisymm hhtstar_le (ge_of_tendsto
      ((hh_deriv tstar htstar_ioo).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hgt_a] with u hu using (hpos_left u ⟨hu.1.le, hu.2⟩).le))
    have hderiv_pos : 0 < (r ^ 2 - tstar ^ 2 - L tstar ^ 2) / tstar +
        tstar / Real.sqrt (r ^ 2 - tstar ^ 2) := by
      rw [sub_eq_zero.mp hhtstar_eq, Real.sq_sqrt (by nlinarith [htstar_ioo.1, htstar_ioo.2]),
        sub_self, zero_div, zero_add]
      exact div_pos htstar_ioo.1 (Real.sqrt_pos.mpr (by nlinarith [htstar_ioo.1, htstar_ioo.2]))
    obtain ⟨u, hsl, hu_mem⟩ :=
      ((((hasDerivAt_iff_tendsto_slope.mp (hh_deriv tstar htstar_ioo)).eventually
        (lt_mem_nhds hderiv_pos)).filter_mono (nhdsWithin_mono tstar fun _ hu ↦ ne_of_lt hu)).and
        (Ioo_mem_nhdsLT hgt_a)).exists
    rw [slope_def_field, hhtstar_eq, sub_zero] at hsl
    have hneg := mul_neg_of_pos_of_neg hsl (sub_neg.mpr hu_mem.2)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu_mem.2.ne)] at hneg
    linarith [hpos_left u ⟨hu_mem.1.le, hu_mem.2⟩]
  let ψ : ℝ → ℝ := fun t ↦ Real.log (Real.besselJ r t) - r *
    (Real.sqrt (1 - (t / r) ^ 2) + Real.log (t / r) - Real.log (1 + Real.sqrt (1 - (t / r) ^ 2)))
  have hψ_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt ψ ((L t - Real.sqrt (r ^ 2 - t ^ 2)) / t) t := by
    intro t ht; have hJt := (hJ_pos t ⟨ht.1, ht.2.le⟩).ne'
    have h1 : HasDerivAt (fun u ↦ Real.log (Real.besselJ r u)) (L t / t) t := by
      refine ((hasDerivAt_realBesselJ r ht.1).differentiableAt.hasDerivAt.log hJt).congr_deriv ?_
      dsimp [L]; field_simp [ht.1.ne', hJt]
    have hrad : 0 < 1 - (t / r) ^ 2 := by
      have := (div_lt_one hr0).mpr ht.2; have htr0 := div_pos ht.1 hr0; nlinarith
    set w := Real.sqrt (1 - (t / r) ^ 2) with hw_def; have hw_pos : 0 < w := Real.sqrt_pos.mpr hrad
    have hw_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - (u / r) ^ 2)) (-(t / (r ^ 2 * w))) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id' t).div_const r).pow 2)).sqrt hrad.ne').congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [← hw_def]
      norm_num; field_simp [hr0.ne', hw_pos.ne']
    have hlog1 : HasDerivAt (fun u : ℝ ↦ Real.log (u / r)) (1 / t) t :=
      (((hasDerivAt_id' t).div_const r).log (div_pos ht.1 hr0).ne').congr_deriv
        (by field_simp [ht.1.ne', hr0.ne'])
    have hlog2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.sqrt (1 - (u / r) ^ 2)))
        (-(t / (r ^ 2 * w * (1 + w)))) t := ((hw_d.const_add 1).log (by linarith)).congr_deriv
      (by rw [← hw_def]; field_simp [hr0.ne', hw_pos.ne', (by linarith : 1 + w ≠ 0)])
    have hg_d : HasDerivAt (fun u : ℝ ↦ r * (Real.sqrt (1 - (u / r) ^ 2) + Real.log (u / r) -
        Real.log (1 + Real.sqrt (1 - (u / r) ^ 2)))) (Real.sqrt (r ^ 2 - t ^ 2) / t) t := by
      refine (((hw_d.add hlog1).sub hlog2).const_mul r).congr_deriv ?_
      have hrw : r * w = Real.sqrt (r ^ 2 - t ^ 2) := by
        rw [← Real.sqrt_sq hr0.le, ← Real.sqrt_mul (sq_nonneg r), Real.sq_sqrt (sq_nonneg r)]
        congr 1; field_simp [hr0.ne']
      have hs : r ^ 2 * w ^ 2 = r ^ 2 - t ^ 2 := by rw [Real.sq_sqrt hrad.le]; field_simp [hr0.ne']
      rw [← hrw]; field_simp [ht.1.ne', hr0.ne', hw_pos.ne', (by linarith : 1 + w ≠ 0)]; nlinarith
    exact (h1.sub hg_d).congr_deriv (by ring)
  have hψ_cont : ContinuousOn ψ (Icc x r) := fun t ht ↦ let ht0 := lt_of_lt_of_le hx0 ht.1
    (((hasDerivAt_realBesselJ r ht0).continuousAt.log (hJ_pos t ⟨ht0, ht.2⟩).ne').sub
      (continuousAt_const.mul (((((continuousAt_const.sub ((continuousAt_id.div_const r).pow 2)
        ).sqrt).add ((continuousAt_id.div_const r).log (div_pos ht0 hr0).ne')).sub
        ((continuousAt_const.add ((continuousAt_const.sub
          ((continuousAt_id.div_const r).pow 2)).sqrt)).log
          (by dsimp; linarith [Real.sqrt_nonneg (1 - (t / r) ^ 2)])))))).continuousWithinAt
  have hψ_mono : MonotoneOn ψ (Icc x r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x r) hψ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hψ_deriv t ⟨lt_trans hx0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
    intro t ht; rw [interior_Icc] at ht; rw [(hψ_deriv t ⟨lt_trans hx0 ht.1, ht.2⟩).deriv]
    exact div_nonneg (hh_nonneg t ⟨lt_trans hx0 ht.1, ht.2⟩) (lt_trans hx0 ht.1).le
  have hψ_le := hψ_mono ⟨le_rfl, hxm⟩ ⟨hxm, le_rfl⟩ hxm
  have hψr : ψ r ≤ 0 := by
    dsimp [ψ]; rw [div_self hr0.ne', one_pow, sub_self, Real.sqrt_zero, add_zero, Real.log_one,
      add_zero, sub_self, mul_zero, sub_zero]
    have h1 := abs_besselJ_int_le_one (m : ℤ) r; rw [Int.cast_natCast] at h1
    exact Real.log_nonpos (hJ_pos r ⟨hr0, le_rfl⟩).le ((le_abs_self _).trans h1)
  have hden : 0 < 1 + Real.sqrt (1 - (x / r) ^ 2) := by positivity
  have hlog_le : Real.log (Real.besselJ r x) ≤ (m : ℝ) * Real.log
      ((x / r) * Real.exp (Real.sqrt (1 - (x / r) ^ 2)) / (1 + Real.sqrt (1 - (x / r) ^ 2))) := by
    rw [Real.log_div (mul_pos (div_pos hx0 hr0) (Real.exp_pos _)).ne' hden.ne',
      Real.log_mul (div_pos hx0 hr0).ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [ψ] at hψ_le; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (hJ_pos x ⟨hx0, hxm⟩), Real.exp_nat_mul,
    Real.exp_log (div_pos (mul_pos (div_pos hx0 hr0) (Real.exp_pos _)) hden)] at hexp

/-- **Kapteyn's inequality** in algebraic power form for `n : ℤ`, `n ≠ 0`, and `|x| ≤ |n|`. -/
theorem abs_besselJ_int_le_kapteyn_pow {n : ℤ} {x : ℝ} (hn : n ≠ 0) (hx : |x| ≤ |(n : ℝ)|) :
    |Real.besselJ (n : ℝ) x| ≤
      ((|x| / |(n : ℝ)|) * Real.exp (Real.sqrt (1 - (|x| / |(n : ℝ)|) ^ 2)) /
        (1 + Real.sqrt (1 - (|x| / |(n : ℝ)|) ^ 2))) ^ n.natAbs := by
  set m := n.natAbs with hm_def
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  have habs_n : |(n : ℝ)| = (m : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have h1 : |Real.besselJ (n : ℝ) x| = |Real.besselJ (m : ℝ) x| := by
    rcases Int.natAbs_eq n with hpos | hneg
    · rw [← hm_def] at hpos; rw [hpos, Int.cast_natCast]
    · rw [← hm_def] at hneg; rw [hneg, Int.cast_neg, ← Int.cast_natCast (m : ℕ), ← Int.cast_neg,
        realBesselJ_neg_int, abs_mul]; simp
  have hJ_abs : |Real.besselJ (n : ℝ) x| = |Real.besselJ (m : ℝ) (|x|)| := by
    rw [h1]; rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg hx0, ← Int.cast_natCast m, realBesselJ_int_neg, abs_mul]; simp
  rw [habs_n] at hx ⊢; rw [hJ_abs]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, Real.besselJ_zero]; simp [(by positivity : (m : ℝ) ≠ 0)]
  · rw [abs_of_pos (kapteyn_besselJ_pos_on_Ioc (by exact_mod_cast hm) (|x|) ⟨hpos, hx⟩)]
    exact kapteyn_pos_case hm hpos hx

private lemma intervalIntegrable_one_sub_sq_three_halves {ν : ℝ} (hν : 1 / 2 < ν) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 3 / 2)) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 <| by
    convert integrableOn_one_sub_sq_rpow (α := ν - 1) (by linarith) using 3; ring

/-- Integration-by-parts identity for the real Poisson cosine integral (`1 / 2 < ν`, `0 < x`). -/
theorem poissonIntegral_eq_ibp {ν x : ℝ} (hν : 1 / 2 < ν) (hx : 0 < x) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t) =
      ((2 * ν - 1) / x) *
        ∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (ν - 3 / 2) * Real.sin (x * t) := by
  let u : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2)
  let v : ℝ → ℝ := fun t ↦ Real.sin (x * t) / x
  let du : ℝ → ℝ := fun t ↦ -(2 * ν - 1) * t * (1 - t ^ 2) ^ (ν - 3 / 2)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ u s * v s) (du t * v t + u t * Real.cos (x * t)) t := fun t ht ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
    exact ((hin.rpow_const (Or.inl (by nlinarith [ht.1, ht.2]))).congr_deriv <| by
      dsimp [du]; rw [show ν - 1 / 2 - 1 = ν - 3 / 2 by ring]; ring).mul
      (((((hasDerivAt_id' t).const_mul x).sin).div_const x).congr_deriv <| by field_simp [hx.ne'])
  have hdu_int : IntervalIntegrable (fun t ↦ du t * v t) volume (-1) 1 := by
    have hmul := (intervalIntegrable_one_sub_sq_three_halves hν).mul_continuousOn
      (by fun_prop : ContinuousOn (fun t ↦ -(2 * ν - 1) * t * v t) _)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (hmul.1.congr_fun (fun _ _ ↦ by dsimp [du]; ring) measurableSet_Ioc)
  have hcos_int := intervalIntegrable_real_poissonBesselJ (by linarith : -1 / 2 < ν) x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t ↦ u t * v t)
    (by norm_num : (-1 : ℝ) ≤ 1)
    ((ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)).mul (by fun_prop))
    hderiv (hdu_int.add hcos_int)
  have hu1 : u 1 = 0 := by dsimp [u]; norm_num; exact Real.zero_rpow (by linarith)
  have hum1 : u (-1) = 0 := by dsimp [u]; norm_num; exact Real.zero_rpow (by linarith)
  rw [hu1, hum1, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add hdu_int hcos_int,
    show ∫ t in (-1 : ℝ)..1, du t * v t = -((2 * ν - 1) / x) *
      ∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (ν - 3 / 2) * Real.sin (x * t) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [du, v]; ring] at hftc
  linarith

/-- Sharp explicit integration-by-parts `O(x⁻¹)` bound for the Poisson cosine integral:
for all `1 / 2 < ν` and `0 < x`,
`|∫_{-1}^1 (1 - t^2)^(ν - 1/2) cos(x t) dt| ≤ 2 / x`. -/
theorem abs_poissonIntegral_le_two_div {ν x : ℝ} (hν : 1 / 2 < ν) (hx : 0 < x) :
    |∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)| ≤ 2 / x := by
  rw [poissonIntegral_eq_ibp hν hx, abs_mul, abs_of_pos (div_pos (by linarith) hx)]
  have hbase := intervalIntegrable_one_sub_sq_three_halves hν
  have hdom_int : IntervalIntegrable (fun t : ℝ ↦ |t| * (1 - t ^ 2) ^ (ν - 3 / 2)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (((hbase.mul_continuousOn (by fun_prop : ContinuousOn (fun t : ℝ ↦ |t|) _)).1).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioc)
  have hf_int : IntervalIntegrable
      (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (ν - 3 / 2) * Real.sin (x * t)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (((hbase.mul_continuousOn (by fun_prop : ContinuousOn
        (fun t : ℝ ↦ t * Real.sin (x * t)) _)).1).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioc)
  have hint_le : |∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (ν - 3 / 2) * Real.sin (x * t)| ≤
      ∫ t in (-1 : ℝ)..1, |t| * (1 - t ^ 2) ^ (ν - 3 / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num) hf_int.abs hdom_int fun t ht ↦ ?_)
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 3 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [abs_mul, abs_mul, abs_of_nonneg h1t]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg t) h1t) (Real.abs_sin_le_one _)
  have hsym : ∫ t in (-1 : ℝ)..1, |t| * (1 - t ^ 2) ^ (ν - 3 / 2) =
      2 * ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (ν - 3 / 2) := by
    rw [integral_neg_one_one_of_even hdom_int fun t ↦ by simp, smul_eq_mul]
    congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; simp [abs_of_nonneg ht.1]
  have heval : ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (ν - 3 / 2) = 1 / (2 * ν - 1) := by
    have hder : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s ^ 2) ^ (ν - 1 / 2) / (2 * ν - 1))
          (t * (1 - t ^ 2) ^ (ν - 3 / 2)) t := fun t ht ↦ by
      have hin : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      refine (((hin.rpow_const (Or.inl (by nlinarith [ht.1, ht.2]))).neg).div_const
        (2 * ν - 1)).congr_deriv ?_
      rw [show ν - 1 / 2 - 1 = ν - 3 / 2 by ring]; field_simp [(by linarith : 2 * ν - 1 ≠ 0)]
    have hIR : IntervalIntegrable (fun t : ℝ ↦ |t| * (1 - t ^ 2) ^ (ν - 3 / 2)) volume 0 1 := by
      refine hdom_int.mono_set ?_
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) le_rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((ContinuousOn.neg (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦
        Or.inr (by linarith))).div_const _) hder
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((hIR.1).congr_fun (fun t ht ↦ by simp [abs_of_pos ht.1]) measurableSet_Ioc))]
    norm_num; rw [Real.zero_rpow (by linarith)]; ring
  refine (mul_le_mul_of_nonneg_left hint_le (div_nonneg (by linarith) hx.le)).trans_eq ?_
  rw [hsym, heval]; field_simp [(by linarith : 2 * ν - 1 ≠ 0)]

/-- Large-argument explicit `O(x^{-1/2})` decay bound for `Real.besselJ ν` at every real order
`ν : ℝ`, proved via Liouville-normal-form energy monotonicity. -/
theorem exists_abs_besselJ_le_rpow_neg_half (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |Real.besselJ ν x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  let u : ℝ → ℝ := fun x ↦ Real.sqrt x * Real.besselJ ν x
  let c : ℝ := ν ^ 2 - 1 / 4; let x₀ : ℝ := max 1 (2 * |ν| + 1)
  have hx₀1 : 1 ≤ x₀ := le_max_left _ _; have hx₀0 : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀1
  let E : ℝ → ℝ := fun x ↦ deriv u x ^ 2 + (1 - c / x ^ 2) * u x ^ 2
  let w : ℝ → ℝ := fun x ↦ E x * Real.exp (2 * |c| / x ^ 2)
  have hE_ge : ∀ x ≥ x₀, (1 / 2 : ℝ) * u x ^ 2 ≤ E x := fun x hx ↦ by
    have h2 : (2 * |ν|) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_right 1 (2 * |ν| + 1)]) 2
    have hfrac : c / x ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le hx₀0 hx))]; dsimp [c]; nlinarith [sq_abs ν]
    dsimp [E]; nlinarith [sq_nonneg (deriv u x), sq_nonneg (u x)]
  have hu_d : ∀ x > 0, HasDerivAt u
      (1 / (2 * Real.sqrt x) * Real.besselJ ν x + Real.sqrt x * deriv (Real.besselJ ν) x) x :=
    fun x hx ↦ (Real.hasDerivAt_sqrt hx.ne').mul
      (hasDerivAt_realBesselJ ν hx).differentiableAt.hasDerivAt
  have hu'_d : ∀ x > 0, DifferentiableAt ℝ (deriv u) x := fun x hx ↦ by
    have hsq := (Real.hasDerivAt_sqrt hx.ne').differentiableAt
    refine ((((differentiableAt_const (1 : ℝ)).div (hsq.const_mul 2)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne')).mul
      (hasDerivAt_realBesselJ ν hx).differentiableAt).add
      (hsq.mul (diffAt_deriv_realBesselJ ν hx))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using (hu_d y hy).deriv
  have hw_deriv : ∀ x ≥ x₀, HasDerivAt w
      (((2 * c / x ^ 3) * u x ^ 2 - (4 * |c| / x ^ 3) * E x) * Real.exp (2 * |c| / x ^ 2)) x := by
    intro x hx; have hxpos : 0 < x := lt_of_lt_of_le hx₀0 hx
    have hliouv := liouville_normal_form_besselJ ν hxpos
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hliouv
    have hq_d : HasDerivAt (fun y : ℝ ↦ 1 - c / y ^ 2) (2 * c / x ^ 3) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_const x c |>.div (hasDerivAt_pow 2 x)
        (pow_ne_zero 2 hxpos.ne'))).congr_deriv (by field_simp [hxpos.ne']; ring)
    have hE_d : HasDerivAt E ((2 * c / x ^ 3) * u x ^ 2) x :=
      (((hu'_d x hxpos).hasDerivAt.pow 2).add
        (hq_d.mul ((hu_d x hxpos).differentiableAt.hasDerivAt.pow 2))).congr_deriv
        (by dsimp [u, c]; linear_combination 2 * deriv u x * hliouv)
    have hexp_d : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * |c| / y ^ 2))
        (-(4 * |c| / x ^ 3) * Real.exp (2 * |c| / x ^ 2)) x :=
      (hasDerivAt_const x (2 * |c|) |>.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hxpos.ne')
        |>.exp).congr_deriv (by dsimp only [Pi.div_apply]; field_simp [hxpos.ne']; ring)
    exact (hE_d.mul hexp_d).congr_deriv (by ring)
  have hw_anti : AntitoneOn w (Ici x₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      (fun x hx ↦ (hw_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hw_deriv x hx.le).differentiableAt.differentiableWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(hw_deriv x hx.le).deriv]
    have hxpos : 0 < x := lt_trans hx₀0 hx
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hle : (2 * c / x ^ 3) * u x ^ 2 ≤ (4 * |c| / x ^ 3) * E x := calc
      (2 * c / x ^ 3) * u x ^ 2 ≤ (2 * |c| / x ^ 3) * u x ^ 2 := by gcongr; exact le_abs_self c
      _ = (4 * |c| / x ^ 3) * ((1 / 2 : ℝ) * u x ^ 2) := by ring
      _ ≤ (4 * |c| / x ^ 3) * E x := by gcongr; exact hE_ge x hx.le
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun x hx ↦ (hu_d x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt :
      ContinuousOn u (Icc 1 x₀))
  let C : ℝ := max 1 (max M (Real.sqrt (2 * max 0 (w x₀))))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx1 ↦ ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hu_le : |u x| ≤ C := by
    rcases le_total x x₀ with hle | hge
    · exact (hM x ⟨hx1, hle⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hEx : E x ≤ w x₀ := (le_mul_of_one_le_right (le_trans (by positivity) (hE_ge x hge))
        (Real.one_le_exp (by positivity))).trans (hw_anti le_rfl hge hge)
      have hsq : u x ^ 2 ≤ 2 * max 0 (w x₀) := by linarith [hE_ge x hge, le_max_right 0 (w x₀)]
      exact ((by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq :
        |u x| ≤ Real.sqrt (2 * max 0 (w x₀)))).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  rw [Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀' hsx]
  simpa [u, abs_mul, abs_of_pos hsx] using hu_le

/-- Large-argument asymptotic decay `J_ν(x) = O(x^{-1/2})` as `x → +∞` for every `ν : ℝ`. -/
theorem isBigO_besselJ_rpow_neg_half (ν : ℝ) :
    Asymptotics.IsBigO atTop (Real.besselJ ν) (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_besselJ_le_rpow_neg_half ν
  refine Asymptotics.IsBigO.of_bound C ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) _)]
    using hbound x hx

/-- Sharpness of `x^{-1/2}` decay at `ν = -1 / 2`: for every `ε > 0`, no constant `C` bounds
`|x^{1/2} J_{-1/2}(x)|` by `C (1 + x)^{-ε}` on `(0, ∞)`. -/
theorem not_exists_abs_sqrt_mul_besselJ_neg_one_half_le {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 0 < x →
      |x ^ (1 / 2 : ℝ) * Real.besselJ (-1 / 2) x| ≤ C * (1 + x) ^ (-ε) := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun k : ℕ ↦ C * (1 + 2 * Real.pi * ((k : ℝ) + 1)) ^ (-ε)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hε).comp (Filter.tendsto_atTop_add_const_left _ 1 <|
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul C
  have hc_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc_pos)).exists
  set x : ℝ := 2 * Real.pi * ((k : ℝ) + 1); have hx : 0 < x := by positivity
  have hcos : Real.cos x = 1 := by
    rw [show x = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi]
  have heval : |x ^ (1 / 2 : ℝ) * Real.besselJ (-1 / 2) x| = Real.sqrt (2 / Real.pi) := by
    rw [besselJ_neg_one_half hx, hcos, mul_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hx.le,
      show x * (2 / (Real.pi * x)) = 2 / Real.pi by field_simp [hx.ne', Real.pi_ne_zero],
      abs_of_pos hc_pos]
  linarith [hC x hx]

/-- Headline summary of uniform bounds, Poisson-Gamma bounds, complex strip bounds, Kapteyn's
inequality, the IBP Poisson tail bound, and large-argument `O(x^{-1/2})` decay with sharpness. -/
theorem besselJ_kapteyn_and_uniformDecayBound :
    (∀ (n : ℤ) (x : ℝ), |Real.besselJ (n : ℝ) x| ≤ 1) ∧
    (∀ (ν x : ℝ), -1 / 2 ≤ ν → 0 ≤ x →
      |Real.besselJ ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1)) ∧
    (∀ (ν : ℝ), -1 / 2 < ν → ∀ z : ℂ,
      ‖Complex.besselJ (ν : ℂ) z‖ ≤ (‖z‖ / 2) ^ ν * Real.exp |z.im| / Real.Gamma (ν + 1)) ∧
    (∀ (n : ℤ) (x : ℝ), n ≠ 0 → |x| ≤ |(n : ℝ)| →
      |Real.besselJ (n : ℝ) x| ≤ ((|x| / |(n : ℝ)|) *
        Real.exp (Real.sqrt (1 - (|x| / |(n : ℝ)|) ^ 2)) /
          (1 + Real.sqrt (1 - (|x| / |(n : ℝ)|) ^ 2))) ^ n.natAbs) ∧
    (∀ (ν x : ℝ), 1 / 2 < ν → 0 < x →
      |∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)| ≤ 2 / x) ∧
    (∀ ν : ℝ, ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |Real.besselJ ν x| ≤ C * x ^ (-(1 / 2 : ℝ))) ∧
    (∀ ν : ℝ, Asymptotics.IsBigO atTop (Real.besselJ ν) (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ¬ ∃ C : ℝ, ∀ x : ℝ, 0 < x →
      |x ^ (1 / 2 : ℝ) * Real.besselJ (-1 / 2) x| ≤ C * (1 + x) ^ (-ε)) :=
  ⟨abs_besselJ_int_le_one, fun _ _ hν hx ↦ abs_besselJ_le_div_Gamma hν hx,
   fun _ hν z ↦ norm_complex_besselJ_le_exp_im hν z,
   fun _ _ hn hx ↦ abs_besselJ_int_le_kapteyn_pow hn hx,
   fun _ _ hν hx ↦ abs_poissonIntegral_le_two_div hν hx, exists_abs_besselJ_le_rpow_neg_half,
   isBigO_besselJ_rpow_neg_half, fun _ hε ↦ not_exists_abs_sqrt_mul_besselJ_neg_one_half_le hε⟩

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `rayleighOp 0` on `sin t / t` at `x = π / 2`. -/
theorem rayleighOp_zero_sin_div_witness :
    rayleighOp 0 (fun t ↦ Real.sin t / t) (Real.pi / 2) = 2 / Real.pi := by simp

/-- Non-vacuity witness for `rayleighOp 1` on `sin t / t` at `x = π`. -/
theorem rayleighOp_one_sin_div_witness :
    rayleighOp 1 (fun t ↦ Real.sin t / t) Real.pi = -(1 / Real.pi ^ 2) := by
  rw [rayleighOp_sin_div 1 Real.pi_ne_zero, re_sphericalBesselJ_one_eq Real.pi_ne_zero,
    Real.sin_pi, Real.cos_pi, Nat.cast_one, zpow_neg_one]; field_simp [Real.pi_ne_zero]; ring

/-- Concrete witness `J_{1/2}(π / 2) = 2 / π`. -/
theorem besselJ_one_half_pi_div_two_witness : Real.besselJ (1 / 2) (Real.pi / 2) = 2 / Real.pi := by
  rw [besselJ_one_half (by positivity), Real.sin_pi_div_two, mul_one,
    show 2 / (Real.pi * (Real.pi / 2)) = (2 / Real.pi) ^ 2 by field_simp [Real.pi_ne_zero],
    Real.sqrt_sq (by positivity)]

/-- Concrete witness `J_{-1/2}(π) = -√2 / π`. -/
theorem besselJ_neg_one_half_pi_witness :
    Real.besselJ (-1 / 2) Real.pi = -Real.sqrt 2 / Real.pi := by
  rw [besselJ_neg_one_half Real.pi_pos, Real.cos_pi, mul_neg_one, show 2 / (Real.pi * Real.pi) =
    2 / Real.pi ^ 2 by ring, Real.sqrt_div two_pos.le, Real.sqrt_sq Real.pi_pos.le]; ring

/-- Concrete witness for the Poisson integral at `ν = 1 / 2`, `x = π / 2`. -/
theorem poisson_one_half_witness :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2) * Real.cos (Real.pi / 2 * t) =
      4 / Real.pi := by
  have hp := real_besselJ_eq_poisson_integral (ν := 1 / 2) (x := Real.pi / 2)
    (by norm_num) (by positivity)
  rw [besselJ_one_half_pi_div_two_witness, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
    mul_one, show (Real.pi / 2) / 2 = Real.pi / 4 by ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_pos.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le],
    show Real.sqrt Real.pi / 2 / Real.sqrt Real.pi = 1 / 2 by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']] at hp
  linear_combination -2 * hp

/-- Concrete witness for Sonine's first finite integral at `μ = -1 / 2`, `ν = 0`, `x = π / 2`. -/
theorem sonine_neg_one_half_zero_witness :
    (Real.pi / 2) ^ (0 + 1 : ℝ) / ((2 : ℝ) ^ (0 : ℝ) * Real.Gamma (0 + 1)) *
        ∫ t in (0 : ℝ)..1, Real.besselJ (-1 / 2) (Real.pi / 2 * t) *
          t ^ ((-1 / 2 : ℝ) + 1) * (1 - t ^ 2) ^ (0 : ℝ) = 2 / Real.pi := by
  have hs := besselJ_eq_sonine_integral (μ := -1 / 2) (ν := 0) (x := Real.pi / 2)
    (by norm_num) (by norm_num) (by positivity)
  rwa [show (-1 / 2 : ℝ) + 0 + 1 = 1 / 2 by norm_num, besselJ_one_half_pi_div_two_witness,
    eq_comm] at hs

/-- Concrete witness for Kapteyn's inequality at `n = 1`, `x = 1`. -/
theorem kapteyn_one_one_witness :
    |Real.besselJ ((1 : ℤ) : ℝ) 1| ≤ ((|(1 : ℝ)| / |((1 : ℤ) : ℝ)|) *
      Real.exp (Real.sqrt (1 - (|(1 : ℝ)| / |((1 : ℤ) : ℝ)|) ^ 2)) /
      (1 + Real.sqrt (1 - (|(1 : ℝ)| / |((1 : ℤ) : ℝ)|) ^ 2))) ^ (1 : ℤ).natAbs :=
  abs_besselJ_int_le_kapteyn_pow one_ne_zero (by simp)

end Analysis.CylindricalBesselLommel

end
