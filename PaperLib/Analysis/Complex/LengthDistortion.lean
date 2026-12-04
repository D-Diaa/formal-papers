/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ConformalDistortion
public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Length Distortion on the Unit Disk and Upper Half-Plane

This module proves the radial length distortion theorem for univalent holomorphic maps on
`Metric.ball (0 : ℂ) 1` and transfers it via the Cayley transform to
hyperbolic geodesic rays in the open upper half-plane `{z : ℂ | 0 < z.im}`.

## Main declarations

* `Complex.uhpGeodesicRay`, `Complex.uhpGeodesicRay_def`, `Complex.uhpGeodesicRay_zero`,
  `Complex.im_uhpGeodesicRay_pos`, `Complex.re_div_uhpGeodesicRay_pos`.
* `Complex.harmonicMeasureUHP_Icc_eq_arctan`, `Complex.harmonicMeasureUHP_symmetric_eq_half`.
* `Complex.exists_ray_lintegral_norm_deriv_le_disk`.
* `Complex.exists_uhpGeodesicRay_length_le`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

open PaperLib.Analysis.Complex

private abbrev ray (r θ : ℝ) : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)

private lemma norm_ray {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) : ‖ray r θ‖ = r := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr0, norm_exp_ofReal_mul_I, mul_one]

private lemma mem_ball_ray {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (θ : ℝ) :
    ray r θ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_ray hr0]; exact hrR

private lemma isSchlicht_div_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hfinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) :
    IsSchlicht (fun z ↦ f z / deriv f 0) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hfinj h0
  refine isSchlicht_iff.mpr ⟨hf.div_const _, fun z₁ hz₁ z₂ hz₂ h ↦
    hfinj hz₁ hz₂ ((div_left_inj₀ hd0).mp h), by simp [hf0], ?_⟩
  rw [((hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.div_const _).deriv, div_self hd0]

/-! ### 1. Hyperbolic geodesic rays and harmonic measure on the upper half-plane -/

/-- Hyperbolic geodesic ray in the upper half-plane issuing from `z₀` in Cayley disk direction
`θ`, parametrized by disk radius `r ∈ [0, 1]`: `r ↦ T_{z₀}⁻¹ (κ (r * exp (θ * I)))`. -/
def uhpGeodesicRay (z₀ : ℂ) (θ : ℝ) (r : ℝ) : ℂ :=
  uhpAffineInv z₀ (cayleyDiskToUHP ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))

/-- Definitional formula for `Complex.uhpGeodesicRay`. -/
theorem uhpGeodesicRay_def (z₀ : ℂ) (θ r : ℝ) :
    uhpGeodesicRay z₀ θ r =
      uhpAffineInv z₀ (cayleyDiskToUHP ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) := by rfl

/-- At `r = 0`, `uhpGeodesicRay z₀ θ 0 = z₀`. -/
@[simp]
theorem uhpGeodesicRay_zero (z₀ : ℂ) (θ : ℝ) : uhpGeodesicRay z₀ θ 0 = z₀ := by
  simp [uhpGeodesicRay_def]

/-- For `0 < z₀.im` and `r ∈ [0, 1)`, the geodesic ray stays inside `{z : ℂ | 0 < z.im}`. -/
theorem im_uhpGeodesicRay_pos {z₀ : ℂ} (hz₀ : 0 < z₀.im) (θ : ℝ) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : 0 < (uhpGeodesicRay z₀ θ r).im :=
  (bijOn_uhpAffineInv hz₀).mapsTo (bijOn_cayleyDiskToUHP.mapsTo (mem_ball_ray hr.1 hr.2 θ))

private lemma exp_ofReal_mul_I_ne_one_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    exp ((θ : ℂ) * I) ≠ 1 := fun h ↦ by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have hθn : θ = n * (2 * π) := by
    simpa [mul_assoc, mul_im, ofReal_im, ofReal_re] using congrArg im hn
  rcases le_or_gt n 0 with hn0 | hn1
  · nlinarith [hθ.1, Real.pi_pos, (by exact_mod_cast hn0 : (n : ℝ) ≤ 0)]
  · nlinarith [hθ.2, Real.pi_pos, (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))]

/-- **Angle bound along hyperbolic geodesic rays:** for `0 < z₀.im`, `θ ∈ (0, 2π)`, and
`r ∈ (0, 1]`, `(uhpGeodesicRay z₀ θ r - z₀) / (uhpGeodesicRay z₀ θ 1 - z₀)` has positive
real part. -/
theorem re_div_uhpGeodesicRay_pos {z₀ : ℂ} (hz₀ : 0 < z₀.im) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 < ((uhpGeodesicRay z₀ θ r - z₀) / (uhpGeodesicRay z₀ θ 1 - z₀)).re := by
  set u : ℂ := exp ((θ : ℂ) * I)
  have hu_ne_one : u ≠ 1 := exp_ofReal_mul_I_ne_one_of_Ioo hθ
  have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr hu_ne_one.symm
  have h1mru : 1 - (r : ℂ) * u ≠ 0 := fun h ↦ by
    have hru : (r : ℂ) * u = 1 := (sub_eq_zero.mp h).symm
    have hr1 : r = 1 := by
      have := congrArg (‖·‖) hru; rwa [norm_ray hr.1.le, norm_one] at this
    exact hu_ne_one (by simpa [hr1] using hru)
  have hsub : ∀ s : ℝ, 1 - (s : ℂ) * u ≠ 0 → uhpGeodesicRay z₀ θ s - z₀ =
      (z₀.im : ℂ) * (2 * I * ((s : ℂ) * u) / (1 - (s : ℂ) * u)) := fun s hs ↦ by
    have h1 : cayleyDiskToUHP ((s : ℂ) * u) - I =
        2 * I * ((s : ℂ) * u) / (1 - (s : ℂ) * u) := by
      rw [cayleyDiskToUHP_def]; field_simp [hs]; ring
    rw [uhpGeodesicRay_def, uhpAffineInv_def, ← h1]; linear_combination re_add_im z₀
  have hratio : (uhpGeodesicRay z₀ θ r - z₀) / (uhpGeodesicRay z₀ θ 1 - z₀) =
      (r : ℂ) * ((1 - u) / (1 - (r : ℂ) * u)) := by
    rw [hsub r h1mru, hsub 1 (by simpa using h1mu)]; simp only [ofReal_one, one_mul]
    have hu_ne : u ≠ 0 := exp_ne_zero _
    field_simp [ofReal_ne_zero.mpr hz₀.ne', I_ne_zero, hu_ne, h1mu, h1mru]
  rw [hratio, re_ofReal_mul]; refine mul_pos hr.1 ?_
  have hinv_re : 0 < ((1 - (r : ℂ) * u) / (1 - u)).re := by
    have hnormSq_u : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := normSq_eq_norm_sq u
      rw [norm_exp_ofReal_mul_I, one_pow, normSq_apply] at h; nlinarith
    have hnormSq_1mu : normSq (1 - u) = 2 * (1 - u.re) := by
      rw [normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; nlinarith
    have hinv1mu : (1 / (1 - u)).re = 1 / 2 := by
      rw [one_div, inv_re, sub_re, one_re, hnormSq_1mu]
      field_simp [(by linarith [normSq_pos.mpr h1mu] : (0 : ℝ) < 1 - u.re).ne']
    have hsplit : (1 - (r : ℂ) * u) / (1 - u) =
        (r : ℂ) + ((1 - r : ℝ) : ℂ) * (1 / (1 - u)) := by push_cast; field_simp [h1mu]; ring
    rw [hsplit, add_re, ofReal_re, re_ofReal_mul, hinv1mu]; linarith [hr.1]
  rw [← inv_div, inv_re]; exact div_pos hinv_re (normSq_pos.mpr (div_ne_zero h1mru h1mu))

/-- Exact evaluation of upper half-plane harmonic measure of a closed interval `[a, b]` (`a ≤ b`)
at `z₀ ∈ ℍ` via `Real.arctan`. -/
theorem harmonicMeasureUHP_Icc_eq_arctan {z₀ : ℂ} (hz₀ : 0 < z₀.im) {a b : ℝ}
    (hab : a ≤ b) :
    harmonicMeasureUHP (Icc a b) z₀ =
      (Real.arctan ((b - z₀.re) / z₀.im) - Real.arctan ((a - z₀.re) / z₀.im)) / π := by
  rw [harmonicMeasureUHP_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - z₀.re) / z₀.im) / π)
        (poissonKernelUHP z₀ t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - z₀.re) / z₀.im) (1 / z₀.im) t :=
      ((hasDerivAt_id t).sub_const z₀.re).div_const z₀.im
    refine (((Real.hasDerivAt_arctan _).comp t h1).div_const π).congr_deriv ?_
    rw [poissonKernelUHP_def]
    have hden : (z₀.re - t) ^ 2 + z₀.im ^ 2 ≠ 0 := by positivity
    have hden' : 1 + ((t - z₀.re) / z₀.im) ^ 2 ≠ 0 := by positivity
    field_simp [hz₀.ne', Real.pi_ne_zero, hden, hden']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (integrable_poissonKernelUHP hz₀).integrableOn.intervalIntegrable, ← sub_div]

/-- For `0 < z₀.im`, the symmetric interval `[Re z₀ - Im z₀, Re z₀ + Im z₀]` has harmonic
measure `1 / 2` at `z₀` in the upper half-plane. -/
theorem harmonicMeasureUHP_symmetric_eq_half {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    harmonicMeasureUHP (Icc (z₀.re - z₀.im) (z₀.re + z₀.im)) z₀ =
      1 / 2 := by
  rw [harmonicMeasureUHP_Icc_eq_arctan hz₀ (by linarith),
    show (z₀.re + z₀.im - z₀.re) / z₀.im = 1 by field_simp [hz₀.ne']; ring,
    show (z₀.re - z₀.im - z₀.re) / z₀.im = -1 by field_simp [hz₀.ne']; ring,
    Real.arctan_one, Real.arctan_neg, Real.arctan_one]
  field_simp [Real.pi_ne_zero]; ring

private lemma cayleyDiskToUHP_exp_I_eq_neg_cot {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    cayleyDiskToUHP (exp ((θ : ℂ) * I)) =
      ((-Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [cayleyDiskToUHP_def, ← mul_div_assoc,
    div_eq_iff (sub_ne_zero.mpr (exp_ofReal_mul_I_ne_one_of_Ioo hθ).symm), ofReal_div, ofReal_neg,
    neg_div, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff (ofReal_ne_zero.mpr hsin_pos.ne')]
  have hcos_eq : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hcos_eq, hsin_eq]
  apply Complex.ext
  · simp only [mul_re, add_re, sub_re, neg_re, one_re, I_re, ofReal_re, mul_im, add_im, sub_im,
      one_im, I_im, ofReal_im]
    linear_combination -2 * Real.cos (θ / 2) * Real.sin_sq_add_cos_sq (θ / 2)
  · simp only [mul_re, add_re, sub_re, one_re, I_re, ofReal_re, mul_im, add_im, sub_im, neg_im,
      one_im, I_im, ofReal_im]; ring

private lemma uhpGeodesicRay_one_mem_of_arctan {z₀ : ℂ} (hz₀ : 0 < z₀.im) {a b θ : ℝ}
    (hθ₁ : π + 2 * Real.arctan ((a - z₀.re) / z₀.im) < θ)
    (hθ₂ : θ < π + 2 * Real.arctan ((b - z₀.re) / z₀.im)) :
    θ ∈ Ioo (0 : ℝ) (2 * π) ∧
      uhpGeodesicRay z₀ θ 1 ∈ ((↑) : ℝ → ℂ) '' Ioo a b := by
  have hθ_Ioo : θ ∈ Ioo (0 : ℝ) (2 * π) :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((a - z₀.re) / z₀.im)],
     by linarith [Real.arctan_lt_pi_div_two ((b - z₀.re) / z₀.im)]⟩
  refine ⟨hθ_Ioo, ?_⟩
  rw [uhpGeodesicRay_def, ofReal_one, one_mul, cayleyDiskToUHP_exp_I_eq_neg_cot hθ_Ioo,
    uhpAffineInv_def]
  refine ⟨z₀.re + z₀.im * (-Real.cos (θ / 2) / Real.sin (θ / 2)), ?_, by push_cast; rfl⟩
  set t : ℝ := θ / 2 - π / 2
  have ht : t ∈ Ioo (-(π / 2)) (π / 2) := by
    dsimp [t]; exact ⟨by linarith [hθ_Ioo.1], by linarith [hθ_Ioo.2]⟩
  have htan_lo : (a - z₀.re) / z₀.im < Real.tan t := by
    rw [← Real.tan_arctan ((a - z₀.re) / z₀.im)]
    exact Real.strictMonoOn_tan ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      ht (by dsimp [t]; linarith)
  have htan_hi : Real.tan t < (b - z₀.re) / z₀.im := by
    rw [← Real.tan_arctan ((b - z₀.re) / z₀.im)]
    exact Real.strictMonoOn_tan ht
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ (by dsimp [t]; linarith)
  rw [show -Real.cos (θ / 2) / Real.sin (θ / 2) = Real.tan t by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]]
  rw [div_lt_iff₀ hz₀] at htan_lo; rw [lt_div_iff₀ hz₀] at htan_hi
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Poisson kernel domination by the 1D Hardy–Littlewood maximal function -/

private lemma poissonKernel_disk_eq {ρ r φ θ : ℝ} (hρ : 0 < ρ) (hr0 : 0 ≤ r) :
    poissonKernel 0 (ray r θ) (circleMap 0 ρ φ) =
      (ρ ^ 2 - r ^ 2) / ((ρ - r) ^ 2 + 4 * ρ * r * Real.sin ((φ - θ) / 2) ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, circleMap, zero_add,
    norm_ray hρ.le, norm_ray hr0]
  congr 1; rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  have hsin2 : 1 - Real.cos (φ - θ) = 2 * Real.sin ((φ - θ) / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((φ - θ) / 2)
    rw [show 2 * ((φ - θ) / 2) = φ - θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq ((φ - θ) / 2)]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq θ +
    2 * ρ * r * Real.cos_sub φ θ + 2 * ρ * r * hsin2

private lemma poissonKernel_disk_le {ρ r φ θ : ℝ} (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1)
    (hr0 : 0 ≤ r) (hrρ : r < ρ) (ht : |φ - θ| ≤ π) :
    poissonKernel 0 (ray r θ) (circleMap 0 ρ φ) ≤
      204 * (ρ - r) / ((ρ - r) ^ 2 + (φ - θ) ^ 2) := by
  rw [poissonKernel_disk_eq (by linarith) hr0]
  have hδ : 0 < ρ - r := sub_pos.mpr hrρ
  have hpi_le : π ≤ 4 := le_of_lt Real.pi_lt_four
  have hden0 : 0 < (ρ - r) ^ 2 + (φ - θ) ^ 2 := by positivity
  by_cases hr_half : r ≤ ρ / 2
  · have hle3 : (ρ ^ 2 - r ^ 2) /
        ((ρ - r) ^ 2 + 4 * ρ * r * Real.sin ((φ - θ) / 2) ^ 2) ≤ 3 :=
      (div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hδ)
        (le_add_of_nonneg_right (by positivity))).trans <| by
        rw [show ρ ^ 2 - r ^ 2 = (ρ + r) * (ρ - r) by ring, sq,
          mul_div_mul_right _ _ hδ.ne', div_le_iff₀ hδ]; linarith
    refine hle3.trans ?_; rw [le_div_iff₀ hden0]
    have ht4 : (φ - θ) ^ 2 ≤ 16 := by nlinarith [sq_abs (φ - θ), abs_nonneg (φ - θ)]
    nlinarith [sq_nonneg (ρ - r)]
  · push Not at hr_half
    have h2pos : (0 : ℝ) < 2 := zero_lt_two
    have hsin_sq : (φ - θ) ^ 2 / π ^ 2 ≤ Real.sin ((φ - θ) / 2) ^ 2 := by
      have h1 : |φ - θ| / π ≤ |Real.sin ((φ - θ) / 2)| := by
        simpa [abs_div, abs_of_pos h2pos, mul_div_mul_comm] using
          Real.mul_abs_le_abs_sin (x := (φ - θ) / 2) (by rw [abs_div, abs_of_pos h2pos]; linarith)
      simpa [div_pow, sq_abs] using pow_le_pow_left₀ (by positivity) h1 2
    have hcoef : (1 / 32 : ℝ) * (φ - θ) ^ 2 ≤ 4 * ρ * r * Real.sin ((φ - θ) / 2) ^ 2 :=
      calc (1 / 32 : ℝ) * (φ - θ) ^ 2 = (1 / 2 : ℝ) * ((φ - θ) ^ 2 / 4 ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * ((φ - θ) ^ 2 / π ^ 2) := by gcongr
        _ ≤ (4 * ρ * r) * Real.sin ((φ - θ) / 2) ^ 2 :=
            mul_le_mul (by nlinarith) hsin_sq (by positivity) (by positivity)
    have hden_ge : (1 / 32 : ℝ) * ((ρ - r) ^ 2 + (φ - θ) ^ 2) ≤
        (ρ - r) ^ 2 + 4 * ρ * r * Real.sin ((φ - θ) / 2) ^ 2 := by
      nlinarith [sq_nonneg (ρ - r)]
    calc _ ≤ (2 * (ρ - r)) / ((1 / 32 : ℝ) * ((ρ - r) ^ 2 + (φ - θ) ^ 2)) :=
          (div_le_div_of_nonneg_left (by nlinarith) (by positivity) hden_ge).trans
            (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      _ = 64 * (ρ - r) / ((ρ - r) ^ 2 + (φ - θ) ^ 2) := by field_simp [hden0.ne']; ring
      _ ≤ 204 * (ρ - r) / ((ρ - r) ^ 2 + (φ - θ) ^ 2) := by gcongr; norm_num

private lemma ofReal_cauchyKernel_le_tsum_ball {δ θ φ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (δ / (δ ^ 2 + (φ - θ) ^ 2)) ≤
      ∑' k : ℕ, (ball θ ((2 : ℝ) ^ k * δ)).indicator
        (fun _ ↦ ENNReal.ofReal (4 / ((4 : ℝ) ^ k * δ))) φ := by
  by_cases h0 : |φ - θ| < δ
  · refine le_trans ?_ (le_tsum _ (0 : ℕ))
    rw [indicator_of_mem (by simpa [mem_ball, Real.dist_eq] using h0), pow_zero, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc δ / (δ ^ 2 + (φ - θ) ^ 2) ≤ δ / δ ^ 2 :=
          div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos hδ)
            (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ 4 / δ := by rw [sq, div_mul_eq_div_div, div_self hδ.ne']; gcongr; norm_num
  · push Not at h0
    have hex : ∃ n : ℕ, |φ - θ| < (2 : ℝ) ^ n * δ :=
      let ⟨n, hn⟩ := pow_unbounded_of_one_lt (|φ - θ| / δ) one_lt_two
      ⟨n, (div_lt_iff₀ hδ).mp hn⟩
    classical
    set m : ℕ := Nat.find hex
    have hm_lt : |φ - θ| < (2 : ℝ) ^ m * δ := Nat.find_spec hex
    obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show m ≠ 0 by rintro hm0; rw [hm0, pow_zero, one_mul] at hm_lt; linarith)
    have hk_lt : |φ - θ| < (2 : ℝ) ^ (k + 1) * δ := by simpa [hmk] using hm_lt
    have hk_le : (2 : ℝ) ^ k * δ ≤ |φ - θ| := not_lt.mp <|
      Nat.find_min hex (by rw [show Nat.find hex = m from rfl, hmk]; exact k.lt_succ_self)
    refine le_trans ?_ (le_tsum _ (k + 1))
    rw [indicator_of_mem (by simpa [mem_ball, Real.dist_eq] using hk_lt)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4pow : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq : (4 : ℝ) ^ k * δ ^ 2 ≤ (φ - θ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hk_le 2; rwa [mul_pow, ← h4pow, sq_abs] at h1
    calc δ / (δ ^ 2 + (φ - θ) ^ 2) ≤ δ / ((4 : ℝ) ^ k * δ ^ 2) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith [sq_nonneg δ])
      _ = 4 / ((4 : ℝ) ^ (k + 1) * δ) := by rw [pow_succ]; field_simp [hδ.ne']; ring

private lemma lintegral_cauchyKernel_mul_le {f : ℝ → ℝ}
    (hf : Measurable (fun φ ↦ ‖f φ‖ₑ)) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ φ, ENNReal.ofReal (δ / (δ ^ 2 + (φ - θ) ^ 2)) * ‖f φ‖ₑ ≤
      16 * TauCeti.maximalFunction volume f θ := by
  let shell : ℕ → ℝ → ℝ≥0∞ := fun k φ ↦ (ball θ ((2 : ℝ) ^ k * δ)).indicator
    (fun _ ↦ ENNReal.ofReal (4 / ((4 : ℝ) ^ k * δ))) φ
  have hle_tsum : ∫⁻ φ, ENNReal.ofReal (δ / (δ ^ 2 + (φ - θ) ^ 2)) * ‖f φ‖ₑ ≤
      ∑' k : ℕ, ∫⁻ φ, shell k φ * ‖f φ‖ₑ :=
    (lintegral_mono fun φ ↦
      (mul_le_mul_left (ofReal_cauchyKernel_le_tsum_ball hδ) _).trans_eq
        ENNReal.tsum_mul_right.symm).trans_eq <|
      lintegral_tsum fun k ↦ ((measurable_const.indicator measurableSet_ball).mul hf).aemeasurable
  have hterm : ∀ k : ℕ, ∫⁻ φ, shell k φ * ‖f φ‖ₑ ≤
      (2⁻¹ : ℝ≥0∞) ^ k * (8 * TauCeti.maximalFunction volume f θ) := fun k ↦ by
    set rk : ℝ := (2 : ℝ) ^ k * δ
    have hrk : 0 < rk := by dsimp [rk]; positivity
    have hrew : (fun φ ↦ shell k φ * ‖f φ‖ₑ) = (ball θ rk).indicator
        (fun φ ↦ ENNReal.ofReal (4 / ((4 : ℝ) ^ k * δ)) * ‖f φ‖ₑ) := by
      ext φ; dsimp only [shell, rk]; by_cases hφ : φ ∈ ball θ rk <;> simp [indicator]
    rw [hrew, lintegral_indicator measurableSet_ball,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hball := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (μ := volume) (f := f)
      (x := θ) hrk (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_ball] at hball
    have hcoef : ENNReal.ofReal (4 / ((4 : ℝ) ^ k * δ)) * ENNReal.ofReal (2 * rk) =
        (2⁻¹ : ℝ≥0∞) ^ k * 8 := by
      rw [← ENNReal.ofReal_mul (by positivity),
        show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
          rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_pow (by positivity),
        show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [rk]
      have h4pow : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4pow, inv_pow]; field_simp [hδ.ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
    exact (mul_le_mul_right hball _).trans_eq (by rw [← mul_assoc, hcoef, mul_assoc])
  have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
        show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num, inv_inv]
  exact hle_tsum.trans ((tsum_le_tsum hterm).trans_eq (by rw [ENNReal.tsum_mul_right, hgeom]; ring))

private lemma re_holomorphic_le_maximalFunction_disk {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball 0 1)) (hL_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (L z).re)
    {ρ : ℝ} (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1) :
    let fρ : ℝ → ℝ :=
      (Icc (-2 * π) (2 * π)).indicator (fun φ ↦ (L (circleMap 0 ρ φ)).re)
    (∫⁻ φ, ‖fρ φ‖ₑ = ENNReal.ofReal (4 * π * (L 0).re)) ∧
    ∀ θ ∈ Ioo (-π) π, ∀ r ∈ Ico (0 : ℝ) ρ,
      ENNReal.ofReal (L (ray r θ)).re ≤ 600 * TauCeti.maximalFunction volume fρ θ := by
  intro fρ
  have hρ_pos : 0 < ρ := by linarith
  have hcl_sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hρ1
  have hL_diffCl : DiffContOnCl ℂ L (ball 0 ρ) := ⟨hL.mono (ball_subset_ball hρ1.le), by
    rw [closure_ball (0 : ℂ) hρ_pos.ne']; exact (hL.mono hcl_sub).continuousOn⟩
  have hLcm : Continuous (fun φ : ℝ ↦ L (circleMap 0 ρ φ)) :=
    (hL.mono hcl_sub).continuousOn.comp_continuous (continuous_circleMap 0 ρ)
      (fun φ ↦ sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le φ))
  have hv_cont : Continuous (fun φ : ℝ ↦ (L (circleMap 0 ρ φ)).re) := continuous_re.comp hLcm
  have hv_nn : ∀ φ : ℝ, 0 ≤ (L (circleMap 0 ρ φ)).re := fun φ ↦
    hL_nn _ (hcl_sub (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le φ)))
  have hv_per : Function.Periodic (fun φ : ℝ ↦ (L (circleMap 0 ρ φ)).re) (2 * π) :=
    fun φ ↦ by simp [periodic_circleMap 0 ρ φ]
  have hmeas_fρ : Measurable (fun φ ↦ ‖fρ φ‖ₑ) :=
    (hv_cont.measurable.indicator measurableSet_Icc).eNorm
  constructor
  · have hmean :
        ∫ φ in (0 : ℝ)..(2 * π), (L (circleMap 0 ρ φ)).re = 2 * π * (L 0).re := by
      have hre := congrArg re (by rwa [abs_of_pos hρ_pos] :
        DiffContOnCl ℂ L (ball 0 |ρ|)).circleAverage
      rw [Real.circleAverage_def, real_smul, re_ofReal_mul] at hre
      have hcomm : (∫ φ in (0 : ℝ)..(2 * π), L (circleMap 0 ρ φ)).re =
          ∫ φ in (0 : ℝ)..(2 * π), (L (circleMap 0 ρ φ)).re :=
        (reCLM.intervalIntegral_comp_comm (hLcm.intervalIntegrable _ _)).symm
      rw [hcomm] at hre; rw [← hre]; field_simp [show (2 * π : ℝ) ≠ 0 by positivity]
    have hfρ_eq : ∫⁻ φ, ‖fρ φ‖ₑ =
        ∫⁻ φ in Icc (-2 * π) (2 * π), ENNReal.ofReal (L (circleMap 0 ρ φ)).re := by
      rw [← lintegral_indicator measurableSet_Icc]; refine lintegral_congr fun φ ↦ ?_
      dsimp only [fρ]; by_cases hφ : φ ∈ Icc (-2 * π) (2 * π)
      · rw [indicator_of_mem hφ, indicator_of_mem hφ, Real.eNorm_eq_ofReal (hv_nn φ)]
      · rw [indicator_of_notMem hφ, indicator_of_notMem hφ, eNorm_zero]
    rw [hfρ_eq, setLIntegral_congr Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal (hv_cont.intervalIntegrable _ _).1 (.of_forall hv_nn),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hv_cont.intervalIntegrable (-2 * π) 0) (hv_cont.intervalIntegrable 0 (2 * π)),
      show ∫ φ in (-2 * π)..0, (L (circleMap 0 ρ φ)).re =
        ∫ φ in (0 : ℝ)..(2 * π), (L (circleMap 0 ρ φ)).re by
          simpa using hv_per.intervalIntegral_add_eq (-2 * π) 0, hmean]
    congr 1; ring
  · intro θ hθ r hr
    set w : ℂ := ray r θ
    have hr0 : 0 ≤ r := hr.1
    have hw_ball : w ∈ ball (0 : ℂ) ρ := mem_ball_ray hr0 hr.2 θ
    have hpk_cont : Continuous (fun φ : ℝ ↦ poissonKernel 0 w (circleMap 0 ρ φ)) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      have hw_nsph : w ∉ sphere (0 : ℂ) |ρ| := by
        rw [abs_of_pos hρ_pos, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hw_ball).ne
      exact continuous_re.comp ((continuousOn_herglotzRieszKernel_sphere hw_nsph).comp_continuous
        (continuous_circleMap 0 ρ) fun φ ↦ by
          rw [abs_of_pos hρ_pos]; exact circleMap_mem_sphere 0 hρ_pos.le φ)
    have hre_pois : (L w).re = (2 * π)⁻¹ * ∫ φ in (θ - π)..(θ + π),
        poissonKernel 0 w (circleMap 0 ρ φ) * (L (circleMap 0 ρ φ)).re := by
      have hre := congrArg re (hL_diffCl.circleAverage_poissonKernel_smul hw_ball)
      rw [Real.circleAverage_def, real_smul, re_ofReal_mul] at hre
      have hcomm : (∫ φ in (0 : ℝ)..(2 * π),
          poissonKernel 0 w (circleMap 0 ρ φ) • L (circleMap 0 ρ φ)).re =
          ∫ φ in (0 : ℝ)..(2 * π),
            poissonKernel 0 w (circleMap 0 ρ φ) * (L (circleMap 0 ρ φ)).re := by
        simpa [real_smul, re_ofReal_mul] using
          (reCLM.intervalIntegral_comp_comm ((hpk_cont.smul hLcm).intervalIntegrable _ _)).symm
      have hshift := (show Function.Periodic (fun φ : ℝ ↦
          poissonKernel 0 w (circleMap 0 ρ φ) * (L (circleMap 0 ρ φ)).re) (2 * π) from
        fun φ ↦ by simp [periodic_circleMap 0 ρ φ]).intervalIntegral_add_eq 0 (θ - π)
      rw [zero_add, show θ - π + 2 * π = θ + π by ring] at hshift
      rw [← hre, ← hshift, ← hcomm]; rfl
    have hpk_nn : ∀ φ : ℝ, 0 ≤ poissonKernel 0 w (circleMap 0 ρ φ) := fun φ ↦ by
      rw [poissonKernel_disk_eq hρ_pos hr0]
      exact div_nonneg (by nlinarith [hr.1, hr.2]) (by positivity)
    have hprod_cont : Continuous
        (fun φ : ℝ ↦ poissonKernel 0 w (circleMap 0 ρ φ) * (L (circleMap 0 ρ φ)).re) :=
      hpk_cont.mul hv_cont
    have hre_lint : ENNReal.ofReal (L w).re = ENNReal.ofReal ((2 * π)⁻¹) *
        ∫⁻ φ in ball θ π,
          ENNReal.ofReal (poissonKernel 0 w (circleMap 0 ρ φ)) * ‖fρ φ‖ₑ := by
      rw [hre_pois, ENNReal.ofReal_mul (by positivity),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ofReal_integral_eq_lintegral_ofReal (hprod_cont.intervalIntegrable _ _).1
          (.of_forall fun φ ↦ mul_nonneg (hpk_nn φ) (hv_nn φ)),
        setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← Real.ball_eq_Ioo]
      congr 1; refine setLIntegral_congr_fun measurableSet_ball fun φ hφ ↦ ?_
      rw [Real.ball_eq_Ioo] at hφ; rw [ENNReal.ofReal_mul (hpk_nn φ)]; dsimp only [fρ]
      rw [indicator_of_mem (⟨by linarith [hθ.1, hφ.1], by linarith [hθ.2, hφ.2]⟩ :
        φ ∈ Icc (-2 * π) (2 * π)), Real.eNorm_eq_ofReal (hv_nn φ)]
    set δ : ℝ := ρ - r
    have hstep : ∫⁻ φ in ball θ π,
        ENNReal.ofReal (poissonKernel 0 w (circleMap 0 ρ φ)) * ‖fρ φ‖ₑ ≤
        204 * ∫⁻ φ, ENNReal.ofReal (δ / (δ ^ 2 + (φ - θ) ^ 2)) * ‖fρ φ‖ₑ := by
      rw [← lintegral_const_mul' _ _ (by norm_num : (204 : ℝ≥0∞) ≠ ∞)]
      refine (setLIntegral_mono' measurableSet_ball fun φ hφ ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [Real.ball_eq_Ioo] at hφ
      have hle := poissonKernel_disk_le (φ := φ) (θ := θ) hρ hρ1 hr.1 hr.2
        (abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
      rw [← mul_assoc]
      refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal hle).trans_eq ?_) _
      rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hcoef : ENNReal.ofReal ((2 * π)⁻¹) * (204 * 16) ≤ 600 := by
      rw [show (204 * 16 : ℝ≥0∞) = ENNReal.ofReal 3264 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul,
        show (600 : ℝ≥0∞) = ENNReal.ofReal 600 by norm_num]
      exact ENNReal.ofReal_le_ofReal
        ((div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three]))
    rw [hre_lint]
    calc _ ≤ ENNReal.ofReal ((2 * π)⁻¹) *
              (204 * (16 * TauCeti.maximalFunction volume fρ θ)) :=
          mul_le_mul_right (hstep.trans (mul_le_mul_right
            (lintegral_cauchyKernel_mul_le hmeas_fρ (sub_pos.mpr hr.2) θ) 204)) _
      _ = (ENNReal.ofReal ((2 * π)⁻¹) * (204 * 16)) *
            TauCeti.maximalFunction volume fρ θ := by ring
      _ ≤ 600 * TauCeti.maximalFunction volume fρ θ := mul_le_mul_left hcoef _

/-! ### 3. Disk length distortion -/

private lemma exists_log_bound_of_univalent_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) :
    let d := conformalBoundaryDist f (ball 0 1) 0
    0 < d ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (L z).re) ∧ (L 0).re = Real.log 16 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 5 * d * Real.exp (2 * (L z).re) := by
  intro d
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hfinj h0
  have hd_pos : 0 < d := (mul_pos (by norm_num) (norm_pos_iff.mpr hd0)).trans_le
    (one_fourth_norm_deriv_le_conformalBoundaryDist_disk hf hfinj)
  have hcompl_ne : (f '' ball 0 1)ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ :=
      nonempty_compl_image_ball_of_isSchlicht (isSchlicht_div_deriv hf hfinj hf0)
    exact ⟨w * deriv f 0, fun ⟨z, hz, hz_eq⟩ ↦ hw ⟨z, hz, by simp [hz_eq, hd0]⟩⟩
  have hcompl_closed : IsClosed (f '' ball 0 1)ᶜ :=
    (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hfinj).isClosed_compl
  obtain ⟨a, ha_mem, ha_dist⟩ := hcompl_closed.exists_infDist_eq_dist hcompl_ne 0
  have ha_norm : ‖a‖ = d := by
    simpa [d, conformalBoundaryDist_def, hf0, dist_zero_left] using ha_dist.symm
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    let _ := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0⟩
    SimplyConnectedSpace.ofContractible _
  have hfa_nz : (0 : ℂ) ∉ (fun z ↦ f z - a) '' ball 0 1 :=
    fun ⟨z, hz, hz0⟩ ↦ ha_mem ⟨z, hz, sub_eq_zero.mp hz0⟩
  obtain ⟨h, hh_diff, hh_sq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball
    (hf.sub_const a) hfa_nz two_ne_zero
  set c : ℂ := h 0
  have hc_norm : ‖c‖ = Real.sqrt d := by
    have hsq : ‖c‖ ^ 2 = d := by
      rw [← norm_pow, show c ^ 2 = -a by simpa [c, hf0] using hh_sq h0, norm_neg, ha_norm]
    rw [← hsq, Real.sqrt_sq (norm_nonneg c)]
  have hh_inj : InjOn h (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ hfinj hz₁ hz₂
    (sub_left_inj.mp ((hh_sq hz₁).symm.trans ((congrArg (· ^ 2) heq).trans (hh_sq hz₂))))
  have hh_disj : ∀ z ∈ ball (0 : ℂ) 1, -h z ∉ h '' ball 0 1 := by
    rintro z hz ⟨w, hw, hweq⟩
    have hzw : w = z := hfinj hw hz <| sub_left_inj.mp <|
      ((hh_sq hw).symm.trans ((congrArg (· ^ 2) hweq).trans ((neg_sq _).trans (hh_sq hz))))
    rw [hzw] at hweq
    have hz0 : h z = 0 := by linear_combination hweq / 2
    have hsq : h z ^ 2 = f z - a := hh_sq hz
    exact hfa_nz ⟨z, hz, by change f z - a = 0; rw [← hsq, hz0, zero_pow two_ne_zero]⟩
  have hderiv_rel : deriv f 0 = 2 * c * deriv h 0 := by
    have hev : (fun z ↦ h z ^ 2) =ᶠ[𝓝 0] (fun z ↦ f z - a) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun z hz ↦ hh_sq hz
    have hdh0 := (hh_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h1 : HasDerivAt (fun z ↦ h z ^ 2) (2 * c * deriv h 0) 0 :=
      ((hdh0.mul hdh0).congr_of_eventuallyEq (.of_forall fun z ↦ sq (h z))).congr_deriv
        (by dsimp [c]; ring)
    rw [← ((hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const a).deriv,
      ← hev.deriv_eq, h1.deriv]
  have hdh_ge : Real.sqrt d / 2 ≤ ‖deriv h 0‖ := by
    have h1 : d ≤ ‖deriv f 0‖ := by
      simpa [d] using conformalBoundaryDist_le_norm_deriv_disk hf hfinj
    rw [hderiv_rel, norm_mul, norm_mul, norm_ofNat, hc_norm] at h1
    rw [div_le_iff₀ zero_lt_two]
    nlinarith [Real.sqrt_pos.mpr hd_pos, Real.mul_self_sqrt hd_pos.le]
  have hhc_ge : ∀ z ∈ ball (0 : ℂ) 1, Real.sqrt d / 8 ≤ ‖h z + c‖ := fun z hz ↦ by
    have hk := one_fourth_norm_deriv_le_conformalBoundaryDist_disk hh_diff hh_inj
    have hdist : conformalBoundaryDist h (ball 0 1) 0 ≤ ‖h z + c‖ := by
      rw [conformalBoundaryDist_def]
      exact (infDist_le_dist_of_mem (hh_disj z hz)).trans_eq
        (by rw [dist_eq_norm, sub_neg_eq_add, add_comm])
    linarith
  set s : ℝ := Real.sqrt d / 8
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let g : ℂ → ℂ := fun z ↦ (h z + c) / (s : ℂ)
  have hg_ge_one : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ ‖g z‖ := fun z hz ↦ by
    dsimp [g]; rw [norm_div, norm_real, Real.norm_of_nonneg hs_pos.le, one_le_div hs_pos]
    exact hhc_ge z hz
  have hg_nz : (0 : ℂ) ∉ g '' ball 0 1 := fun ⟨z, hz, hz0⟩ ↦ by
    linarith [hg_ge_one z hz, norm_zero (E := ℂ) ▸ congrArg (‖·‖) hz0]
  obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    ((hh_diff.add_const c).div_const _) hg_nz
  have hL_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (L z).re := fun z hz ↦
    Real.exp_le_exp.mp (by
      rw [Real.exp_zero, ← norm_exp, show exp (L z) = g z from hL_exp hz]; exact hg_ge_one z hz)
  have hL0_re : (L 0).re = Real.log 16 := by
    have hg0_norm : ‖g 0‖ = 16 := by
      dsimp [g, s]
      rw [show h 0 + c = 2 * c by dsimp [c]; ring, norm_div, norm_mul, norm_ofNat, hc_norm,
        norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [(Real.sqrt_pos.mpr hd_pos).ne']; ring
    rw [← show Real.exp (L 0).re = 16 by
      rw [← norm_exp, show exp (L 0) = g 0 from hL_exp h0, hg0_norm], Real.log_exp]
  refine ⟨hd_pos, L, hL_diff, hL_nn, hL0_re, fun z hz ↦ ?_⟩
  have hhc_eq : ‖h z + c‖ = s * Real.exp (L z).re := by
    have h1 : ‖g z‖ = Real.exp (L z).re := by
      rw [← norm_exp, show exp (L z) = g z from hL_exp hz]
    dsimp [g] at h1
    rwa [norm_div, norm_real, Real.norm_of_nonneg hs_pos.le, div_eq_iff hs_pos.ne', mul_comm] at h1
  have hh_le : ‖h z‖ ≤ 2 * Real.sqrt d * Real.exp (L z).re := by
    have htri : ‖h z‖ ≤ ‖h z + c‖ + ‖c‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (h z + c) c
    rw [hc_norm, hhc_eq] at htri; dsimp [s] at htri
    nlinarith [Real.sqrt_nonneg d, Real.one_le_exp (hL_nn z hz)]
  calc ‖f z‖ = ‖h z ^ 2 + a‖ := by congr 1; linear_combination -(hh_sq hz)
    _ ≤ ‖h z‖ ^ 2 + d := (norm_add_le _ _).trans_eq (by rw [norm_pow, ha_norm])
    _ ≤ (2 * Real.sqrt d * Real.exp (L z).re) ^ 2 + d := by gcongr
    _ = 4 * d * Real.exp (2 * (L z).re) + d := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, ← Real.exp_nat_mul]; push_cast; ring
    _ ≤ 5 * d * Real.exp (2 * (L z).re) := by
        nlinarith [Real.one_le_exp (mul_nonneg zero_le_two (hL_nn z hz))]

private lemma exists_good_angle_subset_of_univalent_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ioo (-π) π)
    (hA_pos : 0 < volume A) :
    let d := conformalBoundaryDist f (ball 0 1) 0
    let α := (volume A).toReal / (2 * π)
    0 < d ∧ 0 < α ∧ α ≤ 1 ∧
      ∃ E ⊆ A, MeasurableSet E ∧ ENNReal.ofReal (π * α) ≤ volume E ∧
        ∀ θ ∈ E, ∀ r ∈ Ico (0 : ℝ) 1,
          ‖f (ray r θ)‖ ≤ 5 * d * Real.exp (153600 / α) := by
  intro d α
  obtain ⟨hd_pos, L, hL_diff, hL_nn, hL0_re, hL_bound⟩ :=
    exists_log_bound_of_univalent_zero hf hfinj hf0
  have hA_le_2pi : volume A ≤ ENNReal.ofReal (2 * π) :=
    (measure_mono hA_sub).trans_eq (by rw [Real.volume_Ioo]; congr 1; ring)
  have hA_ne_top : volume A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA_le_2pi
  have hα_pos : 0 < α := div_pos (ENNReal.toReal_pos hA_pos.ne' hA_ne_top) (by positivity)
  have hα_le_one : α ≤ 1 :=
    (div_le_one (by positivity)).mpr (ENNReal.toReal_le_of_le_ofReal (by positivity) hA_le_2pi)
  have hA_eq : volume A = ENNReal.ofReal (2 * π * α) := by
    rw [show 2 * π * α = (volume A).toReal by dsimp [α]; field_simp [Real.pi_ne_zero],
      ENNReal.ofReal_toReal hA_ne_top]
  set lam : ℝ := 76800 / α
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let B : ℝ → Set ℝ := fun ρ ↦
    {θ ∈ A | ∃ r ∈ Ico (0 : ℝ) ρ, lam < (L (ray r θ)).re}
  have hB_le : ∀ ρ : ℝ, 1 / 2 < ρ → ρ < 1 →
      volume (B ρ) ≤ ENNReal.ofReal (π * α / 2) := fun ρ hρ hρ1 ↦ by
    obtain ⟨hL1, hmax⟩ := re_holomorphic_le_maximalFunction_disk hL_diff hL_nn hρ hρ1
    set fρ : ℝ → ℝ :=
      (Icc (-2 * π) (2 * π)).indicator (fun φ ↦ (L (circleMap 0 ρ φ)).re)
    have hsub : B ρ ⊆ {θ : ℝ | ENNReal.ofReal (lam / 600) <
        TauCeti.maximalFunction volume fρ θ} := fun θ ⟨hθA, r, hr, hlt⟩ ↦ by
      simp only [mem_ofPred_eq]
      have hlt' : ENNReal.ofReal lam < 600 * TauCeti.maximalFunction volume fρ θ :=
        ((ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam_pos hlt)).mpr hlt).trans_le
          (hmax θ (hA_sub hθA) r hr)
      rw [show ENNReal.ofReal (lam / 600) = ENNReal.ofReal lam / 600 by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 600), ENNReal.ofReal_ofNat]]
      exact ENNReal.div_lt_of_lt_mul (by rwa [mul_comm])
    have hweak := TauCeti.measure_lt_maximalFunction_le (volume : Measure ℝ) fρ
      (t := ENNReal.ofReal (lam / 600)) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [Module.finrank_self, pow_one, hL1, hL0_re] at hweak
    refine (measure_mono hsub).trans (hweak.trans ?_)
    have hlog16 : Real.log 16 ≤ 4 := by
      have h2 : Real.log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
    have hrew : (4 : ℝ≥0∞) * ENNReal.ofReal (4 * π * Real.log 16) /
        ENNReal.ofReal (lam / 600) = ENNReal.ofReal (9600 * π * Real.log 16 / lam) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by positivity : 0 < lam / 600)]
      congr 1; field_simp [hlam_pos.ne']; ring
    rw [hrew]; refine ENNReal.ofReal_le_ofReal ?_; dsimp [lam]
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 76800) zero_lt_two]
    nlinarith [mul_pos Real.pi_pos hα_pos]
  let ρseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have hB1_eq : B 1 = ⋃ n : ℕ, B (ρseq n) := by
    ext θ; simp only [B, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨hθA, r, hr, hlt⟩ ↦ ?_, fun ⟨n, hθA, r, hr, hlt⟩ ↦
      ⟨hθA, r, ⟨hr.1, hr.2.trans (by
        dsimp [ρseq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity])⟩, hlt⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - r))
    refine ⟨n, hθA, r, ⟨hr.1, ?_⟩, hlt⟩
    have hdiv : 1 / ((n : ℝ) + 3) < 1 - r :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ (sub_pos.mpr hr.2)).mp hn])
    dsimp [ρseq]; linarith
  have hB_mono : Monotone (fun n ↦ B (ρseq n)) := fun m n hmn θ ⟨hθA, r, hr, hlt⟩ ↦
    ⟨hθA, r, ⟨hr.1, hr.2.trans_le (by
      dsimp [ρseq]; linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 3)
        (by gcongr : (m : ℝ) + 3 ≤ (n : ℝ) + 3)])⟩, hlt⟩
  have hB1_le : volume (B 1) ≤ ENNReal.ofReal (π * α / 2) := by
    rw [hB1_eq, hB_mono.measure_iUnion]
    refine iSup_le fun n ↦ hB_le (ρseq n) ?_ ?_
    · dsimp [ρseq]; linarith [one_div_lt_one_div_of_lt zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) < (n : ℝ) + 3)]
    · dsimp [ρseq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
  have hB1_meas : MeasurableSet (B 1) := by
    have hopen : IsOpen {θ : ℝ | ∃ r ∈ Ico (0 : ℝ) 1, lam < (L (ray r θ)).re} := by
      rw [show {θ : ℝ | ∃ r ∈ Ico (0 : ℝ) 1, lam < (L (ray r θ)).re} =
        ⋃ r ∈ Ico (0 : ℝ) 1, {θ : ℝ | lam < (L (ray r θ)).re} by ext θ; simp]
      refine isOpen_biUnion fun r hr ↦ isOpen_lt continuous_const <| continuous_re.comp <|
        hL_diff.continuousOn.comp_continuous (by fun_prop) fun θ ↦ mem_ball_ray hr.1 hr.2 θ
    exact hA_meas.inter hopen.measurableSet
  refine ⟨hd_pos, hα_pos, hα_le_one, A \ B 1, sdiff_subset, hA_meas.diff hB1_meas, ?_, ?_⟩
  · have hadd : volume (A \ B 1) + volume (B 1) = volume A := by
      rw [← measure_union disjoint_sdiff_self_left hB1_meas,
        sdiff_union_of_subset (fun _ h ↦ h.1 : B 1 ⊆ A)]
    refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB1_le)).mp ?_
    rw [hadd, hA_eq]
    exact (add_le_add le_rfl hB1_le).trans (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos]))
  · intro θ hθ r hr
    have hL_le : (L (ray r θ)).re ≤ lam := by
      by_contra hgt; push Not at hgt; exact hθ.2 ⟨hθ.1, r, hr, hgt⟩
    refine (hL_bound _ (mem_ball_ray hr.1 hr.2 θ)).trans ?_
    rw [show (153600 / α : ℝ) = 2 * lam by dsimp [lam]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma exists_theta_outer_L2_le {f₁ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (ball 0 1)) (hf₁_inj : InjOn f₁ (ball 0 1))
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ioo (-π) π)
    {R α : ℝ} (hR_pos : 0 < R) (hα_pos : 0 < α)
    (hE_vol : ENNReal.ofReal (π * α) ≤ volume E)
    (hE_bound : ∀ θ ∈ E, ∀ r ∈ Ico (0 : ℝ) 1, ‖f₁ (ray r θ)‖ ≤ R) :
    ∃ θ ∈ E, ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv f₁ (ray r θ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 * R ^ 2 / α) := by
  let P_E : Set (ℝ × ℝ) := Ioo (1 / 2 : ℝ) 1 ×ˢ E
  let S_E : Set ℂ := Complex.polarCoord.symm '' P_E
  have hP_sub : P_E ⊆ Complex.polarCoord.target := fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦
    ⟨show (0 : ℝ) < r by linarith [hr.1], hE_sub hθ⟩
  have hS_meas : MeasurableSet S_E := by
    dsimp only [S_E]; rw [Complex.polarCoord.symm_image_eq_source_inter_preimage hP_sub]
    have hpc_meas : Measurable Complex.polarCoord := by
      rw [show (Complex.polarCoord : ℂ → ℝ × ℝ) = fun z ↦ (‖z‖, arg z) from
        funext Complex.polarCoord_apply]
      exact continuous_norm.measurable.prodMk measurable_arg
    exact Complex.polarCoord.open_source.measurableSet.inter
      (hpc_meas (measurableSet_Ioo.prod hE_meas))
  have hpolar_exp : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = ray p.1 p.2 := fun p ↦ by
    rw [Complex.polarCoord_symm_apply, ray, exp_mul_I, ofReal_cos, ofReal_sin]
  have hS_ball : S_E ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos (by linarith [hr.1])]
    exact hr.2
  have hf₁S_sub : f₁ '' S_E ⊆ closedBall (0 : ℂ) R := by
    rintro _ ⟨_, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, hpolar_exp]; exact hE_bound θ hθ r ⟨by linarith [hr.1], hr.2⟩
  have harea : ∫⁻ z in S_E, ‖deriv f₁ z‖ₑ ^ 2 ≤ ENNReal.ofReal (π * R ^ 2) := by
    rw [← TauCeti.volume_image_eq_lintegral_enorm_deriv_sq
      (fun z hz ↦ hf₁.differentiableAt (isOpen_ball.mem_nhds (hS_ball hz)))
      hS_meas.nullMeasurableSet (hf₁_inj.mono hS_ball)]
    exact (measure_mono hf₁S_sub).trans_eq (by
      rw [volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.ofReal_pow hR_pos.le, mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal])
  have hpolar_int :
      ∫⁻ p in P_E, ENNReal.ofReal p.1 * ‖deriv f₁ (Complex.polarCoord.symm p)‖ₑ ^ 2 =
        ∫⁻ z in S_E, ‖deriv f₁ z‖ₑ ^ 2 := by
    rw [← lintegral_indicator hS_meas, ← Complex.lintegral_comp_polarCoord_symm,
      ← lintegral_indicator (measurableSet_Ioo.prod hE_meas),
      ← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr fun p ↦ ?_
    change P_E.indicator _ p = polarCoord.target.indicator _ p
    by_cases hp : p ∈ P_E
    · have hpt : p ∈ polarCoord.target := hP_sub hp
      rw [indicator_of_mem hp, indicator_of_mem hpt,
        indicator_of_mem (⟨p, hp, rfl⟩ : Complex.polarCoord.symm p ∈ S_E), smul_eq_mul]
    · by_cases hpt : p ∈ polarCoord.target
      · have hps : Complex.polarCoord.symm p ∉ S_E := fun ⟨q, hq, hqeq⟩ ↦
          hp (Complex.polarCoord.symm.injOn (hP_sub hq) hpt hqeq ▸ hq)
        rw [indicator_of_notMem hp, indicator_of_mem hpt, indicator_of_notMem hps,
          smul_eq_mul, mul_zero]
      · rw [indicator_of_notMem hp, indicator_of_notMem hpt]
  have hprod_le :
      ∫⁻ θ in E, ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv f₁ (ray r θ)‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * π * R ^ 2) := by
    have hmeas_symm : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      rw [show (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
        fun p ↦ ray p.1 p.2 from funext hpolar_exp]; fun_prop
    have hmeas_int : Measurable
        (fun p : ℝ × ℝ ↦ ‖deriv f₁ (Complex.polarCoord.symm p)‖ₑ ^ 2) :=
      ((measurable_deriv f₁).comp hmeas_symm).eNorm.pow_const 2
    have hhalf : ENNReal.ofReal (1 / 2) *
        ∫⁻ p in P_E, ‖deriv f₁ (Complex.polarCoord.symm p)‖ₑ ^ 2 ≤
        ENNReal.ofReal (π * R ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (setLIntegral_mono' (measurableSet_Ioo.prod hE_meas) fun p hp ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hp.1.1.le) _).trans (hpolar_int.le.trans harea)
    have hprod_eq : ∫⁻ p in P_E, ‖deriv f₁ (Complex.polarCoord.symm p)‖ₑ ^ 2 =
        ∫⁻ θ in E, ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv f₁ (ray r θ)‖ₑ ^ 2 := by
      dsimp [P_E]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_symm _ hmeas_int.aemeasurable]; simp_rw [hpolar_exp]
    rw [← hprod_eq]
    have hmul := mul_le_mul_right hhalf (2 : ℝ≥0∞)
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 by
      rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul] at hmul
    exact hmul.trans_eq (by rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring)
  by_contra hcontra; push Not at hcontra
  have hge : ENNReal.ofReal (3 * π * R ^ 2) ≤
      ∫⁻ θ in E, ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv f₁ (ray r θ)‖ₑ ^ 2 :=
    calc ENNReal.ofReal (3 * π * R ^ 2)
        = ENNReal.ofReal (3 * R ^ 2 / α) * ENNReal.ofReal (π * α) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hα_pos.ne']
      _ ≤ ENNReal.ofReal (3 * R ^ 2 / α) * volume E := mul_le_mul_right hE_vol _
      _ = ∫⁻ _ in E, ENNReal.ofReal (3 * R ^ 2 / α) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' hE_meas fun θ hθ ↦ (hcontra θ hθ).le
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by nlinarith [mul_pos Real.pi_pos (sq_pos_of_pos hR_pos)])).not_ge (hge.trans hprod_le)

private lemma lintegral_inner_ray_le_disk {f₁ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (ball 0 1)) (hf₁_inj : InjOn f₁ (ball 0 1))
    (hf₁0 : f₁ 0 = 0) (θ : ℝ) :
    ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ‖deriv f₁ (ray r θ)‖ₑ ≤
      ENNReal.ofReal (24 * conformalBoundaryDist f₁ (ball 0 1) 0) := by
  set d : ℝ := conformalBoundaryDist f₁ (ball 0 1) 0
  have hd0 : deriv f₁ 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf₁ isOpen_ball hf₁_inj (mem_ball_self one_pos)
  have hsch := isSchlicht_div_deriv hf₁ hf₁_inj hf₁0
  have hpt : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      ‖deriv f₁ (ray r θ)‖ₑ ≤ ENNReal.ofReal (48 * d) := fun r hr ↦ by
    set z : ℂ := ray r θ
    have hz_norm : ‖z‖ = r := norm_ray hr.1.le θ
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; linarith [hr.2]
    have hkb := (norm_deriv_bounds_of_isSchlicht hsch hz_ball).2
    have hdz : deriv (fun w ↦ f₁ w / deriv f₁ 0) z = deriv f₁ z / deriv f₁ 0 :=
      ((hf₁.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt.div_const _).deriv
    rw [hdz, norm_div, hz_norm, div_le_iff₀ (norm_pos_iff.mpr hd0)] at hkb
    have hrat : (1 + r) / (1 - r) ^ 3 ≤ 12 := by
      have hpow : (1 / 8 : ℝ) ≤ (1 - r) ^ 3 := by nlinarith [sq_nonneg (1 - r - 1 / 2), hr.2]
      rw [div_le_iff₀ (by positivity)]; nlinarith [hr.2]
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hkb.trans (mul_le_mul_of_nonneg_right hrat (norm_nonneg _))
    linarith [one_fourth_norm_deriv_le_conformalBoundaryDist_disk hf₁ hf₁_inj]
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans_eq ?_
  have hd_pos : 0 < d := (mul_pos (by norm_num) (norm_pos_iff.mpr hd0)).trans_le
    (one_fourth_norm_deriv_le_conformalBoundaryDist_disk hf₁ hf₁_inj)
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma lintegral_outer_ray_le_of_sq_le {g : ℝ → ℂ} {R α : ℝ} (hR : 0 < R)
    (hα : 0 < α)
    (hL2 : ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖g r‖ₑ ^ 2 ≤ ENNReal.ofReal (3 * R ^ 2 / α)) :
    ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖g r‖ₑ ≤ ENNReal.ofReal (2 * R / Real.sqrt α) := by
  set t : ℝ := Real.sqrt (6 * R ^ 2 / α)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 6 * R ^ 2 / α := Real.sq_sqrt (by positivity)
  have hpt : ∀ r : ℝ, ‖g r‖ₑ ≤
      ‖g r‖ₑ ^ 2 * ENNReal.ofReal ((2 * t)⁻¹) + ENNReal.ofReal (t / 2) := fun r ↦ by
    set x : ℝ := ‖g r‖
    have hamgm : x ≤ x ^ 2 * (2 * t)⁻¹ + t / 2 := by
      have h1 : x ^ 2 * (2 * t)⁻¹ + t / 2 - x = (x - t) ^ 2 / (2 * t) := by
        field_simp [ht_pos.ne']; ring
      linarith [div_nonneg (sq_nonneg (x - t)) (by positivity : (0 : ℝ) ≤ 2 * t)]
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hamgm).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (sq_nonneg x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
  calc _ ≤ (∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖g r‖ₑ ^ 2) * ENNReal.ofReal ((2 * t)⁻¹) +
          ENNReal.ofReal (t / 2) * volume (Ioo (1 / 2 : ℝ) 1) :=
        (lintegral_mono hpt).trans_eq (by
          rw [lintegral_add_right _ measurable_const,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_const])
    _ ≤ ENNReal.ofReal (3 * R ^ 2 / α) * ENNReal.ofReal ((2 * t)⁻¹) +
          ENNReal.ofReal (t / 2) * ENNReal.ofReal (1 / 2) := by
        rw [Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; gcongr
    _ = ENNReal.ofReal (t / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [show 3 * R ^ 2 / α = t ^ 2 / 2 by rw [ht_sq]; ring]
        field_simp [ht_pos.ne']; ring
    _ ≤ ENNReal.ofReal (2 * R / Real.sqrt α) := by
        refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
        rw [div_pow, ht_sq, div_pow, mul_pow, Real.sq_sqrt hα.le,
          div_le_div_iff₀ (by positivity) hα]
        field_simp [hα.ne']; nlinarith [sq_nonneg R]

/-- **Disk length distortion theorem:** there exist absolute constants
`C₁ > 0` and `C₂ > 0` such that for every holomorphic injection `f : ℂ → ℂ` on
`Metric.ball (0 : ℂ) 1` and every measurable set `A ⊆ Set.Ioo (-Real.pi) Real.pi` of positive
Lebesgue measure, writing `α = (volume A).toReal / (2 * Real.pi)` and
`d = conformalBoundaryDist f (Metric.ball 0 1) 0`, there exists `θ ∈ A` whose radial image has
Euclidean length at most `C₁ * d * Real.exp (C₂ / α)`. -/
theorem exists_ray_lintegral_norm_deriv_le_disk :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) →
      InjOn f (Metric.ball 0 1) →
      ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Ioo (-Real.pi) Real.pi → 0 < volume A →
        ∃ θ ∈ A,
          ∫⁻ r in Ioo (0 : ℝ) 1,
              ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ₑ ≤
            ENNReal.ofReal (C₁ * conformalBoundaryDist f (Metric.ball 0 1) 0 *
              Real.exp (C₂ / ((volume A).toReal / (2 * Real.pi)))) := by
  refine ⟨34, by norm_num, 153601, by norm_num, fun f hf hfinj A hA_meas hA_sub hA_pos ↦ ?_⟩
  let f₁ : ℂ → ℂ := fun z ↦ f z - f 0
  have hf₁ : DifferentiableOn ℂ f₁ (ball 0 1) := hf.sub_const (f 0)
  have hf₁_inj : InjOn f₁ (ball 0 1) :=
    fun _ hz₁ _ hz₂ h ↦ hfinj hz₁ hz₂ (sub_left_inj.mp h)
  have hderiv_eq : ∀ z, deriv f₁ z = deriv f z := fun _ ↦ deriv_sub_const (f 0)
  have hd_eq : conformalBoundaryDist f₁ (ball 0 1) 0 = conformalBoundaryDist f (ball 0 1) 0 := by
    rw [conformalBoundaryDist_def, conformalBoundaryDist_def]
    have hcomp : (f₁ '' ball 0 1)ᶜ = (fun w ↦ w - f 0) '' (f '' ball 0 1)ᶜ := by
      ext w; simp only [mem_compl_iff, mem_image, f₁]
      exact ⟨fun hw ↦ ⟨w + f 0, fun ⟨z, hz, e⟩ ↦
          hw ⟨z, hz, by linear_combination e⟩, by ring⟩,
        fun ⟨_, hu, e⟩ ⟨z, hz, ze⟩ ↦ hu ⟨z, hz, by linear_combination ze - e⟩⟩
    rw [hcomp, show f₁ 0 = f 0 - f 0 from rfl]
    exact infDist_image (IsometryEquiv.subRight (f 0)).isometry
  obtain ⟨hd_pos, hα_pos, hα_le_one, E, hEA, hE_meas, hE_vol, hE_bound⟩ :=
    exists_good_angle_subset_of_univalent_zero hf₁ hf₁_inj (sub_self _) hA_meas hA_sub hA_pos
  set d : ℝ := conformalBoundaryDist f₁ (ball 0 1) 0
  set α : ℝ := (volume A).toReal / (2 * π)
  set R : ℝ := 5 * d * Real.exp (153600 / α)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨θ, hθE, hθ_L2⟩ := exists_theta_outer_L2_le hf₁ hf₁_inj hE_meas
    (hEA.trans hA_sub) hR_pos hα_pos hE_vol hE_bound
  refine ⟨θ, hEA hθE, ?_⟩; simp_rw [← hderiv_eq]
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2 : ℝ) 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [← Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num),
    lintegral_union measurableSet_Ico hdisj, ← setLIntegral_congr Ioo_ae_eq_Ico, ← hd_eq]
  have houter := lintegral_outer_ray_le_of_sq_le
    (g := fun r ↦ deriv f₁ (ray r θ)) hR_pos hα_pos hθ_L2
  refine (add_le_add (lintegral_inner_ray_le_disk hf₁ hf₁_inj (sub_self _) θ) houter).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv_sqrt : 1 / Real.sqrt α ≤ Real.exp (1 / α) :=
    (one_div_le_one_div_of_le hα_pos (by
      simpa [Real.sqrt_sq hα_pos.le] using Real.sqrt_le_sqrt (by nlinarith : α ^ 2 ≤ α))).trans
      (by linarith [Real.add_one_le_exp (1 / α)])
  have h2R : 2 * R / Real.sqrt α ≤ 10 * d * Real.exp (153601 / α) := by
    rw [show 2 * R / Real.sqrt α = 10 * d * Real.exp (153600 / α) * (1 / Real.sqrt α) by
      dsimp [R]; ring]
    exact (mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 153601 / α)]

/-! ### 4. Upper half-plane length distortion -/

/-- **Upper half-plane length distortion theorem:** there exist absolute constants `C₁ > 0` and
`C₂ > 0` such that for every holomorphic injection `F : ℂ → ℂ` on `{z | 0 < z.im}`, every
`z₀ : ℂ` with `0 < z₀.im`, and every nondegenerate bounded interval `[a, b]` (`a < b`), there
exists a Cayley direction `θ ∈ Set.Ioo 0 (2 * Real.pi)` whose hyperbolic geodesic ray
`uhpGeodesicRay z₀ θ` lands in `((↑) : ℝ → ℂ) '' Set.Ioo a b`, stays in `{z | 0 < z.im}`
for `r ∈ [0, 1)`, and satisfies the length bound
`∫⁻ r in Ioo 0 1, ‖deriv (fun t : ℝ ↦ F (uhpGeodesicRay z₀ θ t)) r‖ₑ ≤
  ENNReal.ofReal (C₁ * conformalBoundaryDist F {z | 0 < z.im} z₀ *
    Real.exp (C₂ / PaperLib.Analysis.Complex.harmonicMeasureUHP (Icc a b) z₀))`. -/
theorem exists_uhpGeodesicRay_length_le :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
      InjOn F {z : ℂ | 0 < z.im} →
      ∀ (z₀ : ℂ), 0 < z₀.im → ∀ (a b : ℝ), a < b →
        ∃ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
          uhpGeodesicRay z₀ θ 1 ∈ ((↑) : ℝ → ℂ) '' Ioo a b ∧
          (∀ r ∈ Ico (0 : ℝ) 1, 0 < (uhpGeodesicRay z₀ θ r).im) ∧
          ∫⁻ r in Ioo (0 : ℝ) 1,
              ‖deriv (fun t : ℝ ↦ F (uhpGeodesicRay z₀ θ t)) r‖ₑ ≤
            ENNReal.ofReal (C₁ * conformalBoundaryDist F {z : ℂ | 0 < z.im} z₀ *
              Real.exp (C₂ / harmonicMeasureUHP (Icc a b) z₀)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hdisk⟩ := exists_ray_lintegral_norm_deriv_le_disk
  refine ⟨C₁, hC₁, C₂, hC₂, fun F hF hFinj z₀ hz₀ a b hab ↦ ?_⟩
  obtain ⟨hΘd, hΘinj, -, hΘimg⟩ := diskPullback_properties hF hFinj hz₀
  let g : ℂ → ℂ := fun ξ ↦ diskPullback F z₀ (-ξ)
  have hneg_maps : MapsTo (fun ξ : ℂ ↦ -ξ) (ball 0 1) (ball 0 1) :=
    fun _ hξ ↦ by simpa [mem_ball_zero_iff] using hξ
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    hΘd.comp differentiable_neg.differentiableOn hneg_maps
  have hg_img : g '' ball 0 1 = F '' {z : ℂ | 0 < z.im} := by
    rw [← hΘimg]; ext w; simp only [mem_image, g]
    exact ⟨fun ⟨ξ, hξ, h⟩ ↦ ⟨-ξ, hneg_maps hξ, h⟩,
      fun ⟨ξ, hξ, h⟩ ↦ ⟨-ξ, hneg_maps hξ, by simpa using h⟩⟩
  have hd_eq : conformalBoundaryDist g (ball 0 1) 0 =
      conformalBoundaryDist F {z : ℂ | 0 < z.im} z₀ := by
    rw [conformalBoundaryDist_def, conformalBoundaryDist_def, hg_img]; simp [g]
  set φ₁ : ℝ := 2 * Real.arctan ((a - z₀.re) / z₀.im)
  set φ₂ : ℝ := 2 * Real.arctan ((b - z₀.re) / z₀.im)
  have hφ_lt : φ₁ < φ₂ := mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hz₀)) zero_lt_two
  have hA_sub : Ioo φ₁ φ₂ ⊆ Ioo (-π) π := fun φ hφ ↦
    ⟨by linarith [hφ.1, Real.neg_pi_div_two_lt_arctan ((a - z₀.re) / z₀.im)],
     by linarith [hφ.2, Real.arctan_lt_pi_div_two ((b - z₀.re) / z₀.im)]⟩
  have hα_eq : (volume (Ioo φ₁ φ₂)).toReal / (2 * π) =
      harmonicMeasureUHP (Icc a b) z₀ := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hφ_lt.le),
      harmonicMeasureUHP_Icc_eq_arctan hz₀ hab.le]
    dsimp [φ₁, φ₂]; field_simp [Real.pi_ne_zero]
  obtain ⟨φ, hφ, hlen⟩ := hdisk g hg_diff (hΘinj.comp neg_injective.injOn hneg_maps)
    (Ioo φ₁ φ₂) measurableSet_Ioo hA_sub
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hφ_lt))
  set θ : ℝ := φ + π
  obtain ⟨hθ_Ioo, hθ_end⟩ :=
    uhpGeodesicRay_one_mem_of_arctan (a := a) (b := b) (θ := θ) hz₀
      (by linarith [hφ.1]) (by linarith [hφ.2])
  refine ⟨θ, hθ_Ioo, hθ_end, fun r hr ↦ im_uhpGeodesicRay_pos hz₀ θ hr, ?_⟩
  have hfun_eq : (fun t : ℝ ↦ F (uhpGeodesicRay z₀ θ t)) = fun t : ℝ ↦ g (ray t φ) := by
    funext t; dsimp only [g]; rw [uhpGeodesicRay_def, diskPullback_def]; congr 3
    rw [show (θ : ℂ) * I = (φ : ℂ) * I + π * I by dsimp [θ]; push_cast; ring,
      exp_add, exp_pi_mul_I]; ring
  have hderiv_norm : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖deriv (fun t : ℝ ↦ F (uhpGeodesicRay z₀ θ t)) r‖ₑ =
        ‖deriv g (ray r φ)‖ₑ := fun r hr ↦ by
    rw [hfun_eq]; set u : ℂ := exp ((φ : ℂ) * I)
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * u) u r :=
      (((hasDerivAt_id r).ofReal_comp).mul_const u).congr_deriv (one_mul u)
    have h2 : HasDerivAt (g ∘ fun t : ℝ ↦ (t : ℂ) * u) (u • deriv g ((r : ℂ) * u)) r :=
      (hg_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_ray hr.1.le hr.2 φ))).hasDerivAt.scomp r h1
    change ‖deriv (g ∘ fun t : ℝ ↦ (t : ℂ) * u) r‖ₑ = _
    rw [h2.deriv, eNorm_smul, show ‖u‖ₑ = 1 by
      rw [← ofReal_norm, norm_exp_ofReal_mul_I, ENNReal.ofReal_one], one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hderiv_norm, ← hd_eq, ← hα_eq]; exact hlen

end Complex
end
