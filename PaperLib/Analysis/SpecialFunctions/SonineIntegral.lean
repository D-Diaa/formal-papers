/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.BesselIntegral

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Sonine's First Finite Bessel Integral and Planar Disk Fourier Integrals

This module establishes planar circular exponential and cosine integrals in terms of
`Real.besselJ 0`, Euler Beta radial power substitutions on `[0, 1]`, Sonine's first finite Bessel
integral for all orders `a > -1`, rescaled planar disk polar Fourier–Bessel integrals, and special
cases including the origin value, the half-integer `sin z / z` evaluation, and endpoint
non-integrability at `a = -1`.

## Main declarations

* `Complex.integral_two_pi_cexp_cos_add_sin`, `Real.integral_two_pi_cos_add_sin`: planar circle
  trigonometric exponential and cosine integrals over `[0, 2π]`.
* `Real.intervalIntegrable_pow_mul_one_sub_sq_rpow_iff`,
  `Real.intervalIntegrable_pow_mul_one_sub_sq_rpow`,
  `Real.integral_pow_mul_one_sub_sq_rpow`: sharp interval integrability criterion and Euler Beta
  evaluation of `∫ x in 0..1, x ^ (2 * m + 1) * (1 - x ^ 2) ^ a` for `a > -1`.
* `Real.intervalIntegrable_besselJ_zero_mul_one_sub_sq_rpow`,
  `Real.sonine_integral_besselJ_zero_radial`, `Real.sonine_integral_besselJ_zero`,
  `Real.integral_besselJ_zero_mul_self`: integrability and Sonine's first finite Bessel integral
  `∫ x in 0..1, J_0(z * x) * x * (1 - x ^ 2) ^ a` in global radial form and positive-argument
  form, together with the `a = 0` specialization `∫ x in 0..1, J_0(z * x) * x = z⁻¹ J_1(z)`.
* `Complex.integral_disk_polar_cexp`, `Complex.integral_disk_polar_cexp_of_ne`,
  `Complex.integral_disk_polar_cexp_zero`: rescaled planar disk polar Fourier–Bessel integrals on
  `[0, r] × [0, 2π]` at arbitrary, nonzero, and zero frequencies.
* `Real.sonine_integral_besselJ_zero_at_zero`,
  `Real.sonine_integral_besselJ_zero_neg_one_half`,
  `Real.not_intervalIntegrable_pow_mul_one_sub_sq_neg_one`: origin evaluation `(2 * (a + 1))⁻¹`,
  half-integer closed form `sin z / z` at `a = -1 / 2`, and non-integrability sharpness at `a = -1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Real Topology Interval

/-! ### Planar circle trigonometric exponential and cosine integrals -/

private lemma exists_cos_sin_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ phi : ℝ, Real.cos phi = x ∧ Real.sin phi = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    nlinarith
  refine ⟨Complex.arg z, ?_, ?_⟩
  · simpa [z, hz] using Complex.norm_mul_cos_arg z
  · simpa [z, hz] using Complex.norm_mul_sin_arg z

namespace Complex

/-- **Planar circle trigonometric exponential integral**: for all `u, v : ℝ`,
`∫ θ in 0..2π, exp (i (u cos θ + v sin θ)) dθ = 2π J_0(√(u^2 + v^2))`. -/
theorem integral_two_pi_cexp_cos_add_sin (u v : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (u * Real.cos θ + v * Real.sin θ)) =
      2 * π * (Real.besselJ 0 (Real.sqrt (u ^ 2 + v ^ 2)) : ℂ) := by
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩
    have h0 : (∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * ((0 : ℝ) * Real.cos θ + (0 : ℝ) * Real.sin θ))) =
        ∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * Real.cos (θ - 0)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp
    rw [h0, Real.integral_exp_I_mul_cos_sub 0 0]
    simp
  · have hpos_sq : 0 < u ^ 2 + v ^ 2 := by
      rcases not_and_or.mp huv with hu | hv
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)
    set R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hpos_sq
    have hunit : (u / R) ^ 2 + (v / R) ^ 2 = 1 := by
      have hsq : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hpos_sq.le
      field_simp [hR.ne']
      exact hsq.symm
    obtain ⟨phi, hcos, hsin⟩ := exists_cos_sin_eq hunit
    have hcongr : (∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (u * Real.cos θ + v * Real.sin θ))) =
        ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (R : ℂ) * Real.cos (θ - phi)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have htrig : u * Real.cos θ + v * Real.sin θ = R * Real.cos (θ - phi) := by
        rw [Real.cos_sub, hcos, hsin]
        field_simp [hR.ne']
      have htrig_c : (u : ℂ) * Real.cos θ + (v : ℂ) * Real.sin θ =
          (R : ℂ) * Real.cos (θ - phi) := by
        exact_mod_cast htrig
      rw [htrig_c, mul_assoc]
    exact hcongr.trans (Real.integral_exp_I_mul_cos_sub R phi)

end Complex

namespace Real

/-- **Planar circle trigonometric cosine integral**: for all `u, v : ℝ`,
`∫ θ in 0..2π, cos (u cos θ + v sin θ) dθ = 2π J_0(√(u^2 + v^2))`. -/
theorem integral_two_pi_cos_add_sin (u v : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos (u * Real.cos θ + v * Real.sin θ) =
      2 * π * Real.besselJ 0 (Real.sqrt (u ^ 2 + v ^ 2)) := by
  have hc := congrArg Complex.re (Complex.integral_two_pi_cexp_cos_add_sin u v)
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (u * Real.cos θ + v * Real.sin θ)))
      volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (Complex.I * (u * Real.cos θ + v * Real.sin θ))).intervalIntegrable 0 (2 * π)
  rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hint] at hc
  have hre : (∫ θ in (0 : ℝ)..(2 * π),
      RCLike.re (Complex.exp (Complex.I * (u * Real.cos θ + v * Real.sin θ)))) =
      ∫ θ in (0 : ℝ)..(2 * π), Real.cos (u * Real.cos θ + v * Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have harg : Complex.I * ((u : ℂ) * Real.cos θ + (v : ℂ) * Real.sin θ) =
        ((u * Real.cos θ + v * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [RCLike.re_to_complex, harg, Complex.exp_ofReal_mul_I_re]
  rw [hre] at hc
  simpa using hc

/-! ### Euler Beta radial power substitution on `[0, 1]` -/

/-- Sharp interval integrability criterion for `x ^ (2 * m + 1) * (1 - x ^ 2) ^ a` on `[0, 1]`:
integrable if and only if `-1 < a`. -/
theorem intervalIntegrable_pow_mul_one_sub_sq_rpow_iff (m : ℕ) (a : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * m + 1) * (1 - x ^ 2) ^ a) volume 0 1 ↔ -1 < a := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let f' : ℝ → ℝ := fun x ↦ 2 * x
  let g₁ : ℝ → ℝ := fun u ↦ u ^ m * (1 - u) ^ a
  let g₂ : ℝ → ℝ := fun u ↦ u ^ ((m : ℝ) + 1 - 1) * (1 - u) ^ (a + 1 - 1)
  have hf : ContinuousOn f (uIcc (0 : ℝ) 1) := (continuous_pow 2).continuousOn
  have hff' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt f (f' x) x := fun x _ ↦ by
    simpa [f, f'] using hasDerivAt_pow 2 x
  have hf' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ f' x := fun x hx ↦ by
    rw [min_eq_left zero_le_one] at hx
    dsimp only [f']
    linarith [hx.1]
  have h_eq1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * m + 1) * (1 - x ^ 2) ^ a) volume 0 1 ↔
      IntervalIntegrable (fun x : ℝ ↦ (g₁ ∘ f) x * f' x) volume 0 1 := by
    have hmul : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * m + 1) * (1 - x ^ 2) ^ a) volume 0 1 ↔
        IntervalIntegrable (fun x : ℝ ↦ 2 * (x ^ (2 * m + 1) * (1 - x ^ 2) ^ a)) volume 0 1 := by
      refine ⟨fun h ↦ h.const_mul 2, fun h ↦ ?_⟩
      have h2 := h.const_mul (2⁻¹ : ℝ)
      have heq : (fun x : ℝ ↦ (2⁻¹ : ℝ) * (2 * (x ^ (2 * m + 1) * (1 - x ^ 2) ^ a))) =
          fun x : ℝ ↦ x ^ (2 * m + 1) * (1 - x ^ 2) ^ a := by
        ext x
        ring
      rwa [heq] at h2
    rw [hmul, intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
      intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only [Function.comp_apply, f, f', g₁]
    rw [← pow_mul, pow_succ]
    ring
  have h_eq2 : IntervalIntegrable g₁ volume (f 0) (f 1) ↔ IntervalIntegrable g₂ volume 0 1 := by
    rw [show f 0 = 0 by simp [f], show f 1 = 1 by simp [f],
      intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
      intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only [g₁, g₂]
    rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, show a + 1 - 1 = a by ring,
      Real.rpow_natCast]
  rw [h_eq1, intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf hff' hf', h_eq2,
    intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · rintro ⟨_, ha⟩
    linarith
  · intro ha
    exact ⟨hm, by linarith⟩

/-- Interval integrability of `x ^ (2 * m + 1) * (1 - x ^ 2) ^ a` on `[0, 1]` for `a > -1`. -/
theorem intervalIntegrable_pow_mul_one_sub_sq_rpow (m : ℕ) {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * m + 1) * (1 - x ^ 2) ^ a) volume 0 1 :=
  (intervalIntegrable_pow_mul_one_sub_sq_rpow_iff m a).mpr ha

/-- **Euler Beta radial power evaluation** on `[0, 1]`: for `m : ℕ` and `a > -1`,
`∫ x in 0..1, x ^ (2 * m + 1) * (1 - x ^ 2) ^ a dx = m! Γ(a + 1) / (2 Γ(m + a + 2))`. -/
theorem integral_pow_mul_one_sub_sq_rpow (m : ℕ) {a : ℝ} (ha : -1 < a) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * m + 1) * (1 - x ^ 2) ^ a =
      (m.factorial : ℝ) * Real.Gamma (a + 1) / (2 * Real.Gamma (m + a + 2)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let f' : ℝ → ℝ := fun x ↦ 2 * x
  let g : ℝ → ℝ := fun u ↦ u ^ ((m : ℝ) + 1 - 1) * (1 - u) ^ (a + 1 - 1)
  have hf : ContinuousOn f (uIcc (0 : ℝ) 1) := (continuous_pow 2).continuousOn
  have hff' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt f (f' x) x := fun x _ ↦ by
    simpa [f, f'] using hasDerivAt_pow 2 x
  have hf' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ f' x := fun x hx ↦ by
    rw [min_eq_left zero_le_one] at hx
    dsimp only [f']
    linarith [hx.1]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hf hff' hf' (g := g)
  rw [show f 0 = 0 by simp [f], show f 1 = 1 by simp [f],
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by linarith : 0 < a + 1)] at hsub
  have hcongr : (∫ x in (0 : ℝ)..1, (g ∘ f) x * f' x) =
      2 * ∫ x in (0 : ℝ)..1, x ^ (2 * m + 1) * (1 - x ^ 2) ^ a := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
    dsimp only [Function.comp_apply, f, f', g]
    rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, show a + 1 - 1 = a by ring,
      Real.rpow_natCast, ← pow_mul, pow_succ]
    ring
  rw [hcongr, ProbabilityTheory.beta,
    show (m : ℝ) + 1 = ((m : ℕ) : ℝ) + 1 by rfl, Real.Gamma_nat_eq_factorial,
    show ((m : ℕ) : ℝ) + 1 + (a + 1) = (m : ℝ) + a + 2 by ring] at hsub
  linarith [show (m.factorial : ℝ) * Real.Gamma (a + 1) / Real.Gamma (m + a + 2) =
    2 * ((m.factorial : ℝ) * Real.Gamma (a + 1) / (2 * Real.Gamma (m + a + 2))) by ring]

/-! ### Sonine's first finite Bessel integral -/

/-- Interval integrability of `J_0(z * x) * x * (1 - x ^ 2) ^ a` on `[0, 1]` for `a > -1`. -/
theorem intervalIntegrable_besselJ_zero_mul_one_sub_sq_rpow (z : ℝ) {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun x : ℝ ↦ Real.besselJ 0 (z * x) * x * (1 - x ^ 2) ^ a) volume 0 1 := by
  have hpow : IntervalIntegrable (fun x : ℝ ↦ x * (1 - x ^ 2) ^ a) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_one_sub_sq_rpow 0 ha
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.besselJ ((0 : ℕ) : ℝ) (z * x)) (uIcc (0 : ℝ) 1) :=
    ((continuous_besselJ_natCast 0).comp (continuous_const.mul continuous_id)).continuousOn
  rw [Nat.cast_zero] at hcont
  simpa [mul_assoc] using hpow.continuousOn_mul hcont

/-- **Sonine's first finite Bessel integral (global radial form)**: for all `z : ℝ` and `a > -1`,
`∫ x in 0..1, J_0(z * x) * x * (1 - x ^ 2) ^ a dx = 2^a Γ(a + 1) g_{a + 1}(z)`. -/
theorem sonine_integral_besselJ_zero_radial (z : ℝ) {a : ℝ} (ha : -1 < a) :
    ∫ x in (0 : ℝ)..1, Real.besselJ 0 (z * x) * x * (1 - x ^ 2) ^ a =
      2 ^ a * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) z := by
  let c : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2
  let F : ℕ → ℝ → ℝ := fun m x ↦ c m * (x ^ (2 * m + 1) * (1 - x ^ 2) ^ a)
  let bound : ℕ → ℝ → ℝ := fun m x ↦
    ((z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2) * (x * (1 - x ^ 2) ^ a)
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro m
    rw [uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_pow_mul_one_sub_sq_rpow m ha).const_mul (c m)).aestronglyMeasurable
  have h_bound : ∀ m : ℕ, ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ‖F m x‖ ≤ bound m x := by
    intro m
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2
    have h1x : 0 ≤ (1 - x ^ 2) ^ a := Real.rpow_nonneg (by nlinarith) a
    have hz2 : 0 ≤ (z / 2) ^ (2 * m) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (z / 2)) m
    have hc_norm : ‖c m‖ = (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 := by
      dsimp only [c]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hz2, abs_of_nonneg (sq_nonneg (m.factorial : ℝ))]
    have hx_pow : ‖x ^ (2 * m + 1) * (1 - x ^ 2) ^ a‖ ≤ x * (1 - x ^ 2) ^ a := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0, abs_of_nonneg h1x,
        pow_succ, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hx0 h1x) (pow_le_one₀ hx0 hx1)
    dsimp only [F, bound]
    rw [norm_mul, hc_norm]
    exact mul_le_mul_of_nonneg_left hx_pow (div_nonneg hz2 (sq_nonneg _))
  have hsum_coeff : Summable fun m : ℕ ↦ (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m ↦ by rw [pow_mul]; positivity) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial ((z / 2) ^ 2))
    rw [pow_mul]
    have hm1 : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
    have hfac : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := le_self_pow₀ hm1 two_ne_zero
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) m)
      (Nat.cast_pos.mpr (Nat.factorial_pos m)) hfac
  have bound_summable : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → Summable fun m : ℕ ↦ bound m x :=
    Filter.Eventually.of_forall fun x _ ↦ hsum_coeff.mul_right (x * (1 - x ^ 2) ^ a)
  have bound_integrable : IntervalIntegrable (fun x : ℝ ↦ ∑' m : ℕ, bound m x) volume 0 1 := by
    have heq : (fun x : ℝ ↦ ∑' m : ℕ, bound m x) =
        fun x : ℝ ↦ (∑' m : ℕ, (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2) *
          (x ^ (2 * 0 + 1) * (1 - x ^ 2) ^ a) := by
      ext x
      dsimp only [bound]
      rw [tsum_mul_right, mul_zero, zero_add, pow_one]
    rw [heq]
    exact (intervalIntegrable_pow_mul_one_sub_sq_rpow 0 ha).const_mul _
  have h_lim : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      HasSum (fun m : ℕ ↦ F m x) (Real.besselJ 0 (z * x) * x * (1 - x ^ 2) ^ a) := by
    refine Filter.Eventually.of_forall fun x _ ↦ ?_
    have h0 := (Real.hasSum_besselJ_natCast 0 (z * x)).mul_right (x * (1 - x ^ 2) ^ a)
    rw [Nat.cast_zero, ← mul_assoc] at h0
    refine h0.congr_fun fun m ↦ ?_
    dsimp only [F, c]
    rw [add_zero, show z * x / 2 = (z / 2) * x by ring, mul_pow, pow_succ]
    ring_nf
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    bound_summable bound_integrable h_lim
  have hhg := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (a + 2)
    (-(z ^ 2) / 4)).mul_left (2 ^ a * Real.Gamma (a + 1) * (2 : ℝ) ^ (-(a + 1)))
  have hrhs : 2 ^ a * Real.Gamma (a + 1) * (2 : ℝ) ^ (-(a + 1)) *
      (Complex.regularizedHGFun 0 {((a + 2 : ℝ) : ℂ)} ((-(z ^ 2) / 4 : ℝ) : ℂ)).re =
      2 ^ a * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) z := by
    rw [Real.besselJRadial_def, Real.besselJOrderReduced_def]
    have hsub : ((a + 2 : ℝ) : ℂ) = ((a + 1 : ℝ) : ℂ) + 1 := by
      push_cast
      ring
    have harg : ((-(z ^ 2) / 4 : ℝ) : ℂ) = -((z ^ 2 : ℝ) : ℂ) / 4 := by
      push_cast
      ring
    rw [hsub, harg]
    ring
  rw [hrhs] at hhg
  refine hdom.unique (hhg.congr_fun fun m ↦ ?_)
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_sq_rpow m ha]
  dsimp only [c]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2pow : (2 : ℝ) ^ a * (2 : ℝ) ^ (-(a + 1)) = 2⁻¹ := by
    rw [← Real.rpow_add zero_lt_two, show a + -(a + 1) = -1 by ring, Real.rpow_neg_one]
  have hpow_z : (-1 : ℝ) ^ m * (z / 2) ^ (2 * m) = (-(z ^ 2) / 4) ^ m := by
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  rw [show (m : ℝ) + a + 2 = a + 2 + m by ring]
  calc (-1 : ℝ) ^ m * (z / 2) ^ (2 * m) / (m.factorial : ℝ) ^ 2 *
        ((m.factorial : ℝ) * Real.Gamma (a + 1) / (2 * Real.Gamma (a + 2 + m)))
      = 2⁻¹ * (((-1 : ℝ) ^ m * (z / 2) ^ (2 * m)) * Real.Gamma (a + 1) /
          ((m.factorial : ℝ) * Real.Gamma (a + 2 + m))) := by
        field_simp [hfac]
    _ = (2 ^ a * (2 : ℝ) ^ (-(a + 1))) *
          ((-(z ^ 2) / 4) ^ m * Real.Gamma (a + 1) /
            ((m.factorial : ℝ) * Real.Gamma (a + 2 + m))) := by
        rw [h2pow, hpow_z]
    _ = 2 ^ a * Real.Gamma (a + 1) * (2 : ℝ) ^ (-(a + 1)) *
          ((-(z ^ 2) / 4) ^ m / ((m.factorial : ℝ) * Real.Gamma (a + 2 + m))) := by
        ring

/-- **Sonine's first finite Bessel integral (positive argument)**: for `z > 0` and `a > -1`,
`∫ x in 0..1, J_0(z * x) * x * (1 - x ^ 2) ^ a dx = 2^a Γ(a + 1) z^(-(a + 1)) J_{a + 1}(z)`. -/
theorem sonine_integral_besselJ_zero {z a : ℝ} (hz : 0 < z) (ha : -1 < a) :
    ∫ x in (0 : ℝ)..1, Real.besselJ 0 (z * x) * x * (1 - x ^ 2) ^ a =
      2 ^ a * Real.Gamma (a + 1) * z ^ (-(a + 1)) * Real.besselJ (a + 1) z := by
  rw [sonine_integral_besselJ_zero_radial z ha,
    Real.besselJRadial_eq_rpow_neg_mul_besselJ (a + 1) hz]
  ring

/-- **Order-zero Bessel radial primitive**: for every `z > 0`,
`∫ x in 0..1, J_0(z * x) * x dx = z⁻¹ J_1(z)`. -/
theorem integral_besselJ_zero_mul_self {z : ℝ} (hz : 0 < z) :
    ∫ x in (0 : ℝ)..1, Real.besselJ 0 (z * x) * x = z⁻¹ * Real.besselJ 1 z := by
  have h := sonine_integral_besselJ_zero hz (by norm_num : (-1 : ℝ) < 0)
  simpa [Real.rpow_neg_one] using h

end Real

/-! ### Rescaled planar disk polar Fourier–Bessel integrals -/

namespace Complex

/-- **Rescaled planar disk polar Fourier–Bessel integral (global radial form)**: for `r > 0`,
`a > -1`, and `u, v : ℝ`,
`∫ ρ in 0..r, (∫ θ in 0..2π, exp (i ρ (u cos θ + v sin θ)) dθ) *`
`((a + 1) / (π r^{2a + 2}) ρ (r^2 - ρ^2)^a) dρ =`
`(a + 1) 2^{a + 1} Γ(a + 1) g_{a + 1}(√(u^2 + v^2) r)`. -/
theorem integral_disk_polar_cexp {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : -1 < a) (u v : ℝ) :
    ∫ ρ in (0 : ℝ)..r,
        (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * (ρ * (u * Real.cos θ + v * Real.sin θ)))) *
        ((a + 1) / (π * r ^ (2 * a + 2)) * ρ * (r ^ 2 - ρ ^ 2) ^ a : ℝ) =
      (((a + 1) * 2 ^ (a + 1) * Real.Gamma (a + 1) *
        Real.besselJRadial (a + 1) (Real.sqrt (u ^ 2 + v ^ 2) * r) : ℝ) : ℂ) := by
  set R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  have hcongr : (∫ ρ in (0 : ℝ)..r,
      (∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (ρ * (u * Real.cos θ + v * Real.sin θ)))) *
      ((a + 1) / (π * r ^ (2 * a + 2)) * ρ * (r ^ 2 - ρ ^ 2) ^ a : ℝ)) =
      ∫ ρ in (0 : ℝ)..r,
        (((2 * (a + 1) / r ^ (2 * a + 2)) *
          (Real.besselJ 0 (R * ρ) * ρ * (r ^ 2 - ρ ^ 2) ^ a) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [uIcc_of_le hr.le] at hρ
    have hinner : (∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (ρ * (u * Real.cos θ + v * Real.sin θ)))) =
        2 * π * (Real.besselJ 0 (R * ρ) : ℂ) := by
      have h1 : (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * (ρ * (u * Real.cos θ + v * Real.sin θ)))) =
          ∫ θ in (0 : ℝ)..(2 * π),
            Complex.exp (Complex.I * (((ρ * u : ℝ) : ℂ) * Real.cos θ +
              ((ρ * v : ℝ) : ℂ) * Real.sin θ)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        congr 2
        push_cast
        ring
      rw [h1, Complex.integral_two_pi_cexp_cos_add_sin (ρ * u) (ρ * v)]
      have hsqrt : Real.sqrt ((ρ * u) ^ 2 + (ρ * v) ^ 2) = R * ρ := by
        rw [show (ρ * u) ^ 2 + (ρ * v) ^ 2 = ρ ^ 2 * (u ^ 2 + v ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.1, mul_comm]
      rw [hsqrt]
    rw [hinner]
    have hrpow : r ^ (2 * a + 2) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * a + 2)).ne'
    have hreal : 2 * π * Real.besselJ 0 (R * ρ) *
        ((a + 1) / (π * r ^ (2 * a + 2)) * ρ * (r ^ 2 - ρ ^ 2) ^ a) =
        (2 * (a + 1) / r ^ (2 * a + 2)) *
          (Real.besselJ 0 (R * ρ) * ρ * (r ^ 2 - ρ ^ 2) ^ a) := by
      field_simp [Real.pi_ne_zero, hrpow]
    have hc := congrArg Complex.ofReal hreal
    simpa using hc
  rw [hcongr, intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_const_mul]
  have hscale := (intervalIntegral.smul_integral_comp_mul_left
    (fun ρ : ℝ ↦ Real.besselJ 0 (R * ρ) * ρ * (r ^ 2 - ρ ^ 2) ^ a) r (a := 0) (b := 1)).symm
  rw [mul_zero, mul_one, smul_eq_mul] at hscale
  rw [hscale]
  have hunit : (∫ x in (0 : ℝ)..1,
      Real.besselJ 0 (R * (r * x)) * (r * x) * (r ^ 2 - (r * x) ^ 2) ^ a) =
      (r * r ^ (2 * a)) *
        ∫ x in (0 : ℝ)..1, Real.besselJ 0 ((R * r) * x) * x * (1 - x ^ 2) ^ a := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hr2 : (r ^ 2 - (r * x) ^ 2) ^ a = r ^ (2 * a) * (1 - x ^ 2) ^ a := by
      rw [show r ^ 2 - (r * x) ^ 2 = r ^ 2 * (1 - x ^ 2) by ring,
        Real.mul_rpow (sq_nonneg r) h1x, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      norm_num
    rw [hr2, mul_assoc R r x]
    ring
  rw [hunit, Real.sonine_integral_besselJ_zero_radial (R * r) ha]
  have hr_comb : r * (r * r ^ (2 * a)) = r ^ (2 * a + 2) := by
    have hr2 : r * r = r ^ (2 : ℝ) := by
      rw [← sq, ← Real.rpow_natCast r 2]
      norm_num
    rw [← mul_assoc, hr2, mul_comm, ← Real.rpow_add hr]
  have hrpow : r ^ (2 * a + 2) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * a + 2)).ne'
  have h2_comb : 2 * (2 : ℝ) ^ a = 2 ^ (a + 1) := by
    rw [mul_comm, ← Real.rpow_add_one two_ne_zero a]
  calc (2 * (a + 1) / r ^ (2 * a + 2)) *
        (r * (r * r ^ (2 * a) * (2 ^ a * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) (R * r))))
      = (2 * (a + 1) / r ^ (2 * a + 2)) * (r * (r * r ^ (2 * a))) *
          (2 ^ a * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) (R * r)) := by ring
    _ = 2 * (a + 1) * (2 ^ a * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) (R * r)) := by
        rw [hr_comb, div_mul_cancel₀ _ hrpow]
    _ = (a + 1) * (2 * (2 : ℝ) ^ a) * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) (R * r) := by
        ring
    _ = (a + 1) * 2 ^ (a + 1) * Real.Gamma (a + 1) * Real.besselJRadial (a + 1) (R * r) := by
        rw [h2_comb]

/-- **Rescaled planar disk polar Fourier–Bessel integral (nonzero frequency)**: for `r > 0`,
`a > -1`, and `u^2 + v^2 ≠ 0`,
`∫ ρ in 0..r, (∫ θ in 0..2π, exp (i ρ (u cos θ + v sin θ)) dθ) *`
`((a + 1) / (π r^{2a + 2}) ρ (r^2 - ρ^2)^a) dρ =`
`(a + 1) 2^{a + 1} Γ(a + 1) (√(u^2 + v^2) r)^{-(a + 1)} J_{a + 1}(√(u^2 + v^2) r)`. -/
theorem integral_disk_polar_cexp_of_ne {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : -1 < a)
    {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    ∫ ρ in (0 : ℝ)..r,
        (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * (ρ * (u * Real.cos θ + v * Real.sin θ)))) *
        ((a + 1) / (π * r ^ (2 * a + 2)) * ρ * (r ^ 2 - ρ ^ 2) ^ a : ℝ) =
      (((a + 1) * 2 ^ (a + 1) * Real.Gamma (a + 1) *
        (Real.sqrt (u ^ 2 + v ^ 2) * r) ^ (-(a + 1)) *
        Real.besselJ (a + 1) (Real.sqrt (u ^ 2 + v ^ 2) * r) : ℝ) : ℂ) := by
  have hpos : 0 < Real.sqrt (u ^ 2 + v ^ 2) * r :=
    mul_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) huv.symm)) hr
  rw [integral_disk_polar_cexp hr ha u v,
    Real.besselJRadial_eq_rpow_neg_mul_besselJ (a + 1) hpos]
  congr 1
  ring

/-- **Rescaled planar disk polar Fourier–Bessel integral (zero frequency normalization)**: for
`r > 0` and `a > -1`, the normalized disk integral at `(u, v) = (0, 0)` equals `1`. -/
theorem integral_disk_polar_cexp_zero {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : -1 < a) :
    ∫ ρ in (0 : ℝ)..r,
        (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * (ρ * (0 * Real.cos θ + 0 * Real.sin θ)))) *
        ((a + 1) / (π * r ^ (2 * a + 2)) * ρ * (r ^ 2 - ρ ^ 2) ^ a : ℝ) = 1 := by
  have h0 := integral_disk_polar_cexp hr ha 0 0
  simp only [Complex.ofReal_zero] at h0
  rw [h0]
  have harg : Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * r = 0 := by norm_num
  rw [harg, Real.besselJRadial_zero]
  have ha1 : 0 < a + 1 := by linarith
  have hG : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
  have h2 : (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (-(a + 1)) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have hreal : (a + 1) * 2 ^ (a + 1) * Real.Gamma (a + 1) *
      ((2 : ℝ) ^ (-(a + 1)) * (Real.Gamma (a + 1 + 1))⁻¹) = 1 := by
    rw [Real.Gamma_add_one ha1.ne']
    calc (a + 1) * 2 ^ (a + 1) * Real.Gamma (a + 1) *
          ((2 : ℝ) ^ (-(a + 1)) * ((a + 1) * Real.Gamma (a + 1))⁻¹)
        = ((2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (-(a + 1))) *
            (((a + 1) * Real.Gamma (a + 1)) * ((a + 1) * Real.Gamma (a + 1))⁻¹) := by ring
      _ = 1 := by rw [h2, mul_inv_cancel₀ (mul_ne_zero ha1.ne' hG), mul_one]
  exact_mod_cast hreal

end Complex

/-! ### Special values and endpoint non-integrability -/

namespace Real

/-- Value of Sonine's first finite Bessel integral at `z = 0`: for every `a > -1`,
`∫ x in 0..1, J_0(0 * x) * x * (1 - x ^ 2) ^ a dx = (2 * (a + 1))⁻¹`. -/
theorem sonine_integral_besselJ_zero_at_zero {a : ℝ} (ha : -1 < a) :
    ∫ x in (0 : ℝ)..1, Real.besselJ 0 (0 * x) * x * (1 - x ^ 2) ^ a = (2 * (a + 1))⁻¹ := by
  rw [sonine_integral_besselJ_zero_radial 0 ha, Real.besselJRadial_zero]
  have ha1 : 0 < a + 1 := by linarith
  have hG : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
  have h2 : (2 : ℝ) ^ a * (2 : ℝ) ^ (-(a + 1)) = 2⁻¹ := by
    rw [← Real.rpow_add zero_lt_two, show a + -(a + 1) = -1 by ring, Real.rpow_neg_one]
  rw [Real.Gamma_add_one ha1.ne']
  calc 2 ^ a * Real.Gamma (a + 1) * ((2 : ℝ) ^ (-(a + 1)) * ((a + 1) * Real.Gamma (a + 1))⁻¹)
      = (2 ^ a * (2 : ℝ) ^ (-(a + 1))) *
          (Real.Gamma (a + 1) * ((a + 1) * Real.Gamma (a + 1))⁻¹) := by ring
    _ = 2⁻¹ * (Real.Gamma (a + 1) * (Real.Gamma (a + 1))⁻¹ * (a + 1)⁻¹) := by
        rw [h2, mul_inv]
        ring
    _ = (2 * (a + 1))⁻¹ := by
        rw [mul_inv_cancel₀ hG, one_mul, mul_inv, mul_comm]

/-- Half-integer specialization of Sonine's first finite Bessel integral: for `z > 0`,
`∫ x in 0..1, J_0(z * x) * x * (1 - x ^ 2) ^ (-1 / 2) dx = sin z / z`. -/
theorem sonine_integral_besselJ_zero_neg_one_half {z : ℝ} (hz : 0 < z) :
    ∫ x in (0 : ℝ)..1, Real.besselJ 0 (z * x) * x * (1 - x ^ 2) ^ (-1 / 2 : ℝ) =
      Real.sin z / z := by
  rw [sonine_integral_besselJ_zero hz (by norm_num : (-1 : ℝ) < -1 / 2),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.besselJ_one_half hz]
  have h2 : (2 : ℝ) ^ (-1 / 2 : ℝ) = (√2)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have hz_rpow : z ^ (-(1 / 2 : ℝ)) = (√z)⁻¹ := by
    rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
  have hsqrt : √(2 / (π * z)) = √2 / (√π * √z) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul pi_pos.le]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hsz : √z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  rw [h2, hz_rpow, hsqrt]
  calc (√2)⁻¹ * √π * (√z)⁻¹ * (√2 / (√π * √z) * Real.sin z)
      = ((√2)⁻¹ * √2) * (√π * (√π)⁻¹) * ((√z * √z)⁻¹ * Real.sin z) := by
        field_simp [hs2, hspi, hsz]
    _ = Real.sin z / z := by
        rw [inv_mul_cancel₀ hs2, mul_inv_cancel₀ hspi, Real.mul_self_sqrt hz.le, one_mul, one_mul,
          div_eq_inv_mul]

/-- At the critical exponent `a = -1`, the radial kernel `x * (1 - x ^ 2) ^ (-1)` fails to be
interval integrable on `[0, 1]`. -/
theorem not_intervalIntegrable_pow_mul_one_sub_sq_neg_one :
    ¬ IntervalIntegrable (fun x : ℝ ↦ x * (1 - x ^ 2) ^ (-1 : ℝ)) volume 0 1 := by
  have h := (intervalIntegrable_pow_mul_one_sub_sq_rpow_iff 0 (-1)).mp
  simpa using h

end Real

end
