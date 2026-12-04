/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeCompletion
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_2.ExpDecaySchwartz
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeLogDeriv
import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# Archimedean Weil–Barner Local Factors from Vertical Digamma Integrals

This module formalizes Section B.4.2.3 (Proposition B.4.2.1): the exact evaluation of the
archimedean vertical-line integrals against logarithmic derivatives of Deligne's real and complex
Gamma factors `Γ_ℝ` and `Γ_ℂ`, and of the complete archimedean Gamma factor `heckeGammaFactor ψ`.

## Main definitions and results

* `TauCeti.LFunctions.digamma_eq_euler_diff_integral`: Euler–Gauss difference integral
  `ψ(z) = -γ + ∫_{t > 0} (e^{-t} - e^{-z t}) / (1 - e^{-t}) dt` for `0 < z.re`.
* `TauCeti.LFunctions.weilBarnerRealTerm` / `weilBarnerComplexTerm`: general shifted archimedean
  Weil–Barner local factors for real and complex places (with arbitrary shift parameters `κ, ν`),
  together with the unramified/ramified real specializations `weilBarnerRealUnramifiedTerm`,
  `weilBarnerRealRamifiedTerm`, and the global archimedean sum `weilBarnerArchimedeanSum ψ φ`.
* `TauCeti.LFunctions.integral_mellin_symm_mul_digamma_eq`: general Fubini + Mellin inversion
  evaluation of `(2π)⁻¹ ∫_ℝ (Φ(a + it - 1/2) + Φ(1/2 - (a + it))) * ψ(c * (a + it) + w) dt`.
* `TauCeti.LFunctions.integral_mellin_symm_mul_logDeriv_Gammaℝ_shift_eq` and
  `TauCeti.LFunctions.integral_mellin_symm_mul_logDeriv_Gammaℂ_shift_eq` (**Proposition B.4.2.1**):
  exact Weil–Barner formulas for general shifted real and complex Gamma factors.
* `TauCeti.LFunctions.weilBarnerRealUnramifiedTerm_add_ramified_eq_complex`: Legendre duplication
  consistency check `W_{ℝ,0}(φ) + W_{ℝ,1}(φ) = W_ℂ(φ)`.
* `TauCeti.LFunctions.integral_mellin_symm_mul_logDeriv_heckeGammaFactor_eq`: evaluation of the
  full archimedean integral `(2π)⁻¹ ∫_ℝ (Φ(a + it - 1/2) + Φ(1/2 - (a + it))) *
  (γ_ψ'/γ_ψ)(a + it) dt = weilBarnerArchimedeanSum ψ φ`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate ContDiff NumberField Real

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Euler–Gauss integral for the complex digamma function and helper bounds -/

/-- Euler–Gauss difference integral for `Complex.digamma` on the right half-plane `0 < z.re`:
`ψ(z) = -γ + ∫_{t > 0} (e^{-t} - e^{-z t}) / (1 - e^{-t}) dt`. -/
theorem digamma_eq_euler_diff_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z =
      -(Real.eulerMascheroniConstant : ℂ) +
        ∫ t in Set.Ioi (0 : ℝ),
          (Complex.exp (-(t : ℂ)) - Complex.exp (-z * (t : ℂ))) /
            (1 - Complex.exp (-(t : ℂ))) := by
  have h := SelbergClass.digamma_sub_digamma_eq_integral_complex hz (by simp : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.digamma_one] at h
  have hrew : (∫ t in Set.Ioi (0 : ℝ),
      (Complex.exp (-(1 : ℂ) * (t : ℂ)) - Complex.exp (-z * (t : ℂ))) /
        (1 - Complex.exp (-(t : ℂ)))) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (-(t : ℂ)) - Complex.exp (-z * (t : ℂ))) /
          (1 - Complex.exp (-(t : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [hrew] at h
  linear_combination h

/-- Rescaled Euler–Gauss difference integral for `c > 0` and `0 < z.re`:
`c * ψ(z) = -c * γ + ∫_{x > 0} (e^{-x/c} - e^{-(z/c) x}) / (1 - e^{-x/c}) dx`. -/
private theorem mul_digamma_eq_euler_diff_integral {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    (c : ℂ) * Complex.digamma z =
      -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ)) +
        ∫ x in Set.Ioi (0 : ℝ),
          (Complex.exp (-(x / c : ℝ)) - Complex.exp (-(z / (c : ℂ)) * (x : ℂ))) /
            (1 - Complex.exp (-(x / c : ℝ))) := by
  rw [digamma_eq_euler_diff_integral hz, mul_add]
  congr 1
  · ring
  · have hscale :
        ∫ t in Set.Ioi (0 : ℝ),
          (Complex.exp (-(t : ℂ)) - Complex.exp (-z * (t : ℂ))) /
            (1 - Complex.exp (-(t : ℂ))) =
          c⁻¹ • ∫ x in Set.Ioi (0 : ℝ),
            (Complex.exp (-(x / c : ℝ)) - Complex.exp (-(z / (c : ℂ)) * (x : ℂ))) /
              (1 - Complex.exp (-(x / c : ℝ))) := by
      have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ ↦ u / c) c⁻¹ (Set.Ioi 0) x := fun x _ ↦ by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const c⁻¹).hasDerivWithinAt
      have himg : (fun u : ℝ ↦ u / c) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext y
        simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ div_pos hx hc,
          fun hy ↦ ⟨y * c, mul_pos hy hc, mul_div_cancel_right₀ y hc.ne'⟩⟩
      have hinj : Set.InjOn (fun u : ℝ ↦ u / c) (Set.Ioi 0) :=
        fun x₁ _ x₂ _ h ↦ (div_left_inj₀ hc.ne').mp h
      conv_lhs => rw [← himg]
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
          (fun t : ℝ ↦ (Complex.exp (-(t : ℂ)) - Complex.exp (-z * (t : ℂ))) /
            (1 - Complex.exp (-(t : ℂ))))]
      rw [Complex.real_smul, ← integral_const_mul ((c⁻¹ : ℝ) : ℂ)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.real_smul, abs_of_pos (inv_pos.mpr hc)]
      congr 1
      have h2 : -z * ((x / c : ℝ) : ℂ) = -(z / (c : ℂ)) * (x : ℂ) := by
        push_cast; ring
      rw [h2]
    rw [hscale, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]

/-- Complex mean-value bound for `e^{-z₂ t} - e^{-z₁ t}` when `t ≥ 0`. -/
private theorem norm_cexp_neg_sub_cexp_neg_le {z₁ z₂ : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))‖ ≤
      ‖z₁ - z₂‖ * t * Real.exp (-min z₁.re z₂.re * t) := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-((1 - (s : ℂ)) * z₂ + (s : ℂ) * z₁) * (t : ℂ))
  let g' : ℝ → ℂ := fun s ↦ -(z₁ - z₂) * (t : ℂ) * g s
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ ↦ by
    have hs : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hlin := ((((hasDerivAt_const s (1 : ℂ)).sub hs).mul_const z₂).add
      (hs.mul_const z₁)).neg.mul_const (t : ℂ)
    exact hlin.cexp.congr_deriv (by dsimp [g, g']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous g').intervalIntegrable _ _)
  have hnorm_sub : ‖Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))‖ = ‖g 1 - g 0‖ := by
    simp [g, norm_sub_rev]
  rw [hnorm_sub, ← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z₁ - z₂‖ * t * Real.exp (-min z₁.re z₂.re * t)) fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      dsimp [g', g]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
      have hre : (-((1 - (s : ℂ)) * z₂ + (s : ℂ) * z₁) * (t : ℂ)).re =
          -((1 - s) * z₂.re + s * z₁.re) * t := by simp
      rw [hre]
      have hmin : min z₁.re z₂.re ≤ (1 - s) * z₂.re + s * z₁.re := by
        nlinarith [min_le_left z₁.re z₂.re, min_le_right z₁.re z₂.re, hs.1, hs.2]
      gcongr

/-- Rescaled integrability of `x * e^{-α x} / (1 - e^{-x / c})` on `(0, ∞)` for `c > 0` and
`α > 0`. -/
private theorem integrableOn_mul_exp_div_one_sub_exp_div {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-α * x) / (1 - Real.exp (-(x / c)))) (Set.Ioi 0) := by
  have hbase := Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl (mul_pos hα hc)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u / c) c⁻¹ (Set.Ioi 0) x := fun x _ ↦ by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const c⁻¹).hasDerivWithinAt
  have himg : (fun u : ℝ ↦ u / c) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ div_pos hx hc,
      fun hy ↦ ⟨y * c, mul_pos hy hc, mul_div_cancel_right₀ y hc.ne'⟩⟩
  have hinj : Set.InjOn (fun u : ℝ ↦ u / c) (Set.Ioi 0) :=
    fun x₁ _ x₂ _ h ↦ (div_left_inj₀ hc.ne').mp h
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    at hbase
  have hmul : IntegrableOn (fun x : ℝ ↦ c ^ 2 *
      (|c⁻¹| • ((x / c) ^ 1 * Real.exp (-(α * c) * (x / c)) / (1 - Real.exp (-(x / c))))))
      (Set.Ioi 0) :=
    hbase.const_mul (c ^ 2)
  refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, pow_one,
    show -(α * c) * (x / c) = -α * x by field_simp [hc.ne']]
  field_simp [hc.ne']

/-- Euler–Mascheroni integral rescaled by `λ > 0`:
`∫_{x > 0} (e^{-λ x} / x - λ e^{-λ x} / (1 - e^{-λ x})) dx = -γ`. -/
private theorem integral_euler_kernel_scaled {lam : ℝ} (hlam : 0 < lam) :
    ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-lam * x) / x - lam * Real.exp (-lam * x) / (1 - Real.exp (-lam * x))) =
      -Real.eulerMascheroniConstant := by
  have hbase := Real.eulerMascheroniConstant_eq_integral
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ lam * u) lam (Set.Ioi 0) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).const_mul lam).hasDerivWithinAt
  have himg : (fun u : ℝ ↦ lam * u) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hlam hx,
      fun hy ↦ ⟨y / lam, div_pos hy hlam, mul_div_cancel₀ y hlam.ne'⟩⟩
  have hinj : Set.InjOn (fun u : ℝ ↦ lam * u) (Set.Ioi 0) :=
    fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ hlam.ne' h
  rw [← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun t : ℝ ↦ (1 / (1 - Real.exp (-t)) - 1 / t) * Real.exp (-t))] at hbase
  have hneg := congrArg Neg.neg hbase
  rw [← integral_neg] at hneg
  refine (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).trans hneg.symm
  rw [abs_of_pos hlam, smul_eq_mul, show -(lam * x) = -lam * x by ring]
  field_simp [hlam.ne', hx.ne']
  ring

/-- Integrability of the rescaled Euler kernel `e^{-λ x} / x - λ e^{-λ x} / (1 - e^{-λ x})` on
`(0, ∞)` for `λ > 0`. -/
private theorem integrableOn_euler_kernel_scaled {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (-lam * x) / x - lam * Real.exp (-lam * x) / (1 - Real.exp (-lam * x)))
      (Set.Ioi 0) := by
  have hbase := Real.integrableOn_euler_kernel_Ioi
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ lam * u) lam (Set.Ioi 0) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).const_mul lam).hasDerivWithinAt
  have himg : (fun u : ℝ ↦ lam * u) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hlam hx,
      fun hy ↦ ⟨y / lam, div_pos hy hlam, mul_div_cancel₀ y hlam.ne'⟩⟩
  have hinj : Set.InjOn (fun u : ℝ ↦ lam * u) (Set.Ioi 0) :=
    fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ hlam.ne' h
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    at hbase
  refine hbase.neg.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [Pi.neg_apply, abs_of_pos hlam, smul_eq_mul, show -(lam * x) = -lam * x by ring]
  field_simp [hlam.ne', hx.ne']
  ring

/-- Integrability of `(e^{-x} - e^{-2 x}) / x` on `(0, ∞)`. -/
private theorem integrableOn_frullani_exp_one_two :
    IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) - Real.exp (-(2 * x))) / x) (Set.Ioi 0) := by
  have hdom := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h0 : 0 ≤ (Real.exp (-x) - Real.exp (-(2 * x))) / x :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) hx.le
  rw [Real.norm_eq_abs, abs_of_nonneg h0, neg_one_mul]
  have hfact : Real.exp (-x) - Real.exp (-(2 * x)) = Real.exp (-x) * (1 - Real.exp (-x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hfact, mul_div_assoc]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  rw [div_le_one hx]
  linarith [Real.add_one_le_exp (-x)]

/-- Frullani evaluation `∫_{x > 0} (e^{-x} - e^{-2 x}) / x dx = log 2`. -/
private theorem integral_frullani_exp_one_two :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Real.exp (-(2 * x))) / x = Real.log 2 := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x)) := Real.continuous_exp.comp continuous_neg
  have hL : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹ • (Real.exp (-(1 * x)) - Real.exp (-(2 * x))))
      (Set.Ioi 0) :=
    integrableOn_frullani_exp_one_two.congr_fun
      (fun x _ ↦ by simp [div_eq_inv_mul]) measurableSet_Ioi
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ ↦ Real.exp (-x))
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    zero_lt_one (by norm_num : (0 : ℝ) < 2) hL Real.tendsto_exp_neg_atTop_nhds_zero hint
  have hsimp : Real.log (2 / 1) • (1 - 0 : ℝ) = Real.log 2 := by simp
  rw [hsimp] at h
  refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans h
  simp [div_eq_inv_mul]

/-! ### 2. General Fubini + Mellin inversion evaluation against `Complex.digamma` -/

/-- Helper: symmetric critical-line Mellin inversion against `e^{-s x}` for `x > 0`:
`(2π)⁻¹ ∫_ℝ (Φ(a + it - 1/2) + Φ(1/2 - (a + it))) * e^{-(a + it) x} dt =
e^{-x/2} (φ(e^x) + φ(e^{-x}))`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_cexp_neg {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) (x : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) =
      ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x))) := by
  set ψ : ℝ → ℂ := TauCeti.LFunctions.mellinHalfShift φ
  have hψ : IsExpDecaySchwartzOnIoi ψ := hφ.mellinHalfShift
  have h1 := hψ.integral_mellin_mul_cpow_neg a (Real.exp_pos x)
  have h2 := hψ.integral_mellin_one_sub_mul_cpow_neg a (Real.exp_pos x)
  have hcpow (s : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ (-s) = Complex.exp (-s * (x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]
  have hshift1 (s : ℂ) : mellin ψ s = mellin φ (s - 1 / 2) := mellin_mellinHalfShift φ s
  have hshift2 (s : ℂ) : mellin ψ (1 - s) = mellin φ (1 / 2 - s) := by
    rw [mellin_mellinHalfShift]; congr 1; ring
  have hint1 : Integrable (fun t : ℝ ↦
      mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) *
        Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) := by
    have hvi := hψ.verticalIntegrable_mellin a
    refine (hvi.norm.const_mul (Real.exp (-a * x))).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact ((hφ.differentiable_mellin.continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.mul
            continuous_const))).aestronglyMeasurable
    · rw [← hshift1, norm_mul, Complex.norm_exp,
        show (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)).re = -a * x by simp [Complex.mul_re]]
      exact le_of_eq (mul_comm _ _)
  have hint2 : Integrable (fun t : ℝ ↦
      mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I)) *
        Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) := by
    have hvi := hψ.verticalIntegrable_mellin (1 - a)
    have hvi_neg := hvi.comp_neg
    refine (hvi_neg.norm.const_mul (Real.exp (-a * x))).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact ((hφ.differentiable_mellin.continuous.comp
        (continuous_const.sub
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.mul
            continuous_const))).aestronglyMeasurable
    · have hs : 1 / 2 - ((a : ℂ) + (t : ℂ) * I) =
          ((1 - a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I - 1 / 2 := by push_cast; ring
      rw [hs, ← hshift1, norm_mul, Complex.norm_exp,
        show (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)).re = -a * x by simp [Complex.mul_re]]
      exact le_of_eq (mul_comm _ _)
  have hsum :
      (∫ t : ℝ,
        (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
          mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
          Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) =
      (∫ t : ℝ,
        mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) *
          Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) +
      (∫ t : ℝ,
        mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I)) *
          Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ add_mul _ _ _)
  rw [hsum, mul_add]
  have h1' : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) *
        Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) =
      ((Real.exp (-x / 2) : ℝ) : ℂ) * φ (Real.exp x) := by
    simpa only [hshift1, hcpow, ψ, mellinHalfShift_exp] using h1
  have h2' : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I)) *
        Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) =
      ((Real.exp (-x / 2) : ℝ) : ℂ) * φ (Real.exp (-x)) := by
    have hrhs : ((Real.exp x : ℝ) : ℂ)⁻¹ * ψ (Real.exp x)⁻¹ =
        ((Real.exp (-x / 2) : ℝ) : ℂ) * φ (Real.exp (-x)) := by
      rw [← Real.exp_neg, show ψ (Real.exp (-x)) =
        ((Real.exp (-(-x) / 2) : ℝ) : ℂ) * φ (Real.exp (-x)) from mellinHalfShift_exp φ (-x),
        ← mul_assoc, ← Complex.ofReal_inv, ← Real.exp_neg, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    simpa only [hshift2, hcpow, hrhs] using h2
  rw [h1', h2', mul_add]

/-- Specialization of `integral_mellin_symm_mul_cexp_neg` at `x = 0`:
`(2π)⁻¹ ∫_ℝ (Φ(a + it - 1/2) + Φ(1/2 - (a + it))) dt = 2 φ(1)`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_vertical {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I)))) =
      2 * φ 1 := by
  have h := hφ.integral_mellin_symm_mul_cexp_neg a 0
  simpa [two_mul] using h

/-- **General Fubini + Mellin inversion identity for `Complex.digamma`**:
for `φ` exponentially decaying Schwartz on `(0, ∞)`, `c > 0`, `a : ℝ`, and `w : ℂ` with
`0 < c * a + w.re`,
```
(2π)⁻¹ ∫_ℝ (Φ(a + it - 1/2) + Φ(1/2 - (a + it))) * (c * ψ(c * (a + it) + w)) dt
  = -2 * c * γ * φ(1)
    + ∫_{x > 0} (2 * φ(1) * e^{-x / c}
        - e^{-(w / c) * x} * e^{-x / 2} * (φ(e^x) + φ(e^{-x}))) / (1 - e^{-x / c}) dx.
```
Notice how the rescaled Euler–Gauss representation makes the double integral **jointly absolutely
integrable** on `ℝ × (0, ∞)` with no principal-value regularization required. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_digamma_eq {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) {c : ℝ} (hc : 0 < c) (a : ℝ) {w : ℂ}
    (hw : 0 < c * a + w.re) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            ((c : ℂ) * Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w))) =
      -(2 * (c : ℂ) * (Real.eulerMascheroniConstant : ℂ) * φ 1) +
        ∫ x in Set.Ioi (0 : ℝ),
          (2 * φ 1 * Complex.exp (-((x / c : ℝ) : ℂ)) -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) /
            (1 - Complex.exp (-((x / c : ℝ) : ℂ))) := by
  let Ψ : ℝ → ℂ := fun t ↦
    mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))
  let K : ℝ → ℝ → ℂ := fun t x ↦
    (Complex.exp (-((x / c : ℝ) : ℂ)) -
      Complex.exp (-(((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) / (c : ℂ)) * (x : ℂ))) /
      (1 - Complex.exp (-((x / c : ℝ) : ℂ)))
  have hΨ_cont : Continuous Ψ :=
    (hφ.differentiable_mellin.continuous.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const)).add
    (hφ.differentiable_mellin.continuous.comp
      (continuous_const.sub
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
  -- Uniform cubic vertical decay of `Ψ t`.
  have hΨ_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Ψ t‖ ≤ C / (1 + |t|) ^ 3 := by
    obtain ⟨C₁, hC₁0, hC₁⟩ := hφ.exists_strip_bound (a - 1 / 2) (a - 1 / 2) 3
    obtain ⟨C₂, hC₂0, hC₂⟩ := hφ.exists_strip_bound (1 / 2 - a) (1 / 2 - a) 3
    refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun t ↦ ?_⟩
    have hb1 := hC₁ ((a : ℂ) + (t : ℂ) * I - 1 / 2) (by simp) (by simp)
    have hb2 := hC₂ (1 / 2 - ((a : ℂ) + (t : ℂ) * I)) (by simp) (by simp)
    have him1 : ((a : ℂ) + (t : ℂ) * I - 1 / 2).im = t := by simp
    have him2 : (1 / 2 - ((a : ℂ) + (t : ℂ) * I)).im = -t := by simp
    rw [him1] at hb1
    rw [him2, abs_neg] at hb2
    calc ‖Ψ t‖
        ≤ ‖mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2)‖ +
            ‖mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))‖ := norm_add_le _ _
      _ ≤ C₁ / (1 + |t|) ^ 3 + C₂ / (1 + |t|) ^ 3 := add_le_add hb1 hb2
      _ = (C₁ + C₂) / (1 + |t|) ^ 3 := (add_div _ _ _).symm
  obtain ⟨CΨ, hCΨ0, hΨ_le⟩ := hΨ_bd
  -- Pointwise expansion of `c * digamma (c * (a + it) + w)`.
  have hre_pos (t : ℝ) : 0 < ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w).re := by
    simpa [Complex.mul_re] using hw
  have hdig (t : ℝ) :
      (c : ℂ) * Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) =
        -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ)) + ∫ x in Set.Ioi (0 : ℝ), K t x :=
    mul_digamma_eq_euler_diff_integral hc (hre_pos t)
  -- Joint integrability of `(t, x) ↦ Ψ t * K t x` on `ℝ × (0, ∞)`.
  set α : ℝ := min (a + w.re / c) c⁻¹
  have hα : 0 < α := lt_min (by
    have h1 : 0 < (c * a + w.re) / c := div_pos hw hc
    rwa [add_div, mul_div_cancel_left₀ a hc.ne'] at h1) (inv_pos.mpr hc)
  set A : ℝ := |a + w.re / c - c⁻¹| + |w.im / c| + 1
  have hA0 : 0 ≤ A := by positivity
  have hK_bd : ∀ t : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖K t x‖ ≤ (A + |t|) * (x * Real.exp (-α * x) / (1 - Real.exp (-(x / c)))) := by
    intro t x (hx : 0 < x)
    let z₁ : ℂ := ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) / (c : ℂ)
    let z₂ : ℂ := (c⁻¹ : ℝ)
    have hden_pos : 0 < 1 - Real.exp (-(x / c)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hx hc)))
    have hden_cast : 1 - Complex.exp (-((x / c : ℝ) : ℂ)) =
        ((1 - Real.exp (-(x / c)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
    have hnum_eq : Complex.exp (-((x / c : ℝ) : ℂ)) - Complex.exp (-z₁ * (x : ℂ)) =
        Complex.exp (-z₂ * (x : ℂ)) - Complex.exp (-z₁ * (x : ℂ)) := by
      congr 2
      dsimp [z₂]
      rw [Complex.ofReal_div, Complex.ofReal_inv]
      ring
    have hz₁_re : z₁.re = a + w.re / c := by
      dsimp [z₁]
      rw [add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne'),
        Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.div_ofReal_re]
    have hz₁_im : z₁.im = t + w.im / c := by
      dsimp [z₁]
      rw [add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne'),
        Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
        Complex.div_ofReal_im]
    have hz₂_re : z₂.re = c⁻¹ := by simp [z₂]
    have hz₂_im : z₂.im = 0 := by simp [z₂]
    have hnorm_diff : ‖z₁ - z₂‖ ≤ A + |t| := by
      calc ‖z₁ - z₂‖
          ≤ |(z₁ - z₂).re| + |(z₁ - z₂).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |a + w.re / c - c⁻¹| + |t + w.im / c| := by
            simp [Complex.sub_re, Complex.sub_im, hz₁_re, hz₁_im, hz₂_re, hz₂_im]
        _ ≤ |a + w.re / c - c⁻¹| + (|t| + |w.im / c|) :=
            add_le_add_right (abs_add_le t (w.im / c)) _
        _ ≤ A + |t| := by dsimp [A]; linarith
    have hmin_eq : min z₁.re z₂.re = α := by rw [hz₁_re, hz₂_re]
    dsimp [K]
    rw [norm_div, hden_cast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, hnum_eq,
      mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    calc ‖Complex.exp (-z₂ * (x : ℂ)) - Complex.exp (-z₁ * (x : ℂ))‖
        ≤ ‖z₁ - z₂‖ * x * Real.exp (-min z₁.re z₂.re * x) :=
          norm_cexp_neg_sub_cexp_neg_le hx.le
      _ = ‖z₁ - z₂‖ * (x * Real.exp (-α * x)) := by rw [hmin_eq]; ring
      _ ≤ (A + |t|) * (x * Real.exp (-α * x)) :=
          mul_le_mul_of_nonneg_right hnorm_diff (by positivity)
  have hint_t : Integrable (fun t : ℝ ↦ (CΨ / (1 + |t|) ^ 3) * (A + |t|)) := by
    have hbase : Integrable (fun t : ℝ ↦ (CΨ * (A + 1)) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (CΨ * (A + 1))
    refine hbase.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hnn : 0 ≤ (CΨ / (1 + |t|) ^ 3) * (A + |t|) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hAt : A + |t| ≤ (A + 1) * (1 + |t|) := by nlinarith [abs_nonneg t]
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have hpos1 : (0 : ℝ) < 1 + |t| := by positivity
    calc (CΨ / (1 + |t|) ^ 3) * (A + |t|)
        ≤ (CΨ / (1 + |t|) ^ 3) * ((A + 1) * (1 + |t|)) := by gcongr
      _ = (CΨ * (A + 1)) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hpos1.ne']
      _ ≤ (CΨ * (A + 1)) * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)
  have hint_x : Integrable (fun x : ℝ ↦ x * Real.exp (-α * x) / (1 - Real.exp (-(x / c))))
      (volume.restrict (Set.Ioi 0)) :=
    integrableOn_mul_exp_div_one_sub_exp_div hc hα
  have hprod_dom : Integrable
      (fun p : ℝ × ℝ ↦ ((CΨ / (1 + |p.1|) ^ 3) * (A + |p.1|)) *
        (p.2 * Real.exp (-α * p.2) / (1 - Real.exp (-(p.2 / c)))))
      (volume.prod (volume.restrict (Set.Ioi 0))) :=
    hint_t.mul_prod hint_x
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ Ψ p.1 * K p.1 p.2)
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Ψ p.1 * K p.1 p.2)
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦ Ψ p.1) :=
        hΨ_cont.measurable.comp measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) := by
        dsimp [K]; fun_prop
      exact (h1.mul h2).aestronglyMeasurable
    refine hprod_dom.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        p.2 ∈ Set.Ioi (0 : ℝ) := by
      have : volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) =
          (volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict, Measure.restrict_univ]
      rw [this]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
      exact hp.2
    filter_upwards [hae] with p hp
    rw [norm_mul]
    calc ‖Ψ p.1‖ * ‖K p.1 p.2‖
        ≤ (CΨ / (1 + |p.1|) ^ 3) *
            ((A + |p.1|) * (p.2 * Real.exp (-α * p.2) / (1 - Real.exp (-(p.2 / c))))) :=
          mul_le_mul (hΨ_le p.1) (hK_bd p.1 p.2 hp) (norm_nonneg _) (by positivity)
      _ = ((CΨ / (1 + |p.1|) ^ 3) * (A + |p.1|)) *
            (p.2 * Real.exp (-α * p.2) / (1 - Real.exp (-(p.2 / c)))) := by ring
  -- Split the integral over `t` into the constant `-c * γ` part and the Fubini part.
  have hΨ_int : Integrable Ψ := by
    have hbase := integrable_inv_one_add_sq.const_mul CΨ
    refine hbase.mono' hΨ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 3 := by
      have h1 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      have h2 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by
        have hge : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
        nlinarith [sq_nonneg (1 + |t|)]
      exact h1.trans h2
    exact (hΨ_le t).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hCΨ0)
  have hpart1_int :
      Integrable (fun t : ℝ ↦ Ψ t * -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ))) :=
    hΨ_int.mul_const _
  have hpart2_int : Integrable (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Ψ t * K t x) :=
    hprod_int.integral_prod_left
  have hsplit :
      (∫ t : ℝ, Ψ t * ((c : ℂ) * Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w))) =
        (∫ t : ℝ, Ψ t * -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ))) +
          ∫ t : ℝ, ∫ x in Set.Ioi (0 : ℝ), Ψ t * K t x := by
    rw [← integral_add hpart1_int hpart2_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hdig t, mul_add, integral_const_mul]
  -- Evaluate the first term by Mellin inversion at `x = 1`.
  have heval1 :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, Ψ t * -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ))) =
        -(2 * (c : ℂ) * (Real.eulerMascheroniConstant : ℂ) * φ 1) := by
    have hm1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Ψ t) = 2 * φ 1 :=
      hφ.integral_mellin_symm_vertical a
    rw [integral_mul_const]
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, Ψ t) *
            -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ)))
        = (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, Ψ t) *
            -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ)) := by ring
      _ = (2 * φ 1) * -((c : ℂ) * (Real.eulerMascheroniConstant : ℂ)) := by rw [hm1]
      _ = -(2 * (c : ℂ) * (Real.eulerMascheroniConstant : ℂ) * φ 1) := by ring
  -- Swap the order of integration in the second term via Fubini and evaluate the inner integral.
  have hswap :
      ∫ t : ℝ, ∫ x in Set.Ioi (0 : ℝ), Ψ t * K t x =
        ∫ x in Set.Ioi (0 : ℝ), ∫ t : ℝ, Ψ t * K t x :=
    integral_integral_swap hprod_int
  have hinner (x : ℝ) (_hx : x ∈ Set.Ioi (0 : ℝ)) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Ψ t * K t x) =
        (2 * φ 1 * Complex.exp (-((x / c : ℝ) : ℂ)) -
          Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
            ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) /
          (1 - Complex.exp (-((x / c : ℝ) : ℂ))) := by
    have hexp_split (t : ℝ) :
        Complex.exp (-(((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) / (c : ℂ)) * (x : ℂ)) =
          Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
            Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      field_simp [hc0]
      ring
    set d : ℂ := 1 - Complex.exp (-((x / c : ℝ) : ℂ))
    have hK_rew (t : ℝ) :
        Ψ t * K t x =
          d⁻¹ * (Complex.exp (-((x / c : ℝ) : ℂ)) * Ψ t -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              (Ψ t * Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)))) := by
      dsimp [K, d]
      rw [hexp_split t]
      ring
    have hint_t1 : Integrable (fun t : ℝ ↦ Complex.exp (-((x / c : ℝ) : ℂ)) * Ψ t) :=
      hΨ_int.const_mul _
    have hint_t2 : Integrable (fun t : ℝ ↦
        Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
          (Ψ t * Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)))) := by
      refine ((hΨ_int.norm.const_mul
          (‖Complex.exp (-(w / (c : ℂ)) * (x : ℂ))‖ * Real.exp (-a * x))).mono' ?_
          (Filter.Eventually.of_forall fun t ↦ ?_))
      · exact (continuous_const.mul (hΨ_cont.mul (Complex.continuous_exp.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.mul
            continuous_const)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
          show (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)).re = -a * x by simp [Complex.mul_re]]
        exact le_of_eq (by ring)
    have hint_eq :
        ∫ t : ℝ, Ψ t * K t x =
          d⁻¹ * (Complex.exp (-((x / c : ℝ) : ℂ)) * (∫ t : ℝ, Ψ t) -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              ∫ t : ℝ, Ψ t * Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hK_rew), integral_const_mul,
        integral_sub hint_t1 hint_t2, integral_const_mul, integral_const_mul]
    rw [hint_eq]
    have hm1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Ψ t) = 2 * φ 1 :=
      hφ.integral_mellin_symm_vertical a
    have hm2 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, Ψ t * Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))) =
        ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x))) :=
      hφ.integral_mellin_symm_mul_cexp_neg a x
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (d⁻¹ * (Complex.exp (-((x / c : ℝ) : ℂ)) * (∫ t : ℝ, Ψ t) -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              ∫ t : ℝ, Ψ t * Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ))))
        = d⁻¹ * (Complex.exp (-((x / c : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, Ψ t) -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t : ℝ, Ψ t * Complex.exp (-((a : ℂ) + (t : ℂ) * I) * (x : ℂ)))) := by ring
      _ = d⁻¹ * (Complex.exp (-((x / c : ℝ) : ℂ)) * (2 * φ 1) -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              (((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x))))) := by
          rw [hm1, hm2]
      _ = (2 * φ 1 * Complex.exp (-((x / c : ℝ) : ℂ)) -
            Complex.exp (-(w / (c : ℂ)) * (x : ℂ)) *
              ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) / d := by
          rw [div_eq_inv_mul]; ring
  rw [hsplit, mul_add, heval1, hswap, ← integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi hinner

/-! ### 3. Weil–Barner archimedean local factors (Proposition B.4.2.1) -/

/-- General shifted real archimedean Weil–Barner local factor for `Γ_ℝ(s + w)`:
```
W_ℝ(φ; w) = -φ(1) * log π
  + ∫_{x > 0} (φ(1) e^{-2x}/x - e^{-wx} e^{-x/2} (φ(e^x) + φ(e^{-x})) / (1 - e^{-2x})) dx.
```
Notice that as `x → 0⁺`, `φ(1) e^{-2x}/x` and `e^{-wx} e^{-x/2}(φ(e^x) + φ(e^{-x})) / (1 - e^{-2x})`
both have principal part `φ(1)/x`, so the integrand is genuinely Lebesgue-integrable on `(0, ∞)`. -/
def weilBarnerRealTerm (φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  -(φ 1 * (Real.log Real.pi : ℂ)) +
    ∫ x in Set.Ioi (0 : ℝ),
      (φ 1 * ((Real.exp (-(2 * x)) / x : ℝ) : ℂ) -
        Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
          (φ (Real.exp x) + φ (Real.exp (-x))) /
          (1 - Complex.exp (-((2 * x : ℝ) : ℂ))))

theorem weilBarnerRealTerm_def (φ : ℝ → ℂ) (w : ℂ) :
    weilBarnerRealTerm φ w =
      -(φ 1 * (Real.log Real.pi : ℂ)) +
        ∫ x in Set.Ioi (0 : ℝ),
          (φ 1 * ((Real.exp (-(2 * x)) / x : ℝ) : ℂ) -
            Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
              (φ (Real.exp x) + φ (Real.exp (-x))) /
              (1 - Complex.exp (-((2 * x : ℝ) : ℂ)))) :=
  rfl

/-- Unramified real archimedean Weil–Barner local factor (`Γ_ℝ(s)`, i.e. `w = 0`). -/
def weilBarnerRealUnramifiedTerm (φ : ℝ → ℂ) : ℂ :=
  weilBarnerRealTerm φ 0

theorem weilBarnerRealUnramifiedTerm_def (φ : ℝ → ℂ) :
    weilBarnerRealUnramifiedTerm φ = weilBarnerRealTerm φ 0 :=
  rfl

/-- Ramified real archimedean Weil–Barner local factor (`Γ_ℝ(s + 1)`, i.e. `w = 1`). -/
def weilBarnerRealRamifiedTerm (φ : ℝ → ℂ) : ℂ :=
  weilBarnerRealTerm φ 1

theorem weilBarnerRealRamifiedTerm_def (φ : ℝ → ℂ) :
    weilBarnerRealRamifiedTerm φ = weilBarnerRealTerm φ 1 :=
  rfl

/-- General shifted complex archimedean Weil–Barner local factor for `Γ_ℂ(s + w)`:
```
W_ℂ(φ; w) = -2 * φ(1) * log (2π)
  + ∫_{x > 0} (2 φ(1) e^{-x}/x - e^{-wx} e^{-x/2} (φ(e^x) + φ(e^{-x})) / (1 - e^{-x})) dx.
``` -/
def weilBarnerComplexTerm (φ : ℝ → ℂ) (w : ℂ) : ℂ :=
  -(2 * φ 1 * (Real.log (2 * Real.pi) : ℂ)) +
    ∫ x in Set.Ioi (0 : ℝ),
      (2 * φ 1 * ((Real.exp (-x) / x : ℝ) : ℂ) -
        Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
          (φ (Real.exp x) + φ (Real.exp (-x))) /
          (1 - Complex.exp (-(x : ℂ))))

theorem weilBarnerComplexTerm_def (φ : ℝ → ℂ) (w : ℂ) :
    weilBarnerComplexTerm φ w =
      -(2 * φ 1 * (Real.log (2 * Real.pi) : ℂ)) +
        ∫ x in Set.Ioi (0 : ℝ),
          (2 * φ 1 * ((Real.exp (-x) / x : ℝ) : ℂ) -
            Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
              (φ (Real.exp x) + φ (Real.exp (-x))) /
              (1 - Complex.exp (-(x : ℂ)))) :=
  rfl

/-- Total archimedean Weil–Barner contribution for a primitive ray class character `ψ`:
sum of `(r₁ - #S)` unramified real terms, `#S` ramified real terms, and `r₂` complex terms. -/
def weilBarnerArchimedeanSum (ψ : PrimitiveRayClassCharacter K) (φ : ℝ → ℂ) : ℂ :=
  ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) * weilBarnerRealUnramifiedTerm φ +
    ((ψ.conductor.infinitePart.card : ℕ) : ℂ) * weilBarnerRealRamifiedTerm φ +
    ((nrComplexPlaces K : ℕ) : ℂ) * weilBarnerComplexTerm φ 0

theorem weilBarnerArchimedeanSum_def (ψ : PrimitiveRayClassCharacter K) (φ : ℝ → ℂ) :
    weilBarnerArchimedeanSum ψ φ =
      ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) *
          weilBarnerRealUnramifiedTerm φ +
        ((ψ.conductor.infinitePart.card : ℕ) : ℂ) * weilBarnerRealRamifiedTerm φ +
        ((nrComplexPlaces K : ℕ) : ℂ) * weilBarnerComplexTerm φ 0 :=
  rfl

@[simp]
theorem weilBarnerRealTerm_zero (w : ℂ) : weilBarnerRealTerm 0 w = 0 := by
  simp [weilBarnerRealTerm]

@[simp]
theorem weilBarnerRealUnramifiedTerm_zero : weilBarnerRealUnramifiedTerm 0 = 0 := by
  simp [weilBarnerRealUnramifiedTerm]

@[simp]
theorem weilBarnerRealRamifiedTerm_zero : weilBarnerRealRamifiedTerm 0 = 0 := by
  simp [weilBarnerRealRamifiedTerm]

@[simp]
theorem weilBarnerComplexTerm_zero (w : ℂ) : weilBarnerComplexTerm 0 w = 0 := by
  simp [weilBarnerComplexTerm]

@[simp]
theorem weilBarnerArchimedeanSum_zero (ψ : PrimitiveRayClassCharacter K) :
    weilBarnerArchimedeanSum ψ 0 = 0 := by
  simp [weilBarnerArchimedeanSum]

@[simp]
theorem weilBarnerArchimedeanSum_inv (ψ : PrimitiveRayClassCharacter K) (φ : ℝ → ℂ) :
    weilBarnerArchimedeanSum ψ⁻¹ φ = weilBarnerArchimedeanSum ψ φ := by
  simp [weilBarnerArchimedeanSum, PrimitiveRayClassCharacter.conductor_inv]

/-- Helper: integrability of the difference term
`(2 φ(1) e^{-λ x} - e^{-w x} e^{-x/2} (φ(e^x) + φ(e^{-x}))) / (1 - e^{-λ x})` on `(0, ∞)`. -/
private theorem IsExpDecaySchwartzOnIoi.integrableOn_weilBarner_diff {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) {lam : ℝ} (hlam : 0 < lam) (w : ℂ) :
    IntegrableOn
      (fun x : ℝ ↦
        (2 * φ 1 * Complex.exp (-((lam * x : ℝ) : ℂ)) -
          Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x)))) /
          (1 - Complex.exp (-((lam * x : ℝ) : ℂ))))
      (Set.Ioi 0) := by
  let h : ℝ → ℂ := fun x ↦
    2 * φ 1 * Complex.exp (-((lam * x : ℝ) : ℂ)) -
      Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
        (φ (Real.exp x) + φ (Real.exp (-x)))
  -- Smoothness and exponential decay of `h` and `h'`, with `h 0 = 0`.
  have hh0 : h 0 = 0 := by
    dsimp [h]
    simp [two_mul]
  have hh_smooth : ContDiff ℝ ∞ h := by
    have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * φ 1 * Complex.exp (-((lam * x : ℝ) : ℂ))) :=
      contDiff_const.mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg))
    have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have h3 : ContDiff ℝ ∞ (fun x : ℝ ↦ ((Real.exp (-x / 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2))
    have h4 : ContDiff ℝ ∞ (fun x : ℝ ↦ φ (Real.exp x) + φ (Real.exp (-x))) :=
      hφ.1.add (hφ.1.comp contDiff_neg)
    exact h1.sub ((h2.mul h3).mul h4)
  -- On `(0, 1]`, `‖h x‖ ≤ M * x` by the mean-value theorem since `h 0 = 0`;
  -- on `(1, ∞)`, `‖h x‖ ≤ C * e^{-δ x}` with `δ = min lam 1 > 0`.
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hh_smooth.continuous_deriv (by simp)).continuousOn
  have hh_small : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖h x‖ ≤ max M 0 * x := fun x hx ↦ by
    have hdiff : DifferentiableOn ℝ h (Set.Icc 0 1) :=
      (hh_smooth.differentiable (by simp)).differentiableOn
    have hbd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖deriv h y‖ ≤ max M 0 :=
      fun y hy ↦ (hM y hy).trans (le_max_left M 0)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := h) (s := Set.Icc 0 1) (C := max M 0)
      (fun y _ ↦ (hh_smooth.differentiable (by simp) y))
      hbd (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ⟨hx.1.le, hx.2⟩
    rw [hh0, sub_zero, sub_zero, Real.norm_of_nonneg hx.1.le] at hmvt
    exact hmvt
  -- Exponential decay on `(1, ∞)`:
  set R : ℝ := |w.re| + 2
  obtain ⟨C₀, hC₀0, hC₀⟩ := hφ.exists_norm_iteratedDeriv_le R 0
  have hh_large : ∀ x : ℝ, 1 < x →
      ‖h x‖ ≤ 2 * ‖φ 1‖ * Real.exp (-lam * x) + 2 * C₀ * Real.exp (-x) := fun x hx ↦ by
    have hx0 : 0 ≤ x := by linarith
    have hφ1 : ‖φ (Real.exp x)‖ ≤ C₀ * Real.exp (-R * x) := by
      simpa [iteratedDeriv_zero, abs_of_nonneg hx0] using hC₀ x
    have hφ2 : ‖φ (Real.exp (-x))‖ ≤ C₀ * Real.exp (-R * x) := by
      simpa [iteratedDeriv_zero, abs_neg, abs_of_nonneg hx0] using hC₀ (-x)
    have hterm2 :
        ‖Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x)))‖ ≤ 2 * C₀ * Real.exp (-x) := by
      rw [norm_mul, norm_mul, Complex.norm_exp,
        show (-w * (x : ℂ)).re = -w.re * x by simp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hre : -w.re * x ≤ |w.re| * x := by
        have := neg_le_abs w.re; nlinarith
      have hexp_comb :
          Real.exp (-w.re * x) * Real.exp (-x / 2) * Real.exp (-R * x) ≤ Real.exp (-x) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        dsimp [R]; nlinarith
      calc Real.exp (-w.re * x) * Real.exp (-x / 2) * ‖φ (Real.exp x) + φ (Real.exp (-x))‖
          ≤ Real.exp (-w.re * x) * Real.exp (-x / 2) * (2 * C₀ * Real.exp (-R * x)) := by
            gcongr
            calc ‖φ (Real.exp x) + φ (Real.exp (-x))‖
                ≤ ‖φ (Real.exp x)‖ + ‖φ (Real.exp (-x))‖ := norm_add_le _ _
              _ ≤ C₀ * Real.exp (-R * x) + C₀ * Real.exp (-R * x) := add_le_add hφ1 hφ2
              _ = 2 * C₀ * Real.exp (-R * x) := by ring
        _ = 2 * C₀ * (Real.exp (-w.re * x) * Real.exp (-x / 2) * Real.exp (-R * x)) := by ring
        _ ≤ 2 * C₀ * Real.exp (-x) := by gcongr
    have hterm1 : ‖2 * φ 1 * Complex.exp (-((lam * x : ℝ) : ℂ))‖ =
        2 * ‖φ 1‖ * Real.exp (-lam * x) := by
      rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_exp,
        show (-((lam * x : ℝ) : ℂ)).re = -lam * x by simp]
    calc ‖h x‖
        ≤ ‖2 * φ 1 * Complex.exp (-((lam * x : ℝ) : ℂ))‖ +
            ‖Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
              (φ (Real.exp x) + φ (Real.exp (-x)))‖ := norm_sub_le _ _
      _ ≤ 2 * ‖φ 1‖ * Real.exp (-lam * x) + 2 * C₀ * Real.exp (-x) := by
          rw [hterm1]; exact add_le_add_right hterm2 _
  -- Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`.
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit_set, integrableOn_union]
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ h x / (1 - Complex.exp (-((lam * x : ℝ) : ℂ)))) :=
    (hh_smooth.continuous.measurable.div (by fun_prop)).aestronglyMeasurable
  constructor
  · -- Integrability on `(0, 1]`: `‖h x / (1 - e^{-λ x})‖ ≤ (max M 0) * e^{λ} / λ`.
    have hbound_c : IntegrableOn (fun _ : ℝ ↦ max M 0 * (Real.exp lam / lam)) (Set.Ioc 0 1) :=
      integrableOn_const (by simp)
    refine hbound_c.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hden_pos : 0 < 1 - Real.exp (-lam * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
    have hden_cast : 1 - Complex.exp (-((lam * x : ℝ) : ℂ)) =
        ((1 - Real.exp (-lam * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
        show ((-lam * x : ℝ) : ℂ) = -((lam * x : ℝ) : ℂ) by push_cast; ring]
    have hden_lb : lam * x * Real.exp (-lam) ≤ 1 - Real.exp (-lam * x) := by
      have h1 : lam * x * Real.exp (-lam * x) ≤ 1 - Real.exp (-lam * x) := by
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (lam * x))
          (Real.exp_pos (-lam * x)).le
        rw [← Real.exp_add, show lam * x + -lam * x = 0 by ring, Real.exp_zero, add_mul, one_mul]
          at h
        linarith
      have h2 : Real.exp (-lam) ≤ Real.exp (-lam * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2])
      exact (mul_le_mul_of_nonneg_left h2 (by nlinarith [hx.1])).trans h1
    rw [norm_div, hden_cast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    have hdiv_le : max M 0 * x / (1 - Real.exp (-lam * x)) ≤
        max M 0 * (Real.exp lam / lam) := by
      have hlhs : max M 0 * x / (1 - Real.exp (-lam * x)) ≤
          max M 0 * x / (lam * x * Real.exp (-lam)) :=
        div_le_div_of_nonneg_left (mul_nonneg (le_max_right M 0) hx.1.le)
          (mul_pos (mul_pos hlam hx.1) (Real.exp_pos _)) hden_lb
      refine hlhs.trans_eq ?_
      rw [Real.exp_neg]
      field_simp [hlam.ne', hx.1.ne']
    exact (div_le_div_of_nonneg_right (hh_small x hx) hden_pos.le).trans hdiv_le
  · -- Integrability on `(1, ∞)`: `1 - e^{-λ x} ≥ 1 - e^{-λ} > 0`.
    have hden1 : 0 < 1 - Real.exp (-lam) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
    have hdom1 : IntegrableOn
        (fun x : ℝ ↦ (2 * ‖φ 1‖ / (1 - Real.exp (-lam))) * Real.exp (-lam * x))
        (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 1).const_mul _
    have hdom2 : IntegrableOn (fun x : ℝ ↦ (2 * C₀ / (1 - Real.exp (-lam))) * Real.exp (-x))
        (Set.Ioi 1) := by
      have h : IntegrableOn (fun x : ℝ ↦ (2 * C₀ / (1 - Real.exp (-lam))) * Real.exp (-1 * x))
          (Set.Ioi 1) :=
        (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (1 : ℝ)).const_mul
          (2 * C₀ / (1 - Real.exp (-lam)))
      exact h.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
    refine (hdom1.add hdom2).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hden_pos : 0 < 1 - Real.exp (-lam * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hden_lb : 1 - Real.exp (-lam) ≤ 1 - Real.exp (-lam * x) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
    have hden_cast : 1 - Complex.exp (-((lam * x : ℝ) : ℂ)) =
        ((1 - Real.exp (-lam * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
        show ((-lam * x : ℝ) : ℂ) = -((lam * x : ℝ) : ℂ) by push_cast; ring]
    rw [norm_div, hden_cast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    calc ‖h x‖ / (1 - Real.exp (-lam * x))
        ≤ (2 * ‖φ 1‖ * Real.exp (-lam * x) + 2 * C₀ * Real.exp (-x)) / (1 - Real.exp (-lam)) := by
          exact (div_le_div_of_nonneg_right (hh_large x hx) hden_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) hden1 hden_lb)
      _ = (2 * ‖φ 1‖ / (1 - Real.exp (-lam))) * Real.exp (-lam * x) +
            (2 * C₀ / (1 - Real.exp (-lam))) * Real.exp (-x) := by ring

/-- Helper: integrability of `Ψ t * (c * Complex.digamma (c * (a + it) + w))` on `ℝ` for `c > 0`
and `0 < c * a + w.re`. -/
private theorem IsExpDecaySchwartzOnIoi.integrable_mellin_symm_mul_digamma {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) {c : ℝ} (hc : 0 < c) (a : ℝ) {w : ℂ}
    (hw : 0 < c * a + w.re) :
    Integrable (fun t : ℝ ↦
      (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
        mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
        ((c : ℂ) * Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w))) := by
  let Ψ : ℝ → ℂ := fun t ↦
    mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))
  have hΨ_cont : Continuous Ψ :=
    (hφ.differentiable_mellin.continuous.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const)).add
    (hφ.differentiable_mellin.continuous.comp
      (continuous_const.sub
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
  have hdig_cont : Continuous (fun t : ℝ ↦
      Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hz_re : 0 < ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w).re := by
      simpa [Complex.mul_re] using hw
    have hne : ∀ k : ℕ, ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) + (k : ℂ) ≠ 0 := fun k hk ↦ by
      have := congrArg Complex.re hk
      simp at this
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hdig_ca : ContinuousAt Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) := by
      rw [← funext Complex.polygamma_zero]
      exact (Complex.differentiableAt_polygamma 0 hne).continuousAt
    exact ContinuousAt.comp hdig_ca
      ((by fun_prop : Continuous fun u : ℝ ↦
        (c : ℂ) * ((a : ℂ) + (u : ℂ) * I) + w).continuousAt (x := t))
  set α : ℝ := min (a + w.re / c) c⁻¹
  have hα : 0 < α := lt_min (by
    have h1 : 0 < (c * a + w.re) / c := div_pos hw hc
    rwa [add_div, mul_div_cancel_left₀ a hc.ne'] at h1) (inv_pos.mpr hc)
  have hK_int := integrableOn_mul_exp_div_one_sub_exp_div hc hα
  set J : ℝ := ∫ x in Set.Ioi (0 : ℝ),
    x * Real.exp (-α * x) / (1 - Real.exp (-(x / c)))
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) ↦ by
    have : 0 < 1 - Real.exp (-(x / c)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hx hc)))
    positivity
  set A : ℝ := |a + w.re / c - c⁻¹| + |w.im / c| + 1
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C₁, hC₁0, hC₁⟩ := hφ.exists_strip_bound (a - 1 / 2) (a - 1 / 2) 3
  obtain ⟨C₂, hC₂0, hC₂⟩ := hφ.exists_strip_bound (1 / 2 - a) (1 / 2 - a) 3
  set B : ℝ := c * |Real.eulerMascheroniConstant| + (A + 1) * J
  have hB0 : 0 ≤ B := by positivity
  refine (integrable_inv_one_add_sq.const_mul ((C₁ + C₂) * B)).mono'
    (hΨ_cont.mul (continuous_const.mul hdig_cont)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hre_t : 0 < ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w).re := by
    simpa [Complex.mul_re] using hw
  have hΨ_le : ‖Ψ t‖ ≤ (C₁ + C₂) / (1 + |t|) ^ 3 := by
    have hb1 := hC₁ ((a : ℂ) + (t : ℂ) * I - 1 / 2) (by simp) (by simp)
    have hb2 := hC₂ (1 / 2 - ((a : ℂ) + (t : ℂ) * I)) (by simp) (by simp)
    have him1 : ((a : ℂ) + (t : ℂ) * I - 1 / 2).im = t := by simp
    have him2 : (1 / 2 - ((a : ℂ) + (t : ℂ) * I)).im = -t := by simp
    rw [him1] at hb1; rw [him2, abs_neg] at hb2
    calc ‖Ψ t‖ ≤ C₁ / (1 + |t|) ^ 3 + C₂ / (1 + |t|) ^ 3 :=
          (norm_add_le _ _).trans (add_le_add hb1 hb2)
      _ = (C₁ + C₂) / (1 + |t|) ^ 3 := (add_div _ _ _).symm
  have hdig_le : ‖(c : ℂ) * Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w)‖ ≤
      B * (1 + |t|) := by
    rw [mul_digamma_eq_euler_diff_integral hc hre_t]
    have h1 : ‖-((c : ℂ) * (Real.eulerMascheroniConstant : ℂ))‖ =
        c * |Real.eulerMascheroniConstant| := by
      rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc.le,
        Real.norm_eq_abs]
    let z₁ : ℂ := ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) / (c : ℂ)
    let z₂ : ℂ := (c⁻¹ : ℝ)
    have hz₁_re : z₁.re = a + w.re / c := by
      dsimp [z₁]
      rw [add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne'),
        Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.div_ofReal_re]
    have hz₁_im : z₁.im = t + w.im / c := by
      dsimp [z₁]
      rw [add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne'),
        Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
        Complex.div_ofReal_im]
    have hnorm_diff : ‖z₁ - z₂‖ ≤ A + |t| := by
      calc ‖z₁ - z₂‖
          ≤ |(z₁ - z₂).re| + |(z₁ - z₂).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |a + w.re / c - c⁻¹| + |t + w.im / c| := by
            simp [Complex.sub_re, Complex.sub_im, hz₁_re, hz₁_im, z₂]
        _ ≤ |a + w.re / c - c⁻¹| + (|t| + |w.im / c|) :=
            add_le_add_right (abs_add_le t (w.im / c)) _
        _ ≤ A + |t| := by dsimp [A]; linarith
    have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
        ‖(Complex.exp (-((x / c : ℝ) : ℂ)) - Complex.exp (-z₁ * (x : ℂ))) /
          (1 - Complex.exp (-((x / c : ℝ) : ℂ)))‖ ≤
        (A + |t|) * (x * Real.exp (-α * x) / (1 - Real.exp (-(x / c)))) := fun x (hx : 0 < x) ↦ by
      have hden_pos : 0 < 1 - Real.exp (-(x / c)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hx hc)))
      have hden_cast : 1 - Complex.exp (-((x / c : ℝ) : ℂ)) =
          ((1 - Real.exp (-(x / c)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
      have hnum_eq : Complex.exp (-((x / c : ℝ) : ℂ)) - Complex.exp (-z₁ * (x : ℂ)) =
          Complex.exp (-z₂ * (x : ℂ)) - Complex.exp (-z₁ * (x : ℂ)) := by
        congr 2; dsimp [z₂]; rw [Complex.ofReal_div, Complex.ofReal_inv]; ring
      rw [norm_div, hden_cast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, hnum_eq,
        mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc ‖Complex.exp (-z₂ * (x : ℂ)) - Complex.exp (-z₁ * (x : ℂ))‖
          ≤ ‖z₁ - z₂‖ * x * Real.exp (-min z₁.re z₂.re * x) :=
            norm_cexp_neg_sub_cexp_neg_le hx.le
        _ = ‖z₁ - z₂‖ * (x * Real.exp (-α * x)) := by
            rw [hz₁_re, show z₂.re = c⁻¹ by simp [z₂]]; ring
        _ ≤ (A + |t|) * (x * Real.exp (-α * x)) :=
            mul_le_mul_of_nonneg_right hnorm_diff (by positivity)
    have h2 :
        ‖∫ x in Set.Ioi (0 : ℝ),
          (Complex.exp (-((x / c : ℝ) : ℂ)) - Complex.exp (-z₁ * (x : ℂ))) /
            (1 - Complex.exp (-((x / c : ℝ) : ℂ)))‖ ≤ (A + |t|) * J := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict ?_ (hK_int.const_mul (A + |t|)) ?_
      · refine (hK_int.const_mul (A + |t|)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt x hx
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hpt x hx
    have hAt : A + |t| ≤ (A + 1) * (1 + |t|) := by nlinarith [abs_nonneg t]
    calc ‖-((c : ℂ) * (Real.eulerMascheroniConstant : ℂ)) +
            ∫ x in Set.Ioi (0 : ℝ),
              (Complex.exp (-((x / c : ℝ) : ℂ)) - Complex.exp (-z₁ * (x : ℂ))) /
                (1 - Complex.exp (-((x / c : ℝ) : ℂ)))‖
        ≤ c * |Real.eulerMascheroniConstant| + (A + |t|) * J := by
          rw [← h1]; exact (norm_add_le _ _).trans (add_le_add_right h2 _)
      _ ≤ c * |Real.eulerMascheroniConstant| * (1 + |t|) + (A + 1) * (1 + |t|) * J := by
          have h1ge : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
          nlinarith [mul_nonneg hc.le (abs_nonneg Real.eulerMascheroniConstant)]
      _ = B * (1 + |t|) := by dsimp [B]; ring
  rw [norm_mul]
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  have hpos1 : (0 : ℝ) < 1 + |t| := by positivity
  calc ‖Ψ t‖ * ‖(c : ℂ) * Complex.digamma ((c : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w)‖
      ≤ ((C₁ + C₂) / (1 + |t|) ^ 3) * (B * (1 + |t|)) :=
        mul_le_mul hΨ_le hdig_le (norm_nonneg _) (by positivity)
    _ = ((C₁ + C₂) * B) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hpos1.ne']
    _ ≤ ((C₁ + C₂) * B) * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)

/-- Helper: `t ↦ mellin φ (a + it - 1/2) + mellin φ (1/2 - (a + it))` is integrable on `ℝ`. -/
private theorem IsExpDecaySchwartzOnIoi.integrable_mellin_symm {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) :
    Integrable (fun t : ℝ ↦
      mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) := by
  have h1 : Integrable (fun t : ℝ ↦ mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2)) :=
    (hφ.mellinHalfShift.verticalIntegrable_mellin a).congr
      (Filter.Eventually.of_forall fun t ↦ mellin_mellinHalfShift φ _)
  have h2 : Integrable (fun t : ℝ ↦ mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) :=
    (hφ.mellinHalfShift.verticalIntegrable_mellin (1 - a)).comp_neg.congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp [Function.comp_def]; rw [mellin_mellinHalfShift]; congr 1; push_cast; ring)
  exact h1.add h2

/-- Helper: `logDeriv Gammaℝ` rewriting on `Re s > 0`. -/
private theorem logDeriv_Gammaℝ_eq_half_digamma {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s =
      ((1 / 2 : ℝ) : ℂ) * Complex.digamma (s / 2) - (Real.log Real.pi : ℂ) / 2 := by
  have hne : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.logDeriv_Gammaℝ hne]; push_cast; ring

/-- Helper: `DifferentiableAt ℂ Gammaℝ s` on `0 < s.re`. -/
private theorem differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hfun : Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
    funext Complex.Gammaℝ_def
  rw [hfun]
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      (differentiableAt_id.div_const 2)
  exact h1.mul h2

/-- Helper: integrability of `Ψ t * logDeriv Gammaℝ (a + it + w)` for `0 < a + w.re`. -/
private theorem IsExpDecaySchwartzOnIoi.integrable_mellin_symm_mul_logDeriv_Gammaℝ {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) {w : ℂ} (hw : 0 < a + w.re) :
    Integrable (fun t : ℝ ↦
      (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
        logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + w)) := by
  have hw2 : 0 < (1 / 2 : ℝ) * a + (w / 2).re := by simp; linarith
  have hdig := hφ.integrable_mellin_symm_mul_digamma (c := 1 / 2) (by norm_num) a hw2
  refine (hdig.sub ((hφ.integrable_mellin_symm a).mul_const ((Real.log Real.pi : ℂ) / 2))).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [logDeriv_Gammaℝ_eq_half_digamma (by simpa using hw)]
  have harg : ((a : ℂ) + (t : ℂ) * I + w) / 2 =
      ((1 / 2 : ℝ) : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w / 2 := by push_cast; ring
  rw [harg, mul_sub]

/-- **Proposition B.4.2.1 (Real places)**: exact Weil–Barner evaluation of the vertical-line
integral against `logDeriv Gammaℝ (s + w)` for every `a : ℝ` and `w : ℂ` with `0 < a + w.re`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_logDeriv_Gammaℝ_shift_eq {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) {w : ℂ} (hw : 0 < a + w.re) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + w)) =
      weilBarnerRealTerm φ w := by
  let Ψ : ℝ → ℂ := fun t ↦
    mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))
  have hw2 : 0 < (1 / 2 : ℝ) * a + (w / 2).re := by simp; linarith
  have hlog (t : ℝ) :
      logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + w) =
        ((1 / 2 : ℝ) : ℂ) * Complex.digamma (((1 / 2 : ℝ) : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w / 2) -
          (Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_Gammaℝ_eq_half_digamma (by simpa using hw)]
    have harg : ((a : ℂ) + (t : ℂ) * I + w) / 2 =
        ((1 / 2 : ℝ) : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w / 2 := by push_cast; ring
    rw [harg]
  have hdig_int := hφ.integrable_mellin_symm_mul_digamma (c := 1 / 2) (by norm_num) a hw2
  have hsplit :
      ∫ t : ℝ, Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + w) =
        (∫ t : ℝ, Ψ t * (((1 / 2 : ℝ) : ℂ) *
          Complex.digamma (((1 / 2 : ℝ) : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w / 2))) -
        (∫ t : ℝ, Ψ t * ((Real.log Real.pi : ℂ) / 2)) := by
    rw [← integral_sub hdig_int ((hφ.integrable_mellin_symm a).mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hlog t, mul_sub]
  have hdig_eval := hφ.integral_mellin_symm_mul_digamma_eq (c := 1 / 2) (by norm_num) a hw2
  have hlog_eval :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Ψ t * ((Real.log Real.pi : ℂ) / 2)) =
        φ 1 * (Real.log Real.pi : ℂ) := by
    have hm1 := hφ.integral_mellin_symm_vertical a
    rw [integral_mul_const]
    linear_combination ((Real.log Real.pi : ℂ) / 2) * hm1
  have heuler_val :
      -(2 * ((1 / 2 : ℝ) : ℂ) * (Real.eulerMascheroniConstant : ℂ) * φ 1) =
        ∫ x in Set.Ioi (0 : ℝ),
          φ 1 * (((Real.exp (-(2 * x)) / x -
            2 * Real.exp (-(2 * x)) / (1 - Real.exp (-(2 * x))) : ℝ) : ℂ)) := by
    have hcast := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun x : ℝ ↦ Real.exp (-2 * x) / x - 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)))
    rw [integral_euler_kernel_scaled (lam := 2) zero_lt_two] at hcast
    have hc : ∫ x in Set.Ioi (0 : ℝ),
        (((Real.exp (-(2 * x)) / x -
          2 * Real.exp (-(2 * x)) / (1 - Real.exp (-(2 * x))) : ℝ) : ℂ)) =
        -(Real.eulerMascheroniConstant : ℂ) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans (by simpa using hcast)
      simp
    rw [integral_const_mul, hc]; push_cast; ring
  have heuler_int : IntegrableOn
      (fun x : ℝ ↦ φ 1 * (((Real.exp (-(2 * x)) / x -
        2 * Real.exp (-(2 * x)) / (1 - Real.exp (-(2 * x))) : ℝ) : ℂ))) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ φ 1 *
        (((Real.exp (-2 * x) / x - 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) : ℝ) : ℂ)))
        (Set.Ioi 0) :=
      (integrableOn_euler_kernel_scaled (lam := 2) zero_lt_two).ofReal.const_mul (φ 1)
    exact h0.congr_fun (fun x _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hdiff_int : IntegrableOn
      (fun x : ℝ ↦
        (2 * φ 1 * Complex.exp (-((x / (1 / 2) : ℝ) : ℂ)) -
          Complex.exp (-((w / 2) / ((1 / 2 : ℝ) : ℂ)) * (x : ℂ)) *
            ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) /
          (1 - Complex.exp (-((x / (1 / 2) : ℝ) : ℂ)))) (Set.Ioi 0) := by
    refine (hφ.integrableOn_weilBarner_diff (lam := 2) zero_lt_two w).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ioi
    have hx : x / (1 / 2 : ℝ) = 2 * x := by ring
    have hw' : (w / 2) / ((1 / 2 : ℝ) : ℂ) = w := by push_cast; ring
    rw [hx, hw']
  rw [hsplit, mul_sub, hdig_eval, hlog_eval, heuler_val, weilBarnerRealTerm]
  have hcomb :
      (∫ x in Set.Ioi (0 : ℝ),
        φ 1 * (((Real.exp (-(2 * x)) / x -
          2 * Real.exp (-(2 * x)) / (1 - Real.exp (-(2 * x))) : ℝ) : ℂ))) +
      (∫ x in Set.Ioi (0 : ℝ),
        (2 * φ 1 * Complex.exp (-((x / (1 / 2) : ℝ) : ℂ)) -
          Complex.exp (-((w / 2) / ((1 / 2 : ℝ) : ℂ)) * (x : ℂ)) *
            ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) /
          (1 - Complex.exp (-((x / (1 / 2) : ℝ) : ℂ)))) =
      ∫ x in Set.Ioi (0 : ℝ),
        (φ 1 * ((Real.exp (-(2 * x)) / x : ℝ) : ℂ) -
          Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x))) /
            (1 - Complex.exp (-((2 * x : ℝ) : ℂ)))) := by
    rw [← integral_add heuler_int hdiff_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hx : x / (1 / 2 : ℝ) = 2 * x := by ring
    have hw' : (w / 2) / ((1 / 2 : ℝ) : ℂ) = w := by push_cast; ring
    rw [hx, hw']; push_cast; ring
  linear_combination hcomb

/-- Specialization of Proposition B.4.2.1 to an unramified real place (`Γ_ℝ(s)`). -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_logDeriv_Gammaℝ_eq {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 0 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)) =
      weilBarnerRealUnramifiedTerm φ := by
  simpa [weilBarnerRealUnramifiedTerm] using
    hφ.integral_mellin_symm_mul_logDeriv_Gammaℝ_shift_eq a (w := 0) (by simpa using ha)

/-- Specialization of Proposition B.4.2.1 to a ramified real place (`Γ_ℝ(s + 1)`). -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_logDeriv_Gammaℝ_add_one_eq {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 0 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + 1)) =
      weilBarnerRealRamifiedTerm φ :=
  hφ.integral_mellin_symm_mul_logDeriv_Gammaℝ_shift_eq a (w := 1) (by simp; linarith)

/-- **Proposition B.4.2.1 (Complex places)**: exact Weil–Barner evaluation of the vertical-line
integral against `logDeriv Gammaℂ (s + w)` for every `a : ℝ` and `w : ℂ` with `0 < a + w.re`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_logDeriv_Gammaℂ_shift_eq {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) {w : ℂ} (hw : 0 < a + w.re) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            logDeriv Gammaℂ ((a : ℂ) + (t : ℂ) * I + w)) =
      weilBarnerComplexTerm φ w := by
  let Ψ : ℝ → ℂ := fun t ↦
    mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))
  have hw1 : 0 < (1 : ℝ) * a + w.re := by simpa using hw
  have hlog (t : ℝ) :
      logDeriv Gammaℂ ((a : ℂ) + (t : ℂ) * I + w) =
        ((1 : ℝ) : ℂ) * Complex.digamma (((1 : ℝ) : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w) -
          (Real.log (2 * Real.pi) : ℂ) := by
    have hne : ∀ n : ℕ, (a : ℂ) + (t : ℂ) * I + w ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.logDeriv_Gammaℂ hne]; simp
  have hdig_int := hφ.integrable_mellin_symm_mul_digamma (c := 1) zero_lt_one a hw1
  have hsplit :
      ∫ t : ℝ, Ψ t * logDeriv Gammaℂ ((a : ℂ) + (t : ℂ) * I + w) =
        (∫ t : ℝ, Ψ t * (((1 : ℝ) : ℂ) *
          Complex.digamma (((1 : ℝ) : ℂ) * ((a : ℂ) + (t : ℂ) * I) + w))) -
        (∫ t : ℝ, Ψ t * (Real.log (2 * Real.pi) : ℂ)) := by
    rw [← integral_sub hdig_int ((hφ.integrable_mellin_symm a).mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hlog t, mul_sub]
  have hdig_eval := hφ.integral_mellin_symm_mul_digamma_eq (c := 1) zero_lt_one a hw1
  have hlog_eval :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Ψ t * (Real.log (2 * Real.pi) : ℂ)) =
        2 * φ 1 * (Real.log (2 * Real.pi) : ℂ) := by
    have hm1 := hφ.integral_mellin_symm_vertical a
    rw [integral_mul_const]
    linear_combination (Real.log (2 * Real.pi) : ℂ) * hm1
  have heuler_val :
      -(2 * ((1 : ℝ) : ℂ) * (Real.eulerMascheroniConstant : ℂ) * φ 1) =
        ∫ x in Set.Ioi (0 : ℝ),
          2 * φ 1 * (((Real.exp (-x) / x - Real.exp (-x) / (1 - Real.exp (-x)) : ℝ) : ℂ)) := by
    have hcast := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun x : ℝ ↦ Real.exp (-1 * x) / x - 1 * Real.exp (-1 * x) / (1 - Real.exp (-1 * x)))
    rw [integral_euler_kernel_scaled (lam := 1) zero_lt_one] at hcast
    have hc : ∫ x in Set.Ioi (0 : ℝ),
        (((Real.exp (-x) / x - Real.exp (-x) / (1 - Real.exp (-x)) : ℝ) : ℂ)) =
        -(Real.eulerMascheroniConstant : ℂ) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans (by simpa using hcast)
      simp
    rw [integral_const_mul, hc]; push_cast; ring
  have heuler_int : IntegrableOn
      (fun x : ℝ ↦ 2 * φ 1 * (((Real.exp (-x) / x -
        Real.exp (-x) / (1 - Real.exp (-x)) : ℝ) : ℂ))) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ 2 * φ 1 *
        (((Real.exp (-1 * x) / x - 1 * Real.exp (-1 * x) / (1 - Real.exp (-1 * x)) : ℝ) : ℂ)))
        (Set.Ioi 0) :=
      (integrableOn_euler_kernel_scaled (lam := 1) zero_lt_one).ofReal.const_mul (2 * φ 1)
    exact h0.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
  have hdiff_int : IntegrableOn
      (fun x : ℝ ↦
        (2 * φ 1 * Complex.exp (-((x / (1 : ℝ) : ℝ) : ℂ)) -
          Complex.exp (-(w / ((1 : ℝ) : ℂ)) * (x : ℂ)) *
            ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) /
          (1 - Complex.exp (-((x / (1 : ℝ) : ℝ) : ℂ)))) (Set.Ioi 0) :=
    (hφ.integrableOn_weilBarner_diff (lam := 1) zero_lt_one w).congr_fun
      (fun x _ ↦ by simp) measurableSet_Ioi
  rw [hsplit, mul_sub, hdig_eval, hlog_eval, heuler_val, weilBarnerComplexTerm]
  have hcomb :
      (∫ x in Set.Ioi (0 : ℝ),
        2 * φ 1 * (((Real.exp (-x) / x - Real.exp (-x) / (1 - Real.exp (-x)) : ℝ) : ℂ))) +
      (∫ x in Set.Ioi (0 : ℝ),
        (2 * φ 1 * Complex.exp (-((x / (1 : ℝ) : ℝ) : ℂ)) -
          Complex.exp (-(w / ((1 : ℝ) : ℂ)) * (x : ℂ)) *
            ((Real.exp (-x / 2) : ℝ) : ℂ) * (φ (Real.exp x) + φ (Real.exp (-x)))) /
          (1 - Complex.exp (-((x / (1 : ℝ) : ℝ) : ℂ)))) =
      ∫ x in Set.Ioi (0 : ℝ),
        (2 * φ 1 * ((Real.exp (-x) / x : ℝ) : ℂ) -
          Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x))) /
            (1 - Complex.exp (-(x : ℂ)))) := by
    rw [← integral_add heuler_int hdiff_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [div_one, Complex.ofReal_one]; push_cast; ring
  linear_combination hcomb

/-- Specialization of Proposition B.4.2.1 to an unshifted complex place (`Γ_ℂ(s)`). -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_logDeriv_Gammaℂ_eq {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 0 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            logDeriv Gammaℂ ((a : ℂ) + (t : ℂ) * I)) =
      weilBarnerComplexTerm φ 0 := by
  simpa using hφ.integral_mellin_symm_mul_logDeriv_Gammaℂ_shift_eq a (w := 0) (by simpa using ha)

/-- **Legendre duplication consistency check**:
`W_{ℝ,0}(φ) + W_{ℝ,1}(φ) = W_ℂ(φ)` for every exponentially decaying Schwartz function `φ`,
matching `Γ_ℝ(s) * Γ_ℝ(s + 1) = Γ_ℂ(s)`. -/
theorem IsExpDecaySchwartzOnIoi.weilBarnerRealUnramifiedTerm_add_ramified_eq_complex
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    weilBarnerRealUnramifiedTerm φ + weilBarnerRealRamifiedTerm φ =
      weilBarnerComplexTerm φ 0 := by
  have h1 := hφ.integral_mellin_symm_mul_logDeriv_Gammaℝ_eq (a := 2) zero_lt_two
  have h2 := hφ.integral_mellin_symm_mul_logDeriv_Gammaℝ_add_one_eq (a := 2) zero_lt_two
  have h3 := hφ.integral_mellin_symm_mul_logDeriv_Gammaℂ_eq (a := 2) zero_lt_two
  rw [← h1, ← h2, ← h3, ← mul_add]
  have hint1 : Integrable (fun t : ℝ ↦
      (mellin φ (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1 / 2) +
        mellin φ (1 / 2 - (((2 : ℝ) : ℂ) + (t : ℂ) * I))) *
        logDeriv Gammaℝ (((2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simpa using hφ.integrable_mellin_symm_mul_logDeriv_Gammaℝ 2 (w := 0) (by norm_num)
  have hint2 := hφ.integrable_mellin_symm_mul_logDeriv_Gammaℝ 2 (w := 1) (by norm_num)
  rw [← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  set s : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : 0 < s.re := by simp [s]
  have hs1_re : 0 < (s + 1).re := by simpa using add_pos hs_re zero_lt_one
  have hdup : logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) = logDeriv Gammaℂ s := by
    have hfe : (fun z : ℂ ↦ Gammaℝ z * Gammaℝ (z + 1)) = Gammaℂ :=
      funext Complex.Gammaℝ_mul_Gammaℝ_add_one
    have hd1 : DifferentiableAt ℂ Gammaℝ s := differentiableAt_Gammaℝ_of_re_pos hs_re
    have hd2 : DifferentiableAt ℂ (fun z ↦ Gammaℝ (z + 1)) s :=
      (differentiableAt_Gammaℝ_of_re_pos hs1_re).comp s (differentiableAt_id.add_const 1)
    have hld := logDeriv_fun_mul (f := Gammaℝ) (g := fun z ↦ Gammaℝ (z + 1)) s
      (Gammaℝ_ne_zero_of_re_pos hs_re) (Gammaℝ_ne_zero_of_re_pos hs1_re) hd1 hd2
    rw [hfe] at hld
    have hcomp : logDeriv (fun z : ℂ ↦ Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
      rw [logDeriv_fun_comp (f := Gammaℝ) (g := fun z : ℂ ↦ z + 1)
        (differentiableAt_Gammaℝ_of_re_pos hs1_re) (differentiableAt_id.add_const 1)]
      simp
    rw [hcomp] at hld
    exact hld.symm
  rw [← mul_add, hdup]

/-- Alternative unified-`e^{-x}/x` form of `weilBarnerRealTerm φ w` via Frullani's integral:
`W_ℝ(φ; w) = -φ(1) log (2π) +`
`  ∫_{x > 0} (φ(1) e^{-x}/x - e^{-w x} e^{-x/2}(φ(e^x)+φ(e^{-x}))/(1 - e^{-2x})) dx`. -/
theorem IsExpDecaySchwartzOnIoi.weilBarnerRealTerm_eq_log_two_pi {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (w : ℂ) :
    weilBarnerRealTerm φ w =
      -(φ 1 * (Real.log (2 * Real.pi) : ℂ)) +
        ∫ x in Set.Ioi (0 : ℝ),
          (φ 1 * ((Real.exp (-x) / x : ℝ) : ℂ) -
            Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
              (φ (Real.exp x) + φ (Real.exp (-x))) /
              (1 - Complex.exp (-((2 * x : ℝ) : ℂ)))) := by
  have hfrul_val :
      φ 1 * (Real.log 2 : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ),
          φ 1 * (((Real.exp (-x) - Real.exp (-(2 * x))) / x : ℝ) : ℂ) := by
    have hcast := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun x : ℝ ↦ (Real.exp (-x) - Real.exp (-(2 * x))) / x)
    rw [integral_frullani_exp_one_two] at hcast
    rw [integral_const_mul]
    congr 1
    exact hcast.symm
  have hfrul_int : IntegrableOn
      (fun x : ℝ ↦ φ 1 * (((Real.exp (-x) - Real.exp (-(2 * x))) / x : ℝ) : ℂ)) (Set.Ioi 0) :=
    integrableOn_frullani_exp_one_two.ofReal.const_mul (φ 1)
  have hreal_int : IntegrableOn
      (fun x : ℝ ↦
        φ 1 * ((Real.exp (-(2 * x)) / x : ℝ) : ℂ) -
          Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x))) /
            (1 - Complex.exp (-((2 * x : ℝ) : ℂ)))) (Set.Ioi 0) := by
    have heuler0 : IntegrableOn (fun x : ℝ ↦ φ 1 *
        (((Real.exp (-2 * x) / x - 2 * Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) : ℝ) : ℂ)))
        (Set.Ioi 0) :=
      (integrableOn_euler_kernel_scaled (lam := 2) zero_lt_two).ofReal.const_mul (φ 1)
    have heuler : IntegrableOn
        (fun x : ℝ ↦ φ 1 * (((Real.exp (-(2 * x)) / x -
          2 * Real.exp (-(2 * x)) / (1 - Real.exp (-(2 * x))) : ℝ) : ℂ))) (Set.Ioi 0) :=
      heuler0.congr_fun (fun x _ ↦ by simp [neg_mul]) measurableSet_Ioi
    have hdiff := hφ.integrableOn_weilBarner_diff (lam := 2) zero_lt_two w
    refine (heuler.add hdiff).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]
    push_cast
    ring
  have hadd :
      (∫ x in Set.Ioi (0 : ℝ),
        (φ 1 * ((Real.exp (-(2 * x)) / x : ℝ) : ℂ) -
          Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x))) /
            (1 - Complex.exp (-((2 * x : ℝ) : ℂ))))) +
      (∫ x in Set.Ioi (0 : ℝ),
        φ 1 * (((Real.exp (-x) - Real.exp (-(2 * x))) / x : ℝ) : ℂ)) =
      ∫ x in Set.Ioi (0 : ℝ),
        (φ 1 * ((Real.exp (-x) / x : ℝ) : ℂ) -
          Complex.exp (-w * (x : ℂ)) * ((Real.exp (-x / 2) : ℝ) : ℂ) *
            (φ (Real.exp x) + φ (Real.exp (-x))) /
            (1 - Complex.exp (-((2 * x : ℝ) : ℂ)))) := by
    rw [← integral_add hreal_int hfrul_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    push_cast
    ring
  rw [weilBarnerRealTerm, Real.log_mul two_ne_zero Real.pi_ne_zero, Complex.ofReal_add]
  linear_combination hfrul_val + hadd

/-- **Full archimedean Weil–Barner evaluation for `heckeGammaFactor ψ`**:
for every primitive ray class character `ψ`, every exponentially decaying Schwartz function `φ`,
and every `a > 0`,
```
(2π)⁻¹ ∫_ℝ (Φ(a + it - 1/2) + Φ(1/2 - (a + it))) * logDeriv (heckeGammaFactor ψ) (a + it) dt
  = weilBarnerArchimedeanSum ψ φ.
``` -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_symm_mul_logDeriv_heckeGammaFactor_eq
    (ψ : PrimitiveRayClassCharacter K) {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    {a : ℝ} (ha : 0 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))) *
            logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) =
      weilBarnerArchimedeanSum ψ φ := by
  let Ψ : ℝ → ℂ := fun t ↦
    mellin φ ((a : ℂ) + (t : ℂ) * I - 1 / 2) + mellin φ (1 / 2 - ((a : ℂ) + (t : ℂ) * I))
  have hint_R0 : Integrable (fun t : ℝ ↦ Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)) := by
    simpa [Ψ] using hφ.integrable_mellin_symm_mul_logDeriv_Gammaℝ a (w := 0) (by simpa using ha)
  have hint_R1 : Integrable (fun t : ℝ ↦ Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + 1)) :=
    hφ.integrable_mellin_symm_mul_logDeriv_Gammaℝ a (w := 1) (by simp; linarith)
  have hint_C : Integrable (fun t : ℝ ↦ Ψ t * logDeriv Gammaℂ ((a : ℂ) + (t : ℂ) * I)) := by
    have hdig := hφ.integrable_mellin_symm_mul_digamma (c := 1) zero_lt_one a (w := 0)
      (by simp; linarith)
    refine (hdig.sub ((hφ.integrable_mellin_symm a).mul_const (Real.log (2 * Real.pi) : ℂ))).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.sub_apply]
    have hne : ∀ n : ℕ, (a : ℂ) + (t : ℂ) * I ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.logDeriv_Gammaℂ hne]
    simp [Ψ, mul_sub]
  set c0 : ℂ := ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ)
  set c1 : ℂ := ((ψ.conductor.infinitePart.card : ℕ) : ℂ)
  set c2 : ℂ := ((nrComplexPlaces K : ℕ) : ℂ)
  have hpt : (fun t : ℝ ↦ Ψ t * logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦
        (c0 * (Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)) +
         c1 * (Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + 1))) +
        c2 * (Ψ t * logDeriv Gammaℂ ((a : ℂ) + (t : ℂ) * I)) := by
    funext t
    have hne : ∀ n : ℕ, (a : ℂ) + (t : ℂ) * I ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [logDeriv_heckeGammaFactor ψ hne]
    dsimp [c0, c1, c2]
    ring
  have h01 : Integrable (fun t : ℝ ↦
      c0 * (Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)) +
        c1 * (Ψ t * logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I + 1))) :=
    (hint_R0.const_mul c0).add (hint_R1.const_mul c1)
  rw [hpt, integral_add h01 (hint_C.const_mul c2),
    integral_add (hint_R0.const_mul c0) (hint_R1.const_mul c1),
    integral_const_mul, integral_const_mul, integral_const_mul,
    weilBarnerArchimedeanSum]
  have hR0 := hφ.integral_mellin_symm_mul_logDeriv_Gammaℝ_eq ha
  have hR1 := hφ.integral_mellin_symm_mul_logDeriv_Gammaℝ_add_one_eq ha
  have hC := hφ.integral_mellin_symm_mul_logDeriv_Gammaℂ_eq ha
  linear_combination c0 * hR0 + c1 * hR1 + c2 * hC

end TauCeti.LFunctions

end

end
