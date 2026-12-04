module

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scaled Fresnel Integrals, Fresnel Propagation Kernel, and Angular-Spectrum Convolution

This module develops the Fourier-analytic theory of the Fresnel diffraction propagator on `ℝ`:

1. Convergence of the unnormalized scaled half-line improper Fresnel integral
   `∫ x in 0..R, exp (I * a * x ^ 2)` and the full-line shifted improper Fresnel integral
   `∫ x in (-R)..R, exp (I * (a * x ^ 2 - c * x))` for `0 < a`.
2. Canonical unscaled 1D Fresnel diffraction propagation kernel `Complex.fresnelPropKernel` and
   angular-spectrum transfer function `Complex.fresnelPropSpectrum`, with symmetry, norm, and
   continuity APIs.
3. Exact closed-form evaluation of the Gaussian-regularized Fresnel integral
   `Complex.integral_gaussian_fresnel` for `0 < ε` and its vanishing-damping limit
   `Complex.tendsto_integral_gaussian_fresnel` as `ε → 0⁺`.
4. Exact equivalence between spatial convolution against `Complex.fresnelPropKernel` and the
   inverse Fourier transform against `Complex.fresnelPropSpectrum` for `u ∈ L¹(ℝ)` with
   `𝓕 u ∈ L¹(ℝ)` (`Complex.integral_fresnelKernel_convolution_eq_fourierInv`), together with the
   improper Fourier transform limit of the kernel
   (`Complex.tendsto_intervalIntegral_fresnelPropKernel_fourier`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Complex.tendsto_intervalIntegral_exp_I_mul_sq_atTop`:
  scaled half-line improper Fresnel integral.
* `Complex.tendsto_intervalIntegral_exp_I_mul_sq_sub_mul`: shifted full-line improper Fresnel
  integral via square completion.
* `Complex.fresnelPropKernel`, `Complex.fresnelPropKernel_def`, `Complex.fresnelPropKernel_neg`,
  `Complex.fresnelPropKernel_norm`, `Complex.fresnelPropKernel_continuous`: 1D Fresnel diffraction
  kernel and its basic properties.
* `Complex.fresnelPropSpectrum`, `Complex.fresnelPropSpectrum_def`,
  `Complex.fresnelPropSpectrum_neg`, `Complex.fresnelPropSpectrum_norm`,
  `Complex.fresnelPropSpectrum_continuous`: Fresnel angular-spectrum transfer function and its
  basic properties.
* `Complex.integral_gaussian_fresnel`, `Complex.tendsto_integral_gaussian_fresnel`:
  Gaussian-regularized Fresnel Fourier integral and vanishing-damping limit.
* `Complex.integral_fresnelKernel_convolution_eq_fourierInv`: exact equivalence of Fresnel
  convolution and angular-spectrum inverse Fourier propagation on `ℝ`.
* `Complex.tendsto_intervalIntegral_fresnelPropKernel_fourier`: improper Fourier transform of
  `Complex.fresnelPropKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace Complex

/-! ### Unnormalized and Scaled Fresnel Improper Integrals -/

private lemma exp_I_mul_pi_div_four :
    exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) := by
  rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private lemma ofReal_inv_sqrt_mul_fresnelTail_zero {a : ℝ} (ha : 0 < a) :
    ((Real.sqrt a)⁻¹ : ℂ) *
        ((Real.fresnelCosTail 0 : ℂ) + I * (Real.fresnelSinTail 0 : ℂ)) =
      (Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, exp_I_mul_pi_div_four]
  have hreal : (Real.sqrt a)⁻¹ * (Real.sqrt (Real.pi / 2) / 2) =
      Real.sqrt (Real.pi / a) / 2 * (Real.sqrt 2 / 2) := by
    rw [← Real.sqrt_inv a]
    have h1 : Real.sqrt a⁻¹ * Real.sqrt (Real.pi / 2) = Real.sqrt (Real.pi / (2 * a)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have h2 : Real.sqrt (Real.pi / a) * Real.sqrt 2 = Real.sqrt (2 * Real.pi / a) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have h3 : Real.sqrt (2 * Real.pi / a) = 2 * Real.sqrt (Real.pi / (2 * a)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hcomplex : (((Real.sqrt a)⁻¹ * (Real.sqrt (Real.pi / 2) / 2) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / a) / 2 * (Real.sqrt 2 / 2) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  push_cast at hcomplex ⊢
  linear_combination (1 + I) * hcomplex

/-- **Scaled half-line improper Fresnel integral**: for `0 < a`,
`∫ x in 0..R, exp (I * a * x ^ 2) → (√(π / a) / 2) * exp (I * π / 4)` as `R → +∞`. -/
theorem tendsto_intervalIntegral_exp_I_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, exp (I * (a : ℂ) * (x : ℂ) ^ 2)) atTop
      (𝓝 ((Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hlim : Tendsto
      (fun R : ℝ ↦ ((Real.sqrt a)⁻¹ : ℂ) *
        ∫ y in (0 : ℝ)..(Real.sqrt a * R), exp (I * (y : ℂ) ^ 2))
      atTop
      (𝓝 (((Real.sqrt a)⁻¹ : ℂ) *
        ((Real.fresnelCosTail 0 : ℂ) + I * (Real.fresnelSinTail 0 : ℂ)))) :=
    tendsto_const_nhds.mul
      ((Real.tendsto_intervalIntegral_exp_I_sq_atTop 0).comp
        (tendsto_id.const_mul_atTop hs))
  rw [ofReal_inv_sqrt_mul_fresnelTail_zero ha] at hlim
  refine hlim.congr fun R ↦ ?_
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun y : ℝ ↦ exp (I * (y : ℂ) ^ 2)) (a := (0 : ℝ)) (b := R) hs.ne'
  rw [mul_zero, real_smul, ofReal_inv] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1
  push_cast
  rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ha.le]
  ring

/-- **Shifted full-line improper Fresnel integral**: for `0 < a` and `c : ℝ`,
`∫ x in (-R)..R, exp (I * (a * x ^ 2 - c * x))` converges as `R → +∞` to
`√(π / a) * exp (I * π / 4) * exp (-I * c ^ 2 / (4 * a))`. -/
theorem tendsto_intervalIntegral_exp_I_mul_sq_sub_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..R, exp (I * ((a : ℂ) * (x : ℂ) ^ 2 - (c : ℂ) * (x : ℂ))))
      atTop
      (𝓝 ((Real.sqrt (Real.pi / a) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
        exp (-I * ((c ^ 2 / (4 * a) : ℝ) : ℂ)))) := by
  let d : ℝ := c / (2 * a)
  let C : ℂ := exp (-I * ((c ^ 2 / (4 * a) : ℝ) : ℂ))
  have hsplit : ∀ R : ℝ,
      ∫ x in (-R)..R, exp (I * ((a : ℂ) * (x : ℂ) ^ 2 - (c : ℂ) * (x : ℂ))) =
        C * ((∫ u in (0 : ℝ)..(R + d), exp (I * (a : ℂ) * (u : ℂ) ^ 2)) +
          (∫ u in (0 : ℝ)..(R - d), exp (I * (a : ℂ) * (u : ℂ) ^ 2))) := by
    intro R
    have hpt : ∀ x : ℝ,
        exp (I * ((a : ℂ) * (x : ℂ) ^ 2 - (c : ℂ) * (x : ℂ))) =
          C * exp (I * (a : ℂ) * ((x - d : ℝ) : ℂ) ^ 2) := fun x ↦ by
      dsimp only [C, d]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [ha.ne']
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right
      (f := fun t : ℝ ↦ exp (I * (a : ℂ) * (t : ℂ) ^ 2)) d]
    have hint : ∀ u v : ℝ,
        IntervalIntegrable (fun t : ℝ ↦ exp (I * (a : ℂ) * (t : ℂ) ^ 2)) volume u v :=
      fun u v ↦ (by fun_prop : Continuous fun t : ℝ ↦
        exp (I * (a : ℂ) * (t : ℂ) ^ 2)).intervalIntegrable u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R - d) 0) (hint 0 (R - d))]
    congr 1
    have heven : (fun t : ℝ ↦ exp (I * (a : ℂ) * (t : ℂ) ^ 2)) =
        fun t : ℝ ↦ exp (I * (a : ℂ) * ((-t : ℝ) : ℂ) ^ 2) := by
      ext t
      push_cast
      ring_nf
    conv_lhs => rw [heven]
    rw [intervalIntegral.integral_comp_neg (a := -R - d) (b := 0)
      (f := fun t : ℝ ↦ exp (I * (a : ℂ) * (t : ℂ) ^ 2))]
    congr 2 <;> ring
  have h1 : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..(R + d), exp (I * (a : ℂ) * (u : ℂ) ^ 2))
      atTop (𝓝 ((Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) :=
    (tendsto_intervalIntegral_exp_I_mul_sq_atTop ha).comp
      (tendsto_atTop_add_const_right atTop d tendsto_id)
  have h2 : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..(R - d), exp (I * (a : ℂ) * (u : ℂ) ^ 2))
      atTop (𝓝 ((Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
    have ht : Tendsto (fun R : ℝ ↦ R - d) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-d) tendsto_id
    exact (tendsto_intervalIntegral_exp_I_mul_sq_atTop ha).comp ht
  have hsum : Tendsto
      (fun R : ℝ ↦ C * ((∫ u in (0 : ℝ)..(R + d), exp (I * (a : ℂ) * (u : ℂ) ^ 2)) +
        (∫ u in (0 : ℝ)..(R - d), exp (I * (a : ℂ) * (u : ℂ) ^ 2))))
      atTop
      (𝓝 (C * ((Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) +
        (Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))))) :=
    tendsto_const_nhds.mul (h1.add h2)
  have hlim_eq : C * ((Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) +
        (Real.sqrt (Real.pi / a) / 2 : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) =
      (Real.sqrt (Real.pi / a) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) * C := by
    ring
  rw [hlim_eq] at hsum
  exact hsum.congr fun R ↦ (hsplit R).symm

/-! ### Fresnel Diffraction Kernel and Transfer Function -/

/-- Canonical unscaled 1D Fresnel diffraction propagation kernel:
`K(k, z, x) = √(k / (2πz)) * exp (-I * π / 4) * exp (I * k * z) * exp (I * k / (2z) * x ^ 2)`. -/
def fresnelPropKernel (k z x : ℝ) : ℂ :=
  (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
    exp (I * ((k * z : ℝ) : ℂ)) * exp (I * ((k / (2 * z) * x ^ 2 : ℝ) : ℂ))

/-- Defining formula for `Complex.fresnelPropKernel`. -/
theorem fresnelPropKernel_def (k z x : ℝ) :
    fresnelPropKernel k z x =
      (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
        exp (I * ((k * z : ℝ) : ℂ)) * exp (I * ((k / (2 * z) * x ^ 2 : ℝ) : ℂ)) := by rfl

/-- Spatial reflection invariance (`x ↦ -x`) of `Complex.fresnelPropKernel`. -/
@[simp]
theorem fresnelPropKernel_neg (k z x : ℝ) :
    fresnelPropKernel k z (-x) = fresnelPropKernel k z x := by
  simp [fresnelPropKernel_def]

/-- Constant spatial modulus of `Complex.fresnelPropKernel`:
`‖fresnelPropKernel k z x‖ = √(k / (2πz))`. -/
@[simp]
theorem fresnelPropKernel_norm (k z x : ℝ) :
    ‖fresnelPropKernel k z x‖ = Real.sqrt (k / (2 * Real.pi * z)) := by
  rw [fresnelPropKernel_def, norm_mul, norm_mul, norm_mul,
    show -I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
    show I * ((k * z : ℝ) : ℂ) = ((k * z : ℝ) : ℂ) * I by ring,
    show I * ((k / (2 * z) * x ^ 2 : ℝ) : ℂ) = ((k / (2 * z) * x ^ 2 : ℝ) : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, mul_one,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Continuity of `Complex.fresnelPropKernel k z` in the spatial coordinate. -/
@[fun_prop]
theorem fresnelPropKernel_continuous (k z : ℝ) : Continuous (fresnelPropKernel k z) := by
  rw [show fresnelPropKernel k z = fun x : ℝ ↦
      (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
        exp (I * ((k * z : ℝ) : ℂ)) * exp (I * ((k / (2 * z) * x ^ 2 : ℝ) : ℂ)) from
    funext (fresnelPropKernel_def k z)]
  fun_prop

/-- Canonical unscaled Fresnel angular-spectrum transfer function:
`H(k, z, α) = exp (I * k * z) * exp (-I * z / (2k) * α ^ 2)`. -/
def fresnelPropSpectrum (k z α : ℝ) : ℂ :=
  exp (I * ((k * z : ℝ) : ℂ)) * exp (-I * ((z / (2 * k) * α ^ 2 : ℝ) : ℂ))

/-- Defining formula for `Complex.fresnelPropSpectrum`. -/
theorem fresnelPropSpectrum_def (k z α : ℝ) :
    fresnelPropSpectrum k z α =
      exp (I * ((k * z : ℝ) : ℂ)) * exp (-I * ((z / (2 * k) * α ^ 2 : ℝ) : ℂ)) := by rfl

/-- Frequency reflection invariance (`α ↦ -α`) of `Complex.fresnelPropSpectrum`. -/
@[simp]
theorem fresnelPropSpectrum_neg (k z α : ℝ) :
    fresnelPropSpectrum k z (-α) = fresnelPropSpectrum k z α := by
  simp [fresnelPropSpectrum_def]

/-- Unit modulus of `Complex.fresnelPropSpectrum`. -/
@[simp]
theorem fresnelPropSpectrum_norm (k z α : ℝ) :
    ‖fresnelPropSpectrum k z α‖ = 1 := by
  rw [fresnelPropSpectrum_def, norm_mul,
    show I * ((k * z : ℝ) : ℂ) = ((k * z : ℝ) : ℂ) * I by ring,
    show -I * ((z / (2 * k) * α ^ 2 : ℝ) : ℂ) =
      ((-(z / (2 * k) * α ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Continuity of `Complex.fresnelPropSpectrum k z` in the angular frequency variable. -/
@[fun_prop]
theorem fresnelPropSpectrum_continuous (k z : ℝ) : Continuous (fresnelPropSpectrum k z) := by
  rw [show fresnelPropSpectrum k z = fun α : ℝ ↦
      exp (I * ((k * z : ℝ) : ℂ)) * exp (-I * ((z / (2 * k) * α ^ 2 : ℝ) : ℂ)) from
    funext (fresnelPropSpectrum_def k z)]
  fun_prop

/-! ### Gaussian-Regularized Fresnel Fourier Transform and Vanishing-Damping Limit -/

private lemma cpow_half_I_mul {r : ℝ} (hr : 0 < r) :
    (I * (r : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, cpow_ofReal]
  have hnorm : ‖I * (r : ℂ)‖ = r := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hr.le]
  have harg : arg (I * (r : ℂ)) = Real.pi / 2 := by
    rw [mul_comm, arg_real_mul I hr, arg_I]
  rw [hnorm, harg, ← Real.sqrt_eq_rpow]
  have hhalf : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
  rw [hhalf, mul_comm I _, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

private lemma cpow_half_neg_I_mul {r : ℝ} (hr : 0 < r) :
    (-I * (r : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, cpow_ofReal]
  have hnorm : ‖-I * (r : ℂ)‖ = r := by
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_of_nonneg hr.le]
  have harg : arg (-I * (r : ℂ)) = -(Real.pi / 2) := by
    rw [mul_comm, arg_real_mul (-I) hr, arg_neg_I]
  rw [hnorm, harg, ← Real.sqrt_eq_rpow]
  have hhalf : -(Real.pi / 2) * (1 / 2 : ℝ) = -(Real.pi / 4) := by ring
  rw [hhalf, show -I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by
      push_cast; ring,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- **Gaussian-regularized Fresnel integral**: for `0 < ε` and `a, c : ℝ`,
`∫ x : ℝ, exp (-(ε - I * a) * x ^ 2 - I * c * x)` equals
`(π / (ε - I * a)) ^ (1 / 2) * exp (-c ^ 2 / (4 * (ε - I * a)))`. -/
theorem integral_gaussian_fresnel {ε : ℝ} (hε : 0 < ε) (a c : ℝ) :
    ∫ x : ℝ, exp (-((ε : ℂ) - I * (a : ℂ)) * (x : ℂ) ^ 2 - I * (c : ℂ) * (x : ℂ)) =
      (Real.pi / ((ε : ℂ) - I * (a : ℂ))) ^ (1 / 2 : ℂ) *
        exp (-((c : ℂ) ^ 2) / (4 * ((ε : ℂ) - I * (a : ℂ)))) := by
  let b : ℂ := -((ε : ℂ) - I * (a : ℂ))
  have hb : b.re < 0 := by
    simp [b, hε]
  have hrew : ∀ x : ℝ,
      exp (-((ε : ℂ) - I * (a : ℂ)) * (x : ℂ) ^ 2 - I * (c : ℂ) * (x : ℂ)) =
        exp (b * (x : ℂ) ^ 2 + (-I * (c : ℂ)) * (x : ℂ) + 0) := fun x ↦ by
    dsimp only [b]
    congr 1
    ring
  simp_rw [hrew]
  rw [integral_cexp_quadratic hb (-I * (c : ℂ)) 0]
  have hnegb : -b = (ε : ℂ) - I * (a : ℂ) := neg_neg _
  have hexp : 0 - (-I * (c : ℂ)) ^ 2 / (4 * b) =
      -((c : ℂ) ^ 2) / (4 * ((ε : ℂ) - I * (a : ℂ))) := by
    dsimp only [b]
    rw [mul_pow, neg_sq, I_sq, neg_one_mul, zero_sub, mul_neg, div_neg, neg_neg, neg_div]
  rw [hnegb, hexp]

/-- **Vanishing-damping limit of the Gaussian-regularized Fresnel integral**: for `0 < a` and
`c : ℝ`, as `ε → 0⁺`, `∫ x : ℝ, exp (-(ε - I * a) * x ^ 2 - I * c * x)` converges to
`√(π / a) * exp (I * π / 4) * exp (-I * c ^ 2 / (4 * a))`. -/
theorem tendsto_integral_gaussian_fresnel {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, exp (-((ε : ℂ) - I * (a : ℂ)) * (x : ℂ) ^ 2 -
        I * (c : ℂ) * (x : ℂ))) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (Real.pi / a) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
        exp (-I * ((c ^ 2 / (4 * a) : ℝ) : ℂ)))) := by
  have hne : -I * (a : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr ha.ne')
  have hlin : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - I * (a : ℂ)) (𝓝[>] 0) (𝓝 (-I * (a : ℂ))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0.sub tendsto_const_nhds
  have hdiv_lim : (Real.pi : ℂ) / (-I * (a : ℂ)) = I * ((Real.pi / a : ℝ) : ℂ) := by
    have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp [I_ne_zero, ha_ne]
    simp [I_sq]
  have hslit : (Real.pi : ℂ) / (-I * (a : ℂ)) ∈ slitPlane := by
    rw [hdiv_lim, mem_slitPlane_iff]
    right
    simp [Real.pi_ne_zero, ha.ne']
  have hpow : Tendsto (fun ε : ℝ ↦ (Real.pi / ((ε : ℂ) - I * (a : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] 0)
      (𝓝 ((Real.sqrt (Real.pi / a) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
    have hq := (tendsto_const_nhds (x := (Real.pi : ℂ))).div hlin hne
    have hcp := hq.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) hslit
    rw [hdiv_lim, cpow_half_I_mul (div_pos Real.pi_pos ha)] at hcp
    exact hcp
  have hexp_lim : -((c : ℂ) ^ 2) / (4 * (-I * (a : ℂ))) =
      -I * ((c ^ 2 / (4 * a) : ℝ) : ℂ) := by
    have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp [I_ne_zero, ha_ne]
    simp [I_sq]
  have hexp : Tendsto
      (fun ε : ℝ ↦ exp (-((c : ℂ) ^ 2) / (4 * ((ε : ℂ) - I * (a : ℂ)))))
      (𝓝[>] 0)
      (𝓝 (exp (-I * ((c ^ 2 / (4 * a) : ℝ) : ℂ)))) := by
    have hq : Tendsto (fun ε : ℝ ↦ -((c : ℂ) ^ 2) / (4 * ((ε : ℂ) - I * (a : ℂ))))
        (𝓝[>] 0) (𝓝 (-((c : ℂ) ^ 2) / (4 * (-I * (a : ℂ))))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hlin) (mul_ne_zero (by norm_num) hne)
    rw [hexp_lim] at hq
    exact (continuous_exp.tendsto _).comp hq
  refine (hpow.mul hexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_gaussian_fresnel hε a c).symm

/-! ### Fresnel Convolution and Angular-Spectrum Equivalence -/

private lemma integral_fresnelRegKernel_eq {k z ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    exp (I * ((k * z : ℝ) : ℂ)) *
        ∫ ξ : ℝ, exp (-(((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) * (ξ : ℂ) ^ 2) +
            2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)) =
      exp (I * ((k * z : ℝ) : ℂ)) *
        (Real.pi / ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
        exp (-((Real.pi * y : ℝ) : ℂ) ^ 2 /
          ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))) := by
  let b : ℂ := -((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))
  have hb : b.re < 0 := by
    simp only [b, neg_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, neg_lt_zero]
    exact hε
  have hrew : ∀ ξ : ℝ,
      exp (-(((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) * (ξ : ℂ) ^ 2) +
          2 * Real.pi * I * (y : ℂ) * (ξ : ℂ)) =
        exp (b * (ξ : ℂ) ^ 2 + (2 * Real.pi * I * (y : ℂ)) * (ξ : ℂ) + 0) := fun ξ ↦ by
    dsimp only [b]
    congr 1
    ring
  simp_rw [hrew]
  rw [integral_cexp_quadratic hb (2 * Real.pi * I * (y : ℂ)) 0]
  have hnegb : -b = (ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ) := neg_neg _
  have hexp : 0 - (2 * Real.pi * I * (y : ℂ)) ^ 2 / (4 * b) =
      -((Real.pi * y : ℝ) : ℂ) ^ 2 / ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) := by
    dsimp only [b]
    push_cast
    rw [show (2 * (Real.pi : ℂ) * I * (y : ℂ)) ^ 2 =
        4 * I ^ 2 * ((Real.pi : ℂ) * (y : ℂ)) ^ 2 by ring,
      I_sq]
    field_simp
    ring
  rw [hnegb, hexp, ← mul_assoc]

private lemma norm_fresnelRegKernel_le {k z ε : ℝ} (hk : 0 < k) (hz : 0 < z)
    (hε : 0 < ε) (y : ℝ) :
    ‖exp (I * ((k * z : ℝ) : ℂ)) *
        (Real.pi / ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
        exp (-((Real.pi * y : ℝ) : ℂ) ^ 2 /
          ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)))‖ ≤
      Real.sqrt (k / (2 * Real.pi * z)) := by
  let α : ℝ := 2 * Real.pi ^ 2 * z / k
  let b : ℂ := (ε : ℂ) + I * (α : ℂ)
  have hα : 0 < α := by positivity
  have hb_re : b.re = ε := by simp [b]
  have hb_im : b.im = α := by simp [b]
  have hn1 : ‖exp (I * ((k * z : ℝ) : ℂ))‖ = 1 := by
    rw [show I * ((k * z : ℝ) : ℂ) = ((k * z : ℝ) : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hn3 : ‖exp (-((Real.pi * y : ℝ) : ℂ) ^ 2 / b)‖ ≤ 1 := by
    rw [norm_exp, Real.exp_le_one_iff]
    rw [← ofReal_pow, neg_div, neg_re, div_re, ofReal_re, ofReal_im, zero_mul, zero_div,
      add_zero, neg_nonpos]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (hb_re ▸ hε.le)) (normSq_nonneg _)
  have hnorm_b : α ≤ ‖b‖ := by
    have hsq : α ^ 2 ≤ normSq b := by
      rw [normSq_apply, hb_re, hb_im]
      nlinarith [sq_nonneg ε]
    rw [← Real.sqrt_sq hα.le, Complex.norm_def]
    exact Real.sqrt_le_sqrt hsq
  have hnorm_div : ‖(Real.pi : ℂ) / b‖ ≤ k / (2 * Real.pi * z) := by
    rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    have h1 : Real.pi / ‖b‖ ≤ Real.pi / α :=
      div_le_div_of_nonneg_left Real.pi_pos.le hα hnorm_b
    refine h1.trans_eq ?_
    dsimp only [α]
    field_simp [hk.ne', hz.ne', Real.pi_ne_zero]
  have hn2 : ‖((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (k / (2 * Real.pi * z)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hnorm_div
  rw [norm_mul, norm_mul, hn1, one_mul]
  simpa only [mul_one] using mul_le_mul hn2 hn3 (norm_nonneg _) (by positivity)

private lemma tendsto_fresnelRegKernel {k z : ℝ} (hk : 0 < k) (hz : 0 < z) (y : ℝ) :
    Tendsto (fun ε : ℝ ↦
        exp (I * ((k * z : ℝ) : ℂ)) *
          (Real.pi / ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
          exp (-((Real.pi * y : ℝ) : ℂ) ^ 2 /
            ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))))
      (𝓝[>] 0) (𝓝 (fresnelPropKernel k z y)) := by
  let α : ℝ := 2 * Real.pi ^ 2 * z / k
  have hα : 0 < α := by positivity
  have hne : I * (α : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hα.ne')
  have hlin : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + I * (α : ℂ)) (𝓝[>] 0) (𝓝 (I * (α : ℂ))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0.add tendsto_const_nhds
  have hdiv_lim : (Real.pi : ℂ) / (I * (α : ℂ)) =
      -I * ((k / (2 * Real.pi * z) : ℝ) : ℂ) := by
    dsimp only [α]
    push_cast
    field_simp [I_ne_zero, hk.ne', hz.ne', Real.pi_ne_zero]
    simp [I_sq]
  have hslit : (Real.pi : ℂ) / (I * (α : ℂ)) ∈ slitPlane := by
    rw [hdiv_lim, mem_slitPlane_iff]
    right
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
      zero_add, neg_ne_zero]
    positivity
  have hpow : Tendsto (fun ε : ℝ ↦ (Real.pi / ((ε : ℂ) + I * (α : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] 0)
      (𝓝 ((Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
    have hq := (tendsto_const_nhds (x := (Real.pi : ℂ))).div hlin hne
    have hcp := hq.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) hslit
    rw [hdiv_lim, cpow_half_neg_I_mul (by positivity)] at hcp
    exact hcp
  have hexp_lim : -((Real.pi * y : ℝ) : ℂ) ^ 2 / (I * (α : ℂ)) =
      I * ((k / (2 * z) * y ^ 2 : ℝ) : ℂ) := by
    dsimp only [α]
    push_cast
    field_simp [I_ne_zero, hk.ne', hz.ne', Real.pi_ne_zero]
    simp [I_sq]
  have hexp : Tendsto
      (fun ε : ℝ ↦ exp (-((Real.pi * y : ℝ) : ℂ) ^ 2 / ((ε : ℂ) + I * (α : ℂ))))
      (𝓝[>] 0) (𝓝 (exp (I * ((k / (2 * z) * y ^ 2 : ℝ) : ℂ)))) := by
    have hq : Tendsto (fun ε : ℝ ↦ -((Real.pi * y : ℝ) : ℂ) ^ 2 / ((ε : ℂ) + I * (α : ℂ)))
        (𝓝[>] 0) (𝓝 (-((Real.pi * y : ℝ) : ℂ) ^ 2 / (I * (α : ℂ)))) :=
      tendsto_const_nhds.div hlin hne
    rw [hexp_lim] at hq
    exact (continuous_exp.tendsto _).comp hq
  have hprod := (tendsto_const_nhds (x := exp (I * ((k * z : ℝ) : ℂ)))).mul hpow |>.mul hexp
  rwa [show exp (I * ((k * z : ℝ) : ℂ)) *
        ((Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ))) *
        exp (I * ((k / (2 * z) * y ^ 2 : ℝ) : ℂ)) =
      fresnelPropKernel k z y by
    rw [fresnelPropKernel_def]
    ring] at hprod

/-- **Fresnel convolution–angular-spectrum equivalence**: for `0 < k`, `0 < z`, and `u : ℝ → ℂ`
with `hu : Integrable u` and `hFu : Integrable (𝓕 u)`, spatial convolution against
`Complex.fresnelPropKernel k z` equals the inverse Fourier transform of
`ξ ↦ 𝓕 u ξ * Complex.fresnelPropSpectrum k z (2 * π * ξ)`. -/
theorem integral_fresnelKernel_convolution_eq_fourierInv {k z : ℝ} (hk : 0 < k) (hz : 0 < z)
    {u : ℝ → ℂ} (hu : Integrable u) (hFu : Integrable (𝓕 u)) (x : ℝ) :
    (∫ x' : ℝ, u x' * fresnelPropKernel k z (x - x')) =
      𝓕⁻ (fun ξ : ℝ ↦ 𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ)) x := by
  let Ireg : ℝ → ℂ := fun ε ↦
    ∫ ξ : ℝ, exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) *
      (𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ) *
        exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I))
  have hLHS_lim : Tendsto Ireg (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun ξ : ℝ ↦ 𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ)) x)) := by
    rw [Real.fourierInv_eq']
    have hrew_target :
        (∫ ξ : ℝ, exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * I) •
            (𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ))) =
          ∫ ξ : ℝ, 𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ) *
            exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I) := by
      congr 1 with ξ
      rw [smul_eq_mul, Real.inner_apply, mul_comm]
    rw [hrew_target]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ ↦ ‖𝓕 u ξ‖) ?_ ?_
      hFu.norm ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      have hc1 : Continuous fun ξ : ℝ ↦ exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) := by fun_prop
      have hc2 : Continuous fun ξ : ℝ ↦ fresnelPropSpectrum k z (2 * Real.pi * ξ) := by fun_prop
      have hc3 : Continuous fun ξ : ℝ ↦ exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I) := by fun_prop
      exact hc1.aestronglyMeasurable.mul
        ((hFu.1.mul hc2.aestronglyMeasurable).mul hc3.aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with ξ
      rw [norm_mul, norm_mul, norm_mul,
        show -((ε : ℂ) * (ξ : ℂ) ^ 2) = ((-ε * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal,
        show (↑(2 * Real.pi * (ξ * x)) : ℂ) * I = ((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * I by
          rfl,
        Complex.norm_exp_ofReal_mul_I, fresnelPropSpectrum_norm, mul_one, mul_one]
      have hle : Real.exp (-ε * ξ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · filter_upwards with ξ
      have hε0 : Tendsto (fun ε : ℝ ↦ exp (-((ε : ℂ) * (ξ : ℂ) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
        have ht : Tendsto (fun ε : ℝ ↦ -((ε : ℂ) * (ξ : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
            (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using (h0.mul tendsto_const_nhds).neg
        have hc := (continuous_exp.tendsto (0 : ℂ)).comp ht
        rw [Complex.exp_zero] at hc
        exact hc
      have hconst := hε0.mul
        (tendsto_const_nhds (x := 𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ) *
          exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I)))
      rwa [one_mul] at hconst
  let Kε : ℝ → ℝ → ℂ := fun ε y ↦
    exp (I * ((k * z : ℝ) : ℂ)) *
      (Real.pi / ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
      exp (-((Real.pi * y : ℝ) : ℂ) ^ 2 /
        ((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)))
  have hFubini : ∀ ε : ℝ, 0 < ε → Ireg ε = ∫ x' : ℝ, u x' * Kε ε (x - x') := by
    intro ε hε
    let F : ℝ → ℝ → ℂ := fun ξ x' ↦
      u x' * (exp (I * ((k * z : ℝ) : ℂ)) *
        exp (-(((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) * (ξ : ℂ) ^ 2) +
          2 * Real.pi * I * ((x - x' : ℝ) : ℂ) * (ξ : ℂ)))
    have h_inner : ∀ ξ : ℝ,
        exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) *
            (𝓕 u ξ * fresnelPropSpectrum k z (2 * Real.pi * ξ) *
              exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I)) =
          ∫ x' : ℝ, F ξ x' := by
      intro ξ
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp_rw [smul_eq_mul]
      rw [show exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) *
            ((∫ x' : ℝ, exp ((↑(-2 * Real.pi * x' * ξ) : ℂ) * I) * u x') *
              fresnelPropSpectrum k z (2 * Real.pi * ξ) *
              exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I)) =
          (exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) * fresnelPropSpectrum k z (2 * Real.pi * ξ) *
            exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I)) *
            ∫ x' : ℝ, exp ((↑(-2 * Real.pi * x' * ξ) : ℂ) * I) * u x' by ring]
      rw [← integral_const_mul]
      congr 1 with x'
      dsimp only [F]
      rw [fresnelPropSpectrum_def]
      have hmul :
          exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) *
              (exp (I * ((k * z : ℝ) : ℂ)) *
                exp (-I * ((z / (2 * k) * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ))) *
              exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I) *
              exp ((↑(-2 * Real.pi * x' * ξ) : ℂ) * I) =
            exp (I * ((k * z : ℝ) : ℂ)) *
              exp (-(((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) * (ξ : ℂ) ^ 2) +
                2 * Real.pi * I * ((x - x' : ℝ) : ℂ) * (ξ : ℂ)) := by
        simp_rw [← Complex.exp_add]
        congr 1
        push_cast
        field_simp [hk.ne']
        ring
      calc
        _ = (exp (-((ε : ℂ) * (ξ : ℂ) ^ 2)) *
              (exp (I * ((k * z : ℝ) : ℂ)) *
                exp (-I * ((z / (2 * k) * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ))) *
              exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * I) *
              exp ((↑(-2 * Real.pi * x' * ξ) : ℂ) * I)) * u x' := by ring
        _ = _ := by rw [hmul, mul_comm]
    have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      have hmaj : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-ε * p.1 ^ 2) * ‖u p.2‖)
          (volume.prod volume) :=
        (integrable_exp_neg_mul_sq hε).mul_prod hu.norm
      refine hmaj.mono ?_ ?_
      · change AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2) (volume.prod volume)
        have hc : Continuous fun p : ℝ × ℝ ↦
            exp (I * ((k * z : ℝ) : ℂ)) *
              exp (-(((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) * (p.1 : ℂ) ^ 2) +
                2 * Real.pi * I * ((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ)) := by fun_prop
        exact hu.1.comp_snd.mul hc.aestronglyMeasurable
      · filter_upwards with ⟨ξ, x'⟩
        change ‖F ξ x'‖ ≤ ‖Real.exp (-ε * ξ ^ 2) * ‖u x'‖‖
        dsimp only [F]
        have hn_exp : ‖exp (-(((ε : ℂ) + I * ((2 * Real.pi ^ 2 * z / k : ℝ) : ℂ)) *
              (ξ : ℂ) ^ 2) + 2 * Real.pi * I * ((x - x' : ℝ) : ℂ) * (ξ : ℂ))‖ =
            Real.exp (-ε * ξ ^ 2) := by
          rw [norm_exp]
          congr 1
          simp [← ofReal_pow]
        have hn_kz : ‖exp (I * ((k * z : ℝ) : ℂ))‖ = 1 := by
          rw [show I * ((k * z : ℝ) : ℂ) = ((k * z : ℝ) : ℂ) * I by ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, hn_kz, one_mul, hn_exp, Real.norm_of_nonneg (by positivity)]
        exact le_of_eq (mul_comm _ _)
    dsimp only [Ireg]
    simp_rw [h_inner]
    rw [integral_integral_swap hF_int]
    congr 1 with x'
    dsimp only [F, Kε]
    rw [integral_const_mul, integral_const_mul, integral_fresnelRegKernel_eq hε (x - x')]
  have hRHS_lim : Tendsto Ireg (𝓝[>] 0)
      (𝓝 (∫ x' : ℝ, u x' * fresnelPropKernel k z (x - x'))) := by
    have hconv : Tendsto (fun ε : ℝ ↦ ∫ x' : ℝ, u x' * Kε ε (x - x')) (𝓝[>] 0)
        (𝓝 (∫ x' : ℝ, u x' * fresnelPropKernel k z (x - x'))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x' : ℝ ↦ ‖u x'‖ * Real.sqrt (k / (2 * Real.pi * z))) ?_ ?_
        (hu.norm.mul_const _) ?_
      · refine Eventually.of_forall fun ε ↦ ?_
        have hc : Continuous fun x' : ℝ ↦ Kε ε (x - x') := by
          dsimp only [Kε]
          fun_prop
        exact hu.1.mul hc.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards with x'
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_fresnelRegKernel_le hk hz hε (x - x'))
          (norm_nonneg _)
      · filter_upwards with x'
        exact tendsto_const_nhds.mul (tendsto_fresnelRegKernel hk hz (x - x'))
    refine hconv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hFubini ε hε).symm
  exact tendsto_nhds_unique hRHS_lim hLHS_lim

/-- **Improper Fourier transform of the Fresnel propagation kernel**: for `0 < k`, `0 < z`, and
`ξ : ℝ`, `∫ x in (-R)..R, exp (-2 * π * I * ξ * x) * fresnelPropKernel k z x` converges to
`fresnelPropSpectrum k z (2 * π * ξ)` as `R → +∞`. -/
theorem tendsto_intervalIntegral_fresnelPropKernel_fourier {k z : ℝ} (hk : 0 < k) (hz : 0 < z)
    (ξ : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, exp (-2 * Real.pi * I * (ξ : ℂ) * (x : ℂ)) *
        fresnelPropKernel k z x)
      atTop (𝓝 (fresnelPropSpectrum k z (2 * Real.pi * ξ))) := by
  let C : ℂ := (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) *
    exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) * exp (I * ((k * z : ℝ) : ℂ))
  have hbase : Tendsto
      (fun R : ℝ ↦ C * ∫ x in (-R)..R,
        exp (I * (((k / (2 * z) : ℝ) : ℂ) * (x : ℂ) ^ 2 -
          ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ))))
      atTop
      (𝓝 (C * ((Real.sqrt (Real.pi / (k / (2 * z))) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
        exp (-I * (((2 * Real.pi * ξ) ^ 2 / (4 * (k / (2 * z))) : ℝ) : ℂ))))) :=
    tendsto_const_nhds.mul
      (tendsto_intervalIntegral_exp_I_mul_sq_sub_mul (a := k / (2 * z)) (by positivity)
        (2 * Real.pi * ξ))
  have hlim_eq : C * ((Real.sqrt (Real.pi / (k / (2 * z))) : ℂ) *
        exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
        exp (-I * (((2 * Real.pi * ξ) ^ 2 / (4 * (k / (2 * z))) : ℝ) : ℂ))) =
      fresnelPropSpectrum k z (2 * Real.pi * ξ) := by
    have hsqrt : (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) *
        (Real.sqrt (Real.pi / (k / (2 * z))) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.sqrt_mul (by positivity),
        show k / (2 * Real.pi * z) * (Real.pi / (k / (2 * z))) = 1 by
          field_simp [hk.ne', hz.ne', Real.pi_ne_zero],
        Real.sqrt_one, ofReal_one]
    have hexp_pi :
        exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    have hquad : (2 * Real.pi * ξ) ^ 2 / (4 * (k / (2 * z))) =
        z / (2 * k) * (2 * Real.pi * ξ) ^ 2 := by
      field_simp [hk.ne', hz.ne']
      ring
    rw [fresnelPropSpectrum_def, ← hquad]
    dsimp only [C]
    calc
      (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
          exp (I * ((k * z : ℝ) : ℂ)) *
          ((Real.sqrt (Real.pi / (k / (2 * z))) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
            exp (-I * (((2 * Real.pi * ξ) ^ 2 / (4 * (k / (2 * z))) : ℝ) : ℂ)))
          = ((Real.sqrt (k / (2 * Real.pi * z)) : ℂ) *
              (Real.sqrt (Real.pi / (k / (2 * z))) : ℂ)) *
            (exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))) *
            (exp (I * ((k * z : ℝ) : ℂ)) *
              exp (-I * (((2 * Real.pi * ξ) ^ 2 / (4 * (k / (2 * z))) : ℝ) : ℂ))) := by ring
      _ = exp (I * ((k * z : ℝ) : ℂ)) *
            exp (-I * (((2 * Real.pi * ξ) ^ 2 / (4 * (k / (2 * z))) : ℝ) : ℂ)) := by
          rw [hsqrt, hexp_pi, one_mul, one_mul]
  rw [hlim_eq] at hbase
  refine hbase.congr fun R ↦ ?_
  have hpt : ∀ x : ℝ,
      C * exp (I * (((k / (2 * z) : ℝ) : ℂ) * (x : ℂ) ^ 2 -
          ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ))) =
        exp (-2 * Real.pi * I * (ξ : ℂ) * (x : ℂ)) * fresnelPropKernel k z x := fun x ↦ by
    dsimp only [C]
    rw [fresnelPropKernel_def]
    calc
      (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
          exp (I * ((k * z : ℝ) : ℂ)) *
          exp (I * (((k / (2 * z) : ℝ) : ℂ) * (x : ℂ) ^ 2 -
            ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)))
          = (Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
              exp (I * ((k * z : ℝ) : ℂ)) *
              (exp (-2 * Real.pi * I * (ξ : ℂ) * (x : ℂ)) *
                exp (I * ((k / (2 * z) * x ^ 2 : ℝ) : ℂ))) := by
            congr 1
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
      _ = exp (-2 * Real.pi * I * (ξ : ℂ) * (x : ℂ)) *
            ((Real.sqrt (k / (2 * Real.pi * z)) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) *
              exp (I * ((k * z : ℝ) : ℂ)) * exp (I * ((k / (2 * z) * x ^ 2 : ℝ) : ℂ))) := by
            ring
  simp_rw [← hpt, ← intervalIntegral.integral_const_mul]

end Complex
