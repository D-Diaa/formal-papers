module

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Faddeeva and Fried–Conte Plasma Dispersion Functions

This module develops the complex-analytic theory of the Faddeeva function
`Complex.faddeeva ζ = exp (-ζ ^ 2) * erfc (-I * ζ)` and the Fried–Conte plasma dispersion
function `Complex.plasmaDispersion ζ = (1 / √(2π)) * ∫ v : ℝ, exp (-v ^ 2 / 2) / (v - ζ)`
together with its entire upper- and lower-half-plane analytic continuations
`Complex.plasmaDispersionPos` and `Complex.plasmaDispersionNeg`, proved under standard Lean
axioms.

## Main declarations

* `Complex.faddeeva`, `Complex.plasmaDispersion`, `Complex.plasmaDispersionPos`,
  `Complex.plasmaDispersionNeg`, `Complex.faddeeva_def`, `Complex.plasmaDispersion_def`,
  `Complex.plasmaDispersionPos_def`, `Complex.plasmaDispersionNeg_def`: definitions and
  defining identities.
* `Complex.faddeeva_zero`, `Complex.faddeeva_neg`, `Complex.hasDerivAt_faddeeva`,
  `Complex.analyticOnNhd_faddeeva`, `Complex.plasmaDispersionPos_eq_faddeeva`,
  `Complex.plasmaDispersionNeg_eq_neg_pos_neg`, `Complex.plasmaDispersionPos_sub_neg`,
  `Complex.hasDerivAt_plasmaDispersionPos`, `Complex.hasDerivAt_plasmaDispersionNeg`,
  `Complex.plasmaDispersionPos_conj`: symmetries, entireness, first-order linear differential
  equations, Plemelj–Stokes jump identity, and Schwarz reflection.
* `Complex.plasmaDispersionPos_eq_integral_Ioi`, `Complex.plasmaDispersion_eq_pos_of_im_pos`,
  `Complex.plasmaDispersion_eq_neg_of_im_neg`, `Complex.faddeeva_eq_integral_of_im_pos`,
  `Complex.hasDerivAt_plasmaDispersion`, `Complex.analyticAt_plasmaDispersion`: Fourier–Laplace
  half-line integral, half-plane Cauchy–Gaussian representations, and holomorphy off `ℝ`.
* `Complex.norm_plasmaDispersionPos_le_of_im_nonneg`, `Complex.norm_plasmaDispersion_le`,
  `Complex.im_plasmaDispersion_pos`, `Complex.arg_plasmaDispersion_mem_Ioo_of_im_pos`,
  `Complex.im_plasmaDispersion_neg`, `Complex.arg_plasmaDispersion_mem_Ioo_of_im_neg`,
  `Complex.re_plasmaDispersionPos_ofReal`, `Complex.im_plasmaDispersionPos_ofReal`,
  `Complex.tendsto_plasmaDispersion_nhdsWithin_im_pos_zero`,
  `Complex.tendsto_plasmaDispersion_nhdsWithin_im_neg_zero`: Herglotz–Nevanlinna mapping bounds,
  real-axis boundary values via `Real.erfi`, and one-sided limits at the origin.
* `Complex.plasmaDispersionPolyP`, `Complex.iteratedDeriv_plasmaDispersionPos`,
  `Complex.integral_pow_mul_gauss_div_sub`, `Complex.integral_hermite_mul_gauss_div_sub`:
  higher derivatives via probabilists' Hermite polynomials and polynomial Cauchy–Gaussian
  identities.
* `Complex.exists_bound_plasmaDispersionPos_asymp`,
  `Complex.exists_bound_plasmaDispersionNeg_asymp`,
  `Complex.exists_bound_plasmaDispersion_asymp`,
  `Complex.tendsto_norm_plasmaDispersionPos_stokes_ray`: uniform odd-double-factorial asymptotic
  expansions and Stokes-sector super-exponential growth witness.

## References

* B. D. Fried and S. D. Conte, *The Plasma Dispersion Function: The Hilbert Transform of the
  Gaussian*, Academic Press, New York (1961).
* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, National Bureau of
  Standards (1964), Section 7.1.
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, *NIST Handbook of Mathematical
  Functions*, Cambridge University Press (2010), Sections 7.2 and 7.12.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Complex

/-! ### Definitions and basic algebraic identities -/

/-- The Faddeeva scaled complex complementary error function,
`faddeeva ζ = exp (-ζ ^ 2) * erfc (-I * ζ)`. -/
@[expose]
def faddeeva (ζ : ℂ) : ℂ := Complex.exp (-ζ ^ 2) * Complex.erfc (-I * ζ)

/-- Defining formula for `Complex.faddeeva`. -/
theorem faddeeva_def (ζ : ℂ) : faddeeva ζ = Complex.exp (-ζ ^ 2) * Complex.erfc (-I * ζ) := rfl

/-- The Fried–Conte Cauchy–Gaussian plasma dispersion function under probabilists' scaling,
`plasmaDispersion ζ = (1 / √(2π)) * ∫ v : ℝ, exp (-v ^ 2 / 2) / (v - ζ)`. -/
@[expose]
def plasmaDispersion (ζ : ℂ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)

/-- Defining Cauchy–Gaussian integral formula for `Complex.plasmaDispersion`. -/
theorem plasmaDispersion_def (ζ : ℂ) :
    plasmaDispersion ζ =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ) := rfl

/-- The entire analytic continuation of `Complex.plasmaDispersion` from the upper half-plane,
`plasmaDispersionPos ζ = I * √(π / 2) * exp (-ζ ^ 2 / 2) * (1 - erf (-I * ζ / √2))`. -/
@[expose]
def plasmaDispersionPos (ζ : ℂ) : ℂ :=
  I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
    (1 - Complex.erf (-I * ζ / Real.sqrt 2))

/-- Defining formula for `Complex.plasmaDispersionPos`. -/
theorem plasmaDispersionPos_def (ζ : ℂ) :
    plasmaDispersionPos ζ =
      I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
        (1 - Complex.erf (-I * ζ / Real.sqrt 2)) := rfl

/-- The entire analytic continuation of `Complex.plasmaDispersion` from the lower half-plane,
`plasmaDispersionNeg ζ = I * √(π / 2) * exp (-ζ ^ 2 / 2) * (-1 - erf (-I * ζ / √2))`. -/
@[expose]
def plasmaDispersionNeg (ζ : ℂ) : ℂ :=
  I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
    (-1 - Complex.erf (-I * ζ / Real.sqrt 2))

/-- Defining formula for `Complex.plasmaDispersionNeg`. -/
theorem plasmaDispersionNeg_def (ζ : ℂ) :
    plasmaDispersionNeg ζ =
      I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
        (-1 - Complex.erf (-I * ζ / Real.sqrt 2)) := rfl

/-! ### Faddeeva and entire plasma dispersion sheets: symmetries, ODEs, and Schwarz reflection -/

private lemma csqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'

private lemma csqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]

/-- Value of `Complex.faddeeva` at the origin: `faddeeva 0 = 1`. -/
@[simp, grind =]
theorem faddeeva_zero : faddeeva 0 = 1 := by simp [faddeeva_def]

/-- Reflection identity for `Complex.faddeeva`:
`faddeeva (-ζ) = 2 * exp (-ζ ^ 2) - faddeeva ζ`. -/
theorem faddeeva_neg (ζ : ℂ) : faddeeva (-ζ) = 2 * Complex.exp (-ζ ^ 2) - faddeeva ζ := by
  rw [faddeeva_def, faddeeva_def, neg_sq, show -I * -ζ = -(-I * ζ) by ring, erfc_neg]; ring

/-- Representation of `Complex.faddeeva` in terms of `Complex.erfi`:
`faddeeva ζ = exp (-ζ ^ 2) * (1 + I * erfi ζ)`. -/
theorem faddeeva_eq_exp_mul_one_add_I_mul_erfi (ζ : ℂ) :
    faddeeva ζ = Complex.exp (-ζ ^ 2) * (1 + I * erfi ζ) := by
  rw [faddeeva_def, erfc_def, show -I * ζ = -(I * ζ) by ring, erf_neg, erf_I_mul]; ring

/-- First-order linear differential equation for `Complex.faddeeva`:
`(d/dζ) faddeeva ζ = -2 * ζ * faddeeva ζ + 2 * I / √π`. -/
theorem hasDerivAt_faddeeva (ζ : ℂ) :
    HasDerivAt faddeeva (-2 * ζ * faddeeva ζ + 2 * I / Real.sqrt Real.pi) ζ := by
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2))
      (Complex.exp (-ζ ^ 2) * (-2 * ζ)) ζ :=
    (((hasDerivAt_pow 2 ζ).fun_neg).cexp).congr_deriv (by ring)
  have herfc : HasDerivAt (fun w : ℂ ↦ Complex.erfc (-I * w))
      (-(2 / Real.sqrt Real.pi : ℂ) * Complex.exp (ζ ^ 2) * (-I)) ζ := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -I * w) (-I) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-I)
    refine ((hasDerivAt_erfc (-I * ζ)).comp ζ hlin).congr_deriv ?_
    rw [show -(-I * ζ) ^ 2 = ζ ^ 2 by rw [mul_pow, neg_sq, I_sq]; ring]; ring
  have hexp_cancel : Complex.exp (-ζ ^ 2) * Complex.exp (ζ ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [funext faddeeva_def]
  refine (hexp.fun_mul herfc).congr_deriv ?_
  dsimp only
  linear_combination (2 * I / Real.sqrt Real.pi : ℂ) * hexp_cancel

/-- `deriv` form of the differential equation for `Complex.faddeeva`. -/
@[simp]
theorem deriv_faddeeva :
    deriv faddeeva = fun ζ : ℂ ↦ -2 * ζ * faddeeva ζ + 2 * I / Real.sqrt Real.pi :=
  funext fun ζ ↦ (hasDerivAt_faddeeva ζ).deriv

/-- `Complex.faddeeva` is complex differentiable on all of `ℂ`. -/
theorem differentiable_faddeeva : Differentiable ℂ faddeeva :=
  fun ζ ↦ (hasDerivAt_faddeeva ζ).differentiableAt

/-- `Complex.faddeeva` is complex analytic at every `ζ : ℂ`. -/
theorem analyticAt_faddeeva (ζ : ℂ) : AnalyticAt ℂ faddeeva ζ := by
  rw [funext faddeeva_def]
  exact ((analyticAt_id.pow 2).neg).cexp.mul
    ((analyticAt_erfc (-I * ζ)).comp (analyticAt_const.mul analyticAt_id))

/-- `Complex.faddeeva` is entire (`AnalyticOnNhd ℂ faddeeva Set.univ`). -/
theorem analyticOnNhd_faddeeva : AnalyticOnNhd ℂ faddeeva Set.univ :=
  fun ζ _ ↦ analyticAt_faddeeva ζ

/-- `Complex.faddeeva` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_faddeeva : Continuous faddeeva := differentiable_faddeeva.continuous

/-- Schwarz reflection for `Complex.faddeeva`: `faddeeva (conj ζ) = conj (faddeeva (-ζ))`. -/
theorem faddeeva_conj (ζ : ℂ) :
    faddeeva (starRingEnd ℂ ζ) = starRingEnd ℂ (faddeeva (-ζ)) := by
  rw [faddeeva_eq_exp_mul_one_add_I_mul_erfi, faddeeva_eq_exp_mul_one_add_I_mul_erfi, neg_sq,
    erfi_neg, map_mul, ← exp_conj, map_neg, map_pow, map_add, map_one, map_mul, conj_I, map_neg,
    erfi_conj]
  ring

/-- Relation between `Complex.plasmaDispersionPos` and `Complex.faddeeva`:
`plasmaDispersionPos ζ = I * √(π / 2) * faddeeva (ζ / √2)`. -/
theorem plasmaDispersionPos_eq_faddeeva (ζ : ℂ) :
    plasmaDispersionPos ζ = I * (Real.sqrt (Real.pi / 2) : ℂ) * faddeeva (ζ / Real.sqrt 2) := by
  rw [plasmaDispersionPos_def, faddeeva_def, erfc_def, div_pow, csqrt_two_sq,
    show -I * (ζ / (Real.sqrt 2 : ℂ)) = -I * ζ / Real.sqrt 2 by ring,
    show -(ζ ^ 2 / 2) = -ζ ^ 2 / 2 by ring]
  ring

/-- Odd sheet reflection between `Complex.plasmaDispersionNeg` and `Complex.plasmaDispersionPos`:
`plasmaDispersionNeg ζ = -plasmaDispersionPos (-ζ)`. -/
theorem plasmaDispersionNeg_eq_neg_pos_neg (ζ : ℂ) :
    plasmaDispersionNeg ζ = -plasmaDispersionPos (-ζ) := by
  rw [plasmaDispersionNeg_def, plasmaDispersionPos_def, neg_sq,
    show -I * -ζ / (Real.sqrt 2 : ℂ) = -(-I * ζ / Real.sqrt 2) by ring, erf_neg]
  ring

/-- Plemelj–Stokes jump relation between the upper- and lower-half-plane entire sheets:
`plasmaDispersionPos ζ - plasmaDispersionNeg ζ = I * √(2π) * exp (-ζ ^ 2 / 2)`. -/
theorem plasmaDispersionPos_sub_neg (ζ : ℂ) :
    plasmaDispersionPos ζ - plasmaDispersionNeg ζ =
      I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2) := by
  rw [plasmaDispersionPos_def, plasmaDispersionNeg_def]
  have hsqrt : (2 : ℝ) * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
    calc (2 : ℝ) * Real.sqrt (Real.pi / 2)
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (Real.pi / 2) := by rw [Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (2 ^ 2 * (Real.pi / 2)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (2 * Real.pi) := by congr 1; ring
  have hcast : (Real.sqrt (2 * Real.pi) : ℂ) = 2 * (Real.sqrt (Real.pi / 2) : ℂ) := by
    rw [← hsqrt]; push_cast; ring
  rw [hcast]; ring

/-- Value of `Complex.plasmaDispersionPos` at the origin: `I * √(π / 2)`. -/
@[simp, grind =]
theorem plasmaDispersionPos_zero : plasmaDispersionPos 0 = I * Real.sqrt (Real.pi / 2) := by
  simp [plasmaDispersionPos_def]

/-- Value of `Complex.plasmaDispersionNeg` at the origin: `-I * √(π / 2)`. -/
@[simp, grind =]
theorem plasmaDispersionNeg_zero : plasmaDispersionNeg 0 = -I * Real.sqrt (Real.pi / 2) := by
  rw [plasmaDispersionNeg_eq_neg_pos_neg, neg_zero, plasmaDispersionPos_zero, neg_mul]

/-- First-order linear differential equation for `Complex.plasmaDispersionPos`:
`(d/dζ) plasmaDispersionPos ζ = -ζ * plasmaDispersionPos ζ - 1`. -/
theorem hasDerivAt_plasmaDispersionPos (ζ : ℂ) :
    HasDerivAt plasmaDispersionPos (-ζ * plasmaDispersionPos ζ - 1) ζ := by
  rw [funext plasmaDispersionPos_eq_faddeeva]
  have hlin : HasDerivAt (fun w : ℂ ↦ w / (Real.sqrt 2 : ℂ)) (1 / (Real.sqrt 2 : ℂ)) ζ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ζ).mul_const ((Real.sqrt 2 : ℂ)⁻¹)
  refine (((hasDerivAt_faddeeva (ζ / Real.sqrt 2)).comp ζ hlin).const_mul
      (I * (Real.sqrt (Real.pi / 2) : ℂ))).congr_deriv ?_
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  dsimp only
  rw [Real.sqrt_div Real.pi_pos.le, ofReal_div]
  field_simp [hpi, csqrt_two_ne_zero]
  rw [csqrt_two_sq]
  linear_combination 2 * (Real.sqrt 2 : ℂ) * I_sq

/-- `deriv` form of the differential equation for `Complex.plasmaDispersionPos`. -/
@[simp]
theorem deriv_plasmaDispersionPos :
    deriv plasmaDispersionPos = fun ζ : ℂ ↦ -ζ * plasmaDispersionPos ζ - 1 :=
  funext fun ζ ↦ (hasDerivAt_plasmaDispersionPos ζ).deriv

/-- First-order linear differential equation for `Complex.plasmaDispersionNeg`:
`(d/dζ) plasmaDispersionNeg ζ = -ζ * plasmaDispersionNeg ζ - 1`. -/
theorem hasDerivAt_plasmaDispersionNeg (ζ : ℂ) :
    HasDerivAt plasmaDispersionNeg (-ζ * plasmaDispersionNeg ζ - 1) ζ := by
  rw [funext plasmaDispersionNeg_eq_neg_pos_neg]
  refine (((hasDerivAt_plasmaDispersionPos (-ζ)).comp ζ
      (hasDerivAt_id ζ).neg).neg).congr_deriv ?_
  dsimp only; ring

/-- `deriv` form of the differential equation for `Complex.plasmaDispersionNeg`. -/
@[simp]
theorem deriv_plasmaDispersionNeg :
    deriv plasmaDispersionNeg = fun ζ : ℂ ↦ -ζ * plasmaDispersionNeg ζ - 1 :=
  funext fun ζ ↦ (hasDerivAt_plasmaDispersionNeg ζ).deriv

/-- `Complex.plasmaDispersionPos` is complex differentiable on `ℂ`. -/
theorem differentiable_plasmaDispersionPos : Differentiable ℂ plasmaDispersionPos :=
  fun ζ ↦ (hasDerivAt_plasmaDispersionPos ζ).differentiableAt

/-- `Complex.plasmaDispersionNeg` is complex differentiable on `ℂ`. -/
theorem differentiable_plasmaDispersionNeg : Differentiable ℂ plasmaDispersionNeg :=
  fun ζ ↦ (hasDerivAt_plasmaDispersionNeg ζ).differentiableAt

/-- `Complex.plasmaDispersionPos` is complex analytic at every `ζ : ℂ`. -/
theorem analyticAt_plasmaDispersionPos (ζ : ℂ) : AnalyticAt ℂ plasmaDispersionPos ζ := by
  rw [funext plasmaDispersionPos_eq_faddeeva]
  exact analyticAt_const.fun_mul ((analyticAt_faddeeva _).comp
    (analyticAt_id.fun_div analyticAt_const csqrt_two_ne_zero))

/-- `Complex.plasmaDispersionPos` is entire (`AnalyticOnNhd ℂ plasmaDispersionPos Set.univ`). -/
theorem analyticOnNhd_plasmaDispersionPos : AnalyticOnNhd ℂ plasmaDispersionPos Set.univ :=
  fun ζ _ ↦ analyticAt_plasmaDispersionPos ζ

/-- `Complex.plasmaDispersionNeg` is complex analytic at every `ζ : ℂ`. -/
theorem analyticAt_plasmaDispersionNeg (ζ : ℂ) : AnalyticAt ℂ plasmaDispersionNeg ζ := by
  rw [funext plasmaDispersionNeg_eq_neg_pos_neg]
  exact ((analyticAt_plasmaDispersionPos (-ζ)).comp analyticAt_id.neg).neg

/-- `Complex.plasmaDispersionNeg` is entire (`AnalyticOnNhd ℂ plasmaDispersionNeg Set.univ`). -/
theorem analyticOnNhd_plasmaDispersionNeg : AnalyticOnNhd ℂ plasmaDispersionNeg Set.univ :=
  fun ζ _ ↦ analyticAt_plasmaDispersionNeg ζ

/-- `Complex.plasmaDispersionPos` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_plasmaDispersionPos : Continuous plasmaDispersionPos :=
  differentiable_plasmaDispersionPos.continuous

/-- `Complex.plasmaDispersionNeg` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_plasmaDispersionNeg : Continuous plasmaDispersionNeg :=
  differentiable_plasmaDispersionNeg.continuous

/-- Schwarz reflection for `Complex.plasmaDispersionPos`:
`plasmaDispersionPos (conj ζ) = -conj (plasmaDispersionPos (-ζ))`. -/
theorem plasmaDispersionPos_conj (ζ : ℂ) :
    plasmaDispersionPos (starRingEnd ℂ ζ) = -starRingEnd ℂ (plasmaDispersionPos (-ζ)) := by
  rw [plasmaDispersionPos_eq_faddeeva, plasmaDispersionPos_eq_faddeeva,
    show starRingEnd ℂ ζ / (Real.sqrt 2 : ℂ) = starRingEnd ℂ (ζ / Real.sqrt 2) by
      rw [map_div₀, conj_ofReal],
    faddeeva_conj, neg_div, map_mul, map_mul, conj_I, conj_ofReal]
  ring

/-- Schwarz reflection for `Complex.plasmaDispersionNeg`:
`plasmaDispersionNeg (conj ζ) = -conj (plasmaDispersionNeg (-ζ))`. -/
theorem plasmaDispersionNeg_conj (ζ : ℂ) :
    plasmaDispersionNeg (starRingEnd ℂ ζ) = -starRingEnd ℂ (plasmaDispersionNeg (-ζ)) := by
  rw [plasmaDispersionNeg_eq_neg_pos_neg, plasmaDispersionNeg_eq_neg_pos_neg, neg_neg,
    ← map_neg, plasmaDispersionPos_conj, neg_neg, neg_neg, map_neg, neg_neg]

/-- Evaluation of `Complex.plasmaDispersionPos` along the imaginary axis `ζ = I * y` (`y : ℝ`):
it is purely imaginary and given by `I * √(π / 2) * exp (y ^ 2 / 2) * erfc (y / √2)`. -/
theorem plasmaDispersionPos_I_mul (y : ℝ) :
    plasmaDispersionPos (I * (y : ℂ)) =
      I * ((Real.sqrt (Real.pi / 2) * Real.exp (y ^ 2 / 2) *
        TauCeti.Real.erfc (y / Real.sqrt 2) : ℝ) : ℂ) := by
  rw [plasmaDispersionPos_def,
    show -(I * (y : ℂ)) ^ 2 / 2 = ((y ^ 2 / 2 : ℝ) : ℂ) by rw [mul_pow, I_sq]; push_cast; ring,
    show -I * (I * (y : ℂ)) / (Real.sqrt 2 : ℂ) = ((y / Real.sqrt 2 : ℝ) : ℂ) by
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, ofReal_div],
    ← erfc_def, erfc_ofReal, ← ofReal_exp, ofReal_mul, ofReal_mul]
  ring

/-- `Complex.plasmaDispersionPos` has zero real part along the imaginary axis. -/
@[simp]
theorem re_plasmaDispersionPos_I_mul (y : ℝ) : (plasmaDispersionPos (I * (y : ℂ))).re = 0 := by
  rw [plasmaDispersionPos_I_mul, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

/-! ### Fourier–Laplace integral and upper/lower half-plane Cauchy–Gaussian representations -/

/-- Global Fourier–Laplace half-line integral representation of `Complex.plasmaDispersionPos`:
`plasmaDispersionPos ζ = I * ∫ t in Set.Ioi 0, exp (-t ^ 2 / 2 + I * ζ * t)` for all `ζ : ℂ`. -/
theorem plasmaDispersionPos_eq_integral_Ioi (ζ : ℂ) :
    plasmaDispersionPos ζ =
      I * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)) := by
  let z : ℂ := -I * ζ / Real.sqrt 2
  have hb : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hchg := integral_comp_mul_left_Ioi (fun s : ℝ ↦ Complex.exp (-(z + (s : ℂ)) ^ 2)) 0 hb
  rw [mul_zero, inv_inv] at hchg
  have hscale : ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(z + (s : ℂ)) ^ 2) =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (((Real.sqrt 2)⁻¹ * t : ℝ) : ℂ)) ^ 2) := by
    have h := congr_arg (fun w : ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) * w) hchg
    rw [real_smul, ← mul_assoc, inv_mul_cancel₀ csqrt_two_ne_zero, one_mul] at h
    exact h.symm
  have hexp_eq : ∀ t : ℝ, Complex.exp (-(z + (((Real.sqrt 2)⁻¹ * t : ℝ) : ℂ)) ^ 2) =
      Complex.exp (ζ ^ 2 / 2) * Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)) := fun t ↦ by
    rw [← Complex.exp_add]; congr 1; dsimp only [z]; rw [ofReal_mul, ofReal_inv]
    field_simp [csqrt_two_ne_zero]; rw [csqrt_two_sq]
    linear_combination -2 * ζ ^ 2 * I_sq
  rw [plasmaDispersionPos_def, ← erfc_def, show -I * ζ / (Real.sqrt 2 : ℂ) = z from rfl,
    erfc_eq_integral_Ioi z, hscale]
  simp_rw [hexp_eq, MeasureTheory.integral_const_mul]
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_cancel : Complex.exp (-ζ ^ 2 / 2) * Complex.exp (ζ ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add, show -ζ ^ 2 / 2 + ζ ^ 2 / 2 = 0 by ring, Complex.exp_zero]
  have hpref : (Real.sqrt (Real.pi / 2) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) *
      ((Real.sqrt 2 : ℂ))⁻¹ = 1 := by
    rw [Real.sqrt_div Real.pi_pos.le, ofReal_div]
    field_simp [hpi, csqrt_two_ne_zero]; exact csqrt_two_sq.symm
  calc
    I * (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-ζ ^ 2 / 2) *
        ((2 / Real.sqrt Real.pi : ℂ) * (((Real.sqrt 2 : ℂ))⁻¹ * (Complex.exp (ζ ^ 2 / 2) *
          ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)))))
      = I * ((Real.sqrt (Real.pi / 2) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) *
          ((Real.sqrt 2 : ℂ))⁻¹) * (Complex.exp (-ζ ^ 2 / 2) * Complex.exp (ζ ^ 2 / 2)) *
          ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)) := by ring
    _ = I * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)) := by
          rw [hpref, hexp_cancel, mul_one, mul_one]

/-- `Complex.plasmaDispersion` is odd on `ℂ`: `plasmaDispersion (-ζ) = -plasmaDispersion ζ`. -/
theorem plasmaDispersion_neg (ζ : ℂ) : plasmaDispersion (-ζ) = -plasmaDispersion ζ := by
  have hchg := Measure.integral_comp_mul_left
    (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - -ζ)) (-1)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hchg
  rw [plasmaDispersion_def, plasmaDispersion_def, ← hchg]
  have hfun : (fun v : ℝ ↦ (Real.exp (-(-v) ^ 2 / 2) : ℂ) / (((-v : ℝ) : ℂ) - -ζ)) =
      fun v : ℝ ↦ -((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) := funext fun v ↦ by
    rw [neg_sq, ofReal_neg, show -(v : ℂ) - -ζ = -((v : ℂ) - ζ) by ring, div_neg]
  rw [hfun, integral_neg, mul_neg]

private lemma sub_ne_zero_of_im_ne_zero {ζ : ℂ} (hζ : ζ.im ≠ 0) (v : ℝ) : (v : ℂ) - ζ ≠ 0 :=
  fun h ↦ hζ (by simpa using congr_arg Complex.im h)

private lemma norm_sub_ge_abs_im (ζ : ℂ) (v : ℝ) : |ζ.im| ≤ ‖(v : ℂ) - ζ‖ := by
  simpa using Complex.abs_im_le_norm ((v : ℂ) - ζ)

private lemma integrable_gauss_div_sub {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    Integrable (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) := by
  have him : 0 < |ζ.im| := abs_pos.mpr hζ
  have hgauss : Integrable (fun v : ℝ ↦ |ζ.im|⁻¹ * Real.exp (-v ^ 2 / 2)) :=
    ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul |ζ.im|⁻¹).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; congr 2; ring)
  have hcont : Continuous (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) :=
    Continuous.div (by fun_prop) (by fun_prop) (sub_ne_zero_of_im_ne_zero hζ)
  refine hgauss.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_div, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le him (norm_sub_ge_abs_im ζ v)

private lemma inv_sub_eq_laplace_Ioi {ζ : ℂ} (hζ : 0 < ζ.im) (v : ℝ) :
    ((v : ℂ) - ζ)⁻¹ =
      I * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-I * ((v : ℂ) - ζ) * (t : ℂ)) := by
  let w : ℂ := (v : ℂ) - ζ
  have hw : w ≠ 0 := sub_ne_zero_of_im_ne_zero hζ.ne' v
  let F : ℝ → ℂ := fun t ↦ I * w⁻¹ * Complex.exp (-I * w * (t : ℂ))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-I * w * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ -I * w * (u : ℂ)) (-I * w) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * w)
    refine ((hlin.cexp).const_mul (I * w⁻¹)).congr_deriv ?_
    calc
      I * w⁻¹ * (Complex.exp (-I * w * (t : ℂ)) * (-I * w))
        = -(I * I) * (w⁻¹ * w) * Complex.exp (-I * w * (t : ℂ)) := by ring
      _ = Complex.exp (-I * w * (t : ℂ)) := by
            rw [I_mul_I, neg_neg, one_mul, inv_mul_cancel₀ hw, one_mul]
  have hre : ∀ t : ℝ, (-I * w * (t : ℂ)).re = -ζ.im * t := fun t ↦ by
    dsimp only [w]; simp [Complex.mul_re, Complex.mul_im]
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-I * w * (t : ℂ))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hζ) 0).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [Complex.norm_exp, hre t])
  have htop : Tendsto F atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-ζ.im * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hζ) tendsto_id)
    have hnorm0 : Tendsto (fun t : ℝ ↦ Complex.exp (-I * w * (t : ℂ))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun t ↦ by rw [Complex.norm_exp, hre t]) hexp0
    simpa [F] using hnorm0.const_mul (I * w⁻¹)
  rw [show ((v : ℂ) - ζ) = w from rfl,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  simp only [F, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, mul_neg]
  rw [show -(I * (I * w⁻¹)) = -(I * I) * w⁻¹ by ring, I_mul_I, neg_neg, one_mul]

/-- In the open upper half-plane `0 < ζ.im`, the Cauchy–Gaussian integral `Complex.plasmaDispersion`
agrees with the entire function `Complex.plasmaDispersionPos`. -/
theorem plasmaDispersion_eq_pos_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    plasmaDispersion ζ = plasmaDispersionPos ζ := by
  let K : ℝ → ℝ → ℂ := fun v t ↦
    (Real.exp (-v ^ 2 / 2) : ℂ) * Complex.exp (-I * ((v : ℂ) - ζ) * (t : ℂ))
  have hK_norm : ∀ v t : ℝ, ‖K v t‖ = Real.exp (-v ^ 2 / 2) * Real.exp (-ζ.im * t) := fun v t ↦ by
    dsimp only [K]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    congr 2; simp [Complex.mul_re, Complex.mul_im]
  have h_v : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) volume :=
    (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; congr 1; ring)
  have h_t : Integrable (fun t : ℝ ↦ Real.exp (-ζ.im * t)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hζ) 0
  have hK_int : Integrable (Function.uncurry K)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (h_v.mul_prod h_t).mono' (by dsimp only [Function.uncurry_def, K]; fun_prop :
      Continuous (Function.uncurry K)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (hK_norm p.1 p.2).le)
  have hinner_v : ∀ t : ℝ, ∫ v : ℝ, K v t =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)) := fun t ↦ by
    have hrew : (fun v : ℝ ↦ K v t) = fun v : ℝ ↦
        Complex.exp (I * ζ * (t : ℂ)) *
          (Complex.exp (I * (-t : ℂ) * (v : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (v : ℂ) ^ 2)) := by
      funext v; dsimp only [K]
      rw [ofReal_exp, ofReal_div, ofReal_neg, ofReal_pow, ofReal_ofNat, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hrew, MeasureTheory.integral_const_mul,
      fourierIntegral_gaussian (by norm_num : 0 < (1 / 2 : ℂ).re) (-t : ℂ)]
    have hc : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    rw [hc, show -(-t : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = -(t : ℂ) ^ 2 / 2 by ring,
      show Complex.exp (I * ζ * (t : ℂ)) *
          ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi) : ℂ) *
          (Complex.exp (-(t : ℂ) ^ 2 / 2) * Complex.exp (I * ζ * (t : ℂ))) by ring,
      ← Complex.exp_add]
  have hpt : (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)) =
      fun v : ℝ ↦ I * ∫ t in Set.Ioi (0 : ℝ), K v t := funext fun v ↦ by
    rw [div_eq_mul_inv, inv_sub_eq_laplace_Ioi hζ v, ← mul_left_comm,
      ← MeasureTheory.integral_const_mul]
  rw [plasmaDispersion_def, hpt, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_integral_swap hK_int, plasmaDispersionPos_eq_integral_Ioi]
  simp_rw [hinner_v, MeasureTheory.integral_const_mul]
  have h2pi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [h2pi]

/-- In the open lower half-plane `ζ.im < 0`, the Cauchy–Gaussian integral `Complex.plasmaDispersion`
agrees with the entire function `Complex.plasmaDispersionNeg`. -/
theorem plasmaDispersion_eq_neg_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    plasmaDispersion ζ = plasmaDispersionNeg ζ := by
  have h := plasmaDispersion_eq_pos_of_im_pos (ζ := -ζ) (by simpa using neg_pos.mpr hζ)
  rw [plasmaDispersion_neg] at h
  rw [plasmaDispersionNeg_eq_neg_pos_neg, ← h, neg_neg]

/-- Upper-half-plane Cauchy–Gaussian integral representation of `Complex.faddeeva`: for `0 < ζ.im`,
`faddeeva ζ = (I / π) * ∫ s : ℝ, exp (-s ^ 2) / (ζ - s)`. -/
theorem faddeeva_eq_integral_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    faddeeva ζ = (I / Real.pi : ℂ) * ∫ s : ℝ, (Real.exp (-s ^ 2) : ℂ) / (ζ - (s : ℂ)) := by
  let ξ : ℂ := (Real.sqrt 2 : ℂ) * ζ
  have hξ_im : 0 < ξ.im := by
    dsimp only [ξ]; rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_pos (Real.sqrt_pos.mpr two_pos) hζ
  have hrel := plasmaDispersionPos_eq_faddeeva ξ
  rw [show ξ / (Real.sqrt 2 : ℂ) = ζ from mul_div_cancel_left₀ ζ csqrt_two_ne_zero,
    ← plasmaDispersion_eq_pos_of_im_pos hξ_im, plasmaDispersion_def] at hrel
  have hchg := Measure.integral_comp_mul_left
    (fun v : ℝ ↦ (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ξ)) (Real.sqrt 2)
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [abs_of_pos (inv_pos.mpr h2pos), real_smul] at hchg
  have hfun : (fun s : ℝ ↦ (Real.exp (-(Real.sqrt 2 * s) ^ 2 / 2) : ℂ) /
        (((Real.sqrt 2 * s : ℝ) : ℂ) - ξ)) =
      fun s : ℝ ↦ -(((Real.sqrt 2 : ℂ))⁻¹ * ((Real.exp (-s ^ 2) : ℂ) / (ζ - (s : ℂ)))) := by
    funext s; dsimp only [ξ]
    rw [show -(Real.sqrt 2 * s) ^ 2 / 2 = -s ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring,
      ofReal_mul, show (Real.sqrt 2 : ℂ) * (s : ℂ) - (Real.sqrt 2 : ℂ) * ζ =
        -(Real.sqrt 2 : ℂ) * (ζ - (s : ℂ)) by ring]
    field_simp [csqrt_two_ne_zero]
  rw [hfun, integral_neg, MeasureTheory.integral_const_mul] at hchg
  have hscale : ∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ξ) =
      -∫ s : ℝ, (Real.exp (-s ^ 2) : ℂ) / (ζ - (s : ℂ)) := by
    have hmul := congr_arg (fun w : ℂ ↦ (Real.sqrt 2 : ℂ) * w) hchg
    rw [ofReal_inv, mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ csqrt_two_ne_zero,
      one_mul, one_mul] at hmul
    exact hmul.symm
  rw [hscale] at hrel
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod : (Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity),
      show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
  have hsolve : I * (Real.pi : ℂ) * faddeeva ζ =
      -∫ s : ℝ, (Real.exp (-s ^ 2) : ℂ) / (ζ - (s : ℂ)) := by
    rw [← hprod, show I * ((Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) *
        faddeeva ζ = (Real.sqrt (2 * Real.pi) : ℂ) *
          (I * (Real.sqrt (Real.pi / 2) : ℂ) * faddeeva ζ) by ring, ← hrel]
    field_simp [h2pi]
  calc
    faddeeva ζ = (-I / Real.pi : ℂ) * (I * (Real.pi : ℂ) * faddeeva ζ) := by
      field_simp [hpi, I_ne_zero]; rw [I_sq]; ring
    _ = (I / Real.pi : ℂ) * ∫ s : ℝ, (Real.exp (-s ^ 2) : ℂ) / (ζ - (s : ℂ)) := by
      rw [hsolve]; ring

private lemma plasmaDispersion_eventuallyEq_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    plasmaDispersion =ᶠ[𝓝 ζ] plasmaDispersionPos :=
  Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ)
    fun _ hw ↦ plasmaDispersion_eq_pos_of_im_pos hw

private lemma plasmaDispersion_eventuallyEq_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    plasmaDispersion =ᶠ[𝓝 ζ] plasmaDispersionNeg :=
  Filter.eventually_of_mem ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hζ)
    fun _ hw ↦ plasmaDispersion_eq_neg_of_im_neg hw

/-- First-order differential equation for `Complex.plasmaDispersion` off the real axis:
for `ζ.im ≠ 0`, `(d/dζ) plasmaDispersion ζ = -ζ * plasmaDispersion ζ - 1`. -/
theorem hasDerivAt_plasmaDispersion {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    HasDerivAt plasmaDispersion (-ζ * plasmaDispersion ζ - 1) ζ := by
  rcases lt_or_gt_of_ne hζ with hneg | hpos
  · rw [plasmaDispersion_eq_neg_of_im_neg hneg]
    exact (hasDerivAt_plasmaDispersionNeg ζ).congr_of_eventuallyEq
      (plasmaDispersion_eventuallyEq_neg hneg)
  · rw [plasmaDispersion_eq_pos_of_im_pos hpos]
    exact (hasDerivAt_plasmaDispersionPos ζ).congr_of_eventuallyEq
      (plasmaDispersion_eventuallyEq_pos hpos)

/-- `Complex.plasmaDispersion` is complex analytic at every point off the real axis (`ζ.im ≠ 0`). -/
theorem analyticAt_plasmaDispersion {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    AnalyticAt ℂ plasmaDispersion ζ := by
  rcases lt_or_gt_of_ne hζ with hneg | hpos
  · exact (analyticAt_plasmaDispersionNeg ζ).congr (plasmaDispersion_eventuallyEq_neg hneg).symm
  · exact (analyticAt_plasmaDispersionPos ζ).congr (plasmaDispersion_eventuallyEq_pos hpos).symm

/-! ### Modulus bounds, Herglotz–Nevanlinna mapping, real-axis values, and one-sided limits -/

/-- Uniform upper-half-plane modulus bound for `Complex.plasmaDispersionPos`:
for `0 ≤ ζ.im`, `‖plasmaDispersionPos ζ‖ ≤ √(π / 2)`. -/
theorem norm_plasmaDispersionPos_le_of_im_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ‖plasmaDispersionPos ζ‖ ≤ Real.sqrt (Real.pi / 2) := by
  rw [plasmaDispersionPos_eq_integral_Ioi ζ, norm_mul, norm_I, one_mul]
  have hnorm_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ))‖ ≤ Real.exp (-(1 / 2) * t ^ 2) := by
    intro t ht
    rw [Complex.norm_exp]
    have ht2 : ((t : ℂ) ^ 2).re = t ^ 2 := by rw [← ofReal_pow, ofReal_re]
    have hre : (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ)).re = -(1 / 2) * t ^ 2 - ζ.im * t := by
      simp [ht2, Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    exact Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hζ ht.le))
  have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hint_f : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2 / 2 + I * ζ * (t : ℂ))) (Set.Ioi 0) := by
    refine hint_dom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnorm_le t ht
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * t ^ 2) = Real.sqrt (Real.pi / 2) := by
    calc
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * t ^ 2)
        = Real.sqrt (Real.pi / (1 / 2)) / 2 := integral_gaussian_Ioi (1 / 2)
      _ = Real.sqrt (2 * Real.pi) / Real.sqrt 4 := by
            rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (Real.pi / 2) := by
            rw [← Real.sqrt_div (by positivity), show 2 * Real.pi / 4 = Real.pi / 2 by ring]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ((MeasureTheory.integral_mono_ae
    hint_f.norm hint_dom ?_).trans_eq hval)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnorm_le t ht

/-- Uniform lower-half-plane modulus bound for `Complex.plasmaDispersionNeg`:
for `ζ.im ≤ 0`, `‖plasmaDispersionNeg ζ‖ ≤ √(π / 2)`. -/
theorem norm_plasmaDispersionNeg_le_of_im_nonpos {ζ : ℂ} (hζ : ζ.im ≤ 0) :
    ‖plasmaDispersionNeg ζ‖ ≤ Real.sqrt (Real.pi / 2) := by
  rw [plasmaDispersionNeg_eq_neg_pos_neg, norm_neg]
  exact norm_plasmaDispersionPos_le_of_im_nonneg (by simpa using neg_nonneg.mpr hζ)

/-- Uniform modulus bound for `Complex.plasmaDispersion` off the real axis:
for `ζ.im ≠ 0`, `‖plasmaDispersion ζ‖ ≤ √(π / 2)`. -/
theorem norm_plasmaDispersion_le {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    ‖plasmaDispersion ζ‖ ≤ Real.sqrt (Real.pi / 2) := by
  rcases lt_or_gt_of_ne hζ with hneg | hpos
  · rw [plasmaDispersion_eq_neg_of_im_neg hneg]
    exact norm_plasmaDispersionNeg_le_of_im_nonpos hneg.le
  · rw [plasmaDispersion_eq_pos_of_im_pos hpos]
    exact norm_plasmaDispersionPos_le_of_im_nonneg hpos.le

/-- Herglotz–Nevanlinna upper-half-plane preservation: if `0 < ζ.im`, then
`0 < (plasmaDispersion ζ).im`. -/
theorem im_plasmaDispersion_pos {ζ : ℂ} (hζ : 0 < ζ.im) : 0 < (plasmaDispersion ζ).im := by
  rw [plasmaDispersion_def,
    show (1 / Real.sqrt (2 * Real.pi) : ℂ) = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) by
      push_cast; rfl,
    mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  refine mul_pos (by positivity) ?_
  have hint := integrable_gauss_div_sub hζ.ne'
  have him_comm := (Complex.imCLM.integral_comp_comm hint).symm
  simp_rw [Complex.imCLM_apply] at him_comm
  rw [him_comm]
  let g : ℝ → ℝ := fun v ↦ ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).im
  have hg_pos : ∀ v : ℝ, 0 < g v := fun v ↦ by
    dsimp only [g]
    rw [Complex.div_im, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub, Complex.sub_im,
      ofReal_im, zero_sub, mul_neg, neg_div, neg_neg]
    exact div_pos (mul_pos (Real.exp_pos _) hζ)
      (Complex.normSq_pos.mpr (sub_ne_zero_of_im_ne_zero hζ.ne' v))
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun v ↦ (hg_pos v).ne'
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun v ↦ (hg_pos v).le) (Complex.imCLM.integrable_comp hint),
    hsupp]
  simp

/-- Principal argument bound in the open upper half-plane: if `0 < ζ.im`, then
`0 < (plasmaDispersion ζ).arg ∧ (plasmaDispersion ζ).arg < π`. -/
theorem arg_plasmaDispersion_mem_Ioo_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    0 < (plasmaDispersion ζ).arg ∧ (plasmaDispersion ζ).arg < Real.pi := by
  have him := im_plasmaDispersion_pos hζ
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦
    him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

/-- Lower-half-plane preservation: if `ζ.im < 0`, then `(plasmaDispersion ζ).im < 0`. -/
theorem im_plasmaDispersion_neg {ζ : ℂ} (hζ : ζ.im < 0) : (plasmaDispersion ζ).im < 0 := by
  have him := im_plasmaDispersion_pos (ζ := -ζ) (by simpa using neg_pos.mpr hζ)
  rw [plasmaDispersion_neg, neg_im] at him; linarith

/-- Principal argument bound in the open lower half-plane: if `ζ.im < 0`, then
`-π < (plasmaDispersion ζ).arg ∧ (plasmaDispersion ζ).arg < 0`. -/
theorem arg_plasmaDispersion_mem_Ioo_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    -Real.pi < (plasmaDispersion ζ).arg ∧ (plasmaDispersion ζ).arg < 0 :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr (im_plasmaDispersion_neg hζ)⟩

/-- Real-axis decomposition of `Complex.plasmaDispersionPos` into Dawson/imaginary-error real part
and Gaussian imaginary part. -/
theorem plasmaDispersionPos_ofReal (x : ℝ) :
    plasmaDispersionPos (x : ℂ) =
      ((-Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) *
          Real.erfi (x / Real.sqrt 2) : ℝ) : ℂ) +
        I * ((Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  rw [plasmaDispersionPos_def,
    show -I * (x : ℂ) / (Real.sqrt 2 : ℂ) = -(I * ((x / Real.sqrt 2 : ℝ) : ℂ)) by
      rw [ofReal_div]; ring,
    erf_neg, erf_I_mul, erfi_ofReal,
    show -(x : ℂ) ^ 2 / 2 = ((-x ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    ofReal_mul, ofReal_mul, ofReal_mul, ofReal_neg]
  linear_combination (Real.sqrt (Real.pi / 2) : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) *
    (Real.erfi (x / Real.sqrt 2) : ℂ) * I_sq

/-- Real part of `Complex.plasmaDispersionPos` on the real axis:
`-√(π / 2) * exp (-x ^ 2 / 2) * Real.erfi (x / √2)`. -/
theorem re_plasmaDispersionPos_ofReal (x : ℝ) :
    (plasmaDispersionPos (x : ℂ)).re =
      -Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) * Real.erfi (x / Real.sqrt 2) := by
  rw [plasmaDispersionPos_ofReal, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Imaginary part of `Complex.plasmaDispersionPos` on the real axis:
`√(π / 2) * exp (-x ^ 2 / 2)`. -/
theorem im_plasmaDispersionPos_ofReal (x : ℝ) :
    (plasmaDispersionPos (x : ℂ)).im = Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [plasmaDispersionPos_ofReal, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Real part of `Complex.plasmaDispersionNeg` on the real axis:
`-√(π / 2) * exp (-x ^ 2 / 2) * Real.erfi (x / √2)`. -/
theorem re_plasmaDispersionNeg_ofReal (x : ℝ) :
    (plasmaDispersionNeg (x : ℂ)).re =
      -Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) * Real.erfi (x / Real.sqrt 2) := by
  rw [plasmaDispersionNeg_eq_neg_pos_neg, ← ofReal_neg, neg_re, re_plasmaDispersionPos_ofReal,
    neg_sq, show -x / Real.sqrt 2 = -(x / Real.sqrt 2) by ring, Real.erfi_neg]
  ring

/-- Imaginary part of `Complex.plasmaDispersionNeg` on the real axis:
`-√(π / 2) * exp (-x ^ 2 / 2)`. -/
theorem im_plasmaDispersionNeg_ofReal (x : ℝ) :
    (plasmaDispersionNeg (x : ℂ)).im = -Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [plasmaDispersionNeg_eq_neg_pos_neg, ← ofReal_neg, neg_im, im_plasmaDispersionPos_ofReal,
    neg_sq, neg_mul]

/-- Upper-half-plane limit of `Complex.plasmaDispersion` at the origin:
`lim_{ζ → 0, Im ζ > 0} plasmaDispersion ζ = I * √(π / 2)`. -/
theorem tendsto_plasmaDispersion_nhdsWithin_im_pos_zero :
    Tendsto plasmaDispersion (𝓝[{ζ : ℂ | 0 < ζ.im}] 0) (𝓝 (I * Real.sqrt (Real.pi / 2))) := by
  have hcont := (continuous_plasmaDispersionPos.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {ζ : ℂ | 0 < ζ.im}))
  rw [plasmaDispersionPos_zero] at hcont
  exact hcont.congr' (eventually_nhdsWithin_of_forall fun _ hζ ↦
    (plasmaDispersion_eq_pos_of_im_pos hζ).symm)

/-- Lower-half-plane limit of `Complex.plasmaDispersion` at the origin:
`lim_{ζ → 0, Im ζ < 0} plasmaDispersion ζ = -I * √(π / 2)`. -/
theorem tendsto_plasmaDispersion_nhdsWithin_im_neg_zero :
    Tendsto plasmaDispersion (𝓝[{ζ : ℂ | ζ.im < 0}] 0) (𝓝 (-I * Real.sqrt (Real.pi / 2))) := by
  have hcont := (continuous_plasmaDispersionNeg.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {ζ : ℂ | ζ.im < 0}))
  rw [plasmaDispersionNeg_zero] at hcont
  exact hcont.congr' (eventually_nhdsWithin_of_forall fun _ hζ ↦
    (plasmaDispersion_eq_neg_of_im_neg hζ).symm)

/-! ### Higher derivatives via Hermite polynomials and polynomial Cauchy–Gaussian identities -/

/-- Auxiliary integer polynomial sequence `p_n ∈ ℤ[X]` governing the inhomogeneous polynomial part
of the `n`-th derivative of `Complex.plasmaDispersionPos`:
`p_0 = 0` and `p_{n+1} = p_n' - (-1)^n * hermite n`. -/
@[expose]
def plasmaDispersionPolyP : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 => Polynomial.derivative (plasmaDispersionPolyP n) - (-1) ^ n * Polynomial.hermite n

/-- Base value `plasmaDispersionPolyP 0 = 0`. -/
@[simp, grind =]
theorem plasmaDispersionPolyP_zero : plasmaDispersionPolyP 0 = 0 := rfl

/-- Step recurrence for `Complex.plasmaDispersionPolyP`. -/
@[simp, grind =]
theorem plasmaDispersionPolyP_succ (n : ℕ) :
    plasmaDispersionPolyP (n + 1) =
      Polynomial.derivative (plasmaDispersionPolyP n) - (-1) ^ n * Polynomial.hermite n := rfl

private lemma iteratedDeriv_of_ode {f : ℂ → ℂ}
    (hf : ∀ ζ : ℂ, HasDerivAt f (-ζ * f ζ - 1) ζ) (n : ℕ) (ζ : ℂ) :
    iteratedDeriv n f ζ =
      Polynomial.aeval ζ (plasmaDispersionPolyP n) +
        (-1 : ℂ) ^ n * Polynomial.aeval ζ (Polynomial.hermite n) * f ζ := by
  induction n generalizing ζ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hp : HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w (plasmaDispersionPolyP n))
        (Polynomial.aeval ζ (Polynomial.derivative (plasmaDispersionPolyP n))) ζ :=
      (plasmaDispersionPolyP n).hasDerivAt_aeval ζ
    have hh : HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w (Polynomial.hermite n))
        (Polynomial.aeval ζ (Polynomial.derivative (Polynomial.hermite n))) ζ :=
      (Polynomial.hermite n).hasDerivAt_aeval ζ
    have hprod := (hh.fun_mul (hf ζ)).const_mul ((-1 : ℂ) ^ n)
    have hsum : HasDerivAt
        (fun w : ℂ ↦ Polynomial.aeval w (plasmaDispersionPolyP n) +
          (-1 : ℂ) ^ n * Polynomial.aeval w (Polynomial.hermite n) * f w)
        (Polynomial.aeval ζ (Polynomial.derivative (plasmaDispersionPolyP n)) +
          (-1 : ℂ) ^ n * (Polynomial.aeval ζ (Polynomial.derivative (Polynomial.hermite n)) * f ζ +
            Polynomial.aeval ζ (Polynomial.hermite n) * (-ζ * f ζ - 1))) ζ := by
      simpa only [mul_assoc] using hp.fun_add hprod
    rw [hsum.deriv, plasmaDispersionPolyP_succ, Polynomial.hermite_succ, map_sub, map_sub,
      map_mul, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X, pow_succ]
    ring

/-- Closed formula for all higher derivatives of `Complex.plasmaDispersionPos` in terms of
`Complex.plasmaDispersionPolyP` and probabilists' Hermite polynomials `Polynomial.hermite`. -/
theorem iteratedDeriv_plasmaDispersionPos (n : ℕ) (ζ : ℂ) :
    iteratedDeriv n plasmaDispersionPos ζ =
      Polynomial.aeval ζ (plasmaDispersionPolyP n) +
        (-1 : ℂ) ^ n * Polynomial.aeval ζ (Polynomial.hermite n) * plasmaDispersionPos ζ :=
  iteratedDeriv_of_ode hasDerivAt_plasmaDispersionPos n ζ

/-- Closed formula for all higher derivatives of `Complex.plasmaDispersionNeg`. -/
theorem iteratedDeriv_plasmaDispersionNeg (n : ℕ) (ζ : ℂ) :
    iteratedDeriv n plasmaDispersionNeg ζ =
      Polynomial.aeval ζ (plasmaDispersionPolyP n) +
        (-1 : ℂ) ^ n * Polynomial.aeval ζ (Polynomial.hermite n) * plasmaDispersionNeg ζ :=
  iteratedDeriv_of_ode hasDerivAt_plasmaDispersionNeg n ζ

/-- Closed formula for all higher derivatives of `Complex.plasmaDispersion` off the real axis. -/
theorem iteratedDeriv_plasmaDispersion {ζ : ℂ} (hζ : ζ.im ≠ 0) (n : ℕ) :
    iteratedDeriv n plasmaDispersion ζ =
      Polynomial.aeval ζ (plasmaDispersionPolyP n) +
        (-1 : ℂ) ^ n * Polynomial.aeval ζ (Polynomial.hermite n) * plasmaDispersion ζ := by
  rcases lt_or_gt_of_ne hζ with hneg | hpos
  · rw [(plasmaDispersion_eventuallyEq_neg hneg).iteratedDeriv_eq,
      iteratedDeriv_plasmaDispersionNeg, plasmaDispersion_eq_neg_of_im_neg hneg]
  · rw [(plasmaDispersion_eventuallyEq_pos hpos).iteratedDeriv_eq,
      iteratedDeriv_plasmaDispersionPos, plasmaDispersion_eq_pos_of_im_pos hpos]

/-- Explicit first derivative formula:
`iteratedDeriv 1 plasmaDispersionPos ζ = -1 - ζ * plasmaDispersionPos ζ`. -/
theorem iteratedDeriv_one_plasmaDispersionPos (ζ : ℂ) :
    iteratedDeriv 1 plasmaDispersionPos ζ = -1 - ζ * plasmaDispersionPos ζ := by
  rw [iteratedDeriv_one, deriv_plasmaDispersionPos]; ring

/-- Explicit second derivative formula:
`iteratedDeriv 2 plasmaDispersionPos ζ = ζ + (ζ ^ 2 - 1) * plasmaDispersionPos ζ`. -/
theorem iteratedDeriv_two_plasmaDispersionPos (ζ : ℂ) :
    iteratedDeriv 2 plasmaDispersionPos ζ = ζ + (ζ ^ 2 - 1) * plasmaDispersionPos ζ := by
  have hp : plasmaDispersionPolyP 2 = Polynomial.X := by
    simp [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
  have hh : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    simp [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, sq]
  rw [iteratedDeriv_plasmaDispersionPos 2 ζ, hp, hh]
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]; ring

/-- Explicit third derivative formula:
`iteratedDeriv 3 plasmaDispersionPos ζ = (2 - ζ ^ 2) - (ζ ^ 3 - 3 * ζ) * plasmaDispersionPos ζ`. -/
theorem iteratedDeriv_three_plasmaDispersionPos (ζ : ℂ) :
    iteratedDeriv 3 plasmaDispersionPos ζ =
      (2 - ζ ^ 2) - (ζ ^ 3 - 3 * ζ) * plasmaDispersionPos ζ := by
  have hp : plasmaDispersionPolyP 3 = 2 - Polynomial.X ^ 2 := by
    simp [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
    ring
  have hh : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    simp [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
    ring
  rw [iteratedDeriv_plasmaDispersionPos 3 ζ, hp, hh]
  simp only [map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; ring

/-- Explicit fourth derivative formula:
`iteratedDeriv 4 plasmaDispersionPos ζ =`
`(ζ ^ 3 - 5 * ζ) + (ζ ^ 4 - 6 * ζ ^ 2 + 3) * plasmaDispersionPos ζ`. -/
theorem iteratedDeriv_four_plasmaDispersionPos (ζ : ℂ) :
    iteratedDeriv 4 plasmaDispersionPos ζ =
      (ζ ^ 3 - 5 * ζ) + (ζ ^ 4 - 6 * ζ ^ 2 + 3) * plasmaDispersionPos ζ := by
  have hp : plasmaDispersionPolyP 4 = Polynomial.X ^ 3 - 5 * Polynomial.X := by
    simp [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
      show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
    ring
  have hh : Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
    simp [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
      show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
    ring
  rw [iteratedDeriv_plasmaDispersionPos 4 ζ, hp, hh]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; ring

private lemma ofReal_aeval_int (P : Polynomial ℤ) (w : ℝ) :
    ((Polynomial.aeval w P : ℝ) : ℂ) = Polynomial.aeval (w : ℂ) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

private lemma integrable_pow_mul_gauss (k : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ k * Real.exp (-w ^ 2 / 2)) :=
  (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr
    (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [Real.rpow_natCast]; congr 2; ring)

private lemma integrable_aeval_mul_gauss (P : Polynomial ℤ) :
    Integrable (fun w : ℝ ↦ Polynomial.aeval w P * Real.exp (-w ^ 2 / 2)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [Pi.add_apply]; rw [map_add, add_mul])
  | monomial k a =>
    exact ((integrable_pow_mul_gauss k).const_mul (a : ℝ)).congr
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [Polynomial.aeval_monomial, eq_intCast, mul_assoc])

private lemma integrable_aeval_gauss_div_sub {ζ : ℂ} (hζ : ζ.im ≠ 0) (P : Polynomial ℤ) :
    Integrable (fun w : ℝ ↦
      Polynomial.aeval (w : ℂ) P * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) := by
  have him : 0 < |ζ.im| := abs_pos.mpr hζ
  have hdom := (integrable_aeval_mul_gauss P).norm.const_mul |ζ.im|⁻¹
  have hcont : Continuous (fun w : ℝ ↦
      Polynomial.aeval (w : ℂ) P * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) :=
    Continuous.div (by fun_prop) (by fun_prop) (sub_ne_zero_of_im_ne_zero hζ)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [← ofReal_aeval_int, ← ofReal_mul, norm_div, norm_real, Real.norm_eq_abs,
    mul_comm |ζ.im|⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) him (norm_sub_ge_abs_im ζ w)

/-- Monomial Cauchy–Gaussian reduction off the real axis (`ζ.im ≠ 0`):
`(1 / √(2π)) * ∫ w, w^n * exp(-w^2 / 2) / (w - ζ) =`
`ζ^n * plasmaDispersion ζ + ∑_{j < n} ((1 / √(2π)) * ∫ w, w^{n - 1 - j} * exp(-w^2 / 2)) * ζ^j`. -/
theorem integral_pow_mul_gauss_div_sub {ζ : ℂ} (hζ : ζ.im ≠ 0) (n : ℕ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
      ∫ w : ℝ, (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) =
    ζ ^ n * plasmaDispersion ζ +
      ∑ j ∈ Finset.range n,
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) *
          ∫ w : ℝ, w ^ (n - 1 - j) * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) * ζ ^ j := by
  induction n with
  | zero => simp [plasmaDispersion_def]
  | succ n ih =>
    have hsplit : ∀ w : ℝ, (w : ℂ) ^ (n + 1) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) =
        ((w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) +
          ζ * ((w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) := fun w ↦ by
      have hsub := sub_ne_zero_of_im_ne_zero hζ w
      push_cast; field_simp [hsub]; ring
    have hint1 : Integrable (fun w : ℝ ↦ ((w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.integrable_comp (integrable_pow_mul_gauss n)
    have hint_n : Integrable (fun w : ℝ ↦
        (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) := by
      simpa using integrable_aeval_gauss_div_sub hζ (Polynomial.X ^ n)
    simp_rw [hsplit]
    rw [MeasureTheory.integral_add hint1 (hint_n.const_mul ζ), MeasureTheory.integral_const_mul]
    have hreal : ∫ w : ℝ, ((w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) =
        ((∫ w : ℝ, w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) := by
      have hc := Complex.ofRealCLM.integral_comp_comm (integrable_pow_mul_gauss n)
      simp_rw [Complex.ofRealCLM_apply] at hc; exact hc
    rw [hreal, mul_add, show (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        (ζ * ∫ w : ℝ, (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
      ζ * ((1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ w : ℝ, (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) by ring, ih,
      Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub]
    have hcast : (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ((∫ w : ℝ, w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) =
      (((1 / Real.sqrt (2 * Real.pi) : ℝ) *
        ∫ w : ℝ, w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) := by push_cast; rfl
    have hsum_eq : ∑ x ∈ Finset.range n, ζ *
        ((((1 / Real.sqrt (2 * Real.pi) : ℝ) *
          ∫ w : ℝ, w ^ (n - 1 - x) * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) * ζ ^ x) =
      ∑ x ∈ Finset.range n,
        (((1 / Real.sqrt (2 * Real.pi) : ℝ) *
          ∫ w : ℝ, w ^ (n - (x + 1)) * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) * ζ ^ (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Nat.sub_sub, add_comm 1 x, pow_succ]; ring
    rw [hcast, hsum_eq, pow_succ']; ring

private lemma hasDerivAt_aeval_hermite_mul_gauss (m : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Polynomial.aeval u (Polynomial.hermite m) * Real.exp (-u ^ 2 / 2))
      (-Polynomial.aeval t (Polynomial.hermite (m + 1)) * Real.exp (-t ^ 2 / 2)) t := by
  have hp := (Polynomial.hermite m).hasDerivAt_aeval t
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2))
      (Real.exp (-t ^ 2 / 2) * (-t)) t :=
    ((((hasDerivAt_pow 2 t).neg).div_const 2).exp).congr_deriv (by simp; ring)
  refine (hp.fun_mul hexp).congr_deriv ?_
  rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]; ring

private lemma integral_hermite_succ_mul_gauss (k : ℕ) :
    ∫ w : ℝ, Polynomial.aeval w (Polynomial.hermite (k + 1)) * Real.exp (-w ^ 2 / 2) = 0 := by
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun w : ℝ ↦ -(Polynomial.aeval w (Polynomial.hermite k) * Real.exp (-w ^ 2 / 2)))
    (fun w ↦ ((hasDerivAt_aeval_hermite_mul_gauss k w).neg).congr_deriv (by ring))
    (integrable_aeval_mul_gauss (Polynomial.hermite (k + 1)))
    (integrable_aeval_mul_gauss (Polynomial.hermite k)).neg

private def plasmaDispersionPolyQ (m : ℕ) : Polynomial ℤ :=
  (-1) ^ m * plasmaDispersionPolyP m

private lemma plasmaDispersionPolyQ_succ (m : ℕ) :
    plasmaDispersionPolyQ (m + 1) =
      -Polynomial.derivative (plasmaDispersionPolyQ m) + Polynomial.hermite m := by
  dsimp only [plasmaDispersionPolyQ]
  rw [plasmaDispersionPolyP_succ, Polynomial.derivative_mul,
    show Polynomial.derivative ((-1 : Polynomial ℤ) ^ m) = 0 by
      rw [show (-1 : Polynomial ℤ) ^ m = Polynomial.C ((-1 : ℤ) ^ m) by simp,
        Polynomial.derivative_C],
    zero_mul, zero_add, pow_succ]
  have hsign : (-1 : Polynomial ℤ) ^ m * (-1 : Polynomial ℤ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination Polynomial.hermite m * hsign

private lemma plasmaDispersionPolyQ_add_two (k : ℕ) :
    plasmaDispersionPolyQ (k + 2) =
      Polynomial.X * plasmaDispersionPolyQ (k + 1) -
        ((k : Polynomial ℤ) + 1) * plasmaDispersionPolyQ k := by
  induction k with
  | zero => simp [plasmaDispersionPolyQ]
  | succ k ih =>
    have h1 := plasmaDispersionPolyQ_succ (k + 1)
    have h0 := plasmaDispersionPolyQ_succ k
    have h2 := plasmaDispersionPolyQ_succ (k + 2)
    have hder : Polynomial.derivative (plasmaDispersionPolyQ (k + 2)) =
        plasmaDispersionPolyQ (k + 1) +
          Polynomial.X * Polynomial.derivative (plasmaDispersionPolyQ (k + 1)) -
          ((k : Polynomial ℤ) + 1) * Polynomial.derivative (plasmaDispersionPolyQ k) := by
      rw [ih, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, Polynomial.derivative_mul,
        show Polynomial.derivative ((k : Polynomial ℤ) + 1) = 0 by simp, zero_mul, zero_add]
    have hherm : Polynomial.hermite (k + 2) =
        Polynomial.X * Polynomial.hermite (k + 1) -
          ((k : Polynomial ℤ) + 1) * Polynomial.hermite k := by
      simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using Polynomial.hermite_add_two k
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination h2 - hder - Polynomial.X * h1 + ((k : Polynomial ℤ) + 1) * h0 + hherm

/-- Hermite Cauchy–Gaussian identity off the real axis (`ζ.im ≠ 0`):
`(1 / √(2π)) * ∫ w, He_k(w) * exp(-w^2 / 2) / (w - ζ) =`
`(-1)^k * iteratedDeriv k plasmaDispersion ζ`. -/
theorem integral_hermite_mul_gauss_div_sub {ζ : ℂ} (hζ : ζ.im ≠ 0) (k : ℕ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
      ∫ w : ℝ, Polynomial.aeval (w : ℂ) (Polynomial.hermite k) *
        (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) =
    (-1 : ℂ) ^ k * iteratedDeriv k plasmaDispersion ζ := by
  induction k using Nat.twoStepInduction with
  | zero => simp [plasmaDispersion_def]
  | one =>
    have h1 := integral_pow_mul_gauss_div_sub hζ 1
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul, mul_one] at h1
    have hgauss1 : (1 / Real.sqrt (2 * Real.pi)) * ∫ w : ℝ, Real.exp (-w ^ 2 / 2) = 1 := by
      rw [show (fun w : ℝ ↦ Real.exp (-w ^ 2 / 2)) = fun w : ℝ ↦ Real.exp (-(1 / 2) * w ^ 2) from
        funext fun w ↦ by congr 1; ring, integral_gaussian (1 / 2 : ℝ),
        show Real.pi / (1 / 2) = 2 * Real.pi by ring]
      exact one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hgauss1, ofReal_one] at h1
    rw [iteratedDeriv_plasmaDispersion hζ 1, Polynomial.hermite_one]
    simp only [Polynomial.aeval_X, pow_one, plasmaDispersionPolyP_succ, plasmaDispersionPolyP_zero,
      Polynomial.derivative_zero, pow_zero, Polynomial.hermite_zero, mul_one, zero_sub, map_neg,
      map_one]
    rw [h1]; ring
  | more k ih0 ih1 =>
    have hherm : ∀ w : ℂ, Polynomial.aeval w (Polynomial.hermite (k + 2)) =
        w * Polynomial.aeval w (Polynomial.hermite (k + 1)) -
          ((k : ℂ) + 1) * Polynomial.aeval w (Polynomial.hermite k) := fun w ↦ by
      simpa [nsmul_eq_mul] using congr_arg (Polynomial.aeval w) (Polynomial.hermite_add_two k)
    have hsplit : ∀ w : ℝ,
        Polynomial.aeval (w : ℂ) (Polynomial.hermite (k + 2)) *
            (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) =
          ((Polynomial.aeval w (Polynomial.hermite (k + 1)) * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) +
            (ζ * (Polynomial.aeval (w : ℂ) (Polynomial.hermite (k + 1)) *
                (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) -
              ((k : ℂ) + 1) * (Polynomial.aeval (w : ℂ) (Polynomial.hermite k) *
                (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ))) := fun w ↦ by
      have hsub := sub_ne_zero_of_im_ne_zero hζ w
      rw [ofReal_mul, ofReal_aeval_int, hherm (w : ℂ)]; field_simp [hsub]; ring
    have hint0_part : Integrable (fun w : ℝ ↦
        ((Polynomial.aeval w (Polynomial.hermite (k + 1)) * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.integrable_comp (integrable_aeval_mul_gauss (Polynomial.hermite (k + 1)))
    have hint_k1 := (integrable_aeval_gauss_div_sub hζ (Polynomial.hermite (k + 1))).const_mul ζ
    have hint_k0 := (integrable_aeval_gauss_div_sub hζ (Polynomial.hermite k)).const_mul
      ((k : ℂ) + 1)
    have hint_diff : Integrable (fun w : ℝ ↦
        ζ * (Polynomial.aeval (w : ℂ) (Polynomial.hermite (k + 1)) *
            (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) -
          ((k : ℂ) + 1) * (Polynomial.aeval (w : ℂ) (Polynomial.hermite k) *
            (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ))) := hint_k1.sub hint_k0
    simp_rw [hsplit]
    rw [MeasureTheory.integral_add hint0_part hint_diff]
    have hzero : ∫ w : ℝ, ((Polynomial.aeval w (Polynomial.hermite (k + 1)) *
        Real.exp (-w ^ 2 / 2) : ℝ) : ℂ) = 0 := by
      have hc := Complex.ofRealCLM.integral_comp_comm
        (integrable_aeval_mul_gauss (Polynomial.hermite (k + 1)))
      simp_rw [Complex.ofRealCLM_apply] at hc
      rw [hc, integral_hermite_succ_mul_gauss k, ofReal_zero]
    rw [hzero, zero_add, MeasureTheory.integral_sub hint_k1 hint_k0,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hlhs : (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        (ζ * (∫ w : ℝ, Polynomial.aeval (w : ℂ) (Polynomial.hermite (k + 1)) *
              (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) -
          ((k : ℂ) + 1) * (∫ w : ℝ, Polynomial.aeval (w : ℂ) (Polynomial.hermite k) *
              (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ))) =
      ζ * ((-1 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) plasmaDispersion ζ) -
        ((k : ℂ) + 1) * ((-1 : ℂ) ^ k * iteratedDeriv k plasmaDispersion ζ) := by
      linear_combination ζ * ih1 - ((k : ℂ) + 1) * ih0
    rw [hlhs, iteratedDeriv_plasmaDispersion hζ (k + 2),
      iteratedDeriv_plasmaDispersion hζ (k + 1), iteratedDeriv_plasmaDispersion hζ k]
    have hpoly := congr_arg (Polynomial.aeval ζ) (plasmaDispersionPolyQ_add_two k)
    simp only [plasmaDispersionPolyQ, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast,
      map_add, Polynomial.aeval_X] at hpoly
    have hsign0 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hsign1 : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    have hsign2 : (-1 : ℂ) ^ (k + 2) * (-1 : ℂ) ^ (k + 2) = 1 := by rw [← mul_pow]; norm_num
    linear_combination -hpoly - plasmaDispersion ζ * hherm ζ +
      ζ * Polynomial.aeval ζ (Polynomial.hermite (k + 1)) * plasmaDispersion ζ * hsign1 -
      ((k : ℂ) + 1) * Polynomial.aeval ζ (Polynomial.hermite k) * plasmaDispersion ζ * hsign0 -
      Polynomial.aeval ζ (Polynomial.hermite (k + 2)) * plasmaDispersion ζ * hsign2

/-! ### Uniform half-plane asymptotic expansions and Stokes blowup witness -/

private def gaussHermiteTerm (m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (Polynomial.aeval t (Polynomial.hermite m) * Real.exp (-t ^ 2 / 2))

private def gaussHermiteFourier (m : ℕ) (ζ : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (gaussHermiteTerm m t : ℂ) * Complex.exp (I * ζ * (t : ℂ))

private lemma hasDerivAt_gaussHermiteTerm (m : ℕ) (t : ℝ) :
    HasDerivAt (gaussHermiteTerm m) (gaussHermiteTerm (m + 1) t) t := by
  refine ((hasDerivAt_aeval_hermite_mul_gauss m t).const_mul ((-1 : ℝ) ^ m)).congr_deriv ?_
  dsimp only [gaussHermiteTerm]; rw [pow_succ]; ring

private lemma integrableOn_abs_gaussHermiteTerm (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ |gaussHermiteTerm m t|) (Set.Ioi 0) :=
  (((integrable_aeval_mul_gauss (Polynomial.hermite m)).const_mul
    ((-1 : ℝ) ^ m)).norm).integrableOn

private lemma integrableOn_gaussHermiteTerm_fourier (m : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    IntegrableOn (fun t : ℝ ↦
      (gaussHermiteTerm m t : ℂ) * Complex.exp (I * ζ * (t : ℂ))) (Set.Ioi 0) := by
  refine (integrableOn_abs_gaussHermiteTerm m).mono'
    (by dsimp only [gaussHermiteTerm]; fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp,
    show (I * ζ * (t : ℂ)).re = -ζ.im * t by simp [Complex.mul_re, Complex.mul_im]]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.le]))

private lemma tendsto_gaussHermiteTerm_atTop (m : ℕ) :
    Tendsto (gaussHermiteTerm m) atTop (𝓝 0) := by
  have hpoly : ∀ P : Polynomial ℤ,
      Tendsto (fun t : ℝ ↦ Polynomial.aeval t P * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa [map_add, add_mul] using hp.add hq
    | monomial k a =>
      have hk : Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
        have ht0 : 0 ≤ t := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg ht0 k)
      simpa [Polynomial.aeval_monomial, mul_assoc] using hk.const_mul (a : ℝ)
  have h := (hpoly (Polynomial.hermite m)).const_mul ((-1 : ℝ) ^ m)
  rw [mul_zero] at h
  exact h

private lemma gaussHermiteFourier_step (m : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) (hne : ζ ≠ 0) :
    gaussHermiteFourier m ζ =
      -(gaussHermiteTerm m 0 : ℂ) / (I * ζ) - (I * ζ)⁻¹ * gaussHermiteFourier (m + 1) ζ := by
  have hIζ : I * ζ ≠ 0 := mul_ne_zero I_ne_zero hne
  let F : ℝ → ℂ := fun t ↦ (gaussHermiteTerm m t : ℂ) * Complex.exp (I * ζ * (t : ℂ)) / (I * ζ)
  let f' : ℝ → ℂ := fun t ↦ (gaussHermiteTerm m t : ℂ) * Complex.exp (I * ζ * (t : ℂ)) +
      (I * ζ)⁻¹ * ((gaussHermiteTerm (m + 1) t : ℂ) * Complex.exp (I * ζ * (t : ℂ)))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f' t) t := fun t _ ↦ by
    have hg : HasDerivAt (fun u : ℝ ↦ (gaussHermiteTerm m u : ℂ))
        (gaussHermiteTerm (m + 1) t : ℂ) t := (hasDerivAt_gaussHermiteTerm m t).ofReal_comp
    have hlin : HasDerivAt (fun u : ℝ ↦ I * ζ * (u : ℂ)) (I * ζ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * ζ)
    refine ((hg.fun_mul hlin.cexp).div_const (I * ζ)).congr_deriv ?_
    dsimp only [f']; field_simp [hIζ]; ring
  have hint0 := integrableOn_gaussHermiteTerm_fourier m hζ
  have hint1 := integrableOn_gaussHermiteTerm_fourier (m + 1) hζ
  have hmaj : Tendsto (fun t : ℝ ↦ |gaussHermiteTerm m t| / ‖ζ‖) atTop (𝓝 0) := by
    simpa using (tendsto_gaussHermiteTerm_atTop m).abs.div_const ‖ζ‖
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [F]
    have hre : (I * ζ * (t : ℂ)).re = -ζ.im * t := by simp [Complex.mul_re, Complex.mul_im]
    rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      Complex.norm_exp, hre]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith)))
      (norm_nonneg ζ)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint0.add (hint1.const_mul (I * ζ)⁻¹)) htop
  dsimp only [f'] at hftc
  rw [MeasureTheory.integral_add hint0 (hint1.const_mul (I * ζ)⁻¹),
    MeasureTheory.integral_const_mul] at hftc
  change gaussHermiteFourier m ζ + (I * ζ)⁻¹ * gaussHermiteFourier (m + 1) ζ = 0 - F 0 at hftc
  simp only [F, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at hftc
  linear_combination hftc

private lemma plasmaDispersionPos_eq_sum_gaussHermite (M : ℕ) {ζ : ℂ}
    (hζ : 0 ≤ ζ.im) (hne : ζ ≠ 0) :
    plasmaDispersionPos ζ =
      ∑ m ∈ Finset.range M,
          I * (-1 : ℂ) ^ (m + 1) * (gaussHermiteTerm m 0 : ℂ) / (I * ζ) ^ (m + 1) +
        I * (-1 : ℂ) ^ M * gaussHermiteFourier M ζ / (I * ζ) ^ M := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, div_one, zero_add]
    rw [plasmaDispersionPos_eq_integral_Ioi]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp [gaussHermiteTerm, ← Complex.exp_add]
  | succ M ih =>
    have hIζ : I * ζ ≠ 0 := mul_ne_zero I_ne_zero hne
    rw [ih, gaussHermiteFourier_step M hζ hne, Finset.sum_range_succ, pow_succ (I * ζ) M,
      pow_succ (-1 : ℂ) M]
    field_simp [hIζ]; ring

private lemma gaussHermiteTerm_odd_zero (n : ℕ) : gaussHermiteTerm (2 * n + 1) 0 = 0 := by
  dsimp only [gaussHermiteTerm]
  have hcoeff := Polynomial.coeff_hermite_of_odd_add (n := 2 * n + 1) (k := 0) ⟨n, by ring⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff, map_zero, zero_mul, mul_zero]

private lemma gaussHermiteTerm_even_zero (n : ℕ) :
    (gaussHermiteTerm (2 * n) 0 : ℂ) = (-1 : ℂ) ^ n * ((2 * n - 1)‼ : ℂ) := by
  dsimp only [gaussHermiteTerm]
  have hcoeff := Polynomial.coeff_hermite_explicit n 0
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hcoeff
  have hsign : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [hsign, one_mul, Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff, sq, zero_mul,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  push_cast; rfl

private lemma even_boundary_term_eq (n : ℕ) {ζ : ℂ} (hne : ζ ≠ 0) :
    I * (-1 : ℂ) ^ (2 * n + 1) * (gaussHermiteTerm (2 * n) 0 : ℂ) / (I * ζ) ^ (2 * n + 1) =
      -(((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)) := by
  rw [gaussHermiteTerm_even_zero n, mul_pow, pow_succ I (2 * n), pow_mul I 2 n, I_sq,
    pow_succ (-1 : ℂ) (2 * n), pow_mul (-1 : ℂ) 2 n, show ((-1 : ℂ) ^ 2) ^ n = 1 by norm_num,
    one_mul]
  have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hζpow : ζ ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hne
  field_simp [hsign, I_ne_zero, hζpow]

private lemma sum_gaussHermite_even_eq (N : ℕ) {ζ : ℂ} (hne : ζ ≠ 0) :
    ∑ m ∈ Finset.range (2 * N),
        I * (-1 : ℂ) ^ (m + 1) * (gaussHermiteTerm m 0 : ℂ) / (I * ζ) ^ (m + 1) =
      -∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, gaussHermiteTerm_odd_zero N, ofReal_zero, mul_zero, zero_div, add_zero,
      even_boundary_term_eq N hne, Finset.sum_range_succ]
    ring

/-- Uniform upper-half-plane Poincaré asymptotic expansion of `Complex.plasmaDispersionPos`:
for every truncation order `N : ℕ`, there exists `C > 0` such that for all `ζ ≠ 0` with
`0 ≤ ζ.im`,
`‖plasmaDispersionPos ζ + ∑ n < N, (2n - 1)!! / ζ^(2n + 1)‖ ≤ C / ‖ζ‖^(2N + 1)`. -/
theorem exists_bound_plasmaDispersionPos_asymp (N : ℕ) :
    ∃ C > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 →
      ‖plasmaDispersionPos ζ +
        ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)‖ ≤
      C / ‖ζ‖ ^ (2 * N + 1) := by
  let K : ℝ := ∫ t in Set.Ioi (0 : ℝ), |gaussHermiteTerm (2 * N + 1) t|
  refine ⟨((2 * N - 1)‼ : ℝ) + K, add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _), fun ζ hζ hne ↦ ?_⟩
  have hexp := plasmaDispersionPos_eq_sum_gaussHermite (2 * N + 1) hζ hne
  rw [Finset.sum_range_succ, sum_gaussHermite_even_eq N hne, even_boundary_term_eq N hne] at hexp
  have hrem : plasmaDispersionPos ζ +
      ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1) =
      -(((2 * N - 1)‼ : ℂ) / ζ ^ (2 * N + 1)) +
        I * (-1 : ℂ) ^ (2 * N + 1) * gaussHermiteFourier (2 * N + 1) ζ /
          (I * ζ) ^ (2 * N + 1) := by linear_combination hexp
  have hnorm_fourier : ‖gaussHermiteFourier (2 * N + 1) ζ‖ ≤ K := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (MeasureTheory.integral_mono_ae
      (integrableOn_gaussHermiteTerm_fourier (2 * N + 1) hζ).norm
      (integrableOn_abs_gaussHermiteTerm (2 * N + 1)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp,
      show (I * ζ * (t : ℂ)).re = -ζ.im * t by simp [Complex.mul_re, Complex.mul_im]]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.le]))
  have hnorm2 : ‖I * (-1 : ℂ) ^ (2 * N + 1) * gaussHermiteFourier (2 * N + 1) ζ /
        (I * ζ) ^ (2 * N + 1)‖ ≤ K / ‖ζ‖ ^ (2 * N + 1) := by
    rw [norm_div, norm_mul, norm_mul, norm_I, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      one_mul, norm_pow, norm_mul, norm_I, one_mul]
    exact div_le_div_of_nonneg_right hnorm_fourier (by positivity)
  rw [hrem]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_div, norm_natCast, norm_pow, add_div]
  linarith

/-- Uniform lower-half-plane Poincaré asymptotic expansion of `Complex.plasmaDispersionNeg`:
for every truncation order `N : ℕ`, there exists `C > 0` such that for all `ζ ≠ 0` with
`ζ.im ≤ 0`,
`‖plasmaDispersionNeg ζ + ∑ n < N, (2n - 1)!! / ζ^(2n + 1)‖ ≤ C / ‖ζ‖^(2N + 1)`. -/
theorem exists_bound_plasmaDispersionNeg_asymp (N : ℕ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ.im ≤ 0 → ζ ≠ 0 →
      ‖plasmaDispersionNeg ζ +
        ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)‖ ≤
      C / ‖ζ‖ ^ (2 * N + 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_plasmaDispersionPos_asymp N
  refine ⟨C, hC, fun ζ hζ hne ↦ ?_⟩
  have h := hbound (-ζ) (by simpa using neg_nonneg.mpr hζ) (neg_ne_zero.mpr hne)
  have hsum : ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / (-ζ) ^ (2 * n + 1) =
      -∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Odd.neg_pow ⟨n, rfl⟩ ζ, div_neg]
  rwa [norm_neg, hsum, show plasmaDispersionPos (-ζ) +
      -∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1) =
    -(plasmaDispersionNeg ζ +
      ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)) by
      rw [plasmaDispersionNeg_eq_neg_pos_neg]; ring, norm_neg] at h

/-- Two-sided asymptotic expansion of `Complex.plasmaDispersion` off the real axis:
for every `N : ℕ`, there exists `C > 0` such that for all `ζ : ℂ` with `ζ.im ≠ 0`,
`‖plasmaDispersion ζ + ∑ n < N, (2n - 1)!! / ζ^(2n + 1)‖ ≤ C / ‖ζ‖^(2N + 1)`. -/
theorem exists_bound_plasmaDispersion_asymp (N : ℕ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ.im ≠ 0 →
      ‖plasmaDispersion ζ +
        ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)‖ ≤
      C / ‖ζ‖ ^ (2 * N + 1) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_plasmaDispersionPos_asymp N
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_plasmaDispersionNeg_asymp N
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun ζ hζ ↦ ?_⟩
  have hne : ζ ≠ 0 := fun h0 ↦ hζ (by simp [h0])
  rcases lt_or_gt_of_ne hζ with hneg | hpos
  · rw [plasmaDispersion_eq_neg_of_im_neg hneg]
    exact (hb₂ ζ hneg.le hne).trans
      (div_le_div_of_nonneg_right (le_max_right C₁ C₂) (by positivity))
  · rw [plasmaDispersion_eq_pos_of_im_pos hpos]
    exact (hb₁ ζ hpos.le hne).trans
      (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (by positivity))

/-- Stokes-phenomenon super-exponential blowup witness in the lower half-plane: along the ray
`ζ(R) = R * (1 - 2 * I)` (inside the Stokes sector `|Im ζ| > |Re ζ|` with `Im ζ < 0`),
`‖plasmaDispersionPos (R * (1 - 2 * I))‖ → +∞` as `R → +∞`, showing that the polynomial decay
of `plasmaDispersionPos` in `Im ζ ≥ 0` fails across the anti-Stokes lines in `Im ζ < 0`. -/
theorem tendsto_norm_plasmaDispersionPos_stokes_ray :
    Tendsto (fun R : ℝ ↦ ‖plasmaDispersionPos ((R : ℂ) * (1 - 2 * I))‖) atTop atTop := by
  have hlower : ∀ R : ℝ, 0 ≤ R →
      Real.sqrt (2 * Real.pi) * Real.exp (3 / 2 * R ^ 2) - Real.sqrt (Real.pi / 2) ≤
        ‖plasmaDispersionPos ((R : ℂ) * (1 - 2 * I))‖ := fun R hR ↦ by
    let ζ : ℂ := (R : ℂ) * (1 - 2 * I)
    have hζ_im : ζ.im ≤ 0 := by dsimp only [ζ]; simp [Complex.mul_im]; linarith
    have hneg_le := norm_plasmaDispersionNeg_le_of_im_nonpos hζ_im
    have hre : (-ζ ^ 2 / 2).re = 3 / 2 * R ^ 2 := by
      dsimp only [ζ]; simp [sq, Complex.mul_re, Complex.mul_im]; ring
    have hnorm_jump : ‖plasmaDispersionPos ζ - plasmaDispersionNeg ζ‖ =
        Real.sqrt (2 * Real.pi) * Real.exp (3 / 2 * R ^ 2) := by
      rw [plasmaDispersionPos_sub_neg ζ, norm_mul, norm_mul, norm_I, one_mul,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, hre]
    linarith [norm_sub_le (plasmaDispersionPos ζ) (plasmaDispersionNeg ζ)]
  have hlim : Tendsto (fun R : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (3 / 2 * R ^ 2) -
      Real.sqrt (Real.pi / 2)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-Real.sqrt (Real.pi / 2))
      ((Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        (by norm_num))).const_mul_atTop (Real.sqrt_pos.mpr (by positivity)))
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hlower) hlim

end Complex

end
