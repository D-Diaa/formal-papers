module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Selberg/Harish-Chandra Transform of Hyperbolic Ball Indicators

This module develops, under standard Lean axioms, the $n$-dimensional Selberg/Harish-Chandra
transform `PaperLib.HyperbolicLattice.hypBallSelbergTransform` of the characteristic kernel of a
hyperbolic ball of radius `r`, its exact closed-form evaluation in dimension `n = 3`, uniform
complex upper bounds, and a rectangle-contour conjugate decomposition with uniform decay bounds
for the contour coefficient and its spectral derivative.

## Main definitions

* `PaperLib.HyperbolicLattice.hypBallTransformConst`: normalizing dimension constant
  `(2π)^((n-1)/2) / Γ((n+1)/2)`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform`: Selberg transform `h_r(t)` of the
  radius-`r` hyperbolic ball indicator.
* `PaperLib.HyperbolicLattice.hypBallContourCoeff`: rectangle-contour oscillatory coefficient
  `A_n(r, t)`.

## Main results

* `PaperLib.HyperbolicLattice.hypBallTransformConst_pos`,
  `PaperLib.HyperbolicLattice.hypBallTransformConst_two`,
  `PaperLib.HyperbolicLattice.hypBallTransformConst_three`,
  `PaperLib.HyperbolicLattice.hypBallTransformConst_mul_two_pow_Gamma`: positivity, low-dimensional
  evaluations, and Gamma normalization identity for `hypBallTransformConst`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_real_eq_cos_integral`,
  `PaperLib.HyperbolicLattice.hypBallSelbergTransform_imag_real`,
  `PaperLib.HyperbolicLattice.hypBallSelbergTransform_imag_pos`: real-axis cosine representation
  and imaginary-axis positivity.
* `PaperLib.HyperbolicLattice.hasDerivAt_hypBallSelbergTransform`,
  `PaperLib.HyperbolicLattice.differentiable_hypBallSelbergTransform`: complex differentiability
  and entirety in the spectral parameter.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_three`,
  `PaperLib.HyperbolicLattice.hypBallSelbergTransform_three_I`,
  `PaperLib.HyperbolicLattice.hypBallSelbergTransform_three_I_ne_zero`: exact three-dimensional
  closed forms on `ℝ` and at `t = i`.
* `PaperLib.HyperbolicLattice.norm_hypBallSelbergTransform_le`,
  `PaperLib.HyperbolicLattice.norm_hypBallSelbergTransform_arcosh_le`: uniform complex upper
  bounds in `r` and `X = 2 cosh r`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_eq_conj_sum`,
  `PaperLib.HyperbolicLattice.norm_hypBallContourCoeff_le`,
  `PaperLib.HyperbolicLattice.hasDerivAt_hypBallContourCoeff`,
  `PaperLib.HyperbolicLattice.norm_deriv_hypBallContourCoeff_le`: rectangle-contour conjugate
  decomposition `h_r(t) = A(r, t) e^{i t r} + conj(A(r, t)) e^{-i t r}` and uniform decay bounds
  for `hypBallContourCoeff` and its `t`-derivative.

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.
* H. Huber, *Zur analytischen Theorie hyperbolischer Raumformen und Bewegungsgruppen*, Math. Ann.
  **138** (1959), 1–26.
* P. D. Lax and R. S. Phillips, *The asymptotic distribution of lattice points in Euclidean and
  non-Euclidean spaces*, J. Funct. Anal. **46** (1982), 280–350.
* J. Elstrodt, F. Grunewald, and J. Mennicke, *Groups Acting on Hyperbolic Space*,
  Springer-Verlag, Berlin, 1998.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Grad. Stud. Math. **53**,
  Amer. Math. Soc., Providence, RI, 2002.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, Boston, 2010.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace PaperLib.HyperbolicLattice

section BasicTransform

/-- Normalizing dimension constant `(2π)^((n-1)/2) / Γ((n+1)/2)` for the $n$-dimensional
Selberg/Harish-Chandra transform of a hyperbolic ball indicator. -/
noncomputable def hypBallTransformConst (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

/-- Definitional unfolding of `PaperLib.HyperbolicLattice.hypBallTransformConst`. -/
theorem hypBallTransformConst_def (n : ℕ) :
    hypBallTransformConst n =
      (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by rfl

/-- The normalizing constant `PaperLib.HyperbolicLattice.hypBallTransformConst n` is strictly
positive for `n ≥ 1`. -/
theorem hypBallTransformConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hypBallTransformConst n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))

/-- In dimension `2`, `PaperLib.HyperbolicLattice.hypBallTransformConst 2 = 2 √2`. -/
theorem hypBallTransformConst_two : hypBallTransformConst 2 = 2 * Real.sqrt 2 := by
  rw [hypBallTransformConst_def, show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- In dimension `3`, `PaperLib.HyperbolicLattice.hypBallTransformConst 3 = 2 π`. -/
theorem hypBallTransformConst_three : hypBallTransformConst 3 = 2 * Real.pi := by
  rw [hypBallTransformConst_def, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    show (((3 : ℕ) : ℝ) + 1) / 2 = 1 + 1 by norm_num, Real.rpow_one,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one]

/-- Normalization identity
`hypBallTransformConst n * 2 ^ (-((n - 1) / 2)) * Γ((n + 1) / 2) = π ^ ((n - 1) / 2)` for
`2 ≤ n`. -/
theorem hypBallTransformConst_mul_two_pow_Gamma {n : ℕ} (hn : 2 ≤ n) :
    hypBallTransformConst n * (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) *
        Real.Gamma (((n : ℝ) + 1) / 2) = Real.pi ^ (((n : ℝ) - 1) / 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hGne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hypBallTransformConst_def, Real.mul_rpow zero_le_two Real.pi_pos.le,
    Real.rpow_neg zero_le_two]
  field_simp

/-- The $n$-dimensional Selberg/Harish-Chandra transform of the characteristic function of a
hyperbolic ball of radius `r`, evaluated at spectral parameter `t : ℂ`. -/
noncomputable def hypBallSelbergTransform (n : ℕ) (r : ℝ) (t : ℂ) : ℂ :=
  (hypBallTransformConst n : ℂ) * ∫ u in (-r)..r,
    (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * t * u)

/-- Definitional unfolding of `PaperLib.HyperbolicLattice.hypBallSelbergTransform`. -/
theorem hypBallSelbergTransform_def (n : ℕ) (r : ℝ) (t : ℂ) :
    hypBallSelbergTransform n r t = (hypBallTransformConst n : ℂ) * ∫ u in (-r)..r,
      (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * t * u) := by rfl

/-- At radius `r = 0`, the Selberg transform vanishes identically. -/
@[simp, grind =]
theorem hypBallSelbergTransform_zero_radius (n : ℕ) (t : ℂ) :
    hypBallSelbergTransform n 0 t = 0 := by simp [hypBallSelbergTransform_def]

/-- The Selberg transform of a hyperbolic ball indicator is an even function of `t`. -/
@[simp]
theorem hypBallSelbergTransform_neg (n : ℕ) (r : ℝ) (t : ℂ) :
    hypBallSelbergTransform n r (-t) = hypBallSelbergTransform n r t := by
  rw [hypBallSelbergTransform_def, hypBallSelbergTransform_def]; congr 1
  have h := intervalIntegral.integral_comp_neg (fun u : ℝ ↦
    (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
      Complex.exp (I * t * u)) (a := -r) (b := r)
  simp only [neg_neg] at h; rw [← h]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.cosh_neg]; congr 2; push_cast; ring

/-- Continuity of the Selberg kernel weight `u ↦ (cosh r - cosh u) ^ ((n - 1) / 2)` for `1 ≤ n`. -/
theorem continuous_cosh_sub_cosh_rpow {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    Continuous fun u : ℝ ↦ (Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [continuous_const]
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact (continuous_const.sub Real.continuous_cosh).rpow_const fun _ ↦ Or.inr (by linarith)

/-- For real spectral parameter `t : ℝ` and `1 ≤ n`,
`PaperLib.HyperbolicLattice.hypBallSelbergTransform` reduces to the real cosine integral
`(hypBallTransformConst n * ∫_{-r}^r (cosh r - cosh u)^((n-1)/2) * cos(t u) du : ℝ)` and is
therefore real-valued. -/
theorem hypBallSelbergTransform_real_eq_cos_integral {n : ℕ} (hn : 1 ≤ n) (r t : ℝ) :
    hypBallSelbergTransform n r (t : ℂ) = ((hypBallTransformConst n *
      ∫ u in (-r)..r, (Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) *
        Real.cos (t * u) : ℝ) : ℂ) := by
  rw [hypBallSelbergTransform_def, Complex.ofReal_mul]; congr 1
  have hc := continuous_cosh_sub_cosh_rpow hn r
  have hcos : IntervalIntegrable (fun u : ℝ ↦
      (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) * Real.cos (t * u) : ℝ) : ℂ))
      volume (-r) r :=
    (Complex.continuous_ofReal.comp
      (hc.mul (by fun_prop : Continuous fun u ↦ Real.cos (t * u)))).intervalIntegrable (-r) r
  have hsin : IntervalIntegrable (fun u : ℝ ↦
      (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) * Real.sin (t * u) : ℝ) : ℂ) * I)
      volume (-r) r :=
    ((Complex.continuous_ofReal.comp
      (hc.mul (by fun_prop : Continuous fun u ↦ Real.sin (t * u)))).mul
      continuous_const).intervalIntegrable (-r) r
  have hsplit : (∫ u in (-r)..r, (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
      Complex.exp (I * (t : ℂ) * u)) =
      (∫ u in (-r)..r, (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) *
        Real.cos (t * u) : ℝ) : ℂ)) +
      (∫ u in (-r)..r, (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) *
        Real.sin (t * u) : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_add hcos hsin]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hodd : (∫ u in (-r)..r, (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) *
      Real.sin (t * u) : ℝ) : ℂ) * I) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ ↦
      (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) * Real.sin (t * u) : ℝ) : ℂ) * I)
      (a := -r) (b := r)
    simp only [neg_neg] at hcomp
    have hneg : (∫ u in (-r)..r, (((Real.cosh r - Real.cosh (-u)) ^ (((n : ℝ) - 1) / 2) *
        Real.sin (t * (-u)) : ℝ) : ℂ) * I) =
        -(∫ u in (-r)..r, (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) *
          Real.sin (t * u) : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [Real.cosh_neg, mul_neg, Real.sin_neg]; push_cast; ring
    rw [hneg] at hcomp
    exact (mul_eq_zero.mp (by linear_combination -hcomp : (2 : ℂ) * _ = 0)).resolve_left
      (by norm_num)
  rw [hsplit, hodd, add_zero, intervalIntegral.integral_ofReal]

/-- On the imaginary axis `t = i τ` (`τ : ℝ`),
`PaperLib.HyperbolicLattice.hypBallSelbergTransform` is real-valued and given by the positive real
kernel integral with weight `exp (-τ u)`. -/
theorem hypBallSelbergTransform_imag_real (n : ℕ) (r τ : ℝ) :
    hypBallSelbergTransform n r (Complex.I * τ) = ((hypBallTransformConst n *
      ∫ u in (-r)..r, (Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) *
        Real.exp (-(τ * u)) : ℝ) : ℂ) := by
  rw [hypBallSelbergTransform_def, Complex.ofReal_mul]; congr 1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show I * (I * (τ : ℂ)) * (u : ℂ) = ((-(τ * u) : ℝ) : ℂ) by
      calc I * (I * (τ : ℂ)) * (u : ℂ) = (I * I) * ((τ : ℂ) * u) := by ring
        _ = ((-(τ * u) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_mul]

/-- For `1 ≤ n` and `0 < r`, the Selberg transform at imaginary parameter `i τ` is strictly
positive (its imaginary part vanishes and its real part is positive). -/
theorem hypBallSelbergTransform_imag_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    0 < (hypBallSelbergTransform n r (Complex.I * τ)).re ∧
      (hypBallSelbergTransform n r (Complex.I * τ)).im = 0 := by
  rw [hypBallSelbergTransform_imag_real]; simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  refine mul_pos (hypBallTransformConst_pos hn) (intervalIntegral.integral_pos (by linarith)
    (((continuous_cosh_sub_cosh_rpow hn r).mul (by fun_prop)).continuousOn) (fun u hu ↦ ?_)
    ⟨0, ⟨by linarith, by linarith⟩, ?_⟩)
  · have hcosh : Real.cosh u ≤ Real.cosh r := by
      rw [Real.cosh_le_cosh, abs_of_pos hr, abs_le]; exact ⟨hu.1.le, hu.2⟩
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hcosh) _) (Real.exp_pos _).le
  · have hcosh0 : Real.cosh 0 < Real.cosh r := by
      rw [Real.cosh_zero, Real.one_lt_cosh]; exact hr.ne'
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hcosh0) _) (Real.exp_pos _)

/-- Complex differentiability and explicit derivative of
`PaperLib.HyperbolicLattice.hypBallSelbergTransform n r` with respect to `t : ℂ`. -/
theorem hasDerivAt_hypBallSelbergTransform {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (t : ℂ) :
    HasDerivAt (hypBallSelbergTransform n r) ((hypBallTransformConst n : ℂ) *
      ∫ u in (-r)..r, (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (Complex.I * u) * Complex.exp (Complex.I * t * u)) t := by
  let F : ℂ → ℝ → ℂ := fun z u ↦
    (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * Complex.exp (I * z * u)
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (I * u) *
      Complex.exp (I * z * u)
  have hc := continuous_cosh_sub_cosh_rpow hn r
  let bound : ℝ → ℝ := fun u ↦
    |(Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2)| * |u| * Real.exp ((‖t‖ + 1) * |u|)
  have hbound : ∀ᵐ u ∂volume, u ∈ Ι (-r) r → ∀ z ∈ Metric.ball t 1, ‖F' z u‖ ≤ bound u := by
    refine Eventually.of_forall fun u _ z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖t‖ + 1 := by
      have h1 : ‖z‖ ≤ ‖z - t‖ + ‖t‖ := by simpa using norm_add_le (z - t) t
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    have hre : (I * z * (u : ℂ)).re ≤ (‖t‖ + 1) * |u| := (Complex.re_le_norm _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz_norm (abs_nonneg u))
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
  have hderiv : ∀ᵐ u ∂volume, u ∈ Ι (-r) r →
      ∀ z ∈ Metric.ball t 1, HasDerivAt (fun w ↦ F w u) (F' z u) z := by
    refine Eventually.of_forall fun u _ z _ ↦ ?_
    have harg : HasDerivAt (fun w : ℂ ↦ I * w * (u : ℂ)) (I * (u : ℂ)) z := by
      simpa [mul_assoc] using ((hasDerivAt_id z).const_mul I).mul_const (u : ℂ)
    convert harg.cexp.const_mul
      (((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) using 1
    dsimp only [F']; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun z ↦ ((Complex.continuous_ofReal.comp hc).mul
      (by fun_prop)).continuousOn.aestronglyMeasurable measurableSet_uIoc)
    (Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp hc).mul (by fun_prop)) (-r) r)
    ((((Complex.continuous_ofReal.comp hc).mul (by fun_prop)).mul
      (by fun_prop)).continuousOn.aestronglyMeasurable measurableSet_uIoc) hbound
    (Continuous.intervalIntegrable ((hc.abs.mul continuous_abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))) (-r) r)
    hderiv).2.const_mul (hypBallTransformConst n : ℂ)

/-- `PaperLib.HyperbolicLattice.hypBallSelbergTransform n r` is entire in `t : ℂ` for `1 ≤ n`. -/
theorem differentiable_hypBallSelbergTransform {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    Differentiable ℂ (hypBallSelbergTransform n r) :=
  fun t ↦ (hasDerivAt_hypBallSelbergTransform hn r t).differentiableAt

/-- Exact closed form of the 3-dimensional hyperbolic ball Selberg transform for `r ≥ 0` and
real `t ≠ 0`. -/
theorem hypBallSelbergTransform_three {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ≠ 0) :
    hypBallSelbergTransform 3 r (t : ℂ) =
      ((2 * Real.pi * (2 * Real.cosh r * Real.sin (t * r) / (t * (1 + t ^ 2)) -
        2 * Real.sinh r * Real.cos (t * r) / (1 + t ^ 2)) : ℝ) : ℂ) := by
  rw [hypBallSelbergTransform_real_eq_cos_integral (by decide) r t, hypBallTransformConst_three]
  congr 2
  have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  let G : ℝ → ℝ := fun u ↦ Real.cosh r * (Real.sin (t * u) / t) -
    (Real.sinh u * Real.cos (t * u) + t * Real.cosh u * Real.sin (t * u)) / (1 + t ^ 2)
  have hderiv : ∀ u ∈ Icc (-r) r, HasDerivAt G
      ((Real.cosh r - Real.cosh u) ^ ((((3 : ℕ) : ℝ) - 1) / 2) * Real.cos (t * u)) u := by
    intro u _
    have hmul : HasDerivAt (fun x : ℝ ↦ t * x) t u := by simpa using (hasDerivAt_id u).const_mul t
    have hsin : HasDerivAt (fun x ↦ Real.sin (t * x)) (t * Real.cos (t * u)) u :=
      ((Real.hasDerivAt_sin (t * u)).comp u hmul).congr_deriv (by ring)
    have hcos : HasDerivAt (fun x ↦ Real.cos (t * x)) (-t * Real.sin (t * u)) u :=
      ((Real.hasDerivAt_cos (t * u)).comp u hmul).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x ↦ Real.cosh r * (Real.sin (t * x) / t))
        (Real.cosh r * Real.cos (t * u)) u := by
      convert (hsin.div_const t).const_mul (Real.cosh r) using 1; field_simp
    have h2 : HasDerivAt (fun x ↦ Real.sinh x * Real.cos (t * x))
        (Real.cosh u * Real.cos (t * u) + Real.sinh u * (-t * Real.sin (t * u))) u :=
      (Real.hasDerivAt_sinh u).mul hcos
    have h3 : HasDerivAt (fun x ↦ t * Real.cosh x * Real.sin (t * x))
        ((t * Real.sinh u) * Real.sin (t * u) + t * Real.cosh u * (t * Real.cos (t * u))) u :=
      ((Real.hasDerivAt_cosh u).const_mul t).mul hsin
    convert h1.sub ((h2.add h3).div_const (1 + t ^ 2)) using 1
    rw [hexp, Real.rpow_one]; field_simp; ring
  have huIcc : [[-r, r]] = Icc (-r) r := uIcc_of_le (by linarith : -r ≤ r)
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (Real.cosh r - Real.cosh u) ^ ((((3 : ℕ) : ℝ) - 1) / 2) * Real.cos (t * u))
      volume (-r) r :=
    ((continuous_cosh_sub_cosh_rpow (by decide) r).mul (by fun_prop)).intervalIntegrable (-r) r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (huIcc ▸ hderiv) hint]
  dsimp only [G]
  rw [mul_neg, Real.sin_neg, Real.cos_neg, Real.sinh_neg, Real.cosh_neg]; field_simp; ring

/-- Exact closed form of the 3-dimensional hyperbolic ball Selberg transform at `t = i`. -/
theorem hypBallSelbergTransform_three_I (r : ℝ) :
    hypBallSelbergTransform 3 r Complex.I =
      ((2 * Real.pi * (Real.sinh r * Real.cosh r - r) : ℝ) : ℂ) := by
  have h1 := hypBallSelbergTransform_imag_real 3 r 1
  simp only [Complex.ofReal_one, mul_one, one_mul] at h1
  rw [h1, hypBallTransformConst_three]; congr 2
  have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  let G : ℝ → ℝ := fun u ↦ -(Real.cosh r * Real.exp (-u)) - (u / 2 - Real.exp (-2 * u) / 4)
  have hderiv : ∀ u ∈ [[-r, r]], HasDerivAt G
      ((Real.cosh r - Real.cosh u) ^ ((((3 : ℕ) : ℝ) - 1) / 2) * Real.exp (-u)) u := by
    intro u _
    have h1' : HasDerivAt (fun x : ℝ ↦ -(Real.cosh r * Real.exp (-x)))
        (Real.cosh r * Real.exp (-u)) u := by
      convert ((hasDerivAt_neg u).exp.const_mul (Real.cosh r)).neg using 1; ring
    have ha : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const (2 : ℝ)
    have hb : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x) / 4) (-Real.exp (-2 * u) / 2) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (-2 : ℝ) * x) (-2) u := by
        simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
      convert hlin.exp.div_const (4 : ℝ) using 1; ring
    have h2' : HasDerivAt (fun x : ℝ ↦ x / 2 - Real.exp (-2 * x) / 4)
        (1 / 2 + Real.exp (-2 * u) / 2) u := by convert ha.sub hb using 1; ring
    convert h1'.sub h2' using 1
    rw [hexp, Real.rpow_one, Real.cosh_eq r, Real.cosh_eq u, show -2 * u = -u + -u by ring,
      Real.exp_add]
    have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable
    ((continuous_cosh_sub_cosh_rpow (by decide) r).mul (by fun_prop)) (-r) r)]
  dsimp only [G]; rw [Real.cosh_eq, Real.sinh_eq, neg_neg]
  have h2 : Real.exp (-2 * -r) = Real.exp r * Real.exp r := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-2 * r) = Real.exp (-r) * Real.exp (-r) := by rw [← Real.exp_add]; ring_nf
  have : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h2, h3]; nlinarith

end BasicTransform

section UniformBounds

/-- Uniform complex upper bound on `PaperLib.HyperbolicLattice.hypBallSelbergTransform`:
for `2 ≤ n`, `0 ≤ r`, and `t : ℂ`,
`‖hypBallSelbergTransform n r t‖ ≤ 2 * hypBallTransformConst n * r *
exp (((n - 1) / 2 + |Im t|) * r)`. -/
theorem norm_hypBallSelbergTransform_le {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (t : ℂ) :
    ‖hypBallSelbergTransform n r t‖ ≤
      2 * hypBallTransformConst n * r * Real.exp (((n - 1 : ℝ) / 2 + |t.im|) * r) := by
  have hexp_nonneg : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hconst_pos := hypBallTransformConst_pos (by omega : 1 ≤ n)
  rw [hypBallSelbergTransform_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hconst_pos.le]
  have hbound : ∀ u ∈ Ι (-r) r,
      ‖(((Real.cosh r - Real.cosh u) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
        Complex.exp (I * t * u)‖ ≤ Real.exp (((n - 1 : ℝ) / 2 + |t.im|) * r) := by
    intro u hu; rw [uIoc_of_le (by linarith)] at hu
    have hu_abs : |u| ≤ r := abs_le.mpr ⟨hu.1.le, hu.2⟩
    have hcosh_nonneg : 0 ≤ Real.cosh r - Real.cosh u := by
      rw [sub_nonneg, Real.cosh_le_cosh, abs_of_nonneg hr]; exact hu_abs
    have hcosh_le : Real.cosh r - Real.cosh u ≤ Real.exp r := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -r ≤ r), Real.cosh_pos u]
    have hrpow_le := (Real.rpow_le_rpow hcosh_nonneg hcosh_le hexp_nonneg).trans_eq
      (by rw [← Real.exp_mul, mul_comm])
    have hexp_re : (I * t * (u : ℂ)).re ≤ |t.im| * r := by
      have hre : (I * t * (u : ℂ)).re = -t.im * u := by simp [Complex.mul_re]
      rw [hre]
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hu_abs (abs_nonneg _))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hcosh_nonneg _),
      Complex.norm_exp]
    exact (mul_le_mul hrpow_le (Real.exp_le_exp.mpr hexp_re) (Real.exp_pos _).le
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [show |r - -r| = 2 * r by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring] at hint
  exact (mul_le_mul_of_nonneg_left hint hconst_pos.le).trans_eq (by ring)

/-- Uniform complex upper bound in the `X = 2 cosh r` variable: for `2 ≤ n`, there exists
`C > 0` such that for all `X ≥ 2` and `t : ℂ`,
`‖hypBallSelbergTransform n (Real.arcosh (X / 2)) t‖ ≤ C * X ^ ((n - 1) / 2 + |Im t|) *
(1 + log X)`. -/
theorem norm_hypBallSelbergTransform_arcosh_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {X : ℝ}, 2 ≤ X → ∀ t : ℂ,
      ‖hypBallSelbergTransform n (Real.arcosh (X / 2)) t‖ ≤
        C * X ^ ((n - 1 : ℝ) / 2 + |t.im|) * (1 + Real.log X) := by
  have hcpos := hypBallTransformConst_pos (by omega : 1 ≤ n)
  refine ⟨2 * hypBallTransformConst n, by positivity, fun {X} hX t ↦ ?_⟩
  set r := Real.arcosh (X / 2)
  have hX2 : 1 ≤ X / 2 := by linarith
  have hexp_le_X : Real.exp r ≤ X := by
    have hcosh := Real.cosh_arcosh hX2; rw [Real.cosh_eq] at hcosh; linarith [Real.exp_pos (-r)]
  have hr_le_log : r ≤ Real.log X := Real.log_exp r ▸ Real.log_le_log (Real.exp_pos r) hexp_le_X
  have hexp_nn : 0 ≤ (n - 1 : ℝ) / 2 + |t.im| := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact add_nonneg (by linarith) (abs_nonneg _)
  have hrpow : Real.exp (((n - 1 : ℝ) / 2 + |t.im|) * r) ≤ X ^ ((n - 1 : ℝ) / 2 + |t.im|) := by
    rw [mul_comm, Real.exp_mul]; exact Real.rpow_le_rpow (Real.exp_pos r).le hexp_le_X hexp_nn
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  exact (norm_hypBallSelbergTransform_le hn (Real.arcosh_nonneg hX2) t).trans
    ((by gcongr; linarith : _ ≤ 2 * hypBallTransformConst n * (1 + Real.log X) *
      X ^ ((n - 1 : ℝ) / 2 + |t.im|)).trans_eq (by ring))

end UniformBounds

section ContourDecomposition

/-- Contour coefficient `\tilde A_n(r, t)` in the rectangle-contour decomposition of
`PaperLib.HyperbolicLattice.hypBallSelbergTransform n r (t : ℂ)`. -/
noncomputable def hypBallContourCoeff (n : ℕ) (r t : ℝ) : ℂ :=
  (hypBallTransformConst n : ℂ) * (-Complex.I / (1 - Real.exp (-2 * Real.pi * t))) *
    ∫ y in (0 : ℝ)..(2 * Real.pi),
      (Complex.cosh r - Complex.cosh (r + y * Complex.I)) ^ (((n : ℝ) - 1) / 2 : ℂ) *
        Real.exp (-t * y)

/-- Definitional unfolding of `PaperLib.HyperbolicLattice.hypBallContourCoeff`. -/
theorem hypBallContourCoeff_def (n : ℕ) (r t : ℝ) :
    hypBallContourCoeff n r t =
      (hypBallTransformConst n : ℂ) * (-Complex.I / (1 - Real.exp (-2 * Real.pi * t))) *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          (Complex.cosh r - Complex.cosh (r + y * Complex.I)) ^ (((n : ℝ) - 1) / 2 : ℂ) *
            Real.exp (-t * y) := by rfl

private lemma cosh_ofReal_add_mul_I (x y : ℝ) :
    Complex.cosh ((x : ℂ) + (y : ℂ) * I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma cosh_sub_cosh_re_im (r : ℝ) (z : ℂ) :
    (Complex.cosh r - Complex.cosh z).re = Real.cosh r - Real.cosh z.re * Real.cos z.im ∧
      (Complex.cosh r - Complex.cosh z).im = -(Real.sinh z.re * Real.sin z.im) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  constructor
  · conv_lhs => rw [hz, cosh_ofReal_add_mul_I, ← Complex.ofReal_cosh]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  · conv_lhs => rw [hz, cosh_ofReal_add_mul_I, ← Complex.ofReal_cosh]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
      zero_sub]

private lemma cosh_sub_cosh_right_re (r y : ℝ) :
    (Complex.cosh r - Complex.cosh (r + y * I)).re = Real.cosh r * (1 - Real.cos y) := by
  have := (cosh_sub_cosh_re_im r (r + y * I)).1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at this
  rw [this]; ring

private lemma cosh_sub_cosh_mem_slitPlane_of_open {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hy : z.im ∈ Ioo 0 (2 * Real.pi)) : Complex.cosh r - Complex.cosh z ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]; obtain ⟨hre, him⟩ := cosh_sub_cosh_re_im r z; rw [hre, him]
  rcases eq_or_ne z.im Real.pi with hyπ | hyπ
  · left; rw [hyπ, Real.cos_pi]; linarith [Real.cosh_pos r, Real.cosh_pos z.re]
  · rcases eq_or_ne z.re 0 with hx0 | hx0
    · left; rw [hx0, Real.cosh_zero, one_mul]
      linarith [Real.one_lt_cosh.mpr hr.ne', Real.cos_le_one z.im]
    · right
      have hsin : Real.sin z.im ≠ 0 := fun h0 ↦ by
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
        have hk0 : 0 < k := by
          by_contra h; nlinarith [Real.pi_pos, hy.1, show (k : ℝ) ≤ 0 by exact_mod_cast not_lt.mp h]
        have hk2 : k < 2 := by
          by_contra h; nlinarith [Real.pi_pos, hy.2, show (2 : ℝ) ≤ k by exact_mod_cast not_lt.mp h]
        exact hyπ (by rw [← hk, show k = 1 by omega, Int.cast_one, one_mul])
      exact neg_ne_zero.mpr (mul_ne_zero (Real.sinh_ne_zero.mpr hx0) hsin)

private lemma cosh_sub_cosh_mem_slitPlane_union_zero {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ [[-r, r]] ×ℂ [[0, 2 * Real.pi]]) :
    0 ≤ (Complex.cosh r - Complex.cosh z).re ∨ (Complex.cosh r - Complex.cosh z).im ≠ 0 := by
  rw [Complex.mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by positivity)] at hz
  obtain ⟨hre, him⟩ := cosh_sub_cosh_re_im r z
  by_cases hx : z.re ∈ Ioo (-r) r
  · rcases eq_or_lt_of_le hz.2.1 with hy1 | hy1
    · left; rw [hre, ← hy1, Real.cos_zero, mul_one, sub_nonneg, Real.cosh_le_cosh, abs_of_pos hr]
      exact abs_le.mpr ⟨hz.1.1, hz.1.2⟩
    · rcases eq_or_lt_of_le hz.2.2 with hy2 | hy2
      · left; rw [hre, hy2, Real.cos_two_pi, mul_one, sub_nonneg, Real.cosh_le_cosh, abs_of_pos hr]
        exact abs_le.mpr ⟨hz.1.1, hz.1.2⟩
      · exact (Complex.mem_slitPlane_iff.mp
          (cosh_sub_cosh_mem_slitPlane_of_open hr ⟨hy1, hy2⟩)).imp le_of_lt id
  · have hxeq : z.re = -r ∨ z.re = r := (eq_or_lt_of_le hz.1.1).imp Eq.symm
      fun h1 ↦ eq_of_le_of_not_lt hz.1.2 fun h2 ↦ hx ⟨h1, h2⟩
    have hcos : Real.cosh z.re = Real.cosh r := by rcases hxeq with h | h <;> simp [h]
    have hxz0 : z.re ≠ 0 := by rcases hxeq with h | h <;> linarith
    by_cases hsin : Real.sin z.im = 0
    · left; rw [hre, hcos]; nlinarith [Real.cos_le_one z.im, Real.cosh_pos r]
    · right; rw [him]; exact neg_ne_zero.mpr (mul_ne_zero (Real.sinh_ne_zero.mpr hxz0) hsin)

/-- Exact rectangle-contour conjugate decomposition of
`PaperLib.HyperbolicLattice.hypBallSelbergTransform` for `2 ≤ n`, `r > 0`, and real `t > 0`. -/
theorem hypBallSelbergTransform_eq_conj_sum {n : ℕ} (hn : 2 ≤ n) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    hypBallSelbergTransform n r (t : ℂ) =
      hypBallContourCoeff n r t * Complex.exp (Complex.I * t * r) +
        starRingEnd ℂ (hypBallContourCoeff n r t) * Complex.exp (-Complex.I * t * r) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha_cast : (((n : ℝ) - 1) / 2 : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; ring
  let F : ℂ → ℂ := fun z ↦ (Complex.cosh r - Complex.cosh z) ^ (a : ℂ) * Complex.exp (I * t * z)
  have hcont : ContinuousOn F ([[-r, r]] ×ℂ [[0, 2 * Real.pi]]) := by
    refine continuousOn_of_forall_continuousAt fun z hz ↦ ?_
    exact (ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (a : ℂ)) (f := fun w ↦ Complex.cosh r -
      Complex.cosh w) (Complex.continuousAt_cpow_const_of_re_pos
      (cosh_sub_cosh_mem_slitPlane_union_zero hr hz) (Complex.ofReal_re a ▸ ha))
      (continuousAt_const.sub (Complex.continuous_cosh.continuousAt (x := z)))).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  let z1 : ℂ := ((-r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
  let z2 : ℂ := (r : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I
  have hdiff : DifferentiableOn ℂ F
      (Ioo (min z1.re z2.re) (max z1.re z2.re) ×ℂ Ioo (min z1.im z2.im) (max z1.im z2.im)) := by
    intro z hz
    simp only [z1, z2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      mul_one, zero_add, min_eq_left (by linarith : -r ≤ r), max_eq_right (by linarith : -r ≤ r),
      min_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      max_eq_right (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Complex.mem_reProdIm] at hz
    exact ((((differentiableAt_const (Complex.cosh (r : ℂ))).sub
      (Complex.differentiable_cosh z)).cpow (differentiableAt_const (a : ℂ))
      (cosh_sub_cosh_mem_slitPlane_of_open hr hz.2)).mul
      ((differentiableAt_const _).mul differentiableAt_id).cexp).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F z1 z2 (by convert hcont using 2 <;> simp [z1, z2]) hdiff
  simp only [z1, z2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    mul_one, zero_add, smul_eq_mul] at hrect
  let B : ℂ := ∫ x in (-r)..r, F x
  have hB : (hypBallTransformConst n : ℂ) * B = hypBallSelbergTransform n r (t : ℂ) := by
    rw [hypBallSelbergTransform_def]; congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hnn : 0 ≤ Real.cosh r - Real.cosh x := by
      rw [sub_nonneg, Real.cosh_le_cosh, abs_of_pos hr]; exact abs_le.mpr hx
    dsimp only [F]
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_cosh, ← Complex.ofReal_sub, Complex.ofReal_cpow hnn]
  have htop : (∫ x in (-r)..r, F ((x : ℂ) + (2 * Real.pi : ℝ) * I)) =
      (Real.exp (-2 * Real.pi * t) : ℂ) * B := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hper : Complex.cosh ((x : ℂ) + (2 * Real.pi : ℝ) * I) = Complex.cosh x := by
      simpa [mul_assoc] using Complex.cosh_periodic (x : ℂ)
    have hexp : Complex.exp (I * t * ((x : ℂ) + (2 * Real.pi : ℝ) * I)) =
        (Real.exp (-2 * Real.pi * t) : ℂ) * Complex.exp (I * t * x) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      calc I * t * ((x : ℂ) + (2 * Real.pi : ℝ) * I)
          = I * t * x + (I * I) * (2 * Real.pi * t : ℝ) := by push_cast; ring
        _ = ((-2 * Real.pi * t : ℝ) : ℂ) + I * t * x := by rw [Complex.I_mul_I]; push_cast; ring
    dsimp only [F]; rw [hper, hexp]; ring
  let Rint : ℂ := ∫ y in (0 : ℝ)..(2 * Real.pi),
    (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-t * y)
  have hright : (∫ y in (0 : ℝ)..(2 * Real.pi), F (r + y * I)) =
      Complex.exp (I * t * r) * Rint := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp : Complex.exp (I * t * (r + y * I)) =
        Complex.exp (I * t * r) * (Real.exp (-t * y) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      calc I * t * (r + y * I) = I * t * r + (I * I) * (t * y : ℝ) := by push_cast; ring
        _ = I * t * r + (-t * y : ℝ) := by rw [Complex.I_mul_I]; push_cast; ring
    dsimp only [F]; rw [hexp]; ring
  have hleft : (∫ y in (0 : ℝ)..(2 * Real.pi), F (((-r : ℝ) : ℂ) + y * I)) =
      Complex.exp (-I * t * r) * starRingEnd ℂ Rint := by
    rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have harg : (Complex.cosh r - Complex.cosh (r + y * I)).arg ≠ Real.pi := fun hpi ↦ by
      have := cosh_sub_cosh_right_re r y ▸ (Complex.arg_eq_pi_iff.mp hpi).1
      nlinarith [Real.cosh_pos r, Real.cos_le_one y]
    have hcosh_conj : Complex.cosh (((-r : ℝ) : ℂ) + y * I) =
        starRingEnd ℂ (Complex.cosh (r + y * I)) := by
      rw [cosh_ofReal_add_mul_I, cosh_ofReal_add_mul_I, Real.cosh_neg, Real.sinh_neg]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    have hpow_conj : (Complex.cosh r - Complex.cosh (((-r : ℝ) : ℂ) + y * I)) ^ (a : ℂ) =
        starRingEnd ℂ ((Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ)) := by
      rw [hcosh_conj, show Complex.cosh r - starRingEnd ℂ (Complex.cosh (r + y * I)) =
        starRingEnd ℂ (Complex.cosh r - Complex.cosh (r + y * I)) by
          rw [← Complex.ofReal_cosh, map_sub, Complex.conj_ofReal],
        Complex.conj_cpow _ _ harg, Complex.conj_ofReal]
    have hexp : Complex.exp (I * t * (((-r : ℝ) : ℂ) + y * I)) =
        Complex.exp (-I * t * r) * (Real.exp (-t * y) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      calc I * t * (((-r : ℝ) : ℂ) + y * I)
          = -I * t * r + (I * I) * (t * y : ℝ) := by push_cast; ring
        _ = -I * t * r + (-t * y : ℝ) := by rw [Complex.I_mul_I]; push_cast; ring
    dsimp only [F]; rw [hexp, hpow_conj, map_mul, Complex.conj_ofReal]; ring
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hden : (1 : ℂ) - (Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [show (∫ x in (-r)..r, F ((x : ℂ) + (0 : ℝ) * I)) = B by simp [B], htop, hright, hleft]
    at hrect
  have hB_sol : B = (-I / (1 - Real.exp (-2 * Real.pi * t))) * Rint * Complex.exp (I * t * r) +
      starRingEnd ℂ ((-I / (1 - Real.exp (-2 * Real.pi * t))) * Rint) *
        Complex.exp (-I * t * r) := by
    have hstar : starRingEnd ℂ (-I / (1 - (Real.exp (-2 * Real.pi * t) : ℂ))) =
        I / (1 - (Real.exp (-2 * Real.pi * t) : ℂ)) := by
      simp only [map_div₀, map_sub, map_neg, map_one, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [map_mul, hstar]; apply mul_left_cancel₀ hden
    have hB_eq : (1 - (Real.exp (-2 * Real.pi * t) : ℂ)) * B =
        (-I) * Rint * Complex.exp (I * t * r) +
          I * starRingEnd ℂ Rint * Complex.exp (-I * t * r) := by linear_combination hrect
    calc (1 - (Real.exp (-2 * Real.pi * t) : ℂ)) * B
        = (-I / (1 - ↑(Real.exp (-2 * Real.pi * t))) * (1 - ↑(Real.exp (-2 * Real.pi * t)))) *
              Rint * Complex.exp (I * t * r) +
            (I / (1 - ↑(Real.exp (-2 * Real.pi * t))) * (1 - ↑(Real.exp (-2 * Real.pi * t)))) *
              starRingEnd ℂ Rint * Complex.exp (-I * t * r) := by
            rw [hB_eq, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      _ = _ := by ring
  rw [← hB, hB_sol, hypBallContourCoeff_def, ha_cast]
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Factorization of `cosh r - cosh (r + i y)` along the right vertical contour segment. -/
theorem cosh_sub_cosh_right_factor (r y : ℝ) :
    Complex.cosh r - Complex.cosh (r + y * I) =
      ((Real.exp r / 2 : ℝ) : ℂ) * (1 - Complex.exp (y * I)) *
        (1 - Complex.exp ((-2 * r : ℂ) - y * I)) := by
  change (Complex.exp (r : ℂ) + Complex.exp (-r : ℂ)) / 2 -
    (Complex.exp ((r : ℂ) + y * I) + Complex.exp (-((r : ℂ) + y * I))) / 2 = _
  have h1 : Complex.exp (r : ℂ) = (Real.exp r : ℂ) := (Complex.ofReal_exp r).symm
  have h2 : Complex.exp (-r : ℂ) = (Real.exp r : ℂ) * Complex.exp (-2 * r : ℂ) := by
    rw [show (-r : ℂ) = (r : ℂ) + (-2 * r : ℂ) by ring, Complex.exp_add, h1]
  have h4 : Complex.exp (-((r : ℂ) + y * I)) =
      (Real.exp r : ℂ) * Complex.exp ((-2 * r : ℂ) - y * I) := by
    rw [show -((r : ℂ) + y * I) = (r : ℂ) + ((-2 * r : ℂ) - y * I) by ring, Complex.exp_add, h1]
  have h5 : Complex.exp (y * I) * Complex.exp ((-2 * r : ℂ) - y * I) =
      Complex.exp (-2 * r : ℂ) := by rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2, Complex.exp_add, h1, h4, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination -(((Real.exp r : ℂ) / 2) * h5)

/-- Chord-length upper bound `‖1 - exp (y * I)‖ ≤ |y|` for real `y`. -/
theorem norm_one_sub_exp_mul_I_le (y : ℝ) : ‖1 - Complex.exp (y * I)‖ ≤ |y| := by
  have h1 : Complex.exp (y * I) - 1 = ∫ u in (0 : ℝ)..y, I * Complex.exp (u * I) := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
      (f := fun u : ℝ ↦ Complex.exp (u * I)) (f' := fun u : ℝ ↦ I * Complex.exp (u * I))
      (fun u _ ↦ (((hasDerivAt_id u).ofReal_comp.mul_const I).cexp).congr_deriv
        (by simp [mul_comm]))
      (Continuous.intervalIntegrable (by fun_prop) 0 y)).symm
  rw [norm_sub_rev, h1]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
    (f := fun u : ℝ ↦ I * Complex.exp (u * I)) (C := 1) fun u _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cosh_sub_cosh_right_le {r y : ℝ} (hr : 0 ≤ r) :
    ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ≤ Real.exp r * |y| ∧
      ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ≤ 2 * Real.exp r := by
  have h2 : ‖1 - Complex.exp ((-2 * r : ℂ) - y * I)‖ ≤ 2 := (norm_sub_le _ _).trans (by
    have hre : ((-2 * r : ℂ) - (y : ℂ) * I).re = -2 * r := by simp [Complex.sub_re, Complex.mul_re]
    rw [norm_one, Complex.norm_exp, hre]
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * r ≤ 0)])
  have h1b : ‖1 - Complex.exp (y * I)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)
  rw [cosh_sub_cosh_right_factor, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h1a := norm_one_sub_exp_mul_I_le y
  exact ⟨(mul_le_mul (mul_le_mul_of_nonneg_left h1a (by positivity)) h2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring),
    (mul_le_mul (mul_le_mul_of_nonneg_left h1b (by positivity)) h2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)⟩

/-- Norm of a complex power with positive real exponent `a`: `‖z ^ (a : ℂ)‖ = ‖z‖ ^ a`. -/
theorem norm_cpow_ofReal_exponent (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  by_cases hz : z = 0
  · subst hz; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha.ne'), Real.zero_rpow ha.ne']
  · rw [Complex.norm_cpow_of_ne_zero hz, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Real.exp_zero, div_one]

/-- Exponential decay `exp (-c t)` is dominated by any negative power `t ^ (-α)` for `t ≥ 1`. -/
theorem exp_neg_mul_le_rpow_neg (c α : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t → Real.exp (-c * t) ≤ C * t ^ (-α) := by
  let N : ℕ := ⌈α⌉₊
  refine ⟨(N.factorial : ℝ) / c ^ N, by positivity, fun t ht ↦ ?_⟩
  have hpow := Real.pow_div_factorial_le_exp (c * t) (by positivity) N
  have hexp_inv : Real.exp (-c * t) ≤ (N.factorial : ℝ) / (c * t) ^ N := by
    rw [show -c * t = -(c * t) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    calc (Real.exp (c * t))⁻¹ * (c * t) ^ N
        = (N.factorial : ℝ) * ((Real.exp (c * t))⁻¹ * ((c * t) ^ N / (N.factorial : ℝ))) := by
            field_simp
      _ ≤ (N.factorial : ℝ) * ((Real.exp (c * t))⁻¹ * Real.exp (c * t)) := by gcongr
      _ = (N.factorial : ℝ) := by rw [inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  have ht_pow : t ^ α ≤ (t ^ N : ℝ) := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil α)
  rw [div_eq_mul_inv, mul_comm (N.factorial : ℝ), mul_pow, mul_inv] at hexp_inv
  rw [Real.rpow_neg (by linarith)]
  exact hexp_inv.trans ((by gcongr : ((c ^ N)⁻¹ * (t ^ N)⁻¹) * (N.factorial : ℝ) ≤
    ((c ^ N)⁻¹ * (t ^ α)⁻¹) * (N.factorial : ℝ)).trans_eq (by rw [div_eq_mul_inv]; ring))

private lemma integral_zero_pi_rpow_mul_exp_neg_le {b : ℝ} (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) :
    ∫ y in (0 : ℝ)..Real.pi, y ^ b * Real.exp (-t * y) ≤ Real.Gamma (b + 1) * t ^ (-(b + 1)) := by
  have hval : ∫ y in Ioi (0 : ℝ), y ^ b * Real.exp (-t * y) =
      Real.Gamma (b + 1) * t ^ (-(b + 1)) := by
    have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := b) (b := t)
      one_pos (by linarith) ht
    simp only [Real.rpow_one, div_one, mul_one] at h; rw [h, mul_comm]
  have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ b * Real.exp (-t * y)) (Ioi 0) := by
    by_contra hni; rw [integral_undef hni] at hval
    have hpos : 0 < Real.Gamma (b + 1) * t ^ (-(b + 1)) :=
      mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos ht (-(b + 1)))
    linarith
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← hval]
  refine setIntegral_mono_set hIoi ?_ (Eventually.of_forall fun _ hy ↦ hy.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le

/-- Laplace-type tail integral bound on `[0, 2π]` splitting at `π`. -/
theorem integral_zero_two_pi_tail_bound {g : ℝ → ℝ} (hg : Continuous g) {b M₁ M₂ Cπ t : ℝ}
    (hb : 0 ≤ b) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (ht : 0 < t)
    (hπ_exp : Real.exp (-Real.pi * t) ≤ Cπ * t ^ (-(b + 1)))
    (h1 : ∀ y ∈ Icc (0 : ℝ) Real.pi, g y ≤ M₁ * (y ^ b * Real.exp (-t * y)))
    (h2 : ∀ y ∈ Icc Real.pi (2 * Real.pi), g y ≤ M₂ * Real.exp (-t * Real.pi)) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), g y ≤
      (M₁ * Real.Gamma (b + 1) + Real.pi * M₂ * Cπ) * t ^ (-(b + 1)) := by
  have hsplit : ∫ y in (0 : ℝ)..(2 * Real.pi), g y =
      (∫ y in (0 : ℝ)..Real.pi, g y) + ∫ y in Real.pi..(2 * Real.pi), g y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 Real.pi) (hg.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hI1 : ∫ y in (0 : ℝ)..Real.pi, g y ≤ M₁ * (Real.Gamma (b + 1) * t ^ (-(b + 1))) := by
    have hmaj : IntervalIntegrable (fun y : ℝ ↦ M₁ * (y ^ b * Real.exp (-t * y)))
        volume 0 Real.pi :=
      (continuous_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr hb).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        0 Real.pi
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
      (hg.intervalIntegrable 0 Real.pi) hmaj h1
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (integral_zero_pi_rpow_mul_exp_neg_le hb ht) hM₁)
  have hI2 : ∫ y in Real.pi..(2 * Real.pi), g y ≤ Real.pi * M₂ * (Cπ * t ^ (-(b + 1))) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hg.intervalIntegrable Real.pi (2 * Real.pi))
      (intervalIntegrable_const (μ := (volume : Measure ℝ))) h2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (2 * Real.pi - Real.pi : ℝ) = Real.pi by ring] at hmono
    rw [show -Real.pi * t = -t * Real.pi by ring] at hπ_exp
    exact hmono.trans ((by gcongr : Real.pi * (M₂ * Real.exp (-t * Real.pi)) ≤
      Real.pi * (M₂ * (Cπ * t ^ (-(b + 1))))).trans_eq (by ring))
  rw [hsplit]; linarith

private lemma integral_cosh_right_tail_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C > 0, ∀ {r t : ℝ}, 0 ≤ r → 1 ≤ t →
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ^ a * y ^ k * Real.exp (-t * y)) ≤
        C * Real.exp (a * r) * t ^ (-(a + k + 1)) := by
  obtain ⟨Cπ, hCπ, hπ_exp⟩ := exp_neg_mul_le_rpow_neg Real.pi (a + k + 1) Real.pi_pos
  refine ⟨Real.Gamma (a + k + 1) + Real.pi * (2 ^ a * (2 * Real.pi) ^ k) * Cπ, by positivity,
    fun {r t} hr ht ↦ ?_⟩
  have hg : Continuous fun y : ℝ ↦
      ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ^ a * y ^ k * Real.exp (-t * y) :=
    (((continuous_const.sub (Complex.continuous_cosh.comp (by fun_prop))).norm.rpow_const
      fun _ ↦ Or.inr ha.le).mul (continuous_id.pow k)).mul (by fun_prop)
  refine (integral_zero_two_pi_tail_bound hg (b := a + k) (M₁ := Real.exp (a * r))
    (M₂ := 2 ^ a * (2 * Real.pi) ^ k * Real.exp (a * r)) (by positivity) (by positivity)
    (by positivity) (by linarith) (by simpa [add_assoc] using hπ_exp t ht) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_)).trans_eq (by ring)
  · have hnorm := (norm_cosh_sub_cosh_right_le (y := y) hr).1
    rw [abs_of_nonneg hy.1] at hnorm
    have hrpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm ha.le).trans_eq
      (by rw [Real.mul_rpow (Real.exp_pos r).le hy.1, ← Real.exp_mul, mul_comm r a])
    have hpow : y ^ a * y ^ k = y ^ (a + k) := by
      rcases eq_or_lt_of_le hy.1 with rfl | hypos
      · rw [Real.zero_rpow ha.ne', zero_mul, Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_natCast y k, ← Real.rpow_add hypos]
    have hyk_nn : 0 ≤ y ^ k := pow_nonneg hy.1 k
    calc _ ≤ (Real.exp (a * r) * y ^ a) * y ^ k * Real.exp (-t * y) := by gcongr
      _ = Real.exp (a * r) * (y ^ (a + k) * Real.exp (-t * y)) := by rw [← hpow]; ring
  · have hnorm := (norm_cosh_sub_cosh_right_le (y := y) hr).2
    have hrpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm ha.le).trans_eq
      (by rw [Real.mul_rpow zero_le_two (Real.exp_pos r).le, ← Real.exp_mul, mul_comm r a])
    have hyk : y ^ k ≤ (2 * Real.pi) ^ k :=
      pow_le_pow_left₀ (by linarith [Real.pi_pos, hy.1]) hy.2 k
    have hexp : Real.exp (-t * y) ≤ Real.exp (-t * Real.pi) :=
      Real.exp_le_exp.mpr (by nlinarith [hy.1])
    have hyk_nn : 0 ≤ y ^ k := pow_nonneg (by linarith [Real.pi_pos, hy.1]) k
    exact (by gcongr : _ ≤ (2 ^ a * Real.exp (a * r)) * (2 * Real.pi) ^ k *
      Real.exp (-t * Real.pi)).trans_eq (by ring)

/-- Uniform upper bound on the contour prefactor `‖-i / (1 - exp (-2 π t))‖` for `t ≥ 1`. -/
theorem norm_contour_prefactor_le {t : ℝ} (ht : 1 ≤ t) :
    ‖(-I / (1 - Real.exp (-2 * Real.pi * t)) : ℂ)‖ ≤ (1 - Real.exp (-2 * Real.pi))⁻¹ := by
  have hc0 : 0 < 1 - Real.exp (-2 * Real.pi) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  rw [norm_div, norm_neg, Complex.norm_I, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hden_pos.le, one_div]
  exact inv_anti₀ hc0 (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) 1)

/-- Uniform decay bound on the contour coefficient
`PaperLib.HyperbolicLattice.hypBallContourCoeff n r t`:
for `2 ≤ n`, there exists `C > 0` such that for all `r ≥ 1` and `t ≥ 1`,
`‖hypBallContourCoeff n r t‖ ≤ C * exp (((n - 1) / 2) * r) * t ^ (-((n + 1) / 2))`. -/
theorem norm_hypBallContourCoeff_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {r t : ℝ}, 1 ≤ r → 1 ≤ t →
      ‖hypBallContourCoeff n r t‖ ≤
        C * Real.exp (((n - 1 : ℝ) / 2) * r) * t ^ (-(((n : ℝ) + 1) / 2)) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha_cast : (((n : ℝ) - 1) / 2 : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; ring
  obtain ⟨C₀, hC₀, htail⟩ := integral_cosh_right_tail_bound ha 0
  have hconst_pos := hypBallTransformConst_pos (by omega : 1 ≤ n)
  let c0 : ℝ := 1 - Real.exp (-2 * Real.pi)
  have hc0 : 0 < c0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  refine ⟨hypBallTransformConst n / c0 * C₀, by positivity, fun {r t} hr ht ↦ ?_⟩
  rw [hypBallContourCoeff_def, ha_cast, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hconst_pos.le]
  have hpref : ‖(-I / (1 - Real.exp (-2 * Real.pi * t)) : ℂ)‖ ≤ c0⁻¹ := norm_contour_prefactor_le ht
  have hint_norm : ‖∫ y in (0 : ℝ)..(2 * Real.pi),
        (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-t * y)‖ ≤
      C₀ * Real.exp (a * r) * t ^ (-(a + 1)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    have hcongr : ∀ y ∈ [[(0 : ℝ), 2 * Real.pi]],
        ‖(Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-t * y)‖ =
        ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ^ a * y ^ 0 * Real.exp (-t * y) := fun y _ ↦ by
      rw [norm_mul, norm_cpow_ofReal_exponent _ ha, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    exact (htail (by linarith) ht).trans_eq (by simp)
  exact (by gcongr : _ ≤ hypBallTransformConst n * c0⁻¹ *
    (C₀ * Real.exp (a * r) * t ^ (-(a + 1)))).trans_eq (by
      rw [div_eq_mul_inv, show -(a + 1) = -(((n : ℝ) + 1) / 2) by dsimp only [a]; ring]
      dsimp only [a]; ring)

/-- Real differentiability and explicit `t`-derivative of
`PaperLib.HyperbolicLattice.hypBallContourCoeff n r` for `2 ≤ n` and `t > 0`. -/
theorem hasDerivAt_hypBallContourCoeff {n : ℕ} (hn : 2 ≤ n) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hypBallContourCoeff n r)
      ((hypBallTransformConst n : ℂ) *
        ((Complex.I * (2 * Real.pi * Real.exp (-2 * Real.pi * t)) /
            (1 - Real.exp (-2 * Real.pi * t)) ^ 2 : ℂ) *
          (∫ y in (0 : ℝ)..(2 * Real.pi),
            (Complex.cosh r - Complex.cosh (r + y * Complex.I)) ^ (((n : ℝ) - 1) / 2 : ℂ) *
              Real.exp (-t * y)) +
        (-Complex.I / (1 - Real.exp (-2 * Real.pi * t))) *
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            (Complex.cosh r - Complex.cosh (r + y * Complex.I)) ^ (((n : ℝ) - 1) / 2 : ℂ) *
              ((-y : ℝ) * Real.exp (-t * y)))) t := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha_cast : (a : ℂ) = (((n : ℝ) - 1) / 2 : ℂ) := by dsimp only [a]; push_cast; ring
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hden_ne : (1 - Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  let φ : ℝ → ℂ := fun z ↦ -I / (1 - Real.exp (-2 * Real.pi * z))
  have hφ : HasDerivAt φ (I * (2 * Real.pi * Real.exp (-2 * Real.pi * t)) /
      (1 - Real.exp (-2 * Real.pi * t)) ^ 2) t := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -2 * Real.pi * z) (-2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * Real.pi)
    have hr : HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-2 * Real.pi * z))
        (2 * Real.pi * Real.exp (-2 * Real.pi * t)) t := by
      convert hlin.exp.const_sub 1 using 1; ring
    have hden : HasDerivAt (fun z : ℝ ↦ (1 - Real.exp (-2 * Real.pi * z) : ℂ))
        ((2 * Real.pi * Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) t := by
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using hr.ofReal_comp
    convert (hden.inv hden_ne).const_mul (-I) using 1
    · funext z; simp only [φ, div_eq_mul_inv]; rfl
    · push_cast; ring
  let G : ℝ → ℝ → ℂ := fun z y ↦
    (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-z * y)
  let G' : ℝ → ℝ → ℂ := fun z y ↦
    (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * ((-y : ℝ) * Real.exp (-z * y))
  have hbase : Continuous fun y : ℝ ↦ (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) :=
    continuous_iff_continuousAt.mpr fun y ↦ ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (a : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (.inl (by
        rw [cosh_sub_cosh_right_re]
        exact mul_nonneg (Real.cosh_pos r).le (sub_nonneg.mpr (Real.cos_le_one y))))
        (Complex.ofReal_re a ▸ ha)) (by fun_prop)
  let bound : ℝ → ℝ := fun y ↦
    ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ^ a * |y| * Real.exp ((|t| + 1) * |y|)
  have hbound : ∀ᵐ y ∂volume,
      y ∈ Ι 0 (2 * Real.pi) → ∀ z ∈ Metric.ball t 1, ‖G' z y‖ ≤ bound y := by
    refine Eventually.of_forall fun y _ z hz ↦ ?_
    have hz_abs : |z| ≤ |t| + 1 := by
      have := abs_sub_le z t 0; rw [sub_zero, sub_zero] at this
      rw [Metric.mem_ball, Real.dist_eq] at hz; linarith
    have hexp_le : Real.exp (-z * y) ≤ Real.exp ((|t| + 1) * |y|) :=
      Real.exp_le_exp.mpr ((le_abs_self (-z * y)).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hz_abs (abs_nonneg y)))
    dsimp only [G', bound]
    rw [norm_mul, norm_cpow_ofReal_exponent _ ha, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, abs_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hderiv : ∀ᵐ y ∂volume, y ∈ Ι 0 (2 * Real.pi) →
      ∀ z ∈ Metric.ball t 1, HasDerivAt (fun w ↦ G w y) (G' z y) z := by
    refine Eventually.of_forall fun y _ z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℝ ↦ -w * y) (-y) z := by
      simpa using (hasDerivAt_id z).neg.mul_const y
    convert hlin.exp.ofReal_comp.const_mul
      ((Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ)) using 1
    dsimp only [G']; push_cast; ring
  have hJ := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun z ↦
      (hbase.mul (by fun_prop)).continuousOn.aestronglyMeasurable measurableSet_uIoc)
    (Continuous.intervalIntegrable (hbase.mul (by fun_prop)) 0 (2 * Real.pi))
    ((hbase.mul (by fun_prop)).continuousOn.aestronglyMeasurable measurableSet_uIoc) hbound
    (Continuous.intervalIntegrable
      ((((continuous_const.sub (Complex.continuous_cosh.comp (by fun_prop))).norm.rpow_const
        fun _ ↦ Or.inr ha.le).mul continuous_abs).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))) 0 (2 * Real.pi))
    hderiv).2
  convert (hφ.mul hJ).const_mul (hypBallTransformConst n : ℂ) using 1
  · funext z; simp [hypBallContourCoeff_def, φ, ha_cast, mul_assoc]
  · simp [φ, G', ha_cast]

/-- Uniform decay bound on the `t`-derivative of
`PaperLib.HyperbolicLattice.hypBallContourCoeff n r`:
for `2 ≤ n`, there exists `C > 0` such that for all `r ≥ 1` and `t ≥ 1`,
`DifferentiableAt ℝ (hypBallContourCoeff n r) t` and
`‖deriv (hypBallContourCoeff n r) t‖ ≤ C * exp (((n - 1) / 2) * r) * t ^ (-((n + 3) / 2))`. -/
theorem norm_deriv_hypBallContourCoeff_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {r t : ℝ}, 1 ≤ r → 1 ≤ t →
      DifferentiableAt ℝ (hypBallContourCoeff n r) t ∧
        ‖deriv (hypBallContourCoeff n r) t‖ ≤
          C * Real.exp (((n - 1 : ℝ) / 2) * r) * t ^ (-(((n : ℝ) + 3) / 2)) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha_cast : (((n : ℝ) - 1) / 2 : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; ring
  have hconst_pos := hypBallTransformConst_pos (by omega : 1 ≤ n)
  let c0 : ℝ := 1 - Real.exp (-2 * Real.pi)
  have hc0 : 0 < c0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  obtain ⟨C₁, hC₁, hJ_bd⟩ := integral_cosh_right_tail_bound ha 0
  obtain ⟨C₂, hC₂, hJ'_bd⟩ := integral_cosh_right_tail_bound ha 1
  obtain ⟨Cexp, hCexp, hexp_bd⟩ := exp_neg_mul_le_rpow_neg (2 * Real.pi) 1 (by positivity)
  let C : ℝ := hypBallTransformConst n * (2 * Real.pi * Cexp / c0 ^ 2 * C₁ + c0⁻¹ * C₂)
  refine ⟨C, by positivity, fun {r t} hr ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hderiv := hasDerivAt_hypBallContourCoeff hn r ht_pos
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [hderiv.deriv, ha_cast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hconst_pos.le]
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hden_ge : c0 ≤ 1 - Real.exp (-2 * Real.pi * t) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) 1
  have hJ_norm : ‖∫ y in (0 : ℝ)..(2 * Real.pi),
        (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-t * y)‖ ≤
      C₁ * Real.exp (a * r) * t ^ (-(a + 1)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    have hcongr : ∀ y ∈ [[(0 : ℝ), 2 * Real.pi]],
        ‖(Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-t * y)‖ =
        ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ^ a * y ^ 0 * Real.exp (-t * y) := fun y _ ↦ by
      rw [norm_mul, norm_cpow_ofReal_exponent _ ha, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    exact (hJ_bd (by linarith) ht).trans_eq (by simp)
  have hφ'_norm : ‖(I * (2 * Real.pi * Real.exp (-2 * Real.pi * t)) /
        (1 - Real.exp (-2 * Real.pi * t)) ^ 2 : ℂ)‖ ≤
      2 * Real.pi * Cexp / c0 ^ 2 * t ^ (-1 : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hden_pos.le]
    have hexp_t := hexp_bd t ht; rw [show -(2 * Real.pi) * t = -2 * Real.pi * t by ring] at hexp_t
    exact (by gcongr : _ ≤ 2 * Real.pi * (Cexp * t ^ (-1 : ℝ)) / c0 ^ 2).trans_eq (by ring)
  have hterm1 := (norm_mul _ _).trans_le ((mul_le_mul hφ'_norm hJ_norm (norm_nonneg _)
    (by positivity)).trans_eq (by
      rw [show 2 * Real.pi * Cexp / c0 ^ 2 * t ^ (-1 : ℝ) * (C₁ * Real.exp (a * r) * t ^ (-(a + 1)))
        = (2 * Real.pi * Cexp / c0 ^ 2 * C₁) * Real.exp (a * r) * (t ^ (-1 : ℝ) * t ^ (-(a + 1)))
        by ring, ← Real.rpow_add ht_pos,
        show (-1 : ℝ) + -(a + 1) = -(((n : ℝ) + 3) / 2) by dsimp only [a]; ring]))
  have hJ'_norm : ‖∫ y in (0 : ℝ)..(2 * Real.pi),
        (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * ((-y : ℝ) * Real.exp (-t * y))‖ ≤
      C₂ * Real.exp (a * r) * t ^ (-(((n : ℝ) + 3) / 2)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    have hcongr : ∀ y ∈ [[(0 : ℝ), 2 * Real.pi]],
        ‖(Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * ((-y : ℝ) * Real.exp (-t * y))‖ =
        ‖Complex.cosh r - Complex.cosh (r + y * I)‖ ^ a * y ^ 1 * Real.exp (-t * y) :=
      fun y hy ↦ by
        rw [uIcc_of_le (by positivity)] at hy
        rw [norm_mul, norm_cpow_ofReal_exponent _ ha, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hy.1, pow_one, mul_assoc]
    rw [intervalIntegral.integral_congr hcongr]
    exact (hJ'_bd (by linarith) ht).trans_eq (by congr 2; dsimp only [a]; push_cast; ring)
  have hterm2 := (norm_mul _ _).trans_le (mul_le_mul (norm_contour_prefactor_le ht) hJ'_norm
    (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
    hconst_pos.le).trans_eq (by dsimp only [C, a, c0]; ring)

end ContourDecomposition

section Witnesses

/-- Non-vacuity witness: the 3-dimensional hyperbolic ball Selberg transform at `r = 1`, `t = i`
has strictly positive real part and is therefore nonzero. -/
theorem hypBallSelbergTransform_three_I_ne_zero :
    hypBallSelbergTransform 3 1 Complex.I ≠ 0 := by
  intro h
  have hpos := (hypBallSelbergTransform_imag_pos (n := 3) (by decide) zero_lt_one 1).1
  simp only [Complex.ofReal_one, mul_one] at hpos
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem hypBallSelbergTransform_three_pi_ne_zero :
    hypBallSelbergTransform 3 1 (Real.pi : ℂ) ≠ 0 := by
  rw [hypBallSelbergTransform_three zero_le_one Real.pi_ne_zero, mul_one, Real.sin_pi,
    Real.cos_pi]
  have hval : 0 < 2 * Real.pi * (2 * Real.cosh 1 * 0 / (Real.pi * (1 + Real.pi ^ 2)) -
      2 * Real.sinh 1 * (-1) / (1 + Real.pi ^ 2)) := by
    have : 2 * Real.cosh 1 * 0 / (Real.pi * (1 + Real.pi ^ 2)) -
        2 * Real.sinh 1 * (-1) / (1 + Real.pi ^ 2) =
        2 * Real.sinh 1 / (1 + Real.pi ^ 2) := by ring
    rw [this]
    positivity
  exact Complex.ofReal_ne_zero.mpr hval.ne'

private theorem hypBallContourCoeff_three_pi_ne_zero :
    hypBallContourCoeff 3 1 Real.pi ≠ 0 := by
  intro h
  have hsum := hypBallSelbergTransform_eq_conj_sum (n := 3) (by decide) zero_lt_one Real.pi_pos
  rw [h, map_zero, zero_mul, zero_mul, add_zero] at hsum
  exact hypBallSelbergTransform_three_pi_ne_zero hsum

end Witnesses

end PaperLib.HyperbolicLattice
