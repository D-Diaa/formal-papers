module

public import PaperLib.Dynamics.Flow.OttAntonsen.PoissonKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ott–Antonsen Continuity Reduction and Polar Invariant Curves

Exact reduction of the sinusoidal mean-field continuity PDE on $S^1$ to the complex
Ott–Antonsen Riccati ODE along the circular Poisson kernel manifold, unit-disk and unit-circle
invariance via integrating factors, spectral neutrality of interior equilibria, planar polar
coordinate reduction, invariant-curve method-of-characteristics PDEs, mass conservation for
$2\pi$-periodic advection–diffusion equations, and explicit non-vacuity and sharpness witnesses.

## Main definitions

- `PaperLib.Dynamics.sinusoidalVelocity`, `PaperLib.Dynamics.sinusoidalVelocity_def`: sinusoidal
  mean-field angular velocity field $v_{\omega,\alpha,Z}(\theta)$.
- `PaperLib.Dynamics.ottAntonsenVectorField`, `PaperLib.Dynamics.ottAntonsenVectorField_def`:
  Ott–Antonsen complex Riccati vector field $F_{\omega,\alpha,Z}(a)$.
- `PaperLib.Dynamics.polarDriftRadial`, `PaperLib.Dynamics.polarDriftRadial_def`,
  `PaperLib.Dynamics.polarDriftAngular`, `PaperLib.Dynamics.polarDriftAngular_def`: planar polar
  radial and angular drift components.

## Main results

- `PaperLib.Dynamics.sinusoidalVelocity_eq_sub_conj`,
  `PaperLib.Dynamics.ofReal_sinusoidalVelocity_eq_sub_conj`,
  `PaperLib.Dynamics.sinusoidalVelocity_periodic`,
  `PaperLib.Dynamics.hasDerivAt_sinusoidalVelocity`,
  `PaperLib.Dynamics.contDiff_sinusoidalVelocity`,
  `PaperLib.Dynamics.hasDerivAt_ottAntonsenVectorField`: regularity, periodicity, and complex
  derivatives of the sinusoidal flow and Ott–Antonsen vector field.
- `PaperLib.Dynamics.hasDerivAt_circularPoissonKernel_time`,
  `PaperLib.Dynamics.hasDerivAt_circularPoissonKernel_angle`,
  `PaperLib.Dynamics.contDiff_circularPoissonKernel`,
  `PaperLib.Dynamics.ottAntonsen_continuity_equation`: exact Ott–Antonsen continuity equation
  reduction on $\|a(t)\| < 1$.
- `PaperLib.Dynamics.hasDerivAt_normSq_of_hasDerivAt_ottAntonsen`,
  `PaperLib.Dynamics.hasDerivAt_normSq_eq_zero_of_norm_eq_one`,
  `PaperLib.Dynamics.one_sub_normSq_eq_of_hasDerivAt_ottAntonsen`,
  `PaperLib.Dynamics.norm_eq_one_of_hasDerivAt_ottAntonsen`,
  `PaperLib.Dynamics.norm_lt_one_of_hasDerivAt_ottAntonsen`,
  `PaperLib.Dynamics.norm_le_one_of_hasDerivAt_ottAntonsen`: modulus evolution and disk/circle
  invariance.
- `PaperLib.Dynamics.re_cexp_conj_mul_eq_zero_of_ottAntonsen_fixedPt`,
  `PaperLib.Dynamics.re_eigenvalue_eq_zero_of_ottAntonsen_fixedPt`: spectral neutrality at interior
  equilibria.
- `PaperLib.Dynamics.polarDriftRadial_eq_cos_sin`, `PaperLib.Dynamics.polarDriftRadial_eq_div`,
  `PaperLib.Dynamics.polarDriftAngular_eq_cos_sin`, `PaperLib.Dynamics.polarDriftAngular_eq_div`,
  `PaperLib.Dynamics.hasDerivAt_polar_of_planarODE`,
  `PaperLib.Dynamics.hasDerivAt_planarODE_of_polar`,
  `PaperLib.Dynamics.hasDerivAt_polar_complex`: planar polar ODE reduction.
- `PaperLib.Dynamics.invariantCurve_pde_of_hasFDerivAt`,
  `PaperLib.Dynamics.hasDerivAt_invariantCurve_of_pde`,
  `PaperLib.Dynamics.contDiffOn_integral_advectionDiffusion`,
  `PaperLib.Dynamics.hasDerivAt_integral_advectionDiffusion_eq_zero`,
  `PaperLib.Dynamics.deriv_integral_advectionDiffusion_eq_zero`: invariant-curve PDE and
  advection–diffusion mass conservation.

Explicit non-vacuity and boundary sharpness examples for interior neutral equilibria, boundary
hyperbolic equilibria, invariant radial curves, and $2\pi$-periodic advection–diffusion traveling
waves are included at the end of the file.

## References

- E. Ott and T. M. Antonsen, *Low dimensional behavior of large systems of globally coupled
  oscillators*, Chaos 18 (2008), 037113, doi:10.1063/1.2930766.
- E. Ott and T. M. Antonsen, *Long time evolution of phase oscillator systems*, Chaos 19 (2009),
  023117, doi:10.1063/1.3136851.
- S. A. Marvel, R. E. Mirollo, and S. H. Strogatz, *Identical phase oscillators with global
  sinusoidal coupling evolve by Möbius group action*, Chaos 19 (2009), 043125,
  doi:10.1063/1.3247089.
- B. Pietras and A. Daffertshofer, *Ott-Antonsen attractiveness for parameter-dependent oscillatory
  systems*, Chaos 26 (2016), 103101, doi:10.1063/1.4963371.
- J. R. Engelbrecht and R. Mirollo, *Is the Ott-Antonsen manifold attracting?*, Physical Review
  Research 2 (2020), 023057, doi:10.1103/PhysRevResearch.2.023057.
- S. H. Strogatz, *Nonlinear Dynamics and Chaos*, 2nd ed., CRC Press, 2018,
  doi:10.1201/9780429492563.
- S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems and Chaos*, Springer, 1990,
  doi:10.1007/978-1-4757-4067-7.
-/

public section

open MeasureTheory
open scoped Interval

namespace PaperLib.Dynamics

private lemma cexp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = ⟨Real.cos θ, -Real.sin θ⟩ :=
  Complex.ext (by simp [Complex.exp_re, Real.cos_neg]) (by simp [Complex.exp_im, Real.sin_neg])

private lemma norm_cexp_neg_I_aux (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg]
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma one_sub_mul_cexp_ne_zero_aux {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    1 - a * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
  intro h
  have hnorm : ‖a * Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, norm_cexp_neg_I_aux, mul_one] at hnorm
  linarith

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).im) f'.im t := by
  simpa only [Function.comp_def, Complex.imCLM_apply] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_normSq_complex {a : ℝ → ℂ} {a' : ℂ} {t : ℝ}
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s ↦ ‖a s‖ ^ 2) (2 * (a' * starRingEnd ℂ (a t)).re) t := by
  have hre := hasDerivAt_re ha
  have him := hasDerivAt_im ha
  have hsq := (hre.fun_mul hre).fun_add (him.fun_mul him)
  have hfun : (fun s ↦ ‖a s‖ ^ 2) = fun s ↦ (a s).re * (a s).re + (a s).im * (a s).im := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hval : a'.re * (a t).re + (a t).re * a'.re + (a'.im * (a t).im + (a t).im * a'.im) =
      2 * (a' * starRingEnd ℂ (a t)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hfun, ← hval]
  exact hsq

/-! ### Sinusoidal continuity flow and Ott–Antonsen Riccati vector field -/

/-- Sinusoidal mean-field angular velocity field
$v_{\omega, \alpha, Z}(\theta) = \omega + \mathrm{Im}(e^{-i(\theta + \alpha)} Z)$. -/
noncomputable def sinusoidalVelocity (ω α : ℝ) (Z : ℂ) (θ : ℝ) : ℝ :=
  ω + (Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z).im

/-- Definitional unfolding of `PaperLib.Dynamics.sinusoidalVelocity`. -/
@[grind =]
theorem sinusoidalVelocity_def (ω α : ℝ) (Z : ℂ) (θ : ℝ) :
    sinusoidalVelocity ω α Z θ =
      ω + (Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z).im := by
  rfl

/-- Complexified conjugate-difference representation of `PaperLib.Dynamics.sinusoidalVelocity`. -/
theorem ofReal_sinusoidalVelocity_eq_sub_conj (ω α : ℝ) (Z : ℂ) (θ : ℝ) :
    (sinusoidalVelocity ω α Z θ : ℂ) =
      (ω : ℂ) +
        (Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z -
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * starRingEnd ℂ Z) /
          (2 * Complex.I) := by
  let U : ℂ := Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z
  have hconj : starRingEnd ℂ U =
      Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * starRingEnd ℂ Z := by
    simp only [U, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
  rw [sinusoidalVelocity_def, Complex.ofReal_add]
  exact congrArg ((ω : ℂ) + ·) (hconj ▸ Complex.im_eq_sub_conj U)

/-- Conjugate-difference real-part representation of `PaperLib.Dynamics.sinusoidalVelocity`. -/
theorem sinusoidalVelocity_eq_sub_conj (ω α : ℝ) (Z : ℂ) (θ : ℝ) :
    sinusoidalVelocity ω α Z θ =
      ω +
        ((Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z -
          Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * starRingEnd ℂ Z) /
          (2 * Complex.I)).re := by
  have h := congr_arg Complex.re (ofReal_sinusoidalVelocity_eq_sub_conj ω α Z θ)
  simpa only [Complex.ofReal_re, Complex.add_re] using h

/-- The sinusoidal mean-field velocity `PaperLib.Dynamics.sinusoidalVelocity` is $2\pi$-periodic. -/
theorem sinusoidalVelocity_periodic (ω α : ℝ) (Z : ℂ) :
    Function.Periodic (sinusoidalVelocity ω α Z) (2 * Real.pi) := by
  intro θ
  have hsub : -Complex.I * (((θ + 2 * Real.pi) + α : ℝ) : ℂ) =
      -Complex.I * ((θ + α : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [sinusoidalVelocity_def, sinusoidalVelocity_def, hsub, Complex.exp_periodic.sub_eq]

/-- Phase derivative of `PaperLib.Dynamics.sinusoidalVelocity`:
$\partial_\theta v_{\omega,\alpha,Z}(\theta) = -\mathrm{Re}(e^{-i(\theta + \alpha)} Z)$. -/
theorem hasDerivAt_sinusoidalVelocity (ω α : ℝ) (Z : ℂ) (θ : ℝ) :
    HasDerivAt (sinusoidalVelocity ω α Z)
      (-(Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z).re) θ := by
  have hlin : HasDerivAt (fun φ : ℝ ↦ -Complex.I * ((φ + α : ℝ) : ℂ)) (-Complex.I) θ := by
    have h1 : HasDerivAt (fun φ : ℝ ↦ ((φ + α : ℝ) : ℂ)) 1 θ := by
      simpa [Complex.ofReal_add] using Complex.ofRealCLM.hasDerivAt.add_const (α : ℂ)
    simpa using h1.const_mul (-Complex.I)
  have hexp :
      HasDerivAt (fun φ : ℝ ↦ Complex.exp (-Complex.I * ((φ + α : ℝ) : ℂ)) * Z)
        (-Complex.I * Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z) θ := by
    simpa [mul_comm, mul_assoc] using hlin.cexp.mul_const Z
  have him := hasDerivAt_im hexp
  have hval : (-Complex.I * Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z).im =
      -(Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z).re := by simp [mul_assoc]
  rw [hval] at him
  exact him.const_add ω

/-- For fixed parameters $(\omega, \alpha, Z)$, `PaperLib.Dynamics.sinusoidalVelocity` is smooth in
$\theta \in \mathbb{R}$. -/
theorem contDiff_sinusoidalVelocity (ω α : ℝ) (Z : ℂ) :
    ContDiff ℝ ⊤ (sinusoidalVelocity ω α Z) := by
  have hc : ContDiff ℝ ⊤ (fun θ : ℝ ↦ ((θ + α : ℝ) : ℂ)) := by
    have hsum := Complex.ofRealCLM.contDiff.add
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (α : ℂ)))
    simpa only [Complex.ofRealCLM_apply, ← Complex.ofReal_add] using hsum
  have hexp : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul hc)).mul contDiff_const
  exact contDiff_const.add (Complex.imCLM.contDiff.comp hexp)

/-- The Ott–Antonsen complex Riccati vector field
$F_{\omega,\alpha,Z}(a) = i\omega a + \frac{1}{2}(e^{-i\alpha} Z - e^{i\alpha}\bar{Z} a^2)$. -/
noncomputable def ottAntonsenVectorField (ω α : ℝ) (Z : ℂ) (a : ℂ) : ℂ :=
  Complex.I * (ω : ℂ) * a +
    (1 / 2 : ℂ) *
      (Complex.exp (-Complex.I * (α : ℂ)) * Z -
        Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a ^ 2)

/-- Definitional unfolding of `PaperLib.Dynamics.ottAntonsenVectorField`. -/
@[grind =]
theorem ottAntonsenVectorField_def (ω α : ℝ) (Z a : ℂ) :
    ottAntonsenVectorField ω α Z a =
      Complex.I * (ω : ℂ) * a +
        (1 / 2 : ℂ) *
          (Complex.exp (-Complex.I * (α : ℂ)) * Z -
            Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a ^ 2) := by
  rfl

/-- Complex derivative of `PaperLib.Dynamics.ottAntonsenVectorField` with respect to
$a \in \mathbb{C}$. -/
theorem hasDerivAt_ottAntonsenVectorField (ω α : ℝ) (Z a : ℂ) :
    HasDerivAt (ottAntonsenVectorField ω α Z)
      (Complex.I * (ω : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a) a := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.I * (ω : ℂ) * z) (Complex.I * (ω : ℂ)) a := by
    simpa using (hasDerivAt_id a).const_mul (Complex.I * (ω : ℂ))
  have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * a) a := by
    simpa [pow_one] using (hasDerivAt_id a).fun_pow 2
  have h3 := ((h2.const_mul (Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z)).const_sub
    (Complex.exp (-Complex.I * (α : ℂ)) * Z)).const_mul (1 / 2 : ℂ)
  have hderiv :
      Complex.I * (ω : ℂ) +
          (1 / 2 : ℂ) * (-(Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * (2 * a))) =
        Complex.I * (ω : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a := by
    ring
  rw [← hderiv]
  exact h1.fun_add h3

/-! ### Continuity reduction, disk invariance, and spectral neutrality -/

private lemma hasDerivAt_mobius_of_ne_one {w : ℂ} (hw : 1 - w ≠ 0) :
    HasDerivAt (fun ζ : ℂ ↦ (1 + ζ) / (1 - ζ)) (2 / (1 - w) ^ 2) w := by
  have hsub : HasDerivAt (fun ζ : ℂ ↦ 1 - ζ) (-1) w := (hasDerivAt_id w).const_sub 1
  have hinv : HasDerivAt (fun ζ : ℂ ↦ (1 - ζ)⁻¹) (1 / (1 - w) ^ 2) w := by
    simpa [neg_neg, one_div] using hsub.fun_inv hw
  have hmob : HasDerivAt (fun ζ : ℂ ↦ 2 * (1 - ζ)⁻¹ - 1) (2 / (1 - w) ^ 2) w := by
    simpa [div_eq_mul_inv] using (hinv.const_mul (2 : ℂ)).sub_const (1 : ℂ)
  refine hmob.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ ζ in nhds w, 1 - ζ ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually (isOpen_ne.mem_nhds hw)
  filter_upwards [hne] with ζ hζ
  field_simp [hζ]
  ring

/-- Time derivative of the circular Poisson kernel along a differentiable curve $a(t)$ with
$\|a(t)\| < 1$. -/
theorem hasDerivAt_circularPoissonKernel_time {a : ℝ → ℂ} {a' : ℂ} {t : ℝ}
    (ha_norm : ‖a t‖ < 1) (ha_deriv : HasDerivAt a a' t) (θ : ℝ) :
    HasDerivAt (fun s ↦ circularPoissonKernel (a s) θ)
      ((2 * Real.pi)⁻¹ *
        ((2 * (a' * Complex.exp (-Complex.I * (θ : ℂ)))) /
          (1 - a t * Complex.exp (-Complex.I * (θ : ℂ))) ^ 2).re) t := by
  let e : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hw : 1 - a t * e ≠ 0 := one_sub_mul_cexp_ne_zero_aux ha_norm θ
  have hcomp :
      HasDerivAt (fun s ↦ (1 + a s * e) / (1 - a s * e))
        ((2 * (a' * e)) / (1 - a t * e) ^ 2) t := by
    have hmul : (2 / (1 - a t * e) ^ 2) * (a' * e) = (2 * (a' * e)) / (1 - a t * e) ^ 2 := by ring
    simpa only [Function.comp_def, hmul] using
      (hasDerivAt_mobius_of_ne_one (w := a t * e) hw).comp t (ha_deriv.mul_const e)
  have hre := (hasDerivAt_re hcomp).const_mul (2 * Real.pi)⁻¹
  refine hre.congr_of_eventuallyEq ?_
  filter_upwards [(ha_deriv.continuousAt.norm).eventually (gt_mem_nhds ha_norm)] with s hs
  exact circularPoissonKernel_eq_re_mobius hs θ

/-- Angular derivative of the circular Poisson kernel for $\|a\| < 1$. -/
theorem hasDerivAt_circularPoissonKernel_angle {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    HasDerivAt (circularPoissonKernel a)
      ((2 * Real.pi)⁻¹ *
        ((-2 * Complex.I * (a * Complex.exp (-Complex.I * (θ : ℂ)))) /
          (1 - a * Complex.exp (-Complex.I * (θ : ℂ))) ^ 2).re) θ := by
  let w : ℂ := a * Complex.exp (-Complex.I * (θ : ℂ))
  have hw : 1 - w ≠ 0 := one_sub_mul_cexp_ne_zero_aux ha θ
  have hexp :
      HasDerivAt (fun φ : ℝ ↦ a * Complex.exp (-Complex.I * (φ : ℂ))) (-Complex.I * w) θ := by
    have h1 : HasDerivAt (fun φ : ℝ ↦ -Complex.I * (φ : ℂ)) (-Complex.I) θ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
    simpa only [w, mul_comm, mul_assoc, mul_left_comm] using h1.cexp.const_mul a
  have hcomp :
      HasDerivAt (fun φ : ℝ ↦ (1 + a * Complex.exp (-Complex.I * (φ : ℂ))) /
          (1 - a * Complex.exp (-Complex.I * (φ : ℂ))))
        ((-2 * Complex.I * w) / (1 - w) ^ 2) θ := by
    have hmul : (2 / (1 - w) ^ 2) * (-Complex.I * w) = (-2 * Complex.I * w) / (1 - w) ^ 2 := by
      ring
    simpa only [Function.comp_def, hmul] using
      (hasDerivAt_mobius_of_ne_one (w := w) hw).comp θ hexp
  have hre := (hasDerivAt_re hcomp).const_mul (2 * Real.pi)⁻¹
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦ ?_)
  exact circularPoissonKernel_eq_re_mobius ha φ

/-- For $\|a\| < 1$, the circular Poisson kernel is $C^\infty$ in the phase
$\theta \in \mathbb{R}$. -/
theorem contDiff_circularPoissonKernel {a : ℂ} (ha : ‖a‖ < 1) :
    ContDiff ℝ ⊤ (circularPoissonKernel a) := by
  rw [funext (circularPoissonKernel_eq_re_mobius ha)]
  have hexp : ContDiff ℝ ⊤ (fun θ : ℝ ↦ a * Complex.exp (-Complex.I * (θ : ℂ))) :=
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hnum : ContDiff ℝ ⊤ (fun θ : ℝ ↦ 1 + a * Complex.exp (-Complex.I * (θ : ℂ))) :=
    contDiff_const.add hexp
  have hden : ContDiff ℝ ⊤ (fun θ : ℝ ↦ 1 - a * Complex.exp (-Complex.I * (θ : ℂ))) :=
    contDiff_const.sub hexp
  have hmob : ContDiff ℝ ⊤
      (fun θ : ℝ ↦ (1 + a * Complex.exp (-Complex.I * (θ : ℂ))) /
        (1 - a * Complex.exp (-Complex.I * (θ : ℂ)))) := by
    have hinv_c : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ := contDiffOn_inv ℂ
    have hinv : ContDiff ℝ ⊤ (fun θ : ℝ ↦ (1 - a * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹) := by
      refine ContDiffOn.comp_contDiff (s := {0}ᶜ) (hinv_c.restrict_scalars ℝ) hden ?_
      intro θ
      exact one_sub_mul_cexp_ne_zero_aux ha θ
    simpa only [div_eq_mul_inv] using hnum.mul hinv
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hmob)

private lemma re_neg_two_I_mul_im_eq {w U : ℂ} (hw : 1 - w ≠ 0) :
    ((-2 * Complex.I * w) / (1 - w) ^ 2).re * U.im =
      ((-w * (U - starRingEnd ℂ U)) / (1 - w) ^ 2).re := by
  apply Complex.ofReal_injective
  have hwc : 1 - starRingEnd ℂ w ≠ 0 := fun h ↦ hw <| by
    have hc := congr_arg (starRingEnd ℂ) h
    simpa using hc
  have h1 : ((((-2 * Complex.I * w) / (1 - w) ^ 2).re : ℂ)) =
      ((-2 * Complex.I * w) / (1 - w) ^ 2 +
        (2 * Complex.I * starRingEnd ℂ w) / (1 - starRingEnd ℂ w) ^ 2) / 2 := by
    rw [Complex.re_eq_add_conj]
    simp only [map_div₀, map_mul, map_neg, map_sub, map_pow, map_one, map_ofNat, Complex.conj_I]
    ring
  have h3 : ((((-w * (U - starRingEnd ℂ U)) / (1 - w) ^ 2).re : ℂ)) =
      ((-w * (U - starRingEnd ℂ U)) / (1 - w) ^ 2 +
        (starRingEnd ℂ w * (U - starRingEnd ℂ U)) / (1 - starRingEnd ℂ w) ^ 2) / 2 := by
    rw [Complex.re_eq_add_conj]
    simp only [map_div₀, map_mul, map_neg, map_sub, map_pow, map_one, Complex.conj_conj]
    ring
  rw [Complex.ofReal_mul, h1, Complex.im_eq_sub_conj U, h3]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hw, hwc, h2i]

/-- **Exact Ott–Antonsen Continuity Reduction**: along any differentiable curve $a(t)$ with
$\|a(t)\| < 1$ satisfying $\dot{a}(t) = F_{\omega,\alpha,Z}(a(t))$, the circular Poisson density
$f(\theta, s) = P(a(s), \theta)$ and velocity $v(\theta) = v_{\omega,\alpha,Z}(\theta)$ satisfy
$\partial_t f(\theta, t) + \partial_\theta(f(\theta, t)\, v(\theta)) = 0$. -/
theorem ottAntonsen_continuity_equation {ω α : ℝ} {Z : ℂ} {a : ℝ → ℂ} {t : ℝ}
    (ha_norm : ‖a t‖ < 1)
    (ha_deriv : HasDerivAt a (ottAntonsenVectorField ω α Z (a t)) t) (θ : ℝ) :
    DifferentiableAt ℝ (fun s ↦ circularPoissonKernel (a s) θ) t ∧
      DifferentiableAt ℝ (fun θ' ↦ circularPoissonKernel (a t) θ' * sinusoidalVelocity ω α Z θ') θ ∧
      deriv (fun s ↦ circularPoissonKernel (a s) θ) t +
        deriv (fun θ' ↦ circularPoissonKernel (a t) θ' * sinusoidalVelocity ω α Z θ') θ = 0 := by
  let e : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  let w : ℂ := a t * e
  let U : ℂ := Complex.exp (-Complex.I * ((θ + α : ℝ) : ℂ)) * Z
  have hw : 1 - w ≠ 0 := one_sub_mul_cexp_ne_zero_aux ha_norm θ
  have ht_deriv := hasDerivAt_circularPoissonKernel_time ha_norm ha_deriv θ
  have hθ_prod := (hasDerivAt_circularPoissonKernel_angle ha_norm θ).fun_mul
    (hasDerivAt_sinusoidalVelocity ω α Z θ)
  refine ⟨ht_deriv.differentiableAt, hθ_prod.differentiableAt, ?_⟩
  rw [ht_deriv.deriv, hθ_prod.deriv, circularPoissonKernel_eq_re_mobius ha_norm θ,
    sinusoidalVelocity_def]
  have h2a' :
      2 * (ottAntonsenVectorField ω α Z (a t) * e) =
        2 * Complex.I * (ω : ℂ) * w + U - starRingEnd ℂ U * w ^ 2 := by
    have he1 : Complex.exp (-Complex.I * (α : ℂ)) * Z * e = U := by
      simp only [U, e]
      rw [mul_comm (Complex.exp (-Complex.I * (α : ℂ))) Z, mul_assoc Z, ← Complex.exp_add,
        mul_comm Z]
      congr 2
      push_cast
      ring
    have he2 : Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 * e =
        starRingEnd ℂ U * w ^ 2 := by
      have hconjU :
          starRingEnd ℂ U = Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * starRingEnd ℂ Z := by
        simp only [U, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg,
          Complex.conj_ofReal]
      have hexp :
          Complex.exp (Complex.I * (α : ℂ)) * e =
            Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * e ^ 2 := by
        simp only [e, sq, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hconjU]
      calc Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 * e
          = (Complex.exp (Complex.I * (α : ℂ)) * e) * starRingEnd ℂ Z * a t ^ 2 := by ring
        _ = Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * starRingEnd ℂ Z * (a t * e) ^ 2 := by
          rw [hexp]
          ring
    rw [ottAntonsenVectorField_def]
    calc 2 * ((Complex.I * (ω : ℂ) * a t + (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) * Z -
            Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2)) * e)
        = 2 * Complex.I * (ω : ℂ) * w +
            (Complex.exp (-Complex.I * (α : ℂ)) * Z * e -
              Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 * e) := by
          dsimp [w]
          ring
      _ = 2 * Complex.I * (ω : ℂ) * w + U - starRingEnd ℂ U * w ^ 2 := by
        rw [he1, he2]
        ring
  have hre_ω :
      ((2 * Complex.I * (ω : ℂ) * w) / (1 - w) ^ 2).re +
        ((-2 * Complex.I * w) / (1 - w) ^ 2).re * ω = 0 := by
    have hmul : ((-2 * Complex.I * w) / (1 - w) ^ 2).re * ω =
        (((-2 * Complex.I * (ω : ℂ) * w) / (1 - w) ^ 2)).re := by
      have hsc : ((-2 * Complex.I * w) / (1 - w) ^ 2 * (ω : ℂ)).re =
          ((-2 * Complex.I * w) / (1 - w) ^ 2).re * ω := by simp [Complex.mul_re]
      rw [← hsc]
      congr 1
      ring
    rw [hmul, ← Complex.add_re]
    have hzero : (2 * Complex.I * (ω : ℂ) * w) / (1 - w) ^ 2 +
        (-2 * Complex.I * (ω : ℂ) * w) / (1 - w) ^ 2 = 0 := by ring
    rw [hzero, Complex.zero_re]
  have hre_U2 :
      ((1 + w) / (1 - w)).re * (-U.re) =
        ((-(1 - w ^ 2) * (U + starRingEnd ℂ U)) / (2 * (1 - w) ^ 2)).re := by
    have hmob : (1 + w) / (1 - w) = (1 - w ^ 2) / (1 - w) ^ 2 := by
      field_simp [hw]
      ring
    have hUre : ((-U.re : ℝ) : ℂ) = -(U + starRingEnd ℂ U) / 2 := by
      rw [Complex.ofReal_neg, Complex.re_eq_add_conj]
      ring
    have hmul : ((1 - w ^ 2) / (1 - w) ^ 2).re * (-U.re) =
        (((1 - w ^ 2) / (1 - w) ^ 2) * ((-U.re : ℝ) : ℂ)).re := by
      rw [Complex.mul_re]
      simp [Complex.ofReal_re, Complex.ofReal_im]
    have hrat : ((1 - w ^ 2) / (1 - w) ^ 2) * (-(U + starRingEnd ℂ U) / 2) =
        (-(1 - w ^ 2) * (U + starRingEnd ℂ U)) / (2 * (1 - w) ^ 2) := by
      field_simp [hw]
    change ((1 + w) / (1 - w)).re * (-U.re) = _
    rw [hmob, hmul]
    rw [show (((-U.re : ℝ) : ℂ)) = -(U + starRingEnd ℂ U) / 2 from hUre]
    rw [hrat]
  have hsplit1 :
      ((2 * (ottAntonsenVectorField ω α Z (a t) * e)) / (1 - w) ^ 2).re =
        ((2 * Complex.I * (ω : ℂ) * w) / (1 - w) ^ 2).re +
          ((U - starRingEnd ℂ U * w ^ 2) / (1 - w) ^ 2).re := by
    rw [h2a', ← Complex.add_re]
    congr 1
    ring
  have hre_comb :
      ((U - starRingEnd ℂ U * w ^ 2) / (1 - w) ^ 2).re +
        ((-w * (U - starRingEnd ℂ U)) / (1 - w) ^ 2).re +
        ((-(1 - w ^ 2) * (U + starRingEnd ℂ U)) / (2 * (1 - w) ^ 2)).re = 0 := by
    rw [← Complex.add_re, ← Complex.add_re]
    have halg : (U - starRingEnd ℂ U * w ^ 2) / (1 - w) ^ 2 +
          (-w * (U - starRingEnd ℂ U)) / (1 - w) ^ 2 +
          (-(1 - w ^ 2) * (U + starRingEnd ℂ U)) / (2 * (1 - w) ^ 2) =
        (U - starRingEnd ℂ U) / 2 := by
      field_simp [hw]
      ring
    have him : (U - starRingEnd ℂ U) / 2 = Complex.I * (U.im : ℂ) := by
      rw [Complex.sub_conj]
      push_cast
      ring
    rw [halg, him]
    simp
  have hsum_re :
      ((2 * (ottAntonsenVectorField ω α Z (a t) * e)) / (1 - w) ^ 2).re +
        ((-2 * Complex.I * w) / (1 - w) ^ 2).re * (ω + U.im) +
        ((1 + w) / (1 - w)).re * (-U.re) = 0 := by
    rw [hsplit1, mul_add, re_neg_two_I_mul_im_eq hw, hre_U2]
    linarith
  calc (2 * Real.pi)⁻¹ * ((2 * (ottAntonsenVectorField ω α Z (a t) * e)) / (1 - w) ^ 2).re +
        ((2 * Real.pi)⁻¹ * ((-2 * Complex.I * w) / (1 - w) ^ 2).re * (ω + U.im) +
          (2 * Real.pi)⁻¹ * ((1 + w) / (1 - w)).re * (-U.re))
      = (2 * Real.pi)⁻¹ *
          (((2 * (ottAntonsenVectorField ω α Z (a t) * e)) / (1 - w) ^ 2).re +
            ((-2 * Complex.I * w) / (1 - w) ^ 2).re * (ω + U.im) +
            ((1 + w) / (1 - w)).re * (-U.re)) := by ring
    _ = 0 := by rw [hsum_re, mul_zero]

/-- Modulus-squared evolution law along a solution of the Ott–Antonsen Riccati ODE:
$\frac{d}{dt}\|a(t)\|^2 = (1 - \|a(t)\|^2)\,\mathrm{Re}(e^{-i\alpha} Z\,\overline{a(t)})$. -/
theorem hasDerivAt_normSq_of_hasDerivAt_ottAntonsen {ω α : ℝ} {Z : ℂ} {a : ℝ → ℂ} {t : ℝ}
    (ha_deriv : HasDerivAt a (ottAntonsenVectorField ω α Z (a t)) t) :
    HasDerivAt (fun s ↦ ‖a s‖ ^ 2)
      ((1 - ‖a t‖ ^ 2) * (Complex.exp (-Complex.I * (α : ℂ)) * Z * starRingEnd ℂ (a t)).re) t := by
  have h := hasDerivAt_normSq_complex ha_deriv
  let c : ℂ := Complex.exp (-Complex.I * (α : ℂ)) * Z * starRingEnd ℂ (a t)
  have hconj : starRingEnd ℂ c =
      Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t := by
    simp only [c, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal, Complex.conj_conj]
  have hmul_conj : a t * starRingEnd ℂ (a t) = ((‖a t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hterm1 : (Complex.I * (ω : ℂ) * a t * starRingEnd ℂ (a t)).re = 0 := by
    rw [mul_assoc (Complex.I * (ω : ℂ)), hmul_conj, mul_assoc, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hfactor :
      Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 * starRingEnd ℂ (a t) =
        starRingEnd ℂ c * ((‖a t‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj, ← hmul_conj]
    ring
  have hterm3 :
      (Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 *
        starRingEnd ℂ (a t)).re = ‖a t‖ ^ 2 * c.re := by
    rw [hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
    ring
  have hexpand :
      ottAntonsenVectorField ω α Z (a t) * starRingEnd ℂ (a t) =
        Complex.I * (ω : ℂ) * a t * starRingEnd ℂ (a t) + (1 / 2 : ℂ) * c -
          (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 *
              starRingEnd ℂ (a t)) := by
    rw [ottAntonsenVectorField_def]
    dsimp [c]
    ring
  have hval : 2 * (ottAntonsenVectorField ω α Z (a t) * starRingEnd ℂ (a t)).re =
      (1 - ‖a t‖ ^ 2) * c.re := by
    rw [hexpand, Complex.sub_re, Complex.add_re, hterm1, zero_add]
    have hhalf1 : ((1 / 2 : ℂ) * c).re = (1 / 2 : ℝ) * c.re := by simp [Complex.mul_re]
    have hhalf2 :
        ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a t ^ 2 *
          starRingEnd ℂ (a t))).re = (1 / 2 : ℝ) * (‖a t‖ ^ 2 * c.re) := by
      rw [← hterm3]
      simp [Complex.mul_re]
    rw [hhalf1, hhalf2]
    ring
  rwa [hval] at h

/-- Unit circle tangency: whenever $\|a(t)\| = 1$ along a solution of the Ott–Antonsen ODE,
$\frac{d}{dt}\|a(t)\|^2 = 0$. -/
theorem hasDerivAt_normSq_eq_zero_of_norm_eq_one {ω α : ℝ} {Z : ℂ} {a : ℝ → ℂ} {t : ℝ}
    (ha_norm : ‖a t‖ = 1)
    (ha_deriv : HasDerivAt a (ottAntonsenVectorField ω α Z (a t)) t) :
    HasDerivAt (fun s ↦ ‖a s‖ ^ 2) 0 t := by
  simpa [ha_norm] using hasDerivAt_normSq_of_hasDerivAt_ottAntonsen ha_deriv

/-- Integrating-factor identity on any open connected interval $I$: for any solution of the
Ott–Antonsen Riccati ODE with continuous forcing $Z$,
$1 - \|a(t)\|^2 = (1 - \|a(t_0)\|^2)\exp\bigl(-\int_{t_0}^t
\mathrm{Re}(e^{-i\alpha} Z(s)\,\overline{a(s)})\,ds\bigr)$. -/
theorem one_sub_normSq_eq_of_hasDerivAt_ottAntonsen {ω α : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {Z a : ℝ → ℂ} (hZ : ContinuousOn Z I)
    (ha : ∀ t ∈ I, HasDerivAt a (ottAntonsenVectorField ω α (Z t) (a t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    1 - ‖a t‖ ^ 2 =
      (1 - ‖a t₀‖ ^ 2) *
        Real.exp (-∫ s in t₀..t, (Complex.exp (-Complex.I * (α : ℂ)) * Z s *
          starRingEnd ℂ (a s)).re) := by
  let g : ℝ → ℝ := fun s ↦
    (Complex.exp (-Complex.I * (α : ℂ)) * Z s * starRingEnd ℂ (a s)).re
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in t₀..s, g τ)
  let F : ℝ → ℝ := fun s ↦ (1 - ‖a s‖ ^ 2) * E s
  have ha_cont : ContinuousOn a I := fun s hs ↦ (ha s hs).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g I :=
    Complex.reCLM.continuous.comp_continuousOn
      ((continuousOn_const.mul hZ).mul (Complex.continuous_conj.comp_continuousOn ha_cont))
  have hI_conv : Convex ℝ I := hI_conn.convex
  have hF_deriv : ∀ s ∈ I, HasDerivAt F 0 s := by
    intro s hs
    have hg_int : IntervalIntegrable g volume t₀ s :=
      (hg_cont.mono (hI_conv.ordConnected.uIcc_subset ht₀ hs)).intervalIntegrable
    have hInt_deriv : HasDerivAt (fun τ ↦ ∫ u in t₀..τ, g u) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right hg_int
        ⟨I, hI_open.mem_nhds hs, hg_cont.aestronglyMeasurable hI_open.measurableSet⟩
        (hg_cont.continuousAt (hI_open.mem_nhds hs))
    have hE_deriv : HasDerivAt E (g s * E s) s := by simpa [E, mul_comm] using hInt_deriv.exp
    have hu_deriv : HasDerivAt (fun τ ↦ 1 - ‖a τ‖ ^ 2) (-((1 - ‖a s‖ ^ 2) * g s)) s :=
      (hasDerivAt_normSq_of_hasDerivAt_ottAntonsen (ha s hs)).const_sub 1
    have hprod := hu_deriv.mul hE_deriv
    have hzero : -((1 - ‖a s‖ ^ 2) * g s) * E s + (1 - ‖a s‖ ^ 2) * (g s * E s) = 0 := by ring
    rwa [hzero] at hprod
  have hF_const : F t = F t₀ :=
    hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hF_deriv s hs).deriv) ht ht₀
  have hFt₀ : F t₀ = 1 - ‖a t₀‖ ^ 2 := by simp [F, E]
  rw [hFt₀] at hF_const
  have hE_pos : E t ≠ 0 := (Real.exp_pos _).ne'
  calc 1 - ‖a t‖ ^ 2 = F t * (E t)⁻¹ := by
        dsimp [F]
        field_simp [hE_pos]
    _ = (1 - ‖a t₀‖ ^ 2) * Real.exp (-∫ τ in t₀..t, g τ) := by
      rw [hF_const, Real.exp_neg]

/-- Global invariance of the unit circle $\|a\| = 1$ along continuous-forcing solutions of the
Ott–Antonsen ODE on an open connected interval. -/
theorem norm_eq_one_of_hasDerivAt_ottAntonsen {ω α : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {Z a : ℝ → ℂ} (hZ : ContinuousOn Z I)
    (ha : ∀ t ∈ I, HasDerivAt a (ottAntonsenVectorField ω α (Z t) (a t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hnorm : ‖a t₀‖ = 1) : ‖a t‖ = 1 := by
  have hid := one_sub_normSq_eq_of_hasDerivAt_ottAntonsen hI_open hI_conn hZ ha ht₀ ht
  rw [hnorm] at hid
  nlinarith [norm_nonneg (a t)]

/-- Global invariance of the open unit disk $\|a\| < 1$ along continuous-forcing solutions of the
Ott–Antonsen ODE on an open connected interval. -/
theorem norm_lt_one_of_hasDerivAt_ottAntonsen {ω α : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {Z a : ℝ → ℂ} (hZ : ContinuousOn Z I)
    (ha : ∀ t ∈ I, HasDerivAt a (ottAntonsenVectorField ω α (Z t) (a t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hnorm : ‖a t₀‖ < 1) : ‖a t‖ < 1 := by
  have hid := one_sub_normSq_eq_of_hasDerivAt_ottAntonsen hI_open hI_conn hZ ha ht₀ ht
  have hexp := Real.exp_pos (-∫ s in t₀..t,
      (Complex.exp (-Complex.I * (α : ℂ)) * Z s * starRingEnd ℂ (a s)).re)
  have h1 : 0 < 1 - ‖a t₀‖ ^ 2 := by nlinarith [norm_nonneg (a t₀)]
  have h2 : 0 < 1 - ‖a t‖ ^ 2 := hid ▸ mul_pos h1 hexp
  nlinarith [norm_nonneg (a t)]

/-- Global invariance of the closed unit disk $\|a\| \le 1$ along continuous-forcing solutions of
the Ott–Antonsen ODE on an open connected interval. -/
theorem norm_le_one_of_hasDerivAt_ottAntonsen {ω α : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {Z a : ℝ → ℂ} (hZ : ContinuousOn Z I)
    (ha : ∀ t ∈ I, HasDerivAt a (ottAntonsenVectorField ω α (Z t) (a t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hnorm : ‖a t₀‖ ≤ 1) : ‖a t‖ ≤ 1 := by
  have hid := one_sub_normSq_eq_of_hasDerivAt_ottAntonsen hI_open hI_conn hZ ha ht₀ ht
  have hexp := (Real.exp_pos (-∫ s in t₀..t,
      (Complex.exp (-Complex.I * (α : ℂ)) * Z s * starRingEnd ℂ (a s)).re)).le
  have h1 : 0 ≤ 1 - ‖a t₀‖ ^ 2 := by nlinarith [norm_nonneg (a t₀)]
  have h2 : 0 ≤ 1 - ‖a t‖ ^ 2 := hid ▸ mul_nonneg h1 hexp
  nlinarith [norm_nonneg (a t)]

/-- At any interior equilibrium $\|a\| < 1$ of `PaperLib.Dynamics.ottAntonsenVectorField`, the
coupling term $e^{i\alpha}\bar{Z} a$ has vanishing real part. -/
theorem re_cexp_conj_mul_eq_zero_of_ottAntonsen_fixedPt {Δω α : ℝ} {Z a : ℂ}
    (ha_norm : ‖a‖ < 1) (hfix : ottAntonsenVectorField Δω α Z a = 0) :
    (Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a).re = 0 := by
  have hre : (2 * (ottAntonsenVectorField Δω α Z a * starRingEnd ℂ a)).re = 0 := by
    rw [hfix]
    simp
  let c : ℂ := Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a
  have hconj : starRingEnd ℂ c =
      Complex.exp (-Complex.I * (α : ℂ)) * Z * starRingEnd ℂ a := by
    simp only [c, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_conj]
  have hnormSq : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp :
      2 * (ottAntonsenVectorField Δω α Z a * starRingEnd ℂ a) =
        2 * Complex.I * (Δω : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) +
          starRingEnd ℂ c - c * ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [ottAntonsenVectorField_def]
    calc 2 * ((Complex.I * (Δω : ℂ) * a +
            (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) * Z -
              Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a ^ 2)) *
            starRingEnd ℂ a)
        = 2 * Complex.I * (Δω : ℂ) * (a * starRingEnd ℂ a) +
            Complex.exp (-Complex.I * (α : ℂ)) * Z * starRingEnd ℂ a -
            (Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a) *
              (a * starRingEnd ℂ a) := by ring
      _ = 2 * Complex.I * (Δω : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) +
            starRingEnd ℂ c - c * ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [hnormSq, hconj]
  rw [hexp, Complex.sub_re, Complex.add_re] at hre
  have h1 : (2 * Complex.I * (Δω : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
    rw [mul_assoc (2 * Complex.I), ← Complex.ofReal_mul, mul_assoc (2 : ℂ), Complex.mul_re,
      show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (starRingEnd ℂ c).re = c.re := Complex.conj_re c
  have h3 : (c * ((‖a‖ ^ 2 : ℝ) : ℂ)).re = c.re * ‖a‖ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, zero_add, h2, h3] at hre
  have hfactor : (1 - ‖a‖ ^ 2) * c.re = 0 := by linarith
  have hpos : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  exact (mul_eq_zero.mp hfactor).resolve_left hpos

/-- Spectral neutrality: at any interior equilibrium $\|a\| < 1$, the complex linearized
eigenvalue $i\Delta\omega - e^{i\alpha}\bar{Z} a$ of `PaperLib.Dynamics.ottAntonsenVectorField`
has zero real part (is purely imaginary). -/
theorem re_eigenvalue_eq_zero_of_ottAntonsen_fixedPt {Δω α : ℝ} {Z a : ℂ}
    (ha_norm : ‖a‖ < 1) (hfix : ottAntonsenVectorField Δω α Z a = 0) :
    (Complex.I * (Δω : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * starRingEnd ℂ Z * a).re = 0 := by
  have hre := re_cexp_conj_mul_eq_zero_of_ottAntonsen_fixedPt ha_norm hfix
  rw [Complex.sub_re]
  have h1 : (Complex.I * (Δω : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [h1, hre, sub_zero]

/-! ### Planar polar coordinate reduction and invariant-curve PDE -/

/-- Radial drift component $F_r(r, \theta) = \mathrm{Re}(e^{-i\theta}(F_x + i F_y))$ of a planar
vector field $(F_x, F_y)$ in polar coordinates $(r, \theta)$. -/
noncomputable def polarDriftRadial (Fx Fy : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  Complex.re
    (Complex.exp (-Complex.I * (θ : ℂ)) *
      ⟨Fx (r * Real.cos θ) (r * Real.sin θ), Fy (r * Real.cos θ) (r * Real.sin θ)⟩)

/-- Definitional unfolding of `PaperLib.Dynamics.polarDriftRadial`. -/
@[grind =]
theorem polarDriftRadial_def (Fx Fy : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarDriftRadial Fx Fy r θ =
      Complex.re
        (Complex.exp (-Complex.I * (θ : ℂ)) *
          ⟨Fx (r * Real.cos θ) (r * Real.sin θ), Fy (r * Real.cos θ) (r * Real.sin θ)⟩) := by
  rfl

/-- Trigonometric expansion of `PaperLib.Dynamics.polarDriftRadial`. -/
theorem polarDriftRadial_eq_cos_sin (Fx Fy : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarDriftRadial Fx Fy r θ =
      Fx (r * Real.cos θ) (r * Real.sin θ) * Real.cos θ +
        Fy (r * Real.cos θ) (r * Real.sin θ) * Real.sin θ := by
  rw [polarDriftRadial_def, Complex.mul_re, cexp_neg_I_mul_ofReal]
  simp
  ring

/-- Cartesian quotient formula $(x F_x + y F_y) / r$ for `PaperLib.Dynamics.polarDriftRadial` when
$r \neq 0$. -/
theorem polarDriftRadial_eq_div (Fx Fy : ℝ → ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarDriftRadial Fx Fy r θ =
      (r * Real.cos θ * Fx (r * Real.cos θ) (r * Real.sin θ) +
        r * Real.sin θ * Fy (r * Real.cos θ) (r * Real.sin θ)) / r := by
  rw [polarDriftRadial_eq_cos_sin]
  field_simp [hr]

/-- Angular drift component $F_\theta(r, \theta) = \mathrm{Im}(e^{-i\theta}(F_x + i F_y)) / r$ of
a planar vector field $(F_x, F_y)$ in polar coordinates $(r, \theta)$. -/
noncomputable def polarDriftAngular (Fx Fy : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (Complex.exp (-Complex.I * (θ : ℂ)) *
      ⟨Fx (r * Real.cos θ) (r * Real.sin θ), Fy (r * Real.cos θ) (r * Real.sin θ)⟩).im / r

/-- Definitional unfolding of `PaperLib.Dynamics.polarDriftAngular`. -/
@[grind =]
theorem polarDriftAngular_def (Fx Fy : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarDriftAngular Fx Fy r θ =
      (Complex.exp (-Complex.I * (θ : ℂ)) *
          ⟨Fx (r * Real.cos θ) (r * Real.sin θ), Fy (r * Real.cos θ) (r * Real.sin θ)⟩).im /
        r := by
  rfl

/-- Trigonometric expansion of `PaperLib.Dynamics.polarDriftAngular`. -/
theorem polarDriftAngular_eq_cos_sin (Fx Fy : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarDriftAngular Fx Fy r θ =
      (-Fx (r * Real.cos θ) (r * Real.sin θ) * Real.sin θ +
        Fy (r * Real.cos θ) (r * Real.sin θ) * Real.cos θ) / r := by
  rw [polarDriftAngular_def, Complex.mul_im, cexp_neg_I_mul_ofReal]
  simp
  ring

/-- Cartesian quotient formula $(x F_y - y F_x) / r^2$ for `PaperLib.Dynamics.polarDriftAngular`
when $r \neq 0$. -/
theorem polarDriftAngular_eq_div (Fx Fy : ℝ → ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarDriftAngular Fx Fy r θ =
      (r * Real.cos θ * Fy (r * Real.cos θ) (r * Real.sin θ) -
        r * Real.sin θ * Fx (r * Real.cos θ) (r * Real.sin θ)) / r ^ 2 := by
  rw [polarDriftAngular_eq_cos_sin]
  field_simp [hr]
  ring

/-- Complex polar velocity identity: for differentiable $r, \theta$, the complex trajectory
$X(s) = r(s) e^{i\theta(s)}$ satisfies
$\dot{X}(t) = (\dot{r}(t) + i r(t)\dot{\theta}(t)) e^{i\theta(t)}$. -/
theorem hasDerivAt_polar_complex {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      (((r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)) * Complex.exp (Complex.I * (θ t : ℂ))) t := by
  have hrC : HasDerivAt (fun s ↦ (r s : ℂ)) (r' : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hθC : HasDerivAt (fun s ↦ Complex.I * (θ s : ℂ)) (Complex.I * (θ' : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ).const_mul Complex.I
  have hprod := hrC.fun_mul hθC.cexp
  have hval : (r' : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) +
        (r t : ℂ) * (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ))) =
      ((r' : ℂ) + Complex.I * (r t : ℂ) * (θ' : ℂ)) * Complex.exp (Complex.I * (θ t : ℂ)) := by
    ring
  rwa [hval] at hprod

/-- Planar polar ODE reduction: if $x = r\cos\theta$ and $y = r\sin\theta$ solve the planar
system $\dot{x} = F_x(x, y)$, $\dot{y} = F_y(x, y)$ at $t$ with $r(t) > 0$, then $(r, \theta)$
satisfies $\dot{r} = F_r(r, \theta)$ and $\dot{\theta} = F_\theta(r, \theta)$. -/
theorem hasDerivAt_polar_of_planarODE {Fx Fy : ℝ → ℝ → ℝ} {x y r θ : ℝ → ℝ} {t : ℝ}
    (hr_pos : 0 < r t)
    (hx_eq : ∀ᶠ s in nhds t, x s = r s * Real.cos (θ s))
    (hy_eq : ∀ᶠ s in nhds t, y s = r s * Real.sin (θ s))
    (hx_deriv : HasDerivAt x (Fx (x t) (y t)) t)
    (hy_deriv : HasDerivAt y (Fy (x t) (y t)) t)
    (hr_diff : DifferentiableAt ℝ r t) (hθ_diff : DifferentiableAt ℝ θ t) :
    HasDerivAt r (polarDriftRadial Fx Fy (r t) (θ t)) t ∧
      HasDerivAt θ (polarDriftAngular Fx Fy (r t) (θ t)) t := by
  let r' := deriv r t
  let θ' := deriv θ t
  have hr : HasDerivAt r r' t := hr_diff.hasDerivAt
  have hθ : HasDerivAt θ θ' t := hθ_diff.hasDerivAt
  have hcos := hr.fun_mul hθ.cos
  have hsin := hr.fun_mul hθ.sin
  have hx_eq_t : x t = r t * Real.cos (θ t) := hx_eq.self_of_nhds
  have hy_eq_t : y t = r t * Real.sin (θ t) := hy_eq.self_of_nhds
  have heqx := (hcos.congr_of_eventuallyEq (hx_eq.mono fun _ h ↦ h)).unique hx_deriv
  have heqy := (hsin.congr_of_eventuallyEq (hy_eq.mono fun _ h ↦ h)).unique hy_deriv
  have hcs : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
  have hr_eq : r' = polarDriftRadial Fx Fy (r t) (θ t) := by
    rw [polarDriftRadial_eq_cos_sin, ← hx_eq_t, ← hy_eq_t, ← heqx, ← heqy]
    linear_combination -r' * hcs
  have hθ_eq : θ' = polarDriftAngular Fx Fy (r t) (θ t) := by
    rw [polarDriftAngular_eq_cos_sin, ← hx_eq_t, ← hy_eq_t, ← heqx, ← heqy]
    have hnum :
        -(r' * Real.cos (θ t) + r t * (-Real.sin (θ t) * θ')) * Real.sin (θ t) +
          (r' * Real.sin (θ t) + r t * (Real.cos (θ t) * θ')) * Real.cos (θ t) =
          r t * θ' := by linear_combination r t * θ' * hcs
    rw [hnum]
    have hr_ne : r t ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]
  exact ⟨hr_eq ▸ hr, hθ_eq ▸ hθ⟩

/-- Converse planar polar ODE correspondence: if $r, \theta$ satisfy the polar ODEs at $t$, then
$(x, y) = (r\cos\theta, r\sin\theta)$ satisfies the Cartesian planar ODE at $t$. -/
theorem hasDerivAt_planarODE_of_polar {Fx Fy : ℝ → ℝ → ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr_ne : r t ≠ 0)
    (hr_deriv : HasDerivAt r (polarDriftRadial Fx Fy (r t) (θ t)) t)
    (hθ_deriv : HasDerivAt θ (polarDriftAngular Fx Fy (r t) (θ t)) t) :
    HasDerivAt (fun s ↦ r s * Real.cos (θ s))
        (Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t))) t ∧
      HasDerivAt (fun s ↦ r s * Real.sin (θ s))
        (Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t))) t := by
  have hx := hr_deriv.fun_mul hθ_deriv.cos
  have hy := hr_deriv.fun_mul hθ_deriv.sin
  have hcs : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
  rw [polarDriftRadial_eq_cos_sin, polarDriftAngular_eq_cos_sin] at hx hy
  have hfx :
      (Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.cos (θ t) +
          Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.sin (θ t)) * Real.cos (θ t) +
        r t * (-Real.sin (θ t) *
          ((-Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.sin (θ t) +
            Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.cos (θ t)) / r t)) =
        Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) := by
    field_simp [hr_ne]
    linear_combination Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * hcs
  have hfy :
      (Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.cos (θ t) +
          Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.sin (θ t)) * Real.sin (θ t) +
        r t * (Real.cos (θ t) *
          ((-Fx (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.sin (θ t) +
            Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * Real.cos (θ t)) / r t)) =
        Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) := by
    field_simp [hr_ne]
    linear_combination Fy (r t * Real.cos (θ t)) (r t * Real.sin (θ t)) * hcs
  exact ⟨hfx ▸ hx, hfy ▸ hy⟩

/-- Invariant-curve method-of-characteristics PDE: if $r(s) = R(\theta(s), s)$ near $t$ along
a differentiable curve solving $\dot{r} = F$ and $\dot{\theta} = G$ at $t$, then $R$ satisfies
$\partial_t R(\theta(t), t) + G\,\partial_\theta R(\theta(t), t) = F$. -/
theorem invariantCurve_pde_of_hasFDerivAt {R : ℝ × ℝ → ℝ} {r θ : ℝ → ℝ} {F G : ℝ} {t : ℝ}
    (hrel : ∀ᶠ s in nhds t, r s = R (θ s, s))
    (hR : DifferentiableAt ℝ R (θ t, t))
    (hr : HasDerivAt r F t) (hθ : HasDerivAt θ G t) :
    fderiv ℝ R (θ t, t) (0, 1) + G * fderiv ℝ R (θ t, t) (1, 0) = F := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (θ s, s)) (G, 1) t := hθ.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ R (θ s, s)) (fderiv ℝ R (θ t, t) (G, 1)) t :=
    hR.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (θ s, s)) t hγ
  have heq : fderiv ℝ R (θ t, t) (G, 1) = F :=
    hcomp.unique (hr.congr_of_eventuallyEq (hrel.mono fun _ h ↦ h.symm))
  have hlin : fderiv ℝ R (θ t, t) (G, 1) =
      fderiv ℝ R (θ t, t) (0, 1) + G * fderiv ℝ R (θ t, t) (1, 0) := by
    have hsplit : (G, (1 : ℝ)) = (0, 1) + G • (1, (0 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  exact hlin ▸ heq

/-- Converse invariant-curve trajectory lifting: if $R$ solves the invariant-curve PDE at
$(\theta(t), t)$ and $\dot{\theta}(t) = G(R(\theta(t), t), \theta(t), t)$, then
$r(s) = R(\theta(s), s)$ has derivative $F(R(\theta(t), t), \theta(t), t)$ at $t$. -/
theorem hasDerivAt_invariantCurve_of_pde {R : ℝ × ℝ → ℝ} {F G : ℝ → ℝ → ℝ → ℝ}
    {θ : ℝ → ℝ} {t : ℝ} (hR : DifferentiableAt ℝ R (θ t, t))
    (hPDE : fderiv ℝ R (θ t, t) (0, 1) +
        G (R (θ t, t)) (θ t) t * fderiv ℝ R (θ t, t) (1, 0) = F (R (θ t, t)) (θ t) t)
    (hθ : HasDerivAt θ (G (R (θ t, t)) (θ t) t) t) :
    HasDerivAt (fun s ↦ R (θ s, s)) (F (R (θ t, t)) (θ t) t) t := by
  let g := G (R (θ t, t)) (θ t) t
  have hγ : HasDerivAt (fun s : ℝ ↦ (θ s, s)) (g, 1) t := hθ.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ R (θ s, s)) (fderiv ℝ R (θ t, t) (g, 1)) t :=
    hR.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (θ s, s)) t hγ
  have hlin : fderiv ℝ R (θ t, t) (g, 1) = F (R (θ t, t)) (θ t) t := by
    have hsplit : (g, (1 : ℝ)) = (0, 1) + g • (1, (0 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    exact hPDE
  rwa [hlin] at hcomp

/-- Smoothness of total angular mass $t \mapsto \int_0^{2\pi} P(\theta, t)\,d\theta$ on an open
set $I$ for any $C^1$ family $P(\theta, t)$. -/
theorem contDiffOn_integral_advectionDiffusion {I : Set ℝ} (hI : IsOpen I) {P : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Set.univ ×ˢ I)) :
    ContDiffOn ℝ 1 (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), P (θ, s)) I := by
  have hswap : ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hmap : Set.MapsTo Prod.swap (I ×ˢ [[0, 2 * Real.pi]]) (Set.univ ×ˢ I) :=
    fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩
  exact (hP.comp hswap.contDiffOn hmap).parametric_intervalIntegral hI

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) : Function.Periodic (deriv f) T := fun x ↦ by
  have hfun : (fun y ↦ f (y + T)) = f := funext hf
  have hcomp : deriv (fun y ↦ f (y + T)) x = deriv f (x + T) := by
    simpa using deriv_comp_add_const f T x
  rw [← hcomp, hfun]

/-- Conservation of total angular mass under $2\pi$-periodic advection–diffusion: for any
$2\pi$-periodic $C^2$ density $P(\theta, t)$ and $2\pi$-periodic $C^1$ velocity $G(\theta, t)$
satisfying $\partial_t P = -\partial_\theta(P G) + D\,\partial_\theta^2 P$ on $\mathbb{R} \times I$,
$t \mapsto \int_0^{2\pi} P(\theta, t)\,d\theta$ has derivative $0$ at every $t \in I$. -/
theorem hasDerivAt_integral_advectionDiffusion_eq_zero {I : Set ℝ} (hI : IsOpen I) {D : ℝ}
    {P G : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Set.univ ×ˢ I))
    (hG : ContDiffOn ℝ 1 G (Set.univ ×ˢ I))
    (hP_per : ∀ t ∈ I, Function.Periodic (fun θ ↦ P (θ, t)) (2 * Real.pi))
    (hG_per : ∀ t ∈ I, Function.Periodic (fun θ ↦ G (θ, t)) (2 * Real.pi))
    (hPDE : ∀ θ : ℝ, ∀ t ∈ I,
      deriv (fun s ↦ P (θ, s)) t =
        -deriv (fun φ ↦ P (φ, t) * G (φ, t)) θ +
          D * deriv (fun φ ↦ deriv (fun ψ ↦ P (ψ, t)) φ) θ)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), P (θ, s)) 0 t := by
  have hP1 : ContDiffOn ℝ 1 P (Set.univ ×ˢ I) := hP.of_le (by norm_num)
  let f : ℝ → ℝ → ℝ := fun s θ ↦ P (θ, s)
  have hswap : ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hF : ContDiffOn ℝ 1 f.uncurry (I ×ˢ [[0, 2 * Real.pi]]) :=
    hP1.comp hswap.contDiffOn fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩
  have hderiv_int :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := volume) (hI.mem_nhds ht) hF).hasDerivAt
  have hPt_slice : ContDiff ℝ 2 (fun θ : ℝ ↦ P (θ, t)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦
      (hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨Set.mem_univ _, ht⟩).contDiffAt Filter.univ_mem
  have hGt_slice : ContDiff ℝ 1 (fun θ : ℝ ↦ G (θ, t)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦
      (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨Set.mem_univ _, ht⟩).contDiffAt Filter.univ_mem
  have hfderiv_cont : Continuous (fun θ : ℝ ↦ fderiv ℝ (fun s ↦ P (θ, s)) t) := by
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
    have hP_fderiv : ContinuousOn (fderiv ℝ P) ((Set.univ : Set ℝ) ×ˢ I) :=
      hP1.continuousOn_fderiv_of_isOpen hopen le_rfl
    have hcomp_cont : Continuous (fun θ : ℝ ↦ fderiv ℝ P (θ, t)) :=
      hP_fderiv.comp_continuous (continuous_id.prodMk continuous_const)
        fun θ ↦ ⟨Set.mem_univ θ, ht⟩
    have hpost :=
      ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ ℝ)).continuous.comp hcomp_cont
    refine hpost.congr fun θ ↦ ?_
    have hPt_diff : DifferentiableAt ℝ P (θ, t) :=
      (hP1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ⟨Set.mem_univ _, ht⟩)
    have hinr : HasFDerivAt (fun s : ℝ ↦ (θ, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
      (hasFDerivAt_const θ t).prodMk (hasFDerivAt_id t)
    exact (hPt_diff.hasFDerivAt.comp t hinr).fderiv.symm
  have heval :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun s ↦ P (θ, s)) t) 1 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ P (θ, s)) t := by
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have hint : IntervalIntegrable (fun θ ↦ fderiv ℝ (fun s ↦ P (θ, s)) t) volume 0 (2 * Real.pi) :=
      hfderiv_cont.intervalIntegrable _ _
    have hcomm := ev1.intervalIntegral_comp_comm hint
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ev1 (fderiv ℝ (fun s ↦ P (θ, s)) t)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ P (θ, s)) t :=
      intervalIntegral.integral_congr fun _ _ ↦ fderiv_apply_one_eq_deriv
    exact hcomm.symm.trans hcongr
  let J : ℝ → ℝ := fun θ ↦ -(P (θ, t) * G (θ, t)) + D * deriv (fun ψ ↦ P (ψ, t)) θ
  have hPG_diff := (hPt_slice.of_le (by norm_num)).mul hGt_slice
  have hP'_diff : ContDiff ℝ 1 (fun θ ↦ deriv (fun ψ ↦ P (ψ, t)) θ) := by
    have heq : (fun θ ↦ deriv (fun ψ ↦ P (ψ, t)) θ) =
        fun θ ↦ fderiv ℝ (fun ψ ↦ P (ψ, t)) θ 1 := funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hPt_slice).2.2
  have hJ_deriv : ∀ θ : ℝ, HasDerivAt J (deriv (fun s ↦ P (θ, s)) t) θ := fun θ ↦ by
    have h1 := ((hPG_diff.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
    have h2 := ((hP'_diff.differentiable (by norm_num)).differentiableAt (x := θ)).hasDerivAt
    have hJ := h1.neg.add (h2.const_mul D)
    rwa [← hPDE θ t ht] at hJ
  have hJ_per : Function.Periodic J (2 * Real.pi) := fun θ ↦ by
    have hP0 : P (θ + 2 * Real.pi, t) = P (θ, t) := hP_per t ht θ
    have hG0 : G (θ + 2 * Real.pi, t) = G (θ, t) := hG_per t ht θ
    have hdP0 := periodic_deriv_of_periodic (hP_per t ht) θ
    change -(P (θ + 2 * Real.pi, t) * G (θ + 2 * Real.pi, t)) +
        D * deriv (fun ψ ↦ P (ψ, t)) (θ + 2 * Real.pi) =
      -(P (θ, t) * G (θ, t)) + D * deriv (fun ψ ↦ P (ψ, t)) θ
    rw [hP0, hG0, hdP0]
  have hJ_int : IntervalIntegrable (fun θ ↦ deriv (fun s ↦ P (θ, s)) t) volume 0 (2 * Real.pi) := by
    have heq : (fun θ ↦ deriv (fun s ↦ P (θ, s)) t) =
        fun θ ↦ fderiv ℝ (fun s ↦ P (θ, s)) t 1 := funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hfderiv_cont).intervalIntegrable
      _ _
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ P (θ, s)) t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hJ_deriv θ) hJ_int]
    have hper0 := hJ_per 0
    rw [zero_add] at hper0
    rw [hper0, sub_self]
  rwa [heval, hint_zero] at hderiv_int

/-- Conservation of total angular mass under $2\pi$-periodic advection–diffusion:
$\frac{d}{dt}\int_0^{2\pi} P(\theta, t)\,d\theta = 0$ on $I$. -/
theorem deriv_integral_advectionDiffusion_eq_zero {I : Set ℝ} (hI : IsOpen I) {D : ℝ}
    {P G : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Set.univ ×ˢ I))
    (hG : ContDiffOn ℝ 1 G (Set.univ ×ˢ I))
    (hP_per : ∀ t ∈ I, Function.Periodic (fun θ ↦ P (θ, t)) (2 * Real.pi))
    (hG_per : ∀ t ∈ I, Function.Periodic (fun θ ↦ G (θ, t)) (2 * Real.pi))
    (hPDE : ∀ θ : ℝ, ∀ t ∈ I,
      deriv (fun s ↦ P (θ, s)) t =
        -deriv (fun φ ↦ P (φ, t) * G (φ, t)) θ +
          D * deriv (fun φ ↦ deriv (fun ψ ↦ P (ψ, t)) φ) θ)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), P (θ, s)) t = 0 :=
  (hasDerivAt_integral_advectionDiffusion_eq_zero hI hP hG hP_per hG_per hPDE ht).deriv

/-! ### Non-vacuity and sharpness witnesses -/

/- Non-vacuity example: at $\Delta\omega = 2, \alpha = 0, Z = 1$, the interior point
$a = i(2 - \sqrt{3})$ satisfies $\|a\| < 1$, is an equilibrium of
`PaperLib.Dynamics.ottAntonsenVectorField`, has vanishing real part of $e^{i\alpha}\bar{Z} a$,
and has purely imaginary linearized eigenvalue $i\sqrt{3}$. -/
example :
    let a : ℂ := Complex.I * ((2 - Real.sqrt 3 : ℝ) : ℂ)
    ‖a‖ < 1 ∧
      ottAntonsenVectorField 2 0 1 a = 0 ∧
      (Complex.exp (Complex.I * (0 : ℂ)) * starRingEnd ℂ (1 : ℂ) * a).re = 0 ∧
      Complex.I * (2 : ℂ) - Complex.exp (Complex.I * (0 : ℂ)) * starRingEnd ℂ (1 : ℂ) * a =
        Complex.I * (Real.sqrt 3 : ℂ) ∧
      HasDerivAt (ottAntonsenVectorField 2 0 1) (Complex.I * (Real.sqrt 3 : ℂ)) a := by
  dsimp only
  let s : ℝ := 2 - Real.sqrt 3
  let a : ℂ := Complex.I * (s : ℂ)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := by
    dsimp [s]
    nlinarith [Real.sqrt_nonneg 3]
  have hs_lt : s < 1 := by
    dsimp [s]
    nlinarith [Real.sqrt_nonneg 3]
  have hnorm : ‖a‖ < 1 := by
    rw [show a = Complex.I * (s : ℂ) from rfl, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact hs_lt
  have hs_quad : s ^ 2 = 4 * s - 1 := by
    dsimp [s]
    nlinarith [hsq3]
  have hfix : ottAntonsenVectorField 2 0 1 a = 0 := by
    rw [ottAntonsenVectorField_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, map_one,
      Complex.ofReal_ofNat]
    have ha2 : a ^ 2 = -((s ^ 2 : ℝ) : ℂ) := by
      dsimp [a]
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [ha2, hs_quad]
    dsimp [a]
    push_cast
    rw [show Complex.I * 2 * (Complex.I * (s : ℂ)) = -2 * (s : ℂ) by
      calc Complex.I * 2 * (Complex.I * (s : ℂ)) = 2 * (Complex.I ^ 2) * (s : ℂ) := by ring
        _ = -2 * (s : ℂ) := by
          rw [Complex.I_sq]
          ring]
    ring
  have hre := re_cexp_conj_mul_eq_zero_of_ottAntonsen_fixedPt hnorm hfix
  have heig : Complex.I * (2 : ℂ) -
      Complex.exp (Complex.I * (0 : ℂ)) * starRingEnd ℂ (1 : ℂ) * a =
        Complex.I * (Real.sqrt 3 : ℂ) := by
    simp only [mul_zero, Complex.exp_zero, one_mul, map_one]
    dsimp [a, s]
    push_cast
    ring
  have hderiv : HasDerivAt (ottAntonsenVectorField 2 0 1) (Complex.I * (Real.sqrt 3 : ℂ)) a := by
    convert hasDerivAt_ottAntonsenVectorField 2 0 1 a using 1
    simpa using heig.symm
  exact ⟨hnorm, hfix, hre, heig, hderiv⟩

/- Sharpness example for $\|a\| < 1$ in spectral neutrality: at $\Delta\omega = 0, \alpha = 0,
Z = 1$, the boundary equilibria $a = 1$ and $a = -1$ lie on $\|a\| = 1$ and have nonzero real
linearized eigenvalues $\mp 1$. -/
example :
    (‖(1 : ℂ)‖ = 1 ∧
      ottAntonsenVectorField 0 0 1 1 = 0 ∧
      HasDerivAt (ottAntonsenVectorField 0 0 1) (-1) 1 ∧
      ((-1 : ℂ)).re = -1) ∧
    (‖(-1 : ℂ)‖ = 1 ∧
      ottAntonsenVectorField 0 0 1 (-1) = 0 ∧
      HasDerivAt (ottAntonsenVectorField 0 0 1) 1 (-1) ∧
      ((1 : ℂ)).re = 1) := by
  refine ⟨⟨norm_one, ?_, ?_, by simp⟩, ⟨by simp, ?_, ?_, by simp⟩⟩
  · simp [ottAntonsenVectorField_def]
  · simpa using hasDerivAt_ottAntonsenVectorField 0 0 1 1
  · simp [ottAntonsenVectorField_def]
  · simpa using hasDerivAt_ottAntonsenVectorField 0 0 1 (-1)

/- Non-vacuity example for invariant radial curves: $R(\theta, t) = 2 + \cos\theta$ is strictly
positive, solves $\partial_t R + 1 \cdot \partial_\theta R = -\sin\theta$, and generates positive
polar characteristics $(r(s), \theta(s)) = (2 + \cos(\theta_0 + s), \theta_0 + s)$. -/
example (θ₀ θ t : ℝ) :
    let R : ℝ × ℝ → ℝ := fun p ↦ 2 + Real.cos p.1
    (∀ p : ℝ × ℝ, 0 < R p) ∧
      fderiv ℝ R (θ, t) (0, 1) + 1 * fderiv ℝ R (θ, t) (1, 0) = -Real.sin θ ∧
      HasDerivAt (fun s ↦ θ₀ + s) 1 t ∧
      HasDerivAt (fun s ↦ R (θ₀ + s, s)) (-Real.sin (θ₀ + t)) t := by
  dsimp only
  let R : ℝ × ℝ → ℝ := fun p ↦ 2 + Real.cos p.1
  have hpos : ∀ p : ℝ × ℝ, 0 < R p := fun p ↦ by
    dsimp [R]
    linarith [Real.neg_one_le_cos p.1]
  have hR_deriv (φ s : ℝ) :
      HasFDerivAt R ((-Real.sin φ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, s) := by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (φ, s))
    exact ((Real.hasDerivAt_cos φ).comp_hasFDerivAt (φ, s) hfst).const_add 2
  have hpde : fderiv ℝ R (θ, t) (0, 1) + 1 * fderiv ℝ R (θ, t) (1, 0) = -Real.sin θ := by
    rw [(hR_deriv θ t).fderiv]
    simp
  have hθ_traj : HasDerivAt (fun s ↦ θ₀ + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add θ₀
  have hr_traj : HasDerivAt (fun s ↦ R (θ₀ + s, s)) (-Real.sin (θ₀ + t)) t := by
    refine hasDerivAt_invariantCurve_of_pde (G := fun _ _ _ ↦ 1) (F := fun _ φ _ ↦ -Real.sin φ)
      (hR_deriv (θ₀ + t) t).differentiableAt ?_ hθ_traj
    rw [(hR_deriv (θ₀ + t) t).fderiv]
    simp
  exact ⟨hpos, hpde, hθ_traj, hr_traj⟩

/- Non-vacuity example for advection–diffusion mass conservation: the smooth $2\pi$-periodic
traveling cosine profile $P(\theta, t) = (2\pi)^{-1}(1 + e^{-Dt}\cos(\theta - \omega t))$ solves
$\partial_t P = -\partial_\theta(\omega P) + D\,\partial_\theta^2 P$ and preserves total mass
$\int_0^{2\pi} P(\theta, t)\,d\theta = 1$. -/
example (ω D : ℝ) :
    let P : ℝ × ℝ → ℝ :=
      fun p ↦ (2 * Real.pi)⁻¹ * (1 + Real.exp (-D * p.2) * Real.cos (p.1 - ω * p.2))
    (∀ t : ℝ, Function.Periodic (fun θ ↦ P (θ, t)) (2 * Real.pi)) ∧
      ContDiff ℝ 2 P ∧
      (∀ θ t : ℝ,
        deriv (fun s ↦ P (θ, s)) t =
          -deriv (fun φ ↦ P (φ, t) * ω) θ +
            D * deriv (fun φ ↦ deriv (fun ψ ↦ P (ψ, t)) φ) θ) ∧
      (∀ t : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), P (θ, t) = 1) := by
  dsimp only
  let P : ℝ × ℝ → ℝ :=
    fun p ↦ (2 * Real.pi)⁻¹ * (1 + Real.exp (-D * p.2) * Real.cos (p.1 - ω * p.2))
  have hper : ∀ t : ℝ, Function.Periodic (fun θ ↦ P (θ, t)) (2 * Real.pi) := fun t θ ↦ by
    dsimp [P]
    rw [show (θ + 2 * Real.pi) - ω * t = (θ - ω * t) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hP_smooth : ContDiff ℝ 2 P :=
    contDiff_const.mul (contDiff_const.add
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
        (Real.contDiff_cos.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd)))))
  have hpde : ∀ θ t : ℝ,
      deriv (fun s ↦ P (θ, s)) t =
        -deriv (fun φ ↦ P (φ, t) * ω) θ +
          D * deriv (fun φ ↦ deriv (fun ψ ↦ P (ψ, t)) φ) θ := by
    intro θ t
    have he : HasDerivAt (fun s ↦ Real.exp (-D * s)) (-D * Real.exp (-D * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-D)).exp
    have hc : HasDerivAt (fun s ↦ Real.cos (θ - ω * s)) (ω * Real.sin (θ - ω * t)) t := by
      have hlin : HasDerivAt (fun s ↦ θ - ω * s) (-ω) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).const_sub θ
      simpa [neg_mul, neg_neg, mul_comm] using hlin.cos
    have hdt :
        HasDerivAt (fun s ↦ P (θ, s))
          ((2 * Real.pi)⁻¹ * (-D * Real.exp (-D * t) * Real.cos (θ - ω * t) +
            Real.exp (-D * t) * (ω * Real.sin (θ - ω * t)))) t := by
      simpa only [P, mul_assoc] using ((he.fun_mul hc).const_add 1).const_mul (2 * Real.pi)⁻¹
    have hP_φ (φ : ℝ) :
        HasDerivAt (fun ψ ↦ P (ψ, t))
          (-(2 * Real.pi)⁻¹ * Real.exp (-D * t) * Real.sin (φ - ω * t)) φ := by
      have hcφ := ((hasDerivAt_id φ).sub_const (ω * t)).cos
      have h1 := ((hcφ.const_mul (Real.exp (-D * t))).const_add 1).const_mul (2 * Real.pi)⁻¹
      have hval : (2 * Real.pi)⁻¹ * (Real.exp (-D * t) * (-Real.sin (φ - ω * t) * 1)) =
          -(2 * Real.pi)⁻¹ * Real.exp (-D * t) * Real.sin (φ - ω * t) := by ring
      simpa only [P, hval, id_eq] using h1
    have hP'_fun :
        (fun φ ↦ deriv (fun ψ ↦ P (ψ, t)) φ) =
          fun φ ↦ -(2 * Real.pi)⁻¹ * Real.exp (-D * t) * Real.sin (φ - ω * t) :=
      funext fun φ ↦ (hP_φ φ).deriv
    have hP2_deriv :
        deriv (fun φ ↦ deriv (fun ψ ↦ P (ψ, t)) φ) θ =
          -(2 * Real.pi)⁻¹ * Real.exp (-D * t) * Real.cos (θ - ω * t) := by
      rw [hP'_fun]
      have hs := ((hasDerivAt_id θ).sub_const (ω * t)).sin.const_mul
        (-(2 * Real.pi)⁻¹ * Real.exp (-D * t))
      simpa only [id_eq, mul_one] using hs.deriv
    rw [hdt.deriv, ((hP_φ θ).mul_const ω).deriv, hP2_deriv]
    ring
  have hint : ∀ t : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), P (θ, t) = 1 := by
    intro t
    have hcos_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - ω * t) = 0 := by
      rw [intervalIntegral.integral_comp_sub_right (fun u ↦ Real.cos u) (ω * t), integral_cos,
        show 2 * Real.pi - ω * t = (-ω * t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      simp
    have hterm_int :
        IntervalIntegrable (fun θ ↦ Real.exp (-D * t) * Real.cos (θ - ω * t))
          volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hP_int :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P (θ, t) =
          (2 * Real.pi)⁻¹ *
            ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
              Real.exp (-D * t) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - ω * t)) := by
      dsimp [P]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hterm_int,
        intervalIntegral.integral_const_mul]
    rw [hP_int, hcos_int, mul_zero, add_zero, intervalIntegral.integral_const]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    simp [smul_eq_mul]
    field_simp [hpi]
  exact ⟨hper, hP_smooth, hpde, hint⟩

end PaperLib.Dynamics
