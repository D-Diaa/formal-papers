module

public import PaperLib.Analysis.SpecialFunctions.ComplexAiry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Complex Airy Combination, Tietjens Function, and Linearized Airy Green's Kernel

Complex-variable Airy function combinations, ray-integrated primitives, the Tietjens function
associated with the principal $-\frac{5\pi}{6}$ ray, auxiliary Airy origin-value identities,
principal-branch power identities, and the linearized Airy Green's function kernel on top of
`PaperLib.Analysis.SpecialFunctions.ComplexAiry` and
`PaperLib.Analysis.SpecialFunctions.Airy`.

## Main declarations

- `ComplexAiry.airyCi`, `ComplexAiry.airyCi_zero`, `ComplexAiry.differentiable_airyCi`,
  `ComplexAiry.analyticAt_airyCi`, `ComplexAiry.contDiff_airyCi`, `ComplexAiry.deriv_airyCi`,
  `ComplexAiry.deriv_airyCi_zero`, `ComplexAiry.deriv_deriv_airyCi`,
  `ComplexAiry.wronskian_airyAi_airyBi`, `ComplexAiry.wronskian_airyAi_airyCi`: the unit-Wronskian
  complex Airy combination $\mathrm{Ci}(z) = -i\pi(\mathrm{Ai}(z) + i\mathrm{Bi}(z))$.
- `ComplexAiry.airyAiPrim1`, `ComplexAiry.airyAiPrim1_eq_neg_mul_integral`,
  `ComplexAiry.airyAiPrim2`, `ComplexAiry.tietjensArg`, `ComplexAiry.tietjensArg_cube`,
  `ComplexAiry.tietjens`, `ComplexAiry.tietjens_eq_neg_airyRayA2_div`:
  ray-integrated Airy primitives and the Tietjens function.
- `ComplexAiry.tietjens_pole_coeff`, `ComplexAiry.tietjens_const_term`,
  `ComplexAiry.neg_tietjensArg_cpow_neg_three_halves`,
  `ComplexAiry.neg_tietjensArg_one_cpow_neg_three_halves`,
  `ComplexAiry.neg_tietjensArg_one_cpow_ne_neg`: auxiliary Airy origin-value algebraic identities
  and principal-branch large-argument power identities.
- `ComplexAiry.airyGreenKernel`, `ComplexAiry.airyGreenKernel_symm`,
  `ComplexAiry.airyGreenKernel_self`, `ComplexAiry.continuous_airyGreenKernel_right`,
  `ComplexAiry.deriv_airyGreenKernel_of_lt`, `ComplexAiry.deriv_airyGreenKernel_of_gt`,
  `ComplexAiry.airyGreenKernel_ode_of_ne`, `ComplexAiry.hasDerivWithinAt_airyGreenKernel_Iic`,
  `ComplexAiry.hasDerivWithinAt_airyGreenKernel_Ici`, `ComplexAiry.airyGreenKernel_deriv_jump`:
  the linearized Airy Green's function kernel, its off-diagonal ODE, and its diagonal derivative
  jump.
- `ComplexAiry.airyCi_zero_ne_zero`, `ComplexAiry.tietjens_zero`,
  `ComplexAiry.airyGreenKernel_deriv_jump_ne_zero`: basic nonvanishing and evaluation corollaries.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace ComplexAiry

/-! ### Private Helpers -/

private lemma differentiable_deriv_airyAi_local : Differentiable ℂ (deriv TauCeti.airyAi) :=
  ((contDiff_infty_iff_deriv.mp TauCeti.contDiff_airyAi).2).differentiable (by simp)

private lemma differentiable_deriv_airyBi_local : Differentiable ℂ (deriv TauCeti.airyBi) :=
  ((contDiff_infty_iff_deriv.mp TauCeti.contDiff_airyBi).2).differentiable (by simp)

private lemma hasDerivAt_comp_ofReal {f : ℂ → ℂ} {γ y_c : ℂ} {y : ℝ}
    (hf : DifferentiableAt ℂ f (γ * ((y : ℂ) - y_c))) :
    HasDerivAt (fun t : ℝ ↦ f (γ * ((t : ℂ) - y_c)))
      (γ * deriv f (γ * ((y : ℂ) - y_c))) y := by
  have hg : HasDerivAt (fun t : ℝ ↦ γ * ((t : ℂ) - y_c)) γ y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - y_c) 1 y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).sub_const y_c
    simpa using h1.const_mul γ
  have hcomp :=
    ((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp y hg.hasFDerivAt).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul]

private lemma exp_neg_five_pi_div_six :
    -Complex.exp (Complex.I * (Real.pi / 6)) = Complex.exp (Complex.I * (-(5 * Real.pi / 6))) := by
  rw [show Complex.I * (-(5 * Real.pi / 6)) = -(Complex.I * Real.pi) + Complex.I * (Real.pi / 6)
    by ring, Complex.exp_add, Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_pi_mul_I]
  ring

private lemma exp_five_pi_div_six_re :
    (Complex.exp (Complex.I * (5 * Real.pi / 6))).re = -Real.sqrt 3 / 2 := by
  rw [show Complex.I * (5 * Real.pi / 6 : ℂ) = ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  ring

private lemma exp_five_pi_div_six_im :
    (Complex.exp (Complex.I * (5 * Real.pi / 6))).im = 1 / 2 := by
  rw [show Complex.I * (5 * Real.pi / 6 : ℂ) = ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  ring

/-! ### Complex Airy Combination `airyCi` -/

/-- Unit-Wronskian complex Airy combination
$\mathrm{Ci}(z) = -i\pi(\mathrm{Ai}(z) + i\mathrm{Bi}(z))$. -/
def airyCi (z : ℂ) : ℂ :=
  -Complex.I * Real.pi * (TauCeti.airyAi z + Complex.I * TauCeti.airyBi z)

/-- Function-level unfolding of `airyCi`. -/
theorem airyCi_def :
    airyCi = fun z ↦ -Complex.I * Real.pi * (TauCeti.airyAi z + Complex.I * TauCeti.airyBi z) := by
  rfl

@[simp]
theorem airyCi_apply (z : ℂ) :
    airyCi z = -Complex.I * Real.pi * (TauCeti.airyAi z + Complex.I * TauCeti.airyBi z) := by
  rfl

/-- Exact value of `airyCi` at the origin. -/
theorem airyCi_zero :
    airyCi 0 =
      Real.pi * ((3 : ℂ) ^ (-1 / 6 : ℂ) - Complex.I * (3 : ℂ) ^ (-2 / 3 : ℂ)) /
        Complex.Gamma (2 / 3) := by
  rw [airyCi_apply, TauCeti.airyAi_zero, TauCeti.airyBi_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -Complex.I * Real.pi *
        ((3 : ℂ) ^ (-2 / 3 : ℂ) / Complex.Gamma (2 / 3) +
          Complex.I * ((3 : ℂ) ^ (-1 / 6 : ℂ) / Complex.Gamma (2 / 3)))
      = Real.pi *
          (-(Complex.I * Complex.I) * (3 : ℂ) ^ (-1 / 6 : ℂ) -
            Complex.I * (3 : ℂ) ^ (-2 / 3 : ℂ)) / Complex.Gamma (2 / 3) := by ring
    _ = Real.pi * ((3 : ℂ) ^ (-1 / 6 : ℂ) - Complex.I * (3 : ℂ) ^ (-2 / 3 : ℂ)) /
          Complex.Gamma (2 / 3) := by rw [hI]; ring

/-- `airyCi` is entire on `ℂ`. -/
theorem differentiable_airyCi : Differentiable ℂ airyCi := by
  rw [airyCi_def]
  exact ((TauCeti.differentiable_airyAi).add
    (TauCeti.differentiable_airyBi.const_mul Complex.I)).const_mul (-Complex.I * Real.pi)

/-- `airyCi` is analytic at every complex point. -/
theorem analyticAt_airyCi (z : ℂ) : AnalyticAt ℂ airyCi z := by
  rw [airyCi_def]
  exact analyticAt_const.mul
    ((TauCeti.analyticAt_airyAi z).add (analyticAt_const.mul (TauCeti.analyticAt_airyBi z)))

/-- `airyCi` is complex-smooth of class $C^\infty$. -/
theorem contDiff_airyCi : ContDiff ℂ (⊤ : ℕ∞) airyCi := by
  rw [airyCi_def]
  exact (TauCeti.contDiff_airyAi.add
    (contDiff_const.mul TauCeti.contDiff_airyBi)).const_smul (-Complex.I * Real.pi)

/-- First derivative of `airyCi`. -/
theorem deriv_airyCi (z : ℂ) :
    deriv airyCi z =
      -Complex.I * Real.pi * (deriv TauCeti.airyAi z + Complex.I * deriv TauCeti.airyBi z) := by
  have h : HasDerivAt airyCi
      (-Complex.I * Real.pi * (deriv TauCeti.airyAi z + Complex.I * deriv TauCeti.airyBi z)) z := by
    rw [airyCi_def]
    exact ((TauCeti.differentiable_airyAi z).hasDerivAt.add
      ((TauCeti.differentiable_airyBi z).hasDerivAt.const_mul Complex.I)).const_mul
      (-Complex.I * Real.pi)
  exact h.deriv

/-- Exact value of the derivative of `airyCi` at the origin. -/
theorem deriv_airyCi_zero :
    deriv airyCi 0 =
      Real.pi * ((3 : ℂ) ^ (1 / 6 : ℂ) + Complex.I * (3 : ℂ) ^ (-1 / 3 : ℂ)) /
        Complex.Gamma (1 / 3) := by
  rw [deriv_airyCi, TauCeti.deriv_airyAi_zero, TauCeti.deriv_airyBi_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -Complex.I * Real.pi *
        (-(3 : ℂ) ^ (-1 / 3 : ℂ) / Complex.Gamma (1 / 3) +
          Complex.I * ((3 : ℂ) ^ (1 / 6 : ℂ) / Complex.Gamma (1 / 3)))
      = Real.pi *
          (-(Complex.I * Complex.I) * (3 : ℂ) ^ (1 / 6 : ℂ) +
            Complex.I * (3 : ℂ) ^ (-1 / 3 : ℂ)) / Complex.Gamma (1 / 3) := by ring
    _ = Real.pi * ((3 : ℂ) ^ (1 / 6 : ℂ) + Complex.I * (3 : ℂ) ^ (-1 / 3 : ℂ)) /
          Complex.Gamma (1 / 3) := by rw [hI]; ring

/-- `airyCi` satisfies the complex Airy differential equation $w''(z) = z\,w(z)$. -/
theorem deriv_deriv_airyCi (z : ℂ) : deriv (deriv airyCi) z = z * airyCi z := by
  have hfun : deriv airyCi = fun w ↦
      -Complex.I * Real.pi * (deriv TauCeti.airyAi w + Complex.I * deriv TauCeti.airyBi w) :=
    funext deriv_airyCi
  have h : HasDerivAt (deriv airyCi)
      (-Complex.I * Real.pi *
        (deriv (deriv TauCeti.airyAi) z + Complex.I * deriv (deriv TauCeti.airyBi) z)) z := by
    rw [hfun]
    exact ((differentiable_deriv_airyAi_local z).hasDerivAt.add
      ((differentiable_deriv_airyBi_local z).hasDerivAt.const_mul Complex.I)).const_mul
      (-Complex.I * Real.pi)
  rw [h.deriv, TauCeti.deriv_deriv_airyAi, TauCeti.deriv_deriv_airyBi, airyCi_apply]
  ring

/-- Constant Wronskian $W(\mathrm{Ai}, \mathrm{Bi}) = 1/\pi$ on `ℂ`. -/
theorem wronskian_airyAi_airyBi (z : ℂ) :
    TauCeti.airyAi z * deriv TauCeti.airyBi z - deriv TauCeti.airyAi z * TauCeti.airyBi z =
      1 / Real.pi := by
  rw [one_div]
  exact TauCeti.wronskian_airyAi_airyBi z

/-- Unit Wronskian $W(\mathrm{Ai}, \mathrm{Ci}) = 1$ on `ℂ`. -/
theorem wronskian_airyAi_airyCi (z : ℂ) :
    TauCeti.airyAi z * deriv airyCi z - deriv TauCeti.airyAi z * airyCi z = 1 := by
  rw [deriv_airyCi, airyCi_apply]
  have hW := wronskian_airyAi_airyBi z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    TauCeti.airyAi z *
          (-Complex.I * Real.pi *
            (deriv TauCeti.airyAi z + Complex.I * deriv TauCeti.airyBi z)) -
        deriv TauCeti.airyAi z *
          (-Complex.I * Real.pi * (TauCeti.airyAi z + Complex.I * TauCeti.airyBi z))
      = -(Complex.I * Complex.I) * Real.pi *
          (TauCeti.airyAi z * deriv TauCeti.airyBi z -
            deriv TauCeti.airyAi z * TauCeti.airyBi z) := by ring
    _ = Real.pi * (1 / Real.pi) := by rw [hI, hW]; ring
    _ = 1 := mul_one_div_cancel hpi

/-! ### Ray-Integrated Airy Primitives and Tietjens Function -/

/-- First ray-integrated Airy primitive vanishing along the ray $\arg \xi = \pi/6$. -/
def airyAiPrim1 (ξ : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi / 6)) *
    airyRayA1 0 (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ)

/-- Function-level unfolding of `airyAiPrim1`. -/
theorem airyAiPrim1_def :
    airyAiPrim1 = fun ξ ↦
      Complex.exp (Complex.I * (Real.pi / 6)) *
        airyRayA1 0 (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ) := by
  rfl

@[simp]
theorem airyAiPrim1_apply (ξ : ℂ) :
    airyAiPrim1 ξ =
      Complex.exp (Complex.I * (Real.pi / 6)) *
        airyRayA1 0 (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ) := by
  rfl

/-- Integral representation of `airyAiPrim1` along the ray $\xi + e^{i\pi/6}\mathbb{R}_{>0}$. -/
theorem airyAiPrim1_eq_neg_mul_integral (ξ : ℂ) :
    airyAiPrim1 ξ =
      -Complex.exp (Complex.I * (Real.pi / 6)) *
        ∫ t in Set.Ioi (0 : ℝ),
          TauCeti.airyAi (ξ + Complex.exp (Complex.I * (Real.pi / 6)) * (t : ℂ)) := by
  rw [airyAiPrim1_apply, airyRayA1_apply]
  have harg : ∀ t : ℝ,
      Complex.exp (Complex.I * (Real.pi / 6 - (0 : ℝ))) *
          (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ + (t : ℂ)) =
        ξ + Complex.exp (Complex.I * (Real.pi / 6)) * (t : ℂ) := by
    intro t
    have hexp :
        Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp (-Complex.I * (Real.pi / 6)) = 1 := by
      rw [← Complex.exp_add]
      simp
    simp only [Complex.ofReal_zero, sub_zero]
    calc
      Complex.exp (Complex.I * (Real.pi / 6)) *
          (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ + (t : ℂ))
        = (Complex.exp (Complex.I * (Real.pi / 6)) *
            Complex.exp (-Complex.I * (Real.pi / 6))) * ξ +
            Complex.exp (Complex.I * (Real.pi / 6)) * (t : ℂ) := by ring
      _ = ξ + Complex.exp (Complex.I * (Real.pi / 6)) * (t : ℂ) := by rw [hexp, one_mul]
  simp_rw [harg]
  ring

/-- Second ray-integrated Airy primitive associated with `airyRayA2`. -/
def airyAiPrim2 (ξ : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi / 3)) *
    airyRayA2 0 (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ)

/-- Function-level unfolding of `airyAiPrim2`. -/
theorem airyAiPrim2_def :
    airyAiPrim2 = fun ξ ↦
      Complex.exp (Complex.I * (Real.pi / 3)) *
        airyRayA2 0 (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ) := by
  rfl

@[simp]
theorem airyAiPrim2_apply (ξ : ℂ) :
    airyAiPrim2 ξ =
      Complex.exp (Complex.I * (Real.pi / 3)) *
        airyRayA2 0 (Complex.exp (-Complex.I * (Real.pi / 6)) * ξ) := by
  rfl

/-- Principal rotated argument $\xi_1(z) = -e^{i\pi/6} z$ for the Tietjens function. -/
def tietjensArg (z : ℂ) : ℂ :=
  -Complex.exp (Complex.I * (Real.pi / 6)) * z

/-- Function-level unfolding of `tietjensArg`. -/
theorem tietjensArg_def :
    tietjensArg = fun z ↦ -Complex.exp (Complex.I * (Real.pi / 6)) * z := by
  rfl

@[simp]
theorem tietjensArg_apply (z : ℂ) :
    tietjensArg z = -Complex.exp (Complex.I * (Real.pi / 6)) * z := by
  rfl

/-- `tietjensArg` vanishes at the origin. -/
theorem tietjensArg_zero : tietjensArg 0 = 0 := by
  simp [tietjensArg_apply]

/-- `tietjensArg` preserves nonvanishing. -/
theorem tietjensArg_ne_zero {z : ℂ} (hz : z ≠ 0) : tietjensArg z ≠ 0 := by
  rw [tietjensArg_apply]
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hz

/-- Cubic rotation identity $\xi_1(z)^3 = -i z^3$. -/
theorem tietjensArg_cube (z : ℂ) : tietjensArg z ^ 3 = -Complex.I * z ^ 3 := by
  rw [tietjensArg_apply]
  have hexp : Complex.exp (Complex.I * (Real.pi / 6)) ^ 3 = Complex.I := by
    rw [← Complex.exp_nat_mul]
    rw [show (3 : ℕ) * (Complex.I * (Real.pi / 6 : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  calc
    (-Complex.exp (Complex.I * (Real.pi / 6)) * z) ^ 3
      = -(Complex.exp (Complex.I * (Real.pi / 6)) ^ 3) * z ^ 3 := by ring
    _ = -Complex.I * z ^ 3 := by rw [hexp]

/-- The Tietjens function
$F(z) = A_2^{\mathrm{prim}}(\xi_1(z)) / (\xi_1(z) A_1^{\mathrm{prim}}(\xi_1(z)))$. -/
def tietjens (z : ℂ) : ℂ :=
  airyAiPrim2 (tietjensArg z) / (tietjensArg z * airyAiPrim1 (tietjensArg z))

/-- Function-level unfolding of `tietjens`. -/
theorem tietjens_def :
    tietjens = fun z ↦
      airyAiPrim2 (tietjensArg z) / (tietjensArg z * airyAiPrim1 (tietjensArg z)) := by
  rfl

@[simp]
theorem tietjens_apply (z : ℂ) :
    tietjens z =
      airyAiPrim2 (tietjensArg z) / (tietjensArg z * airyAiPrim1 (tietjensArg z)) := by
  rfl

/-- Phase-cancelled formula for the Tietjens function in terms of `airyRayA1` and `airyRayA2`. -/
theorem tietjens_eq_neg_airyRayA2_div (z : ℂ) :
    tietjens z = -(airyRayA2 0 (-z) / (z * airyRayA1 0 (-z))) := by
  have harg : Complex.exp (-Complex.I * (Real.pi / 6)) * tietjensArg z = -z := by
    rw [tietjensArg_apply]
    have h1 :
        Complex.exp (-Complex.I * (Real.pi / 6)) * Complex.exp (Complex.I * (Real.pi / 6)) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc
      Complex.exp (-Complex.I * (Real.pi / 6)) * (-Complex.exp (Complex.I * (Real.pi / 6)) * z)
        = -(Complex.exp (-Complex.I * (Real.pi / 6)) *
            Complex.exp (Complex.I * (Real.pi / 6))) * z := by ring
      _ = -z := by rw [h1]; ring
  have hexp3 :
      Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp (Complex.I * (Real.pi / 6)) =
        Complex.exp (Complex.I * (Real.pi / 3)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [tietjens_apply, airyAiPrim1_apply, airyAiPrim2_apply, harg, tietjensArg_apply]
  have hden :
      -Complex.exp (Complex.I * (Real.pi / 6)) * z *
          (Complex.exp (Complex.I * (Real.pi / 6)) * airyRayA1 0 (-z)) =
        Complex.exp (Complex.I * (Real.pi / 3)) * -(z * airyRayA1 0 (-z)) := by
    calc
      -Complex.exp (Complex.I * (Real.pi / 6)) * z *
          (Complex.exp (Complex.I * (Real.pi / 6)) * airyRayA1 0 (-z))
        = (Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp (Complex.I * (Real.pi / 6))) *
            -(z * airyRayA1 0 (-z)) := by ring
      _ = Complex.exp (Complex.I * (Real.pi / 3)) * -(z * airyRayA1 0 (-z)) := by rw [hexp3]
  rw [hden, mul_div_mul_left _ _ (Complex.exp_ne_zero _), div_neg]

/-! ### Exact Small-Argument Residue and Constant-Term Identities -/

/-- Exact residue coefficient of the $1/z$ pole in the small-argument Laurent expansion of the
Tietjens function. -/
theorem tietjens_pole_coeff :
    (-deriv TauCeti.airyAi 0) /
        ((-Complex.exp (Complex.I * (Real.pi / 6))) * (-(1 / 3 : ℂ))) =
      3 * deriv TauCeti.airyAi 0 * Complex.exp (Complex.I * (5 * Real.pi / 6)) := by
  have hexp :
      Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp (Complex.I * (5 * Real.pi / 6)) =
        -1 := by
    rw [← Complex.exp_add, show Complex.I * (Real.pi / 6 : ℂ) + Complex.I * (5 * Real.pi / 6 : ℂ) =
      (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
  have hne : (-Complex.exp (Complex.I * (Real.pi / 6))) * (-(1 / 3 : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (by norm_num)
  rw [div_eq_iff hne]
  calc
    -deriv TauCeti.airyAi 0
      = deriv TauCeti.airyAi 0 * (-1) := by ring
    _ = deriv TauCeti.airyAi 0 *
          (Complex.exp (Complex.I * (Real.pi / 6)) * Complex.exp (Complex.I * (5 * Real.pi / 6)))
            := by
        rw [hexp]
    _ = 3 * deriv TauCeti.airyAi 0 * Complex.exp (Complex.I * (5 * Real.pi / 6)) *
          (-Complex.exp (Complex.I * (Real.pi / 6)) * -(1 / 3 : ℂ)) := by ring

/-- Exact constant term $1 - \frac{3\sqrt{3}}{2\pi}$ in the small-argument Laurent expansion of the
Tietjens function. -/
theorem tietjens_const_term :
    1 - ((-deriv TauCeti.airyAi 0) * TauCeti.airyAi 0) / (-(1 / 3 : ℂ)) ^ 2 =
      ((1 - 3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) := by
  have hprod : (-deriv TauCeti.airyAi 0) * TauCeti.airyAi 0 =
    (Real.sqrt 3 : ℂ) / (6 * Real.pi) := by
    rw [neg_mul, mul_comm, airyAi_zero_mul_deriv_airyAi_zero]
    ring
  rw [hprod]
  push_cast
  ring

/-! ### Principal-Branch Power Identity along the Positive Real Axis -/

/-- Principal-branch complex power identity along the positive real axis:
$-(\xi_1(x))^{-3/2} = e^{i\pi/4} x^{-3/2}$ for $x > 0$. -/
theorem neg_tietjensArg_cpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    -(tietjensArg (x : ℂ)) ^ (-(3 / 2 : ℂ)) =
      Complex.exp (Complex.I * (Real.pi / 4)) * (x : ℂ) ^ (-(3 / 2 : ℂ)) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hξ_ne : tietjensArg (x : ℂ) ≠ 0 := tietjensArg_ne_zero hx_ne
  have hξ_eq :
      tietjensArg (x : ℂ) =
        (x : ℂ) * Complex.exp (((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I) := by
    rw [tietjensArg_apply, exp_neg_five_pi_div_six]
    push_cast
    ring_nf
  have hnorm : ‖tietjensArg (x : ℂ)‖ = x := by
    rw [hξ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg (tietjensArg (x : ℂ)) = -(5 * Real.pi / 6) := by
    rw [hξ_eq, Complex.arg_real_mul _ hx, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  have hlog :
      Complex.log (tietjensArg (x : ℂ)) =
        (Real.log x : ℂ) + ((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, hnorm, harg]
  have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
    rw [Complex.ofReal_log hx.le]
  rw [Complex.cpow_def_of_ne_zero hξ_ne, Complex.cpow_def_of_ne_zero hx_ne, hlog, hlogx]
  have hexp_phase :
      Complex.exp (Complex.I * (Real.pi / 4)) =
        -Complex.exp (((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I * -(3 / 2 : ℂ)) := by
    have hangle :
        ((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I * -(3 / 2 : ℂ) =
          (Real.pi : ℂ) * Complex.I + Complex.I * (Real.pi / 4) := by
      push_cast
      ring
    rw [hangle, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  calc
    -Complex.exp (((Real.log x : ℂ) + ((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I) * -(3 / 2 : ℂ))
      = -Complex.exp ((Real.log x : ℂ) * -(3 / 2 : ℂ) +
          ((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I * -(3 / 2 : ℂ)) := by
          congr 2; ring
    _ = -Complex.exp (((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I * -(3 / 2 : ℂ)) *
          Complex.exp ((Real.log x : ℂ) * -(3 / 2 : ℂ)) := by
          rw [Complex.exp_add]; ring
    _ = Complex.exp (Complex.I * (Real.pi / 4)) *
          Complex.exp ((Real.log x : ℂ) * -(3 / 2 : ℂ)) := by
          rw [hexp_phase]

/-- Normalization of the principal-branch power identity at $x = 1$. -/
theorem neg_tietjensArg_one_cpow_neg_three_halves :
    -(tietjensArg (1 : ℂ)) ^ (-(3 / 2 : ℂ)) = Complex.exp (Complex.I * (Real.pi / 4)) := by
  have h := neg_tietjensArg_cpow_neg_three_halves (x := 1) zero_lt_one
  simpa using h

/-- Sign sharpness witness: $-(\xi_1(1))^{-3/2} \ne -e^{i\pi/4}$. -/
theorem neg_tietjensArg_one_cpow_ne_neg :
    -(tietjensArg (1 : ℂ)) ^ (-(3 / 2 : ℂ)) ≠ -Complex.exp (Complex.I * (Real.pi / 4)) := by
  rw [neg_tietjensArg_one_cpow_neg_three_halves]
  intro h
  have h2 : (2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) = 0 := by
    linear_combination h
  have h0 : Complex.exp (Complex.I * (Real.pi / 4)) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact Complex.exp_ne_zero _ h0

/-! ### Linearized Airy Green's Function Kernel -/

/-- Linearized Airy Green's function kernel constructed from the unit-Wronskian pair
$(\mathrm{Ai}, \mathrm{Ci})$. -/
def airyGreenKernel (ε γ y_c : ℂ) (x y : ℝ) : ℂ :=
  (1 / (ε * γ)) *
    if y ≤ x then
      airyCi (γ * ((y : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))
    else
      airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((y : ℂ) - y_c))

/-- Function-level unfolding of `airyGreenKernel`. -/
theorem airyGreenKernel_def (ε γ y_c : ℂ) (x : ℝ) :
    airyGreenKernel ε γ y_c x = fun y ↦
      (1 / (ε * γ)) *
        if y ≤ x then
          airyCi (γ * ((y : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))
        else
          airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((y : ℂ) - y_c)) := by
  rfl

@[simp]
theorem airyGreenKernel_apply (ε γ y_c : ℂ) (x y : ℝ) :
    airyGreenKernel ε γ y_c x y =
      (1 / (ε * γ)) *
        if y ≤ x then
          airyCi (γ * ((y : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))
        else
          airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((y : ℂ) - y_c)) := by
  rfl

/-- Symmetry of the linearized Airy Green's kernel: $G(x, y) = G(y, x)$. -/
theorem airyGreenKernel_symm (ε γ y_c : ℂ) (x y : ℝ) :
    airyGreenKernel ε γ y_c x y = airyGreenKernel ε γ y_c y x := by
  simp only [airyGreenKernel_apply]
  split_ifs with h1 h2 h2
  · have hxy : y = x := le_antisymm h1 h2
    subst hxy
    rfl
  · rfl
  · rfl
  · exact (h1 (le_of_not_ge h2)).elim

/-- Diagonal value of `airyGreenKernel`. -/
theorem airyGreenKernel_self (ε γ y_c : ℂ) (x : ℝ) :
    airyGreenKernel ε γ y_c x x =
      (1 / (ε * γ)) * (airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by
  simp [airyGreenKernel_apply]

/-- `airyGreenKernel ε γ y_c x` is continuous in its second real variable across the diagonal. -/
theorem continuous_airyGreenKernel_right (ε γ y_c : ℂ) (x : ℝ) :
    Continuous (airyGreenKernel ε γ y_c x) := by
  rw [airyGreenKernel_def]
  have harg : Continuous (fun y : ℝ ↦ γ * ((y : ℂ) - y_c)) :=
    continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)
  have hL : Continuous
      (fun y : ℝ ↦ airyCi (γ * ((y : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) :=
    (differentiable_airyCi.continuous.comp harg).mul continuous_const
  have hR : Continuous
      (fun y : ℝ ↦ airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((y : ℂ) - y_c))) :=
    continuous_const.mul (TauCeti.differentiable_airyAi.continuous.comp harg)
  refine continuous_const.mul (Continuous.if_le hL hR continuous_id continuous_const ?_)
  intro y hy
  simp [hy]

private lemma eventuallyEq_airyGreenKernel_left (ε γ y_c : ℂ) {x y : ℝ} (h : y < x) :
    airyGreenKernel ε γ y_c x =ᶠ[𝓝 y]
      fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((t : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by
  filter_upwards [Iio_mem_nhds h] with t ht
  rw [airyGreenKernel_apply, ite_eq_left_iff.mpr (fun hnt ↦ (hnt (le_of_lt ht)).elim)]

private lemma eventuallyEq_airyGreenKernel_right (ε γ y_c : ℂ) {x y : ℝ} (h : x < y) :
    airyGreenKernel ε γ y_c x =ᶠ[𝓝 y]
      fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((t : ℂ) - y_c))) := by
  filter_upwards [Ioi_mem_nhds h] with t ht
  rw [airyGreenKernel_apply, ite_eq_right_iff.mpr (fun hle ↦ (not_le_of_gt ht hle).elim)]

/-- First derivative of `airyGreenKernel ε γ y_c x` to the left of the diagonal ($y < x$). -/
theorem deriv_airyGreenKernel_of_lt (ε γ y_c : ℂ) {x y : ℝ} (h : y < x) :
    deriv (airyGreenKernel ε γ y_c x) y =
      (1 / (ε * γ)) *
        (γ * deriv airyCi (γ * ((y : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by
  rw [(eventuallyEq_airyGreenKernel_left ε γ y_c h).deriv_eq]
  have hd : HasDerivAt
      (fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((t : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      ((1 / (ε * γ)) *
        (γ * deriv airyCi (γ * ((y : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c)))) y :=
    ((hasDerivAt_comp_ofReal (differentiable_airyCi _)).mul_const _).const_mul _
  exact hd.deriv

/-- First derivative of `airyGreenKernel ε γ y_c x` to the right of the diagonal ($x < y$). -/
theorem deriv_airyGreenKernel_of_gt (ε γ y_c : ℂ) {x y : ℝ} (h : x < y) :
    deriv (airyGreenKernel ε γ y_c x) y =
      (1 / (ε * γ)) *
        (airyCi (γ * ((x : ℂ) - y_c)) * (γ * deriv TauCeti.airyAi (γ * ((y : ℂ) - y_c)))) := by
  rw [(eventuallyEq_airyGreenKernel_right ε γ y_c h).deriv_eq]
  have hd : HasDerivAt
      (fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((t : ℂ) - y_c))))
      ((1 / (ε * γ)) *
        (airyCi (γ * ((x : ℂ) - y_c)) * (γ * deriv TauCeti.airyAi (γ * ((y : ℂ) - y_c))))) y :=
    ((hasDerivAt_comp_ofReal (TauCeti.differentiable_airyAi _)).const_mul _).const_mul _
  exact hd.deriv

/-- Off-diagonal homogeneous Airy ODE for `airyGreenKernel`: for $y \ne x$ and
$\varepsilon \gamma^3 = U'_c$, $\varepsilon \partial_y^2 G(x, y) - U'_c (y - y_c) G(x, y) = 0$. -/
theorem airyGreenKernel_ode_of_ne (ε γ y_c U'c : ℂ) (hγ : ε * γ ^ 3 = U'c)
    {x y : ℝ} (hxy : y ≠ x) :
    ε * deriv (deriv (airyGreenKernel ε γ y_c x)) y -
        U'c * ((y : ℂ) - y_c) * airyGreenKernel ε γ y_c x y = 0 := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hderiv_eq : deriv (airyGreenKernel ε γ y_c x) =ᶠ[𝓝 y]
        fun t : ℝ ↦
          (1 / (ε * γ)) *
            (γ * deriv airyCi (γ * ((t : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact deriv_airyGreenKernel_of_lt ε γ y_c ht
    have hdiffCi' : Differentiable ℂ (deriv airyCi) :=
      ((contDiff_infty_iff_deriv.mp contDiff_airyCi).2).differentiable (by simp)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦
          (1 / (ε * γ)) *
            (γ * deriv airyCi (γ * ((t : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
        ((1 / (ε * γ)) *
          (γ * (γ * deriv (deriv airyCi) (γ * ((y : ℂ) - y_c))) *
            TauCeti.airyAi (γ * ((x : ℂ) - y_c)))) y :=
      (((hasDerivAt_comp_ofReal (hdiffCi' _)).const_mul γ).mul_const _).const_mul _
    rw [hderiv_eq.deriv_eq, hd2.deriv, deriv_deriv_airyCi,
      airyGreenKernel_apply, ite_eq_left_iff.mpr (fun hnt ↦ (hnt hlt.le).elim), ← hγ]
    ring
  · have hderiv_eq : deriv (airyGreenKernel ε γ y_c x) =ᶠ[𝓝 y]
        fun t : ℝ ↦
          (1 / (ε * γ)) *
            (airyCi (γ * ((x : ℂ) - y_c)) * (γ * deriv TauCeti.airyAi (γ * ((t : ℂ) - y_c)))) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact deriv_airyGreenKernel_of_gt ε γ y_c ht
    have hd2 : HasDerivAt
        (fun t : ℝ ↦
          (1 / (ε * γ)) *
            (airyCi (γ * ((x : ℂ) - y_c)) * (γ * deriv TauCeti.airyAi (γ * ((t : ℂ) - y_c)))))
        ((1 / (ε * γ)) *
          (airyCi (γ * ((x : ℂ) - y_c)) *
            (γ * (γ * deriv (deriv TauCeti.airyAi) (γ * ((y : ℂ) - y_c)))))) y :=
      (((hasDerivAt_comp_ofReal (differentiable_deriv_airyAi_local _)).const_mul γ).const_mul
        _).const_mul _
    rw [hderiv_eq.deriv_eq, hd2.deriv, TauCeti.deriv_deriv_airyAi,
      airyGreenKernel_apply, ite_eq_right_iff.mpr (fun hle ↦ (not_le_of_gt hgt hle).elim), ← hγ]
    ring

/-- Left one-sided derivative of `airyGreenKernel ε γ y_c x` at the diagonal $y = x$. -/
theorem hasDerivWithinAt_airyGreenKernel_Iic {ε γ : ℂ} (hγ : γ ≠ 0) (y_c : ℂ) (x : ℝ) :
    HasDerivWithinAt (airyGreenKernel ε γ y_c x)
      ((1 / ε) * (deriv airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      (Set.Iic x) x := by
  have hd : HasDerivAt
      (fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((t : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      ((1 / (ε * γ)) *
        (γ * deriv airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c)))) x :=
    ((hasDerivAt_comp_ofReal (differentiable_airyCi _)).mul_const _).const_mul _
  have hd' : HasDerivWithinAt
      (fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((t : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      ((1 / ε) * (deriv airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      (Set.Iic x) x := by
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have hcoeff : (1 / (ε * γ)) * γ = 1 / ε := by
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hγ, mul_one, one_div]
    calc
      (1 / (ε * γ)) *
          (γ * deriv airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c)))
        = ((1 / (ε * γ)) * γ) *
            (deriv airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by ring
      _ = (1 / ε) *
            (deriv airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by
          rw [hcoeff]
  refine hd'.congr (fun t ht ↦ ?_) (by simp [airyGreenKernel_apply])
  have hle : t ≤ x := ht
  rw [airyGreenKernel_apply, ite_eq_left_iff.mpr (fun hnt ↦ (hnt hle).elim)]

/-- Right one-sided derivative of `airyGreenKernel ε γ y_c x` at the diagonal $y = x$. -/
theorem hasDerivWithinAt_airyGreenKernel_Ici {ε γ : ℂ} (hγ : γ ≠ 0) (y_c : ℂ) (x : ℝ) :
    HasDerivWithinAt (airyGreenKernel ε γ y_c x)
      ((1 / ε) * (airyCi (γ * ((x : ℂ) - y_c)) * deriv TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      (Set.Ici x) x := by
  have hd : HasDerivAt
      (fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((t : ℂ) - y_c))))
      ((1 / (ε * γ)) *
        (airyCi (γ * ((x : ℂ) - y_c)) * (γ * deriv TauCeti.airyAi (γ * ((x : ℂ) - y_c))))) x :=
    ((hasDerivAt_comp_ofReal (TauCeti.differentiable_airyAi _)).const_mul _).const_mul _
  have hd' : HasDerivWithinAt
      (fun t : ℝ ↦
        (1 / (ε * γ)) * (airyCi (γ * ((x : ℂ) - y_c)) * TauCeti.airyAi (γ * ((t : ℂ) - y_c))))
      ((1 / ε) * (airyCi (γ * ((x : ℂ) - y_c)) * deriv TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
      (Set.Ici x) x := by
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have hcoeff : (1 / (ε * γ)) * γ = 1 / ε := by
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hγ, mul_one, one_div]
    calc
      (1 / (ε * γ)) *
          (airyCi (γ * ((x : ℂ) - y_c)) * (γ * deriv TauCeti.airyAi (γ * ((x : ℂ) - y_c))))
        = ((1 / (ε * γ)) * γ) *
            (airyCi (γ * ((x : ℂ) - y_c)) * deriv TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by ring
      _ = (1 / ε) *
            (airyCi (γ * ((x : ℂ) - y_c)) * deriv TauCeti.airyAi (γ * ((x : ℂ) - y_c))) := by
          rw [hcoeff]
  refine hd'.congr (fun t ht ↦ ?_) (by simp [airyGreenKernel_apply])
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [airyGreenKernel_apply]
  · simp [airyGreenKernel_apply, not_le.mpr hlt]

/-- Jump in the first derivative of `airyGreenKernel ε γ y_c x` across the diagonal $y = x$:
$\partial_y G(x, x^+) - \partial_y G(x, x^-) = -1/\varepsilon$ (equivalently
$\partial_y G(x, x^-) - \partial_y G(x, x^+) = 1/\varepsilon$), corresponding to
$(-\varepsilon \partial_y^2 + U'_c (y - y_c)) G(x, y) = \delta(y - x)$. -/
theorem airyGreenKernel_deriv_jump {ε γ : ℂ} (hγ : γ ≠ 0) (y_c : ℂ) (x : ℝ) :
    derivWithin (airyGreenKernel ε γ y_c x) (Set.Ici x) x -
        derivWithin (airyGreenKernel ε γ y_c x) (Set.Iic x) x =
      -(1 / ε) := by
  rw [(hasDerivWithinAt_airyGreenKernel_Ici hγ y_c x).derivWithin (uniqueDiffWithinAt_Ici x),
    (hasDerivWithinAt_airyGreenKernel_Iic hγ y_c x).derivWithin (uniqueDiffWithinAt_Iic x)]
  have hW := wronskian_airyAi_airyCi (γ * ((x : ℂ) - y_c))
  linear_combination -(1 / ε) * hW

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vanishing of `airyCi` at the origin (showing `airyCi` is a genuinely nontrivial complex
solution of the Airy ODE). -/
theorem airyCi_zero_ne_zero : airyCi 0 ≠ 0 := by
  intro h
  have hre : (airyCi 0).re = Real.pi * Real.airyBi 0 := by
    rw [airyCi_apply, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp,
      TauCeti.airyAi_ofReal, TauCeti.airyBi_ofReal]
    simp [Complex.mul_re, Complex.add_re]
  rw [h, Complex.zero_re] at hre
  have hpos : 0 < Real.pi * Real.airyBi 0 := mul_pos Real.pi_pos (Real.airyBi_pos le_rfl)
  linarith

/-- Totalized value of `tietjens` at `z = 0` (division by zero yields `0`). -/
theorem tietjens_zero : tietjens 0 = 0 := by
  simp [tietjens_apply]

/-- Sharpness witness for `airyGreenKernel`: the diagonal derivative jump is nonzero at
$\varepsilon = \gamma = 1$, $y_c = 0$, $x = 0$. -/
theorem airyGreenKernel_deriv_jump_ne_zero :
    derivWithin (airyGreenKernel 1 1 0 0) (Set.Ici 0) 0 -
        derivWithin (airyGreenKernel 1 1 0 0) (Set.Iic 0) 0 ≠ 0 := by
  rw [airyGreenKernel_deriv_jump one_ne_zero]
  norm_num

end ComplexAiry
