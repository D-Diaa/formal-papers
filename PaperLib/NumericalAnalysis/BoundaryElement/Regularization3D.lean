/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Gaussian Regularization of 3D Boundary Integral Kernels

Third-order and fifth-order Gaussian-regularized shape factors, their remainder kernels, the
regularized 3D Laplace Green's function and its exact Fréchet derivative, Gaussian tail decay and
integrability, exact radial moment identities, and planar 2D radial integration for homogeneous
integrands. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.BoundaryElement.shapeFactor3`, `PaperLib.BoundaryElement.shapeFactor5`: third- and
  fifth-order Gaussian regularization shape factors $s_3(r)$ and $s_5(r)$.
* `PaperLib.BoundaryElement.regErrorKernel3`, `PaperLib.BoundaryElement.regErrorKernel5`:
  remainder functions $s_3(r) - 1$ and $s_5(r) - 1$.
* `PaperLib.BoundaryElement.regGreenKernel3D`: regularized 3D Laplace Green's function
  $G_\delta(x) = -(4\pi \|x\|)^{-1}\mathrm{erf}(\|x\| / \delta)$.

## Main results

* `PaperLib.BoundaryElement.regErrorKernel3_eq`,
  `PaperLib.BoundaryElement.regErrorKernel3_eq_erfc_deriv`,
  `PaperLib.BoundaryElement.regErrorKernel5_eq`,
  `PaperLib.BoundaryElement.regErrorKernel5_eq_regErrorKernel3_add`: `TauCeti.Real.erfc` and
  derivative representations of the remainder kernels.
* `PaperLib.BoundaryElement.hasDerivAt_shapeFactor3`,
  `PaperLib.BoundaryElement.hasDerivAt_shapeFactor5`,
  `PaperLib.BoundaryElement.hasDerivAt_regErrorKernel3`,
  `PaperLib.BoundaryElement.hasDerivAt_regErrorKernel5`,
  `PaperLib.BoundaryElement.continuous_shapeFactor3`,
  `PaperLib.BoundaryElement.continuous_shapeFactor5`,
  `PaperLib.BoundaryElement.continuous_regErrorKernel3`,
  `PaperLib.BoundaryElement.continuous_regErrorKernel5`,
  `PaperLib.BoundaryElement.tendsto_shapeFactor3_atTop`,
  `PaperLib.BoundaryElement.tendsto_shapeFactor5_atTop`,
  `PaperLib.BoundaryElement.tendsto_regErrorKernel3_atTop`,
  `PaperLib.BoundaryElement.tendsto_regErrorKernel5_atTop`: derivatives, continuity, and far-field
  limits.
* `PaperLib.BoundaryElement.shapeFactor3_nonneg`, `PaperLib.BoundaryElement.shapeFactor5_nonneg`,
  `PaperLib.BoundaryElement.abs_shapeFactor3_le_cube`,
  `PaperLib.BoundaryElement.abs_shapeFactor3_le_abs_cube`,
  `PaperLib.BoundaryElement.abs_shapeFactor5_le_cube`,
  `PaperLib.BoundaryElement.shapeFactor3_isBigO_cube`,
  `PaperLib.BoundaryElement.shapeFactor5_isBigO_cube`: nonnegativity on $[0, \infty)$ and
  third-order vanishing $O(r^3)$ as $r \to 0$.
* `PaperLib.BoundaryElement.hasDerivAt_radial_regGreen`,
  `PaperLib.BoundaryElement.hasDerivAt_radial_regGreen_sub_green`,
  `PaperLib.BoundaryElement.hasFDerivAt_regGreenKernel3D`,
  `PaperLib.BoundaryElement.fderiv_regGreenKernel3D_sub_right_apply`: radial derivatives and exact
  Fréchet derivatives of `regGreenKernel3D` away from the origin.
* `PaperLib.BoundaryElement.erfc_le_exp_neg_sq`,
  `PaperLib.BoundaryElement.abs_regErrorKernel3_le`,
  `PaperLib.BoundaryElement.abs_regErrorKernel5_le`,
  `PaperLib.BoundaryElement.integrableOn_pow_mul_abs_regErrorKernel3`,
  `PaperLib.BoundaryElement.integrableOn_pow_mul_regErrorKernel3`,
  `PaperLib.BoundaryElement.integrableOn_pow_mul_abs_regErrorKernel5`,
  `PaperLib.BoundaryElement.integrableOn_pow_mul_regErrorKernel5`: Gaussian tail decay bounds and
  radial integrability on $(0, \infty)$.
* `PaperLib.BoundaryElement.integral_Ioi_pow_five_mul_exp_neg_sq`,
  `PaperLib.BoundaryElement.integral_Ioi_sq_mul_regErrorKernel5`,
  `PaperLib.BoundaryElement.integral_Ioi_sq_mul_regErrorKernel3`,
  `PaperLib.BoundaryElement.integral_Ioi_pow_four_mul_regErrorKernel5`: exact radial moment
  identities and second-moment cancellation for `regErrorKernel5`.
* `PaperLib.BoundaryElement.integrable_norm_pow_mul_regErrorKernel3`,
  `PaperLib.BoundaryElement.integrable_norm_pow_mul_regErrorKernel5`,
  `PaperLib.BoundaryElement.integral_regErrorKernel5_div_cube_mul_homog4`: planar $\mathbb{R}^2$
  radial integrability and exact vanishing against degree-4 positively homogeneous functions.

## Implementation notes

At `x = 0`, `PaperLib.BoundaryElement.regGreenKernel3D δ 0 = 0` under Mathlib's totalized division
convention `0⁻¹ = 0` (see `PaperLib.BoundaryElement.regGreenKernel3D_zero`), whereas the smooth
Gaussian-regularized limit as `x → 0` for `δ > 0` is `-(2 π^(3/2) δ)⁻¹`.

## References

* J. T. Beale, *A grid-based boundary integral method for elliptic problems in three dimensions*,
  SIAM J. Numer. Anal. **42** (2004), 599–620, DOI `10.1137/s0036142903420959`.
* O. Steinbach, *Numerical Approximation Methods for Elliptic Boundary Value Problems*, Springer,
  New York, 2007, DOI `10.1007/978-0-387-68805-3`.
* R. Kress, *Linear Integral Equations*, 2nd ed., Applied Mathematical Sciences **82**, Springer,
  New York, 1999, DOI `10.1007/978-1-4612-0559-3`.

## Tags

boundary element method, Gaussian regularization, Green's function, error function, moment
cancellation
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace PaperLib.BoundaryElement

/-! ### Section 1: Shape Factors and Remainder Kernels -/

section ShapeFactors

/-- Third-order Gaussian regularization shape factor
`s₃(r) = erf(r) - (2 / √π) r exp(-r²)`. -/
@[expose] def shapeFactor3 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2)

/-- Fifth-order Gaussian regularization shape factor
`s₅(r) = erf(r) - (2 / √π) (r - 2 r³ / 3) exp(-r²)`. -/
@[expose] def shapeFactor5 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * (r - 2 * r ^ 3 / 3) * Real.exp (-r ^ 2)

/-- Third-order regularization remainder kernel `s₃(r) - 1`. -/
@[expose] def regErrorKernel3 (r : ℝ) : ℝ := shapeFactor3 r - 1

/-- Fifth-order regularization remainder kernel `s₅(r) - 1`. -/
@[expose] def regErrorKernel5 (r : ℝ) : ℝ := shapeFactor5 r - 1

/-- Definitional expansion of `PaperLib.BoundaryElement.shapeFactor3`. -/
theorem shapeFactor3_def (r : ℝ) :
    shapeFactor3 r = TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2) := rfl

/-- Definitional expansion of `PaperLib.BoundaryElement.shapeFactor5`. -/
theorem shapeFactor5_def (r : ℝ) :
    shapeFactor5 r =
      TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * (r - 2 * r ^ 3 / 3) * Real.exp (-r ^ 2) := rfl

/-- Definitional expansion of `PaperLib.BoundaryElement.regErrorKernel3`. -/
theorem regErrorKernel3_def (r : ℝ) : regErrorKernel3 r = shapeFactor3 r - 1 := rfl

/-- Definitional expansion of `PaperLib.BoundaryElement.regErrorKernel5`. -/
theorem regErrorKernel5_def (r : ℝ) : regErrorKernel5 r = shapeFactor5 r - 1 := rfl

/-- Expression of `regErrorKernel3` in terms of `TauCeti.Real.erfc`. -/
theorem regErrorKernel3_eq (r : ℝ) :
    regErrorKernel3 r = -TauCeti.Real.erfc r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2) := by
  rw [regErrorKernel3_def, shapeFactor3_def, TauCeti.Real.erfc_def]
  ring

/-- Expression of `regErrorKernel3` via `erfc` and its derivative:
`s₃(r) - 1 = -erfc(r) + r · erfc'(r)`. -/
theorem regErrorKernel3_eq_erfc_deriv (r : ℝ) :
    regErrorKernel3 r = -TauCeti.Real.erfc r + r * deriv TauCeti.Real.erfc r := by
  rw [regErrorKernel3_eq, TauCeti.Real.deriv_erfc]
  ring

/-- Expression of `regErrorKernel5` in terms of `TauCeti.Real.erfc`. -/
theorem regErrorKernel5_eq (r : ℝ) :
    regErrorKernel5 r =
      -TauCeti.Real.erfc r - (2 / Real.sqrt Real.pi) * (r - 2 * r ^ 3 / 3) * Real.exp (-r ^ 2) := by
  rw [regErrorKernel5_def, shapeFactor5_def, TauCeti.Real.erfc_def]
  ring

/-- Decomposition of `regErrorKernel5` as `regErrorKernel3` plus its higher-order Gaussian term. -/
theorem regErrorKernel5_eq_regErrorKernel3_add (r : ℝ) :
    regErrorKernel5 r =
      regErrorKernel3 r + (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2) := by
  rw [regErrorKernel5_eq, regErrorKernel3_eq]
  ring

/-- `shapeFactor3` vanishes at `0`. -/
@[simp, grind =]
theorem shapeFactor3_zero : shapeFactor3 0 = 0 := by
  simp only [shapeFactor3_def, TauCeti.Real.erf_zero, mul_zero, zero_mul, sub_zero]

/-- `shapeFactor5` vanishes at `0`. -/
@[simp, grind =]
theorem shapeFactor5_zero : shapeFactor5 0 = 0 := by
  simp only [shapeFactor5_def, TauCeti.Real.erf_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, sub_self, zero_mul]

/-- `regErrorKernel3` takes the value `-1` at `0`. -/
@[simp, grind =]
theorem regErrorKernel3_zero : regErrorKernel3 0 = -1 := by
  simp only [regErrorKernel3_def, shapeFactor3_zero, zero_sub]

/-- `regErrorKernel5` takes the value `-1` at `0`. -/
@[simp, grind =]
theorem regErrorKernel5_zero : regErrorKernel5 0 = -1 := by
  simp only [regErrorKernel5_def, shapeFactor5_zero, zero_sub]

/-- `shapeFactor3` is an odd function. -/
@[simp, grind =]
theorem shapeFactor3_neg (r : ℝ) : shapeFactor3 (-r) = -shapeFactor3 r := by
  rw [shapeFactor3_def, shapeFactor3_def, TauCeti.Real.erf_neg, neg_sq]
  ring

/-- `shapeFactor5` is an odd function. -/
@[simp, grind =]
theorem shapeFactor5_neg (r : ℝ) : shapeFactor5 (-r) = -shapeFactor5 r := by
  rw [shapeFactor5_def, shapeFactor5_def, TauCeti.Real.erf_neg, neg_sq]
  ring

end ShapeFactors

/-! ### Section 2: Derivatives, Continuity, Limits, and Small-`r` Vanishing Order -/

section CalculusAndAsymptotics

/-- Derivative of `shapeFactor3`: `s₃'(r) = (4 / √π) r² exp(-r²)`. -/
theorem hasDerivAt_shapeFactor3 (r : ℝ) :
    HasDerivAt shapeFactor3 ((4 / Real.sqrt Real.pi) * r ^ 2 * Real.exp (-r ^ 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * t * Real.exp (-t ^ 2))
      ((2 / Real.sqrt Real.pi) * 1 * Real.exp (-r ^ 2) +
        (2 / Real.sqrt Real.pi) * r * (Real.exp (-r ^ 2) * (-(2 * r ^ 1)))) r :=
    ((hasDerivAt_id r).const_mul (2 / Real.sqrt Real.pi)).mul ((hasDerivAt_pow 2 r).neg.exp)
  rw [funext shapeFactor3_def]
  refine ((TauCeti.Real.hasDerivAt_erf r).sub h1).congr_deriv ?_
  ring

/-- Derivative of `shapeFactor5`:
`s₅'(r) = ((8 / √π) r² - (8 / (3 √π)) r⁴) exp(-r²)`. -/
theorem hasDerivAt_shapeFactor5 (r : ℝ) :
    HasDerivAt shapeFactor5
      (((8 / Real.sqrt Real.pi) * r ^ 2 - (8 / (3 * Real.sqrt Real.pi)) * r ^ 4) *
        Real.exp (-r ^ 2)) r := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * (t - 2 * t ^ 3 / 3))
      ((2 / Real.sqrt Real.pi) * (1 - 2 * (3 * r ^ 2) / 3)) r := by
    refine (((hasDerivAt_id r).sub (((hasDerivAt_pow 3 r).const_mul 2).div_const 3)).const_mul
      (2 / Real.sqrt Real.pi)).congr_deriv ?_
    ring
  have hprod := hpoly.mul ((hasDerivAt_pow 2 r).neg.exp)
  rw [funext shapeFactor5_def]
  refine ((TauCeti.Real.hasDerivAt_erf r).sub hprod).congr_deriv ?_
  dsimp only [Pi.neg_apply]
  ring

/-- Derivative of `regErrorKernel3`: `(s₃ - 1)'(r) = (4 / √π) r² exp(-r²)`. -/
theorem hasDerivAt_regErrorKernel3 (r : ℝ) :
    HasDerivAt regErrorKernel3 ((4 / Real.sqrt Real.pi) * r ^ 2 * Real.exp (-r ^ 2)) r := by
  rw [funext regErrorKernel3_def]
  exact (hasDerivAt_shapeFactor3 r).sub_const 1

/-- Derivative of `regErrorKernel5`:
`(s₅ - 1)'(r) = ((8 / √π) r² - (8 / (3 √π)) r⁴) exp(-r²)`. -/
theorem hasDerivAt_regErrorKernel5 (r : ℝ) :
    HasDerivAt regErrorKernel5
      (((8 / Real.sqrt Real.pi) * r ^ 2 - (8 / (3 * Real.sqrt Real.pi)) * r ^ 4) *
        Real.exp (-r ^ 2)) r := by
  rw [funext regErrorKernel5_def]
  exact (hasDerivAt_shapeFactor5 r).sub_const 1

/-- Continuity of `shapeFactor3`. -/
@[fun_prop]
theorem continuous_shapeFactor3 : Continuous shapeFactor3 :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_shapeFactor3 r).continuousAt

/-- Continuity of `shapeFactor5`. -/
@[fun_prop]
theorem continuous_shapeFactor5 : Continuous shapeFactor5 :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_shapeFactor5 r).continuousAt

/-- Continuity of `regErrorKernel3`. -/
@[fun_prop]
theorem continuous_regErrorKernel3 : Continuous regErrorKernel3 :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_regErrorKernel3 r).continuousAt

/-- Continuity of `regErrorKernel5`. -/
@[fun_prop]
theorem continuous_regErrorKernel5 : Continuous regErrorKernel5 :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_regErrorKernel5 r).continuousAt

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u ^ ((k : ℝ) / 2) * Real.exp (-1 * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) 1 one_pos
  have h2 : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  simp only [Function.comp_apply, neg_one_mul]
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
  have hpow : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
  rw [hpow, Real.rpow_natCast]

/-- `shapeFactor3 r → 1` as `r → +∞`. -/
theorem tendsto_shapeFactor3_atTop : Tendsto shapeFactor3 atTop (𝓝 1) := by
  have htail : Tendsto (fun r : ℝ ↦ (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul (2 / Real.sqrt Real.pi)
    rw [mul_zero] at h
    exact h.congr fun r ↦ by rw [pow_one, mul_assoc]
  have h := TauCeti.Real.tendsto_erf_atTop.sub htail
  rw [sub_zero] at h
  exact h.congr fun r ↦ (shapeFactor3_def r).symm

/-- `shapeFactor5 r → 1` as `r → +∞`. -/
theorem tendsto_shapeFactor5_atTop : Tendsto shapeFactor5 atTop (𝓝 1) := by
  have h1 := (tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul (2 / Real.sqrt Real.pi)
  have h3 := (tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul (4 / (3 * Real.sqrt Real.pi))
  have htail : Tendsto (fun r : ℝ ↦
      (2 / Real.sqrt Real.pi) * (r - 2 * r ^ 3 / 3) * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
    have hsub := h1.sub h3
    rw [mul_zero, mul_zero, sub_self] at hsub
    exact hsub.congr fun r ↦ by ring
  have h := TauCeti.Real.tendsto_erf_atTop.sub htail
  rw [sub_zero] at h
  exact h.congr fun r ↦ (shapeFactor5_def r).symm

/-- `regErrorKernel3 r → 0` as `r → +∞`. -/
theorem tendsto_regErrorKernel3_atTop : Tendsto regErrorKernel3 atTop (𝓝 0) := by
  have h := tendsto_shapeFactor3_atTop.sub_const 1
  rw [sub_self] at h
  exact h.congr fun r ↦ (regErrorKernel3_def r).symm

/-- `regErrorKernel5 r → 0` as `r → +∞`. -/
theorem tendsto_regErrorKernel5_atTop : Tendsto regErrorKernel5 atTop (𝓝 0) := by
  have h := tendsto_shapeFactor5_atTop.sub_const 1
  rw [sub_self] at h
  exact h.congr fun r ↦ (regErrorKernel5_def r).symm

/-- Nonnegativity of `shapeFactor3` on `[0, ∞)`. -/
theorem shapeFactor3_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ shapeFactor3 r := by
  have hmono : Monotone shapeFactor3 :=
    monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_shapeFactor3 t).differentiableAt) fun t ↦ by
      rw [(hasDerivAt_shapeFactor3 t).deriv]; positivity
  have h := hmono hr
  rwa [shapeFactor3_zero] at h

/-- Nonnegativity of `shapeFactor5` on `[0, ∞)` (since `s₅(r) = s₃(r) + (4/(3√π)) r³ e^{-r²}`). -/
theorem shapeFactor5_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ shapeFactor5 r := by
  have h3 := shapeFactor3_nonneg hr
  have heq : shapeFactor5 r =
      shapeFactor3 r + (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2) := by
    rw [shapeFactor5_def, shapeFactor3_def]; ring
  rw [heq]
  positivity

/-- Quantitative cubic upper bound on `shapeFactor3` for `r ≥ 0`:
`|s₃(r)| ≤ (4 / (3 √π)) r³`. -/
theorem abs_shapeFactor3_le_cube {r : ℝ} (hr : 0 ≤ r) :
    |shapeFactor3 r| ≤ (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 := by
  have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt shapeFactor3 ((4 / Real.sqrt Real.pi) * t ^ 2 * Real.exp (-t ^ 2)) t :=
    fun t _ ↦ hasDerivAt_shapeFactor3 t
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (4 / Real.sqrt Real.pi) * t ^ 2 * Real.exp (-t ^ 2)) volume 0 r :=
    Continuous.intervalIntegrable (by fun_prop) 0 r
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (4 / Real.sqrt Real.pi) * t ^ 2) volume 0 r :=
    Continuous.intervalIntegrable (by fun_prop) 0 r
  have hftc : shapeFactor3 r =
      ∫ t in (0 : ℝ)..r, (4 / Real.sqrt Real.pi) * t ^ 2 * Real.exp (-t ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
    rw [shapeFactor3_zero, sub_zero] at h
    exact h.symm
  have hle : shapeFactor3 r ≤ ∫ t in (0 : ℝ)..r, (4 / Real.sqrt Real.pi) * t ^ 2 := by
    rw [hftc]
    refine intervalIntegral.integral_mono_on hr hint hint2 fun t _ ↦ ?_
    have hexp : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hc : 0 ≤ (4 / Real.sqrt Real.pi) * t ^ 2 := by positivity
    nlinarith
  have heval : ∫ t in (0 : ℝ)..r, (4 / Real.sqrt Real.pi) * t ^ 2 =
      (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [abs_of_nonneg (shapeFactor3_nonneg hr)]
  exact hle.trans_eq heval

/-- Quantitative cubic upper bound on `shapeFactor3` for all `r : ℝ`:
`|s₃(r)| ≤ (4 / (3 √π)) |r|³`. -/
theorem abs_shapeFactor3_le_abs_cube (r : ℝ) :
    |shapeFactor3 r| ≤ (4 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]; exact abs_shapeFactor3_le_cube hr
  · have h := abs_shapeFactor3_le_cube (neg_nonneg.mpr hr)
    rwa [shapeFactor3_neg, abs_neg, ← abs_of_nonpos hr] at h

/-- Quantitative cubic upper bound on `shapeFactor5` for all `r : ℝ`:
`|s₅(r)| ≤ (8 / (3 √π)) |r|³`. (Note that `s₅(r) = (8 / (3 √π)) r³ + O(r⁵)` as `r → 0`.) -/
theorem abs_shapeFactor5_le_cube (r : ℝ) :
    |shapeFactor5 r| ≤ (8 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 := by
  have heq : shapeFactor5 r =
      shapeFactor3 r + (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2) := by
    rw [shapeFactor5_def, shapeFactor3_def]; ring
  rw [heq]
  have h1 := abs_shapeFactor3_le_abs_cube r
  have hexp : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have h2 : |(4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)| ≤
      (4 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / (3 * Real.sqrt Real.pi)),
      abs_pow, abs_of_pos (Real.exp_pos _)]
    have hc : 0 ≤ (4 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 := by positivity
    nlinarith
  calc
    |shapeFactor3 r + (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)|
      ≤ |shapeFactor3 r| + |(4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)| :=
          abs_add_le _ _
    _ ≤ (4 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 + (4 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 := by
          linarith
    _ = (8 / (3 * Real.sqrt Real.pi)) * |r| ^ 3 := by ring

/-- `shapeFactor3` vanishes to third order at the origin: `s₃(r) = O(r³)` as `r → 0`. -/
theorem shapeFactor3_isBigO_cube : shapeFactor3 =O[𝓝 0] (fun r : ℝ ↦ r ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨4 / (3 * Real.sqrt Real.pi), Filter.Eventually.of_forall ?_⟩
  intro r
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact abs_shapeFactor3_le_abs_cube r

/-- `shapeFactor5` vanishes to third order at the origin: `s₅(r) = O(r³)` as `r → 0`. -/
theorem shapeFactor5_isBigO_cube : shapeFactor5 =O[𝓝 0] (fun r : ℝ ↦ r ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨8 / (3 * Real.sqrt Real.pi), Filter.Eventually.of_forall ?_⟩
  intro r
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact abs_shapeFactor5_le_cube r

end CalculusAndAsymptotics

/-! ### Section 3: Regularized 3D Green's Function and Exact Gradient -/

section RegularizedGreen3D

/-- Regularized 3D Laplace Green's function with Gaussian smoothing parameter `δ`:
`G_δ(x) = -(4 π ‖x‖)⁻¹ erf(‖x‖ / δ)`. -/
@[expose] def regGreenKernel3D (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(4 * Real.pi * ‖x‖)⁻¹ * TauCeti.Real.erf (‖x‖ / δ)

/-- Definitional expansion of `PaperLib.BoundaryElement.regGreenKernel3D`. -/
theorem regGreenKernel3D_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    regGreenKernel3D δ x = -(4 * Real.pi * ‖x‖)⁻¹ * TauCeti.Real.erf (‖x‖ / δ) := rfl

/-- At `x = 0`, `regGreenKernel3D δ 0 = 0` under Lean's totalized division convention. -/
@[simp, grind =]
theorem regGreenKernel3D_zero (δ : ℝ) : regGreenKernel3D δ 0 = 0 := by
  simp only [regGreenKernel3D_def, norm_zero, mul_zero, inv_zero, neg_zero, zero_div,
    TauCeti.Real.erf_zero, mul_zero]

private lemma hasDerivAt_radial_green {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(4 * Real.pi * t)⁻¹) ((4 * Real.pi * r ^ 2)⁻¹) r := by
  have h4πr : 4 * Real.pi * r ≠ 0 := mul_ne_zero (by positivity) hr
  refine (((hasDerivAt_id r).const_mul (4 * Real.pi)).inv h4πr).neg.congr_deriv ?_
  simp only [id_eq]
  field_simp [h4πr, Real.pi_ne_zero, hr]

/-- Exact radial derivative of the regularized 3D Green's function for `δ > 0` and `r > 0`. -/
theorem hasDerivAt_radial_regGreen {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ -(4 * Real.pi * t)⁻¹ * TauCeti.Real.erf (t / δ))
      ((4 * Real.pi * r ^ 2)⁻¹ * shapeFactor3 (r / δ)) r := by
  have h2 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (t / δ))
      ((2 / Real.sqrt Real.pi * Real.exp (-(r / δ) ^ 2)) * δ⁻¹) r := by
    have hcomp := (TauCeti.Real.hasDerivAt_erf (r / δ)).comp r ((hasDerivAt_id r).div_const δ)
    exact hcomp.congr_deriv (by rw [one_div])
  refine ((hasDerivAt_radial_green hr.ne').mul h2).congr_deriv ?_
  rw [shapeFactor3_def]
  field_simp [hδ.ne', hr.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring

/-- Exact radial derivative of the difference between the regularized and singular 3D Green's
functions for `δ > 0` and `r > 0`. -/
theorem hasDerivAt_radial_regGreen_sub_green {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ -(4 * Real.pi * t)⁻¹ * TauCeti.Real.erf (t / δ) - (-(4 * Real.pi * t)⁻¹))
      ((4 * Real.pi * r ^ 2)⁻¹ * regErrorKernel3 (r / δ)) r := by
  refine ((hasDerivAt_radial_regGreen hδ hr).sub (hasDerivAt_radial_green hr.ne')).congr_deriv ?_
  rw [regErrorKernel3_def]
  ring

private lemma hasFDerivAt_norm_euclid {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne'
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖z‖ ^ 2)) =
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖) :=
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
  rw [Function.comp_def, heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg x)]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnx]

/-- Exact Fréchet derivative of `regGreenKernel3D δ` away from the origin for `δ > 0`. -/
theorem hasFDerivAt_regGreenKernel3D {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (regGreenKernel3D δ)
      (((4 * Real.pi * ‖x‖ ^ 3)⁻¹ * shapeFactor3 (‖x‖ / δ)) • innerSL ℝ x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (hasDerivAt_radial_regGreen hδ hnx).comp_hasFDerivAt x (hasFDerivAt_norm_euclid hx)
  rw [funext (regGreenKernel3D_def δ)]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnx.ne', Real.pi_ne_zero]

/-- Pointwise directional derivative of `z ↦ regGreenKernel3D δ (x - z)` at `y ≠ x` in direction
`v` for `δ > 0`. -/
theorem fderiv_regGreenKernel3D_sub_right_apply {δ : ℝ} (hδ : 0 < δ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z ↦ regGreenKernel3D δ (x - z)) y v =
      (⟪v, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3)) * shapeFactor3 (‖x - y‖ / δ) := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ x - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) y := by
    simpa [sub_eq_add_neg] using (hasFDerivAt_id (𝕜 := ℝ) y).neg.const_add x
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ regGreenKernel3D δ (x - z))
      ((((4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ * shapeFactor3 (‖x - y‖ / δ)) • innerSL ℝ (x - y)).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) y :=
    (hasFDerivAt_regGreenKernel3D hδ (sub_ne_zero.mpr hxy)).comp y hsub
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, inner_neg_right]
  have hinner : -⟪x - y, v⟫_ℝ = ⟪v, y - x⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [hinner]
  ring

end RegularizedGreen3D

/-! ### Section 4: Gaussian Decay, Integrability, Exact Radial Moments, and 2D Polar Integrals -/

section DecayMomentsAndPolar

/-- Exponential upper bound for the complementary error function: `erfc(r) ≤ exp(-r²)` for `r ≥ 0`.
-/
theorem erfc_le_exp_neg_sq {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.Real.erfc r ≤ Real.exp (-r ^ 2) := by
  have hgauss_base : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa only [neg_one_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hrep : ∫ t in Set.Ioi r, Real.exp (-t ^ 2) =
      Real.sqrt Real.pi / 2 * TauCeti.Real.erfc r := by
    let F : ℝ → ℝ := fun t ↦ -(Real.sqrt Real.pi / 2) * TauCeti.Real.erfc t
    have hderiv : ∀ t ∈ Set.Ici r, HasDerivAt F (Real.exp (-t ^ 2)) t := fun t _ ↦ by
      refine ((TauCeti.Real.hasDerivAt_erfc t).const_mul (-(Real.sqrt Real.pi / 2))).congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    have htop : Tendsto F atTop (𝓝 0) := by
      have h := TauCeti.Real.tendsto_erfc_atTop.const_mul (-(Real.sqrt Real.pi / 2))
      rwa [mul_zero] at h
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hgauss_base.integrableOn htop]
    dsimp only [F]
    ring
  have hshift : ∫ t in Set.Ioi r, Real.exp (-t ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + r) ^ 2) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) r
    have hpre : (fun u : ℝ ↦ u + r) ⁻¹' Set.Ioi r = Set.Ioi (0 : ℝ) := by
      ext u; simp only [mem_preimage, mem_Ioi]; exact lt_add_iff_pos_left r
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight r)
      (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi r)]
  have hmono : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + r) ^ 2) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2) * Real.exp (-u ^ 2) := by
    refine setIntegral_mono_on (hgauss_base.comp_add_right r).integrableOn
      (hgauss_base.const_mul (Real.exp (-r ^ 2))).integrableOn measurableSet_Ioi fun u hu ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hu.out])
  have hgauss : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2) * Real.exp (-u ^ 2) =
      Real.exp (-r ^ 2) * (Real.sqrt Real.pi / 2) := by
    rw [integral_const_mul]
    congr 1
    simpa only [neg_one_mul, one_mul, div_one] using integral_gaussian_Ioi 1
  have hsqπ : 0 < Real.sqrt Real.pi / 2 := by positivity
  exact le_of_mul_le_mul_left (by linarith [hrep, hshift, hmono, hgauss]) hsqπ

/-- Pointwise Gaussian decay bound for `regErrorKernel3` on `[0, ∞)`. -/
theorem abs_regErrorKernel3_le {r : ℝ} (hr : 0 ≤ r) :
    |regErrorKernel3 r| ≤ (1 + (2 / Real.sqrt Real.pi) * r) * Real.exp (-r ^ 2) := by
  rw [regErrorKernel3_eq]
  calc
    |-TauCeti.Real.erfc r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2)|
      = |-(TauCeti.Real.erfc r + (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2))| := by
          congr 1; ring
    _ = TauCeti.Real.erfc r + (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2) := by
          rw [abs_neg, abs_of_nonneg (add_nonneg (TauCeti.Real.erfc_pos r).le (by positivity))]
    _ ≤ Real.exp (-r ^ 2) + (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2) := by
          linarith [erfc_le_exp_neg_sq hr]
    _ = (1 + (2 / Real.sqrt Real.pi) * r) * Real.exp (-r ^ 2) := by ring

/-- Pointwise Gaussian decay bound for `regErrorKernel5` on `[0, ∞)`. -/
theorem abs_regErrorKernel5_le {r : ℝ} (hr : 0 ≤ r) :
    |regErrorKernel5 r| ≤
      (1 + (2 / Real.sqrt Real.pi) * (r + 2 * r ^ 3 / 3)) * Real.exp (-r ^ 2) := by
  rw [regErrorKernel5_eq_regErrorKernel3_add]
  have h1 := abs_regErrorKernel3_le hr
  have h2 : |(4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)| =
      (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2) :=
    abs_of_nonneg (by positivity)
  calc
    |regErrorKernel3 r + (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)|
      ≤ |regErrorKernel3 r| + |(4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)| :=
          abs_add_le _ _
    _ ≤ (1 + (2 / Real.sqrt Real.pi) * r) * Real.exp (-r ^ 2) +
          (4 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2) := by linarith
    _ = (1 + (2 / Real.sqrt Real.pi) * (r + 2 * r ^ 3 / 3)) * Real.exp (-r ^ 2) := by ring

private lemma integrableOn_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, neg_one_mul]

/-- Integrability of `r ↦ r ^ k * |regErrorKernel3 r|` on `(0, ∞)` for every `k : ℕ`. -/
theorem integrableOn_pow_mul_abs_regErrorKernel3 (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * |regErrorKernel3 r|) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ ↦
      r ^ k * Real.exp (-r ^ 2) +
        (2 / Real.sqrt Real.pi) * (r ^ (k + 1) * Real.exp (-r ^ 2))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_sq k).add
      ((integrableOn_pow_mul_exp_neg_sq (k + 1)).const_mul (2 / Real.sqrt Real.pi))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le k) (abs_nonneg _))]
  have hmul := mul_le_mul_of_nonneg_left (abs_regErrorKernel3_le hr.le) (pow_nonneg hr.le k)
  refine hmul.trans_eq ?_
  rw [pow_succ]
  ring

/-- Integrability of `r ↦ r ^ k * regErrorKernel3 r` on `(0, ∞)` for every `k : ℕ`. -/
theorem integrableOn_pow_mul_regErrorKernel3 (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * regErrorKernel3 r) (Set.Ioi 0) := by
  refine (integrableOn_pow_mul_abs_regErrorKernel3 k).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.le k)]

/-- Integrability of `r ↦ r ^ k * |regErrorKernel5 r|` on `(0, ∞)` for every `k : ℕ`. -/
theorem integrableOn_pow_mul_abs_regErrorKernel5 (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * |regErrorKernel5 r|) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ ↦
      r ^ k * Real.exp (-r ^ 2) +
        (2 / Real.sqrt Real.pi) * (r ^ (k + 1) * Real.exp (-r ^ 2)) +
        (4 / (3 * Real.sqrt Real.pi)) * (r ^ (k + 3) * Real.exp (-r ^ 2))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_sq k).add
      ((integrableOn_pow_mul_exp_neg_sq (k + 1)).const_mul (2 / Real.sqrt Real.pi))).add
      ((integrableOn_pow_mul_exp_neg_sq (k + 3)).const_mul (4 / (3 * Real.sqrt Real.pi)))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le k) (abs_nonneg _))]
  have hmul := mul_le_mul_of_nonneg_left (abs_regErrorKernel5_le hr.le) (pow_nonneg hr.le k)
  refine hmul.trans_eq ?_
  rw [pow_add, pow_succ]
  ring

/-- Integrability of `r ↦ r ^ k * regErrorKernel5 r` on `(0, ∞)` for every `k : ℕ`. -/
theorem integrableOn_pow_mul_regErrorKernel5 (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * regErrorKernel5 r) (Set.Ioi 0) := by
  refine (integrableOn_pow_mul_abs_regErrorKernel5 k).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.le k)]

private lemma integral_Ioi_odd_pow_mul_exp_neg_sq_succ (k : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 3) * Real.exp (-r ^ 2) =
      ((k : ℝ) + 1) * ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-r ^ 2) := by
  let F : ℝ → ℝ := fun r ↦ -((1 / 2 : ℝ) * r ^ (2 * k + 2) * Real.exp (-r ^ 2))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F
      (r ^ (2 * k + 3) * Real.exp (-r ^ 2) -
        ((k : ℝ) + 1) * (r ^ (2 * k + 1) * Real.exp (-r ^ 2))) r := fun r _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (2 * k + 2))
        ((1 / 2 : ℝ) * (((2 * k + 2 : ℕ) : ℝ) * r ^ (2 * k + 1))) r :=
      (hasDerivAt_pow (2 * k + 2) r).const_mul (1 / 2 : ℝ)
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
        (Real.exp (-r ^ 2) * -(2 * r ^ 1)) r := ((hasDerivAt_pow 2 r).neg).exp
    refine (hp.mul he).neg.congr_deriv ?_
    push_cast
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop (2 * k + 2)).const_mul (-(1 / 2 : ℝ))
    rw [mul_zero] at h
    exact h.congr fun r ↦ by dsimp only [F]; ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_pow_mul_exp_neg_sq (2 * k + 3)).sub
      ((integrableOn_pow_mul_exp_neg_sq (2 * k + 1)).const_mul ((k : ℝ) + 1))) htop
  rw [integral_sub (integrableOn_pow_mul_exp_neg_sq (2 * k + 3))
    ((integrableOn_pow_mul_exp_neg_sq (2 * k + 1)).const_mul ((k : ℝ) + 1)),
    integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp only [F, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
    and_false, not_false_eq_true, zero_pow, mul_zero, zero_mul, neg_zero]
  rw [hF0, sub_zero] at hftc
  linarith

private lemma integral_Ioi_mul_exp_neg_sq :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) = 1 / 2 := by
  let F : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * Real.exp (-r ^ 2)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F (r * Real.exp (-r ^ 2)) r := fun r _ ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
        (Real.exp (-r ^ 2) * -(2 * r ^ 1)) r := ((hasDerivAt_pow 2 r).neg).exp
    refine (he.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop 0).const_mul (-(1 / 2 : ℝ))
    rw [mul_zero] at h
    exact h.congr fun r ↦ by dsimp only [F]; rw [pow_zero, one_mul]
  have hint1 : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2)) (Set.Ioi 0) := by
    simpa only [pow_one] using integrableOn_pow_mul_exp_neg_sq 1
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htop]
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
    mul_one, zero_sub, neg_neg]

/-- Exact fifth-power Gaussian moment on `(0, ∞)`: `∫ r in Ioi 0, r⁵ exp(-r²) = 1`. -/
theorem integral_Ioi_pow_five_mul_exp_neg_sq :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 5 * Real.exp (-r ^ 2) = 1 := by
  have h1 := integral_Ioi_odd_pow_mul_exp_neg_sq_succ 0
  have h2 := integral_Ioi_odd_pow_mul_exp_neg_sq_succ 1
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one, pow_one] at h1 h2
  rw [h2, h1, integral_Ioi_mul_exp_neg_sq]
  norm_num

private lemma tendsto_pow_mul_regErrorKernel3_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * regErrorKernel3 r) atTop (𝓝 0) := by
  have hdom : Tendsto (fun r : ℝ ↦
      r ^ k * Real.exp (-r ^ 2) +
        (2 / Real.sqrt Real.pi) * (r ^ (k + 1) * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop k).add
      ((tendsto_pow_mul_exp_neg_sq_atTop (k + 1)).const_mul (2 / Real.sqrt Real.pi))
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr k)]
  have hmul := mul_le_mul_of_nonneg_left (abs_regErrorKernel3_le hr) (pow_nonneg hr k)
  refine hmul.trans_eq ?_
  rw [pow_succ]
  ring

private lemma tendsto_pow_mul_regErrorKernel5_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * regErrorKernel5 r) atTop (𝓝 0) := by
  have hdom : Tendsto (fun r : ℝ ↦
      r ^ k * Real.exp (-r ^ 2) +
        (2 / Real.sqrt Real.pi) * (r ^ (k + 1) * Real.exp (-r ^ 2)) +
        (4 / (3 * Real.sqrt Real.pi)) * (r ^ (k + 3) * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_sq_atTop k).add
      ((tendsto_pow_mul_exp_neg_sq_atTop (k + 1)).const_mul (2 / Real.sqrt Real.pi))).add
      ((tendsto_pow_mul_exp_neg_sq_atTop (k + 3)).const_mul (4 / (3 * Real.sqrt Real.pi)))
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr k)]
  have hmul := mul_le_mul_of_nonneg_left (abs_regErrorKernel5_le hr) (pow_nonneg hr k)
  refine hmul.trans_eq ?_
  rw [pow_add, pow_succ]
  ring

/-- Exact second radial moment cancellation for the fifth-order remainder kernel:
`∫ r in Ioi 0, r² regErrorKernel5(r) = 0`. -/
theorem integral_Ioi_sq_mul_regErrorKernel5 :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * regErrorKernel5 r = 0 := by
  let F : ℝ → ℝ := fun r ↦ (r ^ 3 / 3) * regErrorKernel3 r
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F (r ^ 2 * regErrorKernel5 r) r := fun r _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (3 * r ^ 2 / 3) r :=
      (hasDerivAt_pow 3 r).div_const 3
    refine (hp.mul (hasDerivAt_regErrorKernel3 r)).congr_deriv ?_
    rw [regErrorKernel5_eq_regErrorKernel3_add]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_regErrorKernel3_atTop 3).const_mul (1 / 3 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun r ↦ by dsimp only [F]; ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_pow_mul_regErrorKernel5 2) htop]
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
    sub_zero]

/-- Exact second radial moment of the third-order remainder kernel:
`∫ r in Ioi 0, r² regErrorKernel3(r) = -4 / (3 √π)`. -/
theorem integral_Ioi_sq_mul_regErrorKernel3 :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * regErrorKernel3 r = -4 / (3 * Real.sqrt Real.pi) := by
  have hsplit : (fun r : ℝ ↦ r ^ 2 * regErrorKernel5 r) =
      fun r : ℝ ↦ r ^ 2 * regErrorKernel3 r +
        (4 / (3 * Real.sqrt Real.pi)) * (r ^ 5 * Real.exp (-r ^ 2)) := by
    funext r
    rw [regErrorKernel5_eq_regErrorKernel3_add]
    ring
  have h0 := integral_Ioi_sq_mul_regErrorKernel5
  rw [hsplit, integral_add (integrableOn_pow_mul_regErrorKernel3 2)
    ((integrableOn_pow_mul_exp_neg_sq 5).const_mul (4 / (3 * Real.sqrt Real.pi))),
    integral_const_mul, integral_Ioi_pow_five_mul_exp_neg_sq, mul_one] at h0
  have heq : -(4 / (3 * Real.sqrt Real.pi)) = -4 / (3 * Real.sqrt Real.pi) := by ring
  linarith

private lemma integral_Ioi_pow_seven_mul_exp_neg_sq :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 7 * Real.exp (-r ^ 2) = 3 := by
  have h := integral_Ioi_odd_pow_mul_exp_neg_sq_succ 2
  norm_num at h
  rw [h, integral_Ioi_pow_five_mul_exp_neg_sq]
  norm_num

private lemma integral_Ioi_pow_nine_mul_exp_neg_sq :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 9 * Real.exp (-r ^ 2) = 12 := by
  have h := integral_Ioi_odd_pow_mul_exp_neg_sq_succ 3
  norm_num at h
  rw [h, integral_Ioi_pow_seven_mul_exp_neg_sq]
  norm_num

/-- Exact fourth radial moment of the fifth-order remainder kernel:
`∫ r in Ioi 0, r⁴ regErrorKernel5(r) = 8 / (5 √π)`. -/
theorem integral_Ioi_pow_four_mul_regErrorKernel5 :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 4 * regErrorKernel5 r = 8 / (5 * Real.sqrt Real.pi) := by
  let F : ℝ → ℝ := fun r ↦ (r ^ 5 / 5) * regErrorKernel5 r
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F
      (r ^ 4 * regErrorKernel5 r +
        ((8 / (5 * Real.sqrt Real.pi)) * (r ^ 7 * Real.exp (-r ^ 2)) -
          (8 / (15 * Real.sqrt Real.pi)) * (r ^ 9 * Real.exp (-r ^ 2)))) r := fun r _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (5 * r ^ 4 / 5) r :=
      (hasDerivAt_pow 5 r).div_const 5
    refine (hp.mul (hasDerivAt_regErrorKernel5 r)).congr_deriv ?_
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_regErrorKernel5_atTop 5).const_mul (1 / 5 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun r ↦ by dsimp only [F]; ring
  have hint79 : IntegrableOn (fun r : ℝ ↦
      (8 / (5 * Real.sqrt Real.pi)) * (r ^ 7 * Real.exp (-r ^ 2)) -
        (8 / (15 * Real.sqrt Real.pi)) * (r ^ 9 * Real.exp (-r ^ 2))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_sq 7).const_mul (8 / (5 * Real.sqrt Real.pi))).sub
      ((integrableOn_pow_mul_exp_neg_sq 9).const_mul (8 / (15 * Real.sqrt Real.pi)))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_pow_mul_regErrorKernel5 4).add hint79) htop
  rw [integral_add (integrableOn_pow_mul_regErrorKernel5 4) hint79,
    integral_sub ((integrableOn_pow_mul_exp_neg_sq 7).const_mul (8 / (5 * Real.sqrt Real.pi)))
      ((integrableOn_pow_mul_exp_neg_sq 9).const_mul (8 / (15 * Real.sqrt Real.pi))),
    integral_const_mul, integral_const_mul, integral_Ioi_pow_seven_mul_exp_neg_sq,
    integral_Ioi_pow_nine_mul_exp_neg_sq] at hftc
  have hF0 : F 0 = 0 := by simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_mul]
  rw [hF0, sub_zero] at hftc
  have heq : (8 / (5 * Real.sqrt Real.pi)) * 3 - (8 / (15 * Real.sqrt Real.pi)) * 12 =
      -(8 / (5 * Real.sqrt Real.pi)) := by ring
  linarith

private def euclid2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, PiLp.add_apply]
  map_smul' c x := by
    apply Complex.ext <;>
      simp only [RingHom.id_apply, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, PiLp.smul_apply, smul_eq_mul] <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' x := by
    change ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖
    have hsq : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Real.norm_eq_abs, ← sq, sq_abs]
    nlinarith [norm_nonneg (⟨x 0, x 1⟩ : ℂ), norm_nonneg x]

private lemma norm_euclid2EquivComplex_symm (z : ℂ) :
    ‖euclid2EquivComplex.symm z‖ = ‖z‖ :=
  euclid2EquivComplex.symm.norm_map z

private lemma integrable_radial_euclid2 {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_int : IntegrableOn (fun r : ℝ ↦ r * g r) (Set.Ioi 0)) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ g ‖ζ‖) := by
  have hmp : MeasurePreserving euclid2EquivComplex.symm :=
    euclid2EquivComplex.symm.measurePreserving
  rw [← hmp.integrable_comp_emb
    euclid2EquivComplex.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have hcomp : ((fun ζ : EuclideanSpace ℝ (Fin 2) ↦ g ‖ζ‖) ∘ euclid2EquivComplex.symm) =
      fun z : ℂ ↦ g ‖z‖ := by
    funext z; simp only [Function.comp_apply, norm_euclid2EquivComplex_symm]
  rw [hcomp]
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [HasFiniteIntegral]
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ (‖g ‖z‖‖ₑ : ENNReal))]
  have hset : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • ‖g ‖Complex.polarCoord.symm p‖‖ₑ =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * g p.1) := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr, smul_eq_mul,
      Real.eNorm_eq_ofReal (hg_nonneg p.1 hr.le), ← ENNReal.ofReal_mul hr.le]
  rw [hset]
  have hprod : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * g p.1) =
      ∫⁻ p, ENNReal.ofReal (p.1 * g p.1)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]; rfl
  rw [hprod, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hfin1 : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * g r) < ⊤ := by
    have hlt := hg_int.2
    rw [HasFiniteIntegral] at hlt
    refine lt_of_le_of_lt ?_ hlt
    refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [Real.eNorm_eq_ofReal (mul_nonneg hr.le (hg_nonneg r hr.le))]
  exact ENNReal.mul_lt_top hfin1 measure_Ioo_lt_top

/-- Planar integrability on `ℝ²` of `ζ ↦ ‖ζ‖ ^ k * |regErrorKernel3 ‖ζ‖|` for every `k : ℕ`. -/
theorem integrable_norm_pow_mul_regErrorKernel3 (k : ℕ) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ‖ζ‖ ^ k * |regErrorKernel3 ‖ζ‖|) := by
  refine integrable_radial_euclid2 (g := fun r ↦ r ^ k * |regErrorKernel3 r|)
    (by fun_prop) (fun r hr ↦ mul_nonneg (pow_nonneg hr k) (abs_nonneg _)) ?_
  refine (integrableOn_pow_mul_abs_regErrorKernel3 (k + 1)).congr_fun (fun r _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [pow_succ']
  ring

/-- Planar integrability on `ℝ²` of `ζ ↦ ‖ζ‖ ^ k * |regErrorKernel5 ‖ζ‖|` for every `k : ℕ`. -/
theorem integrable_norm_pow_mul_regErrorKernel5 (k : ℕ) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ‖ζ‖ ^ k * |regErrorKernel5 ‖ζ‖|) := by
  refine integrable_radial_euclid2 (g := fun r ↦ r ^ k * |regErrorKernel5 r|)
    (by fun_prop) (fun r hr ↦ mul_nonneg (pow_nonneg hr k) (abs_nonneg _)) ?_
  refine (integrableOn_pow_mul_abs_regErrorKernel5 (k + 1)).congr_fun (fun r _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [pow_succ']
  ring

/-- Exact vanishing of the planar 2D integral of `(regErrorKernel5 ‖ζ‖ / ‖ζ‖³) * Q(ζ)` for any
degree-4 positively homogeneous function `Q : ℝ² → ℝ`. -/
theorem integral_regErrorKernel5_div_cube_mul_homog4
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hQh : ∀ (t : ℝ) (ζ : EuclideanSpace ℝ (Fin 2)), 0 ≤ t → Q (t • ζ) = t ^ 4 * Q ζ) :
    ∫ ζ : EuclideanSpace ℝ (Fin 2), (regErrorKernel5 ‖ζ‖ / ‖ζ‖ ^ 3) * Q ζ = 0 := by
  have hmp : MeasurePreserving euclid2EquivComplex.symm :=
    euclid2EquivComplex.symm.measurePreserving
  rw [← hmp.integral_comp
    euclid2EquivComplex.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  rw [← Complex.integral_comp_polarCoord_symm]
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    euclid2EquivComplex.symm (Real.cos θ + Real.sin θ * Complex.I)
  have hu_norm : ∀ θ, ‖u θ‖ = 1 := fun θ ↦ by
    change ‖euclid2EquivComplex.symm (Real.cos θ + Real.sin θ * Complex.I)‖ = 1
    rw [norm_euclid2EquivComplex_symm]
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.norm_cos_add_sin_mul_I θ
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • ((regErrorKernel5 ‖euclid2EquivComplex.symm (Complex.polarCoord.symm p)‖ /
          ‖euclid2EquivComplex.symm (Complex.polarCoord.symm p)‖ ^ 3) *
        Q (euclid2EquivComplex.symm (Complex.polarCoord.symm p))) =
      (p.1 ^ 2 * regErrorKernel5 p.1) * Q (u p.2) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hp_eq : euclid2EquivComplex.symm (Complex.polarCoord.symm p) = p.1 • u p.2 := by
      dsimp only [u]
      rw [Complex.polarCoord_symm_apply, ← Complex.real_smul, map_smul]
    rw [hp_eq, norm_smul, Real.norm_of_nonneg hr.le, hu_norm p.2, mul_one, hQh p.1 (u p.2) hr.le,
      smul_eq_mul]
    field_simp [hr.ne']
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have hprod : ∫ p in polarCoord.target, (p.1 ^ 2 * regErrorKernel5 p.1) * Q (u p.2) =
      ∫ p : ℝ × ℝ, (fun r : ℝ ↦ r ^ 2 * regErrorKernel5 r) p.1 * (fun θ : ℝ ↦ Q (u θ)) p.2
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]; rfl
  rw [hprod,
    MeasureTheory.integral_prod_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      (fun r : ℝ ↦ r ^ 2 * regErrorKernel5 r) (fun θ : ℝ ↦ Q (u θ)),
    integral_Ioi_sq_mul_regErrorKernel5, zero_mul]

end DecayMomentsAndPolar

end PaperLib.BoundaryElement
