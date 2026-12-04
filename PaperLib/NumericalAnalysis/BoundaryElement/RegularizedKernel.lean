/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Regularized Boundary Integral Kernels for Three-Dimensional Laplace and Stokes Flows

High-order radial error-function regularizations for three-dimensional Laplace and Stokes
boundary integral kernels on `EuclideanSpace ℝ (Fin 3)`:

1. **Radial smoothing factors**: the four Beale–Tlupova factors `erfQuot1`, `erfQuot2`, `erfQuot3`,
   and `erfQuot4` built from `TauCeti.Real.erf`, with oddness, exact derivatives, $C^\infty$
   regularity, far-field convergence to $1$, the radial derivative identity
   $s_1(r) - r s_1'(r) = s_3(r)$, and strict bounds `erfQuot2 1 < erfQuot3 1` and
   `erfQuot2 r < 1` for $0 \le r \le \sqrt{3/2}$.
2. **Smooth radial inverse-power profiles**: `regInvR1`, `regInvR3S2`, `regInvR3S3`, and
   `regInvR5` extending $s_k(r / \delta) / r^p$ across $r = 0$ via parametric integral
   representations on $[0, 1]$, establishing evenness in $r$, global $C^\infty$ smoothness in both
   $r \in \mathbb{R}$ and $y \in E$ (for $r = \|y - x\|$), punctured-origin limits at $r = 0$,
   $(d/dr)\,\mathrm{regInvR1}(\delta, r) = -r\,\mathrm{regInvR3}_{s_3}(\delta, r)$,
   and convergence to $1 / r^p$ as $\delta \to 0^+$ for fixed $r > 0$.
3. **Regularized 3D Laplace single- and double-layer kernels**: `regLaplaceSingleKernel` (bridged
   to `TauCeti.newtonianKernel`), `regLaplaceDoubleKernel` (using the $s_2$ normal derivative),
   global $C^\infty$ regularity, sharp $\delta \to 0^+$ recovery of the singular kernels, exact
   gradient computation `hasGradientAt_regLaplaceSingleKernel` involving $s_3$ rather than $s_2$,
   and concrete discrepancy against the $s_2$ normal kernel.
4. **Regularized 3D Stokeslet and stresslet kernels**: `regStokesletTensor`,
   `regStokesletKernel` (bridged to `TauCeti.PDE.stokesletVel`), and `regStressletKernel`, with
   target–source symmetry/skew-symmetry, force linearity and bilinearity, global $C^\infty$
   smoothness, and $\delta \to 0^+$ convergence to the singular Stokeslet and stresslet kernels.

## Main declarations

* `PaperLib.BoundaryElement.erfQuot1`, `PaperLib.BoundaryElement.erfQuot2`,
  `PaperLib.BoundaryElement.erfQuot3`, `PaperLib.BoundaryElement.erfQuot4`,
  `PaperLib.BoundaryElement.hasDerivAt_erfQuot1`,
  `PaperLib.BoundaryElement.hasDerivAt_erfQuot2`,
  `PaperLib.BoundaryElement.hasDerivAt_erfQuot3`,
  `PaperLib.BoundaryElement.hasDerivAt_erfQuot4`,
  `PaperLib.BoundaryElement.contDiff_erfQuot1`, `PaperLib.BoundaryElement.contDiff_erfQuot2`,
  `PaperLib.BoundaryElement.contDiff_erfQuot3`, `PaperLib.BoundaryElement.contDiff_erfQuot4`,
  `PaperLib.BoundaryElement.tendsto_erfQuot1_atTop`,
  `PaperLib.BoundaryElement.tendsto_erfQuot2_atTop`,
  `PaperLib.BoundaryElement.tendsto_erfQuot3_atTop`,
  `PaperLib.BoundaryElement.tendsto_erfQuot4_atTop`,
  `PaperLib.BoundaryElement.erfQuot1_sub_mul_deriv`,
  `PaperLib.BoundaryElement.erfQuot2_one_lt_erfQuot3_one`,
  `PaperLib.BoundaryElement.erfQuot2_lt_one_of_sq_le`,
  `PaperLib.BoundaryElement.erfQuot2_one_lt_one`.
* `PaperLib.BoundaryElement.regInvR1`, `PaperLib.BoundaryElement.regInvR3S2`,
  `PaperLib.BoundaryElement.regInvR3S3`, `PaperLib.BoundaryElement.regInvR5`,
  `PaperLib.BoundaryElement.contDiff_regInvR1`, `PaperLib.BoundaryElement.contDiff_regInvR3S2`,
  `PaperLib.BoundaryElement.contDiff_regInvR3S3`, `PaperLib.BoundaryElement.contDiff_regInvR5`,
  `PaperLib.BoundaryElement.hasDerivAt_regInvR1`,
  `PaperLib.BoundaryElement.tendsto_regInvR1_nhdsGT_zero`,
  `PaperLib.BoundaryElement.tendsto_regInvR3S2_nhdsGT_zero`,
  `PaperLib.BoundaryElement.tendsto_regInvR3S3_nhdsGT_zero`,
  `PaperLib.BoundaryElement.tendsto_regInvR5_nhdsGT_zero`.
* `PaperLib.BoundaryElement.regLaplaceSingleKernel`,
  `PaperLib.BoundaryElement.regLaplaceSingleKernel_eq_neg_newtonianKernel_mul`,
  `PaperLib.BoundaryElement.hasGradientAt_regLaplaceSingleKernel`,
  `PaperLib.BoundaryElement.regLaplaceDoubleKernel`,
  `PaperLib.BoundaryElement.inner_gradient_regLaplaceSingleKernel_ne_regLaplaceDoubleKernel`.
* `PaperLib.BoundaryElement.regStokesletTensor`, `PaperLib.BoundaryElement.regStokesletKernel`,
  `PaperLib.BoundaryElement.tendsto_regStokesletKernel_nhdsGT_zero`,
  `PaperLib.BoundaryElement.regStressletKernel`,
  `PaperLib.BoundaryElement.tendsto_regStressletKernel_nhdsGT_zero`.

## Source correspondence

Standard Beale (2001, 2004) and Tlupova–Beale (2019) fifth-order error-function regularizations
for three-dimensional Laplace and Stokes boundary integral potentials. Declarations are placed
in the `PaperLib.BoundaryElement` namespace for concise qualification across boundary-element
modules.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace PaperLib.BoundaryElement

/-! ### 1. Radial Smoothing Factors and Private Calculus Helpers -/

section RadialSmoothing

private lemma contDiff_erf : ContDiff ℝ ∞ TauCeti.Real.erf :=
  contDiff_infty_iff_deriv.2 ⟨TauCeti.Real.differentiable_erf, by
    rw [TauCeti.Real.deriv_erf]
    fun_prop⟩

private lemma hasDerivAt_erf_add_mul_exp_neg_sq {P : ℝ → ℝ} {c P' r : ℝ}
    (hP : HasDerivAt P P' r) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf t + c * P t * Real.exp (-t ^ 2))
      ((2 / √Real.pi + c * (P' - 2 * r * P r)) * Real.exp (-r ^ 2)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
      ((-2 * r) * Real.exp (-r ^ 2)) r := by
    have hpow : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * r) r := by
      refine ((hasDerivAt_pow 2 r).neg).congr_deriv ?_
      ring
    refine hpow.exp.congr_deriv ?_
    ring
  have hprod := (hP.const_mul c).mul hexp
  have hsum := (TauCeti.Real.hasDerivAt_erf r).add hprod
  refine hsum.congr_deriv ?_
  ring

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun r : ℝ ↦ (r ^ 2) ^ k * Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_pow_atTop two_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (pow_nonneg hr k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr2 : r ≤ r ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hr2 k) (Real.exp_pos _).le

private lemma tendsto_oddPoly_mul_exp_neg_sq_atTop (a₁ a₃ a₅ a₇ : ℝ) :
    Tendsto (fun r : ℝ ↦
      (a₁ * r + a₃ * r ^ 3 + a₅ * r ^ 5 + a₇ * r ^ 7) * Real.exp (-r ^ 2))
      atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul a₁
  have h3 := (tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul a₃
  have h5 := (tendsto_pow_mul_exp_neg_sq_atTop 5).const_mul a₅
  have h7 := (tendsto_pow_mul_exp_neg_sq_atTop 7).const_mul a₇
  have hsum := ((h1.add h3).add h5).add h7
  simp only [mul_zero, add_zero, pow_one] at hsum
  refine hsum.congr fun r ↦ ?_
  ring

/-- First radial smoothing factor
$s_1(r) = \mathrm{erf}(r) - \frac{2}{3\sqrt{\pi}} r (2r^2 - 5) e^{-r^2}$
for the regularized 3D Laplace single-layer and Stokeslet kernels. -/
@[expose] def erfQuot1 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r - (2 / (3 * √Real.pi)) * r * (2 * r ^ 2 - 5) * Real.exp (-r ^ 2)

/-- Second radial smoothing factor
$s_2(r) = \mathrm{erf}(r) + \frac{2}{3\sqrt{\pi}} r (2r^2 - 3) e^{-r^2}$
for the regularized 3D Laplace double-layer kernel. -/
@[expose] def erfQuot2 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r + (2 / (3 * √Real.pi)) * r * (2 * r ^ 2 - 3) * Real.exp (-r ^ 2)

/-- Third radial smoothing factor
$s_3(r) = \mathrm{erf}(r) - \frac{2}{3\sqrt{\pi}} r (4r^4 - 14r^2 + 3) e^{-r^2}$
for the gradient of the regularized 3D Laplace single-layer kernel and the dipolar part of the
regularized Stokeslet. -/
@[expose] def erfQuot3 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r -
    (2 / (3 * √Real.pi)) * r * (4 * r ^ 4 - 14 * r ^ 2 + 3) * Real.exp (-r ^ 2)

/-- Fourth radial smoothing factor
$s_4(r) = \mathrm{erf}(r) - \frac{2}{9\sqrt{\pi}} r (8r^6 - 36r^4 + 6r^2 + 9) e^{-r^2}$
for the regularized 3D Stokes stresslet kernel. -/
@[expose] def erfQuot4 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r -
    (2 / (9 * √Real.pi)) * r * (8 * r ^ 6 - 36 * r ^ 4 + 6 * r ^ 2 + 9) * Real.exp (-r ^ 2)

/-- Definitional unfolding of `PaperLib.BoundaryElement.erfQuot1`. -/
theorem erfQuot1_def (r : ℝ) :
    erfQuot1 r =
      TauCeti.Real.erf r - (2 / (3 * √Real.pi)) * r * (2 * r ^ 2 - 5) * Real.exp (-r ^ 2) :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.erfQuot2`. -/
theorem erfQuot2_def (r : ℝ) :
    erfQuot2 r =
      TauCeti.Real.erf r + (2 / (3 * √Real.pi)) * r * (2 * r ^ 2 - 3) * Real.exp (-r ^ 2) :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.erfQuot3`. -/
theorem erfQuot3_def (r : ℝ) :
    erfQuot3 r =
      TauCeti.Real.erf r -
        (2 / (3 * √Real.pi)) * r * (4 * r ^ 4 - 14 * r ^ 2 + 3) * Real.exp (-r ^ 2) :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.erfQuot4`. -/
theorem erfQuot4_def (r : ℝ) :
    erfQuot4 r =
      TauCeti.Real.erf r -
        (2 / (9 * √Real.pi)) * r * (8 * r ^ 6 - 36 * r ^ 4 + 6 * r ^ 2 + 9) * Real.exp (-r ^ 2) :=
  rfl

@[simp, grind =]
theorem erfQuot1_zero : erfQuot1 0 = 0 := by simp [erfQuot1_def]

@[simp, grind =]
theorem erfQuot2_zero : erfQuot2 0 = 0 := by simp [erfQuot2_def]

@[simp, grind =]
theorem erfQuot3_zero : erfQuot3 0 = 0 := by simp [erfQuot3_def]

@[simp, grind =]
theorem erfQuot4_zero : erfQuot4 0 = 0 := by simp [erfQuot4_def]

@[simp, grind =]
theorem erfQuot1_neg (r : ℝ) : erfQuot1 (-r) = -erfQuot1 r := by
  simp only [erfQuot1_def, TauCeti.Real.erf_neg, neg_sq]
  ring

@[simp, grind =]
theorem erfQuot2_neg (r : ℝ) : erfQuot2 (-r) = -erfQuot2 r := by
  simp only [erfQuot2_def, TauCeti.Real.erf_neg, neg_sq]
  ring

@[simp, grind =]
theorem erfQuot3_neg (r : ℝ) : erfQuot3 (-r) = -erfQuot3 r := by
  simp only [erfQuot3_def, TauCeti.Real.erf_neg, neg_sq]
  ring

@[simp, grind =]
theorem erfQuot4_neg (r : ℝ) : erfQuot4 (-r) = -erfQuot4 r := by
  simp only [erfQuot4_def, TauCeti.Real.erf_neg, neg_sq]
  ring

/-- Exact derivative of `erfQuot1`. -/
theorem hasDerivAt_erfQuot1 (r : ℝ) :
    HasDerivAt erfQuot1 ((8 / (3 * √Real.pi)) * (2 - 4 * r ^ 2 + r ^ 4) * Real.exp (-r ^ 2)) r := by
  rw [funext erfQuot1_def]
  have hP : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 - 5 * t) (6 * r ^ 2 - 5) r := by
    refine (((hasDerivAt_pow 3 r).const_mul 2).sub
      ((hasDerivAt_id r).const_mul 5)).congr_deriv ?_
    ring
  have h := hasDerivAt_erf_add_mul_exp_neg_sq (c := -(2 / (3 * √Real.pi))) hP
  refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)).congr_deriv ?_
  ring

/-- Exact derivative of `erfQuot2`. -/
theorem hasDerivAt_erfQuot2 (r : ℝ) :
    HasDerivAt erfQuot2 ((8 / (3 * √Real.pi)) * r ^ 2 * (3 - r ^ 2) * Real.exp (-r ^ 2)) r := by
  rw [funext erfQuot2_def]
  have hP : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 - 3 * t) (6 * r ^ 2 - 3) r := by
    refine (((hasDerivAt_pow 3 r).const_mul 2).sub
      ((hasDerivAt_id r).const_mul 3)).congr_deriv ?_
    ring
  have h := hasDerivAt_erf_add_mul_exp_neg_sq (c := 2 / (3 * √Real.pi)) hP
  refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)).congr_deriv ?_
  ring

/-- Exact derivative of `erfQuot3`. -/
theorem hasDerivAt_erfQuot3 (r : ℝ) :
    HasDerivAt erfQuot3
      ((16 / (3 * √Real.pi)) * r ^ 2 * (r ^ 4 - 6 * r ^ 2 + 6) * Real.exp (-r ^ 2)) r := by
  rw [funext erfQuot3_def]
  have hP : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 5 - 14 * t ^ 3 + 3 * t)
      (20 * r ^ 4 - 42 * r ^ 2 + 3) r := by
    refine ((((hasDerivAt_pow 5 r).const_mul 4).sub
      ((hasDerivAt_pow 3 r).const_mul 14)).add ((hasDerivAt_id r).const_mul 3)).congr_deriv ?_
    ring
  have h := hasDerivAt_erf_add_mul_exp_neg_sq (c := -(2 / (3 * √Real.pi))) hP
  refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)).congr_deriv ?_
  ring

/-- Exact derivative of `erfQuot4`. -/
theorem hasDerivAt_erfQuot4 (r : ℝ) :
    HasDerivAt erfQuot4
      ((32 / (9 * √Real.pi)) * r ^ 4 * (r ^ 4 - 8 * r ^ 2 + 12) * Real.exp (-r ^ 2)) r := by
  rw [funext erfQuot4_def]
  have hP : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 7 - 36 * t ^ 5 + 6 * t ^ 3 + 9 * t)
      (56 * r ^ 6 - 180 * r ^ 4 + 18 * r ^ 2 + 9) r := by
    refine (((((hasDerivAt_pow 7 r).const_mul 8).sub
      ((hasDerivAt_pow 5 r).const_mul 36)).add ((hasDerivAt_pow 3 r).const_mul 6)).add
        ((hasDerivAt_id r).const_mul 9)).congr_deriv ?_
    ring
  have h := hasDerivAt_erf_add_mul_exp_neg_sq (c := -(2 / (9 * √Real.pi))) hP
  refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)).congr_deriv ?_
  ring

@[simp]
theorem deriv_erfQuot1 (r : ℝ) :
    deriv erfQuot1 r = (8 / (3 * √Real.pi)) * (2 - 4 * r ^ 2 + r ^ 4) * Real.exp (-r ^ 2) :=
  (hasDerivAt_erfQuot1 r).deriv

@[simp]
theorem deriv_erfQuot2 (r : ℝ) :
    deriv erfQuot2 r = (8 / (3 * √Real.pi)) * r ^ 2 * (3 - r ^ 2) * Real.exp (-r ^ 2) :=
  (hasDerivAt_erfQuot2 r).deriv

@[simp]
theorem deriv_erfQuot3 (r : ℝ) :
    deriv erfQuot3 r =
      (16 / (3 * √Real.pi)) * r ^ 2 * (r ^ 4 - 6 * r ^ 2 + 6) * Real.exp (-r ^ 2) :=
  (hasDerivAt_erfQuot3 r).deriv

@[simp]
theorem deriv_erfQuot4 (r : ℝ) :
    deriv erfQuot4 r =
      (32 / (9 * √Real.pi)) * r ^ 4 * (r ^ 4 - 8 * r ^ 2 + 12) * Real.exp (-r ^ 2) :=
  (hasDerivAt_erfQuot4 r).deriv

/-- `erfQuot1` is everywhere differentiable. -/
theorem differentiable_erfQuot1 : Differentiable ℝ erfQuot1 :=
  fun r ↦ (hasDerivAt_erfQuot1 r).differentiableAt

/-- `erfQuot2` is everywhere differentiable. -/
theorem differentiable_erfQuot2 : Differentiable ℝ erfQuot2 :=
  fun r ↦ (hasDerivAt_erfQuot2 r).differentiableAt

/-- `erfQuot3` is everywhere differentiable. -/
theorem differentiable_erfQuot3 : Differentiable ℝ erfQuot3 :=
  fun r ↦ (hasDerivAt_erfQuot3 r).differentiableAt

/-- `erfQuot4` is everywhere differentiable. -/
theorem differentiable_erfQuot4 : Differentiable ℝ erfQuot4 :=
  fun r ↦ (hasDerivAt_erfQuot4 r).differentiableAt

/-- `erfQuot1` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_erfQuot1 : ContDiff ℝ ∞ erfQuot1 := by
  rw [funext erfQuot1_def]
  exact contDiff_erf.sub (by fun_prop)

/-- `erfQuot2` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_erfQuot2 : ContDiff ℝ ∞ erfQuot2 := by
  rw [funext erfQuot2_def]
  exact contDiff_erf.add (by fun_prop)

/-- `erfQuot3` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_erfQuot3 : ContDiff ℝ ∞ erfQuot3 := by
  rw [funext erfQuot3_def]
  exact contDiff_erf.sub (by fun_prop)

/-- `erfQuot4` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_erfQuot4 : ContDiff ℝ ∞ erfQuot4 := by
  rw [funext erfQuot4_def]
  exact contDiff_erf.sub (by fun_prop)

@[fun_prop]
theorem continuous_erfQuot1 : Continuous erfQuot1 := contDiff_erfQuot1.continuous

@[fun_prop]
theorem continuous_erfQuot2 : Continuous erfQuot2 := contDiff_erfQuot2.continuous

@[fun_prop]
theorem continuous_erfQuot3 : Continuous erfQuot3 := contDiff_erfQuot3.continuous

@[fun_prop]
theorem continuous_erfQuot4 : Continuous erfQuot4 := contDiff_erfQuot4.continuous

/-- As $r \to +\infty$, `erfQuot1 r` converges to $1$. -/
theorem tendsto_erfQuot1_atTop : Tendsto erfQuot1 atTop (𝓝 1) := by
  have h := TauCeti.Real.tendsto_erf_atTop.add
    (tendsto_oddPoly_mul_exp_neg_sq_atTop
      (5 * (2 / (3 * √Real.pi))) (-(2 * (2 / (3 * √Real.pi)))) 0 0)
  rw [add_zero] at h
  exact h.congr fun r ↦ by rw [erfQuot1_def]; ring

/-- As $r \to +\infty$, `erfQuot2 r` converges to $1$. -/
theorem tendsto_erfQuot2_atTop : Tendsto erfQuot2 atTop (𝓝 1) := by
  have h := TauCeti.Real.tendsto_erf_atTop.add
    (tendsto_oddPoly_mul_exp_neg_sq_atTop
      (-(3 * (2 / (3 * √Real.pi)))) (2 * (2 / (3 * √Real.pi))) 0 0)
  rw [add_zero] at h
  exact h.congr fun r ↦ by rw [erfQuot2_def]; ring

/-- As $r \to +\infty$, `erfQuot3 r` converges to $1$. -/
theorem tendsto_erfQuot3_atTop : Tendsto erfQuot3 atTop (𝓝 1) := by
  have h := TauCeti.Real.tendsto_erf_atTop.add
    (tendsto_oddPoly_mul_exp_neg_sq_atTop
      (-(3 * (2 / (3 * √Real.pi)))) (14 * (2 / (3 * √Real.pi)))
      (-(4 * (2 / (3 * √Real.pi)))) 0)
  rw [add_zero] at h
  exact h.congr fun r ↦ by rw [erfQuot3_def]; ring

/-- As $r \to +\infty$, `erfQuot4 r` converges to $1$. -/
theorem tendsto_erfQuot4_atTop : Tendsto erfQuot4 atTop (𝓝 1) := by
  have h := TauCeti.Real.tendsto_erf_atTop.add
    (tendsto_oddPoly_mul_exp_neg_sq_atTop
      (-(9 * (2 / (9 * √Real.pi)))) (-(6 * (2 / (9 * √Real.pi))))
      (36 * (2 / (9 * √Real.pi))) (-(8 * (2 / (9 * √Real.pi)))))
  rw [add_zero] at h
  exact h.congr fun r ↦ by rw [erfQuot4_def]; ring

/-- Fundamental radial differential identity linking the single-layer smoothing factor `erfQuot1`
and the gradient smoothing factor `erfQuot3`: $s_1(r) - r s_1'(r) = s_3(r)$. -/
theorem erfQuot1_sub_mul_deriv (r : ℝ) : erfQuot1 r - r * deriv erfQuot1 r = erfQuot3 r := by
  rw [erfQuot1_def, erfQuot3_def, deriv_erfQuot1]
  ring

/-- Strict separation `erfQuot2 1 < erfQuot3 1`, hence `erfQuot2 1 ≠ erfQuot3 1`. -/
theorem erfQuot2_one_lt_erfQuot3_one : erfQuot2 1 < erfQuot3 1 := by
  rw [erfQuot2_def, erfQuot3_def, ← sub_pos]
  ring_nf
  positivity

/-- Non-equality corollary separating the double-layer factor `s_2` from the gradient factor `s_3`
at `r = 1`. -/
theorem erfQuot2_one_ne_erfQuot3_one : erfQuot2 1 ≠ erfQuot3 1 :=
  erfQuot2_one_lt_erfQuot3_one.ne

/-- Strict bound `erfQuot2 r < 1` whenever `0 ≤ r` and `2 * r ^ 2 ≤ 3`. -/
theorem erfQuot2_lt_one_of_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr : 2 * r ^ 2 ≤ 3) :
    erfQuot2 r < 1 := by
  rw [erfQuot2_def]
  have herf : TauCeti.Real.erf r < 1 := TauCeti.Real.erf_lt_one r
  have hnonpos :
      (2 / (3 * √Real.pi)) * r * (2 * r ^ 2 - 3) * Real.exp (-r ^ 2) ≤ 0 := by
    have h1 : 0 ≤ (2 / (3 * √Real.pi)) * r := by positivity
    have h2 : 2 * r ^ 2 - 3 ≤ 0 := by linarith
    have h3 : 0 ≤ Real.exp (-r ^ 2) := (Real.exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
  linarith

/-- Strict bound `erfQuot2 1 < 1` separating `s_2(1)` from the far-field limit `1`. -/
theorem erfQuot2_one_lt_one : erfQuot2 1 < 1 :=
  erfQuot2_lt_one_of_sq_le (by norm_num) (by norm_num)

/-- Non-equality corollary separating `s_2(1)` from `1`. -/
theorem erfQuot2_one_ne_one : erfQuot2 1 ≠ 1 :=
  erfQuot2_one_lt_one.ne

end RadialSmoothing

/-! ### 2. Smooth Radial Inverse-Power Profiles -/

section RadialProfiles

private def kernelIntegrand1 (w : ℝ) : ℝ :=
  (8 / (3 * √Real.pi)) * (2 - 4 * w + w ^ 2) * Real.exp (-w)

private def kernelIntegrand2 (w : ℝ) : ℝ :=
  (8 / (3 * √Real.pi)) * (3 - w) * Real.exp (-w)

private def kernelIntegrand3 (w : ℝ) : ℝ :=
  (16 / (3 * √Real.pi)) * (w ^ 2 - 6 * w + 6) * Real.exp (-w)

private def kernelIntegrand4 (w : ℝ) : ℝ :=
  (32 / (9 * √Real.pi)) * (w ^ 2 - 8 * w + 12) * Real.exp (-w)

private lemma eq_integral_of_hasDerivAt_pow_mul_sq {f h : ℝ → ℝ} {m : ℕ}
    (hf0 : f 0 = 0) (hh : Continuous h)
    (hf : ∀ t : ℝ, HasDerivAt f (t ^ (2 * m) * h (t ^ 2)) t) (s : ℝ) :
    f s = s ^ (2 * m + 1) * ∫ u in (0 : ℝ)..1, u ^ (2 * m) * h (s ^ 2 * u ^ 2) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * m) * h (t ^ 2)) volume 0 s :=
    ((continuous_pow _).mul (hh.comp (continuous_pow 2))).intervalIntegrable 0 s
  have hftc : f s = ∫ t in (0 : ℝ)..s, t ^ (2 * m) * h (t ^ 2) := by
    simpa [hf0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t) hint).symm
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t ^ (2 * m) * h (t ^ 2)) s
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [hftc, ← hsub]
  have hmul : ∀ u : ℝ, (s * u) ^ (2 * m) * h ((s * u) ^ 2) =
      s ^ (2 * m) * (u ^ (2 * m) * h (s ^ 2 * u ^ 2)) := fun u ↦ by
    rw [mul_pow, mul_pow]; ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]
  ring

private lemma regInv_eq_integral {f h : ℝ → ℝ} {m : ℕ}
    (hf0 : f 0 = 0) (hh : Continuous h)
    (hf : ∀ t : ℝ, HasDerivAt f (t ^ (2 * m) * h (t ^ 2)) t) (δ r : ℝ) :
    (if r = 0 then (h 0 / (2 * m + 1 : ℝ)) / δ ^ (2 * m + 1)
      else f (r / δ) / r ^ (2 * m + 1)) =
      δ⁻¹ ^ (2 * m + 1) * ∫ u in (0 : ℝ)..1, u ^ (2 * m) * h ((r ^ 2 / δ ^ 2) * u ^ 2) := by
  by_cases hδ : δ = 0
  · subst hδ
    by_cases hr : r = 0 <;> simp [hr, hf0]
  · by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        zero_mul, intervalIntegral.integral_mul_const, integral_pow, one_pow,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp only [hr, ↓reduceIte]
      rw [eq_integral_of_hasDerivAt_pow_mul_sq hf0 hh hf (r / δ),
        show (r / δ) ^ 2 = r ^ 2 / δ ^ 2 by ring, div_pow, inv_pow]
      field_simp

private lemma contDiff_integral_comp_sq {h : ℝ → ℝ} (m : ℕ) (hh : ContDiff ℝ ∞ h) (δ : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ ↦
      δ⁻¹ ^ (2 * m + 1) * ∫ u in (0 : ℝ)..1, u ^ (2 * m) * h ((r ^ 2 / δ ^ 2) * u ^ 2)) := by
  have hpair : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ p.2 ^ (2 * m) * h ((p.1 ^ 2 / δ ^ 2) * p.2 ^ 2)) :=
    (contDiff_snd.pow (2 * m)).mul
      (hh.comp (((contDiff_fst.pow 2).div_const (δ ^ 2)).mul (contDiff_snd.pow 2)))
  exact contDiff_const.mul (hpair.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1))

private lemma contDiff_integral_comp_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : ℝ → ℝ} (m : ℕ) (hh : ContDiff ℝ ∞ h) (δ : ℝ) (x : E) :
    ContDiff ℝ ∞ (fun y : E ↦
      δ⁻¹ ^ (2 * m + 1) *
        ∫ u in (0 : ℝ)..1, u ^ (2 * m) * h ((‖y - x‖ ^ 2 / δ ^ 2) * u ^ 2)) := by
  have hinner : ∀ y : E, ‖y - x‖ ^ 2 = ⟪y - x, y - x⟫_ℝ :=
    fun y ↦ (real_inner_self_eq_norm_sq (y - x)).symm
  simp_rw [hinner]
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ p.1 - x) :=
    contDiff_fst.sub contDiff_const
  have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ ⟪p.1 - x, p.1 - x⟫_ℝ) :=
    hsub.inner ℝ hsub
  have hpair : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : E × ℝ ↦ p.2 ^ (2 * m) * h ((⟪p.1 - x, p.1 - x⟫_ℝ / δ ^ 2) * p.2 ^ 2)) :=
    (contDiff_snd.pow (2 * m)).mul
      (hh.comp ((hnsq.div_const (δ ^ 2)).mul (contDiff_snd.pow 2)))
  exact contDiff_const.mul (hpair.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1))

private lemma tendsto_erfQuot_div_pow_nhdsGT_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (p : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ f (r / δ) / r ^ p) (𝓝[>] 0) (𝓝 (1 / r ^ p)) := by
  have hdiv : Tendsto (fun δ : ℝ ↦ r * δ⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hr
  have hcomp : Tendsto (fun δ : ℝ ↦ f (r / δ)) (𝓝[>] 0) (𝓝 1) :=
    (hf.comp hdiv).congr fun δ ↦ by simp [div_eq_mul_inv]
  exact hcomp.div_const (r ^ p)

/-- Smooth radial profile extending $s_1(r/\delta)/r$ across $r = 0$ with value
$16 / (3\sqrt{\pi}\delta)$ at $r = 0$ (and $0$ when $\delta = 0$). -/
@[expose] def regInvR1 (δ r : ℝ) : ℝ :=
  if r = 0 then 16 / (3 * √Real.pi * δ) else erfQuot1 (r / δ) / r

/-- Smooth radial profile extending $s_2(r/\delta)/r^3$ across $r = 0$ with value
$8 / (3\sqrt{\pi}\delta^3)$ at $r = 0$ (and $0$ when $\delta = 0$). -/
@[expose] def regInvR3S2 (δ r : ℝ) : ℝ :=
  if r = 0 then 8 / (3 * √Real.pi * δ ^ 3) else erfQuot2 (r / δ) / r ^ 3

/-- Smooth radial profile extending $s_3(r/\delta)/r^3$ across $r = 0$ with value
$32 / (3\sqrt{\pi}\delta^3)$ at $r = 0$ (and $0$ when $\delta = 0$). -/
@[expose] def regInvR3S3 (δ r : ℝ) : ℝ :=
  if r = 0 then 32 / (3 * √Real.pi * δ ^ 3) else erfQuot3 (r / δ) / r ^ 3

/-- Smooth radial profile extending $s_4(r/\delta)/r^5$ across $r = 0$ with value
$128 / (15\sqrt{\pi}\delta^5)$ at $r = 0$ (and $0$ when $\delta = 0$). -/
@[expose] def regInvR5 (δ r : ℝ) : ℝ :=
  if r = 0 then 128 / (15 * √Real.pi * δ ^ 5) else erfQuot4 (r / δ) / r ^ 5

/-- Definitional unfolding of `PaperLib.BoundaryElement.regInvR1`. -/
theorem regInvR1_def (δ r : ℝ) :
    regInvR1 δ r = if r = 0 then 16 / (3 * √Real.pi * δ) else erfQuot1 (r / δ) / r :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.regInvR3S2`. -/
theorem regInvR3S2_def (δ r : ℝ) :
    regInvR3S2 δ r = if r = 0 then 8 / (3 * √Real.pi * δ ^ 3) else erfQuot2 (r / δ) / r ^ 3 :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.regInvR3S3`. -/
theorem regInvR3S3_def (δ r : ℝ) :
    regInvR3S3 δ r = if r = 0 then 32 / (3 * √Real.pi * δ ^ 3) else erfQuot3 (r / δ) / r ^ 3 :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.regInvR5`. -/
theorem regInvR5_def (δ r : ℝ) :
    regInvR5 δ r = if r = 0 then 128 / (15 * √Real.pi * δ ^ 5) else erfQuot4 (r / δ) / r ^ 5 :=
  rfl

@[simp, grind =]
theorem regInvR1_zero (δ : ℝ) : regInvR1 δ 0 = 16 / (3 * √Real.pi * δ) := by
  simp [regInvR1_def]

@[simp, grind =]
theorem regInvR3S2_zero (δ : ℝ) : regInvR3S2 δ 0 = 8 / (3 * √Real.pi * δ ^ 3) := by
  simp [regInvR3S2_def]

@[simp, grind =]
theorem regInvR3S3_zero (δ : ℝ) : regInvR3S3 δ 0 = 32 / (3 * √Real.pi * δ ^ 3) := by
  simp [regInvR3S3_def]

@[simp, grind =]
theorem regInvR5_zero (δ : ℝ) : regInvR5 δ 0 = 128 / (15 * √Real.pi * δ ^ 5) := by
  simp [regInvR5_def]

theorem regInvR1_of_ne_zero (δ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    regInvR1 δ r = erfQuot1 (r / δ) / r := by
  simp [regInvR1_def, hr]

theorem regInvR3S2_of_ne_zero (δ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    regInvR3S2 δ r = erfQuot2 (r / δ) / r ^ 3 := by
  simp [regInvR3S2_def, hr]

theorem regInvR3S3_of_ne_zero (δ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    regInvR3S3 δ r = erfQuot3 (r / δ) / r ^ 3 := by
  simp [regInvR3S3_def, hr]

theorem regInvR5_of_ne_zero (δ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    regInvR5 δ r = erfQuot4 (r / δ) / r ^ 5 := by
  simp [regInvR5_def, hr]

@[simp, grind =]
theorem regInvR1_zero_reg (r : ℝ) : regInvR1 0 r = 0 := by
  by_cases hr : r = 0 <;> simp [regInvR1_def, hr]

@[simp, grind =]
theorem regInvR3S2_zero_reg (r : ℝ) : regInvR3S2 0 r = 0 := by
  by_cases hr : r = 0 <;> simp [regInvR3S2_def, hr]

@[simp, grind =]
theorem regInvR3S3_zero_reg (r : ℝ) : regInvR3S3 0 r = 0 := by
  by_cases hr : r = 0 <;> simp [regInvR3S3_def, hr]

@[simp, grind =]
theorem regInvR5_zero_reg (r : ℝ) : regInvR5 0 r = 0 := by
  by_cases hr : r = 0 <;> simp [regInvR5_def, hr]

@[simp, grind =]
theorem regInvR1_neg (δ r : ℝ) : regInvR1 δ (-r) = regInvR1 δ r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [regInvR1_of_ne_zero δ (neg_ne_zero.mpr hr), regInvR1_of_ne_zero δ hr,
      neg_div, erfQuot1_neg, neg_div_neg_eq]

@[simp, grind =]
theorem regInvR3S2_neg (δ r : ℝ) : regInvR3S2 δ (-r) = regInvR3S2 δ r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [regInvR3S2_of_ne_zero δ (neg_ne_zero.mpr hr), regInvR3S2_of_ne_zero δ hr,
      neg_div, erfQuot2_neg, show (-r) ^ 3 = -(r ^ 3) by ring, neg_div_neg_eq]

@[simp, grind =]
theorem regInvR3S3_neg (δ r : ℝ) : regInvR3S3 δ (-r) = regInvR3S3 δ r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [regInvR3S3_of_ne_zero δ (neg_ne_zero.mpr hr), regInvR3S3_of_ne_zero δ hr,
      neg_div, erfQuot3_neg, show (-r) ^ 3 = -(r ^ 3) by ring, neg_div_neg_eq]

@[simp, grind =]
theorem regInvR5_neg (δ r : ℝ) : regInvR5 δ (-r) = regInvR5 δ r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [regInvR5_of_ne_zero δ (neg_ne_zero.mpr hr), regInvR5_of_ne_zero δ hr,
      neg_div, erfQuot4_neg, show (-r) ^ 5 = -(r ^ 5) by ring, neg_div_neg_eq]

private lemma regInvR1_eq_integral (δ r : ℝ) :
    regInvR1 δ r =
      δ⁻¹ ^ 1 * ∫ u in (0 : ℝ)..1, u ^ 0 * kernelIntegrand1 ((r ^ 2 / δ ^ 2) * u ^ 2) := by
  have hh : Continuous kernelIntegrand1 := by unfold kernelIntegrand1; fun_prop
  have hd : ∀ t : ℝ, HasDerivAt erfQuot1 (t ^ 0 * kernelIntegrand1 (t ^ 2)) t := fun t ↦ by
    refine (hasDerivAt_erfQuot1 t).congr_deriv ?_
    dsimp only [kernelIntegrand1]
    ring
  have h := regInv_eq_integral (m := 0) erfQuot1_zero hh hd δ r
  have hc : kernelIntegrand1 0 / (2 * (0 : ℕ) + 1 : ℝ) / δ ^ (2 * 0 + 1) =
      16 / (3 * √Real.pi * δ) := by
    simp [kernelIntegrand1]; ring
  simp only [Nat.mul_zero, zero_add, pow_one] at h hc ⊢
  rw [← h, regInvR1_def, hc]

private lemma regInvR3S2_eq_integral (δ r : ℝ) :
    regInvR3S2 δ r =
      δ⁻¹ ^ 3 * ∫ u in (0 : ℝ)..1, u ^ 2 * kernelIntegrand2 ((r ^ 2 / δ ^ 2) * u ^ 2) := by
  have hh : Continuous kernelIntegrand2 := by unfold kernelIntegrand2; fun_prop
  have hd : ∀ t : ℝ, HasDerivAt erfQuot2 (t ^ 2 * kernelIntegrand2 (t ^ 2)) t := fun t ↦ by
    convert hasDerivAt_erfQuot2 t using 1; simp [kernelIntegrand2]; ring
  have h := regInv_eq_integral (m := 1) erfQuot2_zero hh hd δ r
  have hc : kernelIntegrand2 0 / (2 * (1 : ℕ) + 1 : ℝ) / δ ^ (2 * 1 + 1) =
      8 / (3 * √Real.pi * δ ^ 3) := by
    simp [kernelIntegrand2]; ring
  rw [← h, regInvR3S2_def]
  simp only [Nat.reduceMul, Nat.reduceAdd, hc]

private lemma regInvR3S3_eq_integral (δ r : ℝ) :
    regInvR3S3 δ r =
      δ⁻¹ ^ 3 * ∫ u in (0 : ℝ)..1, u ^ 2 * kernelIntegrand3 ((r ^ 2 / δ ^ 2) * u ^ 2) := by
  have hh : Continuous kernelIntegrand3 := by unfold kernelIntegrand3; fun_prop
  have hd : ∀ t : ℝ, HasDerivAt erfQuot3 (t ^ 2 * kernelIntegrand3 (t ^ 2)) t := fun t ↦ by
    convert hasDerivAt_erfQuot3 t using 1; simp [kernelIntegrand3]; ring
  have h := regInv_eq_integral (m := 1) erfQuot3_zero hh hd δ r
  have hc : kernelIntegrand3 0 / (2 * (1 : ℕ) + 1 : ℝ) / δ ^ (2 * 1 + 1) =
      32 / (3 * √Real.pi * δ ^ 3) := by
    simp [kernelIntegrand3]; ring
  rw [← h, regInvR3S3_def]
  simp only [Nat.reduceMul, Nat.reduceAdd, hc]

private lemma regInvR5_eq_integral (δ r : ℝ) :
    regInvR5 δ r =
      δ⁻¹ ^ 5 * ∫ u in (0 : ℝ)..1, u ^ 4 * kernelIntegrand4 ((r ^ 2 / δ ^ 2) * u ^ 2) := by
  have hh : Continuous kernelIntegrand4 := by unfold kernelIntegrand4; fun_prop
  have hd : ∀ t : ℝ, HasDerivAt erfQuot4 (t ^ 4 * kernelIntegrand4 (t ^ 2)) t := fun t ↦ by
    convert hasDerivAt_erfQuot4 t using 1; simp [kernelIntegrand4]; ring
  have h := regInv_eq_integral (m := 2) erfQuot4_zero hh hd δ r
  have hc : kernelIntegrand4 0 / (2 * (2 : ℕ) + 1 : ℝ) / δ ^ (2 * 2 + 1) =
      128 / (15 * √Real.pi * δ ^ 5) := by
    simp [kernelIntegrand4]; ring
  rw [← h, regInvR5_def]
  simp only [Nat.reduceMul, Nat.reduceAdd, hc]

/-- `regInvR1 δ` is globally $C^\infty$ on $\mathbb{R}$, including across $r = 0$. -/
theorem contDiff_regInvR1 (δ : ℝ) : ContDiff ℝ ∞ (regInvR1 δ) := by
  rw [funext (regInvR1_eq_integral δ)]
  exact contDiff_integral_comp_sq 0 (by unfold kernelIntegrand1; fun_prop) δ

/-- `regInvR3S2 δ` is globally $C^\infty$ on $\mathbb{R}$, including across $r = 0$. -/
theorem contDiff_regInvR3S2 (δ : ℝ) : ContDiff ℝ ∞ (regInvR3S2 δ) := by
  rw [funext (regInvR3S2_eq_integral δ)]
  exact contDiff_integral_comp_sq 1 (by unfold kernelIntegrand2; fun_prop) δ

/-- `regInvR3S3 δ` is globally $C^\infty$ on $\mathbb{R}$, including across $r = 0$. -/
theorem contDiff_regInvR3S3 (δ : ℝ) : ContDiff ℝ ∞ (regInvR3S3 δ) := by
  rw [funext (regInvR3S3_eq_integral δ)]
  exact contDiff_integral_comp_sq 1 (by unfold kernelIntegrand3; fun_prop) δ

/-- `regInvR5 δ` is globally $C^\infty$ on $\mathbb{R}$, including across $r = 0$. -/
theorem contDiff_regInvR5 (δ : ℝ) : ContDiff ℝ ∞ (regInvR5 δ) := by
  rw [funext (regInvR5_eq_integral δ)]
  exact contDiff_integral_comp_sq 2 (by unfold kernelIntegrand4; fun_prop) δ

@[fun_prop]
theorem continuous_regInvR1 (δ : ℝ) : Continuous (regInvR1 δ) :=
  (contDiff_regInvR1 δ).continuous

@[fun_prop]
theorem continuous_regInvR3S2 (δ : ℝ) : Continuous (regInvR3S2 δ) :=
  (contDiff_regInvR3S2 δ).continuous

@[fun_prop]
theorem continuous_regInvR3S3 (δ : ℝ) : Continuous (regInvR3S3 δ) :=
  (contDiff_regInvR3S3 δ).continuous

@[fun_prop]
theorem continuous_regInvR5 (δ : ℝ) : Continuous (regInvR5 δ) :=
  (contDiff_regInvR5 δ).continuous

/-- Composition of `regInvR1 δ` with shifted Euclidean norm `y ↦ ‖y - x‖` is globally $C^\infty$
on any real inner product space, including at `y = x`. -/
theorem contDiff_regInvR1_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ : ℝ) (x : E) : ContDiff ℝ ∞ (fun y : E ↦ regInvR1 δ ‖y - x‖) := by
  simp_rw [regInvR1_eq_integral]
  exact contDiff_integral_comp_norm_sq 0 (by unfold kernelIntegrand1; fun_prop) δ x

/-- Composition of `regInvR3S2 δ` with shifted Euclidean norm `y ↦ ‖y - x‖` is globally
$C^\infty$ on any real inner product space, including at `y = x`. -/
theorem contDiff_regInvR3S2_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ : ℝ) (x : E) : ContDiff ℝ ∞ (fun y : E ↦ regInvR3S2 δ ‖y - x‖) := by
  simp_rw [regInvR3S2_eq_integral]
  exact contDiff_integral_comp_norm_sq 1 (by unfold kernelIntegrand2; fun_prop) δ x

/-- Composition of `regInvR3S3 δ` with shifted Euclidean norm `y ↦ ‖y - x‖` is globally
$C^\infty$ on any real inner product space, including at `y = x`. -/
theorem contDiff_regInvR3S3_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ : ℝ) (x : E) : ContDiff ℝ ∞ (fun y : E ↦ regInvR3S3 δ ‖y - x‖) := by
  simp_rw [regInvR3S3_eq_integral]
  exact contDiff_integral_comp_norm_sq 1 (by unfold kernelIntegrand3; fun_prop) δ x

/-- Composition of `regInvR5 δ` with shifted Euclidean norm `y ↦ ‖y - x‖` is globally $C^\infty$
on any real inner product space, including at `y = x`. -/
theorem contDiff_regInvR5_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ : ℝ) (x : E) : ContDiff ℝ ∞ (fun y : E ↦ regInvR5 δ ‖y - x‖) := by
  simp_rw [regInvR5_eq_integral]
  exact contDiff_integral_comp_norm_sq 2 (by unfold kernelIntegrand4; fun_prop) δ x

/-- Limit of `erfQuot1 (r / δ) / r` as `r → 0` (`r ≠ 0`). -/
theorem tendsto_erfQuot1_div_nhdsNE_zero (δ : ℝ) :
    Tendsto (fun r : ℝ ↦ erfQuot1 (r / δ) / r) (𝓝[≠] 0) (𝓝 (16 / (3 * √Real.pi * δ))) := by
  have hcont : Tendsto (regInvR1 δ) (𝓝[≠] 0) (𝓝 (16 / (3 * √Real.pi * δ))) := by
    simpa [regInvR1_zero] using ((continuous_regInvR1 δ).continuousAt (x := (0 : ℝ))).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact regInvR1_of_ne_zero δ hr

/-- Limit of `erfQuot2 (r / δ) / r ^ 3` as `r → 0` (`r ≠ 0`). -/
theorem tendsto_erfQuot2_div_pow_three_nhdsNE_zero (δ : ℝ) :
    Tendsto (fun r : ℝ ↦ erfQuot2 (r / δ) / r ^ 3) (𝓝[≠] 0) (𝓝 (8 / (3 * √Real.pi * δ ^ 3))) := by
  have hcont : Tendsto (regInvR3S2 δ) (𝓝[≠] 0) (𝓝 (8 / (3 * √Real.pi * δ ^ 3))) := by
    simpa [regInvR3S2_zero] using ((continuous_regInvR3S2 δ).continuousAt (x := (0 : ℝ))).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact regInvR3S2_of_ne_zero δ hr

/-- Limit of `erfQuot3 (r / δ) / r ^ 3` as `r → 0` (`r ≠ 0`). -/
theorem tendsto_erfQuot3_div_pow_three_nhdsNE_zero (δ : ℝ) :
    Tendsto (fun r : ℝ ↦ erfQuot3 (r / δ) / r ^ 3) (𝓝[≠] 0) (𝓝 (32 / (3 * √Real.pi * δ ^ 3))) := by
  have hcont : Tendsto (regInvR3S3 δ) (𝓝[≠] 0) (𝓝 (32 / (3 * √Real.pi * δ ^ 3))) := by
    simpa [regInvR3S3_zero] using ((continuous_regInvR3S3 δ).continuousAt (x := (0 : ℝ))).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact regInvR3S3_of_ne_zero δ hr

/-- Limit of `erfQuot4 (r / δ) / r ^ 5` as `r → 0` (`r ≠ 0`). -/
theorem tendsto_erfQuot4_div_pow_five_nhdsNE_zero (δ : ℝ) :
    Tendsto (fun r : ℝ ↦ erfQuot4 (r / δ) / r ^ 5) (𝓝[≠] 0)
      (𝓝 (128 / (15 * √Real.pi * δ ^ 5))) := by
  have hcont : Tendsto (regInvR5 δ) (𝓝[≠] 0) (𝓝 (128 / (15 * √Real.pi * δ ^ 5))) := by
    simpa [regInvR5_zero] using ((continuous_regInvR5 δ).continuousAt (x := (0 : ℝ))).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact regInvR5_of_ne_zero δ hr

/-- Exact derivative of `regInvR1 δ` everywhere on $\mathbb{R}$:
$(d/dr)\,\mathrm{regInvR1}(\delta, r) = -r\,\mathrm{regInvR3}_{s_3}(\delta, r)$. -/
theorem hasDerivAt_regInvR1 (δ r : ℝ) : HasDerivAt (regInvR1 δ) (-r * regInvR3S3 δ r) r := by
  by_cases hδ : δ = 0
  · subst hδ
    simpa [funext regInvR1_zero_reg] using hasDerivAt_const r (0 : ℝ)
  · by_cases hr : r = 0
    · subst hr
      have hd : DifferentiableAt ℝ (regInvR1 δ) (0 : ℝ) :=
        ((contDiff_regInvR1 δ).differentiable (by simp)).differentiableAt
      have heven : (fun t : ℝ ↦ regInvR1 δ (-t)) = regInvR1 δ := funext (regInvR1_neg δ)
      have hneg_id : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
      have hhd : HasDerivAt (regInvR1 δ) (deriv (regInvR1 δ) 0) (-0 : ℝ) := by
        simpa using hd.hasDerivAt
      have hneg : HasDerivAt (fun t : ℝ ↦ regInvR1 δ (-t)) (-deriv (regInvR1 δ) 0) 0 := by
        simpa [Function.comp_def] using hhd.comp (0 : ℝ) hneg_id
      rw [heven] at hneg
      have h0 : deriv (regInvR1 δ) 0 = 0 := by linarith [hneg.unique hd.hasDerivAt]
      simpa [h0] using hd.hasDerivAt
    · have hs : HasDerivAt (fun t : ℝ ↦ erfQuot1 (t / δ))
          (δ⁻¹ * deriv erfQuot1 (r / δ)) r := by
        have hcomp := (hasDerivAt_erfQuot1 (r / δ)).comp r ((hasDerivAt_id r).div_const δ)
        refine hcomp.congr_deriv ?_
        rw [deriv_erfQuot1]
        ring
      have hdiv := hs.div (hasDerivAt_id r) hr
      have hev : regInvR1 δ =ᶠ[𝓝 r] fun t : ℝ ↦ erfQuot1 (t / δ) / t := by
        filter_upwards [isOpen_ne.mem_nhds hr] with t ht
        exact regInvR1_of_ne_zero δ ht
      refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
      have hrel := erfQuot1_sub_mul_deriv (r / δ)
      rw [regInvR3S3_of_ne_zero δ hr]
      have hd1 : (r / δ) * deriv erfQuot1 (r / δ) = erfQuot1 (r / δ) - erfQuot3 (r / δ) := by
        linarith
      calc (δ⁻¹ * deriv erfQuot1 (r / δ) * r - erfQuot1 (r / δ) * 1) / r ^ 2
          = ((r / δ) * deriv erfQuot1 (r / δ) - erfQuot1 (r / δ)) / r ^ 2 := by ring
        _ = (erfQuot1 (r / δ) - erfQuot3 (r / δ) - erfQuot1 (r / δ)) / r ^ 2 := by rw [hd1]
        _ = -r * (erfQuot3 (r / δ) / r ^ 3) := by field_simp; ring

/-- Convergence `regInvR1 δ r → 1 / r` as `δ → 0⁺` for fixed `r > 0`. -/
theorem tendsto_regInvR1_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ regInvR1 δ r) (𝓝[>] 0) (𝓝 (1 / r)) := by
  simpa [pow_one, regInvR1_of_ne_zero _ hr.ne'] using
    tendsto_erfQuot_div_pow_nhdsGT_zero tendsto_erfQuot1_atTop 1 hr

/-- Convergence `regInvR3S2 δ r → 1 / r ^ 3` as `δ → 0⁺` for fixed `r > 0`. -/
theorem tendsto_regInvR3S2_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ regInvR3S2 δ r) (𝓝[>] 0) (𝓝 (1 / r ^ 3)) := by
  simpa [regInvR3S2_of_ne_zero _ hr.ne'] using
    tendsto_erfQuot_div_pow_nhdsGT_zero tendsto_erfQuot2_atTop 3 hr

/-- Convergence `regInvR3S3 δ r → 1 / r ^ 3` as `δ → 0⁺` for fixed `r > 0`. -/
theorem tendsto_regInvR3S3_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ regInvR3S3 δ r) (𝓝[>] 0) (𝓝 (1 / r ^ 3)) := by
  simpa [regInvR3S3_of_ne_zero _ hr.ne'] using
    tendsto_erfQuot_div_pow_nhdsGT_zero tendsto_erfQuot3_atTop 3 hr

/-- Convergence `regInvR5 δ r → 1 / r ^ 5` as `δ → 0⁺` for fixed `r > 0`. -/
theorem tendsto_regInvR5_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ regInvR5 δ r) (𝓝[>] 0) (𝓝 (1 / r ^ 5)) := by
  simpa [regInvR5_of_ne_zero _ hr.ne'] using
    tendsto_erfQuot_div_pow_nhdsGT_zero tendsto_erfQuot4_atTop 5 hr

end RadialProfiles

/-! ### 3. Regularized 3D Laplace Single- and Double-Layer Kernels and Gradient Discrepancy -/

section LaplaceKernels

/-- Regularized 3D Laplace single-layer kernel
$G^\delta(y, x) = -\frac{\mathrm{regInvR1}(\delta, \|y - x\|)}{4\pi}$. -/
@[expose] def regLaplaceSingleKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(regInvR1 δ ‖y - x‖) / (4 * Real.pi)

/-- Definitional unfolding of `PaperLib.BoundaryElement.regLaplaceSingleKernel`. -/
theorem regLaplaceSingleKernel_def (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceSingleKernel δ y x = -(regInvR1 δ ‖y - x‖) / (4 * Real.pi) :=
  rfl

/-- Symmetry of the regularized 3D Laplace single-layer kernel under exchanging `y` and `x`. -/
theorem regLaplaceSingleKernel_comm (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceSingleKernel δ y x = regLaplaceSingleKernel δ x y := by
  rw [regLaplaceSingleKernel_def, regLaplaceSingleKernel_def, norm_sub_rev]

@[simp, grind =]
theorem regLaplaceSingleKernel_self (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceSingleKernel δ x x = -(4 / (3 * Real.pi * √Real.pi * δ)) := by
  rw [regLaplaceSingleKernel_def, sub_self, norm_zero, regInvR1_zero]
  ring

@[simp, grind =]
theorem regLaplaceSingleKernel_zero_reg (y x : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceSingleKernel 0 y x = 0 := by
  simp [regLaplaceSingleKernel_def]

/-- Bridge expressing `regLaplaceSingleKernel` away from the pole as a radial modulation of
`-TauCeti.newtonianKernel 3 (y - x)`. -/
theorem regLaplaceSingleKernel_eq_neg_newtonianKernel_mul (δ : ℝ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    regLaplaceSingleKernel δ y x = -TauCeti.newtonianKernel 3 (y - x) * erfQuot1 (‖y - x‖ / δ) := by
  have hne : ‖y - x‖ ≠ 0 := (norm_sub_pos_iff.mpr hyx).ne'
  rw [regLaplaceSingleKernel_def, regInvR1_of_ne_zero δ hne, TauCeti.newtonianKernel_three]
  ring

/-- Global $C^\infty$ smoothness of `y ↦ regLaplaceSingleKernel δ y x` on $\mathbb{R}^3$. -/
theorem contDiff_regLaplaceSingleKernel (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun y ↦ regLaplaceSingleKernel δ y x) := by
  rw [funext fun y ↦ regLaplaceSingleKernel_def δ y x]
  exact ((contDiff_regInvR1_norm_sub δ x).neg).div_const (4 * Real.pi)

@[fun_prop]
theorem continuous_regLaplaceSingleKernel (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun y ↦ regLaplaceSingleKernel δ y x) :=
  (contDiff_regLaplaceSingleKernel δ x).continuous

/-- Pointwise convergence of `regLaplaceSingleKernel δ y x` to `-TauCeti.newtonianKernel 3 (y - x)`
as `δ → 0⁺` away from the pole `y = x`. -/
theorem tendsto_regLaplaceSingleKernel_nhdsGT_zero {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : y ≠ x) :
    Tendsto (fun δ : ℝ ↦ regLaplaceSingleKernel δ y x) (𝓝[>] 0)
      (𝓝 (-TauCeti.newtonianKernel 3 (y - x))) := by
  have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
  have hlim := ((tendsto_regInvR1_nhdsGT_zero hpos).neg).div_const (4 * Real.pi)
  have hlim' : Tendsto (fun δ : ℝ ↦ regLaplaceSingleKernel δ y x) (𝓝[>] 0)
      (𝓝 (-(1 / ‖y - x‖) / (4 * Real.pi))) :=
    hlim.congr fun δ ↦ (regLaplaceSingleKernel_def δ y x).symm
  rwa [show -(1 / ‖y - x‖) / (4 * Real.pi) = -TauCeti.newtonianKernel 3 (y - x) by
    rw [TauCeti.newtonianKernel_three]; ring] at hlim'

/-- Regularized 3D Laplace double-layer kernel
$K^\delta(y, x, n) = \frac{\langle y - x, n \rangle}{4\pi}
\mathrm{regInvR3}_{s_2}(\delta, \|y - x\|)$ employing the $s_2$ smoothing factor. -/
@[expose] def regLaplaceDoubleKernel (δ : ℝ) (y x n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (⟪y - x, n⟫_ℝ / (4 * Real.pi)) * regInvR3S2 δ ‖y - x‖

/-- Definitional unfolding of `PaperLib.BoundaryElement.regLaplaceDoubleKernel`. -/
theorem regLaplaceDoubleKernel_def (δ : ℝ) (y x n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x n =
      (⟪y - x, n⟫_ℝ / (4 * Real.pi)) * regInvR3S2 δ ‖y - x‖ :=
  rfl

@[simp, grind =]
theorem regLaplaceDoubleKernel_self (δ : ℝ) (x n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ x x n = 0 := by
  simp [regLaplaceDoubleKernel_def]

@[simp, grind =]
theorem regLaplaceDoubleKernel_zero_normal (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x 0 = 0 := by
  simp [regLaplaceDoubleKernel_def]

@[simp, grind =]
theorem regLaplaceDoubleKernel_zero_reg (y x n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel 0 y x n = 0 := by
  simp [regLaplaceDoubleKernel_def]

/-- Skew-symmetry of `regLaplaceDoubleKernel` under exchanging target and source `y ↔ x`. -/
theorem regLaplaceDoubleKernel_swap (δ : ℝ) (y x n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x n = -regLaplaceDoubleKernel δ x y n := by
  rw [regLaplaceDoubleKernel_def, regLaplaceDoubleKernel_def, norm_sub_rev,
    ← neg_sub x y, inner_neg_left]
  ring

theorem regLaplaceDoubleKernel_add_normal (δ : ℝ) (y x n₁ n₂ : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x (n₁ + n₂) =
      regLaplaceDoubleKernel δ y x n₁ + regLaplaceDoubleKernel δ y x n₂ := by
  simp only [regLaplaceDoubleKernel_def, inner_add_right]
  ring

theorem regLaplaceDoubleKernel_smul_normal (δ c : ℝ) (y x n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x (c • n) = c * regLaplaceDoubleKernel δ y x n := by
  simp only [regLaplaceDoubleKernel_def, real_inner_smul_right]
  ring

/-- Bridge expressing `regLaplaceDoubleKernel` away from the pole as a radial modulation of the
directional Fréchet derivative of `-TauCeti.newtonianKernel 3`. -/
theorem regLaplaceDoubleKernel_eq_neg_fderiv_newtonianKernel_mul (δ : ℝ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) (n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x n =
      -(fderiv ℝ (fun z ↦ TauCeti.newtonianKernel 3 (z - x)) y n) *
        erfQuot2 (‖y - x‖ / δ) := by
  have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
  have hne : ‖y - x‖ ≠ 0 := hpos.ne'
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [regLaplaceDoubleKernel_def, regInvR3S2_of_ne_zero δ hne,
    TauCeti.fderiv_newtonianKernel_sub_apply 3 (by norm_num) y x n, hvol,
    show (-((3 : ℕ) : ℝ)) = (-3 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [Real.pi_ne_zero]

/-- Global $C^\infty$ smoothness of `y ↦ regLaplaceDoubleKernel δ y x n` on $\mathbb{R}^3$. -/
theorem contDiff_regLaplaceDoubleKernel (δ : ℝ) (x n : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun y ↦ regLaplaceDoubleKernel δ y x n) := by
  rw [funext fun y ↦ regLaplaceDoubleKernel_def δ y x n]
  exact (((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).div_const (4 * Real.pi)).mul
    (contDiff_regInvR3S2_norm_sub δ x)

@[fun_prop]
theorem continuous_regLaplaceDoubleKernel (δ : ℝ) (x n : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun y ↦ regLaplaceDoubleKernel δ y x n) :=
  (contDiff_regLaplaceDoubleKernel δ x n).continuous

/-- Away from `y = x`, `regLaplaceDoubleKernel` evaluates to the $s_2$-modulated singular
double-layer kernel. -/
theorem regLaplaceDoubleKernel_eq_of_ne (δ : ℝ) {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (n : EuclideanSpace ℝ (Fin 3)) :
    regLaplaceDoubleKernel δ y x n =
      (⟪y - x, n⟫_ℝ / (4 * Real.pi * ‖y - x‖ ^ 3)) * erfQuot2 (‖y - x‖ / δ) := by
  rw [regLaplaceDoubleKernel_def, regInvR3S2_of_ne_zero δ (norm_sub_pos_iff.mpr hyx).ne']
  ring

/-- Pointwise convergence of `regLaplaceDoubleKernel δ y x n` as `δ → 0⁺` away from `y = x`. -/
theorem tendsto_regLaplaceDoubleKernel_nhdsGT_zero {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : y ≠ x) (n : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun δ : ℝ ↦ regLaplaceDoubleKernel δ y x n) (𝓝[>] 0)
      (𝓝 ((⟪y - x, n⟫_ℝ / (4 * Real.pi)) / ‖y - x‖ ^ 3)) := by
  have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
  have hlim := (tendsto_regInvR3S2_nhdsGT_zero hpos).const_mul (⟪y - x, n⟫_ℝ / (4 * Real.pi))
  simpa [regLaplaceDoubleKernel_def, div_eq_mul_inv] using hlim

/-- Exact gradient of `z ↦ regLaplaceSingleKernel δ z x` at every point
`y : EuclideanSpace ℝ (Fin 3)`: the radial factor is `regInvR3S3` (using `s_3`),
not `regInvR3S2`. -/
theorem hasGradientAt_regLaplaceSingleKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z ↦ regLaplaceSingleKernel δ z x)
      ((regInvR3S3 δ ‖y - x‖ / (4 * Real.pi)) • (y - x)) y := by
  by_cases hyx : y = x
  · subst hyx
    have hdiff : DifferentiableAt ℝ (fun z ↦ regLaplaceSingleKernel δ z y) y :=
      ((contDiff_regLaplaceSingleKernel δ y).differentiable (by simp)).differentiableAt
    have hsym : ∀ v : EuclideanSpace ℝ (Fin 3),
        regLaplaceSingleKernel δ (y - v) y = regLaplaceSingleKernel δ (y + v) y := fun v ↦ by
      simp [regLaplaceSingleKernel_def, norm_neg]
    have hfd : fderiv ℝ (fun z ↦ regLaplaceSingleKernel δ z y) y = 0 := by
      ext v
      have h1 : HasDerivAt (fun t : ℝ ↦ regLaplaceSingleKernel δ (y + t • v) y)
          (fderiv ℝ (fun z ↦ regLaplaceSingleKernel δ z y) y v) 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        have hfd0 : HasFDerivAt (fun z ↦ regLaplaceSingleKernel δ z y)
            (fderiv ℝ (fun z ↦ regLaplaceSingleKernel δ z y) y) (y + (0 : ℝ) • v) := by
          convert hdiff.hasFDerivAt; simp
        exact hfd0.comp_hasDerivAt (0 : ℝ) hp
      have h2 : HasDerivAt (fun t : ℝ ↦ regLaplaceSingleKernel δ (y - t • v) y)
          (-(fderiv ℝ (fun z ↦ regLaplaceSingleKernel δ z y) y v)) 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ y - t • v) (-v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub y
        have hfd0 : HasFDerivAt (fun z ↦ regLaplaceSingleKernel δ z y)
            (fderiv ℝ (fun z ↦ regLaplaceSingleKernel δ z y) y) (y - (0 : ℝ) • v) := by
          convert hdiff.hasFDerivAt; simp
        exact (hfd0.comp_hasDerivAt (0 : ℝ) hp).congr_deriv (map_neg _ _)
      have heq : (fun t : ℝ ↦ regLaplaceSingleKernel δ (y - t • v) y) =
          fun t : ℝ ↦ regLaplaceSingleKernel δ (y + t • v) y := funext fun t ↦ hsym (t • v)
      rw [heq] at h2
      have hz := h1.unique h2
      simp only [zero_apply]
      linarith
    have hgr : gradient (fun z ↦ regLaplaceSingleKernel δ z y) y = 0 := by
      rw [gradient, hfd, map_zero]
    simpa [hgr] using hdiff.hasGradientAt
  · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have hnorm : HasFDerivAt (fun z ↦ ‖z - x‖) (‖y - x‖⁻¹ • innerSL ℝ (y - x)) y := by
      have hfd := (TauCeti.hasFDerivAt_norm_of_ne hne).comp y
        ((hasFDerivAt_id y).sub_const x)
      refine hfd.congr_fderiv ?_
      ext v
      simp
    have hcomp := ((hasDerivAt_regInvR1 δ ‖y - x‖).comp_hasFDerivAt y hnorm).const_mul
      (-(4 * Real.pi)⁻¹)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · dsimp
      rw [regLaplaceSingleKernel_def]
      ring
    · ext v
      have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      simp only [smul_apply, smul_eq_mul, toDual_apply_apply,
        real_inner_smul_left, innerSL_apply_apply]
      field_simp

/-- Closed-form gradient formula `gradient (fun z ↦ regLaplaceSingleKernel δ z x) y`. -/
theorem gradient_regLaplaceSingleKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun z ↦ regLaplaceSingleKernel δ z x) y =
      (regInvR3S3 δ ‖y - x‖ / (4 * Real.pi)) • (y - x) :=
  (hasGradientAt_regLaplaceSingleKernel δ y x).gradient

/-- Normal component of the actual gradient of `regLaplaceSingleKernel` in direction `n`. -/
theorem inner_gradient_regLaplaceSingleKernel (δ : ℝ) (y x n : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradient (fun z ↦ regLaplaceSingleKernel δ z x) y, n⟫_ℝ =
      (⟪y - x, n⟫_ℝ / (4 * Real.pi)) * regInvR3S3 δ ‖y - x‖ := by
  rw [gradient_regLaplaceSingleKernel, real_inner_smul_left]
  ring

/-- General regularized-gradient discrepancy: whenever `δ ≠ 0`, `‖y - x‖ = δ`, and
`⟪y - x, n⟫_ℝ ≠ 0`, the normal derivative of `regLaplaceSingleKernel` disagrees with the `s_2`
double-layer kernel `regLaplaceDoubleKernel`. -/
theorem inner_gradient_regLaplaceSingleKernel_ne_regLaplaceDoubleKernel {δ : ℝ}
    {y x n : EuclideanSpace ℝ (Fin 3)} (hr : ‖y - x‖ = δ) (hδ : δ ≠ 0)
    (hn : ⟪y - x, n⟫_ℝ ≠ 0) :
    ⟪gradient (fun z ↦ regLaplaceSingleKernel δ z x) y, n⟫_ℝ ≠
      regLaplaceDoubleKernel δ y x n := by
  rw [inner_gradient_regLaplaceSingleKernel, regLaplaceDoubleKernel_def,
    regInvR3S3_of_ne_zero δ (hr.symm ▸ hδ), regInvR3S2_of_ne_zero δ (hr.symm ▸ hδ),
    hr, div_self hδ]
  intro heq
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hδ3 : δ ^ 3 ≠ 0 := pow_ne_zero 3 hδ
  have hfactor : (⟪y - x, n⟫_ℝ / (4 * Real.pi)) / δ ^ 3 ≠ 0 := div_ne_zero (div_ne_zero hn hpi) hδ3
  have h23 : erfQuot3 1 = erfQuot2 1 := by
    have heq' : (⟪y - x, n⟫_ℝ / (4 * Real.pi)) / δ ^ 3 * erfQuot3 1 =
        (⟪y - x, n⟫_ℝ / (4 * Real.pi)) / δ ^ 3 * erfQuot2 1 := by
      calc (⟪y - x, n⟫_ℝ / (4 * Real.pi)) / δ ^ 3 * erfQuot3 1
          = (⟪y - x, n⟫_ℝ / (4 * Real.pi)) * (erfQuot3 1 / δ ^ 3) := by ring
        _ = (⟪y - x, n⟫_ℝ / (4 * Real.pi)) * (erfQuot2 1 / δ ^ 3) := heq
        _ = (⟪y - x, n⟫_ℝ / (4 * Real.pi)) / δ ^ 3 * erfQuot2 1 := by ring
    exact mul_left_cancel₀ hfactor heq'
  exact erfQuot2_one_lt_erfQuot3_one.ne h23.symm

/-- Concrete vector discrepancy witness showing that the actual gradient of `regLaplaceSingleKernel`
at `y = e₀`, `x = 0`, `δ = 1` differs from the `s_2`-modulated gradient vector. -/
private theorem gradient_regLaplaceSingleKernel_ne_s2_witness :
    gradient (fun z ↦ regLaplaceSingleKernel 1 z 0) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠
      (regInvR3S2 1 ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - 0‖ / (4 * Real.pi)) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one (0 : Fin 3)
  have he0_ne : e₀ ≠ 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).ne_zero (0 : Fin 3)
  rw [gradient_regLaplaceSingleKernel]
  intro h
  have h' : (regInvR3S3 1 ‖e₀ - 0‖ / (4 * Real.pi)) • (e₀ - 0) =
      (regInvR3S2 1 ‖e₀ - 0‖ / (4 * Real.pi)) • (e₀ - 0) := h
  have hsmul : regInvR3S3 1 ‖e₀ - 0‖ / (4 * Real.pi) =
      regInvR3S2 1 ‖e₀ - 0‖ / (4 * Real.pi) :=
    smul_left_injective ℝ (sub_ne_zero.mpr he0_ne) h'
  rw [sub_zero, he0_norm, regInvR3S3_of_ne_zero 1 one_ne_zero,
    regInvR3S2_of_ne_zero 1 one_ne_zero] at hsmul
  simp only [div_one, one_pow] at hsmul
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  exact erfQuot2_one_ne_erfQuot3_one ((div_left_inj₀ hpi).mp hsmul).symm

/-- Concrete scalar discrepancy witness showing that the normal derivative of
`regLaplaceSingleKernel` disagrees with `regLaplaceDoubleKernel` at `δ = 1`, `x = 0`,
`y = n = e₀`. -/
private theorem inner_gradient_regLaplaceSingleKernel_ne_regLaplaceDoubleKernel_witness :
    ⟪gradient (fun z ↦ regLaplaceSingleKernel 1 z 0) (EuclideanSpace.single 0 (1 : ℝ)),
        EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ ≠
      regLaplaceDoubleKernel 1 (EuclideanSpace.single 0 (1 : ℝ)) 0
        (EuclideanSpace.single 0 (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hr : ‖e₀ - 0‖ = 1 := by
    rw [sub_zero]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one (0 : Fin 3)
  have hn : ⟪e₀ - 0, e₀⟫_ℝ ≠ 0 := by
    rw [sub_zero, real_inner_self_eq_norm_sq,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one (0 : Fin 3)]
    norm_num
  exact inner_gradient_regLaplaceSingleKernel_ne_regLaplaceDoubleKernel hr one_ne_zero hn

end LaplaceKernels

/-! ### 4. Regularized 3D Stokeslet and Stresslet Kernels -/

section StokesKernels

/-- Unnormalized regularized 3D Stokeslet tensor acting on a force vector `f`:
$S^\delta(y, x) f = \mathrm{regInvR1}(\delta, \|y - x\|)\,f +
\mathrm{regInvR3}_{s_3}(\delta, \|y - x\|)\langle y - x, f \rangle (y - x)$. -/
@[expose]
def regStokesletTensor (δ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  regInvR1 δ ‖y - x‖ • f + (regInvR3S3 δ ‖y - x‖ * ⟪y - x, f⟫_ℝ) • (y - x)

/-- Viscosity-normalized regularized 3D Stokeslet velocity kernel:
$\mathcal{U}^{\mathrm{St},\delta}_{3,\mu}(y, x, f) = \frac{1}{8\pi\mu} S^\delta(y, x) f$. -/
@[expose] def regStokesletKernel (δ μ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (8 * Real.pi * μ)⁻¹ • regStokesletTensor δ y x f

/-- Definitional unfolding of `PaperLib.BoundaryElement.regStokesletTensor`. -/
theorem regStokesletTensor_def (δ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor δ y x f =
      regInvR1 δ ‖y - x‖ • f + (regInvR3S3 δ ‖y - x‖ * ⟪y - x, f⟫_ℝ) • (y - x) :=
  rfl

/-- Definitional unfolding of `PaperLib.BoundaryElement.regStokesletKernel`. -/
theorem regStokesletKernel_def (δ μ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ μ y x f = (8 * Real.pi * μ)⁻¹ • regStokesletTensor δ y x f :=
  rfl

/-- Recovering the unnormalized Stokeslet tensor `S^δ` from `regStokesletKernel` when `μ ≠ 0`. -/
theorem smul_regStokesletKernel_eq_tensor (δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (y x f : EuclideanSpace ℝ (Fin 3)) :
    (8 * Real.pi * μ) • regStokesletKernel δ μ y x f = regStokesletTensor δ y x f := by
  have hc : 8 * Real.pi * μ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hμ
  rw [regStokesletKernel_def, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Target–source symmetry of `regStokesletTensor`: $S^\delta(y, x) = S^\delta(x, y)$. -/
theorem regStokesletTensor_comm (δ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor δ y x f = regStokesletTensor δ x y f := by
  rw [regStokesletTensor_def, regStokesletTensor_def, norm_sub_rev,
    show x - y = -(y - x) by abel, inner_neg_left, smul_neg, mul_neg, neg_smul, neg_neg]

/-- Target–source symmetry of `regStokesletKernel`. -/
theorem regStokesletKernel_comm (δ μ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ μ y x f = regStokesletKernel δ μ x y f := by
  rw [regStokesletKernel_def, regStokesletKernel_def, regStokesletTensor_comm]

@[simp, grind =]
theorem regStokesletTensor_self (δ : ℝ) (x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor δ x x f = (16 / (3 * √Real.pi * δ)) • f := by
  simp [regStokesletTensor_def]

@[simp, grind =]
theorem regStokesletKernel_self (δ μ : ℝ) (x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ μ x x f = (2 / (3 * Real.pi * √Real.pi * μ * δ)) • f := by
  rw [regStokesletKernel_def, regStokesletTensor_self, smul_smul]
  refine congrArg (· • f) ?_
  by_cases hμ : μ = 0
  · simp [hμ]
  · by_cases hδ : δ = 0
    · simp [hδ]
    · field_simp [Real.pi_ne_zero]; ring

@[simp, grind =]
theorem regStokesletTensor_zero_force (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor δ y x 0 = 0 := by
  simp [regStokesletTensor_def]

@[simp, grind =]
theorem regStokesletKernel_zero_force (δ μ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ μ y x 0 = 0 := by
  simp [regStokesletKernel_def]

@[simp, grind =]
theorem regStokesletTensor_zero_reg (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor 0 y x f = 0 := by
  simp [regStokesletTensor_def]

@[simp, grind =]
theorem regStokesletKernel_zero_reg (μ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel 0 μ y x f = 0 := by
  simp [regStokesletKernel_def]

@[simp, grind =]
theorem regStokesletKernel_zero_visc (δ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ 0 y x f = 0 := by
  simp [regStokesletKernel_def]

theorem regStokesletTensor_add_force (δ : ℝ) (y x f₁ f₂ : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor δ y x (f₁ + f₂) =
      regStokesletTensor δ y x f₁ + regStokesletTensor δ y x f₂ := by
  simp only [regStokesletTensor_def, inner_add_right, smul_add, mul_add, add_smul]
  abel

theorem regStokesletTensor_smul_force (δ c : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletTensor δ y x (c • f) = c • regStokesletTensor δ y x f := by
  rw [regStokesletTensor_def, regStokesletTensor_def, real_inner_smul_right, smul_add,
    smul_comm c (regInvR1 δ ‖y - x‖) f, smul_smul, smul_smul]
  exact congrArg (_ + ·) (congrArg (· • (y - x)) (by ring))

theorem regStokesletKernel_add_force (δ μ : ℝ) (y x f₁ f₂ : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ μ y x (f₁ + f₂) =
      regStokesletKernel δ μ y x f₁ + regStokesletKernel δ μ y x f₂ := by
  simp only [regStokesletKernel_def, regStokesletTensor_add_force, smul_add]

theorem regStokesletKernel_smul_force (δ μ c : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) :
    regStokesletKernel δ μ y x (c • f) = c • regStokesletKernel δ μ y x f := by
  rw [regStokesletKernel_def, regStokesletKernel_def, regStokesletTensor_smul_force, smul_comm]

/-- Self-adjointness of `regStokesletTensor δ y x` with respect to the Euclidean inner product. -/
theorem regStokesletTensor_inner_symm (δ : ℝ) (y x f g : EuclideanSpace ℝ (Fin 3)) :
    ⟪regStokesletTensor δ y x f, g⟫_ℝ = ⟪f, regStokesletTensor δ y x g⟫_ℝ := by
  simp only [regStokesletTensor_def, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm f (y - x)]
  ring

/-- Self-adjointness of `regStokesletKernel δ μ y x` with respect to the Euclidean inner product. -/
theorem regStokesletKernel_inner_symm (δ μ : ℝ) (y x f g : EuclideanSpace ℝ (Fin 3)) :
    ⟪regStokesletKernel δ μ y x f, g⟫_ℝ = ⟪f, regStokesletKernel δ μ y x g⟫_ℝ := by
  simp only [regStokesletKernel_def, real_inner_smul_left, real_inner_smul_right,
    regStokesletTensor_inner_symm]

/-- Coordinate expansion of `regStokesletTensor` matching
$S^\delta_{ij}(y, x) = \delta_{ij} s_1(r/\delta)/r + \hat{y}_i \hat{y}_j s_3(r/\delta)/r^3$. -/
theorem regStokesletTensor_apply_coord (δ : ℝ) (y x f : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    regStokesletTensor δ y x f i =
      ∑ j : Fin 3,
        ((if i = j then regInvR1 δ ‖y - x‖ else 0) +
          (y i - x i) * (y j - x j) * regInvR3S3 δ ‖y - x‖) * f j := by
  rw [regStokesletTensor_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, PiLp.sub_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Global $C^\infty$ smoothness of `y ↦ regStokesletTensor δ y x f` on $\mathbb{R}^3$. -/
theorem contDiff_regStokesletTensor (δ : ℝ) (x f : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun y ↦ regStokesletTensor δ y x f) := by
  rw [funext fun y ↦ regStokesletTensor_def δ y x f]
  have h1 := (contDiff_regInvR1_norm_sub δ x).smul (contDiff_const (c := f))
  have hsub : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - x) :=
    contDiff_id.sub (contDiff_const (c := x))
  have h2 := ((contDiff_regInvR3S3_norm_sub δ x).mul
    (hsub.inner ℝ (contDiff_const (c := f)))).smul hsub
  exact h1.add h2

/-- Global $C^\infty$ smoothness of `y ↦ regStokesletKernel δ μ y x f` on $\mathbb{R}^3$. -/
theorem contDiff_regStokesletKernel (δ μ : ℝ) (x f : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun y ↦ regStokesletKernel δ μ y x f) := by
  rw [funext fun y ↦ regStokesletKernel_def δ μ y x f]
  exact (contDiff_regStokesletTensor δ x f).const_smul _

@[fun_prop]
theorem continuous_regStokesletKernel (δ μ : ℝ) (x f : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun y ↦ regStokesletKernel δ μ y x f) :=
  (contDiff_regStokesletKernel δ μ x f).continuous

/-- Convergence of the unnormalized regularized Stokeslet tensor `regStokesletTensor δ y x f` to
`8 * π * μ • TauCeti.PDE.stokesletVel 3 μ f (y - x)` as `δ → 0⁺` away from `y = x`. -/
theorem tendsto_regStokesletTensor_nhdsGT_zero {μ : ℝ} (hμ : μ ≠ 0)
    {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) (f : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun δ : ℝ ↦ regStokesletTensor δ y x f) (𝓝[>] 0)
      (𝓝 ((8 * Real.pi * μ) • TauCeti.PDE.stokesletVel 3 μ f (y - x))) := by
  have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
  have h1 : Tendsto (fun δ : ℝ ↦ regInvR1 δ ‖y - x‖ • f) (𝓝[>] 0) (𝓝 ((1 / ‖y - x‖) • f)) :=
    (tendsto_regInvR1_nhdsGT_zero hpos).smul_const f
  have h2 : Tendsto (fun δ : ℝ ↦ (regInvR3S3 δ ‖y - x‖ * ⟪y - x, f⟫_ℝ) • (y - x))
      (𝓝[>] 0) (𝓝 (((1 / ‖y - x‖ ^ 3) * ⟪y - x, f⟫_ℝ) • (y - x))) :=
    ((tendsto_regInvR3S3_nhdsGT_zero hpos).mul_const _).smul_const (y - x)
  have hsum := h1.add h2
  have hc : 8 * Real.pi * μ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hμ
  have hst : (1 / ‖y - x‖) • f + ((1 / ‖y - x‖ ^ 3) * ⟪y - x, f⟫_ℝ) • (y - x) =
      (8 * Real.pi * μ) • TauCeti.PDE.stokesletVel 3 μ f (y - x) := by
    rw [TauCeti.PDE.stokesletVel_three, smul_smul, mul_inv_cancel₀ hc, one_smul, one_div,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      one_div]
  rwa [hst] at hsum

/-- Convergence of `regStokesletKernel δ μ y x f` to `TauCeti.PDE.stokesletVel 3 μ f (y - x)`
as `δ → 0⁺` away from `y = x`. -/
theorem tendsto_regStokesletKernel_nhdsGT_zero (μ : ℝ) {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : y ≠ x) (f : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun δ : ℝ ↦ regStokesletKernel δ μ y x f) (𝓝[>] 0)
      (𝓝 (TauCeti.PDE.stokesletVel 3 μ f (y - x))) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [regStokesletKernel_zero_visc, TauCeti.PDE.stokesletVel_three, mul_zero, inv_zero,
      zero_smul]
    exact tendsto_const_nhds
  · have hc : 8 * Real.pi * μ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hμ
    have h := (tendsto_regStokesletTensor_nhdsGT_zero hμ hyx f).const_smul (8 * Real.pi * μ)⁻¹
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    exact h.congr fun δ ↦ (regStokesletKernel_def δ μ y x f).symm

/-- Regularized 3D Stokes stresslet contraction kernel
$u \cdot T^\delta(y, x) \cdot n = -6 \langle y - x, u \rangle \langle y - x, n \rangle
\,\mathrm{regInvR5}(\delta, \|y - x\|)\,(y - x)$. -/
@[expose] def regStressletKernel (δ : ℝ) (y x u n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ * regInvR5 δ ‖y - x‖) • (y - x)

/-- Definitional unfolding of `PaperLib.BoundaryElement.regStressletKernel`. -/
theorem regStressletKernel_def (δ : ℝ) (y x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u n =
      (-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ * regInvR5 δ ‖y - x‖) • (y - x) :=
  rfl

@[simp, grind =]
theorem regStressletKernel_self (δ : ℝ) (x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ x x u n = 0 := by
  simp [regStressletKernel_def]

@[simp, grind =]
theorem regStressletKernel_zero_left (δ : ℝ) (y x n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x 0 n = 0 := by
  simp [regStressletKernel_def]

@[simp, grind =]
theorem regStressletKernel_zero_right (δ : ℝ) (y x u : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u 0 = 0 := by
  simp [regStressletKernel_def]

@[simp, grind =]
theorem regStressletKernel_zero_reg (y x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel 0 y x u n = 0 := by
  simp [regStressletKernel_def]

/-- Skew-symmetry of `regStressletKernel` under exchanging target and source `y ↔ x`. -/
theorem regStressletKernel_swap_pts (δ : ℝ) (y x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u n = -regStressletKernel δ x y u n := by
  rw [regStressletKernel_def, regStressletKernel_def, show x - y = -(y - x) by abel,
    norm_neg, inner_neg_left, inner_neg_left, smul_neg, neg_neg]
  refine congrArg (fun a : ℝ ↦ a • (y - x)) ?_
  ring

/-- Symmetry of `regStressletKernel` in the two contraction vectors `(u, n)`. -/
theorem regStressletKernel_swap_dirs (δ : ℝ) (y x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u n = regStressletKernel δ y x n u := by
  rw [regStressletKernel_def, regStressletKernel_def]
  refine congrArg (· • (y - x)) ?_
  ring

theorem regStressletKernel_add_left (δ : ℝ) (y x u₁ u₂ n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x (u₁ + u₂) n =
      regStressletKernel δ y x u₁ n + regStressletKernel δ y x u₂ n := by
  rw [regStressletKernel_def, regStressletKernel_def, regStressletKernel_def,
    inner_add_right, ← add_smul]
  refine congrArg (· • (y - x)) ?_
  ring

theorem regStressletKernel_smul_left (δ c : ℝ) (y x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x (c • u) n = c • regStressletKernel δ y x u n := by
  simp only [regStressletKernel_def, real_inner_smul_right, smul_smul]
  refine congrArg (· • (y - x)) ?_
  ring

theorem regStressletKernel_add_right (δ : ℝ) (y x u n₁ n₂ : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u (n₁ + n₂) =
      regStressletKernel δ y x u n₁ + regStressletKernel δ y x u n₂ := by
  rw [regStressletKernel_swap_dirs, regStressletKernel_add_left,
    regStressletKernel_swap_dirs δ y x n₁ u, regStressletKernel_swap_dirs δ y x n₂ u]

theorem regStressletKernel_smul_right (δ c : ℝ) (y x u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u (c • n) = c • regStressletKernel δ y x u n := by
  rw [regStressletKernel_swap_dirs, regStressletKernel_smul_left, regStressletKernel_swap_dirs]

/-- Away from `y = x`, `regStressletKernel` evaluates to the $s_4$-modulated singular stresslet
contraction. -/
theorem regStressletKernel_eq_of_ne (δ : ℝ) {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (u n : EuclideanSpace ℝ (Fin 3)) :
    regStressletKernel δ y x u n =
      (-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ * erfQuot4 (‖y - x‖ / δ) / ‖y - x‖ ^ 5) • (y - x) := by
  rw [regStressletKernel_def, regInvR5_of_ne_zero δ (norm_sub_pos_iff.mpr hyx).ne']
  refine congrArg (· • (y - x)) ?_
  ring

/-- Global $C^\infty$ smoothness of `y ↦ regStressletKernel δ y x u n` on $\mathbb{R}^3$. -/
theorem contDiff_regStressletKernel (δ : ℝ) (x u n : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun y ↦ regStressletKernel δ y x u n) := by
  rw [funext fun y ↦ regStressletKernel_def δ y x u n]
  have hsub : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - x) :=
    contDiff_id.sub (contDiff_const (c := x))
  have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      -6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ * regInvR5 δ ‖y - x‖) :=
    (((contDiff_const.mul (hsub.inner ℝ (contDiff_const (c := u)))).mul
      (hsub.inner ℝ (contDiff_const (c := n)))).mul (contDiff_regInvR5_norm_sub δ x))
  exact h1.smul hsub

@[fun_prop]
theorem continuous_regStressletKernel (δ : ℝ) (x u n : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun y ↦ regStressletKernel δ y x u n) :=
  (contDiff_regStressletKernel δ x u n).continuous

/-- Pointwise convergence of `regStressletKernel δ y x u n` to the singular Stokes stresslet
contraction as `δ → 0⁺` away from `y = x`. -/
theorem tendsto_regStressletKernel_nhdsGT_zero {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (u n : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun δ : ℝ ↦ regStressletKernel δ y x u n) (𝓝[>] 0)
      (𝓝 ((-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ / ‖y - x‖ ^ 5) • (y - x))) := by
  have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
  have hlim := ((tendsto_regInvR5_nhdsGT_zero hpos).const_mul
    (-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ)).smul_const (y - x)
  rw [show ((-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ) * (1 / ‖y - x‖ ^ 5)) • (y - x) =
      (-6 * ⟪y - x, u⟫_ℝ * ⟪y - x, n⟫_ℝ / ‖y - x‖ ^ 5) • (y - x) by
    refine congrArg (· • (y - x)) ?_; ring] at hlim
  exact hlim.congr fun δ ↦ by simp [regStressletKernel_def, mul_assoc]

end StokesKernels

end PaperLib.BoundaryElement
