/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuarticDissipative.FlowVariational
public import PaperLib.Analysis.ODE.QuarticDissipative.StepReformulation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Quartic Dissipative Flow: Sharp Single-Period Hessian Bounds and Counterexamples

Sharp first- and second-order sensitivity estimates for the single-period affine-input quartic
dissipative ODE flow `ODE.quarticDissipativeFlow` and explicit counterexamples to the unsharp
bounds obtained by reversing the direction of the integrating factor inequality, all proved under
standard Lean axioms:

1. **Explicit sharp and literature Hessian bounds**: `ODE.quarticSharpHessianBound`
   (`M_Δ^sharp`), `ODE.quarticPaperHessianBound`, `ODE.quarticSharpUniformHessianBound`
   (`C_Δ^sharp`), and `ODE.quarticPaperUniformHessianBound`.
2. **Single-period integrating-factor estimates**: strict positivity and exponential decay of the
   state sensitivity `J₁(s)`, positivity/nonnegativity and exponential saturation of the input
   sensitivity `J₂(s)`, Euclidean Jacobian norm bound `‖J(s)‖^2 ≤ 1 + (r / K₁)^2`, and the sharp
   single-period Hessian operator-norm bound `‖H(Δ)‖ ≤ quarticSharpHessianBound K₄ K₁ r Δ Tmax`.
3. **Counterexample and non-vacuity witnesses**:
   `ODE.exists_quarticPaperHessianBound_counterexample` showing the exact integer tuple
   `(K₄, K₁, K₀', r, Δ, T₀, ι, Tmax) = (1, 4, 1, 4, 1, 1, 1, 200)` violates both
   `ODE.quarticPaperHessianBound` and `ODE.quarticPaperUniformHessianBound`, and
   `ODE.quarticSharpHessian_nonvacuity_witness`.

## Main declarations

* `ODE.quarticSharpHessianBound`, `ODE.quarticPaperHessianBound`,
  `ODE.quarticSharpUniformHessianBound`, `ODE.quarticPaperUniformHessianBound`
* `ODE.fderiv_quarticDissipativeFlow_single_zero_pos`,
  `ODE.fderiv_quarticDissipativeFlow_single_zero_le_exp`,
  `ODE.exp_le_fderiv_quarticDissipativeFlow_single_zero`,
  `ODE.fderiv_quarticDissipativeFlow_single_one_nonneg`,
  `ODE.fderiv_quarticDissipativeFlow_single_one_pos`,
  `ODE.fderiv_quarticDissipativeFlow_single_one_le`,
  `ODE.norm_sq_fderiv_quarticDissipativeFlow_le`,
  `ODE.norm_fderiv_fderiv_quarticDissipativeFlow_le`,
  `ODE.norm_fderiv_fderiv_quarticDissipativeFlow_le_of_nonneg_rhs`
* `ODE.exists_quarticPaperHessianBound_counterexample`,
  `ODE.quarticSharpHessian_nonvacuity_witness`

## Formalization notes

See `ODE.exists_quarticPaperHessianBound_counterexample` for the refutation of the unsharp bounds
`ODE.quarticPaperHessianBound` and `ODE.quarticPaperUniformHessianBound`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Explicit Sharp and Literature Hessian Bounds -/

section BoundDefinitions

/-- Sharp single-period Hessian operator-norm bound
`M_Δ^sharp = (12 * K₄ * Tmax^2 / K₁) * (1 + (r / K₁)^2) * (1 - exp(-K₁ * Δ))`. -/
def quarticSharpHessianBound (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  (12 * K₄ * Tmax ^ 2 / K₁) * (1 + (r / K₁) ^ 2) * (1 - Real.exp (-K₁ * Δ))

/-- Definitional unfolding of `ODE.quarticSharpHessianBound`. -/
@[simp] theorem quarticSharpHessianBound_def (K₄ K₁ r Δ Tmax : ℝ) :
    quarticSharpHessianBound K₄ K₁ r Δ Tmax =
      (12 * K₄ * Tmax ^ 2 / K₁) * (1 + (r / K₁) ^ 2) * (1 - Real.exp (-K₁ * Δ)) := by
  rfl

/-- Nonnegativity of `ODE.quarticSharpHessianBound` for `0 ≤ K₄`, `0 < K₁`, `0 ≤ Δ`. -/
theorem quarticSharpHessianBound_nonneg {K₄ K₁ r Δ Tmax : ℝ} (hK₄ : 0 ≤ K₄) (hK₁ : 0 < K₁)
    (hΔ : 0 ≤ Δ) :
    0 ≤ quarticSharpHessianBound K₄ K₁ r Δ Tmax := by
  rw [quarticSharpHessianBound_def]
  have hexp : Real.exp (-K₁ * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ 12 * K₄ * Tmax ^ 2 / K₁ := by positivity
  have h2 : 0 ≤ 1 + (r / K₁) ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hexp)

/-- Monotonicity of `ODE.quarticSharpHessianBound` in step length `Δ`. -/
theorem quarticSharpHessianBound_mono {K₄ K₁ r Δ₁ Δ₂ Tmax : ℝ} (hK₄ : 0 ≤ K₄) (hK₁ : 0 < K₁)
    (hΔ : Δ₁ ≤ Δ₂) :
    quarticSharpHessianBound K₄ K₁ r Δ₁ Tmax ≤ quarticSharpHessianBound K₄ K₁ r Δ₂ Tmax := by
  rw [quarticSharpHessianBound_def, quarticSharpHessianBound_def]
  have hexp : Real.exp (-K₁ * Δ₂) ≤ Real.exp (-K₁ * Δ₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hfac : 0 ≤ (12 * K₄ * Tmax ^ 2 / K₁) * (1 + (r / K₁) ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) hfac

/-- Unsharp single-period Hessian formula using `κ_under = K₁ + 4 * K₄ * Tmax^3` in place of
`K₁`, recorded for counterexample comparison. -/
def quarticPaperHessianBound (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  let κ := K₁ + 4 * K₄ * Tmax ^ 3
  (12 * K₄ * Tmax ^ 2 / κ) * (1 + (r / K₁) ^ 2) * (1 - Real.exp (-κ * Δ))

/-- Definitional unfolding of `ODE.quarticPaperHessianBound`. -/
@[simp] theorem quarticPaperHessianBound_def (K₄ K₁ r Δ Tmax : ℝ) :
    quarticPaperHessianBound K₄ K₁ r Δ Tmax =
      (12 * K₄ * Tmax ^ 2 / (K₁ + 4 * K₄ * Tmax ^ 3)) *
        (1 + (r / K₁) ^ 2) * (1 - Real.exp (-(K₁ + 4 * K₄ * Tmax ^ 3) * Δ)) := by
  rfl

/-- Sharp uniform multi-step Hessian operator-norm bound
`C_Δ^sharp = M_Δ^sharp + M_Δ^sharp * (1 + r / K₁)^2 / (1 - exp(-K₁ * Δ))`. -/
def quarticSharpUniformHessianBound (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  let M := quarticSharpHessianBound K₄ K₁ r Δ Tmax
  M + M * (1 + r / K₁) ^ 2 / (1 - Real.exp (-K₁ * Δ))

/-- Definitional unfolding of `ODE.quarticSharpUniformHessianBound`. -/
@[simp] theorem quarticSharpUniformHessianBound_def (K₄ K₁ r Δ Tmax : ℝ) :
    quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax =
      quarticSharpHessianBound K₄ K₁ r Δ Tmax +
        quarticSharpHessianBound K₄ K₁ r Δ Tmax * (1 + r / K₁) ^ 2 /
          (1 - Real.exp (-K₁ * Δ)) := by
  rfl

/-- Nonnegativity of `ODE.quarticSharpUniformHessianBound` for `0 ≤ K₄`, `0 < K₁`, `0 ≤ Δ`. -/
theorem quarticSharpUniformHessianBound_nonneg {K₄ K₁ r Δ Tmax : ℝ} (hK₄ : 0 ≤ K₄)
    (hK₁ : 0 < K₁) (hΔ : 0 ≤ Δ) :
    0 ≤ quarticSharpUniformHessianBound K₄ K₁ r Δ Tmax := by
  rw [quarticSharpUniformHessianBound_def]
  have hM := quarticSharpHessianBound_nonneg (r := r) (Tmax := Tmax) hK₄ hK₁ hΔ
  have hden : 0 ≤ 1 - Real.exp (-K₁ * Δ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  positivity

/-- Unsharp uniform multi-step Hessian formula built from `ODE.quarticPaperHessianBound`,
recorded for counterexample comparison. -/
def quarticPaperUniformHessianBound (K₄ K₁ r Δ Tmax : ℝ) : ℝ :=
  let M := quarticPaperHessianBound K₄ K₁ r Δ Tmax
  M + M * (1 + r / K₁) ^ 2 / (1 - Real.exp (-K₁ * Δ))

/-- Definitional unfolding of `ODE.quarticPaperUniformHessianBound`. -/
@[simp] theorem quarticPaperUniformHessianBound_def (K₄ K₁ r Δ Tmax : ℝ) :
    quarticPaperUniformHessianBound K₄ K₁ r Δ Tmax =
      quarticPaperHessianBound K₄ K₁ r Δ Tmax +
        quarticPaperHessianBound K₄ K₁ r Δ Tmax * (1 + r / K₁) ^ 2 /
          (1 - Real.exp (-K₁ * Δ)) := by
  rfl

end BoundDefinitions

/-! ### 2. Single-Period Sensitivity and Sharp Hessian Bounds -/

section SinglePeriodBounds

private noncomputable def quarticSolFn (K₄ K₁ K₀' r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  quarticDissipativeFlow K₄ K₁ K₀' r t (x₀ 0) (x₀ 1)

private noncomputable def quarticJacFn (K₄ K₁ K₀' r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
    quarticDissipativeFlow K₄ K₁ K₀' r t (z 0) (z 1)) x₀

private noncomputable def quarticHessFn (K₄ K₁ K₀' r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r t (z 0) (z 1)) y) x₀

private noncomputable def quarticRateFn (K₄ K₁ K₀' r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : ℝ :=
  K₁ + 4 * K₄ * quarticSolFn K₄ K₁ K₀' r x₀ (max u 0) ^ 3

private noncomputable def quarticIntFactor (K₄ K₁ K₀' r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, quarticRateFn K₄ K₁ K₀' r x₀ u

private lemma continuousOn_quarticSolFn {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    ContinuousOn (quarticSolFn K₄ K₁ K₀' r x₀) (Ici 0) := by
  intro _ ht
  exact (hasDerivAt_quarticDissipativeFlow hK₄ hK₀ K₁ hT₀ ht).continuousAt.continuousWithinAt

private lemma continuous_quarticRateFn {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    Continuous (quarticRateFn K₄ K₁ K₀' r x₀) := by
  have hcomp : Continuous (fun u : ℝ ↦ quarticSolFn K₄ K₁ K₀' r x₀ (max u 0)) :=
    (continuousOn_quarticSolFn hK₄ hK₀ hT₀).comp_continuous
      (continuous_id.max continuous_const) (fun u ↦ le_max_right u 0)
  change Continuous (fun u : ℝ ↦ K₁ + 4 * K₄ * quarticSolFn K₄ K₁ K₀' r x₀ (max u 0) ^ 3)
  fun_prop

private lemma continuousOn_quarticJacFn {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    ContinuousOn (quarticJacFn K₄ K₁ K₀' r x₀) (Ici 0) := fun _ ht ↦
  (hasDerivAt_fderiv_quarticDissipativeFlow hK₄ hK₀ hT₀ ht).continuousAt.continuousWithinAt

private lemma continuousOn_quarticHessFn {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    ContinuousOn (quarticHessFn K₄ K₁ K₀' r x₀) (Ici 0) := fun _ ht ↦
  (hasDerivAt_fderiv_fderiv_quarticDissipativeFlow hK₄ hK₀ hT₀ ht).continuousAt.continuousWithinAt

private lemma hasDerivAt_quarticIntFactor {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (t : ℝ) :
    HasDerivAt (quarticIntFactor K₄ K₁ K₀' r x₀) (quarticRateFn K₄ K₁ K₀' r x₀ t) t := by
  have hc := continuous_quarticRateFn hK₄ hK₀ hT₀
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma continuous_quarticIntFactor {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    Continuous (quarticIntFactor K₄ K₁ K₀' r x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_quarticIntFactor hK₄ hK₀ hT₀ t).continuousAt

private lemma quarticIntFactor_zero (K₄ K₁ K₀' r : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    quarticIntFactor K₄ K₁ K₀' r x₀ 0 = 0 := by
  simp [quarticIntFactor]

private lemma quarticRateFn_of_nonneg (K₄ K₁ K₀' r : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) :
    quarticRateFn K₄ K₁ K₀' r x₀ t =
      K₁ + 4 * K₄ * quarticSolFn K₄ K₁ K₀' r x₀ t ^ 3 := by
  simp [quarticRateFn, max_eq_left ht]

private lemma quarticIntFactor_sub_ge {K₄ K₁ K₀' r t s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0)
    (ht : 0 ≤ t) (hts : t ≤ s)
    (hnonneg : ∀ u ∈ Icc 0 s, 0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1)) :
    K₁ * (s - t) ≤
      quarticIntFactor K₄ K₁ K₀' r x₀ s - quarticIntFactor K₄ K₁ K₀' r x₀ t := by
  have hc := continuous_quarticRateFn hK₄ hK₀ hT₀
  dsimp only [quarticIntFactor]
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable 0 t)]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hts
    (intervalIntegrable_const (c := K₁)) (hc.intervalIntegrable t s) fun u hu ↦ by
    have hu0 : 0 ≤ u := ht.trans hu.1
    rw [quarticRateFn_of_nonneg K₄ K₁ K₀' r x₀ hu0]
    have hTu : 0 ≤ quarticSolFn K₄ K₁ K₀' r x₀ u := hnonneg u ⟨hu0, hu.2⟩
    have hpow : 0 ≤ 4 * K₄ * quarticSolFn K₄ K₁ K₀' r x₀ u ^ 3 := by positivity
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma quarticIntFactor_sub_le {K₄ K₁ K₀' r t s Tmax : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0)
    (ht : 0 ≤ t) (hts : t ≤ s)
    (hle : ∀ u ∈ Icc 0 s, quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) :
    quarticIntFactor K₄ K₁ K₀' r x₀ s - quarticIntFactor K₄ K₁ K₀' r x₀ t ≤
      (K₁ + 4 * K₄ * Tmax ^ 3) * (s - t) := by
  have hc := continuous_quarticRateFn hK₄ hK₀ hT₀
  dsimp only [quarticIntFactor]
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable 0 t)]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hts
    (hc.intervalIntegrable t s) (intervalIntegrable_const (c := K₁ + 4 * K₄ * Tmax ^ 3))
    fun u hu ↦ by
    have hu0 : 0 ≤ u := ht.trans hu.1
    rw [quarticRateFn_of_nonneg K₄ K₁ K₀' r x₀ hu0]
    have hTu : quarticSolFn K₄ K₁ K₀' r x₀ u ≤ Tmax := hle u ⟨hu0, hu.2⟩
    have hpow : quarticSolFn K₄ K₁ K₀' r x₀ u ^ 3 ≤ Tmax ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd 3)).monotone hTu
    have h4 : 4 * K₄ * quarticSolFn K₄ K₁ K₀' r x₀ u ^ 3 ≤ 4 * K₄ * Tmax ^ 3 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma fderiv_quarticDissipativeFlow_single_zero_eq_exp {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      Real.exp (-quarticIntFactor K₄ K₁ K₀' r x₀ s) := by
  let μ := quarticIntFactor K₄ K₁ K₀' r x₀
  let J₁ : ℝ → ℝ := fun t ↦ quarticJacFn K₄ K₁ K₀' r x₀ t (EuclideanSpace.single 0 1)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (μ t) * J₁ t
  have hμ_cont : Continuous μ := continuous_quarticIntFactor hK₄ hK₀ hT₀
  have hφ_cont : ContinuousOn φ (Icc 0 s) :=
    hμ_cont.rexp.continuousOn.mul (((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn
      (continuousOn_quarticJacFn hK₄ hK₀ hT₀)).mono Icc_subset_Ici_self)
  have hφ_deriv : ∀ t ∈ Ioo 0 s, HasDerivAt φ 0 t := fun t ht ↦ by
    have hμd := hasDerivAt_quarticIntFactor hK₄ hK₀ hT₀ t
    have hJd := hasDerivAt_fderiv_quarticDissipativeFlow_single_zero hK₄ hK₀ hT₀ ht.1.le
    refine (hμd.exp.mul hJd).congr_deriv ?_
    rw [quarticRateFn_of_nonneg K₄ K₁ K₀' r x₀ ht.1.le]
    dsimp [quarticSolFn, J₁, quarticJacFn]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hφ_cont hφ_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hφ0 : φ 0 = 1 := by
    dsimp [φ, J₁, quarticJacFn, μ]
    rw [quarticIntFactor_zero, fderiv_quarticDissipativeFlow_zero_single_zero hK₄ hK₀ hT₀]
    simp
  have hφs : φ s = 1 := by linarith
  have hexp : Real.exp (μ s) * J₁ s = 1 := hφs
  calc J₁ s = Real.exp (-μ s) * (Real.exp (μ s) * J₁ s) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-μ s) := by rw [hexp, mul_one]

/-- Strict positivity `0 < ∂_{T₀} T(s)` for all `s ≥ 0` on the admissible domain. -/
theorem fderiv_quarticDissipativeFlow_single_zero_pos {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    0 < fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [fderiv_quarticDissipativeFlow_single_zero_eq_exp hK₄ hK₀ hT₀ hs]
  exact Real.exp_pos _

/-- Upper exponential decay bound `∂_{T₀} T(s) ≤ exp(-K₁ * s)` when `0 ≤ T(u)` on `[0, s]`. -/
theorem fderiv_quarticDissipativeFlow_single_zero_le_exp {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s)
    (hnonneg : ∀ u ∈ Icc 0 s, 0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≤ Real.exp (-K₁ * s) := by
  rw [fderiv_quarticDissipativeFlow_single_zero_eq_exp hK₄ hK₀ hT₀ hs, Real.exp_le_exp]
  have hge := quarticIntFactor_sub_ge hK₄ hK₀ hT₀ le_rfl hs hnonneg
  rw [quarticIntFactor_zero, sub_zero, sub_zero] at hge
  linarith

/-- Lower exponential bound `exp(-(K₁ + 4 * K₄ * Tmax^3) * s) ≤ ∂_{T₀} T(s)` when `T(u) ≤ Tmax`
on `[0, s]`. -/
theorem exp_le_fderiv_quarticDissipativeFlow_single_zero {K₄ K₁ K₀' r s Tmax : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s)
    (hle : ∀ u ∈ Icc 0 s, quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) :
    Real.exp (-(K₁ + 4 * K₄ * Tmax ^ 3) * s) ≤
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [fderiv_quarticDissipativeFlow_single_zero_eq_exp hK₄ hK₀ hT₀ hs, Real.exp_le_exp]
  have hup := quarticIntFactor_sub_le hK₄ hK₀ hT₀ le_rfl hs hle
  rw [quarticIntFactor_zero, sub_zero, sub_zero] at hup
  linarith

private lemma fderiv_quarticDissipativeFlow_single_one_eq_integral {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      Real.exp (-quarticIntFactor K₄ K₁ K₀' r x₀ s) *
        ∫ t in (0 : ℝ)..s, r * Real.exp (quarticIntFactor K₄ K₁ K₀' r x₀ t) := by
  let μ := quarticIntFactor K₄ K₁ K₀' r x₀
  let J₂ : ℝ → ℝ := fun t ↦ quarticJacFn K₄ K₁ K₀' r x₀ t (EuclideanSpace.single 1 1)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (μ t) * J₂ t
  have hμ_cont : Continuous μ := continuous_quarticIntFactor hK₄ hK₀ hT₀
  have hφ_cont : ContinuousOn φ (Icc 0 s) :=
    hμ_cont.rexp.continuousOn.mul (((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn
      (continuousOn_quarticJacFn hK₄ hK₀ hT₀)).mono Icc_subset_Ici_self)
  have hφ_deriv : ∀ t ∈ Ioo 0 s, HasDerivAt φ (r * Real.exp (μ t)) t := fun t ht ↦ by
    have hμd := hasDerivAt_quarticIntFactor hK₄ hK₀ hT₀ t
    have hJd := hasDerivAt_fderiv_quarticDissipativeFlow_single_one hK₄ hK₀ hT₀ ht.1.le
    refine (hμd.exp.mul hJd).congr_deriv ?_
    rw [quarticRateFn_of_nonneg K₄ K₁ K₀' r x₀ ht.1.le]
    dsimp [quarticSolFn, J₂, quarticJacFn]
    ring
  have hint_cont : Continuous (fun t : ℝ ↦ r * Real.exp (μ t)) :=
    continuous_const.mul hμ_cont.rexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hφ_cont hφ_deriv
    (hint_cont.intervalIntegrable 0 s)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, J₂, quarticJacFn, μ]
    rw [quarticIntFactor_zero, fderiv_quarticDissipativeFlow_zero_single_one hK₄ hK₀ hT₀,
      mul_zero]
  rw [hφ0, sub_zero] at hftc
  calc J₂ s = Real.exp (-μ s) * φ s := by
        dsimp [φ]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-μ s) * ∫ t in (0 : ℝ)..s, r * Real.exp (μ t) := by rw [← hftc]

/-- Nonnegativity `0 ≤ ∂_ι T(s)` for `0 ≤ r` and `0 ≤ s`. -/
theorem fderiv_quarticDissipativeFlow_single_one_nonneg {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [fderiv_quarticDissipativeFlow_single_one_eq_integral hK₄ hK₀ hT₀ hs]
  refine mul_nonneg (Real.exp_nonneg _) (intervalIntegral.integral_nonneg hs fun t _ ↦ ?_)
  exact mul_nonneg hr (Real.exp_nonneg _)

/-- Strict positivity `0 < ∂_ι T(s)` for `0 < r` and `0 < s`. -/
theorem fderiv_quarticDissipativeFlow_single_one_pos {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hr : 0 < r) (hs : 0 < s) :
    0 < fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  let μ := quarticIntFactor K₄ K₁ K₀' r x₀
  let J₂ : ℝ → ℝ := fun t ↦ quarticJacFn K₄ K₁ K₀' r x₀ t (EuclideanSpace.single 1 1)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (μ t) * J₂ t
  have hμ_cont : Continuous μ := continuous_quarticIntFactor hK₄ hK₀ hT₀
  have hφ_cont : ContinuousOn φ (Icc 0 s) :=
    hμ_cont.rexp.continuousOn.mul (((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn
      (continuousOn_quarticJacFn hK₄ hK₀ hT₀)).mono Icc_subset_Ici_self)
  have hmono : StrictMonoOn φ (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hφ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hμd := hasDerivAt_quarticIntFactor hK₄ hK₀ hT₀ t
    have hJd := hasDerivAt_fderiv_quarticDissipativeFlow_single_one hK₄ hK₀ hT₀ ht.1.le
    have hφd : HasDerivAt φ (r * Real.exp (μ t)) t := by
      refine (hμd.exp.mul hJd).congr_deriv ?_
      rw [quarticRateFn_of_nonneg K₄ K₁ K₀' r x₀ ht.1.le]
      dsimp [quarticSolFn, J₂, quarticJacFn]
      ring
    rw [hφd.deriv]
    exact mul_pos hr (Real.exp_pos _)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, J₂, quarticJacFn, μ]
    rw [quarticIntFactor_zero, fderiv_quarticDissipativeFlow_zero_single_one hK₄ hK₀ hT₀,
      mul_zero]
  have hlt := hmono (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  rw [hφ0] at hlt
  exact pos_of_mul_pos_right hlt (Real.exp_pos _).le

private lemma integral_exp_neg_sub_eq {K₁ s : ℝ} (hK₁ : K₁ ≠ 0) (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..s, Real.exp (-K₁ * (s - t)) = (1 - Real.exp (-K₁ * s)) / K₁ := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-K₁ * (s - t)) / K₁
  have hF_deriv : ∀ t ∈ Ioo 0 s, HasDerivAt F (Real.exp (-K₁ * (s - t))) t := fun t _ ↦ by
    have hin : HasDerivAt (fun x : ℝ ↦ -K₁ * (s - x)) K₁ t := by
      simpa using (((hasDerivAt_const t s).sub (hasDerivAt_id t)).const_mul (-K₁)).congr_deriv
        (by ring)
    refine ((hin.exp).div_const K₁).congr_deriv ?_
    field_simp [hK₁]
  have hF_cont : ContinuousOn F (Icc 0 s) := (by fun_prop : Continuous F).continuousOn
  have hc : Continuous (fun t : ℝ ↦ Real.exp (-K₁ * (s - t))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv
    (hc.intervalIntegrable 0 s)
  rw [hftc]
  dsimp [F]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

/-- Upper exponential saturation bound `∂_ι T(s) ≤ (r / K₁) * (1 - exp(-K₁ * s))` when
`0 ≤ T(u)` on `[0, s]`. -/
theorem fderiv_quarticDissipativeFlow_single_one_le {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hnonneg : ∀ u ∈ Icc 0 s, 0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤ (r / K₁) * (1 - Real.exp (-K₁ * s)) := by
  let μ := quarticIntFactor K₄ K₁ K₀' r x₀
  rw [fderiv_quarticDissipativeFlow_single_one_eq_integral hK₄ hK₀ hT₀ hs,
    ← intervalIntegral.integral_const_mul]
  have hμ_cont : Continuous μ := continuous_quarticIntFactor hK₄ hK₀ hT₀
  have hL_cont : Continuous (fun t : ℝ ↦ Real.exp (-μ s) * (r * Real.exp (μ t))) :=
    continuous_const.mul (continuous_const.mul hμ_cont.rexp)
  have hR_cont : Continuous (fun t : ℝ ↦ r * Real.exp (-K₁ * (s - t))) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs
    (hL_cont.intervalIntegrable 0 s) (hR_cont.intervalIntegrable 0 s) fun t ht ↦ by
    have heq : Real.exp (-μ s) * (r * Real.exp (μ t)) = r * Real.exp (-(μ s - μ t)) := by
      rw [← mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr
    have hge := quarticIntFactor_sub_ge hK₄ hK₀ hT₀ ht.1 ht.2 hnonneg
    linarith
  have hR_eval : ∫ t in (0 : ℝ)..s, r * Real.exp (-K₁ * (s - t)) =
      (r / K₁) * (1 - Real.exp (-K₁ * s)) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_sub_eq hK₁.ne' hs]
    ring
  exact hmono.trans_eq hR_eval

private lemma norm_sq_clm_fin2_le (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ (L (EuclideanSpace.single 0 1)) ^ 2 + (L (EuclideanSpace.single 1 1)) ^ 2 := by
  have hL : ∀ v : EuclideanSpace ℝ (Fin 2),
      L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) := by
    intro v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp [map_add, map_smul, smul_eq_mul]
  have hcs : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖L v‖ ≤ √(L (EuclideanSpace.single 0 1) ^ 2 + L (EuclideanSpace.single 1 1) ^ 2) * ‖v‖ := by
    intro v
    rw [Real.norm_eq_abs, hL v]
    have hsq_le : (v 0 * L (EuclideanSpace.single 0 1) +
        v 1 * L (EuclideanSpace.single 1 1)) ^ 2 ≤
        (L (EuclideanSpace.single 0 1) ^ 2 + L (EuclideanSpace.single 1 1) ^ 2) * ‖v‖ ^ 2 := by
      have hvnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hvnorm]
      nlinarith [sq_nonneg (v 0 * L (EuclideanSpace.single 1 1) -
        v 1 * L (EuclideanSpace.single 0 1))]
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt hsq_le
  have hnorm : ‖L‖ ≤ √(L (EuclideanSpace.single 0 1) ^ 2 + L (EuclideanSpace.single 1 1) ^ 2) :=
    L.opNorm_le_bound (Real.sqrt_nonneg _) hcs
  have hsq : ‖L‖ ^ 2 ≤ (√(L (EuclideanSpace.single 0 1) ^ 2 +
      L (EuclideanSpace.single 1 1) ^ 2)) ^ 2 := by
    nlinarith [norm_nonneg L,
      Real.sqrt_nonneg (L (EuclideanSpace.single 0 1) ^ 2 + L (EuclideanSpace.single 1 1) ^ 2)]
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-- Euclidean operator-norm bound `‖J(s)‖^2 ≤ 1 + (r / K₁)^2` on the first state-input
Jacobian when `0 ≤ T(u)` on `[0, s]`. -/
theorem norm_sq_fderiv_quarticDissipativeFlow_le {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hnonneg : ∀ u ∈ Icc 0 s, 0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀‖ ^ 2 ≤ 1 + (r / K₁) ^ 2 := by
  let J := quarticJacFn K₄ K₁ K₀' r x₀ s
  have hJ₁_pos : 0 < J (EuclideanSpace.single 0 1) :=
    fderiv_quarticDissipativeFlow_single_zero_pos hK₄ hK₀ hT₀ hs
  have hJ₁_le : J (EuclideanSpace.single 0 1) ≤ Real.exp (-K₁ * s) :=
    fderiv_quarticDissipativeFlow_single_zero_le_exp hK₄ hK₀ hT₀ hs hnonneg
  have hJ₂_nonneg : 0 ≤ J (EuclideanSpace.single 1 1) :=
    fderiv_quarticDissipativeFlow_single_one_nonneg hK₄ hK₀ hT₀ hr hs
  have hJ₂_le : J (EuclideanSpace.single 1 1) ≤ (r / K₁) * (1 - Real.exp (-K₁ * s)) :=
    fderiv_quarticDissipativeFlow_single_one_le hK₄ hK₁ hK₀ hT₀ hr hs hnonneg
  have hexp_le1 : Real.exp (-K₁ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1m_le1 : 1 - Real.exp (-K₁ * s) ≤ 1 := by linarith [Real.exp_pos (-K₁ * s)]
  have hJ₁_sq : (J (EuclideanSpace.single 0 1)) ^ 2 ≤ 1 := by
    have : J (EuclideanSpace.single 0 1) ≤ 1 := hJ₁_le.trans hexp_le1
    nlinarith [hJ₁_pos]
  have hJ₂_sq : (J (EuclideanSpace.single 1 1)) ^ 2 ≤ (r / K₁) ^ 2 := by
    have hmul : J (EuclideanSpace.single 1 1) ≤ r / K₁ :=
      hJ₂_le.trans (mul_le_of_le_one_right (by positivity) h1m_le1)
    nlinarith [hJ₂_nonneg]
  exact (norm_sq_clm_fin2_le J).trans (add_le_add hJ₁_sq hJ₂_sq)

/-- **Sharp single-period Hessian bound**: for `0 < K₄`, `0 < K₁`, `0 ≤ r`, `0 ≤ Δ`,
`0 < K₀' + r * ι`, `quarticDissipativeNegRoot < T₀`, and `∀ u ∈ Icc 0 Δ, 0 ≤ T(u) ≤ Tmax`,
`‖∇²_{(T₀, ι)} Φ_Δ(T₀, ι)‖ ≤ ODE.quarticSharpHessianBound K₄ K₁ r Δ Tmax`. -/
theorem norm_fderiv_fderiv_quarticDissipativeFlow_le {K₄ K₁ K₀' r Δ Tmax : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (hbounds : ∀ u ∈ Icc 0 Δ,
      0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ∧
        quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) y) x₀‖ ≤
      quarticSharpHessianBound K₄ K₁ r Δ Tmax := by
  let E := EuclideanSpace ℝ (Fin 2)
  let B₂ := E →L[ℝ] E →L[ℝ] ℝ
  let μ := quarticIntFactor K₄ K₁ K₀' r x₀
  let T := quarticSolFn K₄ K₁ K₀' r x₀
  let J := quarticJacFn K₄ K₁ K₀' r x₀
  let H := quarticHessFn K₄ K₁ K₀' r x₀
  let F : ℝ → B₂ := fun t ↦ Real.exp (μ t) • H t
  let G : ℝ → B₂ := fun t ↦ (-12 * K₄ * T t ^ 2 * Real.exp (μ t)) • (J t).smulRight (J t)
  have hμ_cont : Continuous μ := continuous_quarticIntFactor hK₄ hK₀ hT₀
  have hF_cont : ContinuousOn F (Icc 0 Δ) :=
    hμ_cont.rexp.continuousOn.smul
      ((continuousOn_quarticHessFn hK₄ hK₀ hT₀).mono Icc_subset_Ici_self)
  have hF_deriv : ∀ t ∈ Ioo 0 Δ, HasDerivAt F (G t) t := fun t ht ↦ by
    have hμd := hasDerivAt_quarticIntFactor hK₄ hK₀ hT₀ t
    have hHd := hasDerivAt_fderiv_fderiv_quarticDissipativeFlow hK₄ hK₀ hT₀ ht.1.le
    refine (hμd.exp.smul hHd).congr_deriv ?_
    rw [quarticRateFn_of_nonneg K₄ K₁ K₀' r x₀ ht.1.le]
    ext v w
    dsimp [T, quarticSolFn, J, quarticJacFn, H, quarticHessFn, G]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  have hsmulR : Continuous (fun L : E →L[ℝ] ℝ ↦ L.smulRight L) :=
    (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous₂.comp
      (continuous_id.prodMk continuous_id)
  have hG_cont : ContinuousOn G (Icc 0 Δ) := by
    have hcoef : ContinuousOn (fun t : ℝ ↦ -12 * K₄ * T t ^ 2 * Real.exp (μ t)) (Icc 0 Δ) :=
      ((continuousOn_const.mul ((continuousOn_quarticSolFn hK₄ hK₀ hT₀).mono
        Icc_subset_Ici_self |>.pow 2)).mul hμ_cont.rexp.continuousOn)
    exact hcoef.smul (hsmulR.comp_continuousOn
      ((continuousOn_quarticJacFn hK₄ hK₀ hT₀).mono Icc_subset_Ici_self))
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 Δ :=
    (hG_cont.mono (by rw [uIcc_of_le hΔ])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΔ hF_cont hF_deriv hG_int
  have hF0 : F 0 = 0 := by
    change Real.exp (μ 0) • quarticHessFn K₄ K₁ K₀' r x₀ 0 = 0
    dsimp [quarticHessFn]
    rw [fderiv_fderiv_quarticDissipativeFlow_zero hK₄ hK₀ hT₀, smul_zero]
  rw [hF0, sub_zero] at hftc
  have hH_eq : H Δ = Real.exp (-μ Δ) • ∫ t in (0 : ℝ)..Δ, G t := by
    rw [hftc]
    dsimp [F]
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hnorm_G_le : ContinuousOn (fun t : ℝ ↦ Real.exp (-μ Δ) * ‖G t‖) (Icc 0 Δ) :=
    continuousOn_const.mul hG_cont.norm
  have hnorm_rhs_cont : Continuous
      (fun t : ℝ ↦ (12 * K₄ * Tmax ^ 2 * (1 + (r / K₁) ^ 2)) * Real.exp (-K₁ * (Δ - t))) := by
    fun_prop
  have hnorm_H : ‖H Δ‖ ≤ ∫ t in (0 : ℝ)..Δ, Real.exp (-μ Δ) * ‖G t‖ := by
    rw [hH_eq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hΔ) (Real.exp_nonneg _)
  have hint_le : ∫ t in (0 : ℝ)..Δ, Real.exp (-μ Δ) * ‖G t‖ ≤
      ∫ t in (0 : ℝ)..Δ,
        (12 * K₄ * Tmax ^ 2 * (1 + (r / K₁) ^ 2)) * Real.exp (-K₁ * (Δ - t)) := by
    refine intervalIntegral.integral_mono_on hΔ
      ((hnorm_G_le.mono (by rw [uIcc_of_le hΔ])).intervalIntegrable)
      (hnorm_rhs_cont.intervalIntegrable 0 Δ) fun t ht ↦ ?_
    have ht_b : 0 ≤ T t ∧ T t ≤ Tmax := hbounds t ht
    have hT_sq : T t ^ 2 ≤ Tmax ^ 2 := by nlinarith [ht_b.1, ht_b.2]
    have hJ_sq : ‖J t‖ ^ 2 ≤ 1 + (r / K₁) ^ 2 :=
      norm_sq_fderiv_quarticDissipativeFlow_le hK₄ hK₁ hK₀ hT₀ hr ht.1
        (fun u hu ↦ (hbounds u ⟨hu.1, hu.2.trans ht.2⟩).1)
    have hG_norm : Real.exp (-μ Δ) * ‖G t‖ =
        12 * K₄ * T t ^ 2 * ‖J t‖ ^ 2 * Real.exp (-(μ Δ - μ t)) := by
      dsimp [G]
      rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
        abs_of_nonpos (by
          have : 0 ≤ 12 * K₄ * T t ^ 2 * Real.exp (μ t) := by positivity
          linarith)]
      have hexp_comb : Real.exp (-μ Δ) * Real.exp (μ t) = Real.exp (-(μ Δ - μ t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-μ Δ) * (-(-12 * K₄ * T t ^ 2 * Real.exp (μ t)) * (‖J t‖ * ‖J t‖))
          = 12 * K₄ * T t ^ 2 * ‖J t‖ ^ 2 * (Real.exp (-μ Δ) * Real.exp (μ t)) := by
            ring
        _ = 12 * K₄ * T t ^ 2 * ‖J t‖ ^ 2 * Real.exp (-(μ Δ - μ t)) := by
            rw [hexp_comb]
    rw [hG_norm]
    have hcoef : 12 * K₄ * T t ^ 2 * ‖J t‖ ^ 2 ≤ 12 * K₄ * Tmax ^ 2 * (1 + (r / K₁) ^ 2) := by
      have h1 : 12 * K₄ * T t ^ 2 ≤ 12 * K₄ * Tmax ^ 2 := by nlinarith [hK₄]
      exact mul_le_mul h1 hJ_sq (sq_nonneg _) (by positivity)
    have hexp_le : Real.exp (-(μ Δ - μ t)) ≤ Real.exp (-K₁ * (Δ - t)) := by
      rw [Real.exp_le_exp]
      have hge := quarticIntFactor_sub_ge hK₄ hK₀ hT₀ ht.1 ht.2
        (fun u hu ↦ (hbounds u hu).1)
      linarith
    exact mul_le_mul hcoef hexp_le (Real.exp_nonneg _) (by positivity)
  have hRHS : ∫ t in (0 : ℝ)..Δ,
      (12 * K₄ * Tmax ^ 2 * (1 + (r / K₁) ^ 2)) * Real.exp (-K₁ * (Δ - t)) =
      quarticSharpHessianBound K₄ K₁ r Δ Tmax := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_sub_eq hK₁.ne' hΔ,
      quarticSharpHessianBound_def]
    ring
  exact hnorm_H.trans (hint_le.trans_eq hRHS)

/-- Corollary of `ODE.norm_fderiv_fderiv_quarticDissipativeFlow_le` using trapping assumptions
`0 ≤ T₀ ≤ Tmax` and `K₀' + r * ι ≤ K₄ * Tmax^4 + K₁ * Tmax`. -/
theorem norm_fderiv_fderiv_quarticDissipativeFlow_le_of_nonneg_rhs
    {K₄ K₁ K₀' r Δ Tmax : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hK₄ : 0 < K₄) (hK₁ : 0 < K₁) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (hT₀_nonneg : 0 ≤ x₀ 0) (hT₀_le : x₀ 0 ≤ Tmax)
    (hrhs : K₀' + r * x₀ 1 ≤ K₄ * Tmax ^ 4 + K₁ * Tmax) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) y) x₀‖ ≤
      quarticSharpHessianBound K₄ K₁ r Δ Tmax := by
  have hT₀_neg := quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hT₀_nonneg K₁
  have hTmax : 0 ≤ Tmax := hT₀_nonneg.trans hT₀_le
  refine norm_fderiv_fderiv_quarticDissipativeFlow_le hK₄ hK₁ hK₀ hT₀_neg hr hΔ fun u hu ↦ ?_
  have hbet := quarticDissipativeSol_between hK₄ hK₀ K₁ hT₀_neg hu.1
  have hs₁_pos := quarticDissipativePosRoot_pos hK₄ hK₀ K₁
  refine ⟨?_, ?_⟩
  · rw [quarticDissipativeFlow_def]
    exact (le_min hT₀_nonneg hs₁_pos.le).trans hbet.1
  · exact quarticDissipativeFlow_le_of_le_of_rhs_le hK₄ hK₀ K₁ hTmax hT₀_neg hu.1 hT₀_le hrhs

end SinglePeriodBounds

/-! ### 3. Counterexample and Non-Vacuity Witnesses -/

section Witnesses

private lemma norm_hess_ge_abs_single_one_one
    (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    |H (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)| ≤ ‖H‖ := by
  have he1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  calc |H (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)|
      = ‖H (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖H (EuclideanSpace.single 1 1)‖ * ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ :=
        (H (EuclideanSpace.single 1 1)).le_opNorm _
    _ ≤ ‖H‖ * ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ *
          ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ :=
        mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
    _ = ‖H‖ := by rw [he1]; ring

/-- Concrete integer tuple `(K₄, K₁, K₀', r, Δ, T₀, ι, Tmax) = (1, 4, 1, 4, 1, 1, 1, 200)`
satisfying `T(s) ≡ 1 ∈ [0, Tmax]` where the unsharp bounds `ODE.quarticPaperHessianBound` and
`ODE.quarticPaperUniformHessianBound` fail (`|H₂₂(1)| > C_Δ > M_Δ`). -/
theorem exists_quarticPaperHessianBound_counterexample :
    ∃ (K₄ K₁ K₀' r Δ Tmax : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < K₄ ∧ 0 < K₁ ∧ 0 < r ∧ 0 < Δ ∧ 0 < K₀' + r * x₀ 1 ∧
      quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0 ∧
      (∀ u ∈ Icc 0 Δ,
        0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ∧
          quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) ∧
      quarticPaperHessianBound K₄ K₁ r Δ Tmax <
        |fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
            quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) y) x₀
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)| ∧
      quarticPaperUniformHessianBound K₄ K₁ r Δ Tmax <
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
            quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) y) x₀‖ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx0 : x₀ 0 = 1 := rfl
  have hx1 : x₀ 1 = 1 := rfl
  have hK₄ : (0 : ℝ) < 1 := zero_lt_one
  have hK₀ : (0 : ℝ) < (1 : ℝ) + 4 * x₀ 1 := by rw [hx1]; norm_num
  have hK₀_eq : (1 : ℝ) + 4 * x₀ 1 = 5 := by rw [hx1]; norm_num
  have hs₁ : quarticDissipativePosRoot 1 4 ((1 : ℝ) + 4 * x₀ 1) = 1 := by
    rw [hK₀_eq]
    exact ((quarticDissipativePosRoot_iff_steadyState (K₄ := 1) (K₀ := 5)
      (Tss := 1) hK₄ (by norm_num) zero_lt_one 4).mpr (by norm_num)).symm
  have hT₀_neg : quarticDissipativeNegRoot 1 4 ((1 : ℝ) + 4 * x₀ 1) < x₀ 0 := by
    rw [hx0, hK₀_eq]
    exact (quarticDissipativeNegRoot_neg hK₄ (by norm_num : (0 : ℝ) < 5) 4).trans
      zero_lt_one
  have hsol_const : ∀ u : ℝ, 0 ≤ u → quarticDissipativeFlow 1 4 1 4 u (x₀ 0) (x₀ 1) = 1 :=
    fun u _ ↦ by
      rw [quarticDissipativeFlow_def, hx0, hx1]
      have hs₁' : (1 : ℝ) = quarticDissipativePosRoot 1 4 (1 + 4 * 1) := by
        simpa [hx1] using hs₁.symm
      conv_lhs => arg 4; rw [hs₁']
      rw [quarticDissipativeSol_posRoot hK₄ (by norm_num)]
      exact hs₁'.symm
  have hbounds : ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ quarticDissipativeFlow 1 4 1 4 u (x₀ 0) (x₀ 1) ∧
        quarticDissipativeFlow 1 4 1 4 u (x₀ 0) (x₀ 1) ≤ (200 : ℝ) := fun u hu ↦ by
    rw [hsol_const u hu.1]; norm_num
  have hRate : ∀ u : ℝ, 0 ≤ u → quarticRateFn 1 4 1 4 x₀ u = 8 := fun u hu ↦ by
    rw [quarticRateFn_of_nonneg 1 4 1 4 x₀ hu]
    dsimp [quarticSolFn]
    rw [hsol_const u hu]; ring
  have hμ_eq : ∀ t : ℝ, 0 ≤ t → quarticIntFactor 1 4 1 4 x₀ t = 8 * t := fun t ht ↦ by
    let F : ℝ → ℝ := fun u ↦ 8 * u
    have hF_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt F (quarticRateFn 1 4 1 4 x₀ u) u := fun u hu ↦ by
      rw [hRate u hu.1.le]
      simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
    have hF_cont : ContinuousOn F (Icc 0 t) := (continuous_const.mul continuous_id).continuousOn
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv
      ((continuous_quarticRateFn hK₄ hK₀ hT₀_neg).intervalIntegrable 0 t)
    dsimp [F, quarticIntFactor] at hint ⊢
    linarith
  have hJ₂_eq : ∀ t : ℝ, 0 ≤ t →
      quarticJacFn 1 4 1 4 x₀ t (EuclideanSpace.single 1 1) =
        (1 - Real.exp (-8 * t)) / 2 := fun t ht ↦ by
    have h := fderiv_quarticDissipativeFlow_single_one_eq_integral hK₄ hK₀ hT₀_neg ht
    change quarticJacFn 1 4 1 4 x₀ t (EuclideanSpace.single 1 1) = _ at h
    rw [h, hμ_eq t ht]
    have hmul : ∫ u in (0 : ℝ)..t, 4 * Real.exp (quarticIntFactor 1 4 1 4 x₀ u) =
        ∫ u in (0 : ℝ)..t, 4 * Real.exp (8 * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht] at hu
      rw [hμ_eq u hu.1]
    rw [hmul]
    let G : ℝ → ℝ := fun u ↦ Real.exp (8 * u) / 2
    have hG_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt G (4 * Real.exp (8 * u)) u := fun u _ ↦ by
      have hin : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 u := by
        simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
      refine ((hin.exp).div_const 2).congr_deriv ?_
      ring
    have hG_cont : ContinuousOn G (Icc 0 t) := (by fun_prop : Continuous G).continuousOn
    have hintG := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hG_cont hG_deriv
      ((by fun_prop : Continuous fun u : ℝ ↦ 4 * Real.exp (8 * u)).intervalIntegrable 0 t)
    dsimp [G] at hintG
    rw [hintG]
    simp only [mul_zero, Real.exp_zero]
    have hexp_mul : Real.exp (-(8 * t)) * (Real.exp (8 * t) / 2 - 1 / 2) =
        (Real.exp (-(8 * t)) * Real.exp (8 * t) - Real.exp (-(8 * t))) / 2 := by ring
    rw [hexp_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring_nf
  let e₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let h₂₂ : ℝ → ℝ := fun t ↦ quarticHessFn 1 4 1 4 x₀ t e₂ e₂
  let φ : ℝ → ℝ := fun t ↦ Real.exp (8 * t) * h₂₂ t
  let ψ : ℝ → ℝ := fun t ↦ -3 * Real.exp (8 * t) * (1 - Real.exp (-8 * t)) ^ 2
  have hH_cont : ContinuousOn h₂₂ (Icc 0 1) := by
    let eval2 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).comp (ContinuousLinearMap.apply ℝ _ e₂)
    exact (eval2.continuous.comp_continuousOn (continuousOn_quarticHessFn hK₄ hK₀ hT₀_neg)).mono
      Icc_subset_Ici_self
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (8 * t)).continuousOn.mul hH_cont
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hHd := hasDerivAt_fderiv_fderiv_quarticDissipativeFlow hK₄ hK₀ hT₀_neg ht.1.le
    have heval := ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp_hasDerivAt _
      ((ContinuousLinearMap.apply ℝ _ e₂).hasFDerivAt.comp_hasDerivAt _ hHd))
    have hhexp : HasDerivAt (fun x : ℝ ↦ Real.exp (8 * x)) (8 * Real.exp (8 * t)) t := by
      have hin : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 t := by
        simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
      simpa [mul_comm] using hin.exp
    refine (hhexp.mul heval).congr_deriv ?_
    have hj : quarticJacFn 1 4 1 4 x₀ t e₂ = (1 - Real.exp (-8 * t)) / 2 := hJ₂_eq t ht.1.le
    have hsc := hsol_const t ht.1.le
    dsimp [h₂₂, ψ, quarticHessFn, quarticJacFn] at hj ⊢
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    rw [hsc, hj]
    ring
  have hψ_cont : Continuous ψ := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont hφ_deriv
    (hψ_cont.intervalIntegrable 0 1)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, h₂₂, quarticHessFn]
    rw [fderiv_fderiv_quarticDissipativeFlow_zero hK₄ hK₀ hT₀_neg]
    simp
  rw [hφ0, sub_zero] at hftc
  let Ψ : ℝ → ℝ := fun t ↦ -(3 / 8 : ℝ) * Real.exp (8 * t) + 6 * t + (3 / 8 : ℝ) * Real.exp (-8 * t)
  have hΨ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ (ψ t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(3 / 8 : ℝ) * Real.exp (8 * x))
      (-3 * Real.exp (8 * t)) t := by
      have hin : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 t := by
        simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
      refine ((hin.exp).const_mul (-(3 / 8 : ℝ))).congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (6 : ℝ) * x) 6 t := by
      simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
    have hd3 : HasDerivAt (fun x : ℝ ↦ (3 / 8 : ℝ) * Real.exp (-8 * x))
        (-3 * Real.exp (-8 * t)) t := by
      have hin : HasDerivAt (fun x : ℝ ↦ -8 * x) (-8) t := by
        simpa using (hasDerivAt_id t).const_mul (-8 : ℝ)
      refine ((hin.exp).const_mul (3 / 8 : ℝ)).congr_deriv ?_; ring
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    dsimp [ψ]
    have hadd : Real.exp (8 * t) * Real.exp (-8 * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hneg2 : Real.exp (8 * t) * Real.exp (-8 * t) ^ 2 = Real.exp (-8 * t) := by
      calc Real.exp (8 * t) * Real.exp (-8 * t) ^ 2
          = (Real.exp (8 * t) * Real.exp (-8 * t)) * Real.exp (-8 * t) := by ring
        _ = Real.exp (-8 * t) := by rw [hadd, one_mul]
    calc (-3 * Real.exp (8 * t) + 6) + -3 * Real.exp (-8 * t)
        = -3 * Real.exp (8 * t) + 6 * (Real.exp (8 * t) * Real.exp (-8 * t)) -
            3 * (Real.exp (8 * t) * Real.exp (-8 * t) ^ 2) := by rw [hadd, hneg2]; ring
      _ = -3 * Real.exp (8 * t) * (1 - Real.exp (-8 * t)) ^ 2 := by ring
  have hΨ_cont : ContinuousOn Ψ (Icc 0 1) := (by fun_prop : Continuous Ψ).continuousOn
  have hftcΨ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΨ_cont hΨ_deriv
    (hψ_cont.intervalIntegrable 0 1)
  have hφ1_eq : φ 1 = Ψ 1 - Ψ 0 := hftc.symm.trans hftcΨ
  have hΨ0 : Ψ 0 = 0 := by dsimp [Ψ]; norm_num
  rw [hΨ0, sub_zero] at hφ1_eq
  have hh22_eq : h₂₂ 1 = -(3 / 8 : ℝ) * (1 - 16 * Real.exp (-8) - Real.exp (-16)) := by
    have hmul : Real.exp (-8) * φ 1 = Real.exp (-8) * Ψ 1 := congrArg (Real.exp (-8) * ·) hφ1_eq
    have hlhs : Real.exp (-8) * φ 1 = h₂₂ 1 := by
      dsimp [φ]
      rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hrhs : Real.exp (-8) * Ψ 1 = -(3 / 8 : ℝ) * (1 - 16 * Real.exp (-8) - Real.exp (-16)) := by
      dsimp [Ψ]
      have h1 : Real.exp (-8) * Real.exp 8 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-8) * Real.exp (-8) = Real.exp (-16) := by
        rw [← Real.exp_add]; norm_num
      simp only [mul_one]
      calc Real.exp (-8) * (-(3 / 8 : ℝ) * Real.exp 8 + 6 + (3 / 8 : ℝ) * Real.exp (-8))
          = -(3 / 8 : ℝ) * (Real.exp (-8) * Real.exp 8) + 6 * Real.exp (-8) +
              (3 / 8 : ℝ) * (Real.exp (-8) * Real.exp (-8)) := by ring
        _ = -(3 / 8 : ℝ) * (1 - 16 * Real.exp (-8) - Real.exp (-16)) := by
              rw [h1, h2]; ring
    exact hlhs.symm.trans (hmul.trans hrhs)
  have hexp8_inv : Real.exp (-8) < (1 / 100 : ℝ) := by
    have he2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he8 : (100 : ℝ) < Real.exp 8 := by
      have hp : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
        pow_lt_pow_left₀ he2 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hp
      have : (8 : ℕ) * (1 : ℝ) = 8 := by norm_num
      rw [this] at hp
      linarith [show (100 : ℝ) < (2.7 : ℝ) ^ 8 by norm_num]
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 8)]
    linarith
  have hexp16_inv : Real.exp (-16) < (1 / 100 : ℝ) := by
    have hpow : Real.exp (-16) = Real.exp (-8) * Real.exp (-8) := by
      rw [← Real.exp_add]; norm_num
    have hpos8 : 0 < Real.exp (-8) := Real.exp_pos _
    nlinarith
  have hh22_lb : (1 / 4 : ℝ) < |h₂₂ 1| := by
    rw [hh22_eq, abs_of_nonpos]
    · nlinarith
    · have : 0 < 1 - 16 * Real.exp (-8) - Real.exp (-16) := by linarith
      linarith
  have hM_paper : quarticPaperHessianBound 1 4 4 1 200 < (0.04 : ℝ) := by
    rw [quarticPaperHessianBound_def]
    have hexp_pos : 0 < Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) := Real.exp_pos _
    have h1m : 1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) < 1 := by linarith
    have hpre : 12 * 1 * (200 : ℝ) ^ 2 / (4 + 4 * 1 * (200 : ℝ) ^ 3) * (1 + (4 / 4 : ℝ) ^ 2) <
        (0.04 : ℝ) := by norm_num
    have hpre_pos : 0 ≤ 12 * 1 * (200 : ℝ) ^ 2 / (4 + 4 * 1 * (200 : ℝ) ^ 3) *
        (1 + (4 / 4 : ℝ) ^ 2) := by positivity
    exact (mul_lt_of_lt_one_right (by norm_num) h1m).trans hpre
  have hexp4 : Real.exp (-4 : ℝ) < (1 / 50 : ℝ) := by
    have he2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he4 : (50 : ℝ) < Real.exp 4 := by
      have hp : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he2 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hp
      have : (4 : ℕ) * (1 : ℝ) = 4 := by norm_num
      rw [this] at hp
      linarith [show (50 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 4)]
    linarith
  have hC_paper : quarticPaperUniformHessianBound 1 4 4 1 200 < (1 / 4 : ℝ) := by
    rw [quarticPaperUniformHessianBound_def]
    have hden : (49 / 50 : ℝ) < 1 - Real.exp (-(4 : ℝ) * 1) := by
      linarith [show -(4 : ℝ) * 1 = -4 by ring]
    have hdiv_lt : (4 : ℝ) / (1 - Real.exp (-(4 : ℝ) * 1)) < 4 / (49 / 50) := by
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
    have hM_pos : 0 ≤ quarticPaperHessianBound 1 4 4 1 200 := by
      rw [quarticPaperHessianBound_def]
      have hhexp : Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have : 0 ≤ 1 - Real.exp (-(4 + 4 * 1 * (200 : ℝ) ^ 3) * 1) := sub_nonneg.mpr hhexp
      positivity
    have hratio_eq : quarticPaperHessianBound 1 4 4 1 200 * (1 + (4 / 4 : ℝ)) ^ 2 /
        (1 - Real.exp (-(4 : ℝ) * 1)) =
        quarticPaperHessianBound 1 4 4 1 200 * (4 / (1 - Real.exp (-(4 : ℝ) * 1))) := by ring
    rw [hratio_eq]
    nlinarith
  have hM_lt_C : quarticPaperHessianBound 1 4 4 1 200 < (1 / 4 : ℝ) := by linarith
  have hnorm_ge : |h₂₂ 1| ≤ ‖quarticHessFn 1 4 1 4 x₀ 1‖ :=
    norm_hess_ge_abs_single_one_one _
  exact ⟨1, 4, 1, 4, 1, 200, x₀, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    hK₀, hT₀_neg, hbounds, hM_lt_C.trans hh22_lb, hC_paper.trans (hh22_lb.trans_le hnorm_ge)⟩

/-- Non-vacuity witness for the sharp single-period Hessian bound
`ODE.norm_fderiv_fderiv_quarticDissipativeFlow_le`. -/
theorem quarticSharpHessian_nonvacuity_witness :
    ∃ (K₄ K₁ K₀' r Δ Tmax : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      0 < K₄ ∧ 0 < K₁ ∧ 0 < r ∧ 0 < Δ ∧ 0 < K₀' + r * x₀ 1 ∧ 0 < Tmax ∧
      quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0 ∧
      (∀ u ∈ Icc 0 Δ,
        0 ≤ quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ∧
          quarticDissipativeFlow K₄ K₁ K₀' r u (x₀ 0) (x₀ 1) ≤ Tmax) ∧
      0 < fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) x₀
          (EuclideanSpace.single 0 1) ∧
      0 < fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) x₀
          (EuclideanSpace.single 1 1) ∧
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)) y) x₀‖ ≤
        quarticSharpHessianBound K₄ K₁ r Δ Tmax ∧
      0 < quarticSharpHessianBound K₄ K₁ r Δ Tmax := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx0 : x₀ 0 = 1 := rfl
  have hx1 : x₀ 1 = 1 := rfl
  have hK₀ : (0 : ℝ) < (1 : ℝ) + 4 * x₀ 1 := by rw [hx1]; norm_num
  have hT₀_neg : quarticDissipativeNegRoot 1 4 ((1 : ℝ) + 4 * x₀ 1) < x₀ 0 := by
    rw [hx0]
    exact (quarticDissipativeNegRoot_neg zero_lt_one (by rw [hx1]; norm_num) 4).trans
      zero_lt_one
  have hJ₁ : 0 < fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow 1 4 1 4 1 (z 0) (z 1)) x₀ (EuclideanSpace.single 0 1) :=
    fderiv_quarticDissipativeFlow_single_zero_pos zero_lt_one hK₀ hT₀_neg zero_le_one
  have hJ₂ : 0 < fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow 1 4 1 4 1 (z 0) (z 1)) x₀ (EuclideanSpace.single 1 1) :=
    fderiv_quarticDissipativeFlow_single_one_pos zero_lt_one hK₀ hT₀_neg (by norm_num) zero_lt_one
  have hH := norm_fderiv_fderiv_quarticDissipativeFlow_le_of_nonneg_rhs
    (K₄ := 1) (K₁ := 4) (K₀' := 1) (r := 4) (Δ := 1) (Tmax := 2) (x₀ := x₀)
    zero_lt_one (by norm_num) hK₀ (by norm_num) zero_le_one (by rw [hx0]; norm_num)
    (by rw [hx0]; norm_num) (by rw [hx1]; norm_num)
  have hbounds : ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ quarticDissipativeFlow 1 4 1 4 u (x₀ 0) (x₀ 1) ∧
        quarticDissipativeFlow 1 4 1 4 u (x₀ 0) (x₀ 1) ≤ (2 : ℝ) := fun u hu ↦ by
    have hbet := quarticDissipativeSol_between zero_lt_one hK₀ 4 hT₀_neg hu.1
    have hs₁_pos := quarticDissipativePosRoot_pos zero_lt_one hK₀ 4
    refine ⟨?_, ?_⟩
    · rw [quarticDissipativeFlow_def]
      exact (le_min (by rw [hx0]; norm_num) hs₁_pos.le).trans hbet.1
    · exact quarticDissipativeFlow_le_of_le_of_rhs_le zero_lt_one hK₀ 4 (by norm_num)
        hT₀_neg hu.1 (by rw [hx0]; norm_num) (by rw [hx1]; norm_num)
  have hM_pos : 0 < quarticSharpHessianBound 1 4 4 1 2 := by
    rw [quarticSharpHessianBound_def]
    have hexp : Real.exp (-(4 : ℝ) * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - Real.exp (-(4 : ℝ) * 1) := sub_pos.mpr hexp
    positivity
  exact ⟨1, 4, 1, 4, 1, 2, x₀, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    hK₀, by norm_num, hT₀_neg, hbounds, hJ₁, hJ₂, hH, hM_pos⟩

end Witnesses

end ODE

end
