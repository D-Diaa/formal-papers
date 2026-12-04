/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.UrabeGreenOperator

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Urabe's Periodic Contraction Theorem, A Posteriori Error Bounds, and Sharpness Witnesses

This module establishes Urabe's a posteriori existence, uniqueness, quantitative error-bound, and
strict multidimensional interior enclosure theorem for periodic solutions of nonautonomous systems
`x'(t) = F(x(t), t)` on `EuclideanSpace ℝ n`:

1. **Mean value estimate in the closed `δ`-tube**:
   `ODE.norm_sub_euclidMulVec_le_of_hasFDerivAt`,
   `ODE.norm_sub_euclidMulVec_le_of_norm_fderiv_le`, and the Frobenius-norm Jacobian corollary
   `ODE.norm_sub_euclidMulVec_le_of_matrixFrobeniusNorm_le` control the linearized nonlinear
   increment `(F x₁ t - A(t) x₁) - (F x₂ t - A(t) x₂)` on `Metric.closedBall (x₀ t) δ`.
2. **Urabe's Newton-like periodic fixed-point operator**:
   `ODE.urabeNewtonMap` expresses the periodic boundary value problem in perturbation coordinates
   `y = x - x₀` via `ODE.urabePeriodicSol`, with derivative formula `ODE.hasDerivAt_urabeNewtonMap`,
   periodicity `ODE.periodic_urabeNewtonMap`, and fixed-point characterization
   `ODE.isFixedPt_urabeNewtonMap_iff`.
3. **Urabe's periodic contraction and error-bound theorems**:
   `ODE.urabe_periodic_contraction_of_le` and `ODE.urabe_periodic_contraction` (together with
   `ODE.urabe_periodic_existsUnique_of_le`, `ODE.urabe_periodic_existsUnique`,
   `ODE.urabe_periodic_error_bound_of_le`, `ODE.urabe_periodic_error_bound`,
   `ODE.urabe_periodic_strict_bound_of_le`, `ODE.urabe_periodic_strict_bound`, and the matrix
   Frobenius corollaries `ODE.urabe_periodic_existsUnique_of_frobenius_le`,
   `ODE.urabe_periodic_existsUnique_of_frobenius`,
   `ODE.urabe_periodic_contraction_of_frobenius_le`, and
   `ODE.urabe_periodic_contraction_of_frobenius`) prove unique existence of a `C¹` `T`-periodic
   solution `xStar` in the closed `δ`-tube, the quantitative bound
   `‖xStar t - x₀ t‖ ≤ M * r / (1 - κ) ≤ δ`, and the strict interior bound
   `‖xStar t - x₀ t‖ < δ` whenever `2 ≤ Fintype.card n`.
4. **Two-dimensional nonlinear witness and resonant non-existence counterexample**:
   `ODE.urabeWitnessMatrix` and `ODE.urabeWitnessField` instantiate Urabe's theorem on a genuinely
   nonlinear nonautonomous `2π`-periodic planar system with exact propagation constant formula
   (`ODE.urabePropagationBound_urabeWitnessMatrix_eq`), explicit bound `M < 2`
   (`ODE.urabePropagationBound_urabeWitnessMatrix_lt_two`), and a unique nonconstant periodic orbit
   (`ODE.existsUnique_periodic_urabeWitnessField`); `ODE.urabeResonantField` and
   `ODE.not_exists_periodic_hasDerivAt_urabeResonantField` demonstrate sharpness of the
   monodromy non-resonance hypothesis `IsUnit (1 - Φ(T))`.

## Main declarations

* `ODE.norm_sub_euclidMulVec_le_of_hasFDerivAt`,
  `ODE.norm_sub_euclidMulVec_le_of_norm_fderiv_le`,
  `ODE.norm_sub_euclidMulVec_le_of_matrixFrobeniusNorm_le`: mean value estimates in the closed
  `δ`-tube around `x₀`.
* `ODE.urabeNewtonMap`, `ODE.hasDerivAt_urabeNewtonMap`, `ODE.periodic_urabeNewtonMap`,
  `ODE.isFixedPt_urabeNewtonMap_iff`, `ODE.contDiff_one_of_hasDerivAt_ode`: Urabe's periodic
  Newton-like operator, fixed-point equivalence, and `C¹` regularity.
* `ODE.urabe_periodic_contraction_of_le`, `ODE.urabe_periodic_contraction`,
  `ODE.urabe_periodic_existsUnique_of_le`, `ODE.urabe_periodic_existsUnique`,
  `ODE.urabe_periodic_error_bound_of_le`, `ODE.urabe_periodic_error_bound`,
  `ODE.urabe_periodic_strict_bound_of_le`, `ODE.urabe_periodic_strict_bound`,
  `ODE.urabe_periodic_existsUnique_of_frobenius_le`,
  `ODE.urabe_periodic_existsUnique_of_frobenius`,
  `ODE.urabe_periodic_contraction_of_frobenius_le`,
  `ODE.urabe_periodic_contraction_of_frobenius`: Urabe's periodic existence, uniqueness,
  quantitative error-bound, and strict multidimensional interior enclosure theorems.
* `ODE.urabeWitnessMatrix`, `ODE.urabeWitnessField`,
  `ODE.isUnit_one_sub_dysonSeriesLeft_urabeWitnessMatrix`,
  `ODE.urabePropagationBound_urabeWitnessMatrix_eq`,
  `ODE.urabePropagationBound_urabeWitnessMatrix_lt_two`,
  `ODE.existsUnique_periodic_urabeWitnessField`: concrete nonlinear planar `2π`-periodic witness.
* `ODE.urabeResonantField`, `ODE.not_isUnit_one_sub_dysonSeriesLeft_zero`,
  `ODE.not_exists_periodic_hasDerivAt_urabeResonantField`,
  `ODE.not_exists_periodic_hasDerivAt_urabeResonantField_fin2`: resonant singularity counterexample.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral Filter
open scoped Matrix Matrix.Norms.Operator Topology NNReal BoundedContinuousFunction

namespace ODE

/-! ### Mean Value Estimate in the Closed `δ`-Tube -/

section TubeMVT

variable {n : Type*} [Fintype n]

/-- **Mean value estimate on a closed Euclidean ball (`HasFDerivAt` form):** if `y ↦ F y t` has
Fréchet derivative `DF x` with `‖DF x - euclidCLM (A t)‖ ≤ Δ` for all `x` satisfying
`‖x - x₀ t‖ ≤ δ`, then `y ↦ F y t - euclidMulVec (A t) y` is `Δ`-Lipschitz on
`Metric.closedBall (x₀ t) δ`. -/
theorem norm_sub_euclidMulVec_le_of_hasFDerivAt
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ}
    {DF : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n}
    {δ Δ t : ℝ}
    (hF' : ∀ x, ‖x - x₀ t‖ ≤ δ → HasFDerivAt (fun y ↦ F y t) (DF x) x)
    (hDF : ∀ x, ‖x - x₀ t‖ ≤ δ → ‖DF x - euclidCLM (A t)‖ ≤ Δ)
    {x₁ x₂ : EuclideanSpace ℝ n} (hx₁ : x₁ ∈ Metric.closedBall (x₀ t) δ)
    (hx₂ : x₂ ∈ Metric.closedBall (x₀ t) δ) :
    ‖(F x₁ t - euclidMulVec (A t) x₁) - (F x₂ t - euclidMulVec (A t) x₂)‖ ≤ Δ * ‖x₁ - x₂‖ := by
  have hmvt := (convex_closedBall (x₀ t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y ↦ F y t) (f' := DF) (φ := euclidCLM (A t)) (C := Δ)
    (fun x hx ↦ (hF' x (mem_closedBall_iff_norm.1 hx)).hasFDerivWithinAt)
    (fun x hx ↦ hDF x (mem_closedBall_iff_norm.1 hx)) hx₂ hx₁
  have heq : (F x₁ t - euclidMulVec (A t) x₁) - (F x₂ t - euclidMulVec (A t) x₂) =
      F x₁ t - F x₂ t - euclidCLM (A t) (x₁ - x₂) := by
    simp only [euclidCLM_apply, euclidMulVec_sub]
    abel
  rwa [heq]

/-- **Mean value estimate on a closed Euclidean ball (`fderiv` form):** if `y ↦ F y t` is
differentiable at every `x` with `‖x - x₀ t‖ ≤ δ` and satisfies
`‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ`, then
`‖(F x₁ t - euclidMulVec (A t) x₁) - (F x₂ t - euclidMulVec (A t) x₂)‖ ≤ Δ * ‖x₁ - x₂‖` for all
`x₁, x₂ ∈ Metric.closedBall (x₀ t) δ`. -/
theorem norm_sub_euclidMulVec_le_of_norm_fderiv_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {δ Δ t : ℝ}
    (hDiff : ∀ x, ‖x - x₀ t‖ ≤ δ → DifferentiableAt ℝ (fun y ↦ F y t) x)
    (hDF : ∀ x, ‖x - x₀ t‖ ≤ δ → ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    {x₁ x₂ : EuclideanSpace ℝ n} (hx₁ : x₁ ∈ Metric.closedBall (x₀ t) δ)
    (hx₂ : x₂ ∈ Metric.closedBall (x₀ t) δ) :
    ‖(F x₁ t - euclidMulVec (A t) x₁) - (F x₂ t - euclidMulVec (A t) x₂)‖ ≤ Δ * ‖x₁ - x₂‖ :=
  norm_sub_euclidMulVec_le_of_hasFDerivAt (fun x hx ↦ (hDiff x hx).hasFDerivAt) hDF hx₁ hx₂

/-- **Mean value estimate on a closed Euclidean ball (Frobenius Jacobian form):** if `y ↦ F y t`
has matrix Jacobian `J x t` with `matrixFrobeniusNorm (J x t - A t) ≤ Δ` for all `x` satisfying
`‖x - x₀ t‖ ≤ δ`, then
`‖(F x₁ t - euclidMulVec (A t) x₁) - (F x₂ t - euclidMulVec (A t) x₂)‖ ≤ Δ * ‖x₁ - x₂‖` for all
`x₁, x₂ ∈ Metric.closedBall (x₀ t) δ`. -/
theorem norm_sub_euclidMulVec_le_of_matrixFrobeniusNorm_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {J : EuclideanSpace ℝ n → ℝ → Matrix n n ℝ} {δ Δ t : ℝ}
    (hJ : ∀ x, ‖x - x₀ t‖ ≤ δ → HasFDerivAt (fun y ↦ F y t) (euclidCLM (J x t)) x)
    (hJF : ∀ x, ‖x - x₀ t‖ ≤ δ → matrixFrobeniusNorm (J x t - A t) ≤ Δ)
    {x₁ x₂ : EuclideanSpace ℝ n} (hx₁ : x₁ ∈ Metric.closedBall (x₀ t) δ)
    (hx₂ : x₂ ∈ Metric.closedBall (x₀ t) δ) :
    ‖(F x₁ t - euclidMulVec (A t) x₁) - (F x₂ t - euclidMulVec (A t) x₂)‖ ≤ Δ * ‖x₁ - x₂‖ := by
  refine norm_sub_euclidMulVec_le_of_hasFDerivAt hJ (fun x hx ↦ ?_) hx₁ hx₂
  rw [← euclidCLM_sub]
  exact (opNorm_euclidCLM_le_matrixFrobeniusNorm (J x t - A t)).trans (hJF x hx)

end TubeMVT

/-! ### Urabe's Periodic Newton-Like Operator and Contraction Theorem -/

section DefectHelpers

private theorem periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x₀' : ℝ → E} {T : ℝ}
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t) :
    Function.Periodic x₀' T := by
  intro t
  have hshift : HasDerivAt (fun s ↦ x₀ (s + T)) (x₀' (t + T)) t :=
    (hx₀' (t + T)).comp_add_const t T
  rw [show (fun s ↦ x₀ (s + T)) = x₀ from funext hx₀_per] at hshift
  exact hshift.unique (hx₀' t)

variable {n : Type*} [Fintype n]

private def urabeDefect (F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n)
    (x₀ x₀' : ℝ → EuclideanSpace ℝ n) (A : ℝ → Matrix n n ℝ)
    (y : ℝ → EuclideanSpace ℝ n) (s : ℝ) : EuclideanSpace ℝ n :=
  F (x₀ s + y s) s - F (x₀ s) s - euclidMulVec (A s) (y s) - (x₀' s - F (x₀ s) s)

private theorem urabeDefect_eq (F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n)
    (x₀ x₀' : ℝ → EuclideanSpace ℝ n) (A : ℝ → Matrix n n ℝ)
    (y : ℝ → EuclideanSpace ℝ n) (s : ℝ) :
    urabeDefect F x₀ x₀' A y s = F (x₀ s + y s) s - euclidMulVec (A s) (y s) - x₀' s := by
  simp only [urabeDefect]
  abel

private theorem continuous_urabeDefect
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {y : ℝ → EuclideanSpace ℝ n}
    (hA : Continuous A) (hx₀ : Continuous x₀) (hx₀' : Continuous x₀')
    (hF : Continuous (Function.uncurry F)) (hy : Continuous y) :
    Continuous (urabeDefect F x₀ x₀' A y) := by
  have hF₁ : Continuous fun s ↦ F (x₀ s + y s) s :=
    hF.comp ((hx₀.add hy).prodMk continuous_id)
  have hF₀ : Continuous fun s ↦ F (x₀ s) s :=
    hF.comp (hx₀.prodMk continuous_id)
  exact ((hF₁.sub hF₀).sub (continuous_euclidMulVec hA hy)).sub (hx₀'.sub hF₀)

private theorem periodic_urabeDefect
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {y : ℝ → EuclideanSpace ℝ n} {T : ℝ}
    (hAper : Function.Periodic A T) (hx₀_per : Function.Periodic x₀ T)
    (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t) (hF_per : ∀ x t, F x (t + T) = F x t)
    (hy_per : Function.Periodic y T) :
    Function.Periodic (urabeDefect F x₀ x₀' A y) T := by
  have hx₀'_per := periodic_deriv_of_periodic hx₀_per hx₀'
  intro s
  simp only [urabeDefect, hx₀_per s, hy_per s, hAper s, hx₀'_per s, hF_per]

private theorem norm_urabeDefect_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {δ r Δ : ℝ}
    (hδ : 0 < δ) (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    {y : ℝ → EuclideanSpace ℝ n} (hy_le : ∀ t, ‖y t‖ ≤ δ) (s : ℝ) :
    ‖urabeDefect F x₀ x₀' A y s‖ ≤ Δ * ‖y s‖ + r := by
  have hx₁ : x₀ s + y s ∈ Metric.closedBall (x₀ s) δ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    exact hy_le s
  have hx₂ : x₀ s ∈ Metric.closedBall (x₀ s) δ := by
    rw [mem_closedBall_iff_norm, sub_self, norm_zero]
    exact hδ.le
  have hmvt := norm_sub_euclidMulVec_le_of_norm_fderiv_le
    (fun x hx ↦ (hDF s x hx).1) (fun x hx ↦ (hDF s x hx).2) hx₁ hx₂
  have hlin : (F (x₀ s + y s) s - euclidMulVec (A s) (x₀ s + y s)) -
      (F (x₀ s) s - euclidMulVec (A s) (x₀ s)) =
      F (x₀ s + y s) s - F (x₀ s) s - euclidMulVec (A s) (y s) := by
    rw [euclidMulVec_add]
    abel
  rw [hlin, add_sub_cancel_left] at hmvt
  calc ‖urabeDefect F x₀ x₀' A y s‖
      ≤ ‖F (x₀ s + y s) s - F (x₀ s) s - euclidMulVec (A s) (y s)‖ +
          ‖x₀' s - F (x₀ s) s‖ := norm_sub_le _ _
    _ ≤ Δ * ‖y s‖ + r := add_le_add hmvt (hr s)

/-- Any global solution of `x'(t) = F(x(t), t)` for a jointly continuous vector field `F` is `C¹`
on `ℝ`. -/
theorem contDiff_one_of_hasDerivAt_ode
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x : ℝ → EuclideanSpace ℝ n}
    (hF_cont : Continuous (Function.uncurry F)) (hx : ∀ t, HasDerivAt x (F (x t) t) t) :
    ContDiff ℝ 1 x := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hx t).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hx t).deriv]
  exact hF_cont.comp (hx_cont.prodMk continuous_id)

end DefectHelpers

section Contraction

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Urabe's Newton-like periodic fixed-point operator** in perturbation coordinates `y = x - x₀`,
mapping `y : ℝ → EuclideanSpace ℝ n` to the periodic linear resolvent trajectory of the nonlinear
defect `(F(x₀(s) + y(s), s) - F(x₀(s), s) - A(s) y(s)) - (x₀'(s) - F(x₀(s), s))`. -/
def urabeNewtonMap (F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n)
    (x₀ x₀' : ℝ → EuclideanSpace ℝ n) (A : ℝ → Matrix n n ℝ) (T : ℝ)
    (y : ℝ → EuclideanSpace ℝ n) : ℝ → EuclideanSpace ℝ n :=
  urabePeriodicSol A T fun s ↦
    F (x₀ s + y s) s - F (x₀ s) s - euclidMulVec (A s) (y s) - (x₀' s - F (x₀ s) s)

/-- Definitional unfolding of `ODE.urabeNewtonMap`. -/
theorem urabeNewtonMap_def (F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n)
    (x₀ x₀' : ℝ → EuclideanSpace ℝ n) (A : ℝ → Matrix n n ℝ) (T : ℝ)
    (y : ℝ → EuclideanSpace ℝ n) :
    urabeNewtonMap F x₀ x₀' A T y =
      urabePeriodicSol A T fun s ↦
        F (x₀ s + y s) s - F (x₀ s) s - euclidMulVec (A s) (y s) - (x₀' s - F (x₀ s) s) := rfl

@[simp, grind =]
theorem urabeNewtonMap_apply (F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n)
    (x₀ x₀' : ℝ → EuclideanSpace ℝ n) (A : ℝ → Matrix n n ℝ) (T : ℝ)
    (y : ℝ → EuclideanSpace ℝ n) (t : ℝ) :
    urabeNewtonMap F x₀ x₀' A T y t =
      urabePeriodicSol A T
        (fun s ↦ F (x₀ s + y s) s - F (x₀ s) s - euclidMulVec (A s) (y s) -
          (x₀' s - F (x₀ s) s)) t := rfl

@[simp]
theorem urabeNewtonMap_zero (F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n)
    (x₀ x₀' : ℝ → EuclideanSpace ℝ n) (A : ℝ → Matrix n n ℝ) (T : ℝ) :
    urabeNewtonMap F x₀ x₀' A T 0 = urabePeriodicSol A T (fun s ↦ F (x₀ s) s - x₀' s) := by
  funext t
  exact congrArg (fun g ↦ urabePeriodicSol A T g t) (funext fun s ↦ by simp)

/-- Global derivative formula for `ODE.urabeNewtonMap F x₀ x₀' A T y`. -/
theorem hasDerivAt_urabeNewtonMap
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T : ℝ} {y : ℝ → EuclideanSpace ℝ n}
    (hA : Continuous A) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t) (hx₀'_cont : Continuous x₀')
    (hF_cont : Continuous (Function.uncurry F)) (hy : Continuous y) (t : ℝ) :
    HasDerivAt (urabeNewtonMap F x₀ x₀' A T y)
      (euclidMulVec (A t) (urabeNewtonMap F x₀ x₀' A T y t - y t) +
        F (x₀ t + y t) t - x₀' t) t := by
  have hx₀_cont : Continuous x₀ := continuous_iff_continuousAt.2 fun s ↦ (hx₀' s).continuousAt
  have hg := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont hy
  refine (hasDerivAt_urabePeriodicSol hA T hg t).congr_deriv ?_
  rw [urabeNewtonMap_apply, show (fun s ↦ F (x₀ s + y s) s - F (x₀ s) s -
      euclidMulVec (A s) (y s) - (x₀' s - F (x₀ s) s)) = urabeDefect F x₀ x₀' A y from rfl,
    urabeDefect_eq, euclidMulVec_sub]
  abel

/-- Periodicity of `ODE.urabeNewtonMap F x₀ x₀' A T y` for continuous `T`-periodic `y`. -/
theorem periodic_urabeNewtonMap
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T : ℝ} {y : ℝ → EuclideanSpace ℝ n}
    (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t) (hy : Continuous y) (hy_per : Function.Periodic y T) :
    Function.Periodic (urabeNewtonMap F x₀ x₀' A T y) T := by
  have hx₀_cont : Continuous x₀ := continuous_iff_continuousAt.2 fun s ↦ (hx₀' s).continuousAt
  exact periodic_urabePeriodicSol hA hAper
    (continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont hy)
    (periodic_urabeDefect hAper hx₀_per hx₀' hF_per hy_per) hI

/-- **Fixed-point characterization of `ODE.urabeNewtonMap`:** a continuous `T`-periodic
perturbation `y` is fixed by `ODE.urabeNewtonMap F x₀ x₀' A T` if and only if `x = x₀ + y` solves
`x'(t) = F(x(t), t)` everywhere on `ℝ`. -/
theorem isFixedPt_urabeNewtonMap_iff
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T : ℝ} {y : ℝ → EuclideanSpace ℝ n}
    (hA : Continuous A) (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t) (hx₀'_cont : Continuous x₀')
    (hF_cont : Continuous (Function.uncurry F)) (hy : Continuous y)
    (hy_per : Function.Periodic y T) :
    urabeNewtonMap F x₀ x₀' A T y = y ↔
      ∀ t, HasDerivAt (fun s ↦ x₀ s + y s) (F (x₀ t + y t) t) t := by
  refine ⟨fun hfix t ↦ ?_, fun hsol ↦ ?_⟩
  · have hy' := hasDerivAt_urabeNewtonMap (T := T) hA hx₀' hx₀'_cont hF_cont hy t
    rw [hfix, sub_self, euclidMulVec_zero, zero_add] at hy'
    exact ((hx₀' t).add hy').congr_deriv (by abel)
  · have hx₀_cont : Continuous x₀ := continuous_iff_continuousAt.2 fun s ↦ (hx₀' s).continuousAt
    have hg := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont hy
    have hy' (t : ℝ) :
        HasDerivAt y (euclidMulVec (A t) (y t) + urabeDefect F x₀ x₀' A y t) t := by
      have hsub : HasDerivAt (fun s ↦ (x₀ s + y s) - x₀ s)
          (euclidMulVec (A t) (y t) + urabeDefect F x₀ x₀' A y t) t :=
        ((hsol t).sub (hx₀' t)).congr_deriv (by rw [urabeDefect_eq]; abel)
      simpa only [add_sub_cancel_left] using hsub
    exact (eq_urabePeriodicSol_of_periodic hA hg hI hy' hy_per).symm

/-- **Quantitative a posteriori error bound (monotone `M` form):** any `T`-periodic solution
`xStar` of `x'(t) = F(x(t), t)` lying in the closed `δ`-tube around `x₀` satisfies
`‖xStar t - x₀ t‖ ≤ M * r / (1 - κ) ≤ δ` whenever `urabePropagationBound A T ≤ M`,
`Δ * M ≤ κ`, `κ < 1`, and `κ ≤ 1 - M * r / δ`. -/
theorem urabe_periodic_error_bound_of_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ M : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1) (hM : urabePropagationBound A T ≤ M)
    (hΔM : Δ * M ≤ κ) (hκ_rad : κ ≤ 1 - M * r / δ)
    {xStar : ℝ → EuclideanSpace ℝ n} (hxStar_per : Function.Periodic xStar T)
    (hxStar' : ∀ t, HasDerivAt xStar (F (xStar t) t) t)
    (hxStar_tube : ∀ t, ‖xStar t - x₀ t‖ ≤ δ) :
    (∀ t, ‖xStar t - x₀ t‖ ≤ M * r / (1 - κ)) ∧ M * r / (1 - κ) ≤ δ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans
    (hDF 0 (x₀ 0) (by rw [sub_self, norm_zero]; exact hδ.le)).2
  have hM0 : 0 ≤ M := (urabePropagationBound_nonneg A T).trans hM
  have hMr_le : M * r ≤ (1 - κ) * δ := by
    have hdiv : M * r / δ ≤ 1 - κ := by linarith
    exact (div_le_iff₀ hδ).1 hdiv
  have hrad_le : M * r / (1 - κ) ≤ δ :=
    (div_le_iff₀ (sub_pos.2 hκ1)).2 (by linarith)
  let y : ℝ → EuclideanSpace ℝ n := fun t ↦ xStar t - x₀ t
  have hx₀_cont : Continuous x₀ := continuous_iff_continuousAt.2 fun s ↦ (hx₀' s).continuousAt
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.2 fun s ↦ (hxStar' s).continuousAt
  have hy_cont : Continuous y := hxStar_cont.sub hx₀_cont
  have hy_per : Function.Periodic y T := hxStar_per.sub hx₀_per
  have hy_fix : urabeNewtonMap F x₀ x₀' A T y = y :=
    (isFixedPt_urabeNewtonMap_iff hA hI hx₀' hx₀'_cont hF_cont hy_cont hy_per).2 fun t ↦ by
      simpa only [y, add_sub_cancel] using hxStar' t
  let yBCF : ℝ →ᵇ EuclideanSpace ℝ n :=
    BoundedContinuousFunction.ofNormedAddCommGroup y hy_cont δ hxStar_tube
  have hy_le_norm (s : ℝ) : ‖y s‖ ≤ ‖yBCF‖ := BoundedContinuousFunction.norm_coe_le_norm yBCF s
  have hg_cont := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont hy_cont
  have hg_per := periodic_urabeDefect hAper hx₀_per hx₀' hF_per hy_per
  have hpt (t : ℝ) : ‖y t‖ ≤ κ * ‖yBCF‖ + M * r := by
    have hsol : y t = urabePeriodicSol A T (urabeDefect F x₀ x₀' A y) t := by
      conv_lhs => rw [← hy_fix]
      rfl
    rw [hsol]
    have hg_bound (s : ℝ) (_ : s ∈ Set.Icc 0 T) :
        ‖urabeDefect F x₀ x₀' A y s‖ ≤ Δ * ‖yBCF‖ + r := by
      have h₁ := norm_urabeDefect_le hδ hr hDF hxStar_tube s
      have h₂ := mul_le_mul_of_nonneg_left (hy_le_norm s) hΔ0
      linarith
    have hB0 : 0 ≤ Δ * ‖yBCF‖ + r := by positivity
    calc ‖urabePeriodicSol A T (urabeDefect F x₀ x₀' A y) t‖
        ≤ urabePropagationBound A T * (Δ * ‖yBCF‖ + r) :=
          norm_urabePeriodicSol_le hA hT hAper hg_cont hg_per hI hg_bound t
      _ ≤ M * (Δ * ‖yBCF‖ + r) := mul_le_mul_of_nonneg_right hM hB0
      _ = (Δ * M) * ‖yBCF‖ + M * r := by ring
      _ ≤ κ * ‖yBCF‖ + M * r := by
          have h₃ := mul_le_mul_of_nonneg_right hΔM (norm_nonneg yBCF)
          linarith
  have hκ0 : 0 ≤ κ := (mul_nonneg hΔ0 hM0).trans hΔM
  have hnorm_bcf : ‖yBCF‖ ≤ κ * ‖yBCF‖ + M * r :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 hpt
  have hnorm_div : ‖yBCF‖ ≤ M * r / (1 - κ) :=
    (le_div_iff₀ (sub_pos.2 hκ1)).2 (by linarith)
  exact ⟨fun t ↦ (hy_le_norm t).trans hnorm_div, hrad_le⟩

/-- **Strict multidimensional interior bound (monotone `M` form):** when `2 ≤ Fintype.card n`,
every `T`-periodic solution `xStar` of `x'(t) = F(x(t), t)` lying in the closed `δ`-tube around
`x₀` satisfies the strict enclosure `‖xStar t - x₀ t‖ < δ` for all `t : ℝ`. -/
theorem urabe_periodic_strict_bound_of_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ M : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hM : urabePropagationBound A T ≤ M)
    (hΔM : Δ * M ≤ κ) (hκ_rad : κ ≤ 1 - M * r / δ)
    (hn : 2 ≤ Fintype.card n)
    {xStar : ℝ → EuclideanSpace ℝ n} (hxStar_per : Function.Periodic xStar T)
    (hxStar' : ∀ t, HasDerivAt xStar (F (xStar t) t) t)
    (hxStar_tube : ∀ t, ‖xStar t - x₀ t‖ ≤ δ) (t : ℝ) :
    ‖xStar t - x₀ t‖ < δ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans
    (hDF 0 (x₀ 0) (by rw [sub_self, norm_zero]; exact hδ.le)).2
  have hMr_le : M * r ≤ (1 - κ) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  have hMB_le : M * (Δ * δ + r) ≤ δ := by
    have h₁ : (Δ * M) * δ ≤ κ * δ := mul_le_mul_of_nonneg_right hΔM hδ.le
    linarith
  let y : ℝ → EuclideanSpace ℝ n := fun s ↦ xStar s - x₀ s
  have hx₀_cont : Continuous x₀ := continuous_iff_continuousAt.2 fun s ↦ (hx₀' s).continuousAt
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.2 fun s ↦ (hxStar' s).continuousAt
  have hy_cont : Continuous y := hxStar_cont.sub hx₀_cont
  have hy_per : Function.Periodic y T := hxStar_per.sub hx₀_per
  have hy_fix : urabeNewtonMap F x₀ x₀' A T y = y :=
    (isFixedPt_urabeNewtonMap_iff hA hI hx₀' hx₀'_cont hF_cont hy_cont hy_per).2 fun s ↦ by
      simpa only [y, add_sub_cancel] using hxStar' s
  have hg_cont := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont hy_cont
  have hg_per := periodic_urabeDefect hAper hx₀_per hx₀' hF_per hy_per
  have hg_le (s : ℝ) : ‖urabeDefect F x₀ x₀' A y s‖ ≤ Δ * δ + r := by
    have h₁ := norm_urabeDefect_le hδ hr hDF hxStar_tube s
    have h₂ := mul_le_mul_of_nonneg_left (hxStar_tube s) hΔ0
    linarith
  have hsol : y t = urabePeriodicSol A T (urabeDefect F x₀ x₀' A y) t := by
    conv_lhs => rw [← hy_fix]
    rfl
  change ‖y t‖ < δ
  rw [hsol]
  have hB0 : 0 ≤ Δ * δ + r := by positivity
  rcases eq_or_lt_of_le hB0 with hB_zero | hB_pos
  · have hg_zero : urabeDefect F x₀ x₀' A y = 0 := by
      ext s i
      have hs0 : urabeDefect F x₀ x₀' A y s = 0 :=
        norm_le_zero_iff.1 ((hg_le s).trans hB_zero.symm.le)
      simp [hs0]
    rw [hg_zero, urabePeriodicSol_zero, norm_zero]
    exact hδ
  · calc ‖urabePeriodicSol A T (urabeDefect F x₀ x₀' A y) t‖
        < urabePropagationBound A T * (Δ * δ + r) :=
          norm_urabePeriodicSol_lt hA hT hAper hg_cont hg_per hI hn hB_pos
            (fun s _ ↦ hg_le s) t
      _ ≤ M * (Δ * δ + r) := mul_le_mul_of_nonneg_right hM hB_pos.le
      _ ≤ δ := hMB_le

/-- **Urabe's periodic existence, uniqueness, and error-bound theorem (monotone `M` form):**
under Urabe's contraction and self-mapping hypotheses with any upper bound
`urabePropagationBound A T ≤ M`, there exists a unique `T`-periodic solution `xStar` of
`x'(t) = F(x(t), t)` within the closed `δ`-tube around `x₀`; furthermore, `xStar` is `C¹`,
satisfies `‖xStar t - x₀ t‖ ≤ M * r / (1 - κ) ≤ δ` everywhere, and satisfies the strict interior
bound `‖xStar t - x₀ t‖ < δ` whenever `2 ≤ Fintype.card n`. -/
theorem urabe_periodic_contraction_of_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ M : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1) (hM : urabePropagationBound A T ≤ M)
    (hΔM : Δ * M ≤ κ) (hκ_rad : κ ≤ 1 - M * r / δ) :
    ∃ xStar : ℝ → EuclideanSpace ℝ n,
      (Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ) ∧
      ContDiff ℝ 1 xStar ∧
      (∀ t, ‖xStar t - x₀ t‖ ≤ M * r / (1 - κ)) ∧
      M * r / (1 - κ) ≤ δ ∧
      (2 ≤ Fintype.card n → ∀ t, ‖xStar t - x₀ t‖ < δ) ∧
      ∀ y : ℝ → EuclideanSpace ℝ n,
        Function.Periodic y T →
        (∀ t, HasDerivAt y (F (y t) t) t) →
        (∀ t, ‖y t - x₀ t‖ ≤ δ) →
        y = xStar := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans
    (hDF 0 (x₀ 0) (by rw [sub_self, norm_zero]; exact hδ.le)).2
  have hM0 : 0 ≤ M := (urabePropagationBound_nonneg A T).trans hM
  have hκ0 : 0 ≤ κ := (mul_nonneg hΔ0 hM0).trans hΔM
  have hMr_le : M * r ≤ (1 - κ) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  have hMB_le : M * (Δ * δ + r) ≤ δ := by
    have h₁ : (Δ * M) * δ ≤ κ * δ := mul_le_mul_of_nonneg_right hΔM hδ.le
    linarith
  have hx₀_cont : Continuous x₀ := continuous_iff_continuousAt.2 fun s ↦ (hx₀' s).continuousAt
  let S : Set (ℝ →ᵇ EuclideanSpace ℝ n) := {y | Function.Periodic y T ∧ ∀ t, ‖y t‖ ≤ δ}
  have hS_closed : IsClosed S := by
    have h₁ : IsClosed {y : ℝ →ᵇ EuclideanSpace ℝ n | Function.Periodic y T} := by
      simpa only [Function.Periodic, Set.ofPred_forall] using
        isClosed_iInter fun t ↦ isClosed_eq
          (BoundedContinuousFunction.lipschitz_eval_const (t + T)).continuous
          (BoundedContinuousFunction.lipschitz_eval_const t).continuous
    have h₂ : IsClosed {y : ℝ →ᵇ EuclideanSpace ℝ n | ∀ t, ‖y t‖ ≤ δ} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun t ↦ isClosed_le
          (BoundedContinuousFunction.lipschitz_eval_const t).continuous.norm
          continuous_const
    exact h₁.inter h₂
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let y₀ : S := ⟨0, ⟨fun _ ↦ rfl, fun _ ↦ by simpa using hδ.le⟩⟩
  have hmap_bound (y : S) (t : ℝ) : ‖urabeNewtonMap F x₀ x₀' A T y.1 t‖ ≤ δ := by
    have hg_cont := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont y.1.continuous
    have hg_per := periodic_urabeDefect hAper hx₀_per hx₀' hF_per y.2.1
    have hg_le (s : ℝ) (_ : s ∈ Set.Icc 0 T) : ‖urabeDefect F x₀ x₀' A y.1 s‖ ≤ Δ * δ + r := by
      have h₁ := norm_urabeDefect_le hδ hr hDF y.2.2 s
      have h₂ := mul_le_mul_of_nonneg_left (y.2.2 s) hΔ0
      linarith
    calc ‖urabeNewtonMap F x₀ x₀' A T y.1 t‖
        ≤ urabePropagationBound A T * (Δ * δ + r) :=
          norm_urabePeriodicSol_le hA hT hAper hg_cont hg_per hI hg_le t
      _ ≤ M * (Δ * δ + r) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ ≤ δ := hMB_le
  have hmap_cont (y : S) : Continuous (urabeNewtonMap F x₀ x₀' A T y.1) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_urabeNewtonMap hA hx₀' hx₀'_cont hF_cont y.1.continuous t).continuousAt
  have hmap_per (y : S) : Function.Periodic (urabeNewtonMap F x₀ x₀' A T y.1) T :=
    periodic_urabeNewtonMap hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per
      y.1.continuous y.2.1
  let Ψ : S → S := fun y ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
        (urabeNewtonMap F x₀ x₀' A T y.1) (hmap_cont y) δ (hmap_bound y),
      ⟨hmap_per y, hmap_bound y⟩⟩
  let K : ℝ≥0 := ⟨κ, hκ0⟩
  have hContract : ContractingWith K Ψ := by
    refine ⟨by exact_mod_cast hκ1, lipschitzWith_iff_dist_le_mul.2 fun y₁ y₂ ↦ ?_⟩
    change dist (Ψ y₁).1 (Ψ y₂).1 ≤ κ * dist y₁ y₂
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hκ0 dist_nonneg)).2 fun t ↦ ?_
    rw [dist_eq_norm]
    change ‖urabeNewtonMap F x₀ x₀' A T y₁.1 t - urabeNewtonMap F x₀ x₀' A T y₂.1 t‖ ≤
      κ * dist y₁ y₂
    have hg₁ := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont y₁.1.continuous
    have hg₂ := continuous_urabeDefect hA hx₀_cont hx₀'_cont hF_cont y₂.1.continuous
    have hg₁_per := periodic_urabeDefect hAper hx₀_per hx₀' hF_per y₁.2.1
    have hg₂_per := periodic_urabeDefect hAper hx₀_per hx₀' hF_per y₂.2.1
    change ‖urabePeriodicSol A T (urabeDefect F x₀ x₀' A y₁.1) t -
        urabePeriodicSol A T (urabeDefect F x₀ x₀' A y₂.1) t‖ ≤ κ * dist y₁ y₂
    rw [← urabePeriodicSol_sub hA T hg₁ hg₂ t]
    have hdiff_le (s : ℝ) (_ : s ∈ Set.Icc 0 T) :
        ‖(urabeDefect F x₀ x₀' A y₁.1 - urabeDefect F x₀ x₀' A y₂.1) s‖ ≤ Δ * dist y₁ y₂ := by
      have hx₁ : x₀ s + y₁.1 s ∈ Metric.closedBall (x₀ s) δ := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact y₁.2.2 s
      have hx₂ : x₀ s + y₂.1 s ∈ Metric.closedBall (x₀ s) δ := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact y₂.2.2 s
      have hmvt := norm_sub_euclidMulVec_le_of_norm_fderiv_le
        (fun x hx ↦ (hDF s x hx).1) (fun x hx ↦ (hDF s x hx).2) hx₁ hx₂
      have heq_s : (urabeDefect F x₀ x₀' A y₁.1 - urabeDefect F x₀ x₀' A y₂.1) s =
          (F (x₀ s + y₁.1 s) s - euclidMulVec (A s) (x₀ s + y₁.1 s)) -
            (F (x₀ s + y₂.1 s) s - euclidMulVec (A s) (x₀ s + y₂.1 s)) := by
        simp only [Pi.sub_apply, urabeDefect_eq, euclidMulVec_add]
        abel
      have hsub_s : (x₀ s + y₁.1 s) - (x₀ s + y₂.1 s) = y₁.1 s - y₂.1 s := by abel
      rw [heq_s]
      rw [hsub_s, ← dist_eq_norm] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.dist_coe_le_dist (f := y₁.1) (g := y₂.1) s) hΔ0)
    calc ‖urabePeriodicSol A T (urabeDefect F x₀ x₀' A y₁.1 - urabeDefect F x₀ x₀' A y₂.1) t‖
        ≤ urabePropagationBound A T * (Δ * dist y₁ y₂) :=
          norm_urabePeriodicSol_le hA hT hAper (hg₁.sub hg₂) (hg₁_per.sub hg₂_per) hI hdiff_le t
      _ ≤ M * (Δ * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_right hM (mul_nonneg hΔ0 dist_nonneg)
      _ = (Δ * M) * dist y₁ y₂ := by ring
      _ ≤ κ * dist y₁ y₂ := mul_le_mul_of_nonneg_right hΔM dist_nonneg
  obtain ⟨yStar, hyStar_fix, _, _⟩ := hContract.exists_fixedPoint y₀ (edist_ne_top _ _)
  have hyStar_eq : urabeNewtonMap F x₀ x₀' A T yStar.1 = yStar.1 := by
    ext t i
    exact congrArg (fun u : S ↦ u.1 t i) hyStar_fix
  let xStar : ℝ → EuclideanSpace ℝ n := fun t ↦ x₀ t + yStar.1 t
  have hxStar_per : Function.Periodic xStar T := hx₀_per.add yStar.2.1
  have hxStar' : ∀ t, HasDerivAt xStar (F (xStar t) t) t :=
    (isFixedPt_urabeNewtonMap_iff hA hI hx₀' hx₀'_cont hF_cont yStar.1.continuous
      yStar.2.1).1 hyStar_eq
  have hxStar_tube : ∀ t, ‖xStar t - x₀ t‖ ≤ δ := fun t ↦ by
    simpa only [xStar, add_sub_cancel_left] using yStar.2.2 t
  have herr := urabe_periodic_error_bound_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont
    hF_per hr hDF hδ hκ1 hM hΔM hκ_rad hxStar_per hxStar' hxStar_tube
  refine ⟨xStar, ⟨hxStar_per, hxStar', hxStar_tube⟩,
    contDiff_one_of_hasDerivAt_ode hF_cont hxStar', herr.1, herr.2,
    fun hn ↦ urabe_periodic_strict_bound_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont
      hF_per hr hDF hδ hM hΔM hκ_rad hn hxStar_per hxStar' hxStar_tube,
    fun x hx_per hx' hx_tube ↦ ?_⟩
  have hx_cont : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx' t).continuousAt
  let w : ℝ → EuclideanSpace ℝ n := fun t ↦ x t - x₀ t
  have hw_cont : Continuous w := hx_cont.sub hx₀_cont
  have hw_per : Function.Periodic w T := hx_per.sub hx₀_per
  have hw_fix_fn : urabeNewtonMap F x₀ x₀' A T w = w :=
    (isFixedPt_urabeNewtonMap_iff hA hI hx₀' hx₀'_cont hF_cont hw_cont hw_per).2 fun t ↦ by
      simpa only [w, add_sub_cancel] using hx' t
  let wS : S := ⟨BoundedContinuousFunction.ofNormedAddCommGroup w hw_cont δ hx_tube,
    ⟨hw_per, hx_tube⟩⟩
  have hwS_fix : Function.IsFixedPt Ψ wS := by
    ext t i
    exact congrArg (fun f : ℝ → EuclideanSpace ℝ n ↦ f t i) hw_fix_fn
  have hwS_eq : wS = yStar := hContract.fixedPoint_unique' hwS_fix hyStar_fix
  funext t
  have hwt : x t - x₀ t = yStar.1 t := congrArg (fun u : S ↦ u.1 t) hwS_eq
  calc x t = x₀ t + (x t - x₀ t) := (add_sub_cancel _ _).symm
    _ = xStar t := by rw [hwt]

/-- **Urabe's periodic existence and uniqueness theorem (monotone `M` form):** unique existence of
a `T`-periodic solution `xStar` of `x'(t) = F(x(t), t)` satisfying `‖xStar t - x₀ t‖ ≤ δ` for all
`t : ℝ`. -/
theorem urabe_periodic_existsUnique_of_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ M : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1) (hM : urabePropagationBound A T ≤ M)
    (hΔM : Δ * M ≤ κ) (hκ_rad : κ ≤ 1 - M * r / δ) :
    ∃! xStar : ℝ → EuclideanSpace ℝ n,
      Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ := by
  obtain ⟨xStar, hxStar, _, _, _, _, huniq⟩ := urabe_periodic_contraction_of_le hT hA hAper hI
    hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr hDF hδ hκ1 hM hΔM hκ_rad
  exact ⟨xStar, hxStar, fun y hy ↦ huniq y hy.1 hy.2.1 hy.2.2⟩

/-- **Urabe's periodic existence, uniqueness, and error-bound theorem (exact
`ODE.urabePropagationBound` form):** specialization of `ODE.urabe_periodic_contraction_of_le` to
`M = urabePropagationBound A T`. -/
theorem urabe_periodic_contraction
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1)
    (hΔM : Δ * urabePropagationBound A T ≤ κ)
    (hκ_rad : κ ≤ 1 - urabePropagationBound A T * r / δ) :
    ∃ xStar : ℝ → EuclideanSpace ℝ n,
      (Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ) ∧
      ContDiff ℝ 1 xStar ∧
      (∀ t, ‖xStar t - x₀ t‖ ≤ urabePropagationBound A T * r / (1 - κ)) ∧
      urabePropagationBound A T * r / (1 - κ) ≤ δ ∧
      (2 ≤ Fintype.card n → ∀ t, ‖xStar t - x₀ t‖ < δ) ∧
      ∀ y : ℝ → EuclideanSpace ℝ n,
        Function.Periodic y T →
        (∀ t, HasDerivAt y (F (y t) t) t) →
        (∀ t, ‖y t - x₀ t‖ ≤ δ) →
        y = xStar :=
  urabe_periodic_contraction_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr hDF
    hδ hκ1 le_rfl hΔM hκ_rad

/-- **Urabe's periodic existence and uniqueness theorem (exact `ODE.urabePropagationBound`
form).** -/
theorem urabe_periodic_existsUnique
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1)
    (hΔM : Δ * urabePropagationBound A T ≤ κ)
    (hκ_rad : κ ≤ 1 - urabePropagationBound A T * r / δ) :
    ∃! xStar : ℝ → EuclideanSpace ℝ n,
      Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ :=
  urabe_periodic_existsUnique_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr hDF
    hδ hκ1 le_rfl hΔM hκ_rad

/-- **Quantitative a posteriori error bound (exact `ODE.urabePropagationBound` form).** -/
theorem urabe_periodic_error_bound
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1)
    (hΔM : Δ * urabePropagationBound A T ≤ κ)
    (hκ_rad : κ ≤ 1 - urabePropagationBound A T * r / δ)
    {xStar : ℝ → EuclideanSpace ℝ n} (hxStar_per : Function.Periodic xStar T)
    (hxStar' : ∀ t, HasDerivAt xStar (F (xStar t) t) t)
    (hxStar_tube : ∀ t, ‖xStar t - x₀ t‖ ≤ δ) :
    (∀ t, ‖xStar t - x₀ t‖ ≤ urabePropagationBound A T * r / (1 - κ)) ∧
      urabePropagationBound A T * r / (1 - κ) ≤ δ :=
  urabe_periodic_error_bound_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr hDF
    hδ hκ1 le_rfl hΔM hκ_rad hxStar_per hxStar' hxStar_tube

/-- **Strict multidimensional interior bound (exact `ODE.urabePropagationBound` form).** -/
theorem urabe_periodic_strict_bound
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {T δ r Δ κ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hDF : ∀ t x, ‖x - x₀ t‖ ≤ δ →
      DifferentiableAt ℝ (fun y ↦ F y t) x ∧ ‖fderiv ℝ (fun y ↦ F y t) x - euclidCLM (A t)‖ ≤ Δ)
    (hδ : 0 < δ)
    (hΔM : Δ * urabePropagationBound A T ≤ κ)
    (hκ_rad : κ ≤ 1 - urabePropagationBound A T * r / δ)
    (hn : 2 ≤ Fintype.card n)
    {xStar : ℝ → EuclideanSpace ℝ n} (hxStar_per : Function.Periodic xStar T)
    (hxStar' : ∀ t, HasDerivAt xStar (F (xStar t) t) t)
    (hxStar_tube : ∀ t, ‖xStar t - x₀ t‖ ≤ δ) (t : ℝ) :
    ‖xStar t - x₀ t‖ < δ :=
  urabe_periodic_strict_bound_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr hDF
    hδ le_rfl hΔM hκ_rad hn hxStar_per hxStar' hxStar_tube t

/-- **Urabe's periodic contraction theorem for matrix Jacobians in Frobenius norm (monotone `M`
form):** corollary of `ODE.urabe_periodic_contraction_of_le` when `y ↦ F y t` has matrix Jacobian
`J x t` satisfying `matrixFrobeniusNorm (J x t - A t) ≤ Δ` on `‖x - x₀ t‖ ≤ δ`. -/
theorem urabe_periodic_contraction_of_frobenius_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {J : EuclideanSpace ℝ n → ℝ → Matrix n n ℝ}
    {T δ r Δ κ M : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hJ : ∀ t x, ‖x - x₀ t‖ ≤ δ → HasFDerivAt (fun y ↦ F y t) (euclidCLM (J x t)) x)
    (hJF : ∀ t x, ‖x - x₀ t‖ ≤ δ → matrixFrobeniusNorm (J x t - A t) ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1) (hM : urabePropagationBound A T ≤ M)
    (hΔM : Δ * M ≤ κ) (hκ_rad : κ ≤ 1 - M * r / δ) :
    ∃ xStar : ℝ → EuclideanSpace ℝ n,
      (Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ) ∧
      ContDiff ℝ 1 xStar ∧
      (∀ t, ‖xStar t - x₀ t‖ ≤ M * r / (1 - κ)) ∧
      M * r / (1 - κ) ≤ δ ∧
      (2 ≤ Fintype.card n → ∀ t, ‖xStar t - x₀ t‖ < δ) ∧
      ∀ y : ℝ → EuclideanSpace ℝ n,
        Function.Periodic y T →
        (∀ t, HasDerivAt y (F (y t) t) t) →
        (∀ t, ‖y t - x₀ t‖ ≤ δ) →
        y = xStar := by
  refine urabe_periodic_contraction_of_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr
    (fun t x hx ↦ ⟨(hJ t x hx).differentiableAt, ?_⟩) hδ hκ1 hM hΔM hκ_rad
  rw [(hJ t x hx).fderiv, ← euclidCLM_sub]
  exact (opNorm_euclidCLM_le_matrixFrobeniusNorm (J x t - A t)).trans (hJF t x hx)

/-- **Urabe's periodic contraction theorem for matrix Jacobians in Frobenius norm (exact
`ODE.urabePropagationBound` form).** -/
theorem urabe_periodic_contraction_of_frobenius
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {J : EuclideanSpace ℝ n → ℝ → Matrix n n ℝ}
    {T δ r Δ κ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hJ : ∀ t x, ‖x - x₀ t‖ ≤ δ → HasFDerivAt (fun y ↦ F y t) (euclidCLM (J x t)) x)
    (hJF : ∀ t x, ‖x - x₀ t‖ ≤ δ → matrixFrobeniusNorm (J x t - A t) ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1)
    (hΔM : Δ * urabePropagationBound A T ≤ κ)
    (hκ_rad : κ ≤ 1 - urabePropagationBound A T * r / δ) :
    ∃ xStar : ℝ → EuclideanSpace ℝ n,
      (Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ) ∧
      ContDiff ℝ 1 xStar ∧
      (∀ t, ‖xStar t - x₀ t‖ ≤ urabePropagationBound A T * r / (1 - κ)) ∧
      urabePropagationBound A T * r / (1 - κ) ≤ δ ∧
      (2 ≤ Fintype.card n → ∀ t, ‖xStar t - x₀ t‖ < δ) ∧
      ∀ y : ℝ → EuclideanSpace ℝ n,
        Function.Periodic y T →
        (∀ t, HasDerivAt y (F (y t) t) t) →
        (∀ t, ‖y t - x₀ t‖ ≤ δ) →
        y = xStar :=
  urabe_periodic_contraction_of_frobenius_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per
    hr hJ hJF hδ hκ1 le_rfl hΔM hκ_rad

/-- **Urabe's periodic existence and uniqueness theorem for matrix Jacobians in Frobenius norm
(monotone `M` form).** -/
theorem urabe_periodic_existsUnique_of_frobenius_le
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {J : EuclideanSpace ℝ n → ℝ → Matrix n n ℝ}
    {T δ r Δ κ M : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hJ : ∀ t x, ‖x - x₀ t‖ ≤ δ → HasFDerivAt (fun y ↦ F y t) (euclidCLM (J x t)) x)
    (hJF : ∀ t x, ‖x - x₀ t‖ ≤ δ → matrixFrobeniusNorm (J x t - A t) ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1) (hM : urabePropagationBound A T ≤ M)
    (hΔM : Δ * M ≤ κ) (hκ_rad : κ ≤ 1 - M * r / δ) :
    ∃! xStar : ℝ → EuclideanSpace ℝ n,
      Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ := by
  obtain ⟨xStar, hxStar, _, _, _, _, huniq⟩ := urabe_periodic_contraction_of_frobenius_le hT hA
    hAper hI hx₀_per hx₀' hx₀'_cont hF_cont hF_per hr hJ hJF hδ hκ1 hM hΔM hκ_rad
  exact ⟨xStar, hxStar, fun y hy ↦ huniq y hy.1 hy.2.1 hy.2.2⟩

/-- **Urabe's periodic existence and uniqueness theorem for matrix Jacobians in Frobenius norm
(exact `ODE.urabePropagationBound` form).** -/
theorem urabe_periodic_existsUnique_of_frobenius
    {F : EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n} {x₀ x₀' : ℝ → EuclideanSpace ℝ n}
    {A : ℝ → Matrix n n ℝ} {J : EuclideanSpace ℝ n → ℝ → Matrix n n ℝ}
    {T δ r Δ κ : ℝ}
    (hT : 0 < T) (hA : Continuous A) (hAper : Function.Periodic A T)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hx₀_per : Function.Periodic x₀ T) (hx₀' : ∀ t, HasDerivAt x₀ (x₀' t) t)
    (hx₀'_cont : Continuous x₀') (hF_cont : Continuous (Function.uncurry F))
    (hF_per : ∀ x t, F x (t + T) = F x t)
    (hr : ∀ t, ‖x₀' t - F (x₀ t) t‖ ≤ r)
    (hJ : ∀ t x, ‖x - x₀ t‖ ≤ δ → HasFDerivAt (fun y ↦ F y t) (euclidCLM (J x t)) x)
    (hJF : ∀ t x, ‖x - x₀ t‖ ≤ δ → matrixFrobeniusNorm (J x t - A t) ≤ Δ)
    (hδ : 0 < δ) (hκ1 : κ < 1)
    (hΔM : Δ * urabePropagationBound A T ≤ κ)
    (hκ_rad : κ ≤ 1 - urabePropagationBound A T * r / δ) :
    ∃! xStar : ℝ → EuclideanSpace ℝ n,
      Function.Periodic xStar T ∧
        (∀ t, HasDerivAt xStar (F (xStar t) t) t) ∧
        ∀ t, ‖xStar t - x₀ t‖ ≤ δ :=
  urabe_periodic_existsUnique_of_frobenius_le hT hA hAper hI hx₀_per hx₀' hx₀'_cont hF_cont
    hF_per hr hJ hJF hδ hκ1 le_rfl hΔM hκ_rad

end Contraction

/-! ### Two-Dimensional Nonlinear Witness and Resonant Non-Existence Counterexample -/

section Witnesses

/-- Damped-rotational planar linear part `A₀ = [[-2, 1], [-1, -2]]` for the concrete two-dimensional
nonlinear Urabe witness. -/
def urabeWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then -1 else -2)

/-- Definitional unfolding of `ODE.urabeWitnessMatrix`. -/
theorem urabeWitnessMatrix_def :
    urabeWitnessMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then -1 else -2) := rfl

@[simp, grind =]
theorem urabeWitnessMatrix_apply (i j : Fin 2) :
    urabeWitnessMatrix i j =
      if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then -1 else -2) := rfl

/-- Nonautonomous nonlinear planar vector field
`F(x, t) = A₀ x + (1 / 10) (sin x₁, sin x₀)ᵀ + (1 / 10) (cos t, sin t)ᵀ` on
`EuclideanSpace ℝ (Fin 2)`. -/
def urabeWitnessField (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclidMulVec urabeWitnessMatrix x +
    (1 / 10 : ℝ) •
      (Real.sin (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin (x 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
    (1 / 10 : ℝ) •
      (Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Definitional unfolding of `ODE.urabeWitnessField`. -/
theorem urabeWitnessField_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    urabeWitnessField x t =
      euclidMulVec urabeWitnessMatrix x +
        (1 / 10 : ℝ) •
          (Real.sin (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            Real.sin (x 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        (1 / 10 : ℝ) •
          (Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := rfl

@[simp, grind =]
theorem urabeWitnessField_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    urabeWitnessField x t i =
      euclidMulVec urabeWitnessMatrix x i +
        (1 / 10 : ℝ) * (if i = 0 then Real.sin (x 1) else Real.sin (x 0)) +
        (1 / 10 : ℝ) * (if i = 0 then Real.cos t else Real.sin t) := by
  fin_cases i <;> simp [urabeWitnessField_def]

private def urabeWitnessSkew : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)

private def urabeWitnessRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • urabeWitnessSkew

private theorem urabeWitnessRot_zero : urabeWitnessRot 0 = 1 := by
  simp [urabeWitnessRot]

private theorem urabeWitnessRot_two_pi : urabeWitnessRot (2 * Real.pi) = 1 := by
  simp [urabeWitnessRot]

private theorem urabeWitnessRot_mul_neg (t s : ℝ) :
    urabeWitnessRot t * urabeWitnessRot (-s) = urabeWitnessRot (t - s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [urabeWitnessRot, urabeWitnessSkew, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_sub, Real.sin_sub] <;> ring

private theorem matrixFrobeniusSq_urabeWitnessRot (θ : ℝ) :
    matrixFrobeniusSq (urabeWitnessRot θ) = 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [matrixFrobeniusSq_def]
  simp only [Fin.sum_univ_two, urabeWitnessRot, urabeWitnessSkew, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, h01, h10]
  linear_combination 2 * Real.cos_sq_add_sin_sq θ

private theorem dysonSeriesLeft_urabeWitnessMatrix (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) t =
      Real.exp (-2 * t) • urabeWitnessRot t := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Real.exp (-2 * s) • urabeWitnessRot s
  have hf (s : ℝ) : HasDerivAt f (urabeWitnessMatrix * f s) s := by
    have he : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (Real.exp (-2 * s) * (-2)) s :=
      (((hasDerivAt_id' s).const_mul (-2)).exp).congr_deriv (by ring)
    have hc₁ : HasDerivAt (fun r ↦ Real.exp (-2 * r) * Real.cos r)
        (Real.exp (-2 * s) * (-2) * Real.cos s + Real.exp (-2 * s) * (-Real.sin s)) s :=
      he.mul (Real.hasDerivAt_cos s)
    have hc₂ : HasDerivAt (fun r ↦ Real.exp (-2 * r) * Real.sin r)
        (Real.exp (-2 * s) * (-2) * Real.sin s + Real.exp (-2 * s) * Real.cos s) s :=
      he.mul (Real.hasDerivAt_sin s)
    have hsum := (hc₁.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      (hc₂.smul_const urabeWitnessSkew)
    have hf_eq : ((fun r ↦ (Real.exp (-2 * r) * Real.cos r) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        fun r ↦ (Real.exp (-2 * r) * Real.sin r) • urabeWitnessSkew) = f := by
      ext r i j
      simp [f, urabeWitnessRot, Matrix.add_apply, Matrix.smul_apply, mul_assoc]
    rw [hf_eq] at hsum
    refine hsum.congr_deriv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, urabeWitnessRot, urabeWitnessSkew, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have heq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hf t
  simpa [f, urabeWitnessRot_zero] using heq.symm

private theorem dysonSeries_neg_urabeWitnessMatrix (s : ℝ) :
    TauCeti.dysonSeries (-(fun _ : ℝ ↦ urabeWitnessMatrix)) s =
      Real.exp (2 * s) • urabeWitnessRot (-s) := by
  have hprod : TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) s *
      (Real.exp (2 * s) • urabeWitnessRot (-s)) = 1 := by
    rw [dysonSeriesLeft_urabeWitnessMatrix s, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Real.exp_add, show -2 * s + 2 * s = 0 by ring, Real.exp_zero, one_smul,
      urabeWitnessRot_mul_neg, sub_self, urabeWitnessRot_zero]
  calc TauCeti.dysonSeries (-(fun _ : ℝ ↦ urabeWitnessMatrix)) s
      = TauCeti.dysonSeries (-(fun _ : ℝ ↦ urabeWitnessMatrix)) s *
          (TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) s *
            (Real.exp (2 * s) • urabeWitnessRot (-s))) := by rw [hprod, Matrix.mul_one]
    _ = (TauCeti.dysonSeries (-(fun _ : ℝ ↦ urabeWitnessMatrix)) s *
          TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) s) *
          (Real.exp (2 * s) • urabeWitnessRot (-s)) := (Matrix.mul_assoc _ _ _).symm
    _ = Real.exp (2 * s) • urabeWitnessRot (-s) := by
        rw [TauCeti.dysonSeries_neg_mul_dysonSeriesLeft continuous_const s, Matrix.one_mul]

/-- The monodromy defect `1 - Φ(2π)` of `ODE.urabeWitnessMatrix` equals `(1 - e^{-4π}) • 1` and is
invertible. -/
theorem isUnit_one_sub_dysonSeriesLeft_urabeWitnessMatrix :
    1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) =
        (1 - Real.exp (-4 * Real.pi)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsUnit (1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi)) := by
  let c : ℝ := 1 - Real.exp (-4 * Real.pi)
  have hId : 1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [dysonSeriesLeft_urabeWitnessMatrix, show -2 * (2 * Real.pi) = -4 * Real.pi by ring,
      urabeWitnessRot_two_pi, sub_smul, one_smul]
  have hpos : 0 < c := by
    have hexp : Real.exp (-4 * Real.pi) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    linarith
  refine ⟨hId, ?_⟩
  rw [hId]
  refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
      Matrix.mul_one]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
      Matrix.mul_one]

/-- Exact closed-form evaluation of `ODE.urabePropagationBound` for `ODE.urabeWitnessMatrix` on
period `2π`: `M = √(π (1 + e^{-4π}) / (1 - e^{-4π}))`. -/
theorem urabePropagationBound_urabeWitnessMatrix_eq :
    urabePropagationBound (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) =
      Real.sqrt (Real.pi * (1 + Real.exp (-4 * Real.pi)) / (1 - Real.exp (-4 * Real.pi))) := by
  let c : ℝ := 1 - Real.exp (-4 * Real.pi)
  have hc_pos : 0 < c := by
    have hexp : Real.exp (-4 * Real.pi) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    linarith
  obtain ⟨hId, _⟩ := isUnit_one_sub_dysonSeriesLeft_urabeWitnessMatrix
  have hinv : (1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi))⁻¹ =
      c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hId, show (1 - Real.exp (-4 * Real.pi)) = c from rfl, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, Matrix.mul_one]
  have hint_const (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      (∫ s in 0..(2 * Real.pi),
        matrixFrobeniusSq (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s)) =
        (1 + Real.exp (-4 * Real.pi)) / (2 * c) := by
    let φ₁ : ℝ → ℝ := fun s ↦ 2 * Real.exp (-4 * (t - s)) / c ^ 2
    let φ₂ : ℝ → ℝ := fun s ↦ 2 * Real.exp (-4 * (t + 2 * Real.pi - s)) / c ^ 2
    have hφ₁_cont : Continuous φ₁ := by fun_prop
    have hφ₂_cont : Continuous φ₂ := by fun_prop
    have hle_eq (s : ℝ) (hs : s ≤ t) :
        matrixFrobeniusSq (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s) =
          φ₁ s := by
      rw [urabeGreenKernel_of_le _ _ hs, hinv, dysonSeriesLeft_urabeWitnessMatrix t,
        dysonSeries_neg_urabeWitnessMatrix s]
      have hmat : (Real.exp (-2 * t) • urabeWitnessRot t) * (c⁻¹ • 1) *
          (Real.exp (2 * s) • urabeWitnessRot (-s)) =
          (Real.exp (-2 * (t - s)) / c) • urabeWitnessRot (t - s) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          urabeWitnessRot_mul_neg]
        congr 1
        calc Real.exp (2 * s) * (c⁻¹ * Real.exp (-2 * t))
            = (Real.exp (-2 * t) * Real.exp (2 * s)) * c⁻¹ := by ring
          _ = Real.exp (-2 * (t - s)) / c := by
                rw [← Real.exp_add, div_eq_mul_inv]
                ring_nf
      rw [hmat, matrixFrobeniusSq_smul, matrixFrobeniusSq_urabeWitnessRot]
      simp only [φ₁, div_pow, ← Real.exp_nat_mul]
      ring_nf
    have hgt_eq (s : ℝ) (hs : t < s) :
        matrixFrobeniusSq (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s) =
          φ₂ s := by
      rw [urabeGreenKernel_of_gt _ _ hs, hinv, dysonSeriesLeft_urabeWitnessMatrix t,
        dysonSeriesLeft_urabeWitnessMatrix (2 * Real.pi), dysonSeries_neg_urabeWitnessMatrix s,
        urabeWitnessRot_two_pi]
      have hmat : (Real.exp (-2 * t) • urabeWitnessRot t) * (c⁻¹ • 1) *
          (Real.exp (-2 * (2 * Real.pi)) • 1) * (Real.exp (2 * s) • urabeWitnessRot (-s)) =
          (Real.exp (-2 * (t + 2 * Real.pi - s)) / c) • urabeWitnessRot (t - s) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          urabeWitnessRot_mul_neg]
        congr 1
        calc Real.exp (2 * s) * (Real.exp (-2 * (2 * Real.pi)) * (c⁻¹ * Real.exp (-2 * t)))
            = (Real.exp (-2 * t) * Real.exp (-2 * (2 * Real.pi)) * Real.exp (2 * s)) * c⁻¹ := by
                ring
          _ = Real.exp (-2 * (t + 2 * Real.pi - s)) / c := by
                rw [← Real.exp_add, ← Real.exp_add, div_eq_mul_inv]
                ring_nf
      rw [hmat, matrixFrobeniusSq_smul, matrixFrobeniusSq_urabeWitnessRot]
      simp only [φ₂, div_pow, ← Real.exp_nat_mul]
      ring_nf
    have hi₁ : IntervalIntegrable
        (fun s ↦ matrixFrobeniusSq
          (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s))
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact ((hφ₁_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs ↦ (hle_eq s hs.2).symm) measurableSet_Ioc
    have hi₂ : IntervalIntegrable
        (fun s ↦ matrixFrobeniusSq
          (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s))
        volume t (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
      exact ((hφ₂_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs ↦ (hgt_eq s hs.1).symm) measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    have hI₁ : (∫ s in 0..t,
        matrixFrobeniusSq (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s)) =
        (1 - Real.exp (-4 * t)) / (2 * c ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.1,
        setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ hle_eq s hs.2),
        ← intervalIntegral.integral_of_le ht.1]
      let F₁ : ℝ → ℝ := fun s ↦ Real.exp (-4 * (t - s)) / (2 * c ^ 2)
      have hderiv₁ (s : ℝ) (_ : s ∈ Set.uIcc 0 t) : HasDerivAt F₁ (φ₁ s) s := by
        have hlin : HasDerivAt (fun r ↦ -4 * (t - r)) 4 s := by
          simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-4)
        exact (((Real.hasDerivAt_exp _).comp s hlin).div_const (2 * c ^ 2)).congr_deriv
          (by simp only [φ₁]; field_simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₁ (hφ₁_cont.intervalIntegrable _ _)]
      simp only [F₁, sub_self, mul_zero, Real.exp_zero, sub_zero]
      ring
    have hI₂ : (∫ s in t..(2 * Real.pi),
        matrixFrobeniusSq (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s)) =
        (Real.exp (-4 * t) - Real.exp (-8 * Real.pi)) / (2 * c ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.2,
        setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ hgt_eq s hs.1),
        ← intervalIntegral.integral_of_le ht.2]
      let F₂ : ℝ → ℝ := fun s ↦ Real.exp (-4 * (t + 2 * Real.pi - s)) / (2 * c ^ 2)
      have hderiv₂ (s : ℝ) (_ : s ∈ Set.uIcc t (2 * Real.pi)) : HasDerivAt F₂ (φ₂ s) s := by
        have hlin : HasDerivAt (fun r ↦ -4 * (t + 2 * Real.pi - r)) 4 s := by
          simpa using ((hasDerivAt_const s (t + 2 * Real.pi)).sub (hasDerivAt_id s)).const_mul (-4)
        exact (((Real.hasDerivAt_exp _).comp s hlin).div_const (2 * c ^ 2)).congr_deriv
          (by simp only [φ₂]; field_simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₂ (hφ₂_cont.intervalIntegrable _ _)]
      simp only [F₂]
      have harg₁ : -4 * (t + 2 * Real.pi - 2 * Real.pi) = -4 * t := by ring
      have harg₂ : -4 * (t + 2 * Real.pi - t) = -8 * Real.pi := by ring
      rw [harg₁, harg₂]
      ring
    rw [hI₁, hI₂]
    have he8 : Real.exp (-8 * Real.pi) = Real.exp (-4 * Real.pi) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [he8]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hfac : 1 - Real.exp (-4 * Real.pi) ^ 2 = c * (1 + Real.exp (-4 * Real.pi)) := by
      simp only [c]; ring
    calc (1 - Real.exp (-4 * t)) / (2 * c ^ 2) +
          (Real.exp (-4 * t) - Real.exp (-4 * Real.pi) ^ 2) / (2 * c ^ 2)
        = (1 - Real.exp (-4 * Real.pi) ^ 2) / (2 * c ^ 2) := by ring
      _ = (c * (1 + Real.exp (-4 * Real.pi))) / (2 * c ^ 2) := by rw [hfac]
      _ = (1 + Real.exp (-4 * Real.pi)) / (2 * c) := by
          field_simp
  rw [urabePropagationBound_def]
  have himg : ((fun t ↦ ∫ s in 0..(2 * Real.pi),
        matrixFrobeniusSq (urabeGreenKernel (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) t s)) ''
      Set.Icc 0 (2 * Real.pi)) = {(1 + Real.exp (-4 * Real.pi)) / (2 * c)} := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Set.mem_singleton_iff.2 (hint_const t ht)
    · intro hy
      rw [Set.mem_singleton_iff.1 hy]
      exact ⟨0, ⟨le_rfl, by positivity⟩, hint_const 0 ⟨le_rfl, by positivity⟩⟩
  rw [himg, csSup_singleton]
  congr 1
  simp only [c]
  field_simp

/-- Explicit numerical upper bound `M < 2` for `ODE.urabeWitnessMatrix` on period `2π`. -/
theorem urabePropagationBound_urabeWitnessMatrix_lt_two :
    urabePropagationBound (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) < 2 := by
  rw [urabePropagationBound_urabeWitnessMatrix_eq]
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp_pos : 13 < Real.exp (4 * Real.pi) := by
    have h1 := Real.add_one_le_exp (4 * Real.pi)
    linarith
  have hexp_neg_lt : Real.exp (-4 * Real.pi) < 1 / 13 := by
    rw [show -4 * Real.pi = -(4 * Real.pi) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp_pos
  have hden_pos : 12 / 13 < 1 - Real.exp (-4 * Real.pi) := by linarith
  have hsq_lt : Real.pi * (1 + Real.exp (-4 * Real.pi)) / (1 - Real.exp (-4 * Real.pi)) <
      (2 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-4 * Real.pi)]
  exact (Real.sqrt_lt' (by norm_num)).2 hsq_lt

private def urabeWitnessJacobian (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  urabeWitnessMatrix +
    (1 / 10 : ℝ) • Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else Real.cos (x 1))
      else (if j = 0 then Real.cos (x 0) else 0)

private theorem hasFDerivAt_urabeWitnessField (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasFDerivAt (fun y ↦ urabeWitnessField y t) (euclidCLM (urabeWitnessJacobian x)) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hs₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p₁ y))
      (Real.cos (p₁ x) • p₁) x :=
    (Real.hasDerivAt_sin (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt
  have hs₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p₀ y))
      (Real.cos (p₀ x) • p₀) x :=
    (Real.hasDerivAt_sin (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
  have hnl₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p₁ y) • e₀)
      ((Real.cos (p₁ x) • p₁).smulRight e₀) x := hs₁.smul_const e₀
  have hnl₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p₀ y) • e₁)
      ((Real.cos (p₀ x) • p₀).smulRight e₁) x := hs₀.smul_const e₁
  have hnl : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) • (Real.sin (p₁ y) • e₀ +
        Real.sin (p₀ y) • e₁))
      ((1 / 10 : ℝ) • ((Real.cos (p₁ x) • p₁).smulRight e₀ +
        (Real.cos (p₀ x) • p₀).smulRight e₁)) x :=
    ((hnl₁.add hnl₀).const_smul (1 / 10 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ euclidMulVec urabeWitnessMatrix y)
      (euclidCLM urabeWitnessMatrix) x :=
    (euclidCLM urabeWitnessMatrix).hasFDerivAt
  have hforce : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) • (Real.cos t • e₀ + Real.sin t • e₁))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x :=
    hasFDerivAt_const _ x
  have htot := ((hlin.add hnl).add hforce).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (urabeWitnessField_def y t).symm)
  refine htot.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [urabeWitnessJacobian, p₀, p₁, e₀, e₁, Fin.sum_univ_two] <;> ring

private theorem opNorm_urabeWitnessJacobian_sub_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖euclidCLM (urabeWitnessJacobian x) - euclidCLM urabeWitnessMatrix‖ ≤ 1 / 10 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [← euclidCLM_sub]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖euclidCLM (urabeWitnessJacobian x - urabeWitnessMatrix) v‖ ^ 2 ≤
      (1 / 10 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, euclidCLM_apply, euclidMulVec_apply, urabeWitnessJacobian,
      add_sub_cancel_left, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, h10,
      mul_zero, zero_mul, zero_add, add_zero]
    have hc₀ : Real.cos (x 0) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 0)
    have hc₁ : Real.cos (x 1) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 1)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg v)) hsq

/-- **Concrete nontrivial nonlinear planar `2π`-periodic witness:** `ODE.urabeWitnessField`
satisfies all hypotheses of `ODE.urabe_periodic_contraction` around `x₀ = 0` with `δ = 1`,
`r = 1 / 10`, `Δ = 1 / 10`, and `κ = 1 / 5`, yielding a unique `C¹` `2π`-periodic solution `xStar`
in `‖xStar t‖ ≤ 1` that is nonconstant and satisfies
`‖xStar t‖ ≤ urabePropagationBound (fun _ ↦ urabeWitnessMatrix) (2 * Real.pi) / 8 < 1 / 4 < 1`. -/
theorem existsUnique_periodic_urabeWitnessField :
    (∃! xStar : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic xStar (2 * Real.pi) ∧
        (∀ t, HasDerivAt xStar (urabeWitnessField (xStar t) t) t) ∧
        ∀ t, ‖xStar t‖ ≤ 1) ∧
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic xStar (2 * Real.pi) ∧
      (∀ t, HasDerivAt xStar (urabeWitnessField (xStar t) t) t) ∧
      ContDiff ℝ 1 xStar ∧
      (∀ t, ‖xStar t‖ ≤
        urabePropagationBound (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) / 8) ∧
      urabePropagationBound (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) / 8 < 1 / 4 ∧
      (∀ t, ‖xStar t‖ < 1) ∧
      ¬ ∃ c : EuclideanSpace ℝ (Fin 2), ∀ t, xStar t = c := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hT : 0 < 2 * Real.pi := by positivity
  have hI := isUnit_one_sub_dysonSeriesLeft_urabeWitnessMatrix.2
  have hM_lt := urabePropagationBound_urabeWitnessMatrix_lt_two
  have hF_cont : Continuous (Function.uncurry urabeWitnessField) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    fin_cases i
    · change Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (urabeWitnessField p.1 p.2) 0
      simp only [urabeWitnessField_apply, euclidMulVec_apply, Fin.sum_univ_two,
        urabeWitnessMatrix_apply, ↓reduceIte]
      fun_prop (disch := assumption)
    · change Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (urabeWitnessField p.1 p.2) 1
      simp only [urabeWitnessField_apply, euclidMulVec_apply, Fin.sum_univ_two,
        urabeWitnessMatrix_apply, ↓reduceIte, h10]
      fun_prop (disch := assumption)
  have hF_per (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      urabeWitnessField x (t + 2 * Real.pi) = urabeWitnessField x t := by
    ext i
    fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hr (t : ℝ) :
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - urabeWitnessField 0 t‖ ≤ 1 / 10 := by
    rw [zero_sub, norm_neg]
    have hsq : ‖urabeWitnessField 0 t‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, urabeWitnessField_apply, euclidMulVec_zero,
        PiLp.zero_apply, Real.sin_zero, mul_zero, zero_add, ↓reduceIte, h10]
      linear_combination (1 / 100 : ℝ) * Real.cos_sq_add_sin_sq t
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq.le
  have hDF (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (_ : ‖x - 0‖ ≤ 1) :
      DifferentiableAt ℝ (fun y ↦ urabeWitnessField y t) x ∧
        ‖fderiv ℝ (fun y ↦ urabeWitnessField y t) x - euclidCLM urabeWitnessMatrix‖ ≤ 1 / 10 := by
    have hf := hasFDerivAt_urabeWitnessField x t
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.fderiv]
    exact opNorm_urabeWitnessJacobian_sub_le x
  have hΔM : (1 / 10 : ℝ) *
      urabePropagationBound (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) ≤ 1 / 5 := by
    linarith
  have hκ_rad : (1 / 5 : ℝ) ≤
      1 - urabePropagationBound (fun _ : ℝ ↦ urabeWitnessMatrix) (2 * Real.pi) * (1 / 10) / 1 := by
    linarith
  obtain ⟨xStar, ⟨hxStar_per, hxStar', hxStar_tube⟩, hxStar_c1, hxStar_err, _, hxStar_lt, huniq⟩ :=
    urabe_periodic_contraction hT continuous_const (fun _ ↦ rfl) hI (fun _ ↦ rfl)
      (fun t ↦ hasDerivAt_const t 0) continuous_const hF_cont hF_per hr hDF
      (by norm_num) (by norm_num) hΔM hκ_rad
  have hxStar_tube' (t : ℝ) : ‖xStar t‖ ≤ 1 := by simpa using hxStar_tube t
  refine ⟨⟨xStar, ⟨hxStar_per, hxStar', hxStar_tube'⟩, fun y hy ↦
      huniq y hy.1 hy.2.1 (fun t ↦ by simpa using hy.2.2 t)⟩,
    xStar, hxStar_per, hxStar', hxStar_c1,
    fun t ↦ ?_, by linarith,
    fun t ↦ by simpa using hxStar_lt (by simp) t, ?_⟩
  · have ht := hxStar_err t
    rw [sub_zero] at ht
    exact ht.trans_eq (by ring)
  · rintro ⟨c, hc⟩
    have hc_deriv (t : ℝ) : urabeWitnessField c t = 0 := by
      have h0 : HasDerivAt xStar 0 t := by
        rw [funext hc]
        exact hasDerivAt_const t c
      have h1 : HasDerivAt xStar (urabeWitnessField c t) t := by
        simpa [hc t] using hxStar' t
      exact h1.unique h0
    have h_at_0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hc_deriv 0)
    have h_at_pi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hc_deriv Real.pi)
    simp only [urabeWitnessField_apply, ↓reduceIte, Real.cos_zero, Real.cos_pi,
      PiLp.zero_apply] at h_at_0 h_at_pi
    linarith

/-- Resonant periodic constant-in-state forcing `F(x, t) = (1 + cos t) e_{i₀}` on
`EuclideanSpace ℝ n`. -/
def urabeResonantField {n : Type*} [DecidableEq n] (i₀ : n) :
    EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n :=
  fun _ t ↦ (1 + Real.cos t) • EuclideanSpace.single i₀ (1 : ℝ)

/-- Definitional unfolding of `ODE.urabeResonantField`. -/
theorem urabeResonantField_def {n : Type*} [DecidableEq n] (i₀ : n)
    (x : EuclideanSpace ℝ n) (t : ℝ) :
    urabeResonantField i₀ x t = (1 + Real.cos t) • EuclideanSpace.single i₀ (1 : ℝ) := rfl

@[simp, grind =]
theorem urabeResonantField_apply {n : Type*} [DecidableEq n] (i₀ : n)
    (x : EuclideanSpace ℝ n) (t : ℝ) (i : n) :
    urabeResonantField i₀ x t i = if i = i₀ then 1 + Real.cos t else 0 := by
  simp [urabeResonantField_def]

/-- For the zero matrix path `A = 0` on a nonempty index set `n`, the monodromy defect
`1 - Φ(2π)` vanishes and is therefore non-invertible. -/
theorem not_isUnit_one_sub_dysonSeriesLeft_zero {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] :
    1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix n n ℝ)) (2 * Real.pi) = 0 ∧
      ¬ IsUnit (1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix n n ℝ)) (2 * Real.pi)) := by
  have hzero : 1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix n n ℝ)) (2 * Real.pi) = 0 := by
    simp
  refine ⟨hzero, ?_⟩
  rw [hzero]
  intro hu
  have hpos := matrixFrobeniusNorm_pos_of_isUnit hu
  simp at hpos

/-- **Resonant non-existence counterexample:** when `A = 0` (`1 - Φ(2π) = 0` singular), the smooth
`2π`-periodic vector field `ODE.urabeResonantField i₀` has identically zero state derivative
`D_x F = 0` yet `x'(t) = F(x(t), t)` admits no `2π`-periodic solution on `ℝ`. -/
theorem not_exists_periodic_hasDerivAt_urabeResonantField {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) :
    ContDiff ℝ ⊤ (Function.uncurry (urabeResonantField i₀)) ∧
      (∀ x t, urabeResonantField i₀ x (t + 2 * Real.pi) = urabeResonantField i₀ x t) ∧
      (∀ x t, HasFDerivAt (fun y ↦ urabeResonantField i₀ y t)
        (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) x) ∧
      ¬ ∃ x : ℝ → EuclideanSpace ℝ n,
        Function.Periodic x (2 * Real.pi) ∧
          ∀ t, HasDerivAt x (urabeResonantField i₀ (x t) t) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ n × ℝ ↦ (1 + Real.cos p.2) • EuclideanSpace.single i₀ (1 : ℝ))
    exact ContDiff.smul (𝕜 := ℝ)
      ((contDiff_const (c := (1 : ℝ))).add (Real.contDiff_cos.comp contDiff_snd))
      (contDiff_const (c := EuclideanSpace.single i₀ (1 : ℝ)))
  · intro x t
    simp [urabeResonantField_def, Real.cos_add_two_pi]
  · intro x t
    exact hasFDerivAt_const ((1 + Real.cos t) • EuclideanSpace.single i₀ (1 : ℝ)) x
  · rintro ⟨x, hx_per, hx'⟩
    let p : EuclideanSpace ℝ n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : n ↦ ℝ) i₀
    let w : ℝ → ℝ := fun t ↦ p (x t) - (t + Real.sin t)
    have hw (t : ℝ) : HasDerivAt w 0 t := by
      have hp : HasDerivAt (fun s ↦ p (x s)) (1 + Real.cos t) t :=
        (p.hasFDerivAt.comp_hasDerivAt t (hx' t)).congr_deriv (by simp [p])
      have hsin : HasDerivAt (fun s ↦ s + Real.sin s) (1 + Real.cos t) t :=
        (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
      exact (hp.sub hsin).congr_deriv (sub_self _)
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hw t).differentiableAt)
      (fun t ↦ (hw t).deriv) (2 * Real.pi) 0
    have hper₀ : p (x (2 * Real.pi)) = p (x 0) := by
      simpa using congrArg p (hx_per 0)
    simp only [w, hper₀, Real.sin_two_pi, Real.sin_zero, add_zero, sub_zero] at hconst
    linarith [Real.pi_pos]

/-- Planar (`Fin 2`) specialization of `ODE.not_exists_periodic_hasDerivAt_urabeResonantField`
showing that `A = 0` has singular `1 - Φ(2π) = 0` and `F(x, t) = (1 + cos t) e₀` admits no
`2π`-periodic solution on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_periodic_hasDerivAt_urabeResonantField_fin2 :
    ¬ IsUnit (1 - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (2 * Real.pi)) ∧
      ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        Function.Periodic x (2 * Real.pi) ∧
          ∀ t, HasDerivAt x (urabeResonantField (0 : Fin 2) (x t) t) t :=
  ⟨not_isUnit_one_sub_dysonSeriesLeft_zero.2,
    (not_exists_periodic_hasDerivAt_urabeResonantField (0 : Fin 2)).2.2.2⟩

end Witnesses

end ODE

end
