/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave
public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import PaperLib.Dynamics.AubryMather.Legendre
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Variational Value Functions, Nonautonomous Tonelli Theory, and Hamilton–Jacobi Viscosity

This module provides a self-contained foundational theory of nonautonomous `C²` Tonelli variational
problems, marginal value functions, local semiconcavity, and viscosity verification for evolutionary
Hamilton–Jacobi equations and weakly coupled systems on finite-dimensional real inner product
spaces `E`:

1. **Nonautonomous `C²` Tonelli Lagrangians and action functionals**:
   - `Variational.IsNonautonomousTonelliLagrangian`: global `C²` smoothness on `ℝ × E × E`,
     fiberwise local uniform convexity `Dynamics.IsLocallyUniformlyConvex` in the velocity variable
     `v`, global lower bound, uniform superlinearity in `v`, and bounded-interval time-derivative
     domination `|∂_t L(t, x, v)| ≤ C * (1 + max (L(t, x, v)) 0)` preventing the Lavrentiev
     phenomenon.
   - `Variational.IsNonautonomousActionCurve`, `Variational.nonautonomousMinimalAction`, and
     `Variational.nonautonomousBolzaValue`, with `@[simp, grind =]` APIs, segment upper bounds,
     and coercive action bounds.
2. **Infimal semiconcavity and proximal differentiability**:
   - `Variational.isSemiConcaveOn_iInf_of_paraboloid`: general paraboloid semiconcavity for
     pointwise-attained infima of uniform paraboloid families.
   - `Variational.eq_gradient_of_infimal_attainment`: envelope slope formula at differentiability
     points of marginal infimal functions.
   - `Variational.hasGradientAt_and_paraboloid_of_isSemiConcaveOn_of_touches_below`: proximal
     subdifferential differentiability for locally semiconcave functions touched from below by
     differentiable test functions.
3. **Space-time Hilbert calculus and locally semiconcave viscosity verification**:
   - `Variational.hasGradientAt_withLp_of_contDiffAt_uncurry`: Hilbert space-time gradient on
     `WithLp 2 (ℝ × E)` for `C¹` test functions.
   - `Variational.isEvolutiveHJSupersolutionOn_of_locally_isSemiConcaveOn`: viscosity
     supersolution verification for locally semiconcave functions on open space-time domains
     `I ×ˢ Ω` satisfying differentiability-point supersolution bounds, together with concrete
     non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `Variational.IsNonautonomousTonelliLagrangian`,
  `Variational.IsNonautonomousActionCurve`,
  `Variational.nonautonomousMinimalAction`,
  `Variational.nonautonomousBolzaValue`.
- `Variational.isSemiConcaveOn_iInf_of_paraboloid`,
  `Variational.eq_gradient_of_infimal_attainment`,
  `Variational.hasGradientAt_and_paraboloid_of_isSemiConcaveOn_of_touches_below`.
- `Variational.hasGradientAt_withLp_of_contDiffAt_uncurry`,
  `Variational.isEvolutiveHJSupersolutionOn_of_locally_isSemiConcaveOn`,
  `Variational.exists_nonautonomousTonelli_witnesses`.
-/

@[expose] public section

namespace Variational

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Nonautonomous `C²` Tonelli Lagrangians and Action Functionals -/

section NonautonomousTonelliDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonautonomous Lagrangian `L : ℝ × E × E → ℝ` is a **nonautonomous `C²` Tonelli Lagrangian**
if it is globally `C²`, each velocity fiber `v ↦ L (t, x, v)` is locally uniformly convex, `L` is
globally bounded below, `L` is uniformly superlinear in `v`, and `|∂_t L(t, x, v)|` is dominated
by `C * (1 + max (L (t, x, v)) 0)` on every bounded time interval. -/
def IsNonautonomousTonelliLagrangian (L : ℝ × E × E → ℝ) : Prop :=
  ContDiff ℝ 2 L ∧
    (∀ t : ℝ, ∀ x : E, Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v))) ∧
    (∃ m₀ : ℝ, ∀ t : ℝ, ∀ x v : E, m₀ ≤ L (t, x, v)) ∧
    (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v)) ∧
    (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x v : E,
      |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0))

lemma isNonautonomousTonelliLagrangian_def (L : ℝ × E × E → ℝ) :
    IsNonautonomousTonelliLagrangian L =
      (ContDiff ℝ 2 L ∧
        (∀ t : ℝ, ∀ x : E, Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v))) ∧
        (∃ m₀ : ℝ, ∀ t : ℝ, ∀ x v : E, m₀ ≤ L (t, x, v)) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v)) ∧
        (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x v : E,
          |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0))) :=
  rfl

@[simp, grind =]
lemma isNonautonomousTonelliLagrangian_iff {L : ℝ × E × E → ℝ} :
    IsNonautonomousTonelliLagrangian L ↔
      ContDiff ℝ 2 L ∧
        (∀ t : ℝ, ∀ x : E, Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v))) ∧
        (∃ m₀ : ℝ, ∀ t : ℝ, ∀ x v : E, m₀ ≤ L (t, x, v)) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v)) ∧
        (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x v : E,
          |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0)) :=
  Iff.rfl

section NonautonomousAPI

variable {L : ℝ × E × E → ℝ}

lemma IsNonautonomousTonelliLagrangian.contDiff (hL : IsNonautonomousTonelliLagrangian L) :
    ContDiff ℝ 2 L := hL.1

lemma IsNonautonomousTonelliLagrangian.isLocallyUniformlyConvex_fiber
    (hL : IsNonautonomousTonelliLagrangian L) (t : ℝ) (x : E) :
    Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v)) := hL.2.1 t x

lemma IsNonautonomousTonelliLagrangian.exists_lower_bound
    (hL : IsNonautonomousTonelliLagrangian L) :
    ∃ m₀ : ℝ, ∀ t : ℝ, ∀ x v : E, m₀ ≤ L (t, x, v) := hL.2.2.1

lemma IsNonautonomousTonelliLagrangian.uniform_superlinear
    (hL : IsNonautonomousTonelliLagrangian L) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v) := hL.2.2.2.1 M

lemma IsNonautonomousTonelliLagrangian.exists_time_deriv_bound
    (hL : IsNonautonomousTonelliLagrangian L) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x v : E,
      |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0) :=
  hL.2.2.2.2 T hT

theorem IsNonautonomousTonelliLagrangian.isSuperlinear_fiber
    (hL : IsNonautonomousTonelliLagrangian L) (t : ℝ) (x : E) :
    Dynamics.IsSuperlinear (fun v ↦ L (t, x, v)) := fun M ↦
  let ⟨R, hR, htail⟩ := hL.uniform_superlinear M
  ⟨R, hR, fun v hv ↦ htail t x v hv⟩

/-- Uniform global affine minorant `M * ‖v‖ - C ≤ L(t, x, v)` of arbitrary slope `M`. -/
theorem IsNonautonomousTonelliLagrangian.exists_linear_lower_bound
    (hL : IsNonautonomousTonelliLagrangian L) (M : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, ∀ x v : E, M * ‖v‖ - C ≤ L (t, x, v) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨R, hR, htail⟩ := hL.uniform_superlinear M
  refine ⟨max (|M| * R - m₀) 0, fun t x v ↦ ?_⟩
  by_cases hv : R ≤ ‖v‖
  · have hC : 0 ≤ max (|M| * R - m₀) 0 := le_max_right _ _
    linarith [htail t x v hv]
  · have hv' : ‖v‖ < R := lt_of_not_ge hv
    have h1 : M * ‖v‖ ≤ |M| * R := by
      calc M * ‖v‖ ≤ |M| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg v)
        _ ≤ |M| * R := mul_le_mul_of_nonneg_left hv'.le (abs_nonneg M)
    have h2 : |M| * R - m₀ ≤ max (|M| * R - m₀) 0 := le_max_left _ _
    linarith [hm₀ t x v]

/-- Restricted nonautonomous `C²` Tonelli condition on `[a, b]`: `L : ℝ × E × E → ℝ` is `C²`
on `ℝ × E × E`, fiberwise locally uniformly convex in `v` for every `t ∈ Icc a b`, uniformly
bounded below on `Icc a b`, uniformly superlinear in `v` on `Icc a b`, and satisfies
`|∂_t L(t, x, v)| ≤ C * (1 + max (L (t, x, v)) 0)` on `Icc a b`. -/
def IsNonautonomousTonelliOn (L : ℝ × E × E → ℝ) (a b : ℝ) : Prop :=
  ContDiff ℝ 2 L ∧
    (∀ t ∈ Icc a b, ∀ x : E, Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v))) ∧
    (∃ m₀ : ℝ, ∀ t ∈ Icc a b, ∀ x v : E, m₀ ≤ L (t, x, v)) ∧
    (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc a b, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x v : E,
      |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0))

lemma isNonautonomousTonelliOn_def (L : ℝ × E × E → ℝ) (a b : ℝ) :
    IsNonautonomousTonelliOn L a b =
      (ContDiff ℝ 2 L ∧
        (∀ t ∈ Icc a b, ∀ x : E, Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v))) ∧
        (∃ m₀ : ℝ, ∀ t ∈ Icc a b, ∀ x v : E, m₀ ≤ L (t, x, v)) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc a b, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x v : E,
          |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0))) :=
  rfl

@[simp, grind =]
lemma isNonautonomousTonelliOn_iff {L : ℝ × E × E → ℝ} {a b : ℝ} :
    IsNonautonomousTonelliOn L a b ↔
      ContDiff ℝ 2 L ∧
        (∀ t ∈ Icc a b, ∀ x : E, Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v))) ∧
        (∃ m₀ : ℝ, ∀ t ∈ Icc a b, ∀ x v : E, m₀ ≤ L (t, x, v)) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc a b, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x v : E,
          |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0)) :=
  Iff.rfl

lemma IsNonautonomousTonelliOn.contDiff {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b) :
    ContDiff ℝ 2 L := hL.1

lemma IsNonautonomousTonelliOn.isLocallyUniformlyConvex_fiber {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    Dynamics.IsLocallyUniformlyConvex (fun v ↦ L (t, x, v)) := hL.2.1 t ht x

lemma IsNonautonomousTonelliOn.exists_lower_bound {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) :
    ∃ m₀ : ℝ, ∀ t ∈ Icc a b, ∀ x v : E, m₀ ≤ L (t, x, v) := hL.2.2.1

lemma IsNonautonomousTonelliOn.uniform_superlinear {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc a b, ∀ x v : E, R ≤ ‖v‖ → M * ‖v‖ ≤ L (t, x, v) := hL.2.2.2.1 M

lemma IsNonautonomousTonelliOn.exists_time_deriv_bound {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x v : E,
      |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ C * (1 + max (L (t, x, v)) 0) := hL.2.2.2.2

theorem IsNonautonomousTonelliOn.mono {a a' b b' : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hsub : Icc a' b' ⊆ Icc a b) :
    IsNonautonomousTonelliOn L a' b' := by
  refine ⟨hL.contDiff, fun t ht x ↦ hL.isLocallyUniformlyConvex_fiber (hsub ht) x, ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
    exact ⟨m₀, fun t ht x v ↦ hm₀ t (hsub ht) x v⟩
  · intro M; obtain ⟨R, hR, htail⟩ := hL.uniform_superlinear M
    exact ⟨R, hR, fun t ht x v hv ↦ htail t (hsub ht) x v hv⟩
  · obtain ⟨C, hC, hbd⟩ := hL.exists_time_deriv_bound
    exact ⟨C, hC, fun t ht x v ↦ hbd t (hsub ht) x v⟩

theorem IsNonautonomousTonelliLagrangian.isNonautonomousTonelliOn
    (hL : IsNonautonomousTonelliLagrangian L) (a b : ℝ) :
    IsNonautonomousTonelliOn L a b := by
  let T : ℝ := max (|a|) (|b|) + 1
  have hT : 0 < T := by positivity
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨C, hC, hbd⟩ := hL.exists_time_deriv_bound hT
  refine ⟨hL.contDiff, fun t _ x ↦ hL.isLocallyUniformlyConvex_fiber t x,
    ⟨m₀, fun t _ x v ↦ hm₀ t x v⟩,
    fun M ↦ let ⟨R, hR, ht⟩ := hL.uniform_superlinear M; ⟨R, hR, fun t _ x v hv ↦ ht t x v hv⟩,
    ⟨C, hC, fun t ht x v ↦ hbd t ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩ x v⟩⟩

theorem IsNonautonomousTonelliOn.isSuperlinear_fiber {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    Dynamics.IsSuperlinear (fun v ↦ L (t, x, v)) := fun M ↦
  let ⟨R, hR, htail⟩ := hL.uniform_superlinear M
  ⟨R, hR, fun v hv ↦ htail t ht x v hv⟩

theorem IsNonautonomousTonelliOn.exists_linear_lower_bound {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (M : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x v : E, M * ‖v‖ - C ≤ L (t, x, v) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨R, hR, htail⟩ := hL.uniform_superlinear M
  refine ⟨max (|M| * R - m₀) 0, fun t ht x v ↦ ?_⟩
  by_cases hv : R ≤ ‖v‖
  · have hC : 0 ≤ max (|M| * R - m₀) 0 := le_max_right _ _
    linarith [htail t ht x v hv]
  · have hv' : ‖v‖ < R := lt_of_not_ge hv
    have h1 : M * ‖v‖ ≤ |M| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg v)).trans
        (mul_le_mul_of_nonneg_left hv'.le (abs_nonneg M))
    have h2 : |M| * R - m₀ ≤ max (|M| * R - m₀) 0 := le_max_left _ _
    linarith [hm₀ t ht x v]

theorem IsNonautonomousTonelliOn.exists_c2_bounds_on_closedBall [FiniteDimensional ℝ E]
    {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b) (Rx Rv : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ x v : E, ‖x‖ ≤ Rx → ‖v‖ ≤ Rv →
      |L (t, x, v)| ≤ B ∧ ‖fderiv ℝ L (t, x, v)‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 L (t, x, v)‖ ≤ B := by
  let S : Set (ℝ × E × E) :=
    Icc a b ×ˢ (Metric.closedBall (0 : E) Rx ×ˢ Metric.closedBall (0 : E) Rv)
  have hS : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall (0 : E) Rx).prod (isCompact_closedBall (0 : E) Rv))
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn hL.contDiff.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    (hL.contDiff.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨B₂, hB₂⟩ := hS.exists_bound_of_continuousOn
    (hL.contDiff.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn
  refine ⟨max 0 (max B₀ (max B₁ B₂)), le_max_left _ _, fun t ht x v hx hv ↦ ?_⟩
  have hmem : (t, x, v) ∈ S := ⟨ht,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hx,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using (hB₀ (t, x, v) hmem).trans
      ((le_max_left B₀ _).trans (le_max_right 0 _))
  · exact (hB₁ (t, x, v) hmem).trans
      (((le_max_left B₁ B₂).trans (le_max_right B₀ _)).trans (le_max_right 0 _))
  · exact (hB₂ (t, x, v) hmem).trans
      (((le_max_right B₁ B₂).trans (le_max_right B₀ _)).trans (le_max_right 0 _))

/-- Fiberwise nonautonomous Fenchel–Legendre Hamiltonian
`H(t, x, p) = sup_{v ∈ E} { ⟪p, v⟫ - L(t, x, v) }`. -/
noncomputable def nonautonomousHamiltonian (L : ℝ × E × E → ℝ) (t : ℝ) (x p : E) : ℝ :=
  Dynamics.fenchelDual (fun v ↦ L (t, x, v)) p

lemma nonautonomousHamiltonian_def (L : ℝ × E × E → ℝ) (t : ℝ) (x p : E) :
    nonautonomousHamiltonian L t x p = Dynamics.fenchelDual (fun v ↦ L (t, x, v)) p := rfl

@[simp, grind =]
lemma nonautonomousHamiltonian_apply (L : ℝ × E × E → ℝ) (t : ℝ) (x p : E) :
    nonautonomousHamiltonian L t x p = Dynamics.fenchelDual (fun v ↦ L (t, x, v)) p := rfl

/-- Fiberwise nonautonomous inverse Legendre momentum
`v_*(t, x, p) = (∇_v L(t, x, ·))⁻¹(p)`. -/
noncomputable def nonautonomousLegendreMomentum [FiniteDimensional ℝ E]
    (L : ℝ × E × E → ℝ) (t : ℝ) (x p : E) : E :=
  Dynamics.legendreInv (fun v ↦ L (t, x, v)) p

lemma nonautonomousLegendreMomentum_def [FiniteDimensional ℝ E]
    (L : ℝ × E × E → ℝ) (t : ℝ) (x p : E) :
    nonautonomousLegendreMomentum L t x p = Dynamics.legendreInv (fun v ↦ L (t, x, v)) p := rfl

@[simp, grind =]
lemma nonautonomousLegendreMomentum_apply [FiniteDimensional ℝ E]
    (L : ℝ × E × E → ℝ) (t : ℝ) (x p : E) :
    nonautonomousLegendreMomentum L t x p = Dynamics.legendreInv (fun v ↦ L (t, x, v)) p := rfl

end NonautonomousAPI

/-- Admissible absolutely continuous curves on `[a, b]` connecting `x` to `y` with
interval-integrable nonautonomous Lagrangian `s ↦ L (s, γ s, deriv γ s)`. -/
def IsNonautonomousActionCurve (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E)
    (γ : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval γ a b ∧ γ a = x ∧ γ b = y ∧
    IntervalIntegrable (fun s ↦ L (s, γ s, deriv γ s)) volume a b

lemma isNonautonomousActionCurve_def (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E) (γ : ℝ → E) :
    IsNonautonomousActionCurve L a b x y γ =
      (AbsolutelyContinuousOnInterval γ a b ∧ γ a = x ∧ γ b = y ∧
        IntervalIntegrable (fun s ↦ L (s, γ s, deriv γ s)) volume a b) :=
  rfl

@[simp, grind =]
lemma isNonautonomousActionCurve_iff {L : ℝ × E × E → ℝ} {a b : ℝ} {x y : E}
    {γ : ℝ → E} :
    IsNonautonomousActionCurve L a b x y γ ↔
      AbsolutelyContinuousOnInterval γ a b ∧ γ a = x ∧ γ b = y ∧
        IntervalIntegrable (fun s ↦ L (s, γ s, deriv γ s)) volume a b :=
  Iff.rfl

/-- Set of nonautonomous action values `∫ s in a..b, L(s, γ s, deriv γ s)` over admissible curves
connecting `x` to `y` on `[a, b]`. -/
noncomputable def nonautonomousActionValueSet (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E) : Set ℝ :=
  (fun γ ↦ ∫ s in a..b, L (s, γ s, deriv γ s)) ''
    {γ | IsNonautonomousActionCurve L a b x y γ}

lemma nonautonomousActionValueSet_def (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E) :
    nonautonomousActionValueSet L a b x y =
      (fun γ ↦ ∫ s in a..b, L (s, γ s, deriv γ s)) ''
        {γ | IsNonautonomousActionCurve L a b x y γ} :=
  rfl

@[simp, grind =]
lemma mem_nonautonomousActionValueSet_iff {L : ℝ × E × E → ℝ} {a b : ℝ} {x y : E} {r : ℝ} :
    r ∈ nonautonomousActionValueSet L a b x y ↔
      ∃ γ : ℝ → E, IsNonautonomousActionCurve L a b x y γ ∧
        (∫ s in a..b, L (s, γ s, deriv γ s)) = r :=
  Iff.rfl

/-- Minimal nonautonomous action `A_L(a, b; x, y) = inf { ∫_a^b L(s, γ(s), γ'(s)) ds }` over
absolutely continuous curves `γ` on `[a, b]` with `γ(a) = x` and `γ(b) = y`. -/
noncomputable def nonautonomousMinimalAction (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E) : ℝ :=
  sInf (nonautonomousActionValueSet L a b x y)

lemma nonautonomousMinimalAction_def (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E) :
    nonautonomousMinimalAction L a b x y = sInf (nonautonomousActionValueSet L a b x y) :=
  rfl

@[simp, grind =]
lemma nonautonomousMinimalAction_apply (L : ℝ × E × E → ℝ) (a b : ℝ) (x y : E) :
    nonautonomousMinimalAction L a b x y = sInf (nonautonomousActionValueSet L a b x y) :=
  rfl

/-- Nonautonomous Bolza value function
`V(t, x) = inf_{z ∈ E} { φ(t, z) + A_L(0, t; z, x) }`. -/
noncomputable def nonautonomousBolzaValue (L : ℝ × E × E → ℝ) (φ : ℝ → E → ℝ)
    (t : ℝ) (x : E) : ℝ :=
  ⨅ z : E, (φ t z + nonautonomousMinimalAction L 0 t z x)

lemma nonautonomousBolzaValue_def (L : ℝ × E × E → ℝ) (φ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nonautonomousBolzaValue L φ t x =
      ⨅ z : E, (φ t z + nonautonomousMinimalAction L 0 t z x) :=
  rfl

@[simp, grind =]
lemma nonautonomousBolzaValue_apply (L : ℝ × E × E → ℝ) (φ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nonautonomousBolzaValue L φ t x =
      ⨅ z : E, (φ t z + nonautonomousMinimalAction L 0 t z x) :=
  rfl

section ActionBounds

variable {L : ℝ × E × E → ℝ}

private lemma deriv_nonaut_segment (a b : ℝ) (x y : E) (s : ℝ) :
    deriv (fun r : ℝ ↦ x + ((r - a) / (b - a)) • (y - x)) s = (b - a)⁻¹ • (y - x) := by
  have heq : (fun r : ℝ ↦ x + ((r - a) / (b - a)) • (y - x)) =
      fun r ↦ x + (r - a) • ((b - a)⁻¹ • (y - x)) := funext fun r ↦ by
    simp only [div_eq_mul_inv, mul_smul]
  rw [heq]
  simpa only [one_smul] using
    ((((hasDerivAt_id' s).sub_const a).smul_const ((b - a)⁻¹ • (y - x))).const_add x).deriv

/-- The affine interpolation segment connecting `x` at `a` to `y` at `b` is an admissible
nonautonomous action curve whenever `a < b`. -/
theorem IsNonautonomousTonelliLagrangian.isNonautonomousActionCurve_segment
    (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b) (x y : E) :
    IsNonautonomousActionCurve L a b x y
      (fun s ↦ x + ((s - a) / (b - a)) • (y - x)) := by
  set v : E := (b - a)⁻¹ • (y - x)
  have hlip : LipschitzWith ‖v‖₊ (fun s : ℝ ↦ x + (s - a) • v) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, show (s₁ - a) - (s₂ - a) = s₁ - s₂ by
        ring, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]; rfl
  refine ⟨(show (fun s : ℝ ↦ x + ((s - a) / (b - a)) • (y - x)) = fun s ↦ x + (s - a) • v from
      funext fun s ↦ by simp only [v, div_eq_mul_inv, mul_smul]) ▸
      hlip.lipschitzOnWith.absolutelyContinuousOnInterval,
    by simp, by simp [div_self (sub_ne_zero.mpr hab.ne')], ?_⟩
  simp_rw [deriv_nonaut_segment]
  exact (hL.contDiff.continuous.comp
    (continuous_id.prodMk ((continuous_const.add (((continuous_id.sub continuous_const).div_const
      (b - a)).smul continuous_const)).prodMk continuous_const))).intervalIntegrable a b

theorem IsNonautonomousTonelliLagrangian.nonempty_nonautonomousActionValueSet
    (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b) (x y : E) :
    (nonautonomousActionValueSet L a b x y).Nonempty :=
  ⟨_, ⟨_, hL.isNonautonomousActionCurve_segment hab x y, rfl⟩⟩

theorem IsNonautonomousTonelliLagrangian.bddBelow_nonautonomousActionValueSet
    (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b) (x y : E) :
    BddBelow (nonautonomousActionValueSet L a b x y) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  refine ⟨(b - a) * m₀, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hγ.2.2.2
      fun s _ ↦ hm₀ s (γ s) (deriv γ s)

theorem IsNonautonomousTonelliLagrangian.nonautonomousMinimalAction_le_integral
    (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b) {x y : E} {γ : ℝ → E}
    (hγ : IsNonautonomousActionCurve L a b x y γ) :
    nonautonomousMinimalAction L a b x y ≤ ∫ s in a..b, L (s, γ s, deriv γ s) :=
  csInf_le (hL.bddBelow_nonautonomousActionValueSet hab x y) ⟨γ, hγ, rfl⟩

theorem IsNonautonomousTonelliLagrangian.mul_le_nonautonomousMinimalAction [FiniteDimensional ℝ E]
    (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b)
    {M C : ℝ} (hM : 0 ≤ M) (hC : ∀ s ∈ Icc a b, ∀ x v : E, M * ‖v‖ - C ≤ L (s, x, v))
    (x y : E) :
    M * ‖y - x‖ - (b - a) * C ≤ nonautonomousMinimalAction L a b x y := by
  refine le_csInf (hL.nonempty_nonautonomousActionValueSet hab x y) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hdi := hγ.1.intervalIntegrable_deriv_of_finiteDimensional
  have hbound : (∫ s in a..b, (M * ‖deriv γ s‖ - C)) ≤ ∫ s in a..b, L (s, γ s, deriv γ s) := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hdi.norm.const_mul M).sub intervalIntegrable_const)
      hγ.2.2.2 fun s hs ↦ hC s hs (γ s) (deriv γ s)
  have hnorm_sub : ‖y - x‖ ≤ ∫ s in a..b, ‖deriv γ s‖ := by
    rw [← hγ.2.1, ← hγ.2.2.1, ← hγ.1.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.norm_integral_le_integral_norm hab.le
  rw [intervalIntegral.integral_sub (hdi.norm.const_mul M) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hbound
  nlinarith

/-- Segment upper bound for `nonautonomousMinimalAction`. -/
theorem IsNonautonomousTonelliLagrangian.nonautonomousMinimalAction_le_segment
    (hL : IsNonautonomousTonelliLagrangian L) {a b : ℝ} (hab : a < b) (x y : E) :
    nonautonomousMinimalAction L a b x y ≤
      ∫ s in a..b, L (s, x + ((s - a) / (b - a)) • (y - x), (b - a)⁻¹ • (y - x)) := by
  have hseg := hL.nonautonomousMinimalAction_le_integral hab
    (hL.isNonautonomousActionCurve_segment hab x y)
  simpa only [deriv_nonaut_segment] using hseg

end ActionBounds

end NonautonomousTonelliDefs

/-! ### 2. Infimal Semiconcavity, Proximal Gradients, and Locally Semiconcave Viscosity Bridge -/

section InfimalSemiconcavityAndHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Infimal-family paraboloid semiconcavity**: if `u(x) = inf_{z ∈ Z} F(z, x)` on `Ω` is
attained at each `x ∈ Ω` by some `z_x ∈ Z` and each `F(z, ·)` satisfies a uniform upper
paraboloid bound of modulus `K` on `Ω`, then `u` is `K`-semiconcave on `Ω`
(`TauCeti.IsSemiConcaveOn K Ω u`). -/
theorem isSemiConcaveOn_iInf_of_paraboloid {Z : Type*} {K : ℝ} {Ω : Set E}
    {F : Z → E → ℝ} {u : E → ℝ}
    (hinf : ∀ x ∈ Ω, ∀ z : Z, u x ≤ F z x)
    (hatt : ∀ x ∈ Ω, ∃ z : Z, u x = F z x)
    (hpar : ∀ z : Z, ∀ x ∈ Ω, ∃ p : E,
      ∀ y ∈ Ω, F z y ≤ F z x + ⟪p, y - x⟫_ℝ + (K / 2) * ‖y - x‖ ^ 2) :
    TauCeti.IsSemiConcaveOn K Ω u := by
  intro x hx
  obtain ⟨z, hzx⟩ := hatt x hx
  obtain ⟨p, hp⟩ := hpar z x hx
  refine ⟨p, fun y hy ↦ ?_⟩
  calc u y ≤ F z y := hinf y hy z
    _ ≤ F z x + ⟪p, y - x⟫_ℝ + (K / 2) * ‖y - x‖ ^ 2 := hp y hy
    _ = u x + ⟪p, y - x⟫_ℝ + (K / 2) * ‖y - x‖ ^ 2 := by rw [hzx]

/-- **Envelope slope identity for infimal families**: if `u(x) ≤ F x` on `Ω` with equality
`u(x₀) = F x₀` at an interior point `x₀ ∈ Ω` where `u` is differentiable and `F` satisfies an
upper paraboloid bound with slope `p`, then `p = ∇ u x₀`. -/
theorem eq_gradient_of_infimal_attainment [CompleteSpace E] [FiniteDimensional ℝ E]
    {Ω : Set E} {F : E → ℝ} {u : E → ℝ}
    {x₀ p : E} {K : ℝ} (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hle : ∀ y ∈ Ω, u y ≤ F y) (heq : u x₀ = F x₀)
    (hpar : ∀ y ∈ Ω, F y ≤ F x₀ + ⟪p, y - x₀⟫_ℝ + (K / 2) * ‖y - x₀‖ ^ 2)
    (hdiff : DifferentiableAt ℝ u x₀) :
    p = ∇ u x₀ := by
  refine TauCeti.eq_gradient_of_paraboloid (K := K) hdiff ?_
  filter_upwards [hΩ.mem_nhds hx₀] with y hy
  calc u y ≤ F y := hle y hy
    _ ≤ F x₀ + ⟪p, y - x₀⟫_ℝ + (K / 2) * ‖y - x₀‖ ^ 2 := hpar y hy
    _ = u x₀ + ⟪p, y - x₀⟫_ℝ + (K / 2) * ‖y - x₀‖ ^ 2 := by rw [heq]

/-- **Proximal subdifferential and differentiability for semiconcave functions**:
if `w : F → ℝ` is `K`-semiconcave on `Metric.ball z₀ r` (`r > 0`) and `φ` touches `w` from below
at `z₀` (`w z₀ = φ z₀` and `φ z ≤ w z` near `z₀`) with `φ` differentiable at `z₀`, then `w` is
differentiable at `z₀` with `HasGradientAt w (∇ φ z₀) z₀` and
`w z ≤ w z₀ + ⟪∇ φ z₀, z - z₀⟫_ℝ + (K / 2) * ‖z - z₀‖ ^ 2` on `Metric.ball z₀ r`. -/
theorem hasGradientAt_and_paraboloid_of_isSemiConcaveOn_of_touches_below
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K r : ℝ} (hr : 0 < r) {w φ : F → ℝ} {z₀ : F}
    (hsemi : TauCeti.IsSemiConcaveOn K (Metric.ball z₀ r) w)
    (hφ : DifferentiableAt ℝ φ z₀)
    (heq : w z₀ = φ z₀)
    (htouch : ∀ᶠ z in 𝓝 z₀, φ z ≤ w z) :
    HasGradientAt w (∇ φ z₀) z₀ ∧
      ∀ z ∈ Metric.ball z₀ r,
        w z ≤ w z₀ + ⟪∇ φ z₀, z - z₀⟫_ℝ + (K / 2) * ‖z - z₀‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hsemi z₀ (Metric.mem_ball_self hr)
  have hp_eq : p = ∇ φ z₀ := by
    by_contra hne
    set d : F := p - ∇ φ z₀
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hlim : Tendsto (fun t : ℝ ↦ z₀ - t • d) (𝓝[>] 0) (𝓝 z₀) :=
      (Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
    have hφ_o := (hasGradientAt_iff_isLittleO.mp hφ.hasGradientAt).bound
      (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    have hball_ev : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ r := Metric.ball_mem_nhds z₀ hr
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖d‖ ^ 2 / 2 ≤ (K / 2) * t * ‖d‖ ^ 2 := by
      filter_upwards [hlim.eventually (htouch.and (hφ_o.and hball_ev)),
        self_mem_nhdsWithin] with t ⟨ht_le, hφ_b, ht_ball⟩ (ht_pos : 0 < t)
      have h1 := hp (z₀ - t • d) ht_ball
      rw [sub_sub_cancel_left] at h1 hφ_b
      have hφ1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hφ_b)).1
      simp only [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_neg_right,
        real_inner_smul_right] at h1 hφ1
      have hsub_in : ⟪p, d⟫_ℝ - ⟪∇ φ z₀, d⟫_ℝ = ‖d‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have hnorm_d : ‖p - ∇ φ z₀‖ = ‖d‖ := rfl
      rw [hnorm_d] at hφ1
      nlinarith
    have hlim0 : Tendsto (fun t : ℝ ↦ (K / 2) * t * ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto hlim0 hev]
  subst hp_eq
  refine ⟨?_, hp⟩
  rw [hasGradientAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  have hφ_o := (hasGradientAt_iff_isLittleO.mp hφ.hasGradientAt).bound (half_pos hε)
  set M : ℝ := max K 0 + 1
  have hM : 0 < M := by positivity
  filter_upwards [htouch, hφ_o, Metric.ball_mem_nhds z₀ hr,
    Metric.ball_mem_nhds z₀ (show 0 < ε / M by positivity)] with z hz_le hφ_z hz_r hz_eps
  have hlo : -(ε / 2 * ‖z - z₀‖) ≤ w z - w z₀ - ⟪∇ φ z₀, z - z₀⟫_ℝ := by
    have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hφ_z)).1
    linarith
  have hhi : w z - w z₀ - ⟪∇ φ z₀, z - z₀⟫_ℝ ≤ (M / 2) * ‖z - z₀‖ ^ 2 := by
    have h1 := hp z hz_r
    have hKM : K ≤ M := (le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKM zero_le_two)
      (sq_nonneg ‖z - z₀‖)]
  have hquad : (M / 2) * ‖z - z₀‖ ^ 2 ≤ ε / 2 * ‖z - z₀‖ := by
    have hz_n : ‖z - z₀‖ ≤ ε / M := by rw [← dist_eq_norm]; exact (mem_ball.mp hz_eps).le
    calc (M / 2) * ‖z - z₀‖ ^ 2 = (M * ‖z - z₀‖) / 2 * ‖z - z₀‖ := by ring
      _ ≤ (M * (ε / M)) / 2 * ‖z - z₀‖ := by gcongr
      _ = ε / 2 * ‖z - z₀‖ := by rw [mul_div_cancel₀ _ hM.ne']
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Space-time Hilbert norm bridge**: on `WithLp 2 (ℝ × E)` (the Hilbert space product of
`ℝ` and `E`), any `C¹` function `φ : ℝ → E → ℝ` at `(t₀, x₀)` has Hilbert gradient
`WithLp.toLp 2 (deriv (fun t ↦ φ t x₀) t₀, gradient (φ t₀) x₀)`. -/
theorem hasGradientAt_withLp_of_contDiffAt_uncurry [CompleteSpace E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    HasGradientAt (fun z : WithLp 2 (ℝ × E) ↦ φ z.ofLp.1 z.ofLp.2)
      (WithLp.toLp 2 (deriv (fun t ↦ φ t x₀) t₀, gradient (φ t₀) x₀))
      (WithLp.toLp 2 (t₀, x₀)) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  set pt : ℝ := deriv (fun t ↦ φ t x₀) t₀
  set px : E := gradient (φ t₀) x₀
  let L_equiv : WithLp 2 (ℝ × E) →L[ℝ] ℝ × E :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ z.ofLp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun z ↦ by
      rw [one_mul, Prod.norm_def, WithLp.prod_norm_eq_of_L2]
      exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ‖z.ofLp.2‖)))
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖z.ofLp.1‖)))
  have hheq : (fun z : WithLp 2 (ℝ × E) ↦ φ z.ofLp.1 z.ofLp.2) =
      (Function.uncurry φ) ∘ L_equiv := rfl
  rw [hheq]
  refine (hφ_diff.hasFDerivAt.comp (WithLp.toLp 2 (t₀, x₀)) L_equiv.hasFDerivAt).congr_fderiv ?_
  ext ⟨dt, dx⟩
  have hL_ev : L_equiv (WithLp.toLp 2 (dt, dx)) = (dt, dx) := rfl
  simp only [ContinuousLinearMap.comp_apply, hL_ev, InnerProductSpace.toDual_apply_apply,
    WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  have hdecomp : (dt, dx) = dt • ((1 : ℝ), (0 : E)) + ((0 : ℝ), dx) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul]
  have h1 : fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, (0 : E)) = pt := by
    have hc : HasDerivAt (fun t ↦ φ t x₀)
        (fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, (0 : E))) t₀ := by
      simpa [Function.comp_def] using
        hφ_diff.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀))
    exact hc.deriv.symm
  have h2 : fderiv ℝ (Function.uncurry φ) (t₀, x₀) ((0 : ℝ), dx) = ⟪px, dx⟫_ℝ := by
    have hc : HasFDerivAt (fun x ↦ φ t₀ x)
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      hφ_diff.hasFDerivAt.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))
    have hgrad : HasGradientAt (fun x ↦ φ t₀ x)
        ((toDual ℝ E).symm ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ E))) x₀ :=
      hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hc)
    have hpx_eq : px = (toDual ℝ E).symm
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      hgrad.gradient
    rw [hpx_eq]
    simp
  rw [h1, h2, mul_comm]

/-- **Locally semiconcave proximal viscosity supersolution verification (Hilbert space-time)**:
if `u : ℝ → E → ℝ` is locally semiconcave on an open product `I ×ˢ Ω` in the `WithLp 2 (ℝ × E)`
Hilbert norm and satisfies `0 ≤ G t₀ x₀ (u t₀ x₀) (∇_x u(t₀, x₀)) + ∂_t u(t₀, x₀)` at every
differentiability point `(t₀, x₀) ∈ I ×ˢ Ω`, then `u` satisfies the viscosity supersolution
inequality against all `C¹` test functions touching `u` from below on `I ×ˢ Ω`. -/
theorem isEvolutiveHJSupersolutionOn_of_locally_isSemiConcaveOn
    [FiniteDimensional ℝ E]
    {G : ℝ → E → ℝ → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ}
    (hIΩ : IsOpen (I ×ˢ Ω))
    (hsemi : ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∃ K : ℝ, ∃ r > 0,
      TauCeti.IsSemiConcaveOn K (Metric.ball (WithLp.toLp 2 (t₀, x₀)) r)
        (fun z : WithLp 2 (ℝ × E) ↦ u z.ofLp.1 z.ofLp.2))
    (hdiff_ge : ∀ t₀ ∈ I, ∀ x₀ ∈ Ω,
      DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀) →
      0 ≤ G t₀ x₀ (u t₀ x₀) (gradient (u t₀) x₀) + deriv (fun t ↦ u t x₀) t₀) :
    ∀ t₀ x₀ (φ : ℝ → E → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
      TauCeti.PDE.TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
      0 ≤ G t₀ x₀ (u t₀ x₀) (gradient (φ t₀) x₀) + deriv (fun t ↦ φ t x₀) t₀ := by
  intro t₀ x₀ φ hφ htouch
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, hx₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  obtain ⟨K, r, hr, hsc⟩ := hsemi t₀ ht₀ x₀ hx₀
  let L_equiv : WithLp 2 (ℝ × E) →L[ℝ] ℝ × E :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ z.ofLp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun z ↦ by
      rw [one_mul, Prod.norm_def, WithLp.prod_norm_eq_of_L2]
      exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ‖z.ofLp.2‖)))
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖z.ofLp.1‖)))
  let L_inv : ℝ × E →L[ℝ] WithLp 2 (ℝ × E) :=
    LinearMap.mkContinuous
      { toFun := fun q ↦ WithLp.toLp 2 q
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 2 fun q ↦ by
      change ‖WithLp.toLp 2 q‖ ≤ 2 * ‖q‖
      rw [WithLp.prod_norm_eq_of_L2, Prod.norm_def]
      have hm : 0 ≤ max ‖q.1‖ ‖q.2‖ := le_max_of_le_left (norm_nonneg _)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      change ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ (2 * max ‖q.1‖ ‖q.2‖) ^ 2
      have h1 : ‖q.1‖ ^ 2 ≤ (max ‖q.1‖ ‖q.2‖) ^ 2 := by
        gcongr; exact le_max_left _ _
      have h2 : ‖q.2‖ ^ 2 ≤ (max ‖q.1‖ ‖q.2‖) ^ 2 := by
        gcongr; exact le_max_right _ _
      nlinarith
  let w : WithLp 2 (ℝ × E) → ℝ := fun z ↦ u z.ofLp.1 z.ofLp.2
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ φ z.ofLp.1 z.ofLp.2
  have hψ_grad := hasGradientAt_withLp_of_contDiffAt_uncurry hφ
  have htouch_lp : ∀ᶠ z in 𝓝 (WithLp.toLp 2 (t₀, x₀)), ψ z ≤ w z :=
    L_equiv.continuous.continuousAt.tendsto.eventually hle
  obtain ⟨hw_grad, _⟩ := hasGradientAt_and_paraboloid_of_isSemiConcaveOn_of_touches_below
    hr hsc hψ_grad.differentiableAt heq htouch_lp
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀) := by
    have hcomp : Function.uncurry u = w ∘ L_inv := rfl
    rw [hcomp]
    exact hw_grad.differentiableAt.comp (t₀, x₀) L_inv.differentiableAt
  have hu_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) := hφ
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hut : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀ := by
    simpa [Function.comp_def] using hu_diff.comp t₀ hline_t
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using (hφ.differentiableAt one_ne_zero).comp t₀ hline_t
  have hux : DifferentiableAt ℝ (fun x ↦ u t₀ x) x₀ := by
    simpa [Function.comp_def] using hu_diff.comp x₀ hline_x
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using (hφ.differentiableAt one_ne_zero).comp x₀ hline_x
  have hmin_t : IsLocalMin (fun t ↦ u t x₀ - φ t x₀) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, φ t x₀ ≤ u t x₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht_le
    linarith
  have hd_eq : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
    have h0 := hmin_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u t x₀ - φ t x₀) t₀ =
        deriv (fun t ↦ u t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
      (hut.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmin_x : IsLocalMin (fun x ↦ u t₀ x - φ t₀ x) x₀ := by
    have hslice : ∀ᶠ x in 𝓝 x₀, φ t₀ x ≤ u t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx_le
    linarith
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ u t₀ x) x₀ := by
    have h0 := hmin_x.fderiv_eq_zero
    have hsub : fderiv ℝ (fun x ↦ u t₀ x - φ t₀ x) x₀ =
        fderiv ℝ (fun x ↦ u t₀ x) x₀ - fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
      fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  have hg_eq : gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
    simp only [gradient, hf_eq]
  rw [hd_eq, hg_eq]
  exact hdiff_ge t₀ ht₀ x₀ hx₀ hu_diff

/-- **Witnesses on `EuclideanSpace ℝ (Fin 1)`**: exhibits an explicit nonautonomous `C²` Tonelli
Lagrangian `L(t, x, v) = (1 / 2) * ‖v‖^2` together with a non-Tonelli counterexample `0`,
verifying all conditions of `IsNonautonomousTonelliLagrangian` under standard Lean axioms. -/
theorem exists_nonautonomousTonelli_witnesses :
    ∃ (L₁ L₂ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ),
      IsNonautonomousTonelliLagrangian L₁ ∧ ¬ IsNonautonomousTonelliLagrangian L₂ := by
  let L₁ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ‖z.2.2‖ ^ 2
  let L₂ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  have h1 : IsNonautonomousTonelliLagrangian L₁ := by
    have hcd : ContDiff ℝ 2 L₁ := by
      simpa only [L₁] using (contDiff_const (c := (1 / 2 : ℝ))).mul
        (((contDiff_snd : ContDiff ℝ 2
          (fun z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            z.2)).snd).norm_sq ℝ)
    refine ⟨hcd, fun _ _ ↦ Dynamics.isLocallyUniformlyConvex_half_norm_sq,
      ⟨0, fun _ _ v ↦ by simp only [L₁]; positivity⟩, fun M ↦ ?_, fun T _ ↦ ?_⟩
    · refine ⟨max (2 * M) 1, by positivity, fun _ _ v hv ↦ ?_⟩
      have h1 : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
      have h2 : 2 * M ≤ ‖v‖ := (le_max_left _ _).trans hv
      calc M * ‖v‖ = (1 / 2 : ℝ) * (2 * M) * ‖v‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖v‖ * ‖v‖ := by gcongr
        _ = L₁ (0, 0, v) := by simp only [L₁]; ring
    · refine ⟨0, le_rfl, fun t _ x v ↦ ?_⟩
      simp only [L₁, deriv_const', abs_zero, zero_mul, le_rfl]
  have h2 : ¬ IsNonautonomousTonelliLagrangian L₂ := fun h ↦
    Dynamics.not_isLocallyUniformlyConvex_zero (E := EuclideanSpace ℝ (Fin 1))
      (h.isLocallyUniformlyConvex_fiber 0 0)
  exact ⟨L₁, L₂, h1, h2⟩

end InfimalSemiconcavityAndHJ

end Variational
