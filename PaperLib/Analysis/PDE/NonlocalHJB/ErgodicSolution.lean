module

public import PaperLib.Analysis.PDE.NonlocalHJB.LevyOperator
public import PaperLib.Analysis.PDE.NonlocalHJB.ParabolicSpaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stationary Ergodic Nonlocal Hamilton–Jacobi–Bellman Solutions

This module defines viscosity and classical solution predicates for stationary ergodic nonlocal
Hamilton–Jacobi–Bellman equations driven by pure-jump Lévy operators on real Hilbert spaces:
\[
  \lambda - \mathcal{L} u(x) + H(x, D u(x)) + \langle b(x), D u(x) \rangle = f(x)
  \qquad (x \in E),
\]
together with unfolding equations (`_def`, `_iff`), positive constant-function sanity checks, and a
negative constant-function sharpness witness.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace NonlocalPDE

open MeasureTheory

/-! ### Stationary Ergodic Nonlocal HJB Viscosity and Classical Solutions -/

/-- Viscosity subsolution predicate for the stationary ergodic nonlocal HJB equation
`λ - ℒ u + H(x, Du) + ⟨b(x), Du⟩ ≤ f(x)` on `E` in `USC(E) ∩ L^∞(E)`. -/
def IsNonlocalErgodicHJBSubsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) : Prop :=
  UpperSemicontinuous u ∧ (∃ M : ℝ, ∀ x : E, |u x| ≤ M) ∧
    ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : E → ℝ,
      ContDiff ℝ 2 φ →
      (∀ x ∈ Metric.ball xHat r, u x - φ x ≤ u xHat - φ xHat) →
      lam - levyOperatorSmall ν r xHat φ (gradient φ xHat) -
          levyOperatorLarge ν r xHat u (gradient φ xHat) +
          H xHat (gradient φ xHat) + inner ℝ (b xHat) (gradient φ xHat) ≤
        f xHat

/-- Unfolding equality for `IsNonlocalErgodicHJBSubsolution`. -/
theorem isNonlocalErgodicHJBSubsolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBSubsolution ν b H f lam u =
      (UpperSemicontinuous u ∧ (∃ M : ℝ, ∀ x : E, |u x| ≤ M) ∧
        ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : E → ℝ,
          ContDiff ℝ 2 φ →
          (∀ x ∈ Metric.ball xHat r, u x - φ x ≤ u xHat - φ xHat) →
          lam - levyOperatorSmall ν r xHat φ (gradient φ xHat) -
              levyOperatorLarge ν r xHat u (gradient φ xHat) +
              H xHat (gradient φ xHat) + inner ℝ (b xHat) (gradient φ xHat) ≤
            f xHat) := by
  rfl

/-- Characterization of `IsNonlocalErgodicHJBSubsolution`. -/
@[simp]
theorem isNonlocalErgodicHJBSubsolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBSubsolution ν b H f lam u ↔
      UpperSemicontinuous u ∧ (∃ M : ℝ, ∀ x : E, |u x| ≤ M) ∧
        ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : E → ℝ,
          ContDiff ℝ 2 φ →
          (∀ x ∈ Metric.ball xHat r, u x - φ x ≤ u xHat - φ xHat) →
          lam - levyOperatorSmall ν r xHat φ (gradient φ xHat) -
              levyOperatorLarge ν r xHat u (gradient φ xHat) +
              H xHat (gradient φ xHat) + inner ℝ (b xHat) (gradient φ xHat) ≤
            f xHat :=
  Iff.rfl

/-- Viscosity supersolution predicate for the stationary ergodic nonlocal HJB equation
`λ - ℒ u + H(x, Du) + ⟨b(x), Du⟩ ≥ f(x)` on `E` in `LSC(E) ∩ L^∞(E)`. -/
def IsNonlocalErgodicHJBSupersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) : Prop :=
  LowerSemicontinuous u ∧ (∃ M : ℝ, ∀ x : E, |u x| ≤ M) ∧
    ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : E → ℝ,
      ContDiff ℝ 2 φ →
      (∀ x ∈ Metric.ball xHat r, u xHat - φ xHat ≤ u x - φ x) →
      f xHat ≤
        lam - levyOperatorSmall ν r xHat φ (gradient φ xHat) -
          levyOperatorLarge ν r xHat u (gradient φ xHat) +
          H xHat (gradient φ xHat) + inner ℝ (b xHat) (gradient φ xHat)

/-- Unfolding equality for `IsNonlocalErgodicHJBSupersolution`. -/
theorem isNonlocalErgodicHJBSupersolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBSupersolution ν b H f lam u =
      (LowerSemicontinuous u ∧ (∃ M : ℝ, ∀ x : E, |u x| ≤ M) ∧
        ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : E → ℝ,
          ContDiff ℝ 2 φ →
          (∀ x ∈ Metric.ball xHat r, u xHat - φ xHat ≤ u x - φ x) →
          f xHat ≤
            lam - levyOperatorSmall ν r xHat φ (gradient φ xHat) -
              levyOperatorLarge ν r xHat u (gradient φ xHat) +
              H xHat (gradient φ xHat) + inner ℝ (b xHat) (gradient φ xHat)) := by
  rfl

/-- Characterization of `IsNonlocalErgodicHJBSupersolution`. -/
@[simp]
theorem isNonlocalErgodicHJBSupersolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBSupersolution ν b H f lam u ↔
      LowerSemicontinuous u ∧ (∃ M : ℝ, ∀ x : E, |u x| ≤ M) ∧
        ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : E → ℝ,
          ContDiff ℝ 2 φ →
          (∀ x ∈ Metric.ball xHat r, u xHat - φ xHat ≤ u x - φ x) →
          f xHat ≤
            lam - levyOperatorSmall ν r xHat φ (gradient φ xHat) -
              levyOperatorLarge ν r xHat u (gradient φ xHat) +
              H xHat (gradient φ xHat) + inner ℝ (b xHat) (gradient φ xHat) :=
  Iff.rfl

/-- Viscosity solution predicate for the stationary ergodic nonlocal HJB equation. -/
def IsNonlocalErgodicHJBSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) : Prop :=
  IsNonlocalErgodicHJBSubsolution ν b H f lam u ∧
    IsNonlocalErgodicHJBSupersolution ν b H f lam u

/-- Unfolding equality for `IsNonlocalErgodicHJBSolution`. -/
theorem isNonlocalErgodicHJBSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBSolution ν b H f lam u =
      (IsNonlocalErgodicHJBSubsolution ν b H f lam u ∧
        IsNonlocalErgodicHJBSupersolution ν b H f lam u) := by
  rfl

/-- Characterization of `IsNonlocalErgodicHJBSolution`. -/
@[simp]
theorem isNonlocalErgodicHJBSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBSolution ν b H f lam u ↔
      IsNonlocalErgodicHJBSubsolution ν b H f lam u ∧
        IsNonlocalErgodicHJBSupersolution ν b H f lam u :=
  Iff.rfl

/-- Classical solution predicate for the stationary ergodic nonlocal HJB equation
`λ - ℒ u + H(x, Du) + ⟨b(x), Du⟩ = f(x)` on `E`. -/
def IsNonlocalErgodicHJBClassicalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) : Prop :=
  (∀ x : E, DifferentiableAt ℝ u x) ∧
    (∀ x : E, Integrable (levyIntegrand u x (gradient u x)) ν) ∧
    Continuous (gradient u) ∧
    Continuous (levyOperator ν u) ∧
    ∀ x : E, lam - levyOperator ν u x + H x (gradient u x) +
      inner ℝ (b x) (gradient u x) = f x

/-- Unfolding equality for `IsNonlocalErgodicHJBClassicalSolution`. -/
theorem isNonlocalErgodicHJBClassicalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBClassicalSolution ν b H f lam u =
      ((∀ x : E, DifferentiableAt ℝ u x) ∧
        (∀ x : E, Integrable (levyIntegrand u x (gradient u x)) ν) ∧
        Continuous (gradient u) ∧
        Continuous (levyOperator ν u) ∧
        ∀ x : E, lam - levyOperator ν u x + H x (gradient u x) +
          inner ℝ (b x) (gradient u x) = f x) := by
  rfl

/-- Characterization of `IsNonlocalErgodicHJBClassicalSolution`. -/
@[simp]
theorem isNonlocalErgodicHJBClassicalSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam : ℝ)
    (u : E → ℝ) :
    IsNonlocalErgodicHJBClassicalSolution ν b H f lam u ↔
      (∀ x : E, DifferentiableAt ℝ u x) ∧
        (∀ x : E, Integrable (levyIntegrand u x (gradient u x)) ν) ∧
        Continuous (gradient u) ∧
        Continuous (levyOperator ν u) ∧
        ∀ x : E, lam - levyOperator ν u x + H x (gradient u x) +
          inner ℝ (b x) (gradient u x) = f x :=
  Iff.rfl

/-! ### Constant-Function Sanity Checks and Sharpness -/

private theorem ergodic_const_test_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {r c : ℝ} {xHat : E} {φ : E → ℝ} (hr : 0 < r) (hφ : ContDiff ℝ 2 φ)
    (hmax : ∀ x ∈ Metric.ball xHat r, c - φ x ≤ c - φ xHat) :
    gradient φ xHat = 0 ∧ 0 ≤ levyOperatorSmall ν r xHat φ (gradient φ xHat) := by
  have hball : ∀ x ∈ Metric.ball xHat r, φ xHat ≤ φ x := fun x hx ↦ by linarith [hmax x hx]
  have hmin : IsLocalMin φ xHat := Filter.mem_of_superset (Metric.ball_mem_nhds xHat hr) hball
  have hgx : gradient φ xHat = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  have hsub : Metric.closedBall xHat r ⊆ {x : E | φ xHat ≤ φ x} := by
    rw [← closure_ball xHat hr.ne']
    exact closure_minimal hball (isClosed_le continuous_const hφ.continuous)
  refine ⟨hgx, ?_⟩
  rw [hgx, levyOperatorSmall_def]
  refine setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun z hz ↦ ?_
  simp only [levyIntegrand_apply, inner_zero_left, ite_self, sub_zero]
  have hcb : φ xHat ≤ φ (xHat + z) :=
    hsub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  linarith

private theorem ergodic_const_test_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {r c : ℝ} {xHat : E} {φ : E → ℝ} (hr : 0 < r) (hφ : ContDiff ℝ 2 φ)
    (hmin : ∀ x ∈ Metric.ball xHat r, c - φ xHat ≤ c - φ x) :
    gradient φ xHat = 0 ∧ levyOperatorSmall ν r xHat φ (gradient φ xHat) ≤ 0 := by
  have hball : ∀ x ∈ Metric.ball xHat r, φ x ≤ φ xHat := fun x hx ↦ by linarith [hmin x hx]
  have hmax : IsLocalMax φ xHat := Filter.mem_of_superset (Metric.ball_mem_nhds xHat hr) hball
  have hgx : gradient φ xHat = 0 := by rw [gradient, hmax.fderiv_eq_zero, map_zero]
  have hsub : Metric.closedBall xHat r ⊆ {x : E | φ x ≤ φ xHat} := by
    rw [← closure_ball xHat hr.ne']
    exact closure_minimal hball (isClosed_le hφ.continuous continuous_const)
  refine ⟨hgx, ?_⟩
  rw [hgx, levyOperatorSmall_def]
  refine setIntegral_nonpos Metric.isClosed_closedBall.measurableSet fun z hz ↦ ?_
  simp only [levyIntegrand_apply, inner_zero_left, ite_self, sub_zero]
  have hcb : φ (xHat + z) ≤ φ xHat :=
    hsub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  linarith

/-- Every constant function `c` is a viscosity solution of the stationary ergodic nonlocal HJB
equation whenever `λ + H x 0 = f x` on `E`. -/
theorem isNonlocalErgodicHJBSolution_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam c : ℝ)
    (hf : ∀ x : E, lam + H x 0 = f x) :
    IsNonlocalErgodicHJBSolution ν b H f lam (fun _ ↦ c) := by
  refine ⟨⟨upperSemicontinuous_const, ⟨|c|, fun _ ↦ le_rfl⟩, ?_⟩,
    ⟨lowerSemicontinuous_const, ⟨|c|, fun _ ↦ le_rfl⟩, ?_⟩⟩
  · intro xHat r hr _ φ hφ hmax
    obtain ⟨hgx, hsmall⟩ := ergodic_const_test_min (ν := ν) hr hφ hmax
    rw [hgx] at hsmall
    rw [hgx, levyOperatorLarge_const, inner_zero_right, ← hf xHat]
    linarith
  · intro xHat r hr _ φ hφ hmin
    obtain ⟨hgx, hsmall⟩ := ergodic_const_test_max (ν := ν) hr hφ hmin
    rw [hgx] at hsmall
    rw [hgx, levyOperatorLarge_const, inner_zero_right, ← hf xHat]
    linarith

/-- Every constant function `c` is a classical solution of the stationary ergodic nonlocal HJB
equation whenever `λ + H x 0 = f x` on `E`. -/
theorem isNonlocalErgodicHJBClassicalSolution_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam c : ℝ)
    (hf : ∀ x : E, lam + H x 0 = f x) :
    IsNonlocalErgodicHJBClassicalSolution ν b H f lam (fun _ ↦ c) := by
  have hgrad : gradient (fun _ : E ↦ c) = fun _ ↦ (0 : E) := by
    funext x
    simp
  have hlevy : levyOperator ν (fun _ : E ↦ c) = fun _ ↦ (0 : ℝ) := by
    funext x
    rw [levyOperator_def, hgrad]
    exact levyOperatorAt_const ν c x
  refine ⟨fun _ ↦ differentiableAt_const c, fun x ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [hgrad]
    have heq : levyIntegrand (fun _ : E ↦ c) x 0 = 0 :=
      funext fun z ↦ levyIntegrand_const c x z
    rw [heq]
    exact integrable_zero E ℝ ν
  · rw [hgrad]
    exact continuous_const
  · rw [hlevy]
    exact continuous_const
  · rw [hgrad, hlevy]
    simpa using hf x

/-- Negative sharpness witness: if `λ + H x₀ 0 ≠ f x₀` at some point `x₀`, then no constant
function is a viscosity solution of the stationary ergodic nonlocal HJB equation. -/
theorem not_isNonlocalErgodicHJBSolution_const_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : E → ℝ) (lam c : ℝ)
    {x₀ : E} (hne : lam + H x₀ 0 ≠ f x₀) :
    ¬ IsNonlocalErgodicHJBSolution ν b H f lam (fun _ ↦ c) := by
  rintro ⟨⟨_, _, hsub⟩, ⟨_, _, hsup⟩⟩
  have hgrad : gradient (fun _ : E ↦ c) x₀ = 0 := by simp
  have h1 := hsub x₀ 1 zero_lt_one le_rfl (fun _ ↦ c) contDiff_const (fun _ _ ↦ le_rfl)
  have h2 := hsup x₀ 1 zero_lt_one le_rfl (fun _ ↦ c) contDiff_const (fun _ _ ↦ le_rfl)
  rw [hgrad, levyOperatorSmall_const, levyOperatorLarge_const, inner_zero_right] at h1 h2
  exact hne (by linarith)

end NonlocalPDE
