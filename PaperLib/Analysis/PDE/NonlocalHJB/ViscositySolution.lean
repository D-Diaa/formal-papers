module

public import PaperLib.Analysis.PDE.NonlocalHJB.LevyOperator
public import PaperLib.Analysis.PDE.NonlocalHJB.ParabolicSpaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Viscosity and Classical Solutions for Parabolic Nonlocal Hamilton–Jacobi–Bellman Equations

This module develops foundational viscosity and classical solution predicates for parabolic
nonlocal Hamilton–Jacobi–Bellman (HJB) equations driven by pure-jump Lévy operators on real
Hilbert spaces:

1. **Parabolic nonlocal HJB viscosity and classical solutions**: forward nonlinear parabolic HJB
   (`∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ = f(t, x)`), backward nonlinear parabolic HJB
   (`-∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ = f(t, x)`), backward linear time-dependent drift
   parabolic equations (`-∂_t u - ℒ u + ⟨B(t, x), Du⟩ = f(t, x)`), classical solutions, and the
   exact time-reversal equivalence
   `isNonlocalBackwardParabolicHJBClassicalSolution_iff_timeReverse`.
2. **Constant-function viscosity sanity checks and sharpness**: verification that constant functions
   are viscosity solutions of the forward parabolic, backward parabolic, and backward linear
   nonlocal equations whenever the zero-gradient equation holds, and a negative sharpness witness
   when it fails.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace NonlocalPDE

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-- Viscosity subsolution predicate for the forward nonlinear parabolic nonlocal HJB equation
`∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ ≤ f(t, x)` on `(0, T) × E`. -/
def IsNonlocalParabolicHJBSubsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
    (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
    ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
      (∀ p ∈ parabolicTestNbhd T tHat r xHat,
        u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
      deriv (fun s ↦ φ s xHat) tHat -
          levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
          levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
          H xHat (gradient (φ tHat) xHat) + inner ℝ (b xHat) (gradient (φ tHat) xHat) ≤
        f tHat xHat

/-- Unfolding equality for `IsNonlocalParabolicHJBSubsolution`. -/
theorem isNonlocalParabolicHJBSubsolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBSubsolution ν b H f T u =
      (UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
          deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat) := by
  rfl

/-- Characterization of `IsNonlocalParabolicHJBSubsolution`. -/
@[simp]
theorem isNonlocalParabolicHJBSubsolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBSubsolution ν b H f T u ↔
      UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
          deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat :=
  Iff.rfl

/-- Viscosity supersolution predicate for the forward nonlinear parabolic nonlocal HJB equation
`∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ ≥ f(t, x)` on `(0, T) × E`. -/
def IsNonlocalParabolicHJBSupersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
    (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
    ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
      (∀ p ∈ parabolicTestNbhd T tHat r xHat,
        u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
      f tHat xHat ≤
        deriv (fun s ↦ φ s xHat) tHat -
          levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
          levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
          H xHat (gradient (φ tHat) xHat) + inner ℝ (b xHat) (gradient (φ tHat) xHat)

/-- Unfolding equality for `IsNonlocalParabolicHJBSupersolution`. -/
theorem isNonlocalParabolicHJBSupersolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBSupersolution ν b H f T u =
      (LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
          f tHat xHat ≤
            deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat)) := by
  rfl

/-- Characterization of `IsNonlocalParabolicHJBSupersolution`. -/
@[simp]
theorem isNonlocalParabolicHJBSupersolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBSupersolution ν b H f T u ↔
      LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
          f tHat xHat ≤
            deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat) :=
  Iff.rfl

/-- Viscosity solution predicate for the forward nonlinear parabolic nonlocal HJB equation. -/
def IsNonlocalParabolicHJBSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  IsNonlocalParabolicHJBSubsolution ν b H f T u ∧
    IsNonlocalParabolicHJBSupersolution ν b H f T u

/-- Unfolding equality for `IsNonlocalParabolicHJBSolution`. -/
theorem isNonlocalParabolicHJBSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBSolution ν b H f T u =
      (IsNonlocalParabolicHJBSubsolution ν b H f T u ∧
        IsNonlocalParabolicHJBSupersolution ν b H f T u) := by
  rfl

/-- Characterization of `IsNonlocalParabolicHJBSolution`. -/
@[simp]
theorem isNonlocalParabolicHJBSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBSolution ν b H f T u ↔
      IsNonlocalParabolicHJBSubsolution ν b H f T u ∧
        IsNonlocalParabolicHJBSupersolution ν b H f T u :=
  Iff.rfl

/-- Initial-value problem viscosity solution predicate for the forward parabolic nonlocal HJB
equation with initial datum `u₀`. -/
def IsNonlocalParabolicHJBIVPSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop :=
  IsNonlocalParabolicHJBSolution ν b H f T u ∧ ∀ x, u 0 x = u₀ x

/-- Unfolding equality for `IsNonlocalParabolicHJBIVPSolution`. -/
theorem isNonlocalParabolicHJBIVPSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u₀ : E → ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBIVPSolution ν b H f T u₀ u =
      (IsNonlocalParabolicHJBSolution ν b H f T u ∧ ∀ x, u 0 x = u₀ x) := by
  rfl

/-- Characterization of `IsNonlocalParabolicHJBIVPSolution`. -/
@[simp]
theorem isNonlocalParabolicHJBIVPSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u₀ : E → ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBIVPSolution ν b H f T u₀ u ↔
      IsNonlocalParabolicHJBSolution ν b H f T u ∧ ∀ x, u 0 x = u₀ x :=
  Iff.rfl

/-- Viscosity subsolution predicate for the backward nonlinear parabolic nonlocal HJB equation
`-∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ ≤ f(t, x)` on `(0, T) × E`. -/
def IsNonlocalBackwardParabolicHJBSubsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
    (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
    ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
      (∀ p ∈ parabolicTestNbhd T tHat r xHat,
        u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
      -deriv (fun s ↦ φ s xHat) tHat -
          levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
          levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
          H xHat (gradient (φ tHat) xHat) + inner ℝ (b xHat) (gradient (φ tHat) xHat) ≤
        f tHat xHat

/-- Unfolding equality for `IsNonlocalBackwardParabolicHJBSubsolution`. -/
theorem isNonlocalBackwardParabolicHJBSubsolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBSubsolution ν b H f T u =
      (UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
          -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat) := by
  rfl

/-- Characterization of `IsNonlocalBackwardParabolicHJBSubsolution`. -/
@[simp]
theorem isNonlocalBackwardParabolicHJBSubsolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBSubsolution ν b H f T u ↔
      UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
          -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat :=
  Iff.rfl

/-- Viscosity supersolution predicate for the backward nonlinear parabolic nonlocal HJB equation
`-∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ ≥ f(t, x)` on `(0, T) × E`. -/
def IsNonlocalBackwardParabolicHJBSupersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
    (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
    ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
      (∀ p ∈ parabolicTestNbhd T tHat r xHat,
        u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
      f tHat xHat ≤
        -deriv (fun s ↦ φ s xHat) tHat -
          levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
          levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
          H xHat (gradient (φ tHat) xHat) + inner ℝ (b xHat) (gradient (φ tHat) xHat)

/-- Unfolding equality for `IsNonlocalBackwardParabolicHJBSupersolution`. -/
theorem isNonlocalBackwardParabolicHJBSupersolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBSupersolution ν b H f T u =
      (LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
          f tHat xHat ≤
            -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat)) := by
  rfl

/-- Characterization of `IsNonlocalBackwardParabolicHJBSupersolution`. -/
@[simp]
theorem isNonlocalBackwardParabolicHJBSupersolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBSupersolution ν b H f T u ↔
      LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
          f tHat xHat ≤
            -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              H xHat (gradient (φ tHat) xHat) +
              inner ℝ (b xHat) (gradient (φ tHat) xHat) :=
  Iff.rfl

/-- Viscosity solution predicate for the backward nonlinear parabolic nonlocal HJB equation. -/
def IsNonlocalBackwardParabolicHJBSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  IsNonlocalBackwardParabolicHJBSubsolution ν b H f T u ∧
    IsNonlocalBackwardParabolicHJBSupersolution ν b H f T u

/-- Unfolding equality for `IsNonlocalBackwardParabolicHJBSolution`. -/
theorem isNonlocalBackwardParabolicHJBSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBSolution ν b H f T u =
      (IsNonlocalBackwardParabolicHJBSubsolution ν b H f T u ∧
        IsNonlocalBackwardParabolicHJBSupersolution ν b H f T u) := by
  rfl

/-- Characterization of `IsNonlocalBackwardParabolicHJBSolution`. -/
@[simp]
theorem isNonlocalBackwardParabolicHJBSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBSolution ν b H f T u ↔
      IsNonlocalBackwardParabolicHJBSubsolution ν b H f T u ∧
        IsNonlocalBackwardParabolicHJBSupersolution ν b H f T u :=
  Iff.rfl

/-- Terminal-value problem viscosity solution predicate for the backward parabolic nonlocal HJB
equation with terminal datum `uT`. -/
def IsNonlocalBackwardParabolicHJBTerminalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (uT : E → ℝ) (u : ℝ → E → ℝ) : Prop :=
  IsNonlocalBackwardParabolicHJBSolution ν b H f T u ∧ ∀ x, u T x = uT x

/-- Unfolding equality for `IsNonlocalBackwardParabolicHJBTerminalSolution`. -/
theorem isNonlocalBackwardParabolicHJBTerminalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (uT : E → ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBTerminalSolution ν b H f T uT u =
      (IsNonlocalBackwardParabolicHJBSolution ν b H f T u ∧ ∀ x, u T x = uT x) := by
  rfl

/-- Characterization of `IsNonlocalBackwardParabolicHJBTerminalSolution`. -/
@[simp]
theorem isNonlocalBackwardParabolicHJBTerminalSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (uT : E → ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBTerminalSolution ν b H f T uT u ↔
      IsNonlocalBackwardParabolicHJBSolution ν b H f T u ∧ ∀ x, u T x = uT x :=
  Iff.rfl

/-- Viscosity subsolution predicate for the backward linear parabolic nonlocal equation with
time-dependent drift `-∂_t u - ℒ u + ⟨B(t, x), Du⟩ ≤ f(t, x)` on `(0, T) × E`. -/
def IsNonlocalBackwardLinearSubsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
    (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
    ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
      (∀ p ∈ parabolicTestNbhd T tHat r xHat,
        u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
      -deriv (fun s ↦ φ s xHat) tHat -
          levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
          levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
          inner ℝ (B tHat xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat

/-- Unfolding equality for `IsNonlocalBackwardLinearSubsolution`. -/
theorem isNonlocalBackwardLinearSubsolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearSubsolution ν B f T u =
      (UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
          -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              inner ℝ (B tHat xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat) := by
  rfl

/-- Characterization of `IsNonlocalBackwardLinearSubsolution`. -/
@[simp]
theorem isNonlocalBackwardLinearSubsolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearSubsolution ν B f T u ↔
      UpperSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u p.1 p.2 - φ p.1 p.2 ≤ u tHat xHat - φ tHat xHat) →
          -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              inner ℝ (B tHat xHat) (gradient (φ tHat) xHat) ≤ f tHat xHat :=
  Iff.rfl

/-- Viscosity supersolution predicate for the backward linear parabolic nonlocal equation with
time-dependent drift `-∂_t u - ℒ u + ⟨B(t, x), Du⟩ ≥ f(t, x)` on `(0, T) × E`. -/
def IsNonlocalBackwardLinearSupersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
    (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
    ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
      ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
      (∀ p ∈ parabolicTestNbhd T tHat r xHat,
        u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
      f tHat xHat ≤
        -deriv (fun s ↦ φ s xHat) tHat -
          levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
          levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
          inner ℝ (B tHat xHat) (gradient (φ tHat) xHat)

/-- Unfolding equality for `IsNonlocalBackwardLinearSupersolution`. -/
theorem isNonlocalBackwardLinearSupersolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearSupersolution ν B f T u =
      (LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
          f tHat xHat ≤
            -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              inner ℝ (B tHat xHat) (gradient (φ tHat) xHat)) := by
  rfl

/-- Characterization of `IsNonlocalBackwardLinearSupersolution`. -/
@[simp]
theorem isNonlocalBackwardLinearSupersolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearSupersolution ν B f T u ↔
      LowerSemicontinuousOn (Function.uncurry u) (parabolicCylinder T E) ∧
        (∃ M : ℝ, ∀ p ∈ parabolicCylinder T E, |Function.uncurry u p| ≤ M) ∧
        ∀ tHat ∈ Set.Ioo 0 T, ∀ xHat : E, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ φ : ℝ → E → ℝ,
          ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E) →
          (∀ p ∈ parabolicTestNbhd T tHat r xHat,
            u tHat xHat - φ tHat xHat ≤ u p.1 p.2 - φ p.1 p.2) →
          f tHat xHat ≤
            -deriv (fun s ↦ φ s xHat) tHat -
              levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) -
              levyOperatorLarge ν r xHat (u tHat) (gradient (φ tHat) xHat) +
              inner ℝ (B tHat xHat) (gradient (φ tHat) xHat) :=
  Iff.rfl

/-- Viscosity solution predicate for the backward linear parabolic nonlocal equation. -/
def IsNonlocalBackwardLinearSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) : Prop :=
  IsNonlocalBackwardLinearSubsolution ν B f T u ∧
    IsNonlocalBackwardLinearSupersolution ν B f T u

/-- Unfolding equality for `IsNonlocalBackwardLinearSolution`. -/
theorem isNonlocalBackwardLinearSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearSolution ν B f T u =
      (IsNonlocalBackwardLinearSubsolution ν B f T u ∧
        IsNonlocalBackwardLinearSupersolution ν B f T u) := by
  rfl

/-- Characterization of `IsNonlocalBackwardLinearSolution`. -/
@[simp]
theorem isNonlocalBackwardLinearSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearSolution ν B f T u ↔
      IsNonlocalBackwardLinearSubsolution ν B f T u ∧
        IsNonlocalBackwardLinearSupersolution ν B f T u :=
  Iff.rfl

/-- Terminal-value problem viscosity solution predicate for the backward linear parabolic nonlocal
equation with terminal datum `ξ`. -/
def IsNonlocalBackwardLinearTerminalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (ξ : E → ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  IsNonlocalBackwardLinearSolution ν B f T u ∧ ∀ x, u T x = ξ x

/-- Unfolding equality for `IsNonlocalBackwardLinearTerminalSolution`. -/
theorem isNonlocalBackwardLinearTerminalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (ξ : E → ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearTerminalSolution ν B f T ξ u =
      (IsNonlocalBackwardLinearSolution ν B f T u ∧ ∀ x, u T x = ξ x) := by
  rfl

/-- Characterization of `IsNonlocalBackwardLinearTerminalSolution`. -/
@[simp]
theorem isNonlocalBackwardLinearTerminalSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (f : ℝ → E → ℝ) (T : ℝ) (ξ : E → ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardLinearTerminalSolution ν B f T ξ u ↔
      IsNonlocalBackwardLinearSolution ν B f T u ∧ ∀ x, u T x = ξ x :=
  Iff.rfl

/-- Classical solution predicate for the forward nonlinear parabolic nonlocal HJB equation
`∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ = f(t, x)` on `(0, T) × E`. -/
def IsNonlocalParabolicHJBClassicalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : E, Integrable (levyIntegrand (u t) x (gradient (u t) x)) ν) ∧
    ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (parabolicCylinder T E) ∧
    ContinuousOn (fun p : ℝ × E ↦ gradient (u p.1) p.2) (parabolicCylinder T E) ∧
    ContinuousOn (fun p : ℝ × E ↦ levyOperator ν (u p.1) p.2) (parabolicCylinder T E) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ x,
      deriv (fun s ↦ u s x) t - levyOperator ν (u t) x + H x (gradient (u t) x) +
        inner ℝ (b x) (gradient (u t) x) = f t x

/-- Unfolding equality for `IsNonlocalParabolicHJBClassicalSolution`. -/
theorem isNonlocalParabolicHJBClassicalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBClassicalSolution ν b H f T u =
      ((∀ t ∈ Set.Ioo 0 T, ∀ x,
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : E,
          Integrable (levyIntegrand (u t) x (gradient (u t) x)) ν) ∧
        ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ gradient (u p.1) p.2) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ levyOperator ν (u p.1) p.2) (parabolicCylinder T E) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ x,
          deriv (fun s ↦ u s x) t - levyOperator ν (u t) x + H x (gradient (u t) x) +
            inner ℝ (b x) (gradient (u t) x) = f t x) := by
  rfl

/-- Characterization of `IsNonlocalParabolicHJBClassicalSolution`. -/
@[simp]
theorem isNonlocalParabolicHJBClassicalSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalParabolicHJBClassicalSolution ν b H f T u ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x,
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : E,
          Integrable (levyIntegrand (u t) x (gradient (u t) x)) ν) ∧
        ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ gradient (u p.1) p.2) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ levyOperator ν (u p.1) p.2) (parabolicCylinder T E) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ x,
          deriv (fun s ↦ u s x) t - levyOperator ν (u t) x + H x (gradient (u t) x) +
            inner ℝ (b x) (gradient (u t) x) = f t x :=
  Iff.rfl

/-- Classical solution predicate for the backward nonlinear parabolic nonlocal HJB equation
`-∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ = f(t, x)` on `(0, T) × E`. -/
def IsNonlocalBackwardParabolicHJBClassicalSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : E, Integrable (levyIntegrand (u t) x (gradient (u t) x)) ν) ∧
    ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (parabolicCylinder T E) ∧
    ContinuousOn (fun p : ℝ × E ↦ gradient (u p.1) p.2) (parabolicCylinder T E) ∧
    ContinuousOn (fun p : ℝ × E ↦ levyOperator ν (u p.1) p.2) (parabolicCylinder T E) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ x,
      -deriv (fun s ↦ u s x) t - levyOperator ν (u t) x + H x (gradient (u t) x) +
        inner ℝ (b x) (gradient (u t) x) = f t x

/-- Unfolding equality for `IsNonlocalBackwardParabolicHJBClassicalSolution`. -/
theorem isNonlocalBackwardParabolicHJBClassicalSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBClassicalSolution ν b H f T u =
      ((∀ t ∈ Set.Ioo 0 T, ∀ x,
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : E,
          Integrable (levyIntegrand (u t) x (gradient (u t) x)) ν) ∧
        ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ gradient (u p.1) p.2) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ levyOperator ν (u p.1) p.2) (parabolicCylinder T E) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ x,
          -deriv (fun s ↦ u s x) t - levyOperator ν (u t) x + H x (gradient (u t) x) +
            inner ℝ (b x) (gradient (u t) x) = f t x) := by
  rfl

/-- Characterization of `IsNonlocalBackwardParabolicHJBClassicalSolution`. -/
@[simp]
theorem isNonlocalBackwardParabolicHJBClassicalSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBClassicalSolution ν b H f T u ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x,
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x : E,
          Integrable (levyIntegrand (u t) x (gradient (u t) x)) ν) ∧
        ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ gradient (u p.1) p.2) (parabolicCylinder T E) ∧
        ContinuousOn (fun p : ℝ × E ↦ levyOperator ν (u p.1) p.2) (parabolicCylinder T E) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ x,
          -deriv (fun s ↦ u s x) t - levyOperator ν (u t) x + H x (gradient (u t) x) +
            inner ℝ (b x) (gradient (u t) x) = f t x :=
  Iff.rfl

private theorem timeReverse_mem_Ioo {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    T - t ∈ Set.Ioo 0 T :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem timeReverse_mapsTo_parabolicCylinder {E : Type*} (T : ℝ) :
    Set.MapsTo (fun p : ℝ × E ↦ (T - p.1, p.2))
      (parabolicCylinder T E) (parabolicCylinder T E) := by
  intro p hp
  rw [mem_parabolicCylinder_iff] at hp ⊢
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

private theorem deriv_comp_sub_const {g : ℝ → ℝ} {T t : ℝ}
    (hg : DifferentiableAt ℝ g (T - t)) :
    deriv (fun s ↦ g (T - s)) t = -deriv g (T - t) := by
  have h1 : HasDerivAt (fun s ↦ T - s) (-1) t := (hasDerivAt_id t).const_sub T
  have h2 : HasDerivAt (fun s ↦ g (T - s)) (deriv g (T - t) * (-1)) t :=
    hg.hasDerivAt.comp t h1
  simpa [mul_neg_one] using h2.deriv

/-- Time reversal `t ↦ T - t` establishes an exact equivalence between classical solutions of the
backward and forward nonlinear parabolic nonlocal HJB equations on `(0, T) × E`. -/
theorem isNonlocalBackwardParabolicHJBClassicalSolution_iff_timeReverse {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T : ℝ)
    (u : ℝ → E → ℝ) :
    IsNonlocalBackwardParabolicHJBClassicalSolution ν b H f T u ↔
      IsNonlocalParabolicHJBClassicalSolution ν b H (fun t x ↦ f (T - t) x) T
        (fun t x ↦ u (T - t) x) := by
  have hrev_cont : Continuous (fun p : ℝ × E ↦ (T - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hrev_maps := timeReverse_mapsTo_parabolicCylinder (E := E) T
  constructor
  · rintro ⟨hdiff, hint, hdt, hgrad, hlevy, heq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x
      have ht' := timeReverse_mem_Ioo ht
      have h1 : DifferentiableAt ℝ (fun s ↦ T - s) t :=
        (differentiableAt_const T).sub differentiableAt_id
      exact ⟨(hdiff (T - t) ht' x).1.comp t h1, (hdiff (T - t) ht' x).2⟩
    · exact fun t ht x ↦ hint (T - t) (timeReverse_mem_Ioo ht) x
    · have hcont : ContinuousOn (fun p : ℝ × E ↦ -deriv (fun s ↦ u s p.2) (T - p.1))
          (parabolicCylinder T E) :=
        (hdt.comp hrev_cont.continuousOn hrev_maps).neg
      refine hcont.congr fun p hp ↦ ?_
      rw [mem_parabolicCylinder_iff] at hp
      exact deriv_comp_sub_const (hdiff (T - p.1) (timeReverse_mem_Ioo hp) p.2).1
    · exact hgrad.comp hrev_cont.continuousOn hrev_maps
    · exact hlevy.comp hrev_cont.continuousOn hrev_maps
    · intro t ht x
      have ht' := timeReverse_mem_Ioo ht
      rw [deriv_comp_sub_const (hdiff (T - t) ht' x).1]
      exact heq (T - t) ht' x
  · rintro ⟨hdiff, hint, hdt, hgrad, hlevy, heq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x
      have ht' := timeReverse_mem_Ioo ht
      have h1 : DifferentiableAt ℝ (fun s ↦ T - s) t :=
        (differentiableAt_const T).sub differentiableAt_id
      have hd_t : DifferentiableAt ℝ (fun s ↦ u s x) t := by
        have h := (hdiff (T - t) ht' x).1.comp t h1
        convert h using 1
        funext s
        simp [Function.comp]
      have hd_x : DifferentiableAt ℝ (u t) x := by
        simpa [sub_sub_cancel] using (hdiff (T - t) ht' x).2
      exact ⟨hd_t, hd_x⟩
    · intro t ht x
      simpa [sub_sub_cancel] using hint (T - t) (timeReverse_mem_Ioo ht) x
    · have hcont : ContinuousOn
          (fun p : ℝ × E ↦ -deriv (fun s ↦ u (T - s) p.2) (T - p.1))
          (parabolicCylinder T E) :=
        (hdt.comp hrev_cont.continuousOn hrev_maps).neg
      refine hcont.congr fun p hp ↦ ?_
      rw [mem_parabolicCylinder_iff] at hp
      have ht' := timeReverse_mem_Ioo hp
      have h := deriv_comp_sub_const (g := fun s ↦ u (T - s) p.2) (hdiff (T - p.1) ht' p.2).1
      simpa [sub_sub_cancel] using h
    · refine (hgrad.comp hrev_cont.continuousOn hrev_maps).congr fun p _ ↦ ?_
      simp [sub_sub_cancel]
    · refine (hlevy.comp hrev_cont.continuousOn hrev_maps).congr fun p _ ↦ ?_
      simp [sub_sub_cancel]
    · intro t ht x
      have ht' := timeReverse_mem_Ioo ht
      have hd : deriv (fun s ↦ u s x) t = -deriv (fun s ↦ u (T - s) x) (T - t) := by
        have h := deriv_comp_sub_const (g := fun s ↦ u (T - s) x) (hdiff (T - t) ht' x).1
        simpa [sub_sub_cancel] using h
      have hmain := heq (T - t) ht' x
      dsimp only at hmain
      rw [sub_sub_cancel] at hmain
      rw [hd, neg_neg]
      exact hmain

/-! ### Constant-Function Viscosity Sanity Checks -/

private theorem le_on_closedBall_of_le_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {xHat : E} {r : ℝ} (hr : 0 < r) (hg : Continuous g)
    (hle : ∀ x ∈ Metric.ball xHat r, g xHat ≤ g x) :
    ∀ z ∈ Metric.closedBall (0 : E) r, g xHat ≤ g (xHat + z) := by
  have hsub : Metric.closedBall xHat r ⊆ {x : E | g xHat ≤ g x} := by
    rw [← closure_ball xHat hr.ne']
    exact closure_minimal hle (isClosed_le continuous_const hg)
  intro z hz
  exact hsub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)

private theorem ge_on_closedBall_of_ge_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {xHat : E} {r : ℝ} (hr : 0 < r) (hg : Continuous g)
    (hge : ∀ x ∈ Metric.ball xHat r, g x ≤ g xHat) :
    ∀ z ∈ Metric.closedBall (0 : E) r, g (xHat + z) ≤ g xHat := by
  have hsub : Metric.closedBall xHat r ⊆ {x : E | g x ≤ g xHat} := by
    rw [← closure_ball xHat hr.ne']
    exact closure_minimal hge (isClosed_le hg continuous_const)
  intro z hz
  exact hsub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)

private theorem parabolic_const_test_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {T tHat r c : ℝ} {xHat : E} {φ : ℝ → E → ℝ}
    (ht : tHat ∈ Set.Ioo 0 T) (hr : 0 < r)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E))
    (hmax : ∀ p ∈ parabolicTestNbhd T tHat r xHat, c - φ p.1 p.2 ≤ c - φ tHat xHat) :
    deriv (fun s ↦ φ s xHat) tHat = 0 ∧
      gradient (φ tHat) xHat = 0 ∧
      0 ≤ levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) := by
  have hφ_ge : ∀ p ∈ parabolicTestNbhd T tHat r xHat, φ tHat xHat ≤ φ p.1 p.2 :=
    fun p hp ↦ by linarith [hmax p hp]
  have hmin_t : IsLocalMin (fun s ↦ φ s xHat) tHat :=
    Filter.mem_of_superset ((isOpen_Ioo (a := tHat / 2) (b := min (3 / 2 * tHat) T)).mem_nhds
        ⟨by linarith [ht.1], lt_min (by linarith [ht.1]) ht.2⟩)
      fun s hs ↦ hφ_ge (s, xHat) (by
        rw [mem_parabolicTestNbhd_iff]
        exact ⟨hs, by simpa [dist_self] using hr⟩)
  have hball : ∀ x ∈ Metric.ball xHat r, φ tHat xHat ≤ φ tHat x := fun x hx ↦
    hφ_ge (tHat, x) (by
      rw [mem_parabolicTestNbhd_iff]
      exact ⟨⟨by linarith [ht.1], lt_min (by linarith [ht.1]) ht.2⟩, Metric.mem_ball.mp hx⟩)
  have hmin_x : IsLocalMin (φ tHat) xHat :=
    Filter.mem_of_superset (Metric.ball_mem_nhds xHat hr) hball
  have hgx : gradient (φ tHat) xHat = 0 := by rw [gradient, hmin_x.fderiv_eq_zero, map_zero]
  have hφ_cont : Continuous (φ tHat) := by
    have hcomp : Continuous (fun x : E ↦ Function.uncurry φ (tHat, x)) :=
      hφ.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ by
        rw [mem_parabolicCylinder_iff]
        exact ht
    simpa [Function.uncurry] using hcomp
  have hcb := le_on_closedBall_of_le_on_ball hr hφ_cont hball
  refine ⟨hmin_t.deriv_eq_zero, hgx, ?_⟩
  rw [hgx, levyOperatorSmall_def]
  refine setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun z hz ↦ ?_
  simp only [levyIntegrand_apply, inner_zero_left, ite_self, sub_zero]
  linarith [hcb z hz]

private theorem parabolic_const_test_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {T tHat r c : ℝ} {xHat : E} {φ : ℝ → E → ℝ}
    (ht : tHat ∈ Set.Ioo 0 T) (hr : 0 < r)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (parabolicCylinder T E))
    (hmin : ∀ p ∈ parabolicTestNbhd T tHat r xHat, c - φ tHat xHat ≤ c - φ p.1 p.2) :
    deriv (fun s ↦ φ s xHat) tHat = 0 ∧
      gradient (φ tHat) xHat = 0 ∧
      levyOperatorSmall ν r xHat (φ tHat) (gradient (φ tHat) xHat) ≤ 0 := by
  have hφ_le : ∀ p ∈ parabolicTestNbhd T tHat r xHat, φ p.1 p.2 ≤ φ tHat xHat :=
    fun p hp ↦ by linarith [hmin p hp]
  have hmax_t : IsLocalMax (fun s ↦ φ s xHat) tHat :=
    Filter.mem_of_superset ((isOpen_Ioo (a := tHat / 2) (b := min (3 / 2 * tHat) T)).mem_nhds
        ⟨by linarith [ht.1], lt_min (by linarith [ht.1]) ht.2⟩)
      fun s hs ↦ hφ_le (s, xHat) (by
        rw [mem_parabolicTestNbhd_iff]
        exact ⟨hs, by simpa [dist_self] using hr⟩)
  have hball : ∀ x ∈ Metric.ball xHat r, φ tHat x ≤ φ tHat xHat := fun x hx ↦
    hφ_le (tHat, x) (by
      rw [mem_parabolicTestNbhd_iff]
      exact ⟨⟨by linarith [ht.1], lt_min (by linarith [ht.1]) ht.2⟩, Metric.mem_ball.mp hx⟩)
  have hmax_x : IsLocalMax (φ tHat) xHat :=
    Filter.mem_of_superset (Metric.ball_mem_nhds xHat hr) hball
  have hgx : gradient (φ tHat) xHat = 0 := by rw [gradient, hmax_x.fderiv_eq_zero, map_zero]
  have hφ_cont : Continuous (φ tHat) := by
    have hcomp : Continuous (fun x : E ↦ Function.uncurry φ (tHat, x)) :=
      hφ.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ by
        rw [mem_parabolicCylinder_iff]
        exact ht
    simpa [Function.uncurry] using hcomp
  have hcb := ge_on_closedBall_of_ge_on_ball hr hφ_cont hball
  refine ⟨hmax_t.deriv_eq_zero, hgx, ?_⟩
  rw [hgx, levyOperatorSmall_def]
  refine setIntegral_nonpos Metric.isClosed_closedBall.measurableSet fun z hz ↦ ?_
  simp only [levyIntegrand_apply, inner_zero_left, ite_self, sub_zero]
  linarith [hcb z hz]

/-- Every constant function `c` is a viscosity solution of the forward nonlinear parabolic
nonlocal HJB equation whenever `H x 0 = f t x` on `(0, T) × E`. -/
theorem isNonlocalParabolicHJBSolution_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T c : ℝ)
    (hf : ∀ t ∈ Set.Ioo 0 T, ∀ x, H x 0 = f t x) :
    IsNonlocalParabolicHJBSolution ν b H f T (fun _ _ ↦ c) := by
  refine ⟨⟨upperSemicontinuousOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ?_⟩,
    ⟨lowerSemicontinuousOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ?_⟩⟩
  · intro tHat ht xHat r hr _ φ hφ hmax
    obtain ⟨hdt, hgx, hsmall⟩ := parabolic_const_test_min (ν := ν) ht hr hφ hmax
    rw [hgx] at hsmall
    rw [hdt, hgx, levyOperatorLarge_const, inner_zero_right, hf tHat ht xHat]
    linarith
  · intro tHat ht xHat r hr _ φ hφ hmin
    obtain ⟨hdt, hgx, hsmall⟩ := parabolic_const_test_max (ν := ν) ht hr hφ hmin
    rw [hgx] at hsmall
    rw [hdt, hgx, levyOperatorLarge_const, inner_zero_right, hf tHat ht xHat]
    linarith

/-- Every constant function `c` is a viscosity solution of the backward nonlinear parabolic
nonlocal HJB equation whenever `H x 0 = f t x` on `(0, T) × E`. -/
theorem isNonlocalBackwardParabolicHJBSolution_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) (b : E → E) (H : E → E → ℝ) (f : ℝ → E → ℝ) (T c : ℝ)
    (hf : ∀ t ∈ Set.Ioo 0 T, ∀ x, H x 0 = f t x) :
    IsNonlocalBackwardParabolicHJBSolution ν b H f T (fun _ _ ↦ c) := by
  refine ⟨⟨upperSemicontinuousOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ?_⟩,
    ⟨lowerSemicontinuousOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ?_⟩⟩
  · intro tHat ht xHat r hr _ φ hφ hmax
    obtain ⟨hdt, hgx, hsmall⟩ := parabolic_const_test_min (ν := ν) ht hr hφ hmax
    rw [hgx] at hsmall
    rw [hdt, hgx, levyOperatorLarge_const, inner_zero_right, hf tHat ht xHat]
    linarith
  · intro tHat ht xHat r hr _ φ hφ hmin
    obtain ⟨hdt, hgx, hsmall⟩ := parabolic_const_test_max (ν := ν) ht hr hφ hmin
    rw [hgx] at hsmall
    rw [hdt, hgx, levyOperatorLarge_const, inner_zero_right, hf tHat ht xHat]
    linarith

/-- Every constant function `c` is a viscosity solution of the homogeneous backward linear
parabolic nonlocal equation (`f = 0`). -/
theorem isNonlocalBackwardLinearSolution_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) (B : ℝ → E → E) (T c : ℝ) :
    IsNonlocalBackwardLinearSolution ν B (fun _ _ ↦ 0) T (fun _ _ ↦ c) := by
  refine ⟨⟨upperSemicontinuousOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ?_⟩,
    ⟨lowerSemicontinuousOn_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ?_⟩⟩
  · intro tHat ht xHat r hr _ φ hφ hmax
    obtain ⟨hdt, hgx, hsmall⟩ := parabolic_const_test_min (ν := ν) ht hr hφ hmax
    rw [hgx] at hsmall
    rw [hdt, hgx, levyOperatorLarge_const, inner_zero_right]
    linarith
  · intro tHat ht xHat r hr _ φ hφ hmin
    obtain ⟨hdt, hgx, hsmall⟩ := parabolic_const_test_max (ν := ν) ht hr hφ hmin
    rw [hgx] at hsmall
    rw [hdt, hgx, levyOperatorLarge_const, inner_zero_right]
    linarith

/-- Negative sharpness witness: if `H x₀ 0 ≠ f t₀ x₀` for some `(t₀, x₀) ∈ (0, T) × E`, then
no constant function is a viscosity solution of the forward parabolic nonlocal HJB equation. -/
theorem not_isNonlocalParabolicHJBSolution_const_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {ν : Measure E} {b : E → E} {H : E → E → ℝ} {f : ℝ → E → ℝ} {T : ℝ}
    (c : ℝ) {t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Set.Ioo 0 T) (hne : H x₀ 0 ≠ f t₀ x₀) :
    ¬ IsNonlocalParabolicHJBSolution ν b H f T (fun _ _ ↦ c) := by
  rintro ⟨⟨_, _, hsub⟩, ⟨_, _, hsup⟩⟩
  have hdt : deriv (fun _ : ℝ ↦ c) t₀ = 0 := deriv_const t₀ c
  have hgrad : gradient (fun _ : E ↦ c) x₀ = 0 := by simp
  have h1 := hsub t₀ ht₀ x₀ 1 zero_lt_one le_rfl (fun _ _ ↦ c) contDiffOn_const
    (fun _ _ ↦ le_rfl)
  have h2 := hsup t₀ ht₀ x₀ 1 zero_lt_one le_rfl (fun _ _ ↦ c) contDiffOn_const
    (fun _ _ ↦ le_rfl)
  rw [hdt, hgrad, levyOperatorSmall_const, levyOperatorLarge_const, inner_zero_right] at h1 h2
  exact hne (by linarith)

end NonlocalPDE
