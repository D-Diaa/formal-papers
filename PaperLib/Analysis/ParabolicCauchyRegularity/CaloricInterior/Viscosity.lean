/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Viscosity Solutions of the Heat Equation

Definitions and foundational properties for space-time viscosity subsolutions, supersolutions, and
solutions of the heat equation $\partial_t u - \Delta u = 0$ on subsets of
$\mathbb{R}^n \times \mathbb{R}$.

## Main declarations

* `TauCeti.PDE.TouchesSpaceTimeFromAbove` and `TauCeti.PDE.TouchesSpaceTimeFromBelow`:
  local space-time contact predicates on `Ω ×ˢ I`, with `_def`, `_iff`, and negation duality.
* `TauCeti.PDE.IsHeatViscositySubsolutionOn`, `TauCeti.PDE.IsHeatViscositySupersolutionOn`,
  and `TauCeti.PDE.IsHeatViscositySolutionOn`: viscosity subsolutions, supersolutions, and
  solutions of $\partial_t u - \Delta u = 0$ tested against functions differentiable in time at
  `t₀` and $C^2$ in space at `x₀` (along the contact slices).
* `TauCeti.PDE.IsHeatViscositySubsolutionOn.of_smooth` and
  `TauCeti.PDE.IsHeatViscositySolutionOn.of_classical`: smooth/classical bridges, monotonicity on
  open subdomains, negation duality, and congruence.
* Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`:
  $u(x, t) = \|x\|^2 + 4 t$ is a heat viscosity solution while $u(x, t) = \|x\|^2$ is not.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff

namespace TauCeti.PDE

/-! ### Section 1: Space-Time Touching Predicates -/

section Touching

variable {n : ℕ}

/-- A space-time test function `φ` touches `u` from above at `(x₀, t₀)` on `Ω ×ˢ I` if
`(x₀, t₀) ∈ Ω ×ˢ I`, `u x₀ t₀ = φ x₀ t₀`, and `u x t ≤ φ x t` on a neighborhood of `(x₀, t₀)`
within `Ω ×ˢ I`. -/
def TouchesSpaceTimeFromAbove (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  x₀ ∈ Ω ∧ t₀ ∈ I ∧ u x₀ t₀ = φ x₀ t₀ ∧
    ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω ×ˢ I] (x₀, t₀), u z.1 z.2 ≤ φ z.1 z.2

/-- A space-time test function `φ` touches `u` from below at `(x₀, t₀)` on `Ω ×ˢ I` if
`(x₀, t₀) ∈ Ω ×ˢ I`, `u x₀ t₀ = φ x₀ t₀`, and `φ x t ≤ u x t` on a neighborhood of `(x₀, t₀)`
within `Ω ×ˢ I`. -/
def TouchesSpaceTimeFromBelow (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  x₀ ∈ Ω ∧ t₀ ∈ I ∧ u x₀ t₀ = φ x₀ t₀ ∧
    ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω ×ˢ I] (x₀, t₀), φ z.1 z.2 ≤ u z.1 z.2

/-- Definitional unfolding of `TouchesSpaceTimeFromAbove`. -/
theorem touchesSpaceTimeFromAbove_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ =
      (x₀ ∈ Ω ∧ t₀ ∈ I ∧ u x₀ t₀ = φ x₀ t₀ ∧
        ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω ×ˢ I] (x₀, t₀), u z.1 z.2 ≤ φ z.1 z.2) := by
  rw [TouchesSpaceTimeFromAbove]

/-- Definitional unfolding of `TouchesSpaceTimeFromBelow`. -/
theorem touchesSpaceTimeFromBelow_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    TouchesSpaceTimeFromBelow Ω I u φ x₀ t₀ =
      (x₀ ∈ Ω ∧ t₀ ∈ I ∧ u x₀ t₀ = φ x₀ t₀ ∧
        ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω ×ˢ I] (x₀, t₀), φ z.1 z.2 ≤ u z.1 z.2) := by
  rw [TouchesSpaceTimeFromBelow]

@[simp, grind =]
theorem touchesSpaceTimeFromAbove_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ ↔
      x₀ ∈ Ω ∧ t₀ ∈ I ∧ u x₀ t₀ = φ x₀ t₀ ∧
        ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω ×ˢ I] (x₀, t₀), u z.1 z.2 ≤ φ z.1 z.2 := by
  rw [touchesSpaceTimeFromAbove_def]

@[simp, grind =]
theorem touchesSpaceTimeFromBelow_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    TouchesSpaceTimeFromBelow Ω I u φ x₀ t₀ ↔
      x₀ ∈ Ω ∧ t₀ ∈ I ∧ u x₀ t₀ = φ x₀ t₀ ∧
        ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω ×ˢ I] (x₀, t₀), φ z.1 z.2 ≤ u z.1 z.2 := by
  rw [touchesSpaceTimeFromBelow_def]

/-- Negation duality between touching from below and touching from above in space-time. -/
theorem touchesSpaceTimeFromBelow_iff_neg {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    TouchesSpaceTimeFromBelow Ω I u φ x₀ t₀ ↔
      TouchesSpaceTimeFromAbove Ω I (fun x t ↦ -u x t) (fun x t ↦ -φ x t) x₀ t₀ := by
  simp only [touchesSpaceTimeFromBelow_iff, touchesSpaceTimeFromAbove_iff, neg_inj, neg_le_neg_iff]

/-- Negation duality in the reverse direction. -/
theorem touchesSpaceTimeFromAbove_iff_neg {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ ↔
      TouchesSpaceTimeFromBelow Ω I (fun x t ↦ -u x t) (fun x t ↦ -φ x t) x₀ t₀ := by
  simp only [touchesSpaceTimeFromAbove_iff, touchesSpaceTimeFromBelow_iff, neg_inj, neg_le_neg_iff]

/-- Restriction of space-time touching from above to a smaller domain. -/
theorem TouchesSpaceTimeFromAbove.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {I I' : Set ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (h : TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀) (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I)
    (hx₀ : x₀ ∈ Ω') (ht₀ : t₀ ∈ I') :
    TouchesSpaceTimeFromAbove Ω' I' u φ x₀ t₀ := by
  rw [touchesSpaceTimeFromAbove_iff] at h ⊢
  exact ⟨hx₀, ht₀, h.2.2.1,
    h.2.2.2.filter_mono (nhdsWithin_mono _ (Set.prod_mono hΩ hI))⟩

end Touching

/-! ### Section 2: Heat Viscosity Subsolutions, Supersolutions, and Solutions -/

section HeatViscosity

variable {n : ℕ}

/-- A function `u : ℝⁿ → ℝ → ℝ` is a **heat viscosity subsolution** on `Ω ×ˢ I`
($\partial_t u - \Delta u \le 0$ in the viscosity sense) if whenever a test function `φ` with
`DifferentiableAt ℝ (φ x₀) t₀` and `ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀` touches `u` from above
at `(x₀, t₀) ∈ Ω ×ˢ I`, we have `deriv (φ x₀) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0`. -/
def IsHeatViscositySubsolutionOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
    DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ →
    ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ →
    TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
    deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0

/-- A function `u : ℝⁿ → ℝ → ℝ` is a **heat viscosity supersolution** on `Ω ×ˢ I`
($\partial_t u - \Delta u \ge 0$ in the viscosity sense) if whenever a test function `φ` with
`DifferentiableAt ℝ (φ x₀) t₀` and `ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀` touches `u` from below
at `(x₀, t₀) ∈ Ω ×ˢ I`, we have `0 ≤ deriv (φ x₀) t₀ - Δ (fun x ↦ φ x t₀) x₀`. -/
def IsHeatViscositySupersolutionOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
    DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ →
    ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ →
    TouchesSpaceTimeFromBelow Ω I u φ x₀ t₀ →
    0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀

/-- A function `u : ℝⁿ → ℝ → ℝ` is a **heat viscosity solution** on `Ω ×ˢ I` if it is both a heat
viscosity subsolution and a heat viscosity supersolution on `Ω ×ˢ I`. -/
def IsHeatViscositySolutionOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsHeatViscositySubsolutionOn Ω I u ∧ IsHeatViscositySupersolutionOn Ω I u

/-- Definitional unfolding of `IsHeatViscositySubsolutionOn`. -/
theorem isHeatViscositySubsolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsHeatViscositySubsolutionOn Ω I u =
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ →
        ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ →
        TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
        deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0) := by
  rw [IsHeatViscositySubsolutionOn]

/-- Definitional unfolding of `IsHeatViscositySupersolutionOn`. -/
theorem isHeatViscositySupersolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsHeatViscositySupersolutionOn Ω I u =
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ →
        ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ →
        TouchesSpaceTimeFromBelow Ω I u φ x₀ t₀ →
        0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀) := by
  rw [IsHeatViscositySupersolutionOn]

/-- Definitional unfolding of `IsHeatViscositySolutionOn`. -/
theorem isHeatViscositySolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsHeatViscositySolutionOn Ω I u =
      (IsHeatViscositySubsolutionOn Ω I u ∧ IsHeatViscositySupersolutionOn Ω I u) := by
  rw [IsHeatViscositySolutionOn]

@[simp, grind =]
theorem isHeatViscositySubsolutionOn_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsHeatViscositySubsolutionOn Ω I u ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ →
        ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ →
        TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
        deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0 := by
  rw [isHeatViscositySubsolutionOn_def]

@[simp, grind =]
theorem isHeatViscositySupersolutionOn_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsHeatViscositySupersolutionOn Ω I u ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ →
        ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ →
        TouchesSpaceTimeFromBelow Ω I u φ x₀ t₀ →
        0 ≤ deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ := by
  rw [isHeatViscositySupersolutionOn_def]

@[simp, grind =]
theorem isHeatViscositySolutionOn_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsHeatViscositySolutionOn Ω I u ↔
      IsHeatViscositySubsolutionOn Ω I u ∧ IsHeatViscositySupersolutionOn Ω I u := by
  rw [isHeatViscositySolutionOn_def]

/-- Exact negation duality: `u` is a heat viscosity supersolution on `Ω ×ˢ I` if and only if `-u`
is a heat viscosity subsolution on `Ω ×ˢ I`. -/
theorem isHeatViscositySupersolutionOn_iff_neg {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsHeatViscositySupersolutionOn Ω I u ↔
      IsHeatViscositySubsolutionOn Ω I (fun x t ↦ -u x t) := by
  rw [isHeatViscositySupersolutionOn_iff, isHeatViscositySubsolutionOn_iff]
  constructor
  · intro h x₀ t₀ φ hφt hφx ht
    have ht' : TouchesSpaceTimeFromBelow Ω I u (fun x t ↦ -φ x t) x₀ t₀ := by
      rw [touchesSpaceTimeFromBelow_iff_neg]
      simpa only [neg_neg] using ht
    have hneg := h x₀ t₀ (fun x t ↦ -φ x t) hφt.neg hφx.neg ht'
    have hd : deriv (fun t ↦ -φ x₀ t) t₀ = -deriv (fun t ↦ φ x₀ t) t₀ := deriv.neg
    have hΔ : Δ (fun x ↦ -φ x t₀) x₀ = -Δ (fun x ↦ φ x t₀) x₀ :=
      congrFun (laplacian_neg (f := fun x ↦ φ x t₀)) x₀
    linarith
  · intro h x₀ t₀ φ hφt hφx ht
    have hneg := h x₀ t₀ (fun x t ↦ -φ x t) hφt.neg hφx.neg
      (touchesSpaceTimeFromBelow_iff_neg.mp ht)
    have hd : deriv (fun t ↦ -φ x₀ t) t₀ = -deriv (fun t ↦ φ x₀ t) t₀ := deriv.neg
    have hΔ : Δ (fun x ↦ -φ x t₀) x₀ = -Δ (fun x ↦ φ x t₀) x₀ :=
      congrFun (laplacian_neg (f := fun x ↦ φ x t₀)) x₀
    linarith

/-- Negation duality in the other direction. -/
theorem isHeatViscositySubsolutionOn_iff_neg {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsHeatViscositySubsolutionOn Ω I u ↔
      IsHeatViscositySupersolutionOn Ω I (fun x t ↦ -u x t) := by
  rw [isHeatViscositySupersolutionOn_iff_neg]
  simp only [neg_neg]

/-- Heat viscosity solutions are closed under negation. -/
theorem IsHeatViscositySolutionOn.neg {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySolutionOn Ω I u) :
    IsHeatViscositySolutionOn Ω I (fun x t ↦ -u x t) :=
  ⟨isHeatViscositySupersolutionOn_iff_neg.mp h.2,
    isHeatViscositySubsolutionOn_iff_neg.mp h.1⟩

/-- Testing a heat viscosity subsolution against a globally smooth space-time function. -/
theorem IsHeatViscositySubsolutionOn.le_of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySubsolutionOn Ω I u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (Function.uncurry φ))
    (ht : TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀) :
    deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0 := by
  have hφt : DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t₀
  have hφx : ContDiffAt ℝ 2 (fun x ↦ φ x t₀) x₀ :=
    ((hφ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffAt
  exact (isHeatViscositySubsolutionOn_iff.mp h) x₀ t₀ φ hφt hφx ht

/-- Monotonicity of heat viscosity subsolutions with respect to open subdomains. -/
theorem IsHeatViscositySubsolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySubsolutionOn Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I') (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsHeatViscositySubsolutionOn Ω' I' u := by
  rw [isHeatViscositySubsolutionOn_iff] at h ⊢
  intro x₀ t₀ φ hφt hφx ht
  rw [touchesSpaceTimeFromAbove_iff] at ht
  refine h x₀ t₀ φ hφt hφx (touchesSpaceTimeFromAbove_iff.mpr ⟨hΩ ht.1, hI ht.2.1, ht.2.2.1, ?_⟩)
  have hmem : Ω' ×ˢ I' ∈ 𝓝 (x₀, t₀) := (hΩ'.prod hI').mem_nhds ⟨ht.1, ht.2.1⟩
  have hle := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr hmem] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Monotonicity of heat viscosity supersolutions with respect to open subdomains. -/
theorem IsHeatViscositySupersolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySupersolutionOn Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I') (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsHeatViscositySupersolutionOn Ω' I' u :=
  isHeatViscositySupersolutionOn_iff_neg.mpr
    ((isHeatViscositySupersolutionOn_iff_neg.mp h).mono hΩ' hI' hΩ hI)

/-- Monotonicity of heat viscosity solutions with respect to open subdomains. -/
theorem IsHeatViscositySolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySolutionOn Ω I u)
    (hΩ' : IsOpen Ω') (hI' : IsOpen I') (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) :
    IsHeatViscositySolutionOn Ω' I' u :=
  ⟨h.1.mono hΩ' hI' hΩ hI, h.2.mono hΩ' hI' hΩ hI⟩

/-- Congruence of heat viscosity subsolutions for functions agreeing on `Ω ×ˢ I`. -/
theorem IsHeatViscositySubsolutionOn.congr {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySubsolutionOn Ω I u)
    (huv : ∀ x ∈ Ω, ∀ t ∈ I, u x t = v x t) :
    IsHeatViscositySubsolutionOn Ω I v := by
  rw [isHeatViscositySubsolutionOn_iff] at h ⊢
  intro x₀ t₀ φ hφt hφx ht
  rw [touchesSpaceTimeFromAbove_iff] at ht
  refine h x₀ t₀ φ hφt hφx (touchesSpaceTimeFromAbove_iff.mpr
    ⟨ht.1, ht.2.1, (huv x₀ ht.1 t₀ ht.2.1).trans ht.2.2.1, ?_⟩)
  filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with z hz hzmem
  rw [huv z.1 hzmem.1 z.2 hzmem.2]
  exact hz

/-- Congruence of heat viscosity solutions for functions agreeing on `Ω ×ˢ I`. -/
theorem IsHeatViscositySolutionOn.congr {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (h : IsHeatViscositySolutionOn Ω I u)
    (huv : ∀ x ∈ Ω, ∀ t ∈ I, u x t = v x t) :
    IsHeatViscositySolutionOn Ω I v :=
  ⟨h.1.congr huv, isHeatViscositySupersolutionOn_iff_neg.mpr
    ((isHeatViscositySupersolutionOn_iff_neg.mp h.2).congr fun x hx t ht ↦ by
      rw [huv x hx t ht])⟩

/-- Classical $C^{2,1}$ heat subsolutions on open `Ω ×ˢ I` are heat viscosity subsolutions. -/
theorem isHeatViscositySubsolutionOn_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hut : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hux : ∀ x ∈ Ω, ∀ t ∈ I, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ u x s) t - Δ (fun y ↦ u y t) x ≤ 0) :
    IsHeatViscositySubsolutionOn Ω I u := by
  rw [isHeatViscositySubsolutionOn_iff]
  intro x₀ t₀ φ hφt hφx ht
  rw [touchesSpaceTimeFromAbove_iff] at ht
  rcases ht with ⟨hx₀, ht₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr ((hΩ.prod hI).mem_nhds ⟨hx₀, ht₀⟩)] at hle
  -- Time slice: `t ↦ u x₀ t - φ x₀ t` has a local maximum at `t₀`, so its derivative vanishes.
  have hmax_t : IsLocalMax (fun t ↦ u x₀ t - φ x₀ t) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, u x₀ t ≤ φ x₀ t :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht
    linarith
  have hd_eq : deriv (fun t ↦ u x₀ t) t₀ = deriv (fun t ↦ φ x₀ t) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u x₀ t - φ x₀ t) t₀ =
        deriv (fun t ↦ u x₀ t) t₀ - deriv (fun t ↦ φ x₀ t) t₀ :=
      ((hut x₀ hx₀ t₀ ht₀).hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  -- Space slice: `x ↦ u x t₀ - φ x t₀` has a local maximum at `x₀`, so its Laplacian is `≤ 0`.
  have hmax_x : IsLocalMax (fun x ↦ u x t₀ - φ x t₀) x₀ := by
    have hslice : ∀ᶠ x in 𝓝 x₀, u x t₀ ≤ φ x t₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx
    linarith
  have hΔ_le : Δ (fun x ↦ u x t₀ - φ x t₀) x₀ ≤ 0 :=
    TauCeti.laplacian_nonpos_of_isLocalMax ((hux x₀ hx₀ t₀ ht₀).sub hφx) hmax_x
  have hΔ_sub : Δ (fun x ↦ u x t₀ - φ x t₀) x₀ =
      Δ (fun x ↦ u x t₀) x₀ - Δ (fun x ↦ φ x t₀) x₀ := by
    have hu_diff : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ u x t₀)) x₀ :=
      ((hux x₀ hx₀ t₀ ht₀).fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hφ_diff : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ φ x t₀)) x₀ :=
      (hφx.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hu_d1 : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun x ↦ u x t₀) y :=
      ((hux x₀ hx₀ t₀ ht₀).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hφ_d1 : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun x ↦ φ x t₀) y :=
      (hφx.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hfderiv_eq : fderiv ℝ (fun x ↦ u x t₀ - φ x t₀) =ᶠ[𝓝 x₀]
        fun y ↦ fderiv ℝ (fun x ↦ u x t₀) y - fderiv ℝ (fun x ↦ φ x t₀) y := by
      filter_upwards [hu_d1, hφ_d1] with y hyu hyφ
      exact fderiv_sub hyu hyφ
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      hfderiv_eq.fderiv_eq, fderiv_fun_sub hu_diff hφ_diff, map_sub]
  linarith [hpde x₀ hx₀ t₀ ht₀]

/-- Classical $C^{2,1}$ caloric functions on open `Ω ×ˢ I` are heat viscosity solutions. -/
theorem isHeatViscositySolutionOn_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hut : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hux : ∀ x ∈ Ω, ∀ t ∈ I, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ u x s) t = Δ (fun y ↦ u y t) x) :
    IsHeatViscositySolutionOn Ω I u := by
  refine ⟨isHeatViscositySubsolutionOn_of_classical hΩ hI hut hux fun x hx t ht ↦ by
    linarith [hpde x hx t ht], isHeatViscositySupersolutionOn_iff_neg.mpr ?_⟩
  refine isHeatViscositySubsolutionOn_of_classical hΩ hI
    (fun x hx t ht ↦ (hut x hx t ht).neg) (fun x hx t ht ↦ (hux x hx t ht).neg)
    fun x hx t ht ↦ ?_
  have hd : deriv (fun s ↦ -u x s) t = -deriv (fun s ↦ u x s) t := deriv.neg
  have hΔ : Δ (fun y ↦ -u y t) x = -Δ (fun y ↦ u y t) x :=
    congrFun (laplacian_neg (f := fun y ↦ u y t)) x
  linarith [hpde x hx t ht]

/-! ### Section 3: Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Domain-authentic positive witness: $u(x, t) = \|x\|^2 + 4 t$ is a heat viscosity solution on
`univ ×ˢ univ` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_heatViscositySolutionOn_fin2 :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      IsHeatViscositySolutionOn Set.univ Set.univ u ∧ u ≠ 0 := by
  refine ⟨fun x t ↦ ‖x‖ ^ 2 + 4 * t, ?_, ?_⟩
  · refine isHeatViscositySolutionOn_of_classical isOpen_univ isOpen_univ
      (fun x _ t _ ↦ by fun_prop)
      (fun x _ t _ ↦ ((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt)
      fun x _ t _ ↦ ?_
    have hd : deriv (fun s : ℝ ↦ ‖x‖ ^ 2 + 4 * s) t = 4 := by
      have h : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + 4 * s) (0 + 4 * 1) t :=
        (hasDerivAt_const t (‖x‖ ^ 2)).add ((hasDerivAt_id t).const_mul 4)
      have h' := h.deriv
      linarith
    have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 + 4 * t : ℝ)) x = 4 := by
      have h1 : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 : ℝ)) x = 4 := by
        rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
        norm_num
      have h2 : Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (4 * t : ℝ)) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        simp
      have hdiff1 :
          DifferentiableAt ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 : ℝ))) x :=
        ((contDiff_norm_sq (n := (2 : ℕ)) ℝ (E := EuclideanSpace ℝ (Fin 2))).fderiv_right (m := 1)
          (by norm_num)).differentiable one_ne_zero x
      have hdiff2 :
          DifferentiableAt ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (4 * t : ℝ))) x := by
        simp
      have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 + 4 * t : ℝ)) =
          fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 : ℝ)) y +
            fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (4 * t : ℝ)) y := funext fun y ↦
        fderiv_add ((contDiff_norm_sq (n := (2 : ℕ)) ℝ).differentiable (by simp) y)
          (differentiableAt_const _)
      rw [TauCeti.laplacian_eq_traceL, hfderiv, fderiv_fun_add hdiff1 hdiff2, map_add,
        ← TauCeti.laplacian_eq_traceL, ← TauCeti.laplacian_eq_traceL, h1, h2, add_zero]
    rw [hd, hΔ]
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    norm_num at h1

/-- Domain-authentic negative witness: $u(x, t) = \|x\|^2$ is not a heat viscosity supersolution
(hence not a heat viscosity solution) on `univ ×ˢ univ` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_heatViscositySolutionOn_fin2 :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      ¬ IsHeatViscositySolutionOn Set.univ Set.univ u := by
  refine ⟨fun x _ ↦ ‖x‖ ^ 2, fun h ↦ ?_⟩
  have hsup := (isHeatViscositySupersolutionOn_iff.mp h.2) 0 0 (fun x _ ↦ ‖x‖ ^ 2)
    (differentiableAt_const _) (contDiff_norm_sq ℝ).contDiffAt
    (touchesSpaceTimeFromBelow_iff.mpr ⟨trivial, trivial, rfl, .of_forall fun _ ↦ le_rfl⟩)
  have hd : deriv (fun _ : ℝ ↦ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) 0 = 0 := deriv_const _ _
  have hΔ : Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 = 4 := by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  linarith

end HeatViscosity

end TauCeti.PDE
