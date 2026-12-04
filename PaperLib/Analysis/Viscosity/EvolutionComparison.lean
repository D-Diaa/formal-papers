/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Backward Evolutionary Hamilton–Jacobi Viscosity Comparison

Foundational theory of viscosity subsolutions, supersolutions, and solutions for backward
evolutionary first-order Hamilton–Jacobi equations
$\partial_t u + H(t, x, \nabla_x u) = 0$ on space-time domains
$I \times \Omega \subseteq \mathbb{R} \times E$, together with coordinate-change invariance and
bounded-domain viscosity comparison principles:

1. Viscosity subsolutions, supersolutions, and solutions (`IsBackwardEvolutiveHJSubsolutionOn`,
   `IsBackwardEvolutiveHJSupersolutionOn`, `IsBackwardEvolutiveHJSolutionOn`) with `_def`,
   `@[simp, grind =]` `_iff`, negation duality, open-subdomain monotonicity, and congruence.
2. Classical $C^1$ characterization on open space-time domains
   (`isBackwardEvolutiveHJSolutionOn_iff_classical`,
   `isBackwardEvolutiveHJSolutionOn_time_independent_iff_classical`).
3. Coordinate-change and $C^1$-diffeomorphism pullback invariance
   (`gradient_comp_eq_adjoint_fderiv`, `isBackwardEvolutiveHJSolutionOn_comp_classical`,
   `isBackwardEvolutiveHJSolutionOn_comp_of_diffeo`,
   `isBackwardEvolutiveHJSolutionOn_comp_of_diffeo_of_hamEq`).
4. Parabolic boundary (`parabolicBoundary`) and bounded-domain viscosity comparison principles
   via variable doubling when the subsolution Hamiltonian
   (`backwardEvolutiveHJ_comparison_stateIndep_left`) or supersolution Hamiltonian
   (`backwardEvolutiveHJ_comparison_stateIndep_right`) is state-independent and continuous.
5. Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Viscosity.IsBackwardEvolutiveHJSubsolutionOn`,
  `Viscosity.IsBackwardEvolutiveHJSupersolutionOn`,
  `Viscosity.IsBackwardEvolutiveHJSolutionOn`.
* `Viscosity.isBackwardEvolutiveHJSolutionOn_iff_classical`,
  `Viscosity.isBackwardEvolutiveHJSolutionOn_time_independent_iff_classical`.
* `Viscosity.gradient_comp_eq_adjoint_fderiv`,
  `Viscosity.isBackwardEvolutiveHJSolutionOn_comp_classical`,
  `Viscosity.isBackwardEvolutiveHJSolutionOn_comp_of_diffeo`,
  `Viscosity.isBackwardEvolutiveHJSolutionOn_comp_of_diffeo_of_hamEq`.
* `Viscosity.parabolicBoundary`,
  `Viscosity.backwardEvolutiveHJ_comparison_stateIndep_left`,
  `Viscosity.backwardEvolutiveHJ_comparison_stateIndep_right`.
* `Viscosity.isBackwardEvolutiveHJSolutionOn_timeQuad_fin1`,
  `Viscosity.exists_backwardEvolutiveHJ_comparison_fin1`,
  `Viscosity.not_backwardEvolutiveHJ_comparison_without_boundary_fin1`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Viscosity

/-! ### Section 1: Backward Evolutionary First-Order Hamilton–Jacobi Viscosity Solutions -/

section BackwardEvolutiveHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a viscosity **subsolution** of the backward evolutionary Hamilton–Jacobi
equation $\partial_t u + H(t, x, \nabla_x u) = 0$ on `I ×ˢ Ω` if whenever a $C^1$ test function `φ`
touches `u` from above at `(t₀, x₀)` relative to `I ×ˢ Ω`, we have
`0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)`. -/
def IsBackwardEvolutiveHJSubsolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)

/-- `u : ℝ → E → ℝ` is a viscosity **supersolution** of the backward evolutionary Hamilton–Jacobi
equation $\partial_t u + H(t, x, \nabla_x u) = 0$ on `I ×ˢ Ω` if whenever a $C^1$ test function `φ`
touches `u` from below at `(t₀, x₀)` relative to `I ×ˢ Ω`, we have
`deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0`. -/
def IsBackwardEvolutiveHJSupersolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
    deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a viscosity **solution** of the backward evolutionary Hamilton–Jacobi
equation $\partial_t u + H(t, x, \nabla_x u) = 0$ on `I ×ˢ Ω` if it is both a viscosity
subsolution and a viscosity supersolution on `I ×ˢ Ω`. -/
def IsBackwardEvolutiveHJSolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsBackwardEvolutiveHJSubsolutionOn H I Ω u ∧ IsBackwardEvolutiveHJSupersolutionOn H I Ω u

/-- Definitional unfolding of `IsBackwardEvolutiveHJSubsolutionOn`. -/
theorem isBackwardEvolutiveHJSubsolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardEvolutiveHJSubsolutionOn H I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)) := by
  rw [IsBackwardEvolutiveHJSubsolutionOn]

/-- Definitional unfolding of `IsBackwardEvolutiveHJSupersolutionOn`. -/
theorem isBackwardEvolutiveHJSupersolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardEvolutiveHJSupersolutionOn H I Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rw [IsBackwardEvolutiveHJSupersolutionOn]

/-- Definitional unfolding of `IsBackwardEvolutiveHJSolutionOn`. -/
theorem isBackwardEvolutiveHJSolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) :
    IsBackwardEvolutiveHJSolutionOn H I Ω u =
      (IsBackwardEvolutiveHJSubsolutionOn H I Ω u ∧
        IsBackwardEvolutiveHJSupersolutionOn H I Ω u) := by
  rw [IsBackwardEvolutiveHJSolutionOn]

@[simp, grind =]
theorem isBackwardEvolutiveHJSubsolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardEvolutiveHJSubsolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) := by
  rw [isBackwardEvolutiveHJSubsolutionOn_def]

@[simp, grind =]
theorem isBackwardEvolutiveHJSupersolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardEvolutiveHJSupersolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rw [isBackwardEvolutiveHJSupersolutionOn_def]

@[simp, grind =]
theorem isBackwardEvolutiveHJSolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardEvolutiveHJSolutionOn H I Ω u ↔
      IsBackwardEvolutiveHJSubsolutionOn H I Ω u ∧
        IsBackwardEvolutiveHJSupersolutionOn H I Ω u := by
  rw [isBackwardEvolutiveHJSolutionOn_def]

omit [CompleteSpace E] in
private lemma contDiffAt_uncurry_neg {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -φ t x)) (t₀, x₀) := by
  change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀)
  exact hφ.neg

private lemma deriv_neg_at (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ -g s) t = -deriv g t :=
  deriv.neg

private lemma gradient_neg_at (f : E → ℝ) (x : E) :
    gradient (fun y ↦ -f y) x = -gradient f x :=
  TauCeti.gradient_neg

/-- Negation duality: `u` is a viscosity supersolution of $\partial_t u + H(t, x, \nabla u) = 0$
if and only if `-u` is a viscosity subsolution of $\partial_t v - H(t, x, -\nabla v) = 0$. -/
theorem isBackwardEvolutiveHJSupersolutionOn_iff_neg {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardEvolutiveHJSupersolutionOn H I Ω u ↔
      IsBackwardEvolutiveHJSubsolutionOn (fun t x p ↦ -H t x (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isBackwardEvolutiveHJSupersolutionOn_iff, isBackwardEvolutiveHJSubsolutionOn_iff]
  constructor
  · intro h t₀ x₀ φ hφ ht
    have ht' : TauCeti.PDE.TouchesEvoFromBelowOn I Ω u (fun t x ↦ -φ t x) t₀ x₀ := by
      rw [TauCeti.PDE.touchesEvoFromBelowOn_iff_neg]
      simpa only [neg_neg] using ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg hφ) ht'
    rw [deriv_neg_at, gradient_neg_at] at hneg
    linarith
  · intro h t₀ x₀ φ hφ ht
    have hneg := h t₀ x₀ (fun t x ↦ -φ t x) (contDiffAt_uncurry_neg hφ)
      (TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp ht)
    rw [deriv_neg_at, gradient_neg_at, neg_neg] at hneg
    linarith

/-- Negation duality in the reverse direction. -/
theorem isBackwardEvolutiveHJSubsolutionOn_iff_neg {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsBackwardEvolutiveHJSubsolutionOn H I Ω u ↔
      IsBackwardEvolutiveHJSupersolutionOn (fun t x p ↦ -H t x (-p)) I Ω (fun t x ↦ -u t x) := by
  rw [isBackwardEvolutiveHJSupersolutionOn_iff_neg]
  simp only [neg_neg]

/-- Negation duality for backward evolutionary Hamilton–Jacobi viscosity solutions. -/
theorem IsBackwardEvolutiveHJSolutionOn.neg {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSolutionOn H I Ω u) :
    IsBackwardEvolutiveHJSolutionOn (fun t x p ↦ -H t x (-p)) I Ω (fun t x ↦ -u t x) :=
  ⟨isBackwardEvolutiveHJSupersolutionOn_iff_neg.mp h.2,
    isBackwardEvolutiveHJSubsolutionOn_iff_neg.mp h.1⟩

/-- Open-subdomain monotonicity for `IsBackwardEvolutiveHJSubsolutionOn`. -/
theorem IsBackwardEvolutiveHJSubsolutionOn.mono {H : ℝ → E → E → ℝ} {I I' : Set ℝ}
    {Ω Ω' : Set E} {u : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSubsolutionOn H I Ω u)
    (hIΩ' : IsOpen (I' ×ˢ Ω')) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardEvolutiveHJSubsolutionOn H I' Ω' u := by
  rw [isBackwardEvolutiveHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  refine h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr ⟨hI ht.1, hΩ ht.2.1, ht.2.2.1, ?_⟩)
  have hle := ht.2.2.2
  rw [nhdsWithin_eq_nhds.mpr (hIΩ'.mem_nhds ⟨ht.1, ht.2.1⟩)] at hle
  exact hle.filter_mono nhdsWithin_le_nhds

/-- Open-subdomain monotonicity for `IsBackwardEvolutiveHJSupersolutionOn`. -/
theorem IsBackwardEvolutiveHJSupersolutionOn.mono {H : ℝ → E → E → ℝ} {I I' : Set ℝ}
    {Ω Ω' : Set E} {u : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSupersolutionOn H I Ω u)
    (hIΩ' : IsOpen (I' ×ˢ Ω')) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardEvolutiveHJSupersolutionOn H I' Ω' u :=
  isBackwardEvolutiveHJSupersolutionOn_iff_neg.mpr
    ((isBackwardEvolutiveHJSupersolutionOn_iff_neg.mp h).mono hIΩ' hI hΩ)

/-- Open-subdomain monotonicity for `IsBackwardEvolutiveHJSolutionOn`. -/
theorem IsBackwardEvolutiveHJSolutionOn.mono {H : ℝ → E → E → ℝ} {I I' : Set ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSolutionOn H I Ω u)
    (hIΩ' : IsOpen (I' ×ˢ Ω')) (hI : I' ⊆ I) (hΩ : Ω' ⊆ Ω) :
    IsBackwardEvolutiveHJSolutionOn H I' Ω' u :=
  ⟨h.1.mono hIΩ' hI hΩ, h.2.mono hIΩ' hI hΩ⟩

/-- Congruence of `IsBackwardEvolutiveHJSubsolutionOn` under functions and Hamiltonians agreeing
on `I ×ˢ Ω`. -/
theorem IsBackwardEvolutiveHJSubsolutionOn.congr {H₁ H₂ : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSubsolutionOn H₁ I Ω u₁)
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ p, H₁ t x p = H₂ t x p)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardEvolutiveHJSubsolutionOn H₂ I Ω u₂ := by
  rw [isBackwardEvolutiveHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  have hsub := h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, ?_⟩)
  · rwa [← hH t₀ ht.1 x₀ ht.2.1 (gradient (φ t₀) x₀)]
  · filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
    rw [hu q.1 hmem.1 q.2 hmem.2]
    exact hq

/-- Congruence of `IsBackwardEvolutiveHJSupersolutionOn` under functions and Hamiltonians
agreeing on `I ×ˢ Ω`. -/
theorem IsBackwardEvolutiveHJSupersolutionOn.congr {H₁ H₂ : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSupersolutionOn H₁ I Ω u₁)
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ p, H₁ t x p = H₂ t x p)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardEvolutiveHJSupersolutionOn H₂ I Ω u₂ := by
  rw [isBackwardEvolutiveHJSupersolutionOn_iff_neg] at h ⊢
  exact h.congr (fun t ht x hx p ↦ by rw [hH t ht x hx (-p)])
    (fun t ht x hx ↦ by rw [hu t ht x hx])

/-- Congruence of `IsBackwardEvolutiveHJSolutionOn` under functions and Hamiltonians agreeing on
`I ×ˢ Ω`. -/
theorem IsBackwardEvolutiveHJSolutionOn.congr {H₁ H₂ : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsBackwardEvolutiveHJSolutionOn H₁ I Ω u₁)
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ p, H₁ t x p = H₂ t x p)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsBackwardEvolutiveHJSolutionOn H₂ I Ω u₂ :=
  ⟨h.1.congr hH hu, h.2.congr hH hu⟩

end BackwardEvolutiveHJ

/-! ### Section 2: Autonomous Bridge and Classical $C^1$ Characterization -/

section AutonomousAndClassical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn {I : Set ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ ∧
      gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, _, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀) :=
    hu.differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hline_x : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  have hut : DifferentiableAt ℝ (fun t ↦ u t x₀) t₀ := by
    simpa [Function.comp_def] using hu_diff.comp t₀ hline_t
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    simpa [Function.comp_def] using hφ_diff.comp t₀ hline_t
  have hux : DifferentiableAt ℝ (fun x ↦ u t₀ x) x₀ := by
    simpa [Function.comp_def] using hu_diff.comp x₀ hline_x
  have hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline_x
  have hmax_t : IsLocalMax (fun t ↦ u t x₀ - φ t x₀) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, u t x₀ ≤ φ t x₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht_le
    linarith
  have hd_eq : deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
    have h0 := hmax_t.deriv_eq_zero
    have hsub : deriv (fun t ↦ u t x₀ - φ t x₀) t₀ =
        deriv (fun t ↦ u t x₀) t₀ - deriv (fun t ↦ φ t x₀) t₀ :=
      (hut.hasDerivAt.sub hφt.hasDerivAt).deriv
    linarith
  have hmax_x : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) x₀ := by
    have hslice : ∀ᶠ x in 𝓝 x₀, u t₀ x ≤ φ t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx_le
    linarith
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ u t₀ x) x₀ := by
    have h0 := hmax_x.fderiv_eq_zero
    have hsub : fderiv ℝ (fun x ↦ u t₀ x - φ t₀ x) x₀ =
        fderiv ℝ (fun x ↦ u t₀ x) x₀ - fderiv ℝ (fun x ↦ φ t₀ x) x₀ :=
      fderiv_sub hux hφx
    exact (sub_eq_zero.mp (hsub.symm.trans h0)).symm
  have hg_eq : gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
    simp only [gradient, hf_eq]
  exact ⟨hd_eq, hg_eq⟩

/-- **Classical $C^1$ equivalence for subsolutions**: on an open set `I ×ˢ Ω`, a $C^1$ function
`u` is a backward evolutionary Hamilton–Jacobi viscosity subsolution if and only if
`0 ≤ ∂ₜ u(t₀, x₀) + H(t₀, x₀, ∇ u(t₀, x₀))` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardEvolutiveHJSubsolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardEvolutiveHJSubsolutionOn H I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, 0 ≤ deriv (fun t ↦ u t x₀) t₀ + H t₀ x₀ (gradient (u t₀) x₀) := by
  rw [isBackwardEvolutiveHJSubsolutionOn_iff]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ ?_, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  · exact h t₀ x₀ u (hu.contDiffAt (hIΩ.mem_nhds ⟨ht₀, hx₀⟩))
      (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)
  · have ht_mem := TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht
    have hu_at : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀) :=
      hu.contDiffAt (hIΩ.mem_nhds ⟨ht_mem.1, ht_mem.2.1⟩)
    obtain ⟨hd, hg⟩ := deriv_eq_and_gradient_eq_of_touchesEvoFromAboveOn hIΩ hu_at hφ ht
    rw [hd, hg]
    exact h t₀ ht_mem.1 x₀ ht_mem.2.1

/-- **Classical $C^1$ equivalence for supersolutions**: on an open set `I ×ˢ Ω`, a $C^1$ function
`u` is a backward evolutionary Hamilton–Jacobi viscosity supersolution if and only if
`∂ₜ u(t₀, x₀) + H(t₀, x₀, ∇ u(t₀, x₀)) ≤ 0` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardEvolutiveHJSupersolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardEvolutiveHJSupersolutionOn H I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, deriv (fun t ↦ u t x₀) t₀ + H t₀ x₀ (gradient (u t₀) x₀) ≤ 0 := by
  have hu_neg : ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ -u t x)) (I ×ˢ Ω) := by
    change ContDiffOn ℝ 1 (fun q ↦ -Function.uncurry u q) (I ×ˢ Ω)
    exact hu.neg
  rw [isBackwardEvolutiveHJSupersolutionOn_iff_neg,
    isBackwardEvolutiveHJSubsolutionOn_iff_classical hIΩ hu_neg]
  constructor
  · intro h t₀ ht₀ x₀ hx₀
    have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
    rw [hd, gradient_neg_at, neg_neg] at hres
    linarith
  · intro h t₀ ht₀ x₀ hx₀
    have hres := h t₀ ht₀ x₀ hx₀
    have hd : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
    rw [hd, gradient_neg_at, neg_neg]
    linarith

/-- **Classical $C^1$ equivalence for solutions**: on an open set `I ×ˢ Ω`, a $C^1$ function `u`
is a backward evolutionary Hamilton–Jacobi viscosity solution if and only if
`∂ₜ u(t₀, x₀) + H(t₀, x₀, ∇ u(t₀, x₀)) = 0` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardEvolutiveHJSolutionOn_iff_classical {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardEvolutiveHJSolutionOn H I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, deriv (fun t ↦ u t x₀) t₀ + H t₀ x₀ (gradient (u t₀) x₀) = 0 := by
  rw [isBackwardEvolutiveHJSolutionOn_iff,
    isBackwardEvolutiveHJSubsolutionOn_iff_classical hIΩ hu,
    isBackwardEvolutiveHJSupersolutionOn_iff_classical hIΩ hu]
  exact ⟨fun ⟨h1, h2⟩ t₀ ht₀ x₀ hx₀ ↦ le_antisymm (h2 t₀ ht₀ x₀ hx₀) (h1 t₀ ht₀ x₀ hx₀),
    fun h ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).ge,
      fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).le⟩⟩

/-- For a time-independent Hamiltonian `H₀ : E → E → ℝ`, a $C^1$ function `u` on an open set
`I ×ˢ Ω` is a backward evolutionary Hamilton–Jacobi viscosity solution if and only if
`∂ₜ u(t₀, x₀) + H₀(x₀, ∇ u(t₀, x₀)) = 0` pointwise on `I ×ˢ Ω`. -/
theorem isBackwardEvolutiveHJSolutionOn_time_independent_iff_classical {H₀ : E → E → ℝ}
    {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} (hIΩ : IsOpen (I ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Ω)) :
    IsBackwardEvolutiveHJSolutionOn (fun _ x p ↦ H₀ x p) I Ω u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, deriv (fun t ↦ u t x₀) t₀ + H₀ x₀ (gradient (u t₀) x₀) = 0 :=
  isBackwardEvolutiveHJSolutionOn_iff_classical hIΩ hu

end AutonomousAndClassical

/-! ### Section 3: Coordinate-Change and Diffeomorphism Invariance -/

section DiffeomorphismInvariance

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Chain rule for Riesz gradients**: if `Φ : E → F` is differentiable at `x` and `g : F → ℝ`
is differentiable at `Φ x`, then `∇ (g ∘ Φ) x = (DΦ(x))* (∇ g (Φ x))`. -/
theorem gradient_comp_eq_adjoint_fderiv {Φ : E → F} {g : F → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    gradient (g ∘ Φ) x = ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (gradient g (Φ x)) := by
  apply ext_inner_right ℝ
  intro v
  have hcomp : HasFDerivAt (g ∘ Φ) ((fderiv ℝ g (Φ x)).comp (fderiv ℝ Φ x)) x :=
    hg.hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [gradient, gradient, hcomp.fderiv, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    InnerProductSpace.toDual_symm_apply]

/-- **Classical $C^1$ coordinate-change characterization**: if $u(t, x) = \bar u(t, \Phi(x))$ with
$\Phi$ $C^1$ on open $\Omega$ and $\bar u$ $C^1$ on open $I \times \Phi(\Omega)$, then `u` is a
backward evolutionary Hamilton–Jacobi viscosity solution on `I ×ˢ Ω` if and only if
$\partial_t \bar u(t, \Phi(x)) + H(t, x, (D\Phi(x))^* \nabla_X \bar u(t, \Phi(x))) = 0$ on
`I ×ˢ Ω`. -/
theorem isBackwardEvolutiveHJSolutionOn_comp_classical {H : ℝ → E → E → ℝ} {I : Set ℝ}
    {Ω : Set E} {Φ : E → F} {uBar : ℝ → F → ℝ}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hΦΩ : IsOpen (Φ '' Ω))
    (huBar : ContDiffOn ℝ 1 (Function.uncurry uBar) (I ×ˢ (Φ '' Ω))) :
    IsBackwardEvolutiveHJSolutionOn H I Ω (fun t x ↦ uBar t (Φ x)) ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω,
        deriv (fun t ↦ uBar t (Φ x₀)) t₀ +
          H t₀ x₀
            (ContinuousLinearMap.adjoint (fderiv ℝ Φ x₀) (gradient (uBar t₀) (Φ x₀))) = 0 := by
  let lift : ℝ × E → ℝ × F := fun q ↦ (q.1, Φ q.2)
  have hlift_cd : ContDiffOn ℝ 1 lift (I ×ˢ Ω) :=
    contDiffOn_fst.prodMk (hΦ.comp contDiffOn_snd fun _ hq ↦ hq.2)
  have hlift_maps : MapsTo lift (I ×ˢ Ω) (I ×ˢ (Φ '' Ω)) :=
    fun _ hq ↦ ⟨hq.1, mem_image_of_mem Φ hq.2⟩
  have hu_cd : ContDiffOn ℝ 1 (Function.uncurry (fun t x ↦ uBar t (Φ x))) (I ×ˢ Ω) := by
    change ContDiffOn ℝ 1 (Function.uncurry uBar ∘ lift) (I ×ˢ Ω)
    exact huBar.comp hlift_cd hlift_maps
  rw [isBackwardEvolutiveHJSolutionOn_iff_classical (hI.prod hΩ) hu_cd]
  refine forall₂_congr fun t₀ ht₀ ↦ forall₂_congr fun x₀ hx₀ ↦ ?_
  have huBar_at : ContDiffAt ℝ 1 (Function.uncurry uBar) (t₀, Φ x₀) :=
    huBar.contDiffAt ((hI.prod hΦΩ).mem_nhds ⟨ht₀, mem_image_of_mem Φ hx₀⟩)
  have huBar_diff : DifferentiableAt ℝ (Function.uncurry uBar) (t₀, Φ x₀) :=
    huBar_at.differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ (uBar t₀) (Φ x₀) := by
    have hline : DifferentiableAt ℝ (fun y : F ↦ (t₀, y)) (Φ x₀) :=
      (differentiableAt_const t₀).prodMk differentiableAt_id
    simpa [Function.comp_def] using huBar_diff.comp (Φ x₀) hline
  have hΦ_diff : DifferentiableAt ℝ Φ x₀ :=
    (hΦ.contDiffAt (hΩ.mem_nhds hx₀)).differentiableAt one_ne_zero
  have hgrad : gradient (fun x ↦ uBar t₀ (Φ x)) x₀ =
      ContinuousLinearMap.adjoint (fderiv ℝ Φ x₀) (gradient (uBar t₀) (Φ x₀)) :=
    gradient_comp_eq_adjoint_fderiv hg_diff hΦ_diff
  rw [hgrad]

private lemma isBackwardEvolutiveHJSubsolutionOn_comp_forward
    {HBar : ℝ → F → F → ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F}
    {Φ : E → F} {Ψ : F → E} {uBar : ℝ → F → ℝ}
    (hΩ' : IsOpen Ω')
    (hΦ_maps : MapsTo Φ Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hΨΦ : LeftInvOn Ψ Φ Ω) (hΦΨ : RightInvOn Ψ Φ Ω')
    (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hsub : IsBackwardEvolutiveHJSubsolutionOn HBar I Ω' uBar) :
    IsBackwardEvolutiveHJSubsolutionOn
      (fun t x p ↦ HBar t (Φ x) (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x)) p))
      I Ω (fun t x ↦ uBar t (Φ x)) := by
  rw [isBackwardEvolutiveHJSubsolutionOn_iff] at hsub ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, heq, hle⟩
  have hy₀ : Φ x₀ ∈ Ω' := hΦ_maps hx₀
  have hΨ_at : ContDiffAt ℝ 1 Ψ (Φ x₀) := hΨ.contDiffAt (hΩ'.mem_nhds hy₀)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ x₀) := hΨ_at.differentiableAt one_ne_zero
  have hΨ_cont : ContinuousAt Ψ (Φ x₀) := hΨ_diff.continuousAt
  let φBar : ℝ → F → ℝ := fun t y ↦ φ t (Ψ y)
  have hφBar_cd : ContDiffAt ℝ 1 (Function.uncurry φBar) (t₀, Φ x₀) := by
    have hmap : ContDiffAt ℝ 1 (fun q : ℝ × F ↦ (q.1, Ψ q.2)) (t₀, Φ x₀) :=
      contDiffAt_fst.prodMk (hΨ_at.comp (t₀, Φ x₀) contDiffAt_snd)
    have hφ' : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, Ψ (Φ x₀)) := by
      rwa [hΨΦ hx₀]
    exact hφ'.comp (t₀, Φ x₀) hmap
  have htouchBar : TauCeti.PDE.TouchesEvoFromAboveOn I Ω' uBar φBar t₀ (Φ x₀) := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨ht₀, hy₀, ?_, ?_⟩
    · simp only [φBar, hΨΦ hx₀, ← heq]
    · rw [eventually_nhdsWithin_iff] at hle ⊢
      have hmap_tendsto :
          Tendsto (fun q : ℝ × F ↦ (q.1, Ψ q.2)) (𝓝 (t₀, Φ x₀)) (𝓝 (t₀, x₀)) := by
        have hΨsnd : ContinuousAt (fun q : ℝ × F ↦ Ψ q.2) (t₀, Φ x₀) :=
          hΨ_cont.comp (f := fun q : ℝ × F ↦ q.2) continuousAt_snd
        have h1 :
            Tendsto (fun q : ℝ × F ↦ (q.1, Ψ q.2)) (𝓝 (t₀, Φ x₀)) (𝓝 (t₀, Ψ (Φ x₀))) :=
          (continuousAt_fst.prodMk hΨsnd).tendsto
        rwa [hΨΦ hx₀] at h1
      have hΩ'_nhds : ∀ᶠ q : ℝ × F in 𝓝 (t₀, Φ x₀), q.2 ∈ Ω' :=
        continuousAt_snd.eventually (hΩ'.mem_nhds hy₀)
      filter_upwards [hmap_tendsto.eventually hle, hΩ'_nhds] with q hq hqΩ' hmem
      have hqΨ : (q.1, Ψ q.2) ∈ I ×ˢ Ω := ⟨hmem.1, hΨ_maps hqΩ'⟩
      have hle_q := hq hqΨ
      rw [hΦΨ hqΩ'] at hle_q
      exact hle_q
  have hres := hsub t₀ (Φ x₀) φBar hφBar_cd htouchBar
  have hd : deriv (fun t ↦ φBar t (Φ x₀)) t₀ = deriv (fun t ↦ φ t x₀) t₀ := by
    simp only [φBar, hΨΦ hx₀]
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  have hφt₀_diff : DifferentiableAt ℝ (φ t₀) (Ψ (Φ x₀)) := by
    rw [hΨΦ hx₀]
    have hline : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
      (differentiableAt_const t₀).prodMk differentiableAt_id
    simpa [Function.comp_def] using hφ_diff.comp x₀ hline
  have hg : gradient (φBar t₀) (Φ x₀) =
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x₀)) (gradient (φ t₀) x₀) := by
    have hgrad := gradient_comp_eq_adjoint_fderiv hφt₀_diff hΨ_diff
    change gradient (φ t₀ ∘ Ψ) (Φ x₀) = _
    rw [hgrad, hΨΦ hx₀]
  rw [hd, hg] at hres
  exact hres

/-- **Viscosity subsolution invariance under $C^1$ diffeomorphisms**: if `Φ` and `Ψ` are mutually
inverse $C^1$ maps between open sets `Ω ⊆ E` and `Ω' ⊆ F`, then `u(t, x) = uBar(t, Φ x)` is a
viscosity subsolution of $\partial_t u + \bar H(t, \Phi(x), (D\Psi(\Phi(x)))^* \nabla_x u) = 0$
on `I ×ˢ Ω` if and only if `uBar` is a viscosity subsolution of
$\partial_t \bar u + \bar H(t, y, \nabla_y \bar u) = 0$ on `I ×ˢ Ω'`. -/
theorem isBackwardEvolutiveHJSubsolutionOn_comp_of_diffeo
    {HBar : ℝ → F → F → ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F}
    {Φ : E → F} {Ψ : F → E} {uBar : ℝ → F → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ_maps : MapsTo Φ Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hΨΦ : LeftInvOn Ψ Φ Ω) (hΦΨ : RightInvOn Ψ Φ Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω') :
    IsBackwardEvolutiveHJSubsolutionOn
        (fun t x p ↦ HBar t (Φ x) (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x)) p))
        I Ω (fun t x ↦ uBar t (Φ x)) ↔
      IsBackwardEvolutiveHJSubsolutionOn HBar I Ω' uBar := by
  refine ⟨fun hsub ↦ ?_,
    isBackwardEvolutiveHJSubsolutionOn_comp_forward hΩ' hΦ_maps hΨ_maps hΨΦ hΦΨ hΨ⟩
  have hback :=
    isBackwardEvolutiveHJSubsolutionOn_comp_forward hΩ hΨ_maps hΦ_maps hΦΨ hΨΦ hΦ hsub
  refine hback.congr (fun t _ y hy q ↦ ?_) (fun t _ y hy ↦ by rw [hΦΨ hy])
  rw [hΦΨ hy]
  congr 1
  have hΦ_at : DifferentiableAt ℝ Φ (Ψ y) :=
    (hΦ.contDiffAt (hΩ.mem_nhds (hΨ_maps hy))).differentiableAt one_ne_zero
  have hΨ_at : DifferentiableAt ℝ Ψ y :=
    (hΨ.contDiffAt (hΩ'.mem_nhds hy)).differentiableAt one_ne_zero
  have hcomp_id : fderiv ℝ (Φ ∘ Ψ) y = ContinuousLinearMap.id ℝ F := by
    have hev : (Φ ∘ Ψ) =ᶠ[𝓝 y] id := by
      filter_upwards [hΩ'.mem_nhds hy] with z hz
      exact hΦΨ hz
    rw [hev.fderiv_eq, fderiv_id]
  have hchain : (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ F := by
    rw [← fderiv_comp y hΦ_at hΨ_at, hcomp_id]
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply, hchain, ContinuousLinearMap.id_apply]

/-- **Viscosity supersolution invariance under $C^1$ diffeomorphisms**. -/
theorem isBackwardEvolutiveHJSupersolutionOn_comp_of_diffeo
    {HBar : ℝ → F → F → ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F}
    {Φ : E → F} {Ψ : F → E} {uBar : ℝ → F → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ_maps : MapsTo Φ Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hΨΦ : LeftInvOn Ψ Φ Ω) (hΦΨ : RightInvOn Ψ Φ Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω') :
    IsBackwardEvolutiveHJSupersolutionOn
        (fun t x p ↦ HBar t (Φ x) (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x)) p))
        I Ω (fun t x ↦ uBar t (Φ x)) ↔
      IsBackwardEvolutiveHJSupersolutionOn HBar I Ω' uBar := by
  rw [isBackwardEvolutiveHJSupersolutionOn_iff_neg,
    isBackwardEvolutiveHJSupersolutionOn_iff_neg]
  have hneg := isBackwardEvolutiveHJSubsolutionOn_comp_of_diffeo
    (HBar := fun t y q ↦ -HBar t y (-q)) (I := I) (uBar := fun t y ↦ -uBar t y)
    hΩ hΩ' hΦ_maps hΨ_maps hΨΦ hΦΨ hΦ hΨ
  simpa only [map_neg, neg_neg] using hneg

/-- **Viscosity solution invariance under $C^1$ diffeomorphisms**: if `Φ` and `Ψ` are mutually
inverse $C^1$ maps between open sets `Ω ⊆ E` and `Ω' ⊆ F`, then `u(t, x) = uBar(t, Φ x)` is a
viscosity solution of $\partial_t u + \bar H(t, \Phi(x), (D\Psi(\Phi(x)))^* \nabla_x u) = 0$ on
`I ×ˢ Ω` if and only if `uBar` is a viscosity solution of
$\partial_t \bar u + \bar H(t, y, \nabla_y \bar u) = 0$ on `I ×ˢ Ω'`. -/
theorem isBackwardEvolutiveHJSolutionOn_comp_of_diffeo
    {HBar : ℝ → F → F → ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F}
    {Φ : E → F} {Ψ : F → E} {uBar : ℝ → F → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ_maps : MapsTo Φ Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hΨΦ : LeftInvOn Ψ Φ Ω) (hΦΨ : RightInvOn Ψ Φ Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω') :
    IsBackwardEvolutiveHJSolutionOn
        (fun t x p ↦ HBar t (Φ x) (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x)) p))
        I Ω (fun t x ↦ uBar t (Φ x)) ↔
      IsBackwardEvolutiveHJSolutionOn HBar I Ω' uBar := by
  rw [isBackwardEvolutiveHJSolutionOn_iff, isBackwardEvolutiveHJSolutionOn_iff,
    isBackwardEvolutiveHJSubsolutionOn_comp_of_diffeo hΩ hΩ' hΦ_maps hΨ_maps hΨΦ hΦΨ hΦ hΨ,
    isBackwardEvolutiveHJSupersolutionOn_comp_of_diffeo hΩ hΩ' hΦ_maps hΨ_maps hΨΦ hΦΨ hΦ hΨ]

/-- **Diffeomorphism invariance under Hamiltonian covariance**: if
$H(t, x, (D\Phi(x))^* q) = \bar H(t, \Phi(x), q)$ on $I \times \Omega \times F$, then
`fun t x ↦ uBar t (Φ x)` is a viscosity solution for `H` on `I ×ˢ Ω` if and only if `uBar` is a
viscosity solution for `HBar` on `I ×ˢ Ω'`. -/
theorem isBackwardEvolutiveHJSolutionOn_comp_of_diffeo_of_hamEq
    {H : ℝ → E → E → ℝ} {HBar : ℝ → F → F → ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F}
    {Φ : E → F} {Ψ : F → E} {uBar : ℝ → F → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ_maps : MapsTo Φ Ω Ω') (hΨ_maps : MapsTo Ψ Ω' Ω)
    (hΨΦ : LeftInvOn Ψ Φ Ω) (hΦΨ : RightInvOn Ψ Φ Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hH : ∀ t ∈ I, ∀ x ∈ Ω, ∀ q : F,
      H t x (ContinuousLinearMap.adjoint (fderiv ℝ Φ x) q) = HBar t (Φ x) q) :
    IsBackwardEvolutiveHJSolutionOn H I Ω (fun t x ↦ uBar t (Φ x)) ↔
      IsBackwardEvolutiveHJSolutionOn HBar I Ω' uBar := by
  rw [← isBackwardEvolutiveHJSolutionOn_comp_of_diffeo hΩ hΩ' hΦ_maps hΨ_maps hΨΦ hΦΨ hΦ hΨ]
  refine ⟨fun h ↦ h.congr (fun t ht x hx p ↦ ?_) (fun _ _ _ _ ↦ rfl),
    fun h ↦ h.congr (fun t ht x hx p ↦ ?_) (fun _ _ _ _ ↦ rfl)⟩
  all_goals
    have hΦ_at : DifferentiableAt ℝ Φ x :=
      (hΦ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hΨ_at : DifferentiableAt ℝ Ψ (Φ x) :=
      (hΨ.contDiffAt (hΩ'.mem_nhds (hΦ_maps hx))).differentiableAt one_ne_zero
    have hcomp_id : fderiv ℝ (Ψ ∘ Φ) x = ContinuousLinearMap.id ℝ E := by
      have hev : (Ψ ∘ Φ) =ᶠ[𝓝 x] id := by
        filter_upwards [hΩ.mem_nhds hx] with z hz
        exact hΨΦ hz
      rw [hev.fderiv_eq, fderiv_id]
    have hchain : (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp x hΨ_at hΦ_at, hcomp_id]
    have hadj : ContinuousLinearMap.adjoint (fderiv ℝ Φ x)
        (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x)) p) = p := by
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.comp_apply, hchain, ContinuousLinearMap.id_apply]
    have hcov := hH t ht x hx (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (Φ x)) p)
    rw [hadj] at hcov
  · exact hcov
  · exact hcov.symm

end DiffeomorphismInvariance

/-! ### Section 4: Parabolic Boundary and Bounded-Domain Viscosity Comparison Principle -/

section ParabolicBoundary

variable {E : Type*} [TopologicalSpace E]

/-- The backward parabolic boundary of `(t₀, T) × Ω`, consisting of the terminal slice
`{T} ×ˢ closure Ω` and the lateral boundary `Set.Icc t₀ T ×ˢ frontier Ω`. -/
def parabolicBoundary (t₀ T : ℝ) (Ω : Set E) : Set (ℝ × E) :=
  ({T} ×ˢ closure Ω) ∪ (Set.Icc t₀ T ×ˢ frontier Ω)

/-- Definitional unfolding of `parabolicBoundary`. -/
theorem parabolicBoundary_def (t₀ T : ℝ) (Ω : Set E) :
    parabolicBoundary t₀ T Ω = ({T} ×ˢ closure Ω) ∪ (Set.Icc t₀ T ×ˢ frontier Ω) := by
  rw [parabolicBoundary]

@[simp, grind =]
theorem mem_parabolicBoundary_iff {t₀ T : ℝ} {Ω : Set E} {q : ℝ × E} :
    q ∈ parabolicBoundary t₀ T Ω ↔
      (q.1 = T ∧ q.2 ∈ closure Ω) ∨ (q.1 ∈ Set.Icc t₀ T ∧ q.2 ∈ frontier Ω) := by
  simp [parabolicBoundary_def]

end ParabolicBoundary

section ComparisonHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def doubleVarPenalty (u v : ℝ → E → ℝ) (t₀ T α β ε δ : ℝ)
    (w : (ℝ × E) × (ℝ × E)) : ℝ :=
  u w.1.1 w.1.2 - v w.2.1 w.2.2 - (α / 2) * ‖w.1.2 - w.2.2‖ ^ 2 -
    (β / 2) * (w.1.1 - w.2.1) ^ 2 - ε * (T - w.1.1) -
    δ / (w.1.1 - t₀) - δ / (w.2.1 - t₀)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma mem_Ioo_prod_of_not_mem_parabolicBoundary {t₀ T : ℝ} {Ω : Set E}
    (hΩ_open : IsOpen Ω) {t : ℝ} {x : E}
    (ht : t ∈ Set.Ioc t₀ T) (hx : x ∈ closure Ω)
    (hbdy : (t, x) ∉ parabolicBoundary t₀ T Ω) :
    t ∈ Set.Ioo t₀ T ∧ x ∈ Ω := by
  rw [mem_parabolicBoundary_iff, not_or] at hbdy
  have ht_ne_T : t ≠ T := fun hT ↦ hbdy.1 ⟨hT, hx⟩
  have ht_Ioo : t ∈ Set.Ioo t₀ T := ⟨ht.1, lt_of_le_of_ne ht.2 ht_ne_T⟩
  have hx_not_fr : x ∉ frontier Ω := fun hfr ↦ hbdy.2 ⟨Ioc_subset_Icc_self ht, hfr⟩
  rw [frontier, hΩ_open.interior_eq] at hx_not_fr
  have hx_Ω : x ∈ Ω := by
    by_contra hx_not_Ω
    exact hx_not_fr ⟨hx, hx_not_Ω⟩
  exact ⟨ht_Ioo, hx_Ω⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma exists_interior_strict_violation {t₀ T : ℝ} {Ω : Set E} {u v : ℝ → E → ℝ}
    (hΩ_open : IsOpen Ω) (ht : t₀ < T)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc t₀ T ×ˢ closure Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc t₀ T ×ˢ closure Ω))
    (hbdy : ∀ q ∈ parabolicBoundary t₀ T Ω, u q.1 q.2 ≤ v q.1 q.2)
    (hviol : ¬ ∀ t ∈ Set.Icc t₀ T, ∀ x ∈ closure Ω, u t x ≤ v t x) :
    ∃ t₁ ∈ Set.Ioo t₀ T, ∃ x₁ ∈ Ω, v t₁ x₁ < u t₁ x₁ := by
  push Not at hviol
  rcases hviol with ⟨t_star, ht_star, x_star, hx_star, hgt⟩
  have hnot_bdy : (t_star, x_star) ∉ parabolicBoundary t₀ T Ω :=
    fun hmem ↦ not_le_of_gt hgt (hbdy (t_star, x_star) hmem)
  rw [mem_parabolicBoundary_iff, not_or] at hnot_bdy
  have ht_ne_T : t_star ≠ T := fun hT ↦ hnot_bdy.1 ⟨hT, hx_star⟩
  have hx_not_fr : x_star ∉ frontier Ω := fun hfr ↦ hnot_bdy.2 ⟨ht_star, hfr⟩
  rw [frontier, hΩ_open.interior_eq] at hx_not_fr
  have hx_Ω : x_star ∈ Ω := by
    by_contra hx_not_Ω
    exact hx_not_fr ⟨hx_star, hx_not_Ω⟩
  rcases eq_or_lt_of_le ht_star.1 with rfl | ht_gt
  · have hdiff_cont : ContinuousWithinAt (fun t ↦ u t x_star - v t x_star) (Set.Icc t₀ T) t₀ := by
      have hline : ContinuousWithinAt (fun t : ℝ ↦ (t, x_star)) (Set.Icc t₀ T) t₀ :=
        (continuous_id.prodMk continuous_const).continuousWithinAt
      have hu_0 : ContinuousWithinAt (Function.uncurry u) (Set.Icc t₀ T ×ˢ closure Ω)
          (t₀, x_star) := hu_cont (t₀, x_star) ⟨ht_star, hx_star⟩
      have hv_0 : ContinuousWithinAt (Function.uncurry v) (Set.Icc t₀ T ×ˢ closure Ω)
          (t₀, x_star) := hv_cont (t₀, x_star) ⟨ht_star, hx_star⟩
      exact (hu_0.comp (g := Function.uncurry u) (f := fun t : ℝ ↦ (t, x_star)) hline
        fun t ht_m ↦ ⟨ht_m, hx_star⟩).sub
        (hv_0.comp (g := Function.uncurry v) (f := fun t : ℝ ↦ (t, x_star)) hline
          fun t ht_m ↦ ⟨ht_m, hx_star⟩)
    have hpos : ∀ᶠ t in 𝓝[Set.Icc t₀ T] t₀, 0 < u t x_star - v t x_star :=
      hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos
    rcases hpos with ⟨r, hr, hr_sub⟩
    let t₁ : ℝ := t₀ + min ((T - t₀) / 2) (r / 2)
    have ht₁_gt : t₀ < t₁ :=
      lt_add_of_pos_right t₀ (lt_min (half_pos (sub_pos.mpr ht)) (half_pos hr))
    have ht₁_lt : t₁ < T := by
      have hle : min ((T - t₀) / 2) (r / 2) ≤ (T - t₀) / 2 := min_le_left _ _
      linarith
    have ht₁_dist : dist t₁ t₀ < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      have hle : min ((T - t₀) / 2) (r / 2) ≤ r / 2 := min_le_right _ _
      linarith
    have hsub_pos := hr_sub ht₁_dist (Ioo_subset_Icc_self ⟨ht₁_gt, ht₁_lt⟩)
    exact ⟨t₁, ⟨ht₁_gt, ht₁_lt⟩, x_star, hx_Ω, sub_pos.mp hsub_pos⟩
  · exact ⟨t_star, ⟨ht_gt, lt_of_le_of_ne ht_star.2 ht_ne_T⟩, x_star, hx_Ω, hgt⟩

omit [CompleteSpace E] in
private lemma sub_test_contDiffAt (u0 α β ε δ t₀ t s : ℝ) (x y : E) (ht_ne : t - t₀ ≠ 0) :
    ContDiffAt ℝ 1
      (Function.uncurry (fun τ ξ ↦
        u0 + (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2) +
          (β / 2) * ((τ - s) ^ 2 - (t - s) ^ 2) + ε * (t - τ) +
          δ * (1 / (τ - t₀) - 1 / (t - t₀)))) (t, x) := by
  have hc : ContDiffAt ℝ 1 (fun _ : ℝ × E ↦ u0) (t, x) := contDiffAt_const
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (α / 2) * (‖q.2 - y‖ ^ 2 - ‖x - y‖ ^ 2)) (t, x) :=
    contDiffAt_const.mul
      (((contDiff_norm_sq ℝ).contDiffAt.comp (t, x)
        (contDiffAt_snd.sub contDiffAt_const)).sub contDiffAt_const)
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (β / 2) * ((q.1 - s) ^ 2 - (t - s) ^ 2)) (t, x) :=
    contDiffAt_const.mul (((contDiffAt_fst.sub contDiffAt_const).pow 2).sub contDiffAt_const)
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε * (t - q.1)) (t, x) :=
    contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)
  have h4 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ δ * (1 / (q.1 - t₀) - 1 / (t - t₀))) (t, x) :=
    contDiffAt_const.mul
      ((contDiffAt_const.div (contDiffAt_fst.sub contDiffAt_const) ht_ne).sub contDiffAt_const)
  exact (((hc.add h1).add h2).add h3).add h4

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma sub_test_deriv (u0 α β ε δ t₀ t s : ℝ) (x y : E) (ht_ne : t - t₀ ≠ 0) :
    deriv (fun τ : ℝ ↦
      u0 + (α / 2) * (‖x - y‖ ^ 2 - ‖x - y‖ ^ 2) +
        (β / 2) * ((τ - s) ^ 2 - (t - s) ^ 2) + ε * (t - τ) +
        δ * (1 / (τ - t₀) - 1 / (t - t₀))) t =
      β * (t - s) - ε - δ / (t - t₀) ^ 2 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ - s) ^ 2 - (t - s) ^ 2)
      ((2 : ℕ) * (t - s) ^ (2 - 1) * 1) t :=
    (((hasDerivAt_id t).sub_const s).pow 2).sub_const _
  have h1' : HasDerivAt (fun τ : ℝ ↦ (β / 2) * ((τ - s) ^ 2 - (t - s) ^ 2))
      (β * (t - s)) t := by
    convert h1.const_mul (β / 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have h2 : HasDerivAt (fun τ : ℝ ↦ ε * (t - τ)) (-ε) t := by
    have ht_sub : HasDerivAt (fun τ : ℝ ↦ t - τ) (0 - 1) t :=
      (hasDerivAt_const t t).sub (hasDerivAt_id t)
    convert ht_sub.const_mul ε using 1
    ring
  have h3 : HasDerivAt (fun τ : ℝ ↦ δ * (1 / (τ - t₀) - 1 / (t - t₀)))
      (-δ / (t - t₀) ^ 2) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hinv : HasDerivAt (fun τ : ℝ ↦ (τ - t₀)⁻¹) (-1 / (t - t₀) ^ 2) t := by
      convert hlin.inv ht_ne using 1
    have hdiv : HasDerivAt (fun τ : ℝ ↦ 1 / (τ - t₀) - 1 / (t - t₀)) (-1 / (t - t₀) ^ 2) t := by
      simpa [one_div] using hinv.sub_const (1 / (t - t₀))
    convert hdiv.const_mul δ using 1
    ring
  have htot : HasDerivAt (fun τ : ℝ ↦
      u0 + (α / 2) * (‖x - y‖ ^ 2 - ‖x - y‖ ^ 2) +
        (β / 2) * ((τ - s) ^ 2 - (t - s) ^ 2) + ε * (t - τ) +
        δ * (1 / (τ - t₀) - 1 / (t - t₀)))
      (0 + β * (t - s) + -ε + -δ / (t - t₀) ^ 2) t := by
    convert (((h1'.const_add (u0 + (α / 2) * (‖x - y‖ ^ 2 - ‖x - y‖ ^ 2))).add h2).add h3) using 1
    ring
  rw [htot.deriv]
  ring

private lemma sub_test_gradient (u0 α β ε δ t₀ t s : ℝ) (x y : E) :
    gradient (fun ξ : E ↦
      u0 + (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2) +
        (β / 2) * ((t - s) ^ 2 - (t - s) ^ 2) + ε * (t - t) +
        δ * (1 / (t - t₀) - 1 / (t - t₀))) x = α • (x - y) := by
  let c : ℝ := u0 + (β / 2) * ((t - s) ^ 2 - (t - s) ^ 2) + ε * (t - t) +
    δ * (1 / (t - t₀) - 1 / (t - t₀))
  have hfun : (fun ξ : E ↦
      u0 + (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2) +
        (β / 2) * ((t - s) ^ 2 - (t - s) ^ 2) + ε * (t - t) +
        δ * (1 / (t - t₀) - 1 / (t - t₀))) =
      fun ξ : E ↦ c + (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2) := by
    ext ξ; dsimp only [c]; ring
  rw [hfun]
  have hnorm : HasGradientAt (fun ξ : E ↦ ‖ξ - y‖ ^ 2) ((2 : ℝ) • (x - y)) x :=
    TauCeti.hasGradientAt_norm_sq_sub y x
  have hsub : HasGradientAt (fun ξ : E ↦ ‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2) ((2 : ℝ) • (x - y)) x := by
    simpa [hasGradientAt_iff_hasFDerivAt] using hnorm.hasFDerivAt.sub_const (‖x - y‖ ^ 2)
  have hmul : HasGradientAt (fun ξ : E ↦ (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2))
      ((α / 2) • ((2 : ℝ) • (x - y))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using hsub.hasFDerivAt.const_mul (α / 2)
  have htot : HasGradientAt (fun ξ : E ↦ c + (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2))
      ((α / 2) • ((2 : ℝ) • (x - y))) x := by
    simpa [hasGradientAt_iff_hasFDerivAt] using hmul.hasFDerivAt.const_add c
  rw [htot.gradient, smul_smul]; norm_num

omit [CompleteSpace E] in
private lemma sup_test_contDiffAt (v0 α β δ t₀ t s : ℝ) (x y : E) (hs_ne : s - t₀ ≠ 0) :
    ContDiffAt ℝ 1
      (Function.uncurry (fun σ ζ ↦
        v0 - (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2) -
          (β / 2) * ((t - σ) ^ 2 - (t - s) ^ 2) -
          δ * (1 / (σ - t₀) - 1 / (s - t₀)))) (s, y) := by
  have hc : ContDiffAt ℝ 1 (fun _ : ℝ × E ↦ v0) (s, y) := contDiffAt_const
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (α / 2) * (‖x - q.2‖ ^ 2 - ‖x - y‖ ^ 2)) (s, y) :=
    contDiffAt_const.mul
      (((contDiff_norm_sq ℝ).contDiffAt.comp (s, y)
        (contDiffAt_const.sub contDiffAt_snd)).sub contDiffAt_const)
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (β / 2) * ((t - q.1) ^ 2 - (t - s) ^ 2)) (s, y) :=
    contDiffAt_const.mul (((contDiffAt_const.sub contDiffAt_fst).pow 2).sub contDiffAt_const)
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ δ * (1 / (q.1 - t₀) - 1 / (s - t₀))) (s, y) :=
    contDiffAt_const.mul
      ((contDiffAt_const.div (contDiffAt_fst.sub contDiffAt_const) hs_ne).sub contDiffAt_const)
  exact ((hc.sub h1).sub h2).sub h3

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma sup_test_deriv (v0 α β δ t₀ t s : ℝ) (x y : E) (hs_ne : s - t₀ ≠ 0) :
    deriv (fun σ : ℝ ↦
      v0 - (α / 2) * (‖x - y‖ ^ 2 - ‖x - y‖ ^ 2) -
        (β / 2) * ((t - σ) ^ 2 - (t - s) ^ 2) -
        δ * (1 / (σ - t₀) - 1 / (s - t₀))) s =
      β * (t - s) + δ / (s - t₀) ^ 2 := by
  have hsub : HasDerivAt (fun σ : ℝ ↦ t - σ) (0 - 1) s :=
    (hasDerivAt_const s t).sub (hasDerivAt_id s)
  have hpow : HasDerivAt (fun σ : ℝ ↦ (t - σ) ^ 2 - (t - s) ^ 2)
      ((2 : ℕ) * (t - s) ^ (2 - 1) * (0 - 1)) s :=
    (hsub.pow 2).sub_const _
  have hmul : HasDerivAt (fun σ : ℝ ↦ (β / 2) * ((t - σ) ^ 2 - (t - s) ^ 2))
      (-(β * (t - s))) s := by
    convert hpow.const_mul (β / 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hlin : HasDerivAt (fun σ : ℝ ↦ σ - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
  have hinv : HasDerivAt (fun σ : ℝ ↦ (σ - t₀)⁻¹) (-1 / (s - t₀) ^ 2) s := by
    convert hlin.inv hs_ne using 1
  have hdiv : HasDerivAt (fun σ : ℝ ↦ 1 / (σ - t₀) - 1 / (s - t₀)) (-1 / (s - t₀) ^ 2) s := by
    simpa [one_div] using hinv.sub_const (1 / (s - t₀))
  have hbar : HasDerivAt (fun σ : ℝ ↦ δ * (1 / (σ - t₀) - 1 / (s - t₀)))
      (-δ / (s - t₀) ^ 2) s := by
    convert hdiv.const_mul δ using 1; ring
  have htot : HasDerivAt (fun σ : ℝ ↦
      v0 - (α / 2) * (‖x - y‖ ^ 2 - ‖x - y‖ ^ 2) -
        (β / 2) * ((t - σ) ^ 2 - (t - s) ^ 2) -
        δ * (1 / (σ - t₀) - 1 / (s - t₀)))
      (0 - -(β * (t - s)) - -δ / (s - t₀) ^ 2) s :=
    ((hasDerivAt_const s (v0 - (α / 2) * (‖x - y‖ ^ 2 - ‖x - y‖ ^ 2))).sub hmul).sub hbar
  rw [htot.deriv]; ring

private lemma sup_test_gradient (v0 α β δ t₀ t s : ℝ) (x y : E) :
    gradient (fun ζ : E ↦
      v0 - (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2) -
        (β / 2) * ((t - s) ^ 2 - (t - s) ^ 2) -
        δ * (1 / (s - t₀) - 1 / (s - t₀))) y = α • (x - y) := by
  let c : ℝ := v0 - (β / 2) * ((t - s) ^ 2 - (t - s) ^ 2) -
    δ * (1 / (s - t₀) - 1 / (s - t₀))
  have hfun : (fun ζ : E ↦
      v0 - (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2) -
        (β / 2) * ((t - s) ^ 2 - (t - s) ^ 2) -
        δ * (1 / (s - t₀) - 1 / (s - t₀))) =
      fun ζ : E ↦ c - (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2) := by
    ext ζ; dsimp only [c]; ring
  rw [hfun]
  have hsub_id : HasFDerivAt (fun ζ : E ↦ x - ζ) (-ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hnorm_fderiv : HasFDerivAt (fun ζ : E ↦ ‖x - ζ‖ ^ 2)
      ((2 : ℕ) • (InnerProductSpace.toDual ℝ E (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    hsub_id.norm_sq
  have hnorm : HasGradientAt (fun ζ : E ↦ ‖x - ζ‖ ^ 2) (-((2 : ℝ) • (x - y))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hnorm_fderiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply]; ring
  have hdiff : HasGradientAt (fun ζ : E ↦ ‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2)
      (-((2 : ℝ) • (x - y))) y := by
    simpa [hasGradientAt_iff_hasFDerivAt] using hnorm.hasFDerivAt.sub_const (‖x - y‖ ^ 2)
  have hmul : HasGradientAt (fun ζ : E ↦ (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2))
      ((α / 2) • (-((2 : ℝ) • (x - y)))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using hdiff.hasFDerivAt.const_mul (α / 2)
  have htot : HasGradientAt (fun ζ : E ↦ c - (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2))
      (0 - (α / 2) • (-((2 : ℝ) • (x - y)))) y := by
    simpa [hasGradientAt_iff_hasFDerivAt] using hmul.hasFDerivAt.const_sub c
  rw [htot.gradient, zero_sub, smul_neg, neg_neg, smul_smul]; norm_num

omit [CompleteSpace E] in
private lemma exists_doubleVarPenalty_isMaxOn [FiniteDimensional ℝ E]
    {t₀ T α β ε δ M a₀ t₁ : ℝ} {Ω : Set E} {u v : ℝ → E → ℝ} {x₁ : E}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc t₀ T ×ˢ closure Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc t₀ T ×ˢ closure Ω))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (ha₀_gt : t₀ < a₀) (ha₀_lt_t₁ : a₀ < t₁) (ht₁_T : t₁ ≤ T) (hx₁ : x₁ ∈ closure Ω)
    (huv_bound : ∀ p ∈ Set.Icc t₀ T ×ˢ closure Ω, ∀ q ∈ Set.Icc t₀ T ×ˢ closure Ω,
      u p.1 p.2 - v q.1 q.2 ≤ M)
    (ha₀_barrier : ∀ t ∈ Set.Ioo t₀ a₀, M + 1 < δ / (t - t₀))
    (hdiag_pos : 0 < doubleVarPenalty u v t₀ T α β ε δ ((t₁, x₁), (t₁, x₁))) :
    ∃ t x s y, (t, x) ∈ Set.Ioc t₀ T ×ˢ closure Ω ∧ (s, y) ∈ Set.Ioc t₀ T ×ˢ closure Ω ∧
      doubleVarPenalty u v t₀ T α β ε δ ((t₁, x₁), (t₁, x₁)) ≤
        doubleVarPenalty u v t₀ T α β ε δ ((t, x), (s, y)) ∧
      ∀ p ∈ Set.Ioc t₀ T ×ˢ closure Ω, ∀ q ∈ Set.Ioc t₀ T ×ˢ closure Ω,
        doubleVarPenalty u v t₀ T α β ε δ (p, q) ≤
          doubleVarPenalty u v t₀ T α β ε δ ((t, x), (s, y)) := by
  have hcl_compact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  let K₀ : Set (ℝ × E) := Set.Icc a₀ T ×ˢ closure Ω
  have hK₀_sub : K₀ ⊆ Set.Icc t₀ T ×ˢ closure Ω :=
    Set.prod_mono (Set.Icc_subset_Icc_left ha₀_gt.le) Subset.rfl
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.prod hcl_compact
  have hK₀_ne : K₀.Nonempty := ⟨(t₁, x₁), ⟨ha₀_lt_t₁.le, ht₁_T⟩, hx₁⟩
  have hΨ_cont : ContinuousOn (doubleVarPenalty u v t₀ T α β ε δ) (K₀ ×ˢ K₀) := by
    have hu1 : ContinuousOn (fun w : (ℝ × E) × (ℝ × E) ↦ u w.1.1 w.1.2) (K₀ ×ˢ K₀) :=
      hu_cont.comp continuous_fst.continuousOn (fun _ hw ↦ hK₀_sub hw.1)
    have hv2 : ContinuousOn (fun w : (ℝ × E) × (ℝ × E) ↦ v w.2.1 w.2.2) (K₀ ×ˢ K₀) :=
      hv_cont.comp continuous_snd.continuousOn (fun _ hw ↦ hK₀_sub hw.2)
    have hqx : Continuous (fun w : (ℝ × E) × (ℝ × E) ↦ (α / 2) * ‖w.1.2 - w.2.2‖ ^ 2) :=
      continuous_const.mul ((continuous_fst.snd.sub continuous_snd.snd).norm.pow 2)
    have hqt : Continuous (fun w : (ℝ × E) × (ℝ × E) ↦ (β / 2) * (w.1.1 - w.2.1) ^ 2) :=
      continuous_const.mul ((continuous_fst.fst.sub continuous_snd.fst).pow 2)
    have htm : Continuous (fun w : (ℝ × E) × (ℝ × E) ↦ ε * (T - w.1.1)) :=
      continuous_const.mul (continuous_const.sub continuous_fst.fst)
    have hi1 : ContinuousOn (fun w : (ℝ × E) × (ℝ × E) ↦ δ / (w.1.1 - t₀)) (K₀ ×ˢ K₀) :=
      continuousOn_const.div (continuous_fst.fst.sub continuous_const).continuousOn
        (fun _ hw ↦ sub_ne_zero.mpr (lt_of_lt_of_le ha₀_gt hw.1.1.1).ne')
    have hi2 : ContinuousOn (fun w : (ℝ × E) × (ℝ × E) ↦ δ / (w.2.1 - t₀)) (K₀ ×ˢ K₀) :=
      continuousOn_const.div (continuous_snd.fst.sub continuous_const).continuousOn
        (fun _ hw ↦ sub_ne_zero.mpr (lt_of_lt_of_le ha₀_gt hw.2.1.1).ne')
    exact (((((hu1.sub hv2).sub hqx.continuousOn).sub hqt.continuousOn).sub
      htm.continuousOn).sub hi1).sub hi2
  obtain ⟨⟨⟨t, x⟩, ⟨s, y⟩⟩, hw₀_mem, hw₀_max⟩ :=
    (hK₀_compact.prod hK₀_compact).exists_isMaxOn (hK₀_ne.prod hK₀_ne) hΨ_cont
  have hdiag_mem : ((t₁, x₁), (t₁, x₁)) ∈ K₀ ×ˢ K₀ :=
    ⟨⟨⟨ha₀_lt_t₁.le, ht₁_T⟩, hx₁⟩, ⟨⟨ha₀_lt_t₁.le, ht₁_T⟩, hx₁⟩⟩
  have hmax_ge : doubleVarPenalty u v t₀ T α β ε δ ((t₁, x₁), (t₁, x₁)) ≤
      doubleVarPenalty u v t₀ T α β ε δ ((t, x), (s, y)) := hw₀_max hdiag_mem
  refine ⟨t, x, s, y, ⟨⟨lt_of_lt_of_le ha₀_gt hw₀_mem.1.1.1, hw₀_mem.1.1.2⟩, hw₀_mem.1.2⟩,
    ⟨⟨lt_of_lt_of_le ha₀_gt hw₀_mem.2.1.1, hw₀_mem.2.1.2⟩, hw₀_mem.2.2⟩, hmax_ge, ?_⟩
  intro p hp q hq
  by_cases hp_a₀ : a₀ ≤ p.1
  · by_cases hq_a₀ : a₀ ≤ q.1
    · exact hw₀_max ⟨⟨⟨hp_a₀, hp.1.2⟩, hp.2⟩, ⟨⟨hq_a₀, hq.1.2⟩, hq.2⟩⟩
    · push Not at hq_a₀
      have hbar := ha₀_barrier q.1 ⟨hq.1.1, hq_a₀⟩
      have h1 := huv_bound p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
      have h2 : 0 ≤ (α / 2) * ‖p.2 - q.2‖ ^ 2 := by positivity
      have h3 : 0 ≤ (β / 2) * (p.1 - q.1) ^ 2 := by positivity
      have h4 : 0 ≤ ε * (T - p.1) := mul_nonneg hε (sub_nonneg.mpr hp.1.2)
      have h5 : 0 < δ / (p.1 - t₀) := div_pos hδ (sub_pos.mpr hp.1.1)
      have hneg : doubleVarPenalty u v t₀ T α β ε δ (p, q) < 0 := by
        unfold doubleVarPenalty; linarith only [h1, h2, h3, h4, h5, hbar]
      linarith only [hneg, hdiag_pos, hmax_ge]
  · push Not at hp_a₀
    have hbar := ha₀_barrier p.1 ⟨hp.1.1, hp_a₀⟩
    have h1 := huv_bound p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
    have h2 : 0 ≤ (α / 2) * ‖p.2 - q.2‖ ^ 2 := by positivity
    have h3 : 0 ≤ (β / 2) * (p.1 - q.1) ^ 2 := by positivity
    have h4 : 0 ≤ ε * (T - p.1) := mul_nonneg hε (sub_nonneg.mpr hp.1.2)
    have h6 : 0 < δ / (q.1 - t₀) := div_pos hδ (sub_pos.mpr hq.1.1)
    have hneg : doubleVarPenalty u v t₀ T α β ε δ (p, q) < 0 := by
      unfold doubleVarPenalty; linarith only [h1, h2, h3, h4, h6, hbar]
    linarith only [hneg, hdiag_pos, hmax_ge]

private lemma contradiction_at_doubleVarPenalty_max
    {t₀ T α β ε δ R ρ_H t s : ℝ} {Ω : Set E}
    {H₁ : ℝ → E → ℝ} {H₂ : ℝ → E → E → ℝ} {u v : ℝ → E → ℝ} {x y : E}
    (hH : ∀ τ ∈ Set.Ioo t₀ T, ∀ ξ ∈ Ω, ∀ p : E, H₁ τ p ≤ H₂ τ ξ p)
    (hu_sub : IsBackwardEvolutiveHJSubsolutionOn (fun τ _ p ↦ H₁ τ p) (Set.Ioo t₀ T) Ω u)
    (hv_sup : IsBackwardEvolutiveHJSupersolutionOn H₂ (Set.Ioo t₀ T) Ω v)
    (hα : 0 < α) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (ht : t ∈ Set.Ioo t₀ T) (hx : x ∈ Ω) (hs : s ∈ Set.Ioo t₀ T) (hy : y ∈ Ω)
    (hΩ_ball : ∀ z ∈ closure Ω, ‖z‖ ≤ R)
    (huc_H : ∀ p ∈ Set.Icc t₀ T ×ˢ Metric.closedBall (0 : E) (α * (2 * R)),
      ∀ q ∈ Set.Icc t₀ T ×ˢ Metric.closedBall (0 : E) (α * (2 * R)),
      dist p q < ρ_H → dist (H₁ p.1 p.2) (H₁ q.1 q.2) < ε / 2)
    (hρ_H : 0 < ρ_H) (hts_lt : |t - s| < ρ_H)
    (hmax : ∀ p ∈ Set.Ioc t₀ T ×ˢ closure Ω, ∀ q ∈ Set.Ioc t₀ T ×ˢ closure Ω,
      doubleVarPenalty u v t₀ T α β ε δ (p, q) ≤
        doubleVarPenalty u v t₀ T α β ε δ ((t, x), (s, y))) :
    False := by
  have htx_Ioc : (t, x) ∈ Set.Ioc t₀ T ×ˢ closure Ω := ⟨Ioo_subset_Ioc_self ht, subset_closure hx⟩
  have hsy_Ioc : (s, y) ∈ Set.Ioc t₀ T ×ˢ closure Ω := ⟨Ioo_subset_Ioc_self hs, subset_closure hy⟩
  let φ₁ : ℝ → E → ℝ := fun τ ξ ↦
    u t x + (α / 2) * (‖ξ - y‖ ^ 2 - ‖x - y‖ ^ 2) +
      (β / 2) * ((τ - s) ^ 2 - (t - s) ^ 2) + ε * (t - τ) +
      δ * (1 / (τ - t₀) - 1 / (t - t₀))
  have hφ₁_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo t₀ T) Ω u φ₁ t x := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨ht, hx, by simp [φ₁], ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hm := hmax q ⟨Ioo_subset_Ioc_self hq.1, subset_closure hq.2⟩ (s, y) hsy_Ioc
    dsimp only [doubleVarPenalty, φ₁] at hm ⊢
    ring_nf at hm ⊢; linarith only [hm]
  have hsub_ineq := hu_sub t x φ₁
    (sub_test_contDiffAt (u t x) α β ε δ t₀ t s x y (sub_ne_zero.mpr ht.1.ne')) hφ₁_touch
  rw [sub_test_deriv (u t x) α β ε δ t₀ t s x y (sub_ne_zero.mpr ht.1.ne'),
    sub_test_gradient (u t x) α β ε δ t₀ t s x y] at hsub_ineq
  dsimp only at hsub_ineq
  let φ₂ : ℝ → E → ℝ := fun σ ζ ↦
    v s y - (α / 2) * (‖x - ζ‖ ^ 2 - ‖x - y‖ ^ 2) -
      (β / 2) * ((t - σ) ^ 2 - (t - s) ^ 2) -
      δ * (1 / (σ - t₀) - 1 / (s - t₀))
  have hφ₂_touch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo t₀ T) Ω v φ₂ s y := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨hs, hy, by simp [φ₂], ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hm := hmax (t, x) htx_Ioc q ⟨Ioo_subset_Ioc_self hq.1, subset_closure hq.2⟩
    dsimp only [doubleVarPenalty, φ₂] at hm ⊢
    ring_nf at hm ⊢; linarith only [hm]
  have hsup_ineq := hv_sup s y φ₂
    (sup_test_contDiffAt (v s y) α β δ t₀ t s x y (sub_ne_zero.mpr hs.1.ne')) hφ₂_touch
  rw [sup_test_deriv (v s y) α β δ t₀ t s x y (sub_ne_zero.mpr hs.1.ne'),
    sup_test_gradient (v s y) α β δ t₀ t s x y] at hsup_ineq
  have hsub' : 0 ≤ β * (t - s) - ε - δ / (t - t₀) ^ 2 + H₁ t (α • (x - y)) := hsub_ineq
  have hsup' : β * (t - s) + δ / (s - t₀) ^ 2 + H₂ s y (α • (x - y)) ≤ 0 := hsup_ineq
  have hH_le : H₁ s (α • (x - y)) ≤ H₂ s y (α • (x - y)) := hH s hs y hy (α • (x - y))
  have hp_norm : ‖α • (x - y)‖ ≤ α * (2 * R) := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add (hΩ_ball x (subset_closure hx)) (hΩ_ball y (subset_closure hy))
      _ = 2 * R := by ring
  have hp_ball : α • (x - y) ∈ Metric.closedBall (0 : E) (α * (2 * R)) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp_norm
  have hdist_H : dist (t, α • (x - y)) (s, α • (x - y)) < ρ_H := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self]
    exact max_lt hts_lt hρ_H
  have hH_diff := huc_H (t, α • (x - y)) ⟨Ioo_subset_Icc_self ht, hp_ball⟩
    (s, α • (x - y)) ⟨Ioo_subset_Icc_self hs, hp_ball⟩ hdist_H
  dsimp only at hH_diff
  have hH_upper : H₁ t (α • (x - y)) - H₁ s (α • (x - y)) < ε / 2 := (abs_lt.mp hH_diff).2
  have hδ1 : 0 ≤ δ / (t - t₀) ^ 2 := div_nonneg hδ (sq_nonneg _)
  have hδ2 : 0 ≤ δ / (s - t₀) ^ 2 := div_nonneg hδ (sq_nonneg _)
  linarith only [hε, hsub', hsup', hH_le, hH_upper, hδ1, hδ2]

end ComparisonHelpers

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Bounded-domain viscosity comparison principle (state-independent subsolution Hamiltonian)**:
let $\Omega \subseteq E$ be a bounded open subset of a finite-dimensional real inner product space,
let $t_0 < T$, let $H_1 \colon \mathbb{R} \times E \to \mathbb{R}$ be jointly continuous, and let
$H_2 \colon \mathbb{R} \times E \times E \to \mathbb{R}$ satisfy $H_1(t, p) \le H_2(t, x, p)$ on
$(t_0, T) \times \Omega \times E$. If $u, v \in C([t_0, T] \times \overline{\Omega})$ are
respectively a viscosity subsolution of $\partial_t u + H_1(t, \nabla_x u) = 0$ and a viscosity
supersolution of $\partial_t v + H_2(t, x, \nabla_x v) = 0$ on $(t_0, T) \times \Omega$ with
$u \le v$ on the backward parabolic boundary
$\{T\} \times \overline{\Omega} \cup [t_0, T] \times \partial\Omega$, then $u \le v$ everywhere
on $[t_0, T] \times \overline{\Omega}$. -/
theorem backwardEvolutiveHJ_comparison_stateIndep_left [FiniteDimensional ℝ E]
    {t₀ T : ℝ} {Ω : Set E} {H₁ : ℝ → E → ℝ} {H₂ : ℝ → E → E → ℝ} {u v : ℝ → E → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (ht : t₀ < T)
    (hH₁ : Continuous (Function.uncurry H₁))
    (hH : ∀ t ∈ Set.Ioo t₀ T, ∀ x ∈ Ω, ∀ p : E, H₁ t p ≤ H₂ t x p)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc t₀ T ×ˢ closure Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc t₀ T ×ˢ closure Ω))
    (hu_sub : IsBackwardEvolutiveHJSubsolutionOn (fun t _ p ↦ H₁ t p) (Set.Ioo t₀ T) Ω u)
    (hv_sup : IsBackwardEvolutiveHJSupersolutionOn H₂ (Set.Ioo t₀ T) Ω v)
    (hbdy : ∀ q ∈ parabolicBoundary t₀ T Ω, u q.1 q.2 ≤ v q.1 q.2) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  by_contra hviol
  obtain ⟨t₁, ht₁, x₁, hx₁, hgt₁⟩ :=
    exists_interior_strict_violation hΩ_open ht hu_cont hv_cont hbdy hviol
  let K : Set (ℝ × E) := Set.Icc t₀ T ×ˢ closure Ω
  have hK_compact : IsCompact K := isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  have hK_ne : K.Nonempty := ⟨(t₁, x₁), Ioo_subset_Icc_self ht₁, subset_closure hx₁⟩
  let η : ℝ := u t₁ x₁ - v t₁ x₁
  have hη : 0 < η := sub_pos.mpr hgt₁
  let ε : ℝ := η / (4 * (T - t₀))
  have hε : 0 < ε := div_pos hη (mul_pos (by norm_num) (sub_pos.mpr ht))
  let δ : ℝ := η * (t₁ - t₀) / 8
  have hδ : 0 < δ := div_pos (mul_pos hη (sub_pos.mpr ht₁.1)) (by norm_num)
  let μ : ℝ := η / 2
  have hμ : 0 < μ := half_pos hη
  have hε_bound : ε * (T - t₁) < η / 4 := by
    calc ε * (T - t₁) < ε * (T - t₀) := mul_lt_mul_of_pos_left (sub_lt_sub_left ht₁.1 T) hε
      _ = η / 4 := by
        dsimp only [ε]
        field_simp [sub_ne_zero.mpr ht.ne']
  have hδ_bound : δ / (t₁ - t₀) = η / 8 := by
    dsimp only [δ]
    field_simp [sub_ne_zero.mpr ht₁.1.ne']
  obtain ⟨q_u, _, hq_u⟩ := hK_compact.exists_isMaxOn hK_ne hu_cont.norm
  obtain ⟨q_v, _, hq_v⟩ := hK_compact.exists_isMaxOn hK_ne hv_cont.norm
  let M : ℝ := ‖u q_u.1 q_u.2‖ + ‖v q_v.1 q_v.2‖ + 1
  have hM : 0 < M := by positivity
  have huv_bound : ∀ p ∈ K, ∀ q ∈ K, u p.1 p.2 - v q.1 q.2 ≤ M := by
    intro p hp q hq
    have hu_le : u p.1 p.2 ≤ ‖u q_u.1 q_u.2‖ := (le_abs_self _).trans (hq_u hp)
    have hv_ge : -‖v q_v.1 q_v.2‖ ≤ v q.1 q.2 := neg_le_of_abs_le (hq_v hq)
    dsimp only [M]
    linarith only [hu_le, hv_ge]
  obtain ⟨ρ₁, hρ₁, huc_u⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hu_cont) (μ / 4) (by positivity)
  obtain ⟨ρ₂, hρ₂, huc_v⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hv_cont) (μ / 4) (by positivity)
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  let a₀ : ℝ := t₀ + min ((t₁ - t₀) / 2) (δ / (M + 1))
  have ha₀_gt : t₀ < a₀ := lt_add_of_pos_right t₀
    (lt_min (half_pos (sub_pos.mpr ht₁.1)) (div_pos hδ (by linarith only [hM])))
  have ha₀_lt_t₁ : a₀ < t₁ := by
    have hle : min ((t₁ - t₀) / 2) (δ / (M + 1)) ≤ (t₁ - t₀) / 2 := min_le_left _ _
    dsimp only [a₀]
    linarith only [hle, ht₁.1]
  have ha₀_barrier : ∀ t ∈ Set.Ioo t₀ a₀, M + 1 < δ / (t - t₀) := by
    intro t ht_mem
    have hsub_lt : t - t₀ < δ / (M + 1) := by
      have hle : min ((t₁ - t₀) / 2) (δ / (M + 1)) ≤ δ / (M + 1) := min_le_right _ _
      have ht2 := ht_mem.2
      dsimp only [a₀] at ht2
      linarith only [hle, ht2]
    rw [lt_div_iff₀ (sub_pos.mpr ht_mem.1)]
    rw [lt_div_iff₀ (by linarith only [hM] : 0 < M + 1)] at hsub_lt
    linarith only [hsub_lt]
  let α : ℝ := (2 * M + 1) / ρ ^ 2
  have hα : 0 < α := div_pos (by linarith only [hM]) (sq_pos_of_pos hρ)
  obtain ⟨R, _, hΩ_ball⟩ := hΩ_bdd.closure.exists_pos_norm_le
  have hH_comp_box : IsCompact (Set.Icc t₀ T ×ˢ Metric.closedBall (0 : E) (α * (2 * R))) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : E) (α * (2 * R)))
  obtain ⟨ρ_H, hρ_H, huc_H⟩ := Metric.uniformContinuousOn_iff.mp
    (hH_comp_box.uniformContinuousOn_of_continuous hH₁.continuousOn) (ε / 2) (half_pos hε)
  let r_min : ℝ := min ρ ρ_H
  have hr_min : 0 < r_min := lt_min hρ hρ_H
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * M + 1) / r_min ^ 2)
  let β : ℝ := (n : ℝ) + 1
  have hβ : 0 < β := by positivity
  have hβ_bound : (2 * M + 1) / r_min ^ 2 < β := by
    dsimp only [β]
    linarith only [hn]
  have hdiag_gt : μ < doubleVarPenalty u v t₀ T α β ε δ ((t₁, x₁), (t₁, x₁)) := by
    unfold doubleVarPenalty
    dsimp only [μ, η]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    linarith only [hε_bound, hδ_bound]
  obtain ⟨t, x, s, y, htx_Ioc, hsy_Ioc, hmax_ge, hmax⟩ :=
    exists_doubleVarPenalty_isMaxOn hΩ_bdd hu_cont hv_cont hα.le hβ.le hε.le hδ
      ha₀_gt ha₀_lt_t₁ ht₁.2.le (subset_closure hx₁) huv_bound ha₀_barrier (hμ.trans hdiag_gt)
  have hw₀_gt : μ < doubleVarPenalty u v t₀ T α β ε δ ((t, x), (s, y)) :=
    lt_of_lt_of_le hdiag_gt hmax_ge
  have htx_K : (t, x) ∈ K := ⟨Ioc_subset_Icc_self htx_Ioc.1, htx_Ioc.2⟩
  have hsy_K : (s, y) ∈ K := ⟨Ioc_subset_Icc_self hsy_Ioc.1, hsy_Ioc.2⟩
  have huv_ts : u t x - v s y ≤ M := huv_bound (t, x) htx_K (s, y) hsy_K
  have hw₀_unfold : μ < u t x - v s y - (α / 2) * ‖x - y‖ ^ 2 - (β / 2) * (t - s) ^ 2 -
      ε * (T - t) - δ / (t - t₀) - δ / (s - t₀) := hw₀_gt
  have h2_nn : 0 ≤ (α / 2) * ‖x - y‖ ^ 2 := by positivity
  have h3_nn : 0 ≤ (β / 2) * (t - s) ^ 2 := by positivity
  have h4_nn : 0 ≤ ε * (T - t) := mul_nonneg hε.le (sub_nonneg.mpr htx_Ioc.1.2)
  have h5_nn : 0 ≤ δ / (t - t₀) := div_nonneg hδ.le (sub_nonneg.mpr htx_K.1.1)
  have h6_nn : 0 ≤ δ / (s - t₀) := div_nonneg hδ.le (sub_nonneg.mpr hsy_K.1.1)
  have hpen_x : (α / 2) * ‖x - y‖ ^ 2 ≤ M :=
    by linarith only [hw₀_unfold, hμ, huv_ts, h3_nn, h4_nn, h5_nn, h6_nn]
  have hpen_t : (β / 2) * (t - s) ^ 2 ≤ M :=
    by linarith only [hw₀_unfold, hμ, huv_ts, h2_nn, h4_nn, h5_nn, h6_nn]
  have huv_gt_μ : μ < u t x - v s y :=
    by linarith only [hw₀_unfold, h2_nn, h3_nn, h4_nn, h5_nn, h6_nn]
  have hxy_lt_ρ : ‖x - y‖ < ρ := by
    have h1 : (2 * M + 1) / ρ ^ 2 * ‖x - y‖ ^ 2 ≤ 2 * M := by
      dsimp only [α] at hpen_x
      linarith only [hpen_x]
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hρ)] at h1
    have hmul_lt : (2 * M + 1) * ‖x - y‖ ^ 2 < (2 * M + 1) * ρ ^ 2 := by
      nlinarith only [h1, sq_nonneg ‖x - y‖, sq_pos_of_pos hρ]
    have hsq : ‖x - y‖ ^ 2 < ρ ^ 2 := lt_of_mul_lt_mul_left hmul_lt (by linarith only [hM])
    nlinarith only [hsq, norm_nonneg (x - y), hρ]
  have hts_lt_rmin : |t - s| < r_min := by
    have h2 : (2 * M + 1) / r_min ^ 2 * (t - s) ^ 2 ≤ β * (t - s) ^ 2 :=
      mul_le_mul_of_nonneg_right hβ_bound.le (sq_nonneg _)
    have h1 : (2 * M + 1) / r_min ^ 2 * (t - s) ^ 2 ≤ 2 * M := by linarith only [h2, hpen_t]
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr_min)] at h1
    have hmul_lt : (2 * M + 1) * (t - s) ^ 2 < (2 * M + 1) * r_min ^ 2 := by
      nlinarith only [h1, sq_nonneg (t - s), sq_pos_of_pos hr_min]
    have hsq : (t - s) ^ 2 < r_min ^ 2 := lt_of_mul_lt_mul_left hmul_lt (by linarith only [hM])
    have habs_sq : |t - s| ^ 2 < r_min ^ 2 := by rwa [sq_abs]
    nlinarith only [habs_sq, abs_nonneg (t - s), hr_min]
  have hdist_lt_ρ : dist (t, x) (s, y) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_lt (lt_of_lt_of_le hts_lt_rmin (min_le_left _ _)) hxy_lt_ρ
  have hu_diff_lt := huc_u (t, x) htx_K (s, y) hsy_K (lt_of_lt_of_le hdist_lt_ρ (min_le_left _ _))
  have hv_diff_lt := huc_v (t, x) htx_K (s, y) hsy_K (lt_of_lt_of_le hdist_lt_ρ (min_le_right _ _))
  have htx_not_bdy : (t, x) ∉ parabolicBoundary t₀ T Ω := by
    intro hb
    have hle := hbdy (t, x) hb
    have hv_abs := (abs_lt.mp hv_diff_lt).2
    dsimp only [Function.uncurry_def] at hle hv_abs
    linarith only [hle, hv_abs, huv_gt_μ, hμ]
  have hsy_not_bdy : (s, y) ∉ parabolicBoundary t₀ T Ω := by
    intro hb
    have hle := hbdy (s, y) hb
    have hu_abs := (abs_lt.mp hu_diff_lt).2
    dsimp only [Function.uncurry_def] at hle hu_abs
    linarith only [hle, hu_abs, huv_gt_μ, hμ]
  obtain ⟨ht_Ioo, hx_Ω⟩ := mem_Ioo_prod_of_not_mem_parabolicBoundary hΩ_open htx_Ioc.1 htx_Ioc.2
    htx_not_bdy
  obtain ⟨hs_Ioo, hy_Ω⟩ := mem_Ioo_prod_of_not_mem_parabolicBoundary hΩ_open hsy_Ioc.1 hsy_Ioc.2
    hsy_not_bdy
  exact contradiction_at_doubleVarPenalty_max hH hu_sub hv_sup hα hε hδ.le
    ht_Ioo hx_Ω hs_Ioo hy_Ω hΩ_ball huc_H hρ_H
    (lt_of_lt_of_le hts_lt_rmin (min_le_right _ _)) hmax

/-- **Bounded-domain viscosity comparison principle (state-independent supersolution Hamiltonian)**:
symmetric dual comparison theorem when $H_2(t, x, p) \le H_3(t, p)$ on
$(t_0, T) \times \Omega \times E$ with $H_3 \colon \mathbb{R} \times E \to \mathbb{R}$ jointly
continuous. -/
theorem backwardEvolutiveHJ_comparison_stateIndep_right [FiniteDimensional ℝ E]
    {t₀ T : ℝ} {Ω : Set E} {H₂ : ℝ → E → E → ℝ} {H₃ : ℝ → E → ℝ} {u v : ℝ → E → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (ht : t₀ < T)
    (hH₃ : Continuous (Function.uncurry H₃))
    (hH : ∀ t ∈ Set.Ioo t₀ T, ∀ x ∈ Ω, ∀ p : E, H₂ t x p ≤ H₃ t p)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc t₀ T ×ˢ closure Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc t₀ T ×ˢ closure Ω))
    (hu_sub : IsBackwardEvolutiveHJSubsolutionOn H₂ (Set.Ioo t₀ T) Ω u)
    (hv_sup : IsBackwardEvolutiveHJSupersolutionOn (fun t _ p ↦ H₃ t p) (Set.Ioo t₀ T) Ω v)
    (hbdy : ∀ q ∈ parabolicBoundary t₀ T Ω, u q.1 q.2 ≤ v q.1 q.2) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  have hH₃_neg : Continuous (Function.uncurry (fun t p ↦ -H₃ t (-p))) := by
    have hmap : Continuous (fun q : ℝ × E ↦ (q.1, -q.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    exact (hH₃.comp hmap).neg
  have hcomp := backwardEvolutiveHJ_comparison_stateIndep_left
    (H₁ := fun t p ↦ -H₃ t (-p)) (H₂ := fun t x p ↦ -H₂ t x (-p))
    (u := fun t x ↦ -v t x) (v := fun t x ↦ -u t x)
    hΩ_open hΩ_bdd ht hH₃_neg
    (fun t ht_mem x hx p ↦ neg_le_neg (hH t ht_mem x hx (-p)))
    hv_cont.neg hu_cont.neg
    (isBackwardEvolutiveHJSupersolutionOn_iff_neg.mp hv_sup)
    (isBackwardEvolutiveHJSubsolutionOn_iff_neg.mp hu_sub)
    (fun q hq ↦ neg_le_neg (hbdy q hq))
  intro t ht_mem x hx
  exact neg_le_neg_iff.mp (hcomp t ht_mem x hx)

end Comparison

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- Smooth time-dependent solution
$u(t, x) = \langle p_0, x \rangle - \frac{1}{2}\|p_0\|^2 t + \frac{1}{2} t^2$ of the backward
evolutionary Hamilton–Jacobi equation $\partial_t u + (\frac{1}{2}\|\nabla_x u\|^2 - t) = 0$ on
`univ ×ˢ univ` over `EuclideanSpace ℝ (Fin 1)`. -/
theorem isBackwardEvolutiveHJSolutionOn_timeQuad_fin1
    (p₀ : EuclideanSpace ℝ (Fin 1)) :
    IsBackwardEvolutiveHJSolutionOn (fun t _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 - t)
      Set.univ Set.univ
      (fun t x ↦ ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t + (1 / 2 : ℝ) * t ^ 2) := by
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t + (1 / 2 : ℝ) * t ^ 2
  have hu_cd : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.univ) := by
    have hcont : ContDiff ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          ⟪p₀, q.2⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * q.1 + (1 / 2 : ℝ) * q.1 ^ 2) :=
      (((innerSL ℝ p₀).contDiff.comp contDiff_snd).sub
        (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul (contDiff_fst.pow 2))
    exact hcont.contDiffOn
  rw [isBackwardEvolutiveHJSolutionOn_iff_classical (isOpen_univ.prod isOpen_univ) hu_cd]
  intro t₀ _ x₀ _
  have hd : deriv (fun t ↦ u t x₀) t₀ = -((1 / 2 : ℝ) * ‖p₀‖ ^ 2) + t₀ := by
    have h1 : HasDerivAt
        (fun t : ℝ ↦ ⟪p₀, x₀⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t + (1 / 2 : ℝ) * t ^ 2)
        (0 - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * 1 + (1 / 2 : ℝ) * ((2 : ℕ) * t₀ ^ (2 - 1) * 1)) t₀ :=
      ((hasDerivAt_const t₀ ⟪p₀, x₀⟫_ℝ).sub
        ((hasDerivAt_id t₀).const_mul ((1 / 2 : ℝ) * ‖p₀‖ ^ 2))).add
        (((hasDerivAt_id t₀).pow 2).const_mul (1 / 2 : ℝ))
    change deriv
      (fun t : ℝ ↦ ⟪p₀, x₀⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t + (1 / 2 : ℝ) * t ^ 2) t₀ = _
    rw [h1.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hg : gradient (u t₀) x₀ = p₀ := by
    have h1 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ⟪p₀, x⟫_ℝ - (1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t₀ + (1 / 2 : ℝ) * t₀ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) p₀) x₀ := by
      have hsub := (((innerSL ℝ p₀).hasFDerivAt (x := x₀)).sub_const
        ((1 / 2 : ℝ) * ‖p₀‖ ^ 2 * t₀)).add_const ((1 / 2 : ℝ) * t₀ ^ 2)
      refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
  rw [hd, hg]
  ring

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: on `(0, 1) × B(0, 1)`, the
comparison principle `backwardEvolutiveHJ_comparison_stateIndep_left` applies to distinct
subsolution `u(t, x) = 1 - t` and supersolution `v(t, x) = 2(1 - t)` with
$H_1(t, p) = 1 + \frac{1}{2}\|p\|^2 \le 1 + \frac{1}{2}\|p\|^2 + \|x\|^2 = H_2(t, x, p)$,
yielding `u t x ≤ v t x` on `[0, 1] × closure (ball 0 1)` with `u ≠ v`. -/
theorem exists_backwardEvolutiveHJ_comparison_fin1 :
    ∃ (u v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsBackwardEvolutiveHJSubsolutionOn
        (fun _ _ p ↦ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) u ∧
      IsBackwardEvolutiveHJSupersolutionOn
        (fun _ x p ↦ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2 + ‖x‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) v ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1), u t x ≤ v t x) ∧
      u ≠ v := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 1 - t
  let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 2 * (1 - t)
  have hu_cd1 : ContDiff ℝ 1 (Function.uncurry u) := contDiff_const.sub contDiff_fst
  have hv_cd1 : ContDiff ℝ 1 (Function.uncurry v) :=
    contDiff_const.mul (contDiff_const.sub contDiff_fst)
  have hu_sub : IsBackwardEvolutiveHJSubsolutionOn
      (fun _ _ p ↦ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2) (Set.Ioo 0 1) Ω u := by
    rw [isBackwardEvolutiveHJSubsolutionOn_iff_classical
      (isOpen_Ioo.prod Metric.isOpen_ball) hu_cd1.contDiffOn]
    intro t₀ _ x₀ _
    have hd : deriv (fun t : ℝ ↦ 1 - t) t₀ = -1 := by simp
    have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 1 - t₀) x₀ = 0 := by
      simp [gradient]
    change 0 ≤ deriv (fun t : ℝ ↦ 1 - t) t₀ +
      (1 + (1 / 2 : ℝ) * ‖gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 1 - t₀) x₀‖ ^ 2)
    rw [hd, hg]
    norm_num
  have hv_sup : IsBackwardEvolutiveHJSupersolutionOn
      (fun _ x p ↦ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2 + ‖x‖ ^ 2) (Set.Ioo 0 1) Ω v := by
    rw [isBackwardEvolutiveHJSupersolutionOn_iff_classical
      (isOpen_Ioo.prod Metric.isOpen_ball) hv_cd1.contDiffOn]
    intro t₀ _ x₀ hx₀
    have hd : deriv (fun t : ℝ ↦ 2 * (1 - t)) t₀ = -2 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (2 * (0 - 1)) t₀ :=
        ((hasDerivAt_const t₀ (1 : ℝ)).sub (hasDerivAt_id t₀)).const_mul 2
      rw [h1.deriv]
      ring
    have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 2 * (1 - t₀)) x₀ = 0 := by
      simp [gradient]
    have hx_lt : ‖x₀‖ < 1 := by
      simpa [Ω, Metric.mem_ball, dist_zero_right] using hx₀
    have hx_sq : ‖x₀‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg x₀]
    change deriv (fun t : ℝ ↦ 2 * (1 - t)) t₀ +
      (1 + (1 / 2 : ℝ) * ‖gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 2 * (1 - t₀)) x₀‖ ^ 2 +
        ‖x₀‖ ^ 2) ≤ 0
    rw [hd, hg]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    linarith
  have hcomp := backwardEvolutiveHJ_comparison_stateIndep_left
    (H₁ := fun _ p ↦ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2)
    (H₂ := fun _ x p ↦ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2 + ‖x‖ ^ 2)
    (u := u) (v := v)
    Metric.isOpen_ball Metric.isBounded_ball zero_lt_one
    (continuous_const.add (continuous_const.mul (continuous_snd.norm.pow 2)))
    (fun _ _ x _ p ↦ by linarith [sq_nonneg ‖x‖])
    hu_cd1.continuous.continuousOn hv_cd1.continuous.continuousOn
    hu_sub hv_sup
    (fun q hq ↦ by
      rw [mem_parabolicBoundary_iff] at hq
      rcases hq with ⟨ht1, _⟩ | ⟨htIcc, _⟩
      · dsimp only [u, v]
        rw [ht1]
        norm_num
      · dsimp only [u, v]
        linarith [htIcc.2])
  refine ⟨u, v, hu_sub, hv_sup, hcomp, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  dsimp only [u, v] at h0
  norm_num at h0

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 1)`: omitting the parabolic boundary inequality
allows a subsolution `u` and supersolution `v` of $\partial_t w + 1 = 0$ on `(0, 1) × B(0, 1)`
to violate `u ≤ v` on `[0, 1] × closure (ball 0 1)`. -/
theorem not_backwardEvolutiveHJ_comparison_without_boundary_fin1 :
    ∃ (u v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsBackwardEvolutiveHJSubsolutionOn (fun _ _ _ ↦ 1)
        (Set.Ioo (0 : ℝ) 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) u ∧
      IsBackwardEvolutiveHJSupersolutionOn (fun _ _ _ ↦ 1)
        (Set.Ioo (0 : ℝ) 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) v ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1), u t x ≤ v t x) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 2 - t
  let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ 1 - t
  have hu_cd1 : ContDiff ℝ 1 (Function.uncurry u) := contDiff_const.sub contDiff_fst
  have hv_cd1 : ContDiff ℝ 1 (Function.uncurry v) := contDiff_const.sub contDiff_fst
  have hu_sub : IsBackwardEvolutiveHJSubsolutionOn (fun _ _ _ ↦ 1) (Set.Ioo 0 1) Ω u := by
    rw [isBackwardEvolutiveHJSubsolutionOn_iff_classical
      (isOpen_Ioo.prod Metric.isOpen_ball) hu_cd1.contDiffOn]
    intro t₀ _ _ _
    have hd : deriv (fun t : ℝ ↦ 2 - t) t₀ = -1 := by simp
    change 0 ≤ deriv (fun t : ℝ ↦ 2 - t) t₀ + 1
    rw [hd]
    norm_num
  have hv_sup : IsBackwardEvolutiveHJSupersolutionOn (fun _ _ _ ↦ 1) (Set.Ioo 0 1) Ω v := by
    rw [isBackwardEvolutiveHJSupersolutionOn_iff_classical
      (isOpen_Ioo.prod Metric.isOpen_ball) hv_cd1.contDiffOn]
    intro t₀ _ _ _
    have hd : deriv (fun t : ℝ ↦ 1 - t) t₀ = -1 := by simp
    change deriv (fun t : ℝ ↦ 1 - t) t₀ + 1 ≤ 0
    rw [hd]
    norm_num
  refine ⟨u, v, hu_sub, hv_sup, fun h ↦ ?_⟩
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩ 0 (subset_closure (Metric.mem_ball_self zero_lt_one))
  dsimp only [u, v] at h0
  norm_num at h0

end Witnesses

end Viscosity
