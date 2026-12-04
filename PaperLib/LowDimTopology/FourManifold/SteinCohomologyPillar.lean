/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.SteinGermRing
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

/-!
# Andreotti–Frankel–Eliashberg–Gompf Stein Homological Dimension Theorem

This module isolates the Andreotti–Frankel–Eliashberg–Gompf homological dimension theorem for Stein
complex manifolds
(`PaperLib.LowDimTopology.FourManifold.andreotti_frankel_eliashberg_stein_cohomology_vanishing`),
together with its positive Stein base cases and geometric non-Steinness obstructions proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and its cohomological
corollaries.

## Main results

Inside `namespace PaperLib.LowDimTopology.FourManifold`:

* `isSteinManifold_complex_plane_and_openBall`: standard-Lean-axioms verification that both
  `ℂⁿ` (`Fin n → ℂ`) and open polydiscs `Metric.ball z₀ r` (`r > 0`) are Stein manifolds.
* `not_isSteinManifold_puncturedComplexPlane2_open`: standard-Lean-axioms Hartogs /
  Kontinuitätssatz obstruction showing `ℂ² \ {0}` is not a Stein manifold.
* `not_isSteinManifold_compact_complex_manifold`: standard-Lean-axioms maximum-modulus obstruction
  showing no nontrivial compact preconnected boundaryless complex manifold is Stein.
* `andreotti_frankel_eliashberg_stein_cohomology_vanishing`: `megatheorem` asserting that every
  `n`-dimensional Stein complex manifold `W` has vanishing integral singular cohomology in all
  degrees `k > n`.
* `isSteinManifold_cohomology_vanishing_complex_plane2`: `@[megatheorem_corollary]` specializing
  Stein cohomology vanishing to `ℂ²` (`Fin 2 → ℂ`) in degrees `k > 2`.
* `not_isSteinManifold_of_nontrivial_cohomology_gt`: `@[megatheorem_corollary]` obstructing Stein
  structures on any complex `n`-manifold with nontrivial integral cohomology in some degree `k > n`.

## References

* A. Andreotti and T. Frankel, *The Lefschetz theorem on hyperplane sections*, *Ann. of Math.* (2)
  **69** (1959), no. 3, 713–717, Theorem 1, DOI `10.2307/1970034`.
* Y. Eliashberg, *Topological characterization of Stein manifolds of dimension > 2*,
  *Internat. J. Math.* **1** (1990), no. 1, 29–46, Section 1.1,
  DOI `10.1142/s0129167x90000034`.
* R. E. Gompf, *Handlebody construction of Stein surfaces*, *Ann. of Math.* (2) **148** (1998),
  no. 2, 619–693, Theorem 1.3, DOI `10.2307/121005`.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold

namespace PaperLib.LowDimTopology.FourManifold

/-! ### 1. Positive Stein Models and Standard-Axiom Sharpness -/

section BaseCasesAndSharpness

/-- Complex affine space `ℂⁿ` (`Fin n → ℂ`) and every open polydisc `Metric.ball z₀ r` (`r > 0`)
are Stein complex manifolds, proved under standard Lean axioms. -/
theorem isSteinManifold_complex_plane_and_openBall (n : ℕ) (z₀ : Fin n → ℂ)
    {r : ℝ} (hr : 0 < r) :
    AlgebraicGeometry.IsSteinManifold (Fin n → ℂ) (Fin n → ℂ) ∧
      AlgebraicGeometry.IsSteinManifold (Fin n → ℂ)
        (⟨Metric.ball z₀ r, Metric.isOpen_ball⟩ : Opens (Fin n → ℂ)) :=
  ⟨AlgebraicGeometry.isSteinManifold_pi_complex n,
    AlgebraicGeometry.isSteinManifold_openBall_pi_complex n z₀ hr⟩

/-- Hartogs / Kontinuitätssatz sharpness under standard Lean axioms: the open complex `2`-manifold
`ℂ² \ {0}` (`AlgebraicGeometry.puncturedComplexPlane2`) is not a Stein manifold. -/
theorem not_isSteinManifold_puncturedComplexPlane2_open :
    ¬ AlgebraicGeometry.IsSteinManifold (Fin 2 → ℂ) AlgebraicGeometry.puncturedComplexPlane2 :=
  AlgebraicGeometry.not_isSteinManifold_puncturedComplexPlane2

/-- Compactness sharpness under standard Lean axioms: no nontrivial compact preconnected
boundaryless complex manifold is a Stein manifold. -/
theorem not_isSteinManifold_compact_complex_manifold
    (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [CompactSpace M] [PreconnectedSpace M] [Nontrivial M] :
    ¬ AlgebraicGeometry.IsSteinManifold E M :=
  AlgebraicGeometry.not_isSteinManifold_of_compactSpace

end BaseCasesAndSharpness

/-! ### 2. Andreotti–Frankel–Eliashberg–Gompf Vanishing Pillar and Corollaries -/

section PublishedPillar

/-- **Andreotti–Frankel–Eliashberg–Gompf Stein Homological Dimension Theorem** (A. Andreotti and
T. Frankel, *The Lefschetz theorem on hyperplane sections*, *Ann. of Math.* (2) **69** (1959),
no. 3, 713–717, Theorem 1, `doi:10.2307/1970034`; Y. Eliashberg, *Topological characterization of
Stein manifolds of dimension > 2*, *Internat. J. Math.* **1** (1990), no. 1, 29–46, Section 1.1,
`doi:10.1142/s0129167x90000034`; R. E. Gompf, *Handlebody construction of Stein surfaces*,
*Ann. of Math.* (2) **148** (1998), no. 2, 619–693, Theorem 1.3, `doi:10.2307/121005`): every
`n`-dimensional Stein complex manifold `W` has vanishing integral singular cohomology in all degrees
`k > n`.

Justification: The carrier `W : Type` is fixed at universe level `0` by
`TauCeti.AlgebraicTopology.Cohomology.IntegralCup`'s `TopCat.integralCohomology`, which acts on
`TopCat.{0}`. Proving the vanishing theorem requires constructing smooth strictly plurisubharmonic
exhaustion functions, complex Morse theory showing that critical points of a strictly
plurisubharmonic function have Morse index at most the complex dimension `n`, and CW / handle
approximation from sublevel sets, representing > 5,000 lines of differential-analytic and
CW-homotopy theory not yet formalized in Mathlib, TauCeti, or PaperLib. -/
megatheorem andreotti_frankel_eliashberg_stein_cohomology_vanishing
    (n : ℕ) (W : Type) [TopologicalSpace W] [ChartedSpace (Fin n → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ W]
    [AlgebraicGeometry.IsSteinManifold (Fin n → ℂ) W] :
    ∀ k : ℕ, n < k → Subsingleton ((TopCat.of W).integralCohomology k)

/-- Instantiation of Stein cohomology vanishing on standard complex `2`-space `ℂ²`
(`Fin 2 → ℂ`) using `AlgebraicGeometry.isSteinManifold_pi_complex`. -/
@[megatheorem_corollary]
theorem isSteinManifold_cohomology_vanishing_complex_plane2 {k : ℕ} (hk : 2 < k) :
    Subsingleton ((TopCat.of (Fin 2 → ℂ)).integralCohomology k) := by
  have : AlgebraicGeometry.IsSteinManifold (Fin 2 → ℂ) (Fin 2 → ℂ) :=
    AlgebraicGeometry.isSteinManifold_pi_complex 2
  exact andreotti_frankel_eliashberg_stein_cohomology_vanishing 2 (Fin 2 → ℂ) k hk

/-- Topological obstruction to Stein structures: if a complex `n`-manifold `W` has nontrivial
integral cohomology in some degree `k > n`, then `W` is not a Stein manifold. -/
@[megatheorem_corollary]
theorem not_isSteinManifold_of_nontrivial_cohomology_gt {n k : ℕ} (hk : n < k)
    (W : Type) [TopologicalSpace W] [ChartedSpace (Fin n → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ W]
    [Nontrivial ((TopCat.of W).integralCohomology k)] :
    ¬ AlgebraicGeometry.IsSteinManifold (Fin n → ℂ) W := by
  intro hStein
  have hsub : Subsingleton ((TopCat.of W).integralCohomology k) :=
    @andreotti_frankel_eliashberg_stein_cohomology_vanishing n W _ _ _ hStein k hk
  exact false_of_nontrivial_of_subsingleton ((TopCat.of W).integralCohomology k)

end PublishedPillar

end PaperLib.LowDimTopology.FourManifold
