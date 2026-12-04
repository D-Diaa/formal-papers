/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.GrothendieckDiff
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.ProductCurry
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.RapidDecayLattice
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.RemovableSingularity
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.TorusLatticeCurry
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.VectorSchwartz
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.VectorTorusSmooth

/-!
# Vector-Valued Differentiability, Removable Singularities, and Schwartz Currying (C.5.1 Part 4)

This module is the canonical umbrella for Section C.5.1 (part 4/4) on vector-valued differentiable
functions and Schwartz spaces valued in a Hausdorff (quasi-)complete locally convex topological
`ℂ`-vector space `E`:

1. **Removable singularities in dimension `d = 1` (Lemma C.5.1.22)** (`RemovableSingularity`):
   `LocallyConvex.HasLCSDerivAt`, `LocallyConvex.IsWeaklyDiffOn`,
   `LocallyConvex.IsWeaklyContDiffOn`, `LocallyConvex.diffQuot`,
   `LocallyConvex.IsWeaklyContDiffOn.continuousOn`,
   `LocallyConvex.removable_singularity_dim_one`,
   `LocallyConvex.removable_singularity_dim_one_real`,
   `LocallyConvex.removable_singularity_dim_one_complex`.
2. **Order-`m` differentiability (Definition C.5.1.23) and Grothendieck–Schwartz weak-to-strong
   differentiability** (`GrothendieckDiff`):
   `LocallyConvex.IsLocallyLipschitzLCSOn`, `LocallyConvex.HasLCSPartialDerivAt`,
   `LocallyConvex.lcsPartialDeriv`, `LocallyConvex.IsLCSContDiffOn`,
   `LocallyConvex.IsWeaklyContDiffOnPi`,
   `LocallyConvex.grothendieck_schwartz_dim_one`,
   `LocallyConvex.grothendieck_schwartz_holomorphic`,
   `LocallyConvex.grothendieck_schwartz_partialDeriv`,
   `LocallyConvex.grothendieck_schwartz_weak_to_strong`,
   `LocallyConvex.grothendieck_schwartz_smooth`.
3. **Vector-valued Schwartz spaces `𝒮(ℝᵈ, E)`, `𝒮(𝕋ᵈ, E)`, `𝒮(ℤᵈ, E)` and Fréchet/completeness
   properties (Theorem C.5.1.30(1)–(3))** (`VectorSchwartz`, `VectorTorusSmooth`,
   `RapidDecayLattice`):
   `LocallyConvex.VectorSchwartz`, `LocallyConvex.VectorSchwartz.seminorm`,
   `LocallyConvex.VectorSchwartz.withSeminorms`, `LocallyConvex.VectorSchwartz.instCompleteSpace`,
   `LocallyConvex.VectorSchwartz.isFrechetSpace`, `LocallyConvex.VectorSchwartz.partialDerivCLM`,
   `LocallyConvex.VectorTorusSmooth`, `LocallyConvex.VectorTorusSmooth.toTorusFun`,
   `LocallyConvex.VectorTorusSmooth.seminorm`, `LocallyConvex.VectorTorusSmooth.withSeminorms`,
   `LocallyConvex.VectorTorusSmooth.instCompleteSpace`,
   `LocallyConvex.VectorTorusSmooth.isFrechetSpace`,
   `LocallyConvex.VectorTorusSmooth.partialDerivCLM`,
   `LocallyConvex.RapidDecayLattice`, `LocallyConvex.RapidDecayLattice.seminorm`,
   `LocallyConvex.RapidDecayLattice.withSeminorms`,
   `LocallyConvex.RapidDecayLattice.instCompleteSpace`,
   `LocallyConvex.RapidDecayLattice.isFrechetSpace`.
4. **Currying isomorphisms on elementary abelian Lie group products (Theorem C.5.1.30(4))**
   (`ProductCurry`, `TorusLatticeCurry`):
   - `LocallyConvex.VectorSchwartz.curryCLE`:
     `VectorSchwartz (m + n) ℂ ≃L[ℂ] VectorSchwartz m (VectorSchwartz n ℂ)`,
   - `LocallyConvex.VectorTorusSmooth.curryCLE`:
     `VectorTorusSmooth (m + n) ℂ ≃L[ℂ] VectorTorusSmooth m (VectorTorusSmooth n ℂ)`,
   - `LocallyConvex.RapidDecayLattice.curryCLE`:
     `RapidDecayLattice (m + n) ℂ ≃L[ℂ] RapidDecayLattice m (RapidDecayLattice n ℂ)`.

## Main declarations

All public declarations are re-exported from the submodules listed above, together with the
joint non-vacuity sanity check `LocallyConvex.secC_5_1P4_currying_witnesses`.

## Source correspondence

Corresponds to Section C.5.1 (part 4/4): Lemma C.5.1.22, Definition C.5.1.23, Grothendieck–Schwartz
weak-to-strong differentiability, and Theorem C.5.1.30(1)–(4).
-/

@[expose] public section

namespace LocallyConvex

/-- Joint non-vacuity check witnessing the three Theorem C.5.1.30(4) currying isomorphisms on
`(ℝ¹, ℝ¹)`, `(𝕋¹, 𝕋¹)`, and `(ℤ¹, ℤ¹)` alongside nontriviality of the Fréchet Schwartz spaces. -/
theorem secC_5_1P4_currying_witnesses :
    Nonempty (VectorSchwartz 2 ℂ ≃L[ℂ] VectorSchwartz 1 (VectorSchwartz 1 ℂ)) ∧
    Nonempty (VectorTorusSmooth 2 ℂ ≃L[ℂ] VectorTorusSmooth 1 (VectorTorusSmooth 1 ℂ)) ∧
    Nonempty (RapidDecayLattice 2 ℂ ≃L[ℂ] RapidDecayLattice 1 (RapidDecayLattice 1 ℂ)) ∧
    IsFrechetSpace ℂ (VectorSchwartz 2 ℂ) ∧
    IsFrechetSpace ℂ (VectorTorusSmooth 2 ℂ) ∧
    IsFrechetSpace ℂ (RapidDecayLattice 2 ℂ) := by
  have : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  exact ⟨⟨VectorSchwartz.curryCLE 1 1⟩, ⟨VectorTorusSmooth.curryCLE 1 1⟩,
    ⟨RapidDecayLattice.curryCLE 1 1⟩, VectorSchwartz.isFrechetSpace,
    VectorTorusSmooth.isFrechetSpace, RapidDecayLattice.isFrechetSpace⟩

end LocallyConvex
