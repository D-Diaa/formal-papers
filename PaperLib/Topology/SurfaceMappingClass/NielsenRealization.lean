module

public import PaperLib.Topology.SurfaceMappingClass.DeckMappingClass

import PaperLib.Topology.SurfaceMappingClass.HexagonRealization
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPants

/-!
# Nielsen Realization for Closed Hyperbolic Surfaces

This module combines the canonical hyperbolic pants decomposition
`standardPantsDecomposition hg` of `hyperbolicSurfaceGroup hg` (`g ≥ 2`) with the equivariant
hexagon realization theorem `exists_equivariant_homeomorph_of_pantsDecomposition` and the deck-group
descent criterion `surjective_toOutFundamentalGroup_hyperbolicSurface_of_forall_exists_equivariant`
to establish full surjectivity of the outer fundamental-group representation on every closed
hyperbolic surface `HyperbolicSurface hg`.

## Main results

* `TauCeti.UpperHalfPlane.exists_equivariant_homeomorph_hyperbolicSurface`: every automorphism
  `φ : MulAut (hyperbolicSurfaceGroup hg)` is realized by a `φ`-equivariant self-homeomorphism of
  `ℍ`.
* `TauCeti.UpperHalfPlane.surjective_toOutFundamentalGroup_hyperbolicSurface`: the outer
  fundamental-group representation `toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)` is
  surjective for every genus `g ≥ 2`.
-/

open scoped UpperHalfPlane MatrixGroups

namespace TauCeti.UpperHalfPlane

public section

/-- Every automorphism `φ : MulAut (hyperbolicSurfaceGroup hg)` (`g ≥ 2`) is realized by a
`φ`-equivariant self-homeomorphism of the hyperbolic upper half-plane `ℍ`. -/
theorem exists_equivariant_homeomorph_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g)
    (φ : MulAut (hyperbolicSurfaceGroup hg)) :
    ∃ fLift : ℍ ≃ₜ ℍ,
      ∀ (γ : hyperbolicSurfaceGroup hg) (z : ℍ), fLift (γ • z) = (φ γ) • fLift z :=
  exists_equivariant_homeomorph_of_pantsDecomposition (standardPantsDecomposition hg) φ

/-- **Nielsen realization (surjectivity) for closed hyperbolic surfaces**: for every genus `g ≥ 2`,
the outer fundamental-group representation on `HyperbolicSurface hg` is surjective. -/
theorem surjective_toOutFundamentalGroup_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    Function.Surjective
      (Homeomorph.MappingClassGroup.toOutFundamentalGroup (hyperbolicSurfaceBasepoint hg)) :=
  surjective_toOutFundamentalGroup_hyperbolicSurface_of_forall_exists_equivariant hg
    (exists_equivariant_homeomorph_hyperbolicSurface hg)

end

end TauCeti.UpperHalfPlane
