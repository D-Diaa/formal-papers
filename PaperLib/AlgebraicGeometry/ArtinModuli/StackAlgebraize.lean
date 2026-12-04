module

public import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinAxioms

import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinApprox
import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinAtlas
import PaperLib.AlgebraicGeometry.ArtinModuli.FormalHull
import PaperLib.AlgebraicGeometry.ArtinModuli.VersalAlgebraize

/-!
# Artin's Representability Theorem for Algebraic Stacks (Final Assembly)

Combines the four stages of the proof of Artin's (1974) representability theorem:

1. **Stage 1 (`FormalHull`)**: Schlessinger's construction of a formal versal hull
   `StackFormalVersalHull 𝒳 x₀` at every finite-field point `x₀ ∈ 𝒳(Spec k)`.
2. **Stage 2 (`NeronDesing`, `WeierstrassLift`, `ArtinApprox`)**: Néron `p`-desingularization
   and Weierstrass inductive lifting proving Artin's approximation theorem `artinApproxProp_holds`.
3. **Stage 3 (`FilteredColimit`, `FilteredSyzygy`, `VersalAlgebraize`)**: algebraization of
   `StackFormalVersalHull 𝒳 x₀` to a formally versal family over a finite-type `ℤ`-algebra.
4. **Stages 4–5 (`ArtinAtlas`)**: openness of versality, formally smooth Zariski shrinking,
   and disjoint-union assembly of a locally finitely presented smooth atlas
   `StackSmoothAtlas 𝒳 u`.

## Main declarations

- `TauCeti.AlgebraicGeometry.artin_representability_algebraicStack_proof`
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.ArtinModuli
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)

/-- Pure-proof under standard Lean axioms of Artin's representability theorem for algebraic
stacks. -/
theorem artin_representability_algebraicStack_proof (𝒳 : SchPseudofunctor.{u})
    (hStack : SatisfiesArtinStackAxiom 𝒳) [HasAlgSpaceDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))),
      LocallyOfFinitePresentation (terminal.from U) ∧ StackSmoothAtlas 𝒳 u := by
  have : IsInGroupoids 𝒳 := hStack.2
  refine exists_lfp_stackSmoothAtlas_of_finiteField_versal 𝒳 hStack fun k _ _ x₀ ↦ ?_
  obtain ⟨V⟩ := exists_stackFormalVersalHull 𝒳 x₀
  exact exists_finiteType_versal_of_formalVersalHull 𝒳 artinApproxProp_holds V

end TauCeti.AlgebraicGeometry
