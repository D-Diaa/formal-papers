module

public import PaperLib.Topology.SurfaceMappingClass.RadoTriangulation
public import PaperLib.Topology.SurfaceMappingClass.PolygonNormalization
public import PaperLib.Topology.SurfaceMappingClass.PolygonModels
public import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization

/-!
# Classification of Closed Oriented Surfaces of Positive Genus

This module assembles the Radó polygonalization (`RadoTriangulation`), cut-and-paste normal-form
classification (`PolygonNormalization`), genus-1 torus identification (`PolygonModels`), and
genus-`g ≥ 2` hyperbolic polygon model (`PolygonQuotientModel`, `HyperbolicRealization`) into a
(under standard Lean axioms) classification theorem for closed oriented topological surfaces of
positive genus.

## Main declarations

- `Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph`:
  every compact connected oriented Hausdorff topological 2-manifold `S` with
  `1 ≤ TauCeti.surfaceGenus S` is homeomorphic either to the 2-torus `Circle × Circle` or to the
  explicit hyperbolic surface model `TauCeti.UpperHalfPlane.HyperbolicSurface hg2` for some
  `g ≥ 2`.
-/

public section

namespace Homeomorph.MappingClassGroup

/-- **Classification of closed oriented surfaces of positive genus**: every compact, connected,
oriented Hausdorff topological 2-manifold `S` with `1 ≤ TauCeti.surfaceGenus S` is homeomorphic
either to the 2-torus `Circle × Circle` or to `TauCeti.UpperHalfPlane.HyperbolicSurface hg2` for
some `g ≥ 2`. -/
theorem exists_torus_or_hyperbolicSurface_homeomorph
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) :
    Nonempty (S ≃ₜ Circle × Circle) ∨
    ∃ (g : ℕ) (hg2 : 2 ≤ g),
      Nonempty (S ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg2) := by
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    exists_surfaceWord_homeomorph_of_closed_surface (S := S) (E := E) hE
  obtain ⟨g, hg1, ⟨eNorm⟩⟩ :=
    polygonQuotient_orientable_of_homologicalOrientation_of_surfaceGenus_pos
      hE ho (by omega) hw ePoly
  by_cases hg_eq : g = 1
  · subst hg_eq
    obtain ⟨eTorus⟩ := polygonQuotient_orientableWord_one_homeomorph
    exact Or.inl ⟨eNorm.trans eTorus⟩
  · have hg2 : 2 ≤ g := by omega
    have : NeZero g := ⟨by omega⟩
    let eHyp := TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
    exact Or.inr ⟨g, hg2, ⟨eNorm.trans eHyp⟩⟩

end Homeomorph.MappingClassGroup
