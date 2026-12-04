module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph

import PaperLib.Topology.SurfaceMappingClass.CellularComplex
import PaperLib.Topology.SurfaceMappingClass.PantsHyperbolic
import PaperLib.Topology.SurfaceMappingClass.TorusPants

/-!
# Proof Assembly for the Hatcher–Thurston Pants Complex Connectivity Theorem

Dispatches the classification of closed orientable topological surfaces
(`closed_orientable_surface_classification` in `CellularComplex`) into the three genus regimes:
- genus `0` (`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`): `connected_pantsGraph_sphere_two`;
- genus `1` (`Circle × Circle`): `connected_pantsGraph_torus_pure`;
- genus `g ≥ 2` (`HyperbolicSurface g hg`): `connected_pantsGraph_hyperbolicSurface`;

and transports connectivity of `pantsGraph` along each homeomorphism via `pantsGraphCongrIso`.

## Main declarations

- `TopologicalSpace.hatcher_thurston_connected_pantsGraph_proof`
-/

@[expose] public section

namespace TopologicalSpace

/-- Pure-proof under standard Lean axioms of the Hatcher–Thurston pants graph connectivity theorem
for every compact,
path-connected, Hausdorff, homologically orientable topological `2`-manifold `S`. -/
theorem hatcher_thurston_connected_pantsGraph_proof
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    (pantsGraph S).Connected := by
  rcases closed_orientable_surface_classification hE hO with hS | hT | ⟨g, hg, hH⟩
  · obtain ⟨e⟩ := hS
    exact (pantsGraphCongrIso e).connected_iff.mpr connected_pantsGraph_sphere_two
  · obtain ⟨e⟩ := hT
    exact (pantsGraphCongrIso e).connected_iff.mpr connected_pantsGraph_torus_pure
  · obtain ⟨e⟩ := hH
    exact (pantsGraphCongrIso e).connected_iff.mpr (connected_pantsGraph_hyperbolicSurface hg)

end TopologicalSpace
