module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckExistence
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckPullback
public import PaperLib.Geometry.GeometricFlowsMinMax.FlowExtension

/-!
# Short-Time Smooth Existence for the Ricci Flow via the DeTurck Trick

Combining short-time smooth existence of the Ricci–DeTurck flow (`DeTurckExistence`) with
time-dependent diffeomorphism pullback along `-W(g_D, g₀)` (`DeTurckPullback`), this module
proves Hamilton–DeTurck short-time smooth existence of the Ricci flow on every compact
boundaryless smooth Riemannian manifold.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- **Hamilton–DeTurck Short-Time Smooth Existence for the Ricci Flow**: on any compact Hausdorff
boundaryless smooth manifold `M`, every smooth Riemannian metric `g₀` admits a short-time smooth
Ricci flow `g` on `[0, T)` (`T > 0`) with `g 0 = g₀`. -/
theorem exists_short_time_smooth_ricci_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ T : ℝ, 0 < T ∧
      ∃ g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        g 0 = g₀ ∧ IsSmoothRicciFlowOn g (Ico 0 T) := by
  obtain ⟨T, hT, g_D, hg_D, hg_D0, hpde⟩ := exists_short_time_smooth_ricciDeTurck g₀
  exact ⟨T, hT, isSmoothRicciFlowOn_pullback_of_ricciDeTurck hT g₀ hg_D hg_D0 hpde⟩

end TauCeti.Manifold
