module

public import PaperLib.Geometry.EuclideanConeSurface.ConicalMetric

/-!
# Robin Mass of Green Kernels on Conical Riemann Surfaces

This module defines the choice-free near-diagonal Robin mass relation `IsRobinMassAt` on a
Riemann surface equipped with a conformal conical metric and shows that every admissible Green
kernel realizes this relation at every regular point via its canonical Robin mass limit.

## Main definitions

- `PaperLib.ConicalSurface.IsRobinMassAt`: choice-free near-diagonal Robin mass relation asserting
  that a real number is the limit of `G(x, y) + log d(x, y) / (2π)` as `x → y`, `x ≠ y`, for some
  admissible Green kernel `G`.

## Main results

- `PaperLib.ConicalSurface.IsGreenKernel.isRobinMassAt_robinMassFrom`: every Green kernel `G`
  satisfies `IsRobinMassAt g y (robinMassFrom g G y)` at every smooth point `y ∉ g.coneSet`.
- `PaperLib.ConicalSurface.IsGreenKernel.robinMassFrom_eq_of_tendsto`: uniqueness of the
  near-diagonal Robin mass limit for a fixed Green kernel on a complex `1`-manifold.
- `PaperLib.ConicalSurface.ConicalConformalMetric.isRobinMassAt_robinMass`: canonical realization
  of `IsRobinMassAt g y (g.robinMass y)` whenever a Green kernel exists on `(X, g)`.

## References

- J. D. Fay, *Kernel Functions, Analytic Torsion, and Moduli Spaces*, Memoirs of the American
  Mathematical Society, Vol. 96, No. 464 (1992).
- J. Steiner, *A geometrical mass and its extremal properties for metrics on `S²`*, Duke Math. J.
  **129** (2005), 63--86.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace PaperLib.ConicalSurface

private theorem nhdsWithin_ne_neBot_charted {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (y : X) : (𝓝[≠] y).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  let e := chartAt ℂ y
  have hy_src : y ∈ e.source := mem_chart_source ℂ y
  have hy_tgt : e y ∈ e.target := mem_chart_target ℂ y
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e y) :=
    (e.continuousAt_symm hy_tgt).preimage_mem_nhds (by rwa [e.left_inv hy_src])
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds hy_tgt) hpre)
  let w : ℂ := e y + ((r / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ Metric.ball (e y) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos)]
    linarith
  obtain ⟨hw_tgt, hw_U⟩ := hball hw_ball
  refine ⟨e.symm w, hw_U, fun heq ↦ ?_⟩
  have hw_eq : w = e y := (e.right_inv hw_tgt).symm.trans (congrArg e heq)
  have hr0 : r / 2 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination hw_eq)
  linarith

/-- Choice-free `Prop` relation asserting that `m` is the near-diagonal Robin mass limit at `y`
for some admissible Green kernel `G` satisfying `IsGreenKernel g G`. -/
@[expose]
def IsRobinMassAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (g : ConicalConformalMetric X) (y : X) (m : ℝ) : Prop :=
  ∃ G : X → X → ℝ, IsGreenKernel g G ∧
    Tendsto (fun x : X ↦ G x y + Real.log (g.geodesicDist x y) / (2 * Real.pi))
      (𝓝[≠] y) (𝓝 m)

/-- Uniqueness of the near-diagonal Robin mass limit for a fixed Green kernel `G` at any point `y`
of a complex `1`-manifold. -/
theorem IsGreenKernel.robinMassFrom_eq_of_tendsto {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {g : ConicalConformalMetric X}
    {G : X → X → ℝ} (_hG : IsGreenKernel g G) {y : X} {m : ℝ}
    (hm : Tendsto (fun x : X ↦ G x y + Real.log (g.geodesicDist x y) / (2 * Real.pi))
      (𝓝[≠] y) (𝓝 m)) :
    robinMassFrom g G y = m := by
  have hne : (𝓝[≠] y).NeBot := nhdsWithin_ne_neBot_charted y
  exact @Filter.Tendsto.limUnder_eq _ _ _ _ _ _ hne _ hm

/-- Every `G` satisfying `IsGreenKernel g G` realizes `IsRobinMassAt g y (robinMassFrom g G y)` at
every smooth point `y ∉ g.coneSet`. -/
theorem IsGreenKernel.isRobinMassAt_robinMassFrom {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {g : ConicalConformalMetric X}
    {G : X → X → ℝ} (hG : IsGreenKernel g G) {y : X} (hy : y ∉ g.coneSet) :
    IsRobinMassAt g y (robinMassFrom g G y) := by
  obtain ⟨m, hm⟩ := hG.robin_tendsto y hy
  exact ⟨G, hG, (hG.robinMassFrom_eq_of_tendsto hm) ▸ hm⟩

/-- The canonical Robin mass `g.robinMass y` satisfies `IsRobinMassAt g y (g.robinMass y)` at every
smooth point `y ∉ g.coneSet` whenever `(X, g)` admits a Green kernel. -/
theorem ConicalConformalMetric.isRobinMassAt_robinMass {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X)
    (hex : ∃ G : X → X → ℝ, IsGreenKernel g G) {y : X} (hy : y ∉ g.coneSet) :
    IsRobinMassAt g y (g.robinMass y) :=
  (g.isGreenKernel_greenKernel_of_exists hex).isRobinMassAt_robinMassFrom hy

end PaperLib.ConicalSurface
