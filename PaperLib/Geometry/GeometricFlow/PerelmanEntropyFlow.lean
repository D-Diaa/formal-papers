/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckField
public import PaperLib.Geometry.GeometricFlowsMinMax.PerelmanEntropy
public import PaperLib.Geometry.GeometricFlowsMinMax.PerelmanScaling
public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
public import PaperLib.Geometry.GeometricFlowsMinMax.ShiEstimates
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckPullback
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Perelman's Entropy Functionals, Conjugate Heat Equations, and Flow Witnesses

This module develops Perelman's entropy functionals, conjugate heat equations, Ricci–DeTurck
bridges, and non-degenerate positive/negative witnesses under standard Lean axioms:

1. **Metric-family Perelman functionals**: `metricWeightedVolume`, `metricPerelmanFFunctional`,
   `metricPerelmanWFunctional`, `metricPerelmanMuFunctional`, and `metricPerelmanLambdaFunctional`
   parameterized by a smooth Riemannian metric $g$, with `WithMetric` and constant-rescaling laws.
2. **Perelman's conjugate heat equation and mass conservation**: `IsPerelmanConjugateHeatOn`,
   `IsPerelmanFHeatPotentialOn`, and `IsPerelmanConjugateHeatPotentialOn`, logarithmic equivalences
   for $u = e^{-f}$ and $u = (4\pi\tau)^{-n/2} e^{-f}$, and conservation of mass along Ricci flow.
3. **Ricci–DeTurck flow, Shi estimates, and witnesses**: `IsRicciDeTurckFlowOn`, equivalence with
   `IsSmoothRicciFlowOn` when the DeTurck field vanishes, DeTurck pullback and 3D Shi bounds, the
   shrinking Euclidean Gaussian conjugate heat solution, shrinking round sphere Ricci flow, and
   non-solvability of the conjugate heat equations by nonzero constants under nonzero scalar
   curvature.

## Main declarations

* `CurvatureFlows.metricWeightedVolume`, `CurvatureFlows.metricPerelmanFFunctional`,
  `CurvatureFlows.metricPerelmanWFunctional`, `CurvatureFlows.metricPerelmanMuFunctional`,
  `CurvatureFlows.metricPerelmanLambdaFunctional`.
* `CurvatureFlows.IsPerelmanConjugateHeatOn`, `CurvatureFlows.IsPerelmanFHeatPotentialOn`,
  `CurvatureFlows.IsPerelmanConjugateHeatPotentialOn`,
  `CurvatureFlows.isPerelmanConjugateHeatOn_exp_neg_iff`,
  `CurvatureFlows.isPerelmanConjugateHeatOn_gaussianDensity_iff`.
* `CurvatureFlows.IsSmoothRicciFlowOn.hasDerivAt_integral_of_conjugateHeat`,
  `CurvatureFlows.IsSmoothRicciFlowOn.integral_eq_const_of_conjugateHeat`,
  `CurvatureFlows.IsSmoothRicciFlowOn.isPerelmanNormalized_of_conjugateHeatPotential`.
* `CurvatureFlows.IsRicciDeTurckFlowOn`, `CurvatureFlows.shrinkingSphereMetric`,
  `CurvatureFlows.isPerelmanConjugateHeatOn_gaussian_euclidean`,
  `CurvatureFlows.isSmoothRicciFlowOn_shrinkingSphere`,
  `CurvatureFlows.not_isPerelmanConjugateHeatOn_const_shrinkingSphere`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Riemannian.Tensor Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti TauCeti.WithMetric
  Topology

namespace PaperLib.CurvatureFlows

open TauCeti TauCeti.Manifold

private theorem metricScalarCurvature_eq_bundle_scalarCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricScalarCurvature g x = g.scalarCurvature x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl),
    ContMDiffRiemannianMetric.scalarCurvature_def]

private def withMetricIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) :
    RiemannianIsometry I I (WithMetric g) M where
  toDiffeomorph := WithMetric.diffeomorph g ∞
  inner_mfderiv' y v w := by
    rw [WithMetric.coe_diffeomorph (g := g) ∞, WithMetric.inner_def, hg]

/-! ### 1. Metric-Family Perelman Functionals and Scaling Bridges -/

section MetricFunctionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- The weighted volume $\int_M e^{-f}\,dV_g$ for a smooth Riemannian metric $g$ and potential
$f : M \to \mathbb{R}$. -/
def metricWeightedVolume
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) : ℝ :=
  ∫ x, Real.exp (-f x) ∂metricRiemannianVolume I M g

/-- Definitional unfolding lemma for `CurvatureFlows.metricWeightedVolume`. -/
theorem metricWeightedVolume_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    metricWeightedVolume I M g f = ∫ x, Real.exp (-f x) ∂metricRiemannianVolume I M g := by
  rw [metricWeightedVolume]

/-- Pointwise evaluation lemma for `CurvatureFlows.metricWeightedVolume`. -/
@[simp, grind =] theorem metricWeightedVolume_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    metricWeightedVolume I M g f = ∫ x, Real.exp (-f x) ∂metricRiemannianVolume I M g := by
  rw [metricWeightedVolume_def]

variable [T2Space M]

/-- Perelman's $\mathcal{F}$-functional
$\mathcal{F}_g(f) = \int_M (R_g + |\nabla_g f|_g^2) e^{-f}\,dV_g$ parameterized explicitly by a
smooth Riemannian metric $g$. -/
def metricPerelmanFFunctional
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) : ℝ :=
  ∫ x, (metricScalarCurvature g x + metricGradNormSq g f x) * Real.exp (-f x)
    ∂metricRiemannianVolume I M g

/-- Definitional unfolding lemma for `CurvatureFlows.metricPerelmanFFunctional`. -/
theorem metricPerelmanFFunctional_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    metricPerelmanFFunctional I M g f =
      ∫ x, (metricScalarCurvature g x + metricGradNormSq g f x) * Real.exp (-f x)
        ∂metricRiemannianVolume I M g := by rw [metricPerelmanFFunctional]

/-- Pointwise evaluation lemma for `CurvatureFlows.metricPerelmanFFunctional`. -/
@[simp, grind =] theorem metricPerelmanFFunctional_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    metricPerelmanFFunctional I M g f =
      ∫ x, (metricScalarCurvature g x + metricGradNormSq g f x) * Real.exp (-f x)
        ∂metricRiemannianVolume I M g := by rw [metricPerelmanFFunctional_def]

/-- Perelman's $\mathcal{W}$-entropy functional
$\mathcal{W}_g(f, \tau) = \int_M (\tau(R_g + |\nabla_g f|_g^2) + f - n)(4\pi\tau)^{-n/2} e^{-f}\,
dV_g$ parameterized explicitly by a smooth Riemannian metric $g$. -/
def metricPerelmanWFunctional
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, (τ * (metricScalarCurvature g x + metricGradNormSq g f x) + f x -
      (Module.finrank ℝ E : ℝ)) * (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-f x) ∂metricRiemannianVolume I M g

/-- Definitional unfolding lemma for `CurvatureFlows.metricPerelmanWFunctional`. -/
theorem metricPerelmanWFunctional_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (τ : ℝ) :
    metricPerelmanWFunctional I M g f τ =
      ∫ x, (τ * (metricScalarCurvature g x + metricGradNormSq g f x) + f x -
          (Module.finrank ℝ E : ℝ)) * (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-f x) ∂metricRiemannianVolume I M g := by rw [metricPerelmanWFunctional]

/-- Pointwise evaluation lemma for `CurvatureFlows.metricPerelmanWFunctional`. -/
@[simp, grind =] theorem metricPerelmanWFunctional_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (τ : ℝ) :
    metricPerelmanWFunctional I M g f τ =
      ∫ x, (τ * (metricScalarCurvature g x + metricGradNormSq g f x) + f x -
          (Module.finrank ℝ E : ℝ)) * (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-f x) ∂metricRiemannianVolume I M g := by rw [metricPerelmanWFunctional_def]

/-- Perelman's $\mu$-functional $\mu_g(\tau)$ for a smooth Riemannian metric $g$, defined as
`perelmanMuFunctional I (WithMetric g) τ`. -/
def metricPerelmanMuFunctional
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) : ℝ :=
  perelmanMuFunctional I (WithMetric g) τ

omit [MeasurableSpace M] [BorelSpace M] in
/-- Definitional unfolding lemma for `CurvatureFlows.metricPerelmanMuFunctional`. -/
theorem metricPerelmanMuFunctional_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) :
    metricPerelmanMuFunctional I M g τ = perelmanMuFunctional I (WithMetric g) τ := by
  rw [metricPerelmanMuFunctional]

/-- Perelman's $\lambda$-functional
$\lambda(g) = \inf\{\mathcal{F}_g(f) \mid \int_M e^{-f}\,dV_g = 1\}$ over smooth integrable
potentials $f \in C^\infty(M)$. -/
def metricPerelmanLambdaFunctional
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  sInf ((fun f : M → ℝ ↦ metricPerelmanFFunctional I M g f) ''
    {f : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ f ∧
      Integrable (fun x ↦ Real.exp (-f x)) (metricRiemannianVolume I M g) ∧
      Integrable (fun x ↦ (metricScalarCurvature g x + metricGradNormSq g f x) * Real.exp (-f x))
        (metricRiemannianVolume I M g) ∧ metricWeightedVolume I M g f = 1})

/-- Definitional unfolding lemma for `CurvatureFlows.metricPerelmanLambdaFunctional`. -/
theorem metricPerelmanLambdaFunctional_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    metricPerelmanLambdaFunctional I M g =
      sInf ((fun f : M → ℝ ↦ metricPerelmanFFunctional I M g f) ''
        {f : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ f ∧
          Integrable (fun x ↦ Real.exp (-f x)) (metricRiemannianVolume I M g) ∧
          Integrable (fun x ↦ (metricScalarCurvature g x + metricGradNormSq g f x) *
            Real.exp (-f x)) (metricRiemannianVolume I M g) ∧
          metricWeightedVolume I M g f = 1}) := by rw [metricPerelmanLambdaFunctional]

variable {I M}

omit [T2Space M] in
private theorem integral_withMetric_eq_metricRiemannianVolume
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (φ : M → ℝ) :
    (∫ x : WithMetric g, φ x.ofWithMetric ∂riemannianVolume I (WithMetric g)) =
      ∫ x : M, φ x ∂metricRiemannianVolume I M g := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [WithMetric.integral_comp_ofWithMetric g φ,
    metricRiemannianVolume_eq_riemannianVolume g (fun _ _ _ ↦ rfl)]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem metricScalarCurvature_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : WithMetric g) :
    metricScalarCurvature g x.ofWithMetric =
      (leviCivitaConnection I (WithMetric g)).scalarCurvature x := by
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let Φ := withMetricIso g (fun _ _ _ ↦ rfl)
  rw [metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl),
    ← Φ.isLocalRiemannianIsometry.scalarCurvature_map x]
  change (leviCivitaConnection I M).scalarCurvature x.ofWithMetric =
    (leviCivitaConnection I M).scalarCurvature ((WithMetric.diffeomorph g ∞) x)
  rw [congrFun (WithMetric.coe_diffeomorph (g := g) ∞) x]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] in
private theorem metricGradNormSq_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : WithMetric g) :
    metricGradNormSq g f x.ofWithMetric =
      ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ ^ 2 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let Φ := withMetricIso g (fun _ _ _ ↦ rfl)
  have hnorm := norm_mgradient_comp_isometry Φ f x
  have hΦ : (⇑Φ : WithMetric g → M) = WithMetric.ofWithMetric :=
    WithMetric.coe_diffeomorph (g := g) ∞
  rw [hΦ] at hnorm
  rw [metricGradNormSq_eq_norm_sq g (fun _ _ _ ↦ rfl), ← hnorm]

omit [T2Space M] in
/-- Exact equality between `metricWeightedVolume` and `weightedVolume` on `WithMetric g`. -/
theorem metricWeightedVolume_eq_weightedVolume
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    metricWeightedVolume I M g f =
      weightedVolume I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) := by
  rw [metricWeightedVolume_def, weightedVolume_def,
    ← integral_withMetric_eq_metricRiemannianVolume g (fun x ↦ Real.exp (-f x))]; rfl

omit [T2Space M] in
/-- Positivity of `metricWeightedVolume` for a continuous potential on a compact nonempty
manifold. -/
theorem metricWeightedVolume_pos [CompactSpace M] [Nonempty M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : Continuous f) : 0 < metricWeightedVolume I M g f := by
  rw [metricWeightedVolume_eq_weightedVolume]
  let _ : CompactSpace (WithMetric g) := (WithMetric.homeomorph g).symm.compactSpace
  let _ : Nonempty (WithMetric g) := ⟨WithMetric.toWithMetric g (Classical.arbitrary M)⟩
  exact weightedVolume_pos_of_compactSpace (hf.comp WithMetric.continuous_ofWithMetric)

omit [T2Space M] in
/-- Shifting a potential by a constant scales `metricWeightedVolume` by $e^{-c}$. -/
theorem metricWeightedVolume_add_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (c : ℝ) :
    metricWeightedVolume I M g (fun x ↦ f x + c) =
      Real.exp (-c) * metricWeightedVolume I M g f := by
  rw [metricWeightedVolume_eq_weightedVolume, metricWeightedVolume_eq_weightedVolume]
  exact weightedVolume_add_const I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) c

/-- Exact equality between `metricPerelmanFFunctional` and `perelmanFFunctional` on
`WithMetric g`. -/
theorem metricPerelmanFFunctional_eq_perelmanFFunctional
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    metricPerelmanFFunctional I M g f =
      perelmanFFunctional I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) := by
  rw [metricPerelmanFFunctional_def, perelmanFFunctional_eq_integral,
    ← integral_withMetric_eq_metricRiemannianVolume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Function.comp_apply]
  rw [metricScalarCurvature_eq_withMetric, metricGradNormSq_eq_withMetric]

/-- Exact equality between `metricPerelmanWFunctional` and `perelmanWFunctional` on
`WithMetric g`. -/
theorem metricPerelmanWFunctional_eq_perelmanWFunctional
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (τ : ℝ) :
    metricPerelmanWFunctional I M g f τ =
      perelmanWFunctional I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ := by
  rw [metricPerelmanWFunctional_def, perelmanWFunctional_def,
    ← integral_withMetric_eq_metricRiemannianVolume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); rw [perelmanWDensity_def]
  dsimp only [Function.comp_apply]
  rw [metricScalarCurvature_eq_withMetric, metricGradNormSq_eq_withMetric]

/-- Shifting a potential by a constant scales `metricPerelmanFFunctional` by $e^{-c}$. -/
theorem metricPerelmanFFunctional_add_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (c : ℝ) :
    metricPerelmanFFunctional I M g (fun x ↦ f x + c) =
      Real.exp (-c) * metricPerelmanFFunctional I M g f := by
  rw [metricPerelmanFFunctional_eq_perelmanFFunctional,
    metricPerelmanFFunctional_eq_perelmanFFunctional]
  exact perelmanFFunctional_add_const I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) c

/-- Constant positive metric rescaling $g \mapsto c g$ scales `metricPerelmanFFunctional` by
$c^{n/2 - 1}$. -/
theorem metricPerelmanFFunctional_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (f : M → ℝ) :
    metricPerelmanFFunctional I M (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) f =
      c ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * metricPerelmanFFunctional I M g f := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let ψ : M → ℝ := fun y ↦ ((leviCivitaConnection I (WithMetric g')).scalarCurvature
    (WithMetric.toWithMetric g' y) + ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ)
      (WithMetric.toWithMetric g' y)‖ ^ 2) * Real.exp (-f y)
  have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (f := fun _ ↦ c)
    (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) ψ
  rw [metricPerelmanFFunctional_eq_perelmanFFunctional,
    metricPerelmanFFunctional_eq_perelmanFFunctional,
    perelmanFFunctional_eq_integral, perelmanFFunctional_eq_integral]
  change (∫ x : WithMetric g', ψ x.ofWithMetric ∂riemannianVolume I (WithMetric g')) = _
  rw [hvol, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hscal : (leviCivitaConnection I (WithMetric g')).scalarCurvature
        (WithMetric.toWithMetric g' x.ofWithMetric) =
      c⁻¹ * (leviCivitaConnection I (WithMetric g)).scalarCurvature x := by
    rw [← metricScalarCurvature_eq_withMetric, ← metricScalarCurvature_eq_withMetric,
      WithMetric.ofWithMetric_toWithMetric, metricScalarCurvature_eq_bundle_scalarCurvature g',
      metricScalarCurvature_eq_bundle_scalarCurvature g]
    exact g.scalarCurvature_rescale_const hc x.ofWithMetric
  have hgrad : ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ)
        (WithMetric.toWithMetric g' x.ofWithMetric)‖ ^ 2 =
      c⁻¹ * ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact WithMetric.inner_mgradient_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) f f x.ofWithMetric
  simp only [ψ, smul_eq_mul, Function.comp_apply, hscal, hgrad]
  rw [Real.rpow_sub hc, Real.rpow_one]; ring

/-- Parabolic homothety invariance of `metricPerelmanWFunctional`:
$\mathcal{W}_{c g}(f, c \tau) = \mathcal{W}_g(f, \tau)$ for $c, \tau > 0$. -/
theorem metricPerelmanWFunctional_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (f : M → ℝ) :
    metricPerelmanWFunctional I M (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) f (c * τ) =
      metricPerelmanWFunctional I M g f τ := by
  rw [metricPerelmanWFunctional_eq_perelmanWFunctional,
    metricPerelmanWFunctional_eq_perelmanWFunctional]
  exact perelmanWFunctional_rescale_const g hc hτ f

/-- Variational `sInf` characterization of `metricPerelmanMuFunctional` in terms of
`metricPerelmanWFunctional`. -/
theorem metricPerelmanMuFunctional_eq_sInf
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) :
    metricPerelmanMuFunctional I M g τ =
      sInf ((fun f : M → ℝ ↦ metricPerelmanWFunctional I M g f τ) ''
        {f : M → ℝ | IsPerelmanNormalized I (WithMetric g) (f ∘ WithMetric.ofWithMetric) τ}) := by
  rw [metricPerelmanMuFunctional_def, perelmanMuFunctional_def]; congr 1; ext val; constructor
  · rintro ⟨f', hf', rfl⟩; refine ⟨f' ∘ WithMetric.toWithMetric g, hf', ?_⟩
    dsimp only; rw [metricPerelmanWFunctional_eq_perelmanWFunctional]; rfl
  · rintro ⟨f, hf, rfl⟩; exact ⟨f ∘ WithMetric.ofWithMetric, hf,
      (metricPerelmanWFunctional_eq_perelmanWFunctional g f τ).symm⟩

/-- Upper bound on `metricPerelmanMuFunctional` by any normalized test potential. -/
theorem metricPerelmanMuFunctional_le
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {τ : ℝ}
    (hf : IsPerelmanNormalized I (WithMetric g) (f ∘ WithMetric.ofWithMetric) τ)
    (hbdd : BddBelow ((fun u : WithMetric g → ℝ ↦ perelmanWFunctional I u τ) ''
      {u : WithMetric g → ℝ | IsPerelmanNormalized I (WithMetric g) u τ})) :
    metricPerelmanMuFunctional I M g τ ≤ metricPerelmanWFunctional I M g f τ := by
  rw [metricPerelmanMuFunctional_def, metricPerelmanWFunctional_eq_perelmanWFunctional]
  exact perelmanMuFunctional_le hf hbdd

omit [MeasurableSpace M] [BorelSpace M] in
/-- Parabolic homothety invariance of `metricPerelmanMuFunctional`:
$\mu_{c g}(c \tau) = \mu_g(\tau)$ for $c, \tau > 0$. -/
theorem metricPerelmanMuFunctional_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    metricPerelmanMuFunctional I M (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) (c * τ) =
      metricPerelmanMuFunctional I M g τ := by
  rw [metricPerelmanMuFunctional_def, metricPerelmanMuFunctional_def]
  exact perelmanMuFunctional_rescale_const g hc hτ

/-- Upper bound on `metricPerelmanLambdaFunctional` by any smooth unit-mass test potential. -/
theorem metricPerelmanLambdaFunctional_le
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hint₁ : Integrable (fun x ↦ Real.exp (-f x)) (metricRiemannianVolume I M g))
    (hint₂ : Integrable
      (fun x ↦ (metricScalarCurvature g x + metricGradNormSq g f x) * Real.exp (-f x))
      (metricRiemannianVolume I M g))
    (hvol : metricWeightedVolume I M g f = 1)
    (hbdd : BddBelow ((fun u : M → ℝ ↦ metricPerelmanFFunctional I M g u) ''
      {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧
        Integrable (fun x ↦ Real.exp (-u x)) (metricRiemannianVolume I M g) ∧
        Integrable
          (fun x ↦ (metricScalarCurvature g x + metricGradNormSq g u x) * Real.exp (-u x))
          (metricRiemannianVolume I M g) ∧ metricWeightedVolume I M g u = 1})) :
    metricPerelmanLambdaFunctional I M g ≤ metricPerelmanFFunctional I M g f :=
  csInf_le hbdd ⟨f, ⟨hf, hint₁, hint₂, hvol⟩, rfl⟩

end MetricFunctionals

/-! ### 2. Perelman's Conjugate Heat Equation and Mass Conservation -/

section ConjugateHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiffOn_exp_comp {S : Set (ℝ × M)} {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φ S) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ Real.exp (φ q)) S :=
  (contMDiff_iff_contDiff.mpr Real.contDiff_exp).comp_contMDiffOn hφ

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiffOn_log_comp {S : Set (ℝ × M)} {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φ S) (hne : ∀ q ∈ S, φ q ≠ 0) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ Real.log (φ q)) S :=
  fun q hq ↦ (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (hne q hq)))
    |>.comp_contMDiffWithinAt q (hφ q hq)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiff_slice_of_prod {S : Set ℝ} {φ : ℝ → M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry φ) (S ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ S) : ContMDiff I 𝓘(ℝ) ∞ (φ t) :=
  contMDiffOn_univ.mp (hφ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn
    fun x _ ↦ ⟨ht, mem_univ x⟩)

/-- A jointly $C^\infty$ function $u : \mathbb{R} \to M \to \mathbb{R}$ solves **Perelman's
conjugate heat equation** along a metric family $g$ on $s \subseteq \mathbb{R}$ if
$\partial_t u = -\Delta_{g(t)} u + R_{g(t)} u$ on $s \times M$. -/
structure IsPerelmanConjugateHeatOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (u : ℝ → M → ℝ) (s : Set ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (s ×ˢ Set.univ)
  pde : ∀ t ∈ s, ∀ x : M,
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun r ↦ u r x)
      (-laplaceBeltrami I (u t) x + metricScalarCurvature (g t) x * u t x) t

/-- Characterization of `IsPerelmanConjugateHeatOn`. -/
theorem isPerelmanConjugateHeatOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {u : ℝ → M → ℝ} {s : Set ℝ} :
    IsPerelmanConjugateHeatOn g u s ↔
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (s ×ˢ Set.univ) ∧ ∀ t ∈ s, ∀ x : M,
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        HasDerivAt (fun r ↦ u r x)
          (-laplaceBeltrami I (u t) x + metricScalarCurvature (g t) x * u t x) t :=
  ⟨fun h ↦ ⟨h.smooth, h.pde⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Restriction of a conjugate heat solution to a smaller time set. -/
theorem IsPerelmanConjugateHeatOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {u : ℝ → M → ℝ} {s s' : Set ℝ} (hu : IsPerelmanConjugateHeatOn g u s) (hsub : s' ⊆ s) :
    IsPerelmanConjugateHeatOn g u s' :=
  ⟨hu.smooth.mono (prod_mono hsub Subset.rfl), fun t ht ↦ hu.pde t (hsub ht)⟩

/-- Spatial smoothness of time slices of a conjugate heat solution. -/
theorem IsPerelmanConjugateHeatOn.contMDiff_slice
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {u : ℝ → M → ℝ} {s : Set ℝ} (hu : IsPerelmanConjugateHeatOn g u s)
    {t : ℝ} (ht : t ∈ s) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
  contMDiff_slice_of_prod hu.smooth ht

/-- A jointly $C^\infty$ potential $f : \mathbb{R} \to M \to \mathbb{R}$ solves **Perelman's
$\mathcal{F}$-conjugate heat potential equation** along $g$ on $s$ if
$\partial_t f = -\Delta_{g(t)} f + |\nabla_{g(t)} f|_{g(t)}^2 - R_{g(t)}$. -/
structure IsPerelmanFHeatPotentialOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : ℝ → M → ℝ) (s : Set ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (s ×ˢ Set.univ)
  pde : ∀ t ∈ s, ∀ x : M,
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun r ↦ f r x) (-laplaceBeltrami I (f t) x +
      metricGradNormSq (g t) (f t) x - metricScalarCurvature (g t) x) t

/-- Characterization of `IsPerelmanFHeatPotentialOn`. -/
theorem isPerelmanFHeatPotentialOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {s : Set ℝ} :
    IsPerelmanFHeatPotentialOn g f s ↔
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (s ×ˢ Set.univ) ∧ ∀ t ∈ s, ∀ x : M,
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        HasDerivAt (fun r ↦ f r x) (-laplaceBeltrami I (f t) x +
          metricGradNormSq (g t) (f t) x - metricScalarCurvature (g t) x) t :=
  ⟨fun h ↦ ⟨h.smooth, h.pde⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Restriction of an $\mathcal{F}$-conjugate heat potential to a smaller time set. -/
theorem IsPerelmanFHeatPotentialOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {s s' : Set ℝ} (hf : IsPerelmanFHeatPotentialOn g f s) (hsub : s' ⊆ s) :
    IsPerelmanFHeatPotentialOn g f s' :=
  ⟨hf.smooth.mono (prod_mono hsub Subset.rfl), fun t ht ↦ hf.pde t (hsub ht)⟩

/-- Spatial smoothness of time slices of an $\mathcal{F}$-conjugate heat potential. -/
theorem IsPerelmanFHeatPotentialOn.contMDiff_slice
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {s : Set ℝ} (hf : IsPerelmanFHeatPotentialOn g f s)
    {t : ℝ} (ht : t ∈ s) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
  contMDiff_slice_of_prod hf.smooth ht

/-- A pair $(f, \tau)$ solves **Perelman's $\mathcal{W}$-conjugate heat potential system** along
$g$ on $s$ if $\tau > 0$, $\tau' = -1$, and
$\partial_t f = -\Delta_{g(t)} f + |\nabla_{g(t)} f|_{g(t)}^2 - R_{g(t)} + \frac{n}{2\tau}$. -/
structure IsPerelmanConjugateHeatPotentialOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : ℝ → M → ℝ) (τ : ℝ → ℝ) (s : Set ℝ) : Prop where
  smooth_f : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (s ×ˢ Set.univ)
  smooth_tau : ContDiffOn ℝ ∞ τ s
  tau_pos : ∀ t ∈ s, 0 < τ t
  tau_deriv : ∀ t ∈ s, HasDerivAt τ (-1) t
  pde : ∀ t ∈ s, ∀ x : M,
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun r ↦ f r x) (-laplaceBeltrami I (f t) x + metricGradNormSq (g t) (f t) x -
      metricScalarCurvature (g t) x + (Module.finrank ℝ E : ℝ) / (2 * τ t)) t

/-- Characterization of `IsPerelmanConjugateHeatPotentialOn`. -/
theorem isPerelmanConjugateHeatPotentialOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {τ : ℝ → ℝ} {s : Set ℝ} :
    IsPerelmanConjugateHeatPotentialOn g f τ s ↔
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (s ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ τ s ∧
        (∀ t ∈ s, 0 < τ t) ∧ (∀ t ∈ s, HasDerivAt τ (-1) t) ∧ ∀ t ∈ s, ∀ x : M,
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          HasDerivAt (fun r ↦ f r x) (-laplaceBeltrami I (f t) x + metricGradNormSq (g t) (f t) x -
            metricScalarCurvature (g t) x + (Module.finrank ℝ E : ℝ) / (2 * τ t)) t :=
  ⟨fun h ↦ ⟨h.smooth_f, h.smooth_tau, h.tau_pos, h.tau_deriv, h.pde⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Restriction of a $\mathcal{W}$-conjugate heat potential to a smaller time set. -/
theorem IsPerelmanConjugateHeatPotentialOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {τ : ℝ → ℝ} {s s' : Set ℝ}
    (hf : IsPerelmanConjugateHeatPotentialOn g f τ s) (hsub : s' ⊆ s) :
    IsPerelmanConjugateHeatPotentialOn g f τ s' :=
  ⟨hf.smooth_f.mono (prod_mono hsub Subset.rfl), hf.smooth_tau.mono hsub,
    fun t ht ↦ hf.tau_pos t (hsub ht), fun t ht ↦ hf.tau_deriv t (hsub ht),
    fun t ht ↦ hf.pde t (hsub ht)⟩

/-- Spatial smoothness of time slices of a $\mathcal{W}$-conjugate heat potential. -/
theorem IsPerelmanConjugateHeatPotentialOn.contMDiff_slice
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {τ : ℝ → ℝ} {s : Set ℝ}
    (hf : IsPerelmanConjugateHeatPotentialOn g f τ s) {t : ℝ} (ht : t ∈ s) :
    ContMDiff I 𝓘(ℝ) ∞ (f t) :=
  contMDiff_slice_of_prod hf.smooth_f ht

omit [T2Space M] in
private theorem laplaceBeltrami_exp_neg
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (x : M) :
    laplaceBeltrami I (fun y ↦ Real.exp (-φ y)) x =
      (-laplaceBeltrami I φ x + ‖mgradient I φ x‖ ^ 2) * Real.exp (-φ x) := by
  have hd1 (s : ℝ) : deriv (Real.exp ∘ fun p ↦ -p) s = -Real.exp (-s) := by
    simpa [Function.comp_def] using (hasDerivAt_neg s).exp.deriv
  have hd2 (s : ℝ) : deriv (deriv (Real.exp ∘ fun p ↦ -p)) s = Real.exp (-s) := by
    rw [show deriv (Real.exp ∘ fun p ↦ -p) = fun r ↦ -Real.exp (-r) from funext hd1]
    simpa using ((hasDerivAt_neg s).exp.neg).deriv
  change laplaceBeltrami I ((Real.exp ∘ fun p ↦ -p) ∘ φ) x = _
  rw [laplaceBeltrami_comp (I := I) isOpen_univ (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    hφ (fun _ ↦ mem_univ _) x, hd1, hd2]; ring

/-- Equivalence between Perelman's conjugate heat equation for $u = e^{-f}$ and the
$\mathcal{F}$-conjugate heat potential equation for $f$. -/
theorem isPerelmanConjugateHeatOn_exp_neg_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {s : Set ℝ} :
    IsPerelmanConjugateHeatOn g (fun t x ↦ Real.exp (-f t x)) s ↔
      IsPerelmanFHeatPotentialOn g f s := by
  constructor
  · intro hu
    have hf_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (s ×ˢ Set.univ) :=
      ((contMDiffOn_log_comp hu.smooth fun q _ ↦ (Real.exp_pos _).ne').neg).congr
        fun q _ ↦ by simp [uncurry]
    refine ⟨hf_sm, fun t ht x ↦ ?_⟩; dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (g t)
    refine (((hu.pde t ht x).log (Real.exp_pos _).ne').neg.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp)).congr_deriv ?_
    rw [laplaceBeltrami_exp_neg (I := I) ((contMDiff_slice_of_prod hf_sm ht).of_le (by simp)) x,
      metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl)]
    have hexp : Real.exp (-f t x) ≠ 0 := (Real.exp_pos _).ne'; field_simp [hexp]; ring
  · intro hf
    refine ⟨contMDiffOn_exp_comp hf.smooth.neg, fun t ht x ↦ ?_⟩; dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (g t)
    refine ((hf.pde t ht x).neg.exp).congr_deriv ?_
    rw [laplaceBeltrami_exp_neg (I := I) ((hf.contMDiff_slice ht).of_le (by simp)) x,
      metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl)]
    simp only [Pi.neg_apply]; ring

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiffOn_log_scale {τ : ℝ → ℝ} {s : Set ℝ} (c : ℝ)
    (hτ : ContDiffOn ℝ ∞ τ s) (hpos : ∀ t ∈ s, 0 < τ t) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ c * Real.log (4 * Real.pi * τ q.1)) (s ×ˢ Set.univ) :=
  contMDiffOn_const.mul (contMDiffOn_log_comp (contMDiffOn_const.mul
    ((contMDiffOn_iff_contDiffOn.mpr hτ).comp contMDiffOn_fst fun q hq ↦ hq.1))
    fun q hq ↦ by have := hpos q.1 hq.1; positivity)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem hasDerivAt_log_scale {τ : ℝ → ℝ} (c : ℝ) {t : ℝ}
    (ht : 0 < τ t) (hd : HasDerivAt τ (-1) t) :
    HasDerivAt (fun r ↦ c * Real.log (4 * Real.pi * τ r)) (-(c / τ t)) t := by
  have h4π : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ((hd.const_mul (4 * Real.pi)).log (by positivity) |>.const_mul c).congr_deriv ?_
  field_simp [h4π, ht.ne']

omit [T2Space M] in
private theorem laplaceBeltrami_add_const
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (c : ℝ) (x : M) :
    laplaceBeltrami I (fun y ↦ φ y + c) x = laplaceBeltrami I φ x := by
  change laplaceBeltrami I (φ + fun _ ↦ c) x = _
  rw [laplaceBeltrami_add I hφ contMDiff_const x, laplaceBeltrami_const, add_zero]

/-- Shifting a $\mathcal{W}$-conjugate heat potential $(f, \tau)$ by $\frac{n}{2}\log(4\pi\tau)$
yields an $\mathcal{F}$-conjugate heat potential with density $e^{-f_{\mathrm{eff}}} =
(4\pi\tau)^{-n/2} e^{-f}$. -/
theorem IsPerelmanConjugateHeatPotentialOn.toFHeatPotential
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {τ : ℝ → ℝ} {s : Set ℝ}
    (hf : IsPerelmanConjugateHeatPotentialOn g f τ s) :
    IsPerelmanFHeatPotentialOn g
      (fun t x ↦ f t x + (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ t)) s := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  refine ⟨hf.smooth_f.add (contMDiffOn_log_scale (n / 2) hf.smooth_tau hf.tau_pos),
    fun t ht x ↦ ?_⟩; dsimp only
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle (g t)
  refine ((hf.pde t ht x).add (hasDerivAt_log_scale (n / 2) (hf.tau_pos t ht)
    (hf.tau_deriv t ht))).congr_deriv ?_
  rw [laplaceBeltrami_add_const (I := I) ((hf.contMDiff_slice ht).of_le (by simp)) _ x,
    metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl),
    metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl), mgradient_add_const]; ring

/-- Equivalence between Perelman's conjugate heat equation for the Gaussian-scaled density
$u(t, x) = (4\pi\tau(t))^{-n/2} e^{-f(t, x)}$ and the $\mathcal{W}$-conjugate heat potential
system for $(f, \tau)$. -/
theorem isPerelmanConjugateHeatOn_gaussianDensity_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {f : ℝ → M → ℝ} {τ : ℝ → ℝ} {s : Set ℝ}
    (hτ_sm : ContDiffOn ℝ ∞ τ s) (hτ_pos : ∀ t ∈ s, 0 < τ t)
    (hτ_deriv : ∀ t ∈ s, HasDerivAt τ (-1) t) :
    IsPerelmanConjugateHeatOn g
        (fun t x ↦ (4 * Real.pi * τ t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f t x)) s ↔
      IsPerelmanConjugateHeatPotentialOn g f τ s := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  let feff : ℝ → M → ℝ := fun t x ↦ f t x + n / 2 * Real.log (4 * Real.pi * τ t)
  have hdens : ∀ t, 0 < τ t → ∀ x : M,
      (4 * Real.pi * τ t) ^ (-n / 2) * Real.exp (-f t x) = Real.exp (-feff t x) :=
    fun t ht x ↦ by
      dsimp only [feff]; rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; congr 1; ring
  have hev : ∀ t ∈ s, ∀ x : M, (fun r ↦ (4 * Real.pi * τ r) ^ (-n / 2) * Real.exp (-f r x))
      =ᶠ[𝓝 t] fun r ↦ Real.exp (-feff r x) := fun t ht x ↦ by
    filter_upwards [(hτ_deriv t ht).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (hτ_pos t ht))] with r hr using hdens r hr x
  refine ⟨fun hu ↦ ?_, fun hf ↦ ?_⟩
  · have hfeff := isPerelmanConjugateHeatOn_exp_neg_iff.mp
      ⟨hu.smooth.congr fun q hq ↦ (hdens q.1 (hτ_pos q.1 hq.1) q.2).symm, fun t ht x ↦ by
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        refine ((hu.pde t ht x).congr_of_eventuallyEq (hev t ht x).symm).congr_deriv ?_
        rw [show (fun y ↦ Real.exp (-feff t y)) = _ from
          funext fun y ↦ (hdens t (hτ_pos t ht) y).symm, hdens t (hτ_pos t ht) x]⟩
    have hf_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (s ×ˢ Set.univ) :=
      (hfeff.smooth.sub (contMDiffOn_log_scale (n / 2) hτ_sm hτ_pos)).congr
        fun q _ ↦ by simp [uncurry, feff]
    refine ⟨hf_sm, hτ_sm, hτ_pos, hτ_deriv, fun t ht x ↦ ?_⟩; dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (g t)
    refine (((hfeff.pde t ht x).sub (hasDerivAt_log_scale (n / 2) (hτ_pos t ht)
      (hτ_deriv t ht))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [feff]))
      |>.congr_deriv ?_
    rw [show feff t = fun y ↦ f t y + n / 2 * Real.log (4 * Real.pi * τ t) from rfl,
      laplaceBeltrami_add_const (I := I) ((contMDiff_slice_of_prod hf_sm ht).of_le (by simp)) _ x,
      metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl),
      metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl), mgradient_add_const]; ring
  · have hu_eff := isPerelmanConjugateHeatOn_exp_neg_iff.mpr hf.toFHeatPotential
    refine ⟨hu_eff.smooth.congr fun q hq ↦ hdens q.1 (hτ_pos q.1 hq.1) q.2, fun t ht x ↦ ?_⟩
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    refine ((hu_eff.pde t ht x).congr_of_eventuallyEq (hev t ht x)).congr_deriv ?_
    rw [show (fun y ↦ (4 * Real.pi * τ t) ^ (-n / 2) * Real.exp (-f t y)) =
      fun y ↦ Real.exp (-feff t y) from funext (hdens t (hτ_pos t ht)), hdens t (hτ_pos t ht) x]

section MassConservation

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Mass conservation for Perelman's conjugate heat equation (differential form)**:
along a smooth Ricci flow on a compact boundaryless manifold,
$\frac{d}{dt} \int_M u(t, x)\,dV_{g(t)} = 0$. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_integral_of_conjugateHeat
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {u : ℝ → M → ℝ} (hu : IsPerelmanConjugateHeatOn g u U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun r ↦ ∫ x, u r x ∂metricRiemannianVolume I M (g r)) 0 t := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle (g t)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle (g t).toContinuousRiemannianMetric
  refine (hg.hasDerivAt_integral hU ht hu.smooth fun y ↦ hu.pde t ht y).congr_deriv ?_
  rw [metricRiemannianVolume_eq_riemannianVolume (g t) (fun _ _ _ ↦ rfl),
    show (fun x ↦ (-laplaceBeltrami I (u t) x + metricScalarCurvature (g t) x * u t x -
        u t x * metricScalarCurvature (g t) x)) = fun x ↦ -laplaceBeltrami I (u t) x from
      funext fun x ↦ by ring,
    integral_neg, integral_laplaceBeltrami_eq_zero ((hu.contMDiff_slice ht).of_le (by simp))
      (HasCompactSupport.of_compactSpace _), neg_zero]

/-- **Conservation of total integral for conjugate heat solutions** on any closed subinterval
$[t_0, t_1] \subseteq U$ (or $[t_1, t_0] \subseteq U$). -/
theorem IsSmoothRicciFlowOn.integral_eq_const_of_conjugateHeat
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {u : ℝ → M → ℝ} (hu : IsPerelmanConjugateHeatOn g u U)
    {t₀ t₁ : ℝ} (huIcc : Set.uIcc t₀ t₁ ⊆ U) :
    (∫ x, u t₁ x ∂metricRiemannianVolume I M (g t₁)) =
      ∫ x, u t₀ x ∂metricRiemannianVolume I M (g t₀) := by
  let φ : ℝ → ℝ := fun r ↦ ∫ x, u r x ∂metricRiemannianVolume I M (g r)
  have hd : ∀ r ∈ Set.uIcc t₀ t₁, HasDerivAt φ 0 r :=
    fun r hr ↦ IsSmoothRicciFlowOn.hasDerivAt_integral_of_conjugateHeat hU hg hu (huIcc hr)
  have h0 : ∀ r ∈ interior (Set.uIcc t₀ t₁), HasDerivWithinAt φ 0 (interior (Set.uIcc t₀ t₁)) r :=
    fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_uIcc t₀ t₁)
    (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt) h0 fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_uIcc t₀ t₁)
    (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt) h0 fun _ _ ↦ le_rfl
  rcases le_total t₀ t₁ with hle | hle
  · exact le_antisymm (hanti Set.left_mem_uIcc Set.right_mem_uIcc hle)
      (hmono Set.left_mem_uIcc Set.right_mem_uIcc hle)
  · exact le_antisymm (hmono Set.right_mem_uIcc Set.left_mem_uIcc hle)
      (hanti Set.right_mem_uIcc Set.left_mem_uIcc hle)

/-- **Conservation of `metricWeightedVolume` (differential form)** along Ricci flow for an
$\mathcal{F}$-conjugate heat potential. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricWeightedVolume_of_conjugateHeat
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {f : ℝ → M → ℝ} (hf : IsPerelmanFHeatPotentialOn g f U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun r ↦ metricWeightedVolume I M (g r) (f r)) 0 t := by
  simpa only [metricWeightedVolume_def] using
    IsSmoothRicciFlowOn.hasDerivAt_integral_of_conjugateHeat hU hg
      (isPerelmanConjugateHeatOn_exp_neg_iff.mpr hf) ht

/-- **Conservation of `metricWeightedVolume`** along Ricci flow for an $\mathcal{F}$-conjugate
heat potential on any closed interval inside $U$. -/
theorem IsSmoothRicciFlowOn.metricWeightedVolume_eq_const_of_conjugateHeat
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {f : ℝ → M → ℝ} (hf : IsPerelmanFHeatPotentialOn g f U)
    {t₀ t₁ : ℝ} (huIcc : Set.uIcc t₀ t₁ ⊆ U) :
    metricWeightedVolume I M (g t₁) (f t₁) = metricWeightedVolume I M (g t₀) (f t₀) := by
  simpa only [metricWeightedVolume_def] using IsSmoothRicciFlowOn.integral_eq_const_of_conjugateHeat
    hU hg (isPerelmanConjugateHeatOn_exp_neg_iff.mpr hf) huIcc

/-- **Preservation of Perelman unit-mass normalization** along Ricci flow for a
$\mathcal{W}$-conjugate heat potential $(f, \tau)$ on a compact boundaryless manifold. -/
theorem IsSmoothRicciFlowOn.isPerelmanNormalized_of_conjugateHeatPotential
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {f : ℝ → M → ℝ} {τ : ℝ → ℝ} (hf : IsPerelmanConjugateHeatPotentialOn g f τ U)
    {t₀ t₁ : ℝ} (huIcc : Set.uIcc t₀ t₁ ⊆ U)
    (hnorm : IsPerelmanNormalized I (WithMetric (g t₀)) (f t₀ ∘ WithMetric.ofWithMetric) (τ t₀)) :
    IsPerelmanNormalized I (WithMetric (g t₁)) (f t₁ ∘ WithMetric.ofWithMetric) (τ t₁) := by
  have ht₁ : t₁ ∈ U := huIcc Set.right_mem_uIcc
  let _ : CompactSpace (WithMetric (g t₁)) := (WithMetric.homeomorph (g t₁)).symm.compactSpace
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t₁ ∘ WithMetric.ofWithMetric : WithMetric (g t₁) → ℝ) :=
    (hf.contMDiff_slice ht₁).comp WithMetric.contMDiff_ofWithMetric
  have hexp : Continuous (fun x : WithMetric (g t₁) ↦
      Real.exp (-(f t₁ ∘ WithMetric.ofWithMetric) x)) := Real.continuous_exp.comp hsm.continuous.neg
  have hgrad_c : Continuous (fun x : WithMetric (g t₁) ↦
      ‖mgradient I (f t₁ ∘ WithMetric.ofWithMetric : WithMetric (g t₁) → ℝ) x‖ ^ 2) :=
    ((contMDiffOn_univ.mp ((contMDiffOn_metricGradNormSq_family hU hg.smooth hf.smooth_f).comp
        ((contMDiff_const (c := t₁)).prodMk contMDiff_id).contMDiffOn
          fun y _ ↦ ⟨ht₁, mem_univ y⟩)).continuous.comp WithMetric.continuous_ofWithMetric).congr
      (metricGradNormSq_eq_withMetric (g t₁) (f t₁))
  have hcontW : Continuous
      (perelmanWDensity I (f t₁ ∘ WithMetric.ofWithMetric : WithMetric (g t₁) → ℝ) (τ t₁)) := by
    change Continuous (fun x : WithMetric (g t₁) ↦ perelmanWDensity I _ (τ t₁) x)
    simp_rw [perelmanWDensity_def]
    exact (((continuous_const.mul ((leviCivitaConnection I (WithMetric (g t₁)))
      |>.contMDiff_scalarCurvature.continuous.add hgrad_c)).add hsm.continuous).sub
      continuous_const).mul continuous_const |>.mul hexp
  have hmass := IsSmoothRicciFlowOn.integral_eq_const_of_conjugateHeat hU hg
    ((isPerelmanConjugateHeatOn_gaussianDensity_iff hf.smooth_tau hf.tau_pos hf.tau_deriv).mpr hf)
    huIcc
  rw [← integral_withMetric_eq_metricRiemannianVolume (g t₁),
    ← integral_withMetric_eq_metricRiemannianVolume (g t₀)] at hmass
  exact ⟨hsm, (continuous_const.mul hexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
    hcontW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hmass.trans hnorm.2.2.2⟩

end MassConservation

end ConjugateHeat

/-! ### 3. Ricci–DeTurck Flow, Shi Bridge, and Non-Degenerate Witnesses -/

section RicciDeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem metricRicciCLM_eq_leviCivita
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) :
    metricRicciCLM g x u v =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
       (leviCivitaConnection I M).ricciTensor x u v) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply]

private theorem metricRicciCLM_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricRicciCLM (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x = metricRicciCLM g x := by
  ext u v; rw [metricRicciCLM_eq_leviCivita, metricRicciCLM_eq_leviCivita]
  exact congrArg (fun R ↦ R u v) (g.ricciTensor_leviCivitaConnection_rescale_const hc x)

/-- Identification of the Ricci `(0, 2)` tensor on `WithMetric g` (pulled back via
`WithMetric.toWithMetric g`) with `metricRicciCLM g`. -/
theorem withMetric_ricciTensor_eq_metricRicciCLM
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    (let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
     (leviCivitaConnection I (WithMetric g)).ricciTensor (WithMetric.toWithMetric g x)
       (mfderiv I I (WithMetric.toWithMetric g) x v)
       (mfderiv I I (WithMetric.toWithMetric g) x w)) = metricRicciCLM g x v w := by
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric g
  rw [← ricciTensor_toNondegenerateMetric_eq_withMetric g x v w,
    ← metricRicciCLM_eq_toNondegenerateMetric]

/-- A smooth 1-parameter family of Riemannian metrics `g` solves the **Ricci–DeTurck flow PDE**
relative to a fixed reference metric `g₀` on `s : Set ℝ` if `(t, x) ↦ g(t)_x` is jointly `C^∞` on
`s ×ˢ univ` and $\partial_t g(t) = -2\,\mathrm{Ric}_{g(t)} + \mathcal{L}_{W(g(t), g_0)} g(t)$ at
every `t ∈ s`, where `W(g(t), g₀) = deTurckField (g t) g₀`. -/
structure IsRicciDeTurckFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (s : Set ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ)
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * metricRicciCLM (g t) x v w + lieDerivMetric (g t) (deTurckField (g t) g₀) x v w) t

/-- Characterization of `CurvatureFlows.IsRicciDeTurckFlowOn`. -/
@[grind =] theorem isRicciDeTurckFlowOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ} :
    IsRicciDeTurckFlowOn g g₀ s ↔
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ) ∧
      ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x), HasDerivAt (fun τ ↦ (g τ).inner x v w) (-2 *
        metricRicciCLM (g t) x v w + lieDerivMetric (g t) (deTurckField (g t) g₀) x v w) t :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Restricting time to a subset preserves `CurvatureFlows.IsRicciDeTurckFlowOn`. -/
theorem IsRicciDeTurckFlowOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsRicciDeTurckFlowOn g g₀ s) (hss' : s' ⊆ s) :
    IsRicciDeTurckFlowOn g g₀ s' :=
  ⟨hg.smooth.mono (Set.prod_mono hss' Subset.rfl), fun t ht ↦ hg.flow t (hss' ht)⟩

/-- When the DeTurck vector field `deTurckField (g t) g₀` vanishes identically on `s ×ˢ univ`,
the Ricci–DeTurck flow reduces identically to Hamilton's Ricci flow `IsSmoothRicciFlowOn`. -/
theorem isRicciDeTurckFlowOn_iff_isSmoothRicciFlowOn_of_deTurckField_eq_zero
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hW : ∀ t ∈ s, ∀ x : M, deTurckField (g t) g₀ x = 0) :
    IsRicciDeTurckFlowOn g g₀ s ↔ IsSmoothRicciFlowOn g s := by
  refine ⟨fun h ↦ ⟨h.smooth, fun t ht x v w ↦ ?_⟩, fun h ↦ ⟨h.smooth, fun t ht x v w ↦ ?_⟩⟩
  · have hfl := h.flow t ht x v w
    rw [show deTurckField (g t) g₀ = fun _ ↦ 0 from funext (hW t ht),
      lieDerivMetric_zero, add_zero] at hfl
    exact hfl.congr_deriv
      (congrArg (-2 * ·) (withMetric_ricciTensor_eq_metricRicciCLM (g t) x v w).symm)
  · rw [show deTurckField (g t) g₀ = fun _ ↦ 0 from funext (hW t ht),
      lieDerivMetric_zero, add_zero]
    exact (h.flow t ht x v w).congr_deriv
      (congrArg (-2 * ·) (withMetric_ricciTensor_eq_metricRicciCLM (g t) x v w))

/-- A stationary metric family `t ↦ g₀` solves the Ricci–DeTurck flow relative to itself on `s`
iff `g₀` is Ricci-flat at every point whenever `s` is nonempty. -/
theorem isRicciDeTurckFlowOn_const_iff
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (s : Set ℝ) :
    IsRicciDeTurckFlowOn (fun _ ↦ g₀) g₀ s ↔
      ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x), metricRicciCLM g₀ x v w = 0 := by
  have hW : deTurckField g₀ g₀ = fun _ ↦ 0 := funext (deTurckField_self g₀)
  refine ⟨fun h t ht x v w ↦ ?_,
    fun hric ↦ ⟨(g₀.contMDiff.comp contMDiff_snd).contMDiffOn, fun t ht x v w ↦ ?_⟩⟩
  · have hfl := h.flow t ht x v w; rw [hW, lieDerivMetric_zero, add_zero] at hfl
    linarith [(hasDerivAt_const t (g₀.inner x v w)).unique hfl]
  · rw [hW, lieDerivMetric_zero, hric t ht x v w, mul_zero, add_zero]
    exact hasDerivAt_const t (g₀.inner x v w)

/-- **DeTurck pullback to Ricci flow**: on a compact boundaryless manifold, a smooth
Ricci–DeTurck flow `g_D` on `[0, T]` (`T > 0`) starting at `g₀` pulls back to a smooth Ricci flow
`g` on `[0, T)` with `g(0) = g₀`. -/
theorem IsRicciDeTurckFlowOn.exists_isSmoothRicciFlowOn_pullback
    [CompactSpace M] [I.Boundaryless] {T : ℝ} (hT : 0 < T)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg_D : IsRicciDeTurckFlowOn g_D g₀ (Icc 0 T)) (hg_D0 : g_D 0 = g₀) :
    ∃ g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g 0 = g₀ ∧ IsSmoothRicciFlowOn g (Ico 0 T) :=
  isSmoothRicciFlowOn_pullback_of_ricciDeTurck hT g₀ hg_D.smooth hg_D0
    fun t ht x v w ↦ (hg_D.flow t ht x v w).hasDerivWithinAt

/-- **Combined 3D DeTurck pullback and global Shi derivative bounds**: on a compact boundaryless
3-manifold, any Ricci–DeTurck flow `g_D` on `[0, T]` starting at `g₀` pulls back to a smooth
Ricci flow `g` on `[0, T)` satisfying global Bernstein–Shi estimates on every subslab `[0, b]`
(`0 ≤ b < T`) where `|Ric_{g(t)}|² ≤ K²`. -/
theorem IsRicciDeTurckFlowOn.exists_isSmoothRicciFlowOn_with_shi_dim_three
    [CompactSpace M] [I.Boundaryless] {T : ℝ} (hT : 0 < T)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {g_D : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg_D : IsRicciDeTurckFlowOn g_D g₀ (Icc 0 T)) (hg_D0 : g_D 0 = g₀)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      g 0 = g₀ ∧ IsSmoothRicciFlowOn g (Ico 0 T) ∧
        ∀ {b K : ℝ}, 0 ≤ b → b < T →
          (∀ t ∈ Icc 0 b, ∀ x : M, metricRicciNormSq (g t) x ≤ K ^ 2) →
          ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
            ∀ t ∈ Icc 0 b, ∀ x : M, metricIteratedRicciNormSq (g t) m x ≤ C :=
  let ⟨g, hg0, hg⟩ := hg_D.exists_isSmoothRicciFlowOn_pullback hT g₀ hg_D0
  ⟨g, hg0, hg, fun {_ _} hb hbT hRic ↦ hg.shi_global_estimate_dim_three hb hbT hdim hRic⟩

end RicciDeTurck

section FlatGaussianWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem vectorSpace_ofLE_inner (y : E) (v w : TangentSpace 𝓘(ℝ, E) y) :
    ((riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner y v w = inner ℝ v w := by
  rw [ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- **Positive Ricci-flow witness on flat space**: the constant Euclidean metric family solves
`IsSmoothRicciFlowOn` on `Set.univ`. -/
theorem isSmoothRicciFlowOn_flat :
    IsSmoothRicciFlowOn
      (fun _ : ℝ ↦ (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)) Set.univ := by
  let g₀ := (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  refine ⟨(g₀.contMDiff.comp contMDiff_snd).contMDiffOn, fun t _ x v w ↦ ?_⟩
  have hric : metricRicciCLM g₀ x v w = 0 := by
    rw [metricRicciCLM_eq_ricciTensorCLM g₀ vectorSpace_ofLE_inner x, ricciTensorCLM_apply,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space x]; simp
  exact (by simpa only [mul_zero] using hasDerivAt_const t (g₀.inner x v w) :
    HasDerivAt (fun _ : ℝ ↦ g₀.inner x v w) (-2 * 0) t).congr_deriv
      (congrArg (-2 * ·) ((withMetric_ricciTensor_eq_metricRicciCLM g₀ x v w).trans hric).symm)

private theorem laplaceBeltrami_gaussianConjugatePotential_same_scale
    (x₀ : E) {τ : ℝ} (hτ : τ ≠ 0) (x : E) :
    (let _ : RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨((riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).toRiemannianMetric⟩
     laplaceBeltrami 𝓘(ℝ, E) (gaussianConjugatePotential x₀ τ τ) x) =
      (Module.finrank ℝ E : ℝ) / (2 * τ) := by
  let g₀ := (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let _ : RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    (Bundle.instIsContMDiffRiemannianBundle g₀).of_le (by simp)
  have hcd_euc : ContDiff ℝ 2 (fun y : E ↦ ‖y - x₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  rw [show gaussianConjugatePotential x₀ τ τ = (4 * τ)⁻¹ • (fun y : E ↦ ‖y - x₀‖ ^ 2) from
      funext fun y ↦ by
        rw [gaussianConjugatePotential_same_scale, Pi.smul_apply, smul_eq_mul]; ring,
    laplaceBeltrami_smul 𝓘(ℝ, E) (4 * τ)⁻¹ hcd_euc.contMDiff x, laplaceBeltrami_eq_laplacian_of_eq
      (F := E) (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _)
      ((hcd_euc.gradient_right (m := 1) (by norm_num)).differentiable (by norm_num) x),
    show (fun y : E ↦ ‖y - x₀‖ ^ 2) = fun y : E ↦ (fun z : E ↦ ‖z‖ ^ 2) (y + -x₀) from
      funext fun y ↦ by rw [sub_eq_add_neg],
    congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ 2) (-x₀)) x,
    TauCeti.laplacian_norm_sq]
  field_simp [hτ]; ring

/-- **Shrinking Euclidean Gaussian $\mathcal{W}$-potential**: on a finite-dimensional real inner
product space `E`, `f(t, x) = ‖x - x₀‖² / (4(T - t))` and `τ(t) = T - t` solve Perelman's
$\mathcal{W}$-conjugate heat potential system along the flat metric on `Iio T`. -/
theorem isPerelmanConjugateHeatPotentialOn_gaussian_euclidean (x₀ : E) (T : ℝ) :
    IsPerelmanConjugateHeatPotentialOn
      (fun _ : ℝ ↦ (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω))
      (fun t x ↦ gaussianConjugatePotential x₀ (T - t) (T - t) x) (fun t ↦ T - t) (Iio T) := by
  let g₀ := (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hsm_f : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (uncurry fun t x ↦ gaussianConjugatePotential x₀ (T - t) (T - t) x) (Iio T ×ˢ Set.univ) :=
    (((((contDiff_id.sub contDiff_const).norm_sq ℝ).contMDiff.comp contMDiff_snd).contMDiffOn).div₀
      (contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst))
      fun q (hq : q ∈ Iio T ×ˢ Set.univ) ↦
        mul_ne_zero (by norm_num) (sub_pos.mpr hq.1).ne').congr
      fun q _ ↦ gaussianConjugatePotential_same_scale x₀ (T - q.1) q.2
  have hτ_d : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ T - r) (-1) t :=
    fun t ↦ ((hasDerivAt_id t).const_sub T).congr_deriv (by ring)
  refine ⟨hsm_f, (contDiff_const.sub contDiff_id).contDiffOn, fun _ ht ↦ sub_pos.mpr ht,
    fun t _ ↦ hτ_d t, fun t ht x ↦ ?_⟩; dsimp only
  have hτ_pos : 0 < T - t := sub_pos.mpr ht
  have hquot : HasDerivAt (fun r ↦ ‖x - x₀‖ ^ 2 / (4 * (T - r)))
      (‖x - x₀‖ ^ 2 / (4 * (T - t) ^ 2)) t := by
    refine ((hasDerivAt_const t (‖x - x₀‖ ^ 2)).div ((hτ_d t).const_mul 4)
      (by positivity)).congr_deriv ?_; field_simp [hτ_pos.ne']; ring
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
    gaussianConjugatePotential_same_scale x₀ (T - r) x)).congr_deriv ?_
  rw [laplaceBeltrami_gaussianConjugatePotential_same_scale x₀ hτ_pos.ne' x,
    metricGradNormSq_eq_norm_sq g₀ vectorSpace_ofLE_inner,
    norm_sq_mgradient_gaussianConjugatePotential,
    metricScalarCurvature_eq_scalarCurvature g₀ vectorSpace_ofLE_inner,
    scalarCurvature_leviCivitaConnection_model_space x]; ring

/-- **Shrinking Euclidean Gaussian conjugate heat solution**:
$u(t, x) = (4\pi(T - t))^{-n/2} \exp\bigl(-\frac{\|x - x_0\|^2}{4(T - t)}\bigr)$ solves Perelman's
conjugate heat equation along the flat metric on `Iio T`. -/
theorem isPerelmanConjugateHeatOn_gaussian_euclidean (x₀ : E) (T : ℝ) :
    IsPerelmanConjugateHeatOn
      (fun _ : ℝ ↦ (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω))
      (fun t x ↦ (4 * Real.pi * (T - t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-gaussianConjugatePotential x₀ (T - t) (T - t) x)) (Iio T) :=
  (isPerelmanConjugateHeatOn_gaussianDensity_iff (contDiff_const.sub contDiff_id).contDiffOn
    (fun _ ht ↦ sub_pos.mpr ht) fun t _ ↦ ((hasDerivAt_id t).const_sub T).congr_deriv (by ring)).mpr
    (isPerelmanConjugateHeatPotentialOn_gaussian_euclidean x₀ T)

/-- **Exact vanishing of Euclidean Gaussian $\mathcal{W}$-entropy**: at the matched scale
`τ(t) = T - t` (`t < T`), `metricPerelmanWFunctional` vanishes identically. -/
theorem metricPerelmanWFunctional_gaussian_euclidean [MeasurableSpace E] [BorelSpace E]
    (x₀ : E) {T t : ℝ} (ht : t < T) :
    metricPerelmanWFunctional 𝓘(ℝ, E) E
        ((riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω))
        (gaussianConjugatePotential x₀ (T - t) (T - t)) (T - t) = 0 := by
  let g₀ := (riemannianMetricVectorSpace E).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let hiso := withMetricIso g₀ vectorSpace_ofLE_inner
  have hcomp : (gaussianConjugatePotential x₀ (T - t) (T - t) ∘ WithMetric.ofWithMetric) =
      gaussianConjugatePotential x₀ (T - t) (T - t) ∘ hiso :=
    congrArg (_ ∘ ·) (WithMetric.coe_diffeomorph (g := g₀) ∞).symm
  rw [metricPerelmanWFunctional_eq_perelmanWFunctional, hcomp,
    perelmanWFunctional_comp_isometry hiso,
    perelmanWFunctional_gaussianConjugatePotential x₀ (sub_pos.mpr ht) (sub_pos.mpr ht),
    div_self (sub_pos.mpr ht).ne', sub_self, Real.log_one, sub_zero, mul_zero]

end FlatGaussianWitness

section RoundSphereAndNegativeWitnesses

/-- **General non-solvability of Perelman's conjugate heat equation by nonzero constants**: if
`metricScalarCurvature (g t) x ≠ 0` at some `t ∈ s` and `x : M`, then every nonzero constant
function fails `IsPerelmanConjugateHeatOn g (fun _ _ ↦ c) s`. -/
theorem not_isPerelmanConjugateHeatOn_const_of_scalarCurvature_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} {c : ℝ} (hc : c ≠ 0)
    (hR : ∃ t ∈ s, ∃ x : M, metricScalarCurvature (g t) x ≠ 0) :
    ¬ IsPerelmanConjugateHeatOn g (fun _ _ ↦ c) s := by
  rintro h; obtain ⟨t, ht, x, hRtx⟩ := hR
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  have hd := h.pde t ht x; dsimp only at hd; rw [laplaceBeltrami_const, neg_zero, zero_add] at hd
  exact (mul_ne_zero hRtx hc) ((hasDerivAt_const t c).unique hd).symm

/-- **General non-solvability of the $\mathcal{F}$-potential equation by constants**: if
`metricScalarCurvature (g t) x ≠ 0` at some `t ∈ s` and `x : M`, then every constant potential
fails `IsPerelmanFHeatPotentialOn g (fun _ _ ↦ c) s`. -/
theorem not_isPerelmanFHeatPotentialOn_const_of_scalarCurvature_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (c : ℝ) (hR : ∃ t ∈ s, ∃ x : M, metricScalarCurvature (g t) x ≠ 0) :
    ¬ IsPerelmanFHeatPotentialOn g (fun _ _ ↦ c) s := by
  rintro h; obtain ⟨t, ht, x, hRtx⟩ := hR
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  have hd := h.pde t ht x; dsimp only at hd
  rw [laplaceBeltrami_const, neg_zero, zero_add,
    metricGradNormSq_eq_norm_sq (g t) (fun _ _ _ ↦ rfl), mgradient_const] at hd
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub] at hd
  exact hRtx (neg_eq_zero.mp ((hasDerivAt_const t c).unique hd).symm)

/-- Positive scaling factor `1 - 2(n - 1)t` for the shrinking round $n$-sphere Ricci flow,
floored to `1` beyond the extinction time so it remains positive everywhere on `ℝ`. -/
def shrinkingSphereScale (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < 1 - 2 * ((n : ℝ) - 1) * t then 1 - 2 * ((n : ℝ) - 1) * t else 1

/-- Definitional unfolding lemma for `CurvatureFlows.shrinkingSphereScale`. -/
theorem shrinkingSphereScale_def (n : ℕ) (t : ℝ) :
    shrinkingSphereScale n t =
      if 0 < 1 - 2 * ((n : ℝ) - 1) * t then 1 - 2 * ((n : ℝ) - 1) * t else 1 := by
  rw [shrinkingSphereScale]

/-- Positivity of `shrinkingSphereScale` for all `n` and `t`. -/
theorem shrinkingSphereScale_pos (n : ℕ) (t : ℝ) : 0 < shrinkingSphereScale n t := by
  rw [shrinkingSphereScale_def]; split_ifs <;> linarith

/-- Explicit evaluation of `shrinkingSphereScale` on `t < (2 * (n - 1))⁻¹` for `n ≥ 2`. -/
theorem shrinkingSphereScale_of_lt {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t < (2 * ((n : ℝ) - 1))⁻¹) : shrinkingSphereScale n t = 1 - 2 * ((n : ℝ) - 1) * t := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 2 * ((n : ℝ) - 1) := by linarith
  rw [shrinkingSphereScale_def]
  exact ite_eq_left_iff.mpr fun h ↦
    (h (sub_pos.mpr ((mul_lt_mul_of_pos_left ht hpos).trans_eq (mul_inv_cancel₀ hpos.ne')))).elim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **shrinking round $n$-sphere metric family** `g(t) = shrinkingSphereScale n t · g_{S^n}`
on the unit sphere `sphere (0 : E) 1`. -/
def shrinkingSphereMetric (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (t : ℝ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
  ((sphereRoundMetric (E := E) (n := n)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).rescale
    (fun _ ↦ shrinkingSphereScale n t) contMDiff_const fun _ ↦ shrinkingSphereScale_pos n t

/-- Definitional unfolding lemma for `CurvatureFlows.shrinkingSphereMetric`. -/
theorem shrinkingSphereMetric_def (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (t : ℝ) :
    shrinkingSphereMetric (E := E) n t =
      ((sphereRoundMetric (E := E) (n := n)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).rescale
        (fun _ ↦ shrinkingSphereScale n t) contMDiff_const
        fun _ ↦ shrinkingSphereScale_pos n t := by rw [shrinkingSphereMetric]

/-- Pointwise inner product of `shrinkingSphereMetric`. -/
@[simp] theorem shrinkingSphereMetric_inner (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (t : ℝ)
    (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p) :
    (shrinkingSphereMetric (E := E) n t).inner p v w = shrinkingSphereScale n t * inner ℝ v w := by
  rw [shrinkingSphereMetric_def, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]

/-- The unit round $n$-sphere metric solves the Einstein equation $\mathrm{Ric} = (n - 1) g$. -/
theorem metricRicciCLM_sphereRoundMetric {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (p : sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) p) :
    metricRicciCLM ((sphereRoundMetric (E := E) (n := n)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)) p u v =
      ((n : ℝ) - 1) * ((sphereRoundMetric (E := E) (n := n)).ofLE
        (le_top : (∞ : ℕ∞ω) ≤ ω)).inner p u v := by
  let g₀ := (sphereRoundMetric (E := E) (n := n)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hg₀ : ∀ y (a b : TangentSpace (𝓡 n) y), g₀.inner y a b = inner ℝ a b := fun y a b ↦ by
    rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]
  rw [metricRicciCLM_eq_ricciTensorCLM g₀ hg₀ p, ricciTensorCLM_apply, ricciTensor_sphere, hg₀]

private theorem metricScalarCurvature_shrinkingSphereMetric
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (t : ℝ) (p : sphere (0 : E) 1) :
    metricScalarCurvature (shrinkingSphereMetric (E := E) n t) p =
      (shrinkingSphereScale n t)⁻¹ * (n * ((n : ℝ) - 1)) := by
  rw [metricScalarCurvature_eq_bundle_scalarCurvature _ p, shrinkingSphereMetric_def,
    ContMDiffRiemannianMetric.scalarCurvature_rescale_const _ (shrinkingSphereScale_pos n t) p,
    scalarCurvature_sphereRoundMetric_ofLE]

/-- **Positive closed shrinking Ricci-flow witness**: for `n ≥ 2`, `shrinkingSphereMetric n`
solves `IsSmoothRicciFlowOn` on `Iio ((2 * ((n : ℝ) - 1))⁻¹)`. -/
theorem isSmoothRicciFlowOn_shrinkingSphere {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (hn : 2 ≤ n) :
    IsSmoothRicciFlowOn (shrinkingSphereMetric (E := E) n) (Iio ((2 * ((n : ℝ) - 1))⁻¹)) := by
  let g₀ := (sphereRoundMetric (E := E) (n := n)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hsm_h : ContDiffOn ℝ ∞ (shrinkingSphereScale n) (Iio ((2 * ((n : ℝ) - 1))⁻¹)) :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn).congr
      fun t ht ↦ shrinkingSphereScale_of_lt hn ht
  refine ⟨fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_, fun t ht x v w ↦ ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_; rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_snd, ?_⟩
    let e := trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ) x
    refine ((ContMDiffAt.comp (t, x) (f := Prod.fst) (g := shrinkingSphereScale n)
        (contMDiffAt_iff_contDiffAt.mpr (hsm_h.contDiffAt (isOpen_Iio.mem_nhds ht)))
        (contMDiffAt_fst (I := 𝓘(ℝ)) (J := 𝓡 n))).smul
      (ContMDiffAt.comp (t, x) (f := Prod.snd) (g := fun y ↦ (e ⟨y, g₀.inner y⟩).2)
        (contMDiffAt_totalSpace_iff.mp (g₀.contMDiff x)).2
        (contMDiffAt_snd (I := 𝓘(ℝ)) (J := 𝓡 n)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.prod e.open_baseSet).mem_nhds
      ⟨ht, mem_baseSet_trivializationAt _ _ x⟩] with q ⟨_, hq2⟩
    rw [show (shrinkingSphereMetric (E := E) n q.1).inner q.2 =
        shrinkingSphereScale n q.1 • g₀.inner q.2 from by ext a b; simp [g₀],
      (e.linear ℝ hq2).map_smul]; rfl
  · have hderiv : HasDerivAt (shrinkingSphereScale n) (-2 * ((n : ℝ) - 1)) t :=
      ((((hasDerivAt_id' t).const_mul (2 * ((n : ℝ) - 1))).const_sub (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (isOpen_Iio.mem_nhds ht) fun _ hr ↦ shrinkingSphereScale_of_lt hn hr))
        |>.congr_deriv (by ring)
    have hric_gt : metricRicciCLM (shrinkingSphereMetric (E := E) n t) x v w =
        ((n : ℝ) - 1) * g₀.inner x v w := by
      rw [shrinkingSphereMetric_def,
        congrArg (fun R ↦ R v w) (metricRicciCLM_rescale_const g₀ (shrinkingSphereScale_pos n t) x)]
      exact metricRicciCLM_sphereRoundMetric x v w
    have hd : HasDerivAt (fun τ ↦ shrinkingSphereScale n τ * g₀.inner x v w)
        (-2 * metricRicciCLM (shrinkingSphereMetric (E := E) n t) x v w) t :=
      (hderiv.mul_const (g₀.inner x v w)).congr_deriv (by rw [hric_gt]; ring)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [g₀])).congr_deriv ?_
    rw [withMetric_ricciTensor_eq_metricRicciCLM (shrinkingSphereMetric (E := E) n t) x v w]

private theorem exists_pos_scalarCurvature_shrinkingSphere
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 2 ≤ n) {s : Set ℝ} (hs : s.Nonempty) :
    ∃ t ∈ s, ∃ p : sphere (0 : E) 1,
      metricScalarCurvature (shrinkingSphereMetric (E := E) n t) p ≠ 0 := by
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = n + 1)
  obtain ⟨p⟩ : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨t, ht⟩ := hs; refine ⟨t, ht, p, ?_⟩
  rw [metricScalarCurvature_shrinkingSphereMetric]
  have : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hn))
  have hspos := shrinkingSphereScale_pos n t; positivity

/-- **Negative conjugate-heat witness on the shrinking round sphere**: for `n ≥ 2` and any
nonempty `s`, every nonzero constant function fails `IsPerelmanConjugateHeatOn`. -/
theorem not_isPerelmanConjugateHeatOn_const_shrinkingSphere
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 2 ≤ n)
    {s : Set ℝ} (hs : s.Nonempty) {c : ℝ} (hc : c ≠ 0) :
    ¬ IsPerelmanConjugateHeatOn (shrinkingSphereMetric (E := E) n) (fun _ _ ↦ c) s :=
  not_isPerelmanConjugateHeatOn_const_of_scalarCurvature_ne_zero hc
    (exists_pos_scalarCurvature_shrinkingSphere hn hs)

/-- **Negative $\mathcal{F}$-potential witness on the shrinking round sphere**: for `n ≥ 2` and any
nonempty `s`, every constant potential fails `IsPerelmanFHeatPotentialOn`. -/
theorem not_isPerelmanFHeatPotentialOn_const_shrinkingSphere
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 2 ≤ n)
    {s : Set ℝ} (hs : s.Nonempty) (c : ℝ) :
    ¬ IsPerelmanFHeatPotentialOn (shrinkingSphereMetric (E := E) n) (fun _ _ ↦ c) s :=
  not_isPerelmanFHeatPotentialOn_const_of_scalarCurvature_ne_zero c
    (exists_pos_scalarCurvature_shrinkingSphere hn hs)

/-- Exact evaluation of `metricPerelmanFFunctional` for a constant potential on the shrinking
round $n$-sphere. -/
theorem metricPerelmanFFunctional_shrinkingSphere_const [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)] (t c : ℝ) :
    metricPerelmanFFunctional (𝓡 n) (sphere (0 : E) 1) (shrinkingSphereMetric (E := E) n t)
        (fun _ ↦ c) =
      ((shrinkingSphereScale n t)⁻¹ * (n * ((n : ℝ) - 1)) * Real.exp (-c)) *
        metricTotalVolume (𝓡 n) (sphere (0 : E) 1) (shrinkingSphereMetric (E := E) n t) := by
  let g := shrinkingSphereMetric (E := E) n t
  let _ : RiemannianBundle (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y) :=
    ⟨g.toRiemannianMetric⟩
  rw [metricPerelmanFFunctional_def, show (fun p : sphere (0 : E) 1 ↦
      (metricScalarCurvature g p + metricGradNormSq g (fun _ ↦ c) p) * Real.exp (-c)) =
      fun _ ↦ (shrinkingSphereScale n t)⁻¹ * (n * ((n : ℝ) - 1)) * Real.exp (-c) from
      funext fun p ↦ by rw [metricScalarCurvature_shrinkingSphereMetric,
        metricGradNormSq_eq_norm_sq g (fun _ _ _ ↦ rfl), mgradient_const]; simp,
    integral_const, smul_eq_mul, mul_comm, metricTotalVolume_def, Measure.real]

/-- Exact evaluation of `metricPerelmanWFunctional` for a constant potential on the shrinking
round $n$-sphere. -/
theorem metricPerelmanWFunctional_shrinkingSphere_const [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)] (t c τ : ℝ) :
    metricPerelmanWFunctional (𝓡 n) (sphere (0 : E) 1) (shrinkingSphereMetric (E := E) n t)
        (fun _ ↦ c) τ =
      ((τ * ((shrinkingSphereScale n t)⁻¹ * (n * ((n : ℝ) - 1))) + c - (n : ℝ)) *
          (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-c)) *
        metricTotalVolume (𝓡 n) (sphere (0 : E) 1) (shrinkingSphereMetric (E := E) n t) := by
  let g := shrinkingSphereMetric (E := E) n t
  let _ : RiemannianBundle (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y) :=
    ⟨g.toRiemannianMetric⟩
  rw [metricPerelmanWFunctional_def, show (fun p : sphere (0 : E) 1 ↦
      (τ * (metricScalarCurvature g p + metricGradNormSq g (fun _ ↦ c) p) + c -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) *
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
        Real.exp (-c)) = fun _ ↦ (τ * ((shrinkingSphereScale n t)⁻¹ * (n * ((n : ℝ) - 1))) +
        c - (n : ℝ)) * (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-c) from funext fun p ↦ by
      rw [metricScalarCurvature_shrinkingSphereMetric, metricGradNormSq_eq_norm_sq g
        (fun _ _ _ ↦ rfl), mgradient_const]; simp,
    integral_const, smul_eq_mul, mul_comm, metricTotalVolume_def, Measure.real]

end RoundSphereAndNegativeWitnesses

end PaperLib.CurvatureFlows
