module

public import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.AsymptoticFlatness
public import PaperLib.Geometry.Riemannian.PositiveMassPenrose
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Weak Inverse Mean Curvature Flow and Schoen--Yau Rigidity

Foundations (under standard Lean axioms) for Huisken--Ilmanen weak inverse mean curvature flow
(IMCF) on canonical Riemannian 3-manifolds, intrinsic weak mean curvature via the tangential
divergence first-variation identity, abstract exponential Willmore roundness on
`TauCeti.hawkingMassFormula`, Euclidean expanding-sphere and isotropic Schwarzschild horizon
calibrations, negative-scalar-curvature sharpness counterexamples, topological and asymptotic
regularity helpers, and a `@[megatheorem_corollary]` consequence of the Schoen--Yau positive mass
theorem.

All public declarations live in `namespace PaperLib.Geometry.GeometricFlow`.

## Main definitions

- `PaperLib.Geometry.GeometricFlow.IsLocallyLipschitzRiemannianOn`: local Riemannian-Lipschitz
  regularity $u \in C^{0,1}_{\mathrm{loc}}(s)$ with respect to `riemannianEDist`.
- `PaperLib.Geometry.GeometricFlow.IsCompactC1AlphaHypersurface`,
  `PaperLib.Geometry.GeometricFlow.IsCompactSmoothHypersurface`,
  `PaperLib.Geometry.GeometricFlow.IsUnitNormalAt`: compact embedded $C^{1,\alpha}$ and $C^\infty$
  $2$-hypersurfaces and unit normal vectors.
- `PaperLib.Geometry.GeometricFlow.riemannianSurfaceMeasure`,
  `PaperLib.Geometry.GeometricFlow.riemannianSurfaceArea`,
  `PaperLib.Geometry.GeometricFlow.riemannianPerimeter`: $2$-dimensional Riemannian Hausdorff
  surface measure $\mathcal{H}^2_g$, surface area, and De Giorgi--Federer perimeter.
- `PaperLib.Geometry.GeometricFlow.IsOutwardMinimizingSet`: outward-minimizing precompact
  open sets.
- `PaperLib.Geometry.GeometricFlow.HasWeakMeanCurvatureVector`,
  `PaperLib.Geometry.GeometricFlow.surfaceWillmoreEnergy`,
  `PaperLib.Geometry.GeometricFlow.surfaceHawkingMass`: tangential-divergence intrinsic weak mean
  curvature vector, intrinsic Willmore energy, and intrinsic Hawking quasi-local mass on
  `TauCeti.hawkingMassFormula`.
- `PaperLib.Geometry.GeometricFlow.imcfBulkIntegrand`,
  `PaperLib.Geometry.GeometricFlow.IsWeakIMCFSolution`: Huisken--Ilmanen bulk variational
  integrand and variational weak IMCF solutions.
- `PaperLib.Geometry.GeometricFlow.euclideanExpandingIMCF`,
  `PaperLib.Geometry.GeometricFlow.euclideanSphereMeanCurvatureVec`: Euclidean expanding-sphere
  IMCF potential and classical round-sphere mean curvature vector field.

## Main results

- Abstract Willmore roundness (proved under standard Lean axioms):
  `PaperLib.Geometry.GeometricFlow.le_willmore_div_sixteen_pi_of_hawkingMass_le`,
  `PaperLib.Geometry.GeometricFlow.willmore_div_sixteen_pi_le_of_le_hawkingMass`,
  `PaperLib.Geometry.GeometricFlow.tendsto_willmore_div_sixteen_pi_of_hawkingMass_bounds`.
- Topological and asymptotic regularity helpers (proved under standard Lean axioms):
  `PaperLib.Geometry.GeometricFlow.IsClosedMinimalSubmanifold.isCompactSmoothHypersurface`,
  `PaperLib.Geometry.GeometricFlow.not_isCompact_univ_of_isAsymptoticallyFlatEnd`,
  `PaperLib.Geometry.GeometricFlow.interior_closure_eq_of_isConnected_frontier`.
- Model calibrations and negative-scalar-curvature sharpness counterexamples (proved under
  standard Lean axioms):
  `PaperLib.Geometry.GeometricFlow.euclideanExpandingIMCF_properties`,
  `PaperLib.Geometry.GeometricFlow.preconnectedSpace_schwarzschildDomain_zero`,
  `PaperLib.Geometry.GeometricFlow.schwarzschildHorizon_hawkingMass_eq_admMass`,
  `PaperLib.Geometry.GeometricFlow.plummerMetric_penrose_neg_scalar_counterexample`.
- Tagged `@[megatheorem_corollary]` consequence of the Schoen--Yau positive mass theorem:
  `PaperLib.Geometry.GeometricFlow.schoen_yau_nonpos_mass_iff_and_flatness`.

## References

- G. Huisken and T. Ilmanen, *The inverse mean curvature flow and the Riemannian Penrose
  inequality*, *J. Differential Geom.* **59** (2001), no. 3, 353--437,
  DOI: `10.4310/jdg/1090349447`.
- R. Schoen and S.-T. Yau, *On the proof of the positive mass conjecture in general relativity*,
  *Comm. Math. Phys.* **65** (1979), 45--76, DOI: `10.1007/BF01940959`.
- R. Schoen and S.-T. Yau, *Proof of the positive mass theorem. II*,
  *Comm. Math. Phys.* **79** (1981), 231--260, DOI: `10.1007/BF01942062`.
- E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, Boston, 1984,
  DOI: `10.1007/978-1-4684-9486-0`.
- P. Petersen, *Riemannian Geometry*, Springer, New York, 1998,
  DOI: `10.1007/978-1-4757-6434-5`.
- J. Jost, *Riemannian Geometry and Geometric Analysis*, Springer, Cham, 2017,
  DOI: `10.1007/978-3-319-61860-9`.
-/

public section

universe u

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
open PaperLib.Geometry.MinimalSurface
  Module Set TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold MeasureTheory NNReal
  RealInnerProductSpace TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.GeometricFlow

open PaperLib.Geometry.Riemannian TauCeti TauCeti.Manifold

/-! ### 1. Under standard Lean axioms, abstract exponential Willmore bounds and asymptotic
roundness -/

section AbstractWillmoreRoundness

private lemma hawkingMass_exp_scale_mul_eq_one {A₀ A t : ℝ} (hA₀ : 0 < A₀)
    (hA : A = Real.exp t * A₀) :
    Real.sqrt (A / (16 * Real.pi)) * (Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2)) = 1 := by
  set F := Real.sqrt (A / (16 * Real.pi))
  set G := Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2)
  have hpi : 0 < 16 * Real.pi := by positivity
  have hF2 : F ^ 2 = Real.exp t * A₀ / (16 * Real.pi) := by
    dsimp only [F]; rw [hA, Real.sq_sqrt (div_nonneg (by positivity) hpi.le)]
  have hG2 : G ^ 2 = (16 * Real.pi / A₀) * Real.exp (-t) := by
    dsimp only [G]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hpi.le hA₀.le), sq, ← Real.exp_add]; ring_nf
  have hFG_sq : (F * G) ^ 2 = 1 := by
    calc (F * G) ^ 2 = F ^ 2 * G ^ 2 := mul_pow F G 2
      _ = (Real.exp t * Real.exp (-t)) * ((A₀ / (16 * Real.pi)) * (16 * Real.pi / A₀)) := by
          rw [hF2, hG2]; ring
      _ = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_div_cancel₀ hpi.ne',
            div_self hA₀.ne', one_mul]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (A / (16 * Real.pi)))
    (mul_nonneg (Real.sqrt_nonneg (16 * Real.pi / A₀)) (Real.exp_pos (-t / 2)).le)]

/-- **Exponential Willmore lower bound from an upper Hawking-mass bound.** Whenever $A = e^t A_0$
with $A_0 > 0$ and $m_{\mathrm{H}}(A, I) \le M$, then
$1 - M\sqrt{16\pi / A_0}\,e^{-t/2} \le I / (16\pi)$. -/
theorem le_willmore_div_sixteen_pi_of_hawkingMass_le {A₀ A I_curv M t : ℝ} (hA₀ : 0 < A₀)
    (hA : A = Real.exp t * A₀) (hM : TauCeti.hawkingMassFormula A I_curv ≤ M) :
    1 - M * Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2) ≤ I_curv / (16 * Real.pi) := by
  set G := Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2) with hG
  have hFG := hawkingMass_exp_scale_mul_eq_one hA₀ hA
  have hG_nn : 0 ≤ G := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  rw [TauCeti.hawkingMassFormula_def] at hM
  have hmul : 1 - I_curv / (16 * Real.pi) ≤ M * G := by
    calc 1 - I_curv / (16 * Real.pi)
        = (Real.sqrt (A / (16 * Real.pi)) * (1 - I_curv / (16 * Real.pi))) * G := by
          linear_combination -(1 - I_curv / (16 * Real.pi)) * hFG
      _ ≤ M * G := mul_le_mul_of_nonneg_right hM hG_nn
  rw [hG, ← mul_assoc] at hmul; linarith

/-- **Exponential Willmore upper bound from a lower Hawking-mass bound.** Whenever $A = e^t A_0$
with $A_0 > 0$ and $m_0 \le m_{\mathrm{H}}(A, I)$, then
$I / (16\pi) \le 1 - m_0\sqrt{16\pi / A_0}\,e^{-t/2}$. -/
theorem willmore_div_sixteen_pi_le_of_le_hawkingMass {A₀ A I_curv m₀ t : ℝ} (hA₀ : 0 < A₀)
    (hA : A = Real.exp t * A₀) (hm₀ : m₀ ≤ TauCeti.hawkingMassFormula A I_curv) :
    I_curv / (16 * Real.pi) ≤ 1 - m₀ * Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2) := by
  set G := Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2) with hG
  have hFG := hawkingMass_exp_scale_mul_eq_one hA₀ hA
  have hG_nn : 0 ≤ G := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  rw [TauCeti.hawkingMassFormula_def] at hm₀
  have hmul : m₀ * G ≤ 1 - I_curv / (16 * Real.pi) := by
    calc m₀ * G
        ≤ (Real.sqrt (A / (16 * Real.pi)) * (1 - I_curv / (16 * Real.pi))) * G :=
          mul_le_mul_of_nonneg_right hm₀ hG_nn
      _ = 1 - I_curv / (16 * Real.pi) := by
          linear_combination (1 - I_curv / (16 * Real.pi)) * hFG
  rw [hG, ← mul_assoc] at hmul; linarith

/-- **Abstract asymptotic Willmore roundness.** If $A(t) = e^t A_0$ ($A_0 > 0$) and
$m_0 \le m_{\mathrm{H}}(A(t), I(t)) \le M$ eventually as $t \to +\infty$, then
$I(t) / (16\pi) \to 1$. -/
theorem tendsto_willmore_div_sixteen_pi_of_hawkingMass_bounds {A₀ m₀ M : ℝ} (hA₀ : 0 < A₀)
    {A I_curv : ℝ → ℝ} (hA : ∀ᶠ t in atTop, A t = Real.exp t * A₀)
    (hlo : ∀ᶠ t in atTop, m₀ ≤ TauCeti.hawkingMassFormula (A t) (I_curv t))
    (hhi : ∀ᶠ t in atTop, TauCeti.hawkingMassFormula (A t) (I_curv t) ≤ M) :
    Tendsto (fun t ↦ I_curv t / (16 * Real.pi)) atTop (𝓝 1) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)).congr
        fun t ↦ by dsimp only [id]; ring)
  have htend (c : ℝ) : Tendsto (fun t : ℝ ↦
      1 - c * Real.sqrt (16 * Real.pi / A₀) * Real.exp (-t / 2)) atTop (𝓝 1) := by
    simpa [mul_assoc] using tendsto_const_nhds.sub
      (hexp0.const_mul (c * Real.sqrt (16 * Real.pi / A₀)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend M) (htend m₀) ?_ ?_
  · filter_upwards [hA, hhi] with t hAt hMt
    exact le_willmore_div_sixteen_pi_of_hawkingMass_le hA₀ hAt hMt
  · filter_upwards [hA, hlo] with t hAt hm₀t
    exact willmore_div_sixteen_pi_le_of_le_hawkingMass hA₀ hAt hm₀t

end AbstractWillmoreRoundness

/-! ### 2. Under standard Lean axioms, weak IMCF foundations on canonical Riemannian manifolds -/

section LocallyLipschitzAndRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Local Lipschitz regularity $u \in C^{0,1}_{\mathrm{loc}}(s)$ of $u : M \to \mathbb{R}$ on
$s \subseteq M$ with respect to `riemannianEDist`. -/
def IsLocallyLipschitzRiemannianOn [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (s : Set M) (u : M → ℝ) : Prop :=
  ∀ x ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝[s] x, ∀ y ∈ U, ∀ z ∈ U,
    edist (u y) (u z) ≤ K * riemannianEDist I y z

/-- Definitional characterization of `IsLocallyLipschitzRiemannianOn`. -/
@[grind =]
theorem isLocallyLipschitzRiemannianOn_iff [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (s : Set M) (u : M → ℝ) :
    IsLocallyLipschitzRiemannianOn I s u ↔
      ∀ x ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝[s] x, ∀ y ∈ U, ∀ z ∈ U,
        edist (u y) (u z) ≤ K * riemannianEDist I y z := Iff.rfl

/-- Predicate asserting that $S \subseteq M$ is a compact embedded $C^{1,\alpha}$ $2$-dimensional
hypersurface ($\alpha \in (0, 1)$) of $(M, I)$, admitting local $C^1$ immersive chart
parametrizations whose coordinate differential is $\alpha$-Hölder continuous. -/
def IsCompactC1AlphaHypersurface (α : ℝ) (S : Set M) : Prop :=
  0 < α ∧ α < 1 ∧ IsCompact S ∧
    ∀ p ∈ S, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 2) → M, ContMDiff (𝓡 2) I 1 ψ ∧ ψ 0 = p ∧
        (∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal α)
          (fun y ↦ fderiv ℝ (extChartAt I p ∘ ψ) y)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)) ∧
        (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
          Function.Injective (mfderiv (𝓡 2) I ψ y)) ∧
        ∃ e : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ≃ₜ ↑(U ∩ S),
          ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ, (e y : M) = ψ y.1

/-- Definitional characterization of `IsCompactC1AlphaHypersurface`. -/
@[grind =]
theorem isCompactC1AlphaHypersurface_iff (α : ℝ) (S : Set M) :
    IsCompactC1AlphaHypersurface I α S ↔
      0 < α ∧ α < 1 ∧ IsCompact S ∧
      ∀ p ∈ S, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ δ : ℝ, 0 < δ ∧
        ∃ ψ : EuclideanSpace ℝ (Fin 2) → M, ContMDiff (𝓡 2) I 1 ψ ∧ ψ 0 = p ∧
          (∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal α)
            (fun y ↦ fderiv ℝ (extChartAt I p ∘ ψ) y)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)) ∧
          (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
            Function.Injective (mfderiv (𝓡 2) I ψ y)) ∧
          ∃ e : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ≃ₜ ↑(U ∩ S),
            ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ, (e y : M) = ψ y.1 := Iff.rfl

end LocallyLipschitzAndRegularity

section CompactSmoothHypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A subset $S \subseteq M$ is a **compact smooth embedded $2$-dimensional hypersurface** if it is
the image of a compact nonempty Hausdorff smooth Riemannian $2$-manifold under a $C^\infty$
isometric embedding into $M$. -/
def IsCompactSmoothHypersurface (S : Set M) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (_ : Nonempty X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
    (_ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x))
    (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace (𝓡 2) x)) (f : X → M),
    IsIsometricEmbedding (𝓡 2) I ∞ f ∧ Set.range f = S

/-- Definitional characterization of `IsCompactSmoothHypersurface`. -/
@[grind =]
theorem isCompactSmoothHypersurface_iff (S : Set M) :
    IsCompactSmoothHypersurface I M S ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
        (_ : Nonempty X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
        (_ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x))
        (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
          (fun x : X ↦ TangentSpace (𝓡 2) x)) (f : X → M),
        IsIsometricEmbedding (𝓡 2) I ∞ f ∧ Set.range f = S := Iff.rfl

/-- Every closed $2$-dimensional minimal submanifold is a compact smooth embedded hypersurface. -/
theorem IsClosedMinimalSubmanifold.isCompactSmoothHypersurface [FiniteDimensional ℝ E]
    [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {S : Set M} (hS : IsClosedMinimalSubmanifold I M 2 S) : IsCompactSmoothHypersurface I M S := by
  rcases isClosedMinimalSubmanifold_iff.mp hS with
    ⟨X, hTop, hT2, hComp, hNe, hChart, hMan, hRiem, hSmooth, f, hf, hrange, -⟩
  exact ⟨X, hTop, hT2, hComp, hNe, hChart, hMan, hRiem, hSmooth, f, hf, hrange⟩

/-- Predicate asserting that $\nu \in T_x M$ is a **unit normal vector** to $S \subseteq M$ at $x$:
$\lVert \nu \rVert_g = 1$ and $\nu$ is orthogonal to $\gamma'(0)$ for every $C^1$ curve
$\gamma : \mathbb{R} \to M$ in $S$ with $\gamma(0) = x$. -/
def IsUnitNormalAt (S : Set M) (x : M) (ν : TangentSpace I x) : Prop :=
  ‖ν‖ = 1 ∧ ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → ∀ hγ : γ 0 = x, Set.range γ ⊆ S →
    ⟪ν, hγ ▸ mfderiv 𝓘(ℝ, ℝ) I γ 0 1⟫_ℝ = 0

/-- Definitional characterization of `IsUnitNormalAt`. -/
@[grind =]
theorem isUnitNormalAt_iff (S : Set M) (x : M) (ν : TangentSpace I x) :
    IsUnitNormalAt I M S x ν ↔
      ‖ν‖ = 1 ∧ ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → ∀ hγ : γ 0 = x, Set.range γ ⊆ S →
        ⟪ν, hγ ▸ mfderiv 𝓘(ℝ, ℝ) I γ 0 1⟫_ℝ = 0 := Iff.rfl

end CompactSmoothHypersurface

section SurfaceMeasureAndArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The canonical $2$-dimensional Riemannian Hausdorff surface measure $\mathcal{H}^2_g$ on
$(M, I)$, given by `μHE[2]` on `TauCeti.MetricSpace.ofRiemannianMetric I M`. -/
def riemannianSurfaceMeasure : Measure M :=
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M; μHE[2]

/-- Definitional unfolding of `riemannianSurfaceMeasure`. -/
theorem riemannianSurfaceMeasure_def :
    riemannianSurfaceMeasure I M =
      (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M; μHE[2]) := by rfl

/-- The intrinsic $2$-dimensional Riemannian surface area $\lvert S \rvert_g =
\mathcal{H}^2_g(S) \in \mathbb{R}_{\ge 0}$ of $S \subseteq M$. -/
def riemannianSurfaceArea (S : Set M) : ℝ := (riemannianSurfaceMeasure I M S).toReal

/-- Definitional unfolding of `riemannianSurfaceArea`. -/
theorem riemannianSurfaceArea_def (S : Set M) :
    riemannianSurfaceArea I M S = (riemannianSurfaceMeasure I M S).toReal := by rfl

/-- Nonnegativity of `riemannianSurfaceArea`. -/
theorem riemannianSurfaceArea_nonneg (S : Set M) : 0 ≤ riemannianSurfaceArea I M S :=
  ENNReal.toReal_nonneg

/-- The Riemannian surface area of the empty set is zero. -/
@[simp]
theorem riemannianSurfaceArea_empty : riemannianSurfaceArea I M ∅ = 0 := by
  simp [riemannianSurfaceArea_def]

/-- The intrinsic Willmore energy $\int_S \lVert H \rVert_g^2 \, d\mathcal{H}^2_g$ of a
hypersurface $S \subseteq M$ with weak mean curvature vector field `Hvec`. -/
def surfaceWillmoreEnergy (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) : ℝ :=
  ∫ x in S, ‖Hvec x‖ ^ 2 ∂riemannianSurfaceMeasure I M

/-- Definitional unfolding of `surfaceWillmoreEnergy`. -/
theorem surfaceWillmoreEnergy_def (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) :
    surfaceWillmoreEnergy I M S Hvec =
      ∫ x in S, ‖Hvec x‖ ^ 2 ∂riemannianSurfaceMeasure I M := by rfl

/-- Nonnegativity of `surfaceWillmoreEnergy`. -/
theorem surfaceWillmoreEnergy_nonneg (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) :
    0 ≤ surfaceWillmoreEnergy I M S Hvec := integral_nonneg fun _ ↦ sq_nonneg _

/-- The intrinsic Willmore energy vanishes identically for the zero mean curvature vector field. -/
@[simp]
theorem surfaceWillmoreEnergy_zero (S : Set M) :
    surfaceWillmoreEnergy I M S (fun _ ↦ 0) = 0 := by simp [surfaceWillmoreEnergy_def]

/-- The intrinsic Hawking quasi-local mass $m_{\mathrm{H}}(S, H) = m_{\mathrm{H}}(\lvert S \rvert_g,
\int_S \lVert H \rVert_g^2 \, d\mathcal{H}^2_g)$ on `TauCeti.hawkingMassFormula`. -/
def surfaceHawkingMass (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) : ℝ :=
  TauCeti.hawkingMassFormula (riemannianSurfaceArea I M S) (surfaceWillmoreEnergy I M S Hvec)

/-- Definitional unfolding of `surfaceHawkingMass`. -/
theorem surfaceHawkingMass_def (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) :
    surfaceHawkingMass I M S Hvec =
      TauCeti.hawkingMassFormula (riemannianSurfaceArea I M S)
        (surfaceWillmoreEnergy I M S Hvec) := by rfl

/-- Reduction of `surfaceHawkingMass` to $\sqrt{\lvert S \rvert_g / (16\pi)}$ when the intrinsic
Willmore energy vanishes. -/
theorem surfaceHawkingMass_of_willmore_eq_zero {S : Set M} {Hvec : ∀ x : M, TangentSpace I x}
    (hW : surfaceWillmoreEnergy I M S Hvec = 0) :
    surfaceHawkingMass I M S Hvec = Real.sqrt (riemannianSurfaceArea I M S / (16 * Real.pi)) := by
  rw [surfaceHawkingMass_def, hW, TauCeti.hawkingMassFormula_zero_right]

end SurfaceMeasureAndArea

section PerimeterAndWeakIMCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The De Giorgi--Federer Riemannian perimeter $\lvert \partial^e F \rvert_g =
\mathcal{H}^2_g(\partial^e F)$ on `TauCeti.essentialBoundary` with respect to
`TauCeti.riemannianVolume I M`. -/
def riemannianPerimeter [LindelofSpace M] (F : Set M) : ℝ :=
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  riemannianSurfaceArea I M (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F)

/-- Definitional unfolding of `riemannianPerimeter`. -/
theorem riemannianPerimeter_def [LindelofSpace M] (F : Set M) :
    riemannianPerimeter I M F =
      let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
      riemannianSurfaceArea I M (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F) := by
  rfl

/-- Nonnegativity of `riemannianPerimeter`. -/
theorem riemannianPerimeter_nonneg [LindelofSpace M] (F : Set M) :
    0 ≤ riemannianPerimeter I M F := riemannianSurfaceArea_nonneg I M _

/-- An open precompact finite-perimeter set $E_0 \subseteq M$ is **outward-minimizing** if every
measurable precompact finite-perimeter competitor $F \supseteq E_0$ satisfies
$\lvert \partial^e E_0 \rvert_g \le \lvert \partial^e F \rvert_g$. -/
def IsOutwardMinimizingSet [LindelofSpace M] (E₀ : Set M) : Prop :=
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  IsOpen E₀ ∧ IsCompact (closure E₀) ∧
    riemannianSurfaceMeasure I M
      (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) E₀) < ⊤ ∧
    ∀ F : Set M, MeasurableSet F → IsCompact (closure F) →
      riemannianSurfaceMeasure I M
        (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F) < ⊤ →
      E₀ ⊆ F → riemannianPerimeter I M E₀ ≤ riemannianPerimeter I M F

/-- Definitional characterization of `IsOutwardMinimizingSet`. -/
@[grind =]
theorem isOutwardMinimizingSet_iff [LindelofSpace M] (E₀ : Set M) :
    IsOutwardMinimizingSet I M E₀ ↔
      let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
      IsOpen E₀ ∧ IsCompact (closure E₀) ∧
        riemannianSurfaceMeasure I M
          (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) E₀) < ⊤ ∧
        ∀ F : Set M, MeasurableSet F → IsCompact (closure F) →
          riemannianSurfaceMeasure I M
            (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F) < ⊤ →
          E₀ ⊆ F → riemannianPerimeter I M E₀ ≤ riemannianPerimeter I M F := Iff.rfl

end PerimeterAndWeakIMCF

section WeakMeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Predicate asserting that `Hvec` is the **intrinsic weak mean curvature vector** of a
hypersurface $S \subseteq M$ (Huisken--Ilmanen 2001, §1.1 eq. (1.7) & Lemma 5.1):
$\lVert H \rVert_g \in L^2(S, \mathcal{H}^2_g)$ and every compactly supported smooth ambient vector
field $X$ satisfies the first-variation identity
$\int_S \mathrm{div}_S X \, d\mathcal{H}^2_g = -\int_S \langle X, H \rangle_g \, d\mathcal{H}^2_g$,
where $\mathrm{div}_S X = \mathrm{div}_g X - \langle \nabla_\nu X, \nu \rangle_g$ for any unit
normal field $\nu$ along $S$. -/
def HasWeakMeanCurvatureVector (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) : Prop :=
  MemLp (fun x ↦ ‖Hvec x‖) 2 ((riemannianSurfaceMeasure I M).restrict S) ∧
    ∀ (X : ContMDiffSection I E ∞ (TangentSpace I)),
      HasCompactSupport (fun x ↦ ‖X x‖) →
      ∀ (ν : ∀ x : M, TangentSpace I x), (∀ x ∈ S, IsUnitNormalAt I M S x (ν x)) →
        ∫ x in S, (divergence I (fun y ↦ X y) x -
            ⟪leviCivitaConnection I M (fun y ↦ X y) x (ν x), ν x⟫_ℝ)
          ∂riemannianSurfaceMeasure I M =
        - ∫ x in S, ⟪X x, Hvec x⟫_ℝ ∂riemannianSurfaceMeasure I M

/-- Definitional characterization of `HasWeakMeanCurvatureVector`. -/
@[grind =]
theorem hasWeakMeanCurvatureVector_iff (S : Set M) (Hvec : ∀ x : M, TangentSpace I x) :
    HasWeakMeanCurvatureVector I M S Hvec ↔
      MemLp (fun x ↦ ‖Hvec x‖) 2 ((riemannianSurfaceMeasure I M).restrict S) ∧
        ∀ (X : ContMDiffSection I E ∞ (TangentSpace I)),
          HasCompactSupport (fun x ↦ ‖X x‖) →
          ∀ (ν : ∀ x : M, TangentSpace I x), (∀ x ∈ S, IsUnitNormalAt I M S x (ν x)) →
            ∫ x in S, (divergence I (fun y ↦ X y) x -
                ⟪leviCivitaConnection I M (fun y ↦ X y) x (ν x), ν x⟫_ℝ)
              ∂riemannianSurfaceMeasure I M =
            - ∫ x in S, ⟪X x, Hvec x⟫_ℝ ∂riemannianSurfaceMeasure I M := Iff.rfl

end WeakMeanCurvature

section VariationalWeakIMCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Huisken--Ilmanen bulk variational integrand
$J_u(v)(x) = \lVert \nabla_g v(x) \rVert_g + v(x) \lVert \nabla_g u(x) \rVert_g$. -/
def imcfBulkIntegrand (u v : M → ℝ) (x : M) : ℝ :=
  ‖mgradient I v x‖ + v x * ‖mgradient I u x‖

/-- Definitional unfolding of `imcfBulkIntegrand`. -/
theorem imcfBulkIntegrand_def (u v : M → ℝ) (x : M) :
    imcfBulkIntegrand I M u v x = ‖mgradient I v x‖ + v x * ‖mgradient I u x‖ := by rfl

/-- Predicate asserting that $u : M \to \mathbb{R}$ is a **Huisken--Ilmanen variational weak
solution of inverse mean curvature flow** on $M \setminus E_0$ starting at
$\Sigma_0 = \partial E_0$: $u \in C^{0,1}_{\mathrm{loc}}(E_0^c)$, $\{u < 0\} = E_0$,
$u|_{\partial E_0} = 0$, and $u$ minimizes $\int_K J_u(v)\,d\mu_g$ against every locally Lipschitz
competitor $v$ with compact $\overline{\{u \ne v\}} \subseteq K \subseteq (\overline{E_0})^c$. -/
def IsWeakIMCFSolution [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (E₀ : Set M) (u : M → ℝ) :
    Prop :=
  IsLocallyLipschitzRiemannianOn I E₀ᶜ u ∧ {x : M | u x < 0} = E₀ ∧ (∀ x ∈ frontier E₀, u x = 0) ∧
    ∀ v : M → ℝ, IsLocallyLipschitzRiemannianOn I (closure E₀)ᶜ v →
      IsCompact (closure {x : M | u x ≠ v x}) → closure {x : M | u x ≠ v x} ⊆ (closure E₀)ᶜ →
      ∀ K : Set M, IsCompact K → closure {x : M | u x ≠ v x} ⊆ K → K ⊆ (closure E₀)ᶜ →
        IntegrableOn (imcfBulkIntegrand I M u u) K (TauCeti.riemannianVolume I M) ∧
        (IntegrableOn (imcfBulkIntegrand I M u v) K (TauCeti.riemannianVolume I M) →
          ∫ x in K, imcfBulkIntegrand I M u u x ∂TauCeti.riemannianVolume I M ≤
            ∫ x in K, imcfBulkIntegrand I M u v x ∂TauCeti.riemannianVolume I M)

/-- Definitional characterization of `IsWeakIMCFSolution`. -/
@[grind =]
theorem isWeakIMCFSolution_iff [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (E₀ : Set M) (u : M → ℝ) :
    IsWeakIMCFSolution I M E₀ u ↔
      IsLocallyLipschitzRiemannianOn I E₀ᶜ u ∧ {x : M | u x < 0} = E₀ ∧
        (∀ x ∈ frontier E₀, u x = 0) ∧
        ∀ v : M → ℝ, IsLocallyLipschitzRiemannianOn I (closure E₀)ᶜ v →
          IsCompact (closure {x : M | u x ≠ v x}) → closure {x : M | u x ≠ v x} ⊆ (closure E₀)ᶜ →
          ∀ K : Set M, IsCompact K → closure {x : M | u x ≠ v x} ⊆ K → K ⊆ (closure E₀)ᶜ →
            IntegrableOn (imcfBulkIntegrand I M u u) K (TauCeti.riemannianVolume I M) ∧
            (IntegrableOn (imcfBulkIntegrand I M u v) K (TauCeti.riemannianVolume I M) →
              ∫ x in K, imcfBulkIntegrand I M u u x ∂TauCeti.riemannianVolume I M ≤
                ∫ x in K, imcfBulkIntegrand I M u v x ∂TauCeti.riemannianVolume I M) := Iff.rfl

end VariationalWeakIMCF

/-! ### 3. Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

/-- The Euclidean expanding-sphere IMCF potential $u_{r_0}(x) = 2\log(\lVert x \rVert / r_0)$ for
$x \neq 0$ (extended by $-1$ at $0$ so that $\{u_{r_0} < t\} = B(0, r_0 e^{t/2})$ for $t \ge 0$). -/
def euclideanExpandingIMCF (r₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x = 0 then -1 else 2 * Real.log (‖x‖ / r₀)

/-- Definitional unfolding of `euclideanExpandingIMCF`. -/
theorem euclideanExpandingIMCF_def (r₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanExpandingIMCF r₀ x = if x = 0 then -1 else 2 * Real.log (‖x‖ / r₀) := by rfl

/-- Evaluation of `euclideanExpandingIMCF` away from the origin. -/
@[simp]
theorem euclideanExpandingIMCF_of_ne_zero (r₀ : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    euclideanExpandingIMCF r₀ x = 2 * Real.log (‖x‖ / r₀) := by
  simp [euclideanExpandingIMCF_def, hx]

/-- The classical mean curvature vector $H_{S(0, r)}(x) = -(2 / r^2) x$ of the round sphere
$S(0, r) \subset \mathbb{R}^3$. -/
def euclideanSphereMeanCurvatureVec (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(2 / r ^ 2) • x

/-- Definitional unfolding of `euclideanSphereMeanCurvatureVec`. -/
theorem euclideanSphereMeanCurvatureVec_def (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanSphereMeanCurvatureVec r x = -(2 / r ^ 2) • x := by rfl

private theorem riemannianSurfaceMeasure_euclidean3 :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
        fun _ _ _ ↦ rfl⟩⟩
    riemannianSurfaceMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) := by
  dsimp only
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  rw [riemannianSurfaceMeasure_def]
  let mR := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  let e0 : EMetricSpace (EuclideanSpace ℝ (Fin 3)) := inferInstance
  let e : @IsometryEquiv (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      e0.toPseudoEMetricSpace mR.toPseudoEMetricSpace :=
    @IsometryEquiv.mk _ _ e0.toPseudoEMetricSpace mR.toPseudoEMetricSpace (Equiv.refl _)
      fun x y ↦ (IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x y).symm
  have hmp := @IsometryEquiv.measurePreserving_euclideanHausdorffMeasure
    (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) e0 _ _ mR.toEMetricSpace _ _ e 2
  have hid : (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id := rfl
  simpa [hid] using hmp.map_eq.symm

private theorem euclideanHausdorffMeasure_sphere_three {r : ℝ} (hr : 0 < r) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere 0 r) =
      ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hsph := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 3)) hr
  have hunit := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin 3))
  have hunit_real :=
    TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := EuclideanSpace ℝ (Fin 3))
  rw [hfin] at hsph hunit hunit_real; norm_num at hsph hunit hunit_real
  have h4pi : 2 * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * Real.pi := by
    have hg : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((3 : ℝ) / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
      rw [show ((3 : ℝ) / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hg, hpow]; field_simp [hsp]; ring
  rw [h4pi] at hunit_real
  rw [hsph, ← hunit, hunit_real, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]

private theorem norm_mgradient_euclideanExpandingIMCF {r₀ : ℝ} (hr₀ : 0 < r₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x‖ = 2 / ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hev : euclideanExpandingIMCF r₀ =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.log (‖y‖ / r₀) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦
      euclideanExpandingIMCF_of_ne_zero r₀ hy
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ / r₀)
      ((r₀⁻¹ * ‖x‖⁻¹) • innerSL ℝ x) x := by
    simpa [div_eq_inv_mul, smul_smul] using (TauCeti.hasFDerivAt_norm_of_ne hx).const_mul r₀⁻¹
  have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.log (‖y‖ / r₀))
      ((2 / ‖x‖ ^ 2) • innerSL ℝ x) x := by
    refine (((Real.hasDerivAt_log (div_pos hnx hr₀).ne').comp_hasFDerivAt x hdiv).const_mul 2
      ).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, coe_innerSL_apply]; field_simp [hnx.ne', hr₀.ne']
  have hmg : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x =
      ((2 / ‖x‖ ^ 2) • x : EuclideanSpace ℝ (Fin 3)) := by
    refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
    rw [hev.mvfderiv_eq, mvfderiv_eq_fderiv_apply, hlog.fderiv]
    let v' : EuclideanSpace ℝ (Fin 3) := v
    change inner ℝ ((2 / ‖x‖ ^ 2) • x) v' = ((2 / ‖x‖ ^ 2) • innerSL ℝ x) v'
    rw [real_inner_smul_left]; rfl
  have hsq : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x‖ ^ 2 =
      (2 / ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hmg]
    change inner ℝ ((2 / ‖x‖ ^ 2) • x) ((2 / ‖x‖ ^ 2) • x) = (2 / ‖x‖) ^ 2
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnx.ne']
  nlinarith [norm_nonneg (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x),
    div_nonneg zero_le_two hnx.le]

/-- **Base-case (under standard Lean axioms) calibration (Euclidean expanding spheres).** On
$\mathbb{R}^3$, for every $r_0 > 0$ and $t \ge 0$, `euclideanExpandingIMCF r₀` satisfies
$\{u < t\} = B(0, r_0 e^{t/2})$, $\partial\{u < t\} = S(0, r_0 e^{t/2})$, area
$4\pi r_0^2 e^t$, classical sphere mean curvature norm
$\lVert H_{S(0, r_0 e^{t/2})}(x) \rVert = 2 / (r_0 e^{t/2}) = \lVert \nabla u(x) \rVert$,
intrinsic Willmore energy $16\pi$, and intrinsic Hawking mass $0 = m_{\mathrm{ADM}}(\mathbb{R}^3)$,
while $\mathbb{R}^3$ has no closed minimal surfaces. -/
theorem euclideanExpandingIMCF_properties {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
        fun _ _ _ ↦ rfl⟩⟩
    (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x‖ = 2 / ‖x‖) ∧
    (∀ t : ℝ, 0 ≤ t →
      {x : EuclideanSpace ℝ (Fin 3) | euclideanExpandingIMCF r₀ x < t} =
        Metric.ball 0 (r₀ * Real.exp (t / 2)) ∧
      frontier {x : EuclideanSpace ℝ (Fin 3) | euclideanExpandingIMCF r₀ x < t} =
        Metric.sphere 0 (r₀ * Real.exp (t / 2)) ∧
      riemannianSurfaceArea 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (Metric.sphere 0 (r₀ * Real.exp (t / 2))) = 4 * Real.pi * r₀ ^ 2 * Real.exp t ∧
      (∀ x ∈ Metric.sphere 0 (r₀ * Real.exp (t / 2)),
        ‖euclideanSphereMeanCurvatureVec (r₀ * Real.exp (t / 2)) x‖ =
          2 / (r₀ * Real.exp (t / 2)) ∧
        ‖euclideanSphereMeanCurvatureVec (r₀ * Real.exp (t / 2)) x‖ =
          ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x‖) ∧
      surfaceWillmoreEnergy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (Metric.sphere 0 (r₀ * Real.exp (t / 2)))
          (fun x ↦ (NormedSpace.fromTangentSpace x).symm
            (euclideanSphereMeanCurvatureVec (r₀ * Real.exp (t / 2)) x)) = 16 * Real.pi ∧
      surfaceHawkingMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (Metric.sphere 0 (r₀ * Real.exp (t / 2)))
          (fun x ↦ (NormedSpace.fromTangentSpace x).symm
            (euclideanSphereMeanCurvatureVec (r₀ * Real.exp (t / 2)) x)) = 0) ∧
    HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (n := 2) id 0 ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      ¬ IsClosedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)) 2 S) := by
  dsimp only
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  refine ⟨fun x hx ↦ norm_mgradient_euclideanExpandingIMCF hr₀ hx, fun t ht ↦ ?_,
    euclidean_hasADMMass_zero 2,
    fun S ↦ not_isClosedMinimalSubmanifold_euclidean (by norm_num) S⟩
  set r := r₀ * Real.exp (t / 2)
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  have hsub : {x : EuclideanSpace ℝ (Fin 3) | euclideanExpandingIMCF r₀ x < t} =
      Metric.ball 0 r := by
    ext x; simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    by_cases hx : x = 0
    · subst hx; simp only [euclideanExpandingIMCF_def, ↓reduceIte, norm_zero]
      exact ⟨fun _ ↦ hr, fun _ ↦ by linarith⟩
    · rw [euclideanExpandingIMCF_of_ne_zero r₀ hx]
      have hpos : 0 < ‖x‖ / r₀ := div_pos (norm_pos_iff.mpr hx) hr₀
      constructor
      · intro hlt
        have h2 : ‖x‖ / r₀ < Real.exp (t / 2) := by
          rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr (by linarith)
        exact (div_lt_iff₀ hr₀).mp h2 |>.trans_eq (mul_comm _ _)
      · intro hlt
        have h2 : Real.log (‖x‖ / r₀) < t / 2 := by
          rw [← Real.log_exp (t / 2)]
          exact Real.log_lt_log hpos ((div_lt_iff₀ hr₀).mpr (hlt.trans_eq (mul_comm _ _)))
        linarith
  have hfront : frontier {x : EuclideanSpace ℝ (Fin 3) | euclideanExpandingIMCF r₀ x < t} =
      Metric.sphere 0 r := by
    rw [hsub, frontier, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) hr.ne', isOpen_ball.interior_eq,
      closedBall_sdiff_ball]
  have harea : riemannianSurfaceArea 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (Metric.sphere 0 r) = 4 * Real.pi * r₀ ^ 2 * Real.exp t := by
    rw [riemannianSurfaceArea_def, riemannianSurfaceMeasure_euclidean3,
      euclideanHausdorffMeasure_sphere_three hr, ENNReal.toReal_ofReal (by positivity)]
    have hexp : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
    calc 4 * Real.pi * (r₀ * Real.exp (t / 2)) ^ 2 = 4 * Real.pi * r₀ ^ 2 * Real.exp (t / 2) ^ 2 :=
          by ring
      _ = 4 * Real.pi * r₀ ^ 2 * Real.exp t := by rw [hexp]
  have hHnorm : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
      ‖euclideanSphereMeanCurvatureVec r x‖ = 2 / r := fun x hx ↦ by
    have hnx : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    rw [euclideanSphereMeanCurvatureVec_def, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 2 / r ^ 2), hnx]
    field_simp [hr.ne']
  have hHmatch : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
      ‖euclideanSphereMeanCurvatureVec r x‖ = 2 / r ∧
      ‖euclideanSphereMeanCurvatureVec r x‖ =
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanExpandingIMCF r₀) x‖ := fun x hx ↦ by
    have hnx : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have h1 := hHnorm x hx
    refine ⟨h1, h1.trans ?_⟩
    rw [norm_mgradient_euclideanExpandingIMCF hr₀ (norm_pos_iff.mp (hnx.symm ▸ hr)), hnx]
  let Hvec : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm (euclideanSphereMeanCurvatureVec r x)
  have hwill : surfaceWillmoreEnergy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (Metric.sphere 0 r) Hvec = 16 * Real.pi := by
    rw [surfaceWillmoreEnergy_def, riemannianSurfaceMeasure_euclidean3]
    have hcongr : Set.EqOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖Hvec x‖ ^ 2)
        (fun _ ↦ (2 / r) ^ 2) (Metric.sphere 0 r) := fun x hx ↦ by
      dsimp only
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (euclideanSphereMeanCurvatureVec r x) (euclideanSphereMeanCurvatureVec r x) =
        (2 / r) ^ 2
      rw [real_inner_self_eq_norm_sq, hHnorm x hx]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const, smul_eq_mul,
      Measure.real, euclideanHausdorffMeasure_sphere_three hr,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [hr.ne']; ring
  exact ⟨hsub, hfront, harea, hHmatch, hwill, by
    rw [surfaceHawkingMass_def, hwill, TauCeti.hawkingMassFormula_sixteen_pi]⟩

/-- The punctured Euclidean space `schwarzschildDomain 0 = ℝ³ \ {0}` is preconnected. -/
theorem preconnectedSpace_schwarzschildDomain_zero :
    PreconnectedSpace (schwarzschildDomain 0) := by
  have hcompl : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =
      (schwarzschildDomain 0 : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    change x ≠ 0 ↔ x ∈ schwarzschildDomain 0
    rw [mem_schwarzschildDomain_iff, norm_pos_iff]
  have hconn : IsConnected (schwarzschildDomain 0 : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hcompl]
    exact isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
  exact (isConnected_iff_connectedSpace.mp hconn).toPreconnectedSpace

/-- **Base-Case (under standard Lean axioms) Witness 2 (Schwarzschild minimal horizon).** For every
$m > 0$, the
isotropic spatial Schwarzschild $3$-manifold has horizon area $16\pi m^2$, vanishing intrinsic
Willmore energy for $H = 0$, Hawking mass $m_{\mathrm{H}}(16\pi m^2, 0) = m$ equal to its ADM
mass, and a closed connected minimal horizon sphere. -/
theorem schwarzschildHorizon_hawkingMass_eq_admMass {m : ℝ} (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : PreconnectedSpace (schwarzschildDomain 0) := preconnectedSpace_schwarzschildDomain_zero
    let M := TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    let _ : PreconnectedSpace M :=
      withMetric_preconnectedSpace (positiveMassSchwarzschildMetric m hm)
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let S₂ := TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (2 * m) (by positivity))
    let hr₀ : max 0 (-m / 2) ≤ 0 :=
      max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) zero_le_two)
    TauCeti.riemannianTotalVolume (𝓡 2) S₂ = 16 * Real.pi * m ^ 2 ∧
      TauCeti.hawkingMassFormula (TauCeti.riemannianTotalVolume (𝓡 2) S₂) 0 = m ∧
      surfaceWillmoreEnergy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
        (schwarzschildHorizonSet m hm) (fun _ ↦ 0) = 0 ∧
      surfaceHawkingMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
        (schwarzschildHorizonSet m hm) (fun _ ↦ 0) =
        Real.sqrt (riemannianSurfaceArea 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
          (schwarzschildHorizonSet m hm) / (16 * Real.pi)) ∧
      HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (schwarzschildExteriorChart m 0 hr₀) m ∧
      IsClosedConnectedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M 2
        (schwarzschildHorizonSet m hm) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : PreconnectedSpace (schwarzschildDomain 0) := preconnectedSpace_schwarzschildDomain_zero
  let M := TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)
  let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
  let _ : PreconnectedSpace M :=
    withMetric_preconnectedSpace (positiveMassSchwarzschildMetric m hm)
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hbase := schwarzschildHorizon_minimal_and_penrose_eq hm
  refine ⟨hbase.2.2.2.2.1, ?_, surfaceWillmoreEnergy_zero _ _ _,
    surfaceHawkingMass_of_willmore_eq_zero _ _ (surfaceWillmoreEnergy_zero _ _ _),
    isotropicSchwarzschildMetric_hasADMMass _, hbase.2.2.2.1⟩
  rw [TauCeti.hawkingMassFormula_zero_right]; exact hbase.2.2.2.2.2

/-- **Sharpness (under standard Lean axioms) Counterexample (necessity of $R_g \ge 0$ for the
  Penrose
inequality).**
For every $-2 < m < 0$, the complete single-ended asymptotically flat Plummer $3$-manifold has
strictly negative scalar curvature everywhere and ADM mass $m < 0$, violating
$\sqrt{A / (16\pi)} \le m$ for every $A > 0$. -/
theorem plummerMetric_penrose_neg_scalar_counterexample {m : ℝ} (hm_lo : -2 < m) (hm_neg : m < 0) :
    let _ : T3Space (TauCeti.WithMetric (plummerMetric m hm_lo)) :=
      (TauCeti.WithMetric.homeomorph (plummerMetric m hm_lo)).symm.t3Space
    let _ : PreconnectedSpace (TauCeti.WithMetric (plummerMetric m hm_lo)) :=
      withMetric_preconnectedSpace (plummerMetric m hm_lo)
    @CompleteSpace (TauCeti.WithMetric (plummerMetric m hm_lo))
        (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (TauCeti.WithMetric (plummerMetric m hm_lo))).toUniformSpace ∧
      IsAsymptoticallyFlatSingleEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (plummerMetric m hm_lo)) 2 1 1
        (TauCeti.WithMetric.toWithMetric (plummerMetric m hm_lo)) ∧
      HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric.toWithMetric (plummerMetric m hm_lo)) m ∧
      (∀ x : TauCeti.WithMetric (plummerMetric m hm_lo),
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (TauCeti.WithMetric (plummerMetric m hm_lo))).scalarCurvature x < 0) ∧
      ∀ A : ℝ, 0 < A → ¬ Real.sqrt (A / (16 * Real.pi)) ≤ m := by
  let _ : T3Space (TauCeti.WithMetric (plummerMetric m hm_lo)) :=
    (TauCeti.WithMetric.homeomorph (plummerMetric m hm_lo)).symm.t3Space
  let _ : PreconnectedSpace (TauCeti.WithMetric (plummerMetric m hm_lo)) :=
    withMetric_preconnectedSpace (plummerMetric m hm_lo)
  have hpl := plummerMetric_neg_mass_counterexample hm_lo hm_neg
  refine ⟨hpl.1, hpl.2.1, hpl.2.2.1, hpl.2.2.2, fun A _ hle ↦ ?_⟩
  linarith [Real.sqrt_nonneg (A / (16 * Real.pi))]

end WitnessesAndSharpness

/-! ### 4. Under standard Lean axioms, noncompactness of asymptotically flat ends and domain
regularity -/

section TopologicalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Every smooth $3$-manifold admitting an asymptotically flat end is noncompact:
the pulled-back Riemannian volume of the exterior region $\{\lVert x \rVert > R_1\}$ is infinite. -/
theorem not_isCompact_univ_of_isAsymptoticallyFlatEnd [T3Space M] [LindelofSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 3) {R τ : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (haf : IsAsymptoticallyFlatEnd I M 2 R τ Ψ) :
    ¬ IsCompact (Set.univ : Set M) := by
  intro hcompM
  obtain ⟨-, hτ, -, hinj, hcmd, hmf_inj, ⟨C, -, hC⟩, -⟩ := (isAsymptoticallyFlatEnd_iff I).mp haf
  have hτpos : 0 < τ := by norm_num at hτ; linarith
  have htend : Tendsto (fun r : ℝ ↦ C * r ^ (-τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hτpos).const_mul C
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  set R₁ : ℝ := max R (max R₀ 1)
  set s : Set (EuclideanSpace ℝ (Fin 3)) := {x | R₁ < ‖x‖}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_norm
  have hs_sub : s ⊆ {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} :=
    fun x (hx : R₁ < ‖x‖) ↦ lt_of_le_of_lt (le_max_left R _) hx
  have hld : IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I 1 Ψ s := fun ⟨x, hx⟩ ↦
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
      ((hcmd.of_le (by simp)).mono hs_sub) hs_open hx BoundarylessManifold.isInteriorPoint le_rfl
      (hmf_inj x (hs_sub hx)) (by rw [finrank_euclideanSpace_fin, hdim])
  let Φ := hld.partialDiffeomorphOfInjOn hs_open (hinj.mono hs_sub)
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hvol := Φ.setLIntegral_riemannianVolume_eq one_ne_zero b (fun _ ↦ 1)
  simp only [Φ, lintegral_one, Measure.restrict_apply_univ, mul_one,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn] at hvol
  have hjac : ∀ x ∈ s, (1 / 2 : ℝ) ≤ TauCeti.riemannianJacobian (I := I) b Ψ x := by
    intro x (hx : R₁ < ‖x‖)
    have hR0x : R₀ ≤ ‖x‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx.le
    have hbound (i j : Fin 3) :
        |pulledBackMetricCoeff I Ψ x i j - (if i = j then 1 else 0)| ≤ 1 / 100 :=
      (hC x (hs_sub hx) i j).1.trans (hR₀ ‖x‖ hR0x).le
    have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Ψ x (b i)) =
        Matrix.of (fun i j : Fin 3 ↦ pulledBackMetricCoeff I Ψ x i j) := by
      ext i j; simp [Matrix.gram_apply, pulledBackMetricCoeff_def, b]
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram]
    set A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of (fun i j : Fin 3 ↦ pulledBackMetricCoeff I Ψ x i j)
    have hd (i : Fin 3) : 99 / 100 ≤ A i i ∧ |A i i| ≤ 101 / 100 := by
      have h := abs_sub_le_iff.mp (hbound i i); simp only [ite_true] at h
      simp only [A, Matrix.of_apply]
      exact ⟨by linarith [h.2], abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have ho (i j : Fin 3) (hij : i ≠ j) : |A i j| ≤ 1 / 100 := by
      simpa [A, hij] using hbound i j
    have hmul3 {u v w a c d : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ c) (hw : |w| ≤ d)
        (ha : 0 ≤ a) (hc : 0 ≤ c) (_hd' : 0 ≤ d) : |u * v * w| ≤ a * c * d := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) ha) hw (abs_nonneg _) (mul_nonneg ha hc)
    have hdet : (1 / 4 : ℝ) ≤ A.det := by
      rw [Matrix.det_fin_three]
      have h00 := hd 0; have h11 := hd 1; have h22 := hd 2
      have h01 := ho 0 1 (by decide); have h10 := ho 1 0 (by decide)
      have h02 := ho 0 2 (by decide); have h20 := ho 2 0 (by decide)
      have h12 := ho 1 2 (by decide); have h21 := ho 2 1 (by decide)
      have h01_ge : (99 / 100 : ℝ) ^ 2 ≤ A 0 0 * A 1 1 := by nlinarith [h00.1, h11.1]
      have hdiag : (99 / 100 : ℝ) ^ 3 ≤ A 0 0 * A 1 1 * A 2 2 := by nlinarith [h01_ge, h22.1]
      have hp1 := abs_le.mp (hmul3 h01 h12 h20 (by norm_num) (by norm_num) (by norm_num))
      have hp2 := abs_le.mp (hmul3 h02 h10 h21 (by norm_num) (by norm_num) (by norm_num))
      have hp3 := abs_le.mp (hmul3 h00.2 h12 h21 (by norm_num) (by norm_num) (by norm_num))
      have hp4 := abs_le.mp (hmul3 h01 h10 h22.2 (by norm_num) (by norm_num) (by norm_num))
      have hp5 := abs_le.mp (hmul3 h02 h11.2 h20 (by norm_num) (by norm_num) (by norm_num))
      linarith
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt A.det := Real.sqrt_le_sqrt hdet
  have hs_top : b.addHaar s = ⊤ := by
    by_contra hne_top
    have hcb : sᶜ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁ := by
      ext x; simp [s, Metric.mem_closedBall, dist_zero_right]
    have hsc_lt : b.addHaar sᶜ < ⊤ := by
      rw [hcb]; exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁).measure_lt_top
    have huniv_lt : b.addHaar Set.univ < ⊤ := by
      rw [← Set.union_compl_self s]
      exact (measure_union_le s sᶜ).trans_lt
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne_top, hsc_lt⟩)
    exact huniv_lt.ne (measure_univ_of_isAddLeftInvariant b.addHaar)
  have hvol_top : TauCeti.riemannianVolume I M (Ψ '' s) = ⊤ := by
    rw [eq_top_iff, hvol]
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) * b.addHaar s := by
          rw [hs_top, ENNReal.mul_top (by positivity)]
      _ = ∫⁻ _ in s, ENNReal.ofReal (1 / 2) ∂b.addHaar := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b Ψ x) ∂b.addHaar :=
          setLIntegral_mono' hs_open.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal (hjac x hx)
  exact hcompM.measure_lt_top.ne (top_unique <| hvol_top ▸ measure_mono (subset_univ _))

private lemma hypersurface_flat_nbhd [I.Boundaryless] (hdim : Module.finrank ℝ E = 3)
    {S : Set M} (hsmooth : IsCompactSmoothHypersurface I M S) {p : M} (hp : p ∈ S) :
    ∃ (eProd : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E)
      (φ : PartialEquiv M E) (U : Set M) (a : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ IsOpen U ∧ p ∈ U ∧ IsOpen φ.target ∧ ContinuousOn φ.symm φ.target ∧
      U ⊆ φ.source ∧
      (∀ q ∈ Metric.ball a ε ×ˢ Metric.ball (0 : ℝ) ε,
        eProd q ∈ φ.target ∧ φ.symm (eProd q) ∈ U ∧
        eProd.symm (φ (φ.symm (eProd q))) = q) ∧
      (∀ z ∈ U, eProd.symm (φ z) ∈ Metric.ball a ε ×ˢ Metric.ball (0 : ℝ) ε ∧
        φ.symm (eProd (eProd.symm (φ z))) = z ∧ (z ∈ S ↔ (eProd.symm (φ z)).2 = 0)) := by
  rcases (isCompactSmoothHypersurface_iff I M S).mp hsmooth with
    ⟨X, _, _, _, _, hChart, hMan, _, _, f, hf, hrange⟩
  obtain ⟨x, rfl⟩ : p ∈ Set.range f := hrange.symm ▸ hp
  have h := hf.isImmersion.isImmersionAt x
  have hfd_prod : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × h.complement) :=
    Module.Finite.equiv h.equiv.symm.toLinearEquiv
  have hfd_comp : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) h.complement)
      LinearMap.inr_injective
  have hfin1 : Module.finrank ℝ h.complement = 1 := by
    have hsum := Module.finrank_prod (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)) (M' := h.complement)
    rw [h.equiv.toLinearEquiv.finrank_eq, hdim, finrank_euclideanSpace_fin] at hsum; omega
  let e₁ : ℝ ≃L[ℝ] h.complement :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self, hfin1])
  let eProd : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).prodCongr e₁).trans h.equiv
  obtain ⟨W, hW, hWf⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp h.domChart.open_source
  let φ := h.codChart.extend I; let ψ := h.domChart.extend (𝓡 2)
  let Φ : M → EuclideanSpace ℝ (Fin 2) × ℝ := fun z ↦ eProd.symm (φ z)
  let Ψinv : EuclideanSpace ℝ (Fin 2) × ℝ → M := fun q ↦ φ.symm (eProd q)
  set a : EuclideanSpace ℝ (Fin 2) := ψ x
  have hx_dom : x ∈ ψ.source := by
    simpa only [ψ, OpenPartialHomeomorph.extend_source] using h.mem_domChart_source
  have hφ_f (y : X) (hy : y ∈ h.domChart.source) : φ (f y) = eProd (ψ y, 0) := by
    have hy' : y ∈ (h.domChart.extend (𝓡 2)).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using hy
    have hw := h.writtenInCharts ((h.domChart.extend (𝓡 2)).map_source hy')
    simp only [Function.comp_apply, (h.domChart.extend (𝓡 2)).left_inv hy'] at hw
    simpa [φ, ψ, eProd] using hw
  have hφ_fx : φ (f x) = eProd (a, 0) := hφ_f x h.mem_domChart_source
  have hfx_src : f x ∈ φ.source := by
    simpa only [φ, OpenPartialHomeomorph.extend_source] using h.mem_codChart_source
  have hΨinv_cont : ContinuousOn Ψinv (eProd ⁻¹' φ.target) :=
    h.codChart.continuousOn_extend_symm.comp eProd.continuous.continuousOn (fun _ hq ↦ hq)
  have hT_open : IsOpen ((eProd ⁻¹' φ.target ∩ Ψinv ⁻¹' W) ∩ (ψ.target ×ˢ Set.univ)) :=
    (hΨinv_cont.isOpen_inter_preimage
      (h.codChart.isOpen_extend_target.preimage eProd.continuous) hW).inter
      (h.domChart.isOpen_extend_target.prod isOpen_univ)
  have hxW : f x ∈ W := by change x ∈ f ⁻¹' W; rw [hWf]; exact h.mem_domChart_source
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hT_open (a, (0 : ℝ))
    ⟨⟨by change eProd (a, 0) ∈ φ.target; rw [← hφ_fx]; exact φ.map_source hfx_src,
      by change φ.symm (eProd (a, 0)) ∈ W; rwa [← hφ_fx, φ.left_inv hfx_src]⟩,
      ⟨ψ.map_source hx_dom, trivial⟩⟩
  set B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Metric.ball a ε ×ˢ Metric.ball (0 : ℝ) ε
  have hBsub : B ⊆ (eProd ⁻¹' φ.target ∩ Ψinv ⁻¹' W) ∩ (ψ.target ×ˢ Set.univ) :=
    fun ⟨u, t⟩ ⟨hu, ht⟩ ↦ hεsub <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hu, ht⟩
  have hΦ_cont : ContinuousOn Φ φ.source :=
    eProd.symm.continuous.continuousOn.comp h.codChart.continuousOn_extend (mapsTo_univ _ _)
  set U : Set M := (φ.source ∩ W) ∩ Φ ⁻¹' B
  have hU_open : IsOpen U := by
    have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := hΦ_cont.isOpen_inter_preimage h.codChart.isOpen_extend_source hB_open
    rw [show U = (φ.source ∩ Φ ⁻¹' B) ∩ W by ext z; simp [U]; tauto]
    exact h1.inter hW
  have hfx_U : f x ∈ U := ⟨⟨hfx_src, hxW⟩, by
    simp only [mem_preimage, Φ, hφ_fx, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨Metric.mem_ball_self hεpos, Metric.mem_ball_self hεpos⟩⟩
  refine ⟨eProd, φ, U, a, ε, hεpos, hU_open, hfx_U, h.codChart.isOpen_extend_target,
    h.codChart.continuousOn_extend_symm, fun _ hz ↦ hz.1.1, fun q hq ↦ ?_,
    fun z hz ↦ ⟨hz.2, ?_, ?_⟩⟩
  · have hqt : eProd q ∈ φ.target := (hBsub hq).1.1
    have hΦq : Φ (Ψinv q) = q := by
      simp only [Φ, Ψinv, φ.right_inv hqt, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hqt, ⟨⟨φ.map_target hqt, (hBsub hq).1.2⟩, by rwa [mem_preimage, hΦq]⟩, hΦq⟩
  · simp only [ContinuousLinearEquiv.apply_symm_apply]; exact φ.left_inv hz.1.1
  · constructor
    · intro hzS; obtain ⟨y, rfl⟩ : z ∈ Set.range f := hrange.symm ▸ hzS
      simp [hφ_f y (by rw [← hWf]; exact hz.1.2)]
    · intro h0; have hu_tgt : (Φ z).1 ∈ ψ.target := (hBsub hz.2).2.1
      set y : X := ψ.symm (Φ z).1
      have hy_src : y ∈ h.domChart.source := by
        simpa only [ψ, OpenPartialHomeomorph.extend_source] using ψ.map_target hu_tgt
      have hfy_src : f y ∈ φ.source := by
        simpa only [φ, OpenPartialHomeomorph.extend_source] using
          mem_preimage.mp (h.source_subset_preimage_source hy_src)
      have hφ_eq : φ (f y) = φ z := by
        rw [hφ_f y hy_src, ψ.right_inv hu_tgt]
        rw [show ((Φ z).1, (0 : ℝ)) = Φ z from Prod.ext rfl h0.symm]; simp [Φ]
      rw [← hrange]; exact ⟨y, by rw [← φ.left_inv hfy_src, hφ_eq, φ.left_inv hz.1.1]⟩

private lemma interior_closure_local_dichotomy [I.Boundaryless]
    (hdim : Module.finrank ℝ E = 3) {E₀ : Set M} (hopen : IsOpen E₀)
    (hsmooth : IsCompactSmoothHypersurface I M (frontier E₀)) {p : M} (hp : p ∈ frontier E₀) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      (U ∩ frontier E₀ ⊆ interior (closure E₀) ∨
        Disjoint (U ∩ frontier E₀) (interior (closure E₀))) := by
  set S : Set M := frontier E₀; set U₁ : Set M := interior (closure E₀)
  have hcl_eq : closure E₀ = E₀ ∪ S := by
    ext z; simp only [S, frontier, hopen.interior_eq, mem_union, Set.mem_sdiff]
    exact ⟨fun hz ↦ by by_cases _h : z ∈ E₀ <;> tauto, fun h ↦ h.elim (subset_closure ·) (·.1)⟩
  obtain ⟨eProd, φ, U, a, ε, hεpos, hU_open, hpU, hφ_tgt, hφ_symm, _hU_src, hΨ_spec, hU_spec⟩ :=
    hypersurface_flat_nbhd I M hdim hsmooth hp
  let Φ : M → EuclideanSpace ℝ (Fin 2) × ℝ := fun z ↦ eProd.symm (φ z)
  let Ψinv : EuclideanSpace ℝ (Fin 2) × ℝ → M := fun q ↦ φ.symm (eProd q)
  set B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Metric.ball a ε ×ˢ Metric.ball (0 : ℝ) ε
  set Bpos := Metric.ball a ε ×ˢ Set.Ioo 0 ε
  set Bneg := Metric.ball a ε ×ˢ Set.Ioo (-ε) 0
  have hBpos : Bpos ⊆ B := prod_mono Subset.rfl fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  have hBneg : Bneg ⊆ B := prod_mono Subset.rfl fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]
  have hΨ_cont : ContinuousOn Ψinv (eProd ⁻¹' φ.target) :=
    hφ_symm.comp eProd.continuous.continuousOn (fun _ hq ↦ hq)
  have hsplit (V : Set M) (hV : IsPreconnected V) (hdisj : Disjoint V S) :
      V ⊆ E₀ ∨ V ⊆ (closure E₀)ᶜ :=
    isPreconnected_iff_subset_of_disjoint.mp hV E₀ (closure E₀)ᶜ hopen
      isClosed_closure.isOpen_compl
      (fun z hz ↦ by
        by_cases hze : z ∈ E₀
        · exact Or.inl hze
        · by_cases hzc : z ∈ closure E₀
          · exact False.elim <| hdisj.le_bot ⟨hz, (hcl_eq ▸ hzc).resolve_left hze⟩
          · exact Or.inr hzc)
      (by ext z; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun _ hze hzc ↦ hzc (subset_closure hze))
  have hUpos_split : Ψinv '' Bpos ⊆ E₀ ∨ Ψinv '' Bpos ⊆ (closure E₀)ᶜ := hsplit (Ψinv '' Bpos)
    (((convex_ball a ε).isPreconnected.prod (convex_Ioo (0 : ℝ) ε).isPreconnected).image Ψinv
      (hΨ_cont.mono fun q hq ↦ (hΨ_spec q (hBpos hq)).1))
    (by rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hS
        exact hq.2.1.ne' ((hΨ_spec q (hBpos hq)).2.2 ▸
          ((hU_spec _ (hΨ_spec q (hBpos hq)).2.1).2.2).mp hS))
  have hUneg_split : Ψinv '' Bneg ⊆ E₀ ∨ Ψinv '' Bneg ⊆ (closure E₀)ᶜ := hsplit (Ψinv '' Bneg)
    (((convex_ball a ε).isPreconnected.prod (convex_Ioo (-ε) (0 : ℝ)).isPreconnected).image Ψinv
      (hΨ_cont.mono fun q hq ↦ (hΨ_spec q (hBneg hq)).1))
    (by rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hS
        exact hq.2.2.ne ((hΨ_spec q (hBneg hq)).2.2 ▸
          ((hU_spec _ (hΨ_spec q (hBneg hq)).2.1).2.2).mp hS))
  have hdisj_side (sgn : ℝ) (hsgn : |sgn| = 1)
      (hside : ∀ u ∈ Metric.ball a ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε, Ψinv (u, sgn * t) ∈ (closure E₀)ᶜ) :
      Disjoint (U ∩ S) U₁ := by
    rw [Set.disjoint_left]; rintro q ⟨hqU, hqS⟩ hqU₁
    have hq0 : (Φ q).2 = 0 := ((hU_spec q hqU).2.2).mp hqS
    have hpair : ((Φ q).1, (0 : ℝ)) = Φ q := Prod.ext rfl hq0.symm
    have hqB : ((Φ q).1, (0 : ℝ)) ∈ B := by rw [hpair]; exact (hU_spec q hqU).1
    have hq_eq : Ψinv ((Φ q).1, 0) = q := by rw [hpair]; exact (hU_spec q hqU).2.1
    have hcont_at : ContinuousAt Ψinv ((Φ q).1, (0 : ℝ)) :=
      hΨ_cont.continuousAt ((hφ_tgt.preimage eProd.continuous).mem_nhds (hΨ_spec _ hqB).1)
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp <|
      hcont_at.preimage_mem_nhds (isOpen_interior.mem_nhds (hq_eq.symm ▸ hqU₁))
    set t : ℝ := min (ε / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hεpos) (half_pos hδpos)
    refine hside (Φ q).1 (hU_spec q hqU).1.1 t ⟨ht_pos, by linarith [min_le_left (ε / 2) (δ / 2)]⟩
      (interior_subset (hδsub ?_))
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hδpos, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, hsgn, one_mul, abs_of_pos ht_pos]
    linarith [min_le_right (ε / 2) (δ / 2)]
  refine ⟨U, hU_open, hpU, ?_⟩
  rcases hUpos_split with hUposE | hUposC
  · rcases hUneg_split with hUnegE | hUnegC
    · left; refine inter_subset_left.trans (interior_maximal (fun z hz ↦ ?_) hU_open)
      have hz_eq : Ψinv (Φ z) = z := (hU_spec z hz).2.1
      have ht : |(Φ z).2| < ε := by
        simpa [Metric.mem_ball, Real.dist_eq] using (hU_spec z hz).1.2
      rcases lt_trichotomy (Φ z).2 0 with hneg | hzero | hpos
      · exact hz_eq ▸ subset_closure (hUnegE ⟨Φ z, ⟨(hU_spec z hz).1.1,
          (abs_lt.mp ht).1, hneg⟩, rfl⟩)
      · exact hcl_eq ▸ Or.inr (((hU_spec z hz).2.2).mpr hzero)
      · exact hz_eq ▸ subset_closure (hUposE ⟨Φ z, ⟨(hU_spec z hz).1.1,
          hpos, (abs_lt.mp ht).2⟩, rfl⟩)
    · exact Or.inr <| hdisj_side (-1) (by norm_num) fun u hu t ht ↦
        hUnegC ⟨(u, -1 * t), ⟨hu, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · exact Or.inr <| hdisj_side 1 (by norm_num) fun u hu t ht ↦
      hUposC ⟨(u, 1 * t), ⟨hu, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- On a connected noncompact boundaryless smooth $3$-manifold, every nonempty precompact open
domain whose topological frontier is a connected compact smooth embedded hypersurface is regular
open: $\mathrm{int}(\overline{E_0}) = E_0$. -/
theorem interior_closure_eq_of_isConnected_frontier [I.Boundaryless] [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (hnc : ¬ IsCompact (Set.univ : Set M))
    {E₀ : Set M} (hne : E₀.Nonempty) (hopen : IsOpen E₀) (hcompE : IsCompact (closure E₀))
    (hsmooth : IsCompactSmoothHypersurface I M (frontier E₀))
    (hconn : IsConnected (frontier E₀)) :
    interior (closure E₀) = E₀ := by
  set S : Set M := frontier E₀
  set U₁ : Set M := interior (closure E₀)
  have hcl_eq : closure E₀ = E₀ ∪ S := by
    ext z; simp only [S, frontier, hopen.interior_eq, mem_union, Set.mem_sdiff]
    exact ⟨fun hz ↦ by by_cases _h : z ∈ E₀ <;> tauto, fun h ↦ h.elim (subset_closure ·) (·.1)⟩
  set U₂ : Set M := ⋃ (U : Set M) (_ : IsOpen U ∧ Disjoint (U ∩ S) U₁), U
  have hU₂_open : IsOpen U₂ := isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1
  have hS_sub : S ⊆ U₁ ∪ U₂ := fun p hp ↦ by
    by_cases hp1 : p ∈ U₁
    · exact Or.inl hp1
    · obtain ⟨U, hUo, hpU, hUcase⟩ :=
        interior_closure_local_dichotomy I M hdim hopen hsmooth hp
      exact hUcase.elim (fun hsub ↦ False.elim (hp1 (hsub ⟨hpU, hp⟩)))
        (fun hdisj ↦ Or.inr (mem_iUnion₂.mpr ⟨U, ⟨hUo, hdisj⟩, hpU⟩))
  have hS_disj : S ∩ (U₁ ∩ U₂) = ∅ := by
    ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hpS hp1 hp2
    obtain ⟨U, ⟨_, hdisj⟩, hpU⟩ := mem_iUnion₂.mp hp2
    exact hdisj.le_bot ⟨⟨hpU, hpS⟩, hp1⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected U₁ U₂
      isOpen_interior hU₂_open hS_sub hS_disj with hS1 | hS2
  · have hcl_open : IsOpen (closure E₀) := by
      have heq : interior (closure E₀) = closure E₀ :=
        Subset.antisymm interior_subset fun z hz ↦
          (hcl_eq ▸ hz).elim (interior_maximal subset_closure hopen ·) (hS1 ·)
      rw [← heq]; exact isOpen_interior
    exact False.elim (hnc ((IsClopen.eq_univ ⟨isClosed_closure, hcl_open⟩
      (hne.mono subset_closure)) ▸ hcompE))
  · refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal subset_closure hopen)
    refine (hcl_eq ▸ interior_subset hz).resolve_right fun hzS ↦ ?_
    have : z ∈ S ∩ (U₁ ∩ U₂) := ⟨hzS, hz, hS2 hzS⟩
    rw [hS_disj] at this; exact this

end TopologicalRegularity

/-! ### 5. Tagged `@[megatheorem_corollary]` consequences of Schoen--Yau PMT -/

section SchoenYauCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [hI : I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
  (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
  {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) (hdim : Module.finrank ℝ E = n + 1)
  {R τ m : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
  (haf : IsAsymptoticallyFlatSingleEnd I M n R τ Ψ) (hm : HasADMMass I Ψ m)
include hI hcomp hR hn2 hn6 hdim haf hm

/-- **Zero-mass equivalence, nonpositive-mass flatness, and Euclidean rigidity under Schoen--Yau
PMT:** under the Schoen--Yau hypotheses, $m = 0 \iff m \le 0$, and if $m \le 0$ then $m = 0$, the
scalar and Riemann curvatures vanish identically, and $(M, g)$ is globally isometric to
$\mathbb{R}^{n+1}$. -/
@[megatheorem_corollary]
theorem schoen_yau_nonpos_mass_iff_and_flatness :
    (m = 0 ↔ m ≤ 0) ∧
      (m ≤ 0 →
        m = 0 ∧ (∀ x : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = 0) ∧
        (∀ (x : M) (u v w : TangentSpace I x),
          (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v w = 0) ∧
        Nonempty (TauCeti.RiemannianIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          M (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hiff : m = 0 ↔ m ≤ 0 :=
    ⟨fun h ↦ h.le,
      fun h ↦ le_antisymm h (schoen_yau_positive_mass_nonneg I M hn2 hn6 hdim hcomp hR haf hm)⟩
  refine ⟨hiff, fun hm_nonpos ↦ ?_⟩
  have hm0 : m = 0 := hiff.mpr hm_nonpos
  obtain ⟨Φ⟩ := schoen_yau_positive_mass_rigidity I M hn2 hn6 hdim hcomp hR haf (hm0 ▸ hm)
  refine ⟨hm0, fun x ↦ ?_, fun x u v w ↦ ?_, ⟨Φ⟩⟩
  · have h := Φ.isLocalRiemannianIsometry.scalarCurvature_map x
    rw [scalarCurvature_leviCivitaConnection_model_space] at h; exact h.symm
  · have hmap := Φ.isLocalRiemannianIsometry.mfderiv_curvatureTensor x u v w
    rw [curvatureTensor_leviCivitaConnection_model_space] at hmap
    simp only [LinearMap.zero_apply] at hmap
    obtain ⟨e, he⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x
    have hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Φ x) :=
      fun a b hab ↦ e.injective (by rwa [he, he])
    exact hinj (by rw [hmap, map_zero])

end SchoenYauCorollaries

end PaperLib.Geometry.GeometricFlow

end
