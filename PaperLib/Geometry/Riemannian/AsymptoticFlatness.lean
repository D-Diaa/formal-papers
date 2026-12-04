/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Asymptotically Flat Riemannian Ends, ADM Mass, and Concrete Models

Foundations (under standard Lean axioms) for asymptotically flat Riemannian ends, ADM mass, and
outermost minimal horizons, together with the exact area of the round unit 2-sphere, radial
conformal ADM mass and scalar curvature formulas, and complete concrete 3-dimensional models
(Euclidean space and the regularized positive/negative-mass Plummer 3-manifolds, including a
private positive-mass Plummer witness).

## Main definitions

- `PaperLib.Geometry.Riemannian.pulledBackMetricCoeff`,
  `PaperLib.Geometry.Riemannian.admFluxIntegrand`,
  `PaperLib.Geometry.Riemannian.admSphereFlux`,
  `PaperLib.Geometry.Riemannian.HasADMMass`,
  `PaperLib.Geometry.Riemannian.IsAsymptoticallyFlatEnd`,
  `PaperLib.Geometry.Riemannian.IsAsymptoticallyFlatSingleEnd`,
  `PaperLib.Geometry.Riemannian.IsOutermostMinimalHorizon`.
- `PaperLib.Geometry.Riemannian.plummerFactor`,
  `PaperLib.Geometry.Riemannian.plummerMetric`.

## Main results

- Coordinate, symmetry, and outermost-horizon API:
  `PaperLib.Geometry.Riemannian.pulledBackMetricCoeff_def`,
  `PaperLib.Geometry.Riemannian.pulledBackMetricCoeff_symm`,
  `PaperLib.Geometry.Riemannian.admFluxIntegrand_def`,
  `PaperLib.Geometry.Riemannian.admSphereFlux_def`,
  `PaperLib.Geometry.Riemannian.hasADMMass_iff`,
  `PaperLib.Geometry.Riemannian.HasADMMass.unique`,
  `PaperLib.Geometry.Riemannian.pulledBackMetricCoeff_id`,
  `PaperLib.Geometry.Riemannian.pulledBackMetricCoeff_toWithMetric_rescale`,
  `PaperLib.Geometry.Riemannian.admFluxIntegrand_id`,
  `PaperLib.Geometry.Riemannian.admSphereFlux_id`,
  `PaperLib.Geometry.Riemannian.isAsymptoticallyFlatEnd_iff`,
  `PaperLib.Geometry.Riemannian.isAsymptoticallyFlatSingleEnd_iff`,
  `PaperLib.Geometry.Riemannian.isOutermostMinimalHorizon_iff`,
  `PaperLib.Geometry.Riemannian.IsOutermostMinimalHorizon.isOpen`,
  `PaperLib.Geometry.Riemannian.IsOutermostMinimalHorizon.isConnected`.
- Area of the round unit 2-sphere:
  `PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_two`.
- Conformal and radial helpers:
  `PaperLib.Geometry.Riemannian.withMetric_preconnectedSpace`,
  `PaperLib.Geometry.Riemannian.scalarCurvature_withMetric`,
  `PaperLib.Geometry.Riemannian.admSphereFlux_of_radial_conformal`,
  `PaperLib.Geometry.Riemannian.isAsymptoticallyFlatEnd_of_one_add_pow_four`,
  `PaperLib.Geometry.Riemannian.scalarCurvature_conformal_euc3`.
- Euclidean base case (under standard Lean axioms):
  `PaperLib.Geometry.Riemannian.euclidean_completeSpace`,
  `PaperLib.Geometry.Riemannian.euclidean_hasADMMass_zero`,
  `PaperLib.Geometry.Riemannian.euclidean_isAsymptoticallyFlatSingleEnd`,
  `PaperLib.Geometry.Riemannian.euclidean_pmt_base_case`.
- Regularized Plummer 3-manifold (under standard Lean axioms; the positive-mass base-case witness
  is kept private, while negative-mass completeness and scalar-curvature sharpness are public):
  `PaperLib.Geometry.Riemannian.plummerFactor_def`,
  `PaperLib.Geometry.Riemannian.plummerFactor_pos`,
  `PaperLib.Geometry.Riemannian.plummerMetric_inner`,
  `PaperLib.Geometry.Riemannian.plummerMetric_scalarCurvature`,
  `PaperLib.Geometry.Riemannian.plummerMetric_hasADMMass`,
  `PaperLib.Geometry.Riemannian.plummerMetric_completeSpace`,
  `PaperLib.Geometry.Riemannian.plummerMetric_isAsymptoticallyFlatSingleEnd`,
  `PaperLib.Geometry.Riemannian.plummerMetric_neg_mass_counterexample`.

## References

- R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. **39**
  (1986), 661--693. DOI: `10.1002/cpa.3160390505`.
- R. Schoen and S.-T. Yau, *On the proof of the positive mass conjecture in general relativity*,
  Comm. Math. Phys. **65** (1979), 45--76. DOI: `10.1007/BF01940959`.
- G. Huisken and T. Ilmanen, *The inverse mean curvature flow and the Riemannian Penrose
  inequality*, J. Differential Geom. **59** (2001), 353--437. DOI: `10.4310/jdg/1090349447`.
- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics **201**, American
  Mathematical Society, Providence, RI, 2019. DOI: `10.1090/gsm/201`.
- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford University Press,
  Oxford, 2008. DOI: `10.1093/acprof:oso/9780199230723.001.0001`.

## Tags

asymptotic flatness, ADM mass, positive mass theorem, scalar curvature, minimal surface,
Plummer metric
-/

public section

universe u

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
open PaperLib.Geometry.MinimalSurface
  Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Asymptotically flat ends, ADM mass, and outermost minimal horizons -/

section ADMMassDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The `(i, j)`-coordinate component $g_{ij}(x) = g_{\Psi(x)}(d\Psi_x e_i, d\Psi_x e_j)$ of the
metric pulled back along $\Psi : \mathbb{R}^{n+1} \to M$. -/
def pulledBackMetricCoeff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) : ℝ :=
  inner ℝ
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I Ψ x (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I Ψ x (EuclideanSpace.single j 1))

theorem pulledBackMetricCoeff_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    pulledBackMetricCoeff I Ψ x i j =
      inner ℝ
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I Ψ x (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I Ψ x (EuclideanSpace.single j 1)) := by rfl

/-- The pulled-back coordinate metric matrix $g_{ij}(x) = (\Psi^* g)_{ij}(x)$ is symmetric in
$(i, j)$. -/
theorem pulledBackMetricCoeff_symm {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    pulledBackMetricCoeff I Ψ x i j = pulledBackMetricCoeff I Ψ x j i :=
  real_inner_comm _ _

/-- The pointwise ADM mass flux integrand
$\sum_{i,j} (\partial_j g_{ij} - \partial_i g_{jj}) \frac{x_i}{\|x\|}$. -/
def admFluxIntegrand {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    (fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) x (EuclideanSpace.single j 1) -
      fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y j j) x (EuclideanSpace.single i 1)) *
      (x i / ‖x‖)

theorem admFluxIntegrand_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    admFluxIntegrand I Ψ x =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y j j) x (EuclideanSpace.single i 1)) *
          (x i / ‖x‖) := by rfl

/-- The radius-$r$ ADM coordinate-sphere flux integral
$\frac{1}{2 n \mathrm{Vol}(S^n)} \int_{S^n} r^n \mathcal{F}_\Psi(r u)\,dV_{S^n}(u)$
(normalizing constant $16\pi$ when $n = 2$). -/
def admSphereFlux {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) (r : ℝ) : ℝ :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (1 / (2 * (n : ℝ) *
    TauCeti.riemannianTotalVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) *
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      r ^ n * admFluxIntegrand I Ψ (r • (u : EuclideanSpace ℝ (Fin (n + 1))))
      ∂TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

theorem admSphereFlux_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) (r : ℝ) :
    admSphereFlux I Ψ r =
      let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      (1 / (2 * (n : ℝ) *
        TauCeti.riemannianTotalVolume (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          r ^ n * admFluxIntegrand I Ψ (r • (u : EuclideanSpace ℝ (Fin (n + 1))))
          ∂TauCeti.riemannianVolume (𝓡 n)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by rfl

/-- The coordinate chart $\Psi : \mathbb{R}^{n+1} \to M$ has **ADM mass** $m \in \mathbb{R}$ if
`admSphereFlux I Ψ r` tends to $m$ as $r \to +\infty$. -/
def HasADMMass {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) (m : ℝ) : Prop :=
  Tendsto (admSphereFlux I Ψ) atTop (𝓝 m)

@[simp, grind =]
theorem hasADMMass_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) (m : ℝ) :
    HasADMMass I Ψ m ↔ Tendsto (admSphereFlux I Ψ) atTop (𝓝 m) := by rfl

/-- The ADM mass of a coordinate chart is unique when it exists. -/
theorem HasADMMass.unique {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M} {m₁ m₂ : ℝ}
    (h₁ : HasADMMass I Ψ m₁) (h₂ : HasADMMass I Ψ m₂) : m₁ = m₂ :=
  tendsto_nhds_unique h₁ h₂

end ADMMassDefs

section PulledBackEval

private theorem inner_euclideanSpace_single_one {n : ℕ} (i j : Fin (n + 1)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases h : i = j <;> simp [h]

@[simp]
theorem pulledBackMetricCoeff_id {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i j : Fin (n + 1)) :
    pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) id x i j =
      if i = j then 1 else 0 := by
  rw [pulledBackMetricCoeff_def, mfderiv_id]; exact inner_euclideanSpace_single_one i j

/-- For a conformally rescaled Euclidean metric $g = f\, g_{\mathrm{Euc}}$ on $\mathbb{R}^{n+1}$,
the pulled-back coordinate metric coefficients along `toWithMetric g` equal $f(x)\,\delta_{ij}$. -/
theorem pulledBackMetricCoeff_toWithMetric_rescale {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    let g := ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).ofLE le_top).rescale
      f hf hf_pos
    pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (TauCeti.WithMetric.toWithMetric g) x i j = f x * (if i = j then 1 else 0) := by
  intro g
  have hm (v : EuclideanSpace ℝ (Fin (n + 1))) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (TauCeti.WithMetric.toWithMetric g) x v) = v :=
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v
  rw [pulledBackMetricCoeff_def, TauCeti.WithMetric.inner_rescale, hm, hm,
    ContMDiffRiemannianMetric.ofLE_inner]
  exact congrArg (f x * ·) (inner_euclideanSpace_single_one i j)

@[simp]
theorem admFluxIntegrand_id {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    admFluxIntegrand 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) id x = 0 := by
  rw [admFluxIntegrand_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) id y i j) =
      fun _ ↦ if i = j then 1 else 0 := funext fun y ↦ pulledBackMetricCoeff_id y i j
  have h2 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) id y j j) =
      fun _ ↦ (1 : ℝ) := funext fun y ↦ by simp [pulledBackMetricCoeff_id]
  rw [h1, h2]; simp

@[simp]
theorem admSphereFlux_id {n : ℕ} (r : ℝ) :
    admSphereFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (n := n) id r = 0 := by
  simp [admSphereFlux_def, admFluxIntegrand_id]

end PulledBackEval

section AsymptoticallyFlatDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- A map $\Psi : \mathbb{R}^{n+1} \to M$ defines an **asymptotically flat end** of order
$\tau > (n - 1)/2$ outside radius $R > 0$ if $\Psi$ is a smooth diffeomorphic chart on
$\{\|x\| > R\}$ onto an open subset of $M$, $g_{ij} - \delta_{ij} = O(\|x\|^{-\tau})$,
$\partial g_{ij} = O(\|x\|^{-(\tau+1)})$, $\partial^2 g_{ij} = O(\|x\|^{-(\tau+2)})$, and
$R_g \circ \Psi \in L^1(\{\|x\| > R\})$. -/
def IsAsymptoticallyFlatEnd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (n : ℕ) (R τ : ℝ) (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) : Prop :=
  0 < R ∧ ((n : ℝ) - 1) / 2 < τ ∧
  IsOpen (Ψ '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖}) ∧
  Set.InjOn Ψ {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖} ∧
  ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ Ψ
    {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖} ∧
  (∀ x : EuclideanSpace ℝ (Fin (n + 1)), R < ‖x‖ →
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I Ψ x)) ∧
  (∃ C ≥ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R < ‖x‖ →
    ∀ i j : Fin (n + 1),
      |pulledBackMetricCoeff I Ψ x i j - (if i = j then 1 else 0)| ≤ C * ‖x‖ ^ (-τ) ∧
      ‖fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) x‖ ≤ C * ‖x‖ ^ (-(τ + 1)) ∧
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ pulledBackMetricCoeff I Ψ z i j) y) x‖ ≤
        C * ‖x‖ ^ (-(τ + 2))) ∧
  MeasureTheory.IntegrableOn
    (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature (Ψ x))
    {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖} MeasureTheory.volume

/-- A manifold $(M, g)$ has a **single asymptotically flat end** parametrized by $\Psi$ if $\Psi$
is an asymptotically flat end such that for every cutoff radius $R' \ge R$, the complement
$M \setminus \Psi(\{\|x\| > R'\})$ is compact, and for every $R' > R$, the closed exterior
$\Psi(\{\|x\| \ge R'\})$ is closed in $M$ (ensuring inner-boundary properness and ruling out
hidden ends or accumulation onto the compact core). -/
def IsAsymptoticallyFlatSingleEnd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (n : ℕ) (R τ : ℝ) (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) : Prop :=
  IsAsymptoticallyFlatEnd I M n R τ Ψ ∧
    (∀ R' : ℝ, R ≤ R' → IsCompact (Ψ '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R' < ‖x‖})ᶜ) ∧
    (∀ R' : ℝ, R < R' → IsClosed (Ψ '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R' ≤ ‖x‖}))

/-- An open connected exterior region $\Omega \subset M$ of a $3$-manifold containing
$\Psi(\{\|x\| > R\})$ has **outermost minimal horizon** $S = \partial\Omega$ if
$\overline{\Omega} \setminus \Psi(\{\|x\| > R\})$ is compact, $S$ is a closed minimal surface,
and $\Omega$ contains no closed minimal surfaces. -/
def IsOutermostMinimalHorizon (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Ψ : EuclideanSpace ℝ (Fin 3) → M) (R : ℝ) (Ω S : Set M) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} ⊆ Ω ∧
  IsCompact (closure Ω \ (Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖})) ∧
  frontier Ω = S ∧ IsClosedMinimalSubmanifold I M 2 S ∧
  ∀ S' ⊆ Ω, ¬ IsClosedMinimalSubmanifold I M 2 S'

theorem isAsymptoticallyFlatEnd_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {R τ : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M} :
    IsAsymptoticallyFlatEnd I M n R τ Ψ ↔
      0 < R ∧ ((n : ℝ) - 1) / 2 < τ ∧
      IsOpen (Ψ '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖}) ∧
      Set.InjOn Ψ {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖} ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ Ψ
        {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖} ∧
      (∀ x : EuclideanSpace ℝ (Fin (n + 1)), R < ‖x‖ →
        Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I Ψ x)) ∧
      (∃ C ≥ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R < ‖x‖ →
        ∀ i j : Fin (n + 1),
          |pulledBackMetricCoeff I Ψ x i j - (if i = j then 1 else 0)| ≤ C * ‖x‖ ^ (-τ) ∧
          ‖fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) x‖ ≤ C * ‖x‖ ^ (-(τ + 1)) ∧
          ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ pulledBackMetricCoeff I Ψ z i j) y) x‖ ≤
            C * ‖x‖ ^ (-(τ + 2))) ∧
      MeasureTheory.IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature (Ψ x))
        {x : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖x‖} MeasureTheory.volume := by rfl

theorem isAsymptoticallyFlatSingleEnd_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {R τ : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M} :
    IsAsymptoticallyFlatSingleEnd I M n R τ Ψ ↔
      IsAsymptoticallyFlatEnd I M n R τ Ψ ∧
        (∀ R' : ℝ, R ≤ R' → IsCompact (Ψ '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R' < ‖x‖})ᶜ) ∧
        (∀ R' : ℝ, R < R' →
          IsClosed (Ψ '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R' ≤ ‖x‖})) := by rfl

theorem isOutermostMinimalHorizon_iff {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R : ℝ} {Ω S : Set M} :
    IsOutermostMinimalHorizon I M Ψ R Ω S ↔
      IsOpen Ω ∧ IsConnected Ω ∧ Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} ⊆ Ω ∧
      IsCompact (closure Ω \ (Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖})) ∧
      frontier Ω = S ∧ IsClosedMinimalSubmanifold I M 2 S ∧
      ∀ S' ⊆ Ω, ¬ IsClosedMinimalSubmanifold I M 2 S' := by rfl

/-- The exterior region $\Omega$ of an outermost minimal horizon is open. -/
theorem IsOutermostMinimalHorizon.isOpen {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R : ℝ} {Ω S : Set M}
    (h : IsOutermostMinimalHorizon I M Ψ R Ω S) : IsOpen Ω := h.1

/-- The exterior region $\Omega$ of an outermost minimal horizon is connected. -/
theorem IsOutermostMinimalHorizon.isConnected {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} {R : ℝ} {Ω S : Set M}
    (h : IsOutermostMinimalHorizon I M Ψ R Ω S) : IsConnected Ω := h.2.1

end AsymptoticallyFlatDefs

/-! ### 2. Area of the round unit 2-sphere -/

section UnitSphereTwoArea

private theorem integral_Ioi_mul_stereographic_density :
    ∫ r in Ioi (0 : ℝ), r * (4 / (r ^ 2 + 4)) ^ 2 = 2 := by
  have hderiv (r : ℝ) : HasDerivAt (fun s : ℝ ↦ -(8 / (s ^ 2 + 4)))
      (r * (4 / (r ^ 2 + 4)) ^ 2) r := by
    convert (((hasDerivAt_pow 2 r).add_const 4).inv (by positivity)).const_mul (-8 : ℝ) using 1
    · funext s; simp only [Pi.inv_apply]; ring
    · field_simp; ring
  have hlim : Tendsto (fun s : ℝ ↦ -(8 / (s ^ 2 + 4))) atTop (𝓝 0) := by
    have h := tendsto_atTop_add_const_right _ (4 : ℝ) (tendsto_pow_atTop two_ne_zero)
    simpa [div_eq_mul_inv] using (h.inv_tendsto_atTop.const_mul (8 : ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hderiv r)
    (fun r hr ↦ by have : 0 < r := hr; positivity) hlim]; norm_num

private theorem integral_addHaar_borel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [m : MeasurableSpace F] [BorelSpace F]
    (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F) (f : F → ℝ) :
    (let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
      ∫ x, f x ∂b.addHaar) = ∫ x, f x ∂b.addHaar := by
  obtain rfl : m = borel F := BorelSpace.measurable_eq; rfl

/-- **Area of the round unit 2-sphere.** The Riemannian total volume of
$S^2 \subset \mathbb{R}^3$ with its induced round metric is $4\pi$. -/
theorem riemannianTotalVolume_sphere_two :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TauCeti.riemannianTotalVolume (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [TauCeti.riemannianTotalVolume_def]
  let p0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hchart : chartAt (EuclideanSpace ℝ (Fin 2)) p0 = stereographic' 2 (-p0) := rfl
  have hsrc : (chartAt (EuclideanSpace ℝ (Fin 2)) p0).source = ({-p0} : Set _)ᶜ := by
    ext x; rw [hchart, stereographic', OpenPartialHomeomorph.trans_source]
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, mem_univ _⟩⟩
  have hnull : TauCeti.riemannianVolume (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {-p0} = 0 := by
    rw [TauCeti.riemannianVolume_eq_zero_iff_image_of_subset
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (show ({-p0} : Set _) ⊆ (extChartAt (𝓡 2) (-p0)).source by simp), Set.image_singleton]
    exact measure_singleton _
  have huniv : (TauCeti.riemannianVolume (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).real Set.univ =
      ∫ _ in (chartAt (EuclideanSpace ℝ (Fin 2)) p0).source, (1 : ℝ)
        ∂TauCeti.riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, hsrc, Measure.real, Measure.real]; congr 1
    have hcompl := measure_union (μ := TauCeti.riemannianVolume (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      disjoint_compl_left (measurableSet_singleton (-p0))
    rwa [compl_union_self, hnull, add_zero] at hcompl
  have himg : extChartAt (𝓡 2) p0 '' (chartAt (EuclideanSpace ℝ (Fin 2)) p0).source = Set.univ := by
    rw [← extChartAt_source (I := 𝓡 2), PartialEquiv.image_source_eq_target]
    simp [extChartAt, hchart]
  rw [huniv, TauCeti.setIntegral_riemannianVolume_of_subset subset_rfl
    (chartAt (EuclideanSpace ℝ (Fin 2)) p0).open_source.measurableSet, himg, Measure.restrict_univ]
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let o := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let d : ℝ := o.toBasis.det b
  have hd_pos : 0 < |d| := abs_pos.mpr (o.toBasis.isUnit_det b).ne_zero
  have hdens (y : EuclideanSpace ℝ (Fin 2)) :
      TauCeti.chartVolumeDensity (I := 𝓡 2) p0 ((extChartAt (𝓡 2) p0).symm y) =
        (4 / (‖y‖ ^ 2 + 4)) ^ 2 * |d| := by
    have hy_mem : (extChartAt (𝓡 2) p0).symm y ∈
        (chartAt (EuclideanSpace ℝ (Fin 2)) p0).source := by
      simpa only [extChartAt_source] using
        (extChartAt (𝓡 2) p0).map_target (x := y) (by simp [extChartAt, hchart])
    have hgram : Riemannian.Tensor.chartGramMatrix (I := 𝓡 2) p0 ((extChartAt (𝓡 2) p0).symm y) =
        ((4 / (‖y‖ ^ 2 + 4)) ^ 2) • Matrix.gram ℝ b := by
      ext i j
      rw [Riemannian.Tensor.chartGramMatrix_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.gram_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL p0 _ i,
        Riemannian.Tensor.chartLocalFrame_eq_symmL p0 _ j,
        TangentBundle.symmL_trivializationAt hy_mem,
        (extChartAt (𝓡 2) p0).right_inv (by simp [extChartAt, hchart])]
      have hsymm_eq : ⇑(extChartAt (𝓡 2) p0).symm = ⇑(stereographic' 2 (-p0)).symm := rfl
      rw [hsymm_eq]; simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      exact TauCeti.inner_mfderiv_stereographic'_symm (-p0) y (b i) (b j)
    have hdet_gram : (Matrix.gram ℝ b).det = d ^ 2 := by
      rw [Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul, Matrix.det_conjTranspose]
      simp only [RCLike.star_def, conj_trivial, d, Module.Basis.det_apply]; rw [← sq]; rfl
    rw [TauCeti.chartVolumeDensity_def, hgram, Matrix.det_smul, Fintype.card_fin, hdet_gram,
      finrank_euclideanSpace_fin, ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by positivity)]
  simp_rw [smul_eq_mul, mul_one, hdens]
  rw [integral_addHaar_borel b (fun y ↦ (4 / (‖y‖ ^ 2 + 4)) ^ 2 * |d|)]
  have hhaar : b.addHaar = ((|d|⁻¹).toNNReal : ℝ≥0) •
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (parallelepiped b) =
        ENNReal.ofReal |d| := by rw [← o.addHaar_eq_volume, Measure.addHaar_parallelepiped]
    rw [Module.Basis.addHaar_eq_iff, smul_apply, Module.Basis.coe_parallelepiped, hvol]
    change ENNReal.ofReal |d|⁻¹ * ENNReal.ofReal |d| = 1
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd_pos.ne', ENNReal.ofReal_one]
  rw [hhaar, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr hd_pos.le), integral_mul_const]
  have hint : ∫ y : EuclideanSpace ℝ (Fin 2), (4 / (‖y‖ ^ 2 + 4)) ^ 2 = 4 * Real.pi := by
    rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun r : ℝ ↦ (4 / (r ^ 2 + 4)) ^ 2)]
    simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, Measure.real,
      EuclideanSpace.volume_ball_fin_two, one_pow, ENNReal.ofReal_one, one_mul, smul_eq_mul,
      integral_Ioi_mul_stereographic_density, ENNReal.toReal_ofReal Real.pi_nonneg]; ring
  rw [hint]; field_simp [hd_pos.ne']

end UnitSphereTwoArea

/-! ### 3. General radial conformal ADM mass, completeness, and decay helpers -/

section ConformalHelpers

/-- `WithMetric g` inherits preconnectedness from its underlying manifold `M`. -/
theorem withMetric_preconnectedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    PreconnectedSpace (TauCeti.WithMetric g) :=
  ⟨by
    have h := isPreconnected_univ.image (TauCeti.WithMetric.homeomorph g).symm
      (TauCeti.WithMetric.homeomorph g).symm.continuous.continuousOn
    rwa [Set.image_univ, (TauCeti.WithMetric.homeomorph g).symm.surjective.range_eq] at h⟩

/-- The scalar curvature of the metric-indexed manifold `WithMetric g` agrees with
`g.scalarCurvature`. -/
theorem scalarCurvature_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [T2Space (TauCeti.WithMetric g)] (x : TauCeti.WithMetric g) :
    (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric g)).scalarCurvature x =
      g.scalarCurvature x.ofWithMetric := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hiso : TauCeti.IsLocalRiemannianIsometry I I
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun _ ↦ by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨.refl ℝ _, rfl⟩
      inner_mfderiv := fun _ _ _ ↦ by rw [TauCeti.WithMetric.inner_def]; rfl }
  rw [g.scalarCurvature_def]; exact (hiso.scalarCurvature_map x).symm

private theorem admFluxIntegrand_of_radial_conformal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M} {ρ : ℝ → ℝ}
    (hcoeff : ∀ y ∈ U, ∀ i j : Fin (n + 1),
      pulledBackMetricCoeff I Ψ y i j = ρ ‖y‖ * (if i = j then 1 else 0))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hxU : x ∈ U) (hx0 : x ≠ 0)
    (hρ : DifferentiableAt ℝ ρ ‖x‖) :
    admFluxIntegrand I Ψ x = -(n : ℝ) * deriv ρ ‖x‖ := by
  have hdρ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ρ ‖y‖)
      (deriv ρ ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hρ.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx0)
  have hfderiv_coeff (i j k : Fin (n + 1)) :
      fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) x (EuclideanSpace.single k 1) =
        (if i = j then 1 else 0) * (deriv ρ ‖x‖ * (x k / ‖x‖)) := by
    have hev : (fun y ↦ pulledBackMetricCoeff I Ψ y i j) =ᶠ[𝓝 x]
        fun y ↦ (if i = j then 1 else 0) * ρ ‖y‖ := by
      filter_upwards [hU.mem_nhds hxU] with y hy; rw [hcoeff y hy i j, mul_comm]
    rw [hev.fderiv_eq, (hdρ.const_mul (if i = j then 1 else 0)).fderiv]
    simp only [smul_apply, smul_eq_mul, coe_innerSL_apply, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, div_eq_inv_mul]
  rw [admFluxIntegrand_def]
  have hinner (i : Fin (n + 1)) :
      ∑ j : Fin (n + 1),
          (fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) x (EuclideanSpace.single j 1) -
            fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y j j) x (EuclideanSpace.single i 1)) *
            (x i / ‖x‖) = -(n : ℝ) * deriv ρ ‖x‖ * (x i / ‖x‖) ^ 2 := by
    simp only [hfderiv_coeff, ↓reduceIte, one_mul, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum]
  have hnorm_sum : ∑ i : Fin (n + 1), (x i / ‖x‖) ^ 2 = 1 := by
    have hsq : ∑ i : Fin (n + 1), (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    simp_rw [div_pow, ← Finset.sum_div, hsq]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0))
  rw [hnorm_sum, mul_one]

/-- Exact radius-$r$ ADM sphere flux of a radially conformal metric $g_{ij}(y) = \rho(\|y\|)
\delta_{ij}$. -/
theorem admSphereFlux_of_radial_conformal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M} {ρ : ℝ → ℝ}
    (hcoeff : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), R < ‖y‖ → ∀ i j : Fin (n + 1),
      pulledBackMetricCoeff I Ψ y i j = ρ ‖y‖ * (if i = j then 1 else 0))
    {r : ℝ} (hr0 : 0 < r) (hrR : R < r) (hρ : DifferentiableAt ℝ ρ r) :
    admSphereFlux I Ψ r = -(1 / 2 : ℝ) * r ^ n * deriv ρ r := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [admSphereFlux_def]
  have hU : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | R < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hconst (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      r ^ n * admFluxIntegrand I Ψ (r • (u : EuclideanSpace ℝ (Fin (n + 1)))) =
        r ^ n * (-(n : ℝ) * deriv ρ r) := by
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin (n + 1)))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hru_ne : r • (u : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
      intro h; rw [h, norm_zero] at hnorm; linarith
    rw [admFluxIntegrand_of_radial_conformal hU hcoeff (by simpa [hnorm] using hrR) hru_ne
      (hnorm.symm ▸ hρ), hnorm]
  simp_rw [hconst]
  rw [integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def]
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := TauCeti.riemannianTotalVolume_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hvol_pos.ne', hn_pos.ne']

private theorem completeSpace_withMetric_of_conformal_lower_bound {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ x, c ^ 2 ≤ f x) :
    let g := ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).ofLE le_top).rescale
      f hf hf_pos
    let _ : T3Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t3Space
    let _ : PreconnectedSpace (TauCeti.WithMetric g) := withMetric_preconnectedSpace g
    @CompleteSpace (TauCeti.WithMetric g)
      (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (TauCeti.WithMetric g)).toUniformSpace := by
  intro g
  let _ : T3Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t3Space
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := withMetric_preconnectedSpace g
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TauCeti.WithMetric g)
  have hdist_low (p q : TauCeti.WithMetric g) :
      c * dist p.ofWithMetric q.ofWithMetric ≤ dist p q := by
    have hed : ENNReal.ofReal c * edist p.ofWithMetric q.ofWithMetric ≤
        riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p q := by
      refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
      let γ' : ℝ → EuclideanSpace ℝ (Fin d) := TauCeti.WithMetric.ofWithMetric ∘ γ
      have hγ' : CMDiff[Icc 0 1] 1 γ' :=
        TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ
      have hlen_le : ENNReal.ofReal c * pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' 0 1 ≤
          pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ 0 1 := by
        rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
        have hvel : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t 1 =
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
              TauCeti.WithMetric.ofWithMetric (γ t)
              (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ t 1) := by
          by_cases hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ t
          · exact mfderiv_comp_apply t
              (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt hmd 1
          · have hmd' : ¬ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t := fun h' ↦
              hmd ((funext fun s ↦ (TauCeti.WithMetric.toWithMetric_ofWithMetric g (γ s)).symm) ▸
                (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (γ' t)).mdifferentiableAt.comp t h')
            simp [mfderiv_zero_of_not_mdifferentiableAt hmd,
              mfderiv_zero_of_not_mdifferentiableAt hmd']
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_sq : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ t 1‖ ^ 2 =
            f (γ t).ofWithMetric * ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t 1‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_rescale,
            ContMDiffRiemannianMetric.ofLE_inner, ← hvel]
          change f (γ t).ofWithMetric *
            inner ℝ (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t 1)
              (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t 1) = _
          rw [real_inner_self_eq_norm_sq]
        have hsq_le : (c * ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t 1‖) ^ 2 ≤
            ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ t 1‖ ^ 2 := by
          rw [mul_pow, hnorm_sq]
          exact mul_le_mul_of_nonneg_right (hlow (γ t).ofWithMetric) (sq_nonneg _)
        nlinarith [norm_nonneg (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ t 1),
          norm_nonneg (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' t 1)]
      have hed_euc : edist p.ofWithMetric q.ofWithMetric ≤
          pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) γ' 0 1 := by
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
          p.ofWithMetric q.ofWithMetric]
        exact riemannianEDist_le_pathELength hγ' (by simp [γ', hγ0]) (by simp [γ', hγ1]) zero_le_one
      exact (mul_le_mul_of_nonneg_left hed_euc bot_le).trans hlen_le
    rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    calc ENNReal.ofReal (c * dist p.ofWithMetric q.ofWithMetric)
        = ENNReal.ofReal c * edist p.ofWithMetric q.ofWithMetric := by
          rw [ENNReal.ofReal_mul hc.le, edist_dist]
      _ ≤ riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p q := hed
      _ = ENNReal.ofReal (dist p q) := by
          rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) p q, edist_dist]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_euc : CauchySeq (fun k ↦ (u k).ofWithMetric) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu (c * ε) (mul_pos hc hε)
    exact ⟨N, fun j hj k hk ↦ by nlinarith [hN j hj k hk, hdist_low (u j) (u k)]⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_euc
  exact ⟨TauCeti.WithMetric.toWithMetric g x,
    ((TauCeti.WithMetric.continuous_toWithMetric.tendsto x).comp hx).congr
      fun k ↦ TauCeti.WithMetric.toWithMetric_ofWithMetric g (u k)⟩

private theorem decay_bounds_one_add_pow_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) {h : E → ℝ}
    (hh_cd : ContDiffOn ℝ 2 h {x : E | R < ‖x‖})
    (hh0 : ∀ x : E, R < ‖x‖ → |h x| ≤ A * ‖x‖ ^ (-1 : ℝ))
    (hh1 : ∀ x : E, R < ‖x‖ → ‖fderiv ℝ h x‖ ≤ A * ‖x‖ ^ (-2 : ℝ))
    (hh2 : ∀ x : E, R < ‖x‖ → ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ A * ‖x‖ ^ (-3 : ℝ)) :
    ∃ C ≥ (0 : ℝ), ∀ x : E, R < ‖x‖ →
      |(1 + a * h x) ^ 4 - 1| ≤ C * ‖x‖ ^ (-1 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ (1 + a * h y) ^ 4) x‖ ≤ C * ‖x‖ ^ (-2 : ℝ) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ (1 + a * h y) ^ 4)) x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
  let B : ℝ := 1 + |a| * A * R⁻¹
  let C0 : ℝ := |a| * (B ^ 3 + B ^ 2 + B + 1) * A
  let C1 : ℝ := 4 * |a| * B ^ 3 * A
  let C2 : ℝ := 12 * a ^ 2 * B ^ 2 * A ^ 2 * R⁻¹ + 4 * |a| * B ^ 3 * A
  let C : ℝ := max C0 (max C1 C2)
  have hU : IsOpen {x : E | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨C, le_trans (by positivity : (0 : ℝ) ≤ C0) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hnx : 0 < ‖x‖ := hR.trans hx
  have hinv_le : ‖x‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hx.le
  have hhx : |h x| ≤ A * ‖x‖⁻¹ := by simpa [Real.rpow_neg_one] using hh0 x hx
  have h1ax : |1 + a * h x| ≤ B := calc
    |1 + a * h x| ≤ 1 + |a| * |h x| := by simpa [abs_one, abs_mul] using abs_add_le 1 (a * h x)
    _ ≤ 1 + |a| * (A * R⁻¹) := by gcongr; exact hhx.trans (by gcongr)
    _ = B := by ring
  have hhd (y : E) (hy : R < ‖y‖) : DifferentiableAt ℝ h y :=
    (hh_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)
  have hfd_ev : ∀ y ∈ {z : E | R < ‖z‖},
      fderiv ℝ (fun z ↦ (1 + a * h z) ^ 4) y = (4 * a * (1 + a * h y) ^ 3) • fderiv ℝ h y := by
    intro y hy
    have hd1 : HasFDerivAt (fun z ↦ 1 + a * h z) (a • fderiv ℝ h y) y :=
      ((hhd y hy).hasFDerivAt.const_mul a).const_add 1
    have hd4 : HasFDerivAt (fun z ↦ (1 + a * h z) ^ 4)
        ((4 * a * (1 + a * h y) ^ 3) • fderiv ℝ h y) y := by
      convert (hasDerivAt_pow 4 (1 + a * h y)).comp_hasFDerivAt y hd1 using 1
      · rfl
      · rw [smul_smul]; congr 1; simp; ring
    exact hd4.fderiv
  refine ⟨?_, ?_, ?_⟩
  · have hfac : (1 + a * h x) ^ 4 - 1 =
        (a * h x) * ((1 + a * h x) ^ 3 + (1 + a * h x) ^ 2 + (1 + a * h x) + 1) := by ring
    have hpoly : |(1 + a * h x) ^ 3 + (1 + a * h x) ^ 2 + (1 + a * h x) + 1| ≤
        B ^ 3 + B ^ 2 + B + 1 := by
      have h3 : |(1 + a * h x) ^ 3| ≤ B ^ 3 := by rw [abs_pow]; gcongr
      have h2 : |(1 + a * h x) ^ 2| ≤ B ^ 2 := by rw [abs_pow]; gcongr
      linarith [abs_add_le ((1 + a * h x) ^ 3 + (1 + a * h x) ^ 2 + (1 + a * h x)) 1,
        abs_add_le ((1 + a * h x) ^ 3 + (1 + a * h x) ^ 2) (1 + a * h x),
        abs_add_le ((1 + a * h x) ^ 3) ((1 + a * h x) ^ 2), abs_one (α := ℝ)]
    rw [hfac, abs_mul, abs_mul, Real.rpow_neg_one]
    calc |a| * |h x| * |(1 + a * h x) ^ 3 + (1 + a * h x) ^ 2 + (1 + a * h x) + 1|
        ≤ |a| * (A * ‖x‖⁻¹) * (B ^ 3 + B ^ 2 + B + 1) := by gcongr
      _ = C0 * ‖x‖⁻¹ := by simp only [C0]; ring
      _ ≤ C * ‖x‖⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [hfd_ev x hx, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc 4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ h x‖
        ≤ 4 * |a| * B ^ 3 * (A * ‖x‖ ^ (-2 : ℝ)) := by gcongr; exact hh1 x hx
      _ = C1 * ‖x‖ ^ (-2 : ℝ) := by simp only [C1]; ring
      _ ≤ C * ‖x‖ ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · have hev : fderiv ℝ (fun y ↦ (1 + a * h y) ^ 4) =ᶠ[𝓝 x]
        (fun y ↦ 4 * a * (1 + a * h y) ^ 3) • fderiv ℝ h :=
      Filter.eventually_of_mem (hU.mem_nhds hx) hfd_ev
    have hd_coeff : HasFDerivAt (fun y ↦ 4 * a * (1 + a * h y) ^ 3)
        ((12 * a ^ 2 * (1 + a * h x) ^ 2) • fderiv ℝ h x) x := by
      have hd1 : HasFDerivAt (fun y ↦ 1 + a * h y) (a • fderiv ℝ h x) x :=
        ((hhd x hx).hasFDerivAt.const_mul a).const_add 1
      convert ((hasDerivAt_pow 3 (1 + a * h x)).comp_hasFDerivAt x hd1).const_mul (4 * a) using 1
      · rfl
      · rw [smul_smul, smul_smul]; congr 1; simp; ring
    have hd_fh : DifferentiableAt ℝ (fderiv ℝ h) x :=
      ((hh_cd.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hx)
    rw [hev.fderiv_eq, (hd_coeff.smul hd_fh.hasFDerivAt).fderiv]
    have hnorm_le :
        ‖(4 * a * (1 + a * h x) ^ 3) • fderiv ℝ (fderiv ℝ h) x +
            ((12 * a ^ 2 * (1 + a * h x) ^ 2) • fderiv ℝ h x).smulRight (fderiv ℝ h x)‖ ≤
          4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ (fderiv ℝ h) x‖ +
            12 * a ^ 2 * |1 + a * h x| ^ 2 * ‖fderiv ℝ h x‖ * ‖fderiv ℝ h x‖ := by
      have hterm1 :
          ‖(4 * a * (1 + a * h x) ^ 3) • fderiv ℝ (fderiv ℝ h) x‖ ≤
            4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ (fderiv ℝ h) x‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
        calc 4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ (fderiv ℝ h) x v‖
            ≤ 4 * |a| * |1 + a * h x| ^ 3 * (‖fderiv ℝ (fderiv ℝ h) x‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
          _ = 4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ (fderiv ℝ h) x‖ * ‖v‖ := by ring
      have hterm2 :
          ‖((12 * a ^ 2 * (1 + a * h x) ^ 2) • fderiv ℝ h x).smulRight (fderiv ℝ h x)‖ ≤
            12 * a ^ 2 * |1 + a * h x| ^ 2 * ‖fderiv ℝ h x‖ * ‖fderiv ℝ h x‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12), abs_pow, sq_abs]
        simp only [abs_pow]; exact le_rfl
      calc ‖(4 * a * (1 + a * h x) ^ 3) • fderiv ℝ (fderiv ℝ h) x +
              ((12 * a ^ 2 * (1 + a * h x) ^ 2) • fderiv ℝ h x).smulRight (fderiv ℝ h x)‖
          ≤ ‖(4 * a * (1 + a * h x) ^ 3) • fderiv ℝ (fderiv ℝ h) x‖ +
              ‖((12 * a ^ 2 * (1 + a * h x) ^ 2) • fderiv ℝ h x).smulRight (fderiv ℝ h x)‖ :=
            ContinuousLinearMap.opNorm_add_le _ _
        _ ≤ 4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ (fderiv ℝ h) x‖ +
              12 * a ^ 2 * |1 + a * h x| ^ 2 * ‖fderiv ℝ h x‖ * ‖fderiv ℝ h x‖ :=
            add_le_add hterm1 hterm2
    have hpow4 : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-2 : ℝ) ≤ R⁻¹ * ‖x‖ ^ (-3 : ℝ) := by
      have hmul : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-2 : ℝ) = ‖x‖⁻¹ * ‖x‖ ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hnx, ← Real.rpow_neg_one, ← Real.rpow_add hnx]; norm_num
      rw [hmul]; exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
    have h1 := hh1 x hx; have h2 := hh2 x hx
    calc _ ≤ 4 * |a| * |1 + a * h x| ^ 3 * ‖fderiv ℝ (fderiv ℝ h) x‖ +
            12 * a ^ 2 * |1 + a * h x| ^ 2 * ‖fderiv ℝ h x‖ * ‖fderiv ℝ h x‖ := hnorm_le
      _ ≤ 4 * |a| * B ^ 3 * (A * ‖x‖ ^ (-3 : ℝ)) +
            12 * a ^ 2 * B ^ 2 * (A * ‖x‖ ^ (-2 : ℝ)) * (A * ‖x‖ ^ (-2 : ℝ)) := by gcongr
      _ = 12 * a ^ 2 * B ^ 2 * A ^ 2 * (‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ (-2 : ℝ)) +
            4 * |a| * B ^ 3 * A * ‖x‖ ^ (-3 : ℝ) := by ring
      _ ≤ 12 * a ^ 2 * B ^ 2 * A ^ 2 * (R⁻¹ * ‖x‖ ^ (-3 : ℝ)) +
            4 * |a| * B ^ 3 * A * ‖x‖ ^ (-3 : ℝ) := by gcongr
      _ = C2 * ‖x‖ ^ (-3 : ℝ) := by simp only [C2]; ring
      _ ≤ C * ‖x‖ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- A $3$-dimensional conformal metric $g_{ij} = (1 + a h)^4 \delta_{ij}$ with $h = O(\|x\|^{-1})$,
$Dh = O(\|x\|^{-2})$, $D^2 h = O(\|x\|^{-3})$, and integrable scalar curvature defines an
asymptotically flat end of order $\tau = 1$. -/
theorem isAsymptoticallyFlatEnd_of_one_add_pow_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {R a A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hopen : IsOpen (Ψ '' {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖}))
    (hinj : Set.InjOn Ψ {x | R < ‖x‖})
    (hcmd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ {x | R < ‖x‖})
    (hmf_inj : ∀ x, R < ‖x‖ → Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I Ψ x))
    (hcoeff : ∀ y, R < ‖y‖ → ∀ i j : Fin 3,
      pulledBackMetricCoeff I Ψ y i j = (1 + a * h y) ^ 4 * (if i = j then 1 else 0))
    (hh_cd : ContDiffOn ℝ 2 h {x | R < ‖x‖})
    (hh0 : ∀ x, R < ‖x‖ → |h x| ≤ A * ‖x‖ ^ (-1 : ℝ))
    (hh1 : ∀ x, R < ‖x‖ → ‖fderiv ℝ h x‖ ≤ A * ‖x‖ ^ (-2 : ℝ))
    (hh2 : ∀ x, R < ‖x‖ → ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ A * ‖x‖ ^ (-3 : ℝ))
    (hint : IntegrableOn (fun x ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (Ψ x)) {x | R < ‖x‖} volume) :
    IsAsymptoticallyFlatEnd I M 2 R 1 Ψ := by
  obtain ⟨C, hC_nn, hC⟩ := decay_bounds_one_add_pow_four a hR hA hh_cd hh0 hh1 hh2
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  refine ⟨hR, by norm_num, hopen, hinj, hcmd, hmf_inj, ⟨C, hC_nn, fun x hx i j ↦ ?_⟩, hint⟩
  have hnx : 0 < ‖x‖ := hR.trans hx
  by_cases hij : i = j
  · subst hij
    have hev : (fun y ↦ pulledBackMetricCoeff I Ψ y i i) =ᶠ[𝓝 x] fun y ↦ (1 + a * h y) ^ 4 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by simpa using hcoeff y hy i i
    have hev1 : fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i i) =ᶠ[𝓝 x]
        fderiv ℝ (fun y ↦ (1 + a * h y) ^ 4) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hloc : (fun z ↦ pulledBackMetricCoeff I Ψ z i i) =ᶠ[𝓝 y] fun z ↦ (1 + a * h z) ^ 4 :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by simpa using hcoeff z hz i i
      exact hloc.fderiv_eq
    have hb := hC x hx
    rw [hev.eq_of_nhds, hev.fderiv_eq, hev1.fderiv_eq]
    exact ⟨by simpa using hb.1, by simpa [show -(1 + 1 : ℝ) = -2 by norm_num] using hb.2.1,
      by simpa [show -(1 + 2 : ℝ) = -3 by norm_num] using hb.2.2⟩
  · have hev : (fun y ↦ pulledBackMetricCoeff I Ψ y i j) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by simp [hcoeff y hy i j, hij]
    have hev1 : fderiv ℝ (fun y ↦ pulledBackMetricCoeff I Ψ y i j) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hloc : (fun z ↦ pulledBackMetricCoeff I Ψ z i j) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by simp [hcoeff z hz i j, hij]
      rw [hloc.fderiv_eq, fderiv_const_apply]
    rw [hev.eq_of_nhds, hev.fderiv_eq, hev1.fderiv_eq, fderiv_const_apply, fderiv_const_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hij, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg hnx.le (-1 : ℝ))
    · simp only [norm_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg hnx.le (-(1 + 1 : ℝ)))
    · rw [ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg hnx.le (-(1 + 2 : ℝ)))

end ConformalHelpers

/-! ### 4. Under standard Lean axioms, concrete models: Euclidean, Plummer, and isotropic
Schwarzschild -/

section EuclideanModel

/-- Euclidean space $\mathbb{R}^{n+1}$ is complete for its induced Riemannian metric. -/
theorem euclidean_completeSpace (n : ℕ) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).contMDiff.continuous,
        fun _ _ _ ↦ rfl⟩⟩
    @CompleteSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1)))).toUniformSpace := by
  dsimp only
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).contMDiff.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let mR := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin (n + 1)))
  have hed (x y : EuclideanSpace ℝ (Fin (n + 1))) : @dist _ mR.toDist x y = dist x y := by
    change (riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x y).toReal = _
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x y,
      edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  refine @Metric.complete_of_cauchySeq_tendsto _ mR.toPseudoMetricSpace fun u hu ↦ ?_
  have hu_euc : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ _ mR.toPseudoMetricSpace _ _).mp hu ε hε
    exact ⟨N, fun j hj k hk ↦ by simpa only [hed] using hN j hj k hk⟩
  exact cauchySeq_tendsto_of_complete hu_euc

/-- Euclidean space $\mathbb{R}^{n+1}$ ($n \ge 1$) has ADM mass $0$ in the identity chart. -/
theorem euclidean_hasADMMass_zero (n : ℕ) :
    HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (n := n) id 0 := by
  rw [hasADMMass_iff, show admSphereFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (n := n) id =
    fun _ ↦ (0 : ℝ) from funext admSphereFlux_id]
  exact tendsto_const_nhds

/-- Euclidean space $\mathbb{R}^{n+1}$ ($n \ge 1$) is asymptotically flat with a single end of
order $\tau = n$ outside radius $1$ in the identity chart. -/
theorem euclidean_isAsymptoticallyFlatSingleEnd {n : ℕ} (hn : 1 ≤ n) :
    IsAsymptoticallyFlatSingleEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))) n 1 (n : ℝ) id := by
  refine ⟨⟨one_pos, by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith,
    by simpa using isOpen_lt continuous_const continuous_norm, Set.injOn_id _,
    contMDiff_id.contMDiffOn, fun _ _ ↦ by rw [mfderiv_id]; exact Function.injective_id,
    ⟨0, le_rfl, fun x _ i j ↦ by
      have hconst :
          (fun y ↦ pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) id y i j) =
            fun _ ↦ if i = j then (1 : ℝ) else 0 := funext fun y ↦ pulledBackMetricCoeff_id y i j
      refine ⟨by simp, ?_, ?_⟩
      · rw [hconst, fderiv_const_apply, norm_zero, zero_mul]
      · simp only [hconst, fderiv_const_apply]
        rw [ContinuousLinearMap.opNorm_zero, zero_mul]⟩,
    by simp [scalarCurvature_leviCivitaConnection_model_space]⟩, fun R' _ ↦ ?_, fun R' _ ↦ ?_⟩
  · have hcomp : (id '' {x : EuclideanSpace ℝ (Fin (n + 1)) | R' < ‖x‖})ᶜ =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R' := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hcomp]; exact isCompact_closedBall 0 R'
  · simpa using isClosed_le (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      R') continuous_norm

/-- **Base Case (under standard Lean axioms) 1 (Euclidean space).** For every $n \ge 2$,
$\mathbb{R}^{n+1}$ is complete,
scalar-flat, asymptotically flat with a single end, has ADM mass $0$, and is isometric to itself. -/
theorem euclidean_pmt_base_case {n : ℕ} (hn : 2 ≤ n) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin (n + 1)))).contMDiff.continuous,
        fun _ _ _ ↦ rfl⟩⟩
    @CompleteSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1)))).toUniformSpace ∧
      (∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1)))).scalarCurvature x = 0) ∧
      IsAsymptoticallyFlatSingleEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) n 1 (n : ℝ) id ∧
      HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (n := n) id 0 ∧
      Nonempty (TauCeti.RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ⟨euclidean_completeSpace n, fun x ↦ scalarCurvature_leviCivitaConnection_model_space x,
    euclidean_isAsymptoticallyFlatSingleEnd (by omega), euclidean_hasADMMass_zero n,
    ⟨TauCeti.RiemannianIsometry.refl _ _⟩⟩

end EuclideanModel

section PlummerModel

/-- The Yamabe conformal scalar curvature formula in $\mathbb{R}^3$: for $g = u^4 g_{\mathrm{Euc}}$
with $u > 0$ smooth, $R_g = -8 u^{-5} \Delta u$. -/
theorem scalarCurvature_conformal_euc3 {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_cd : ContDiff ℝ ∞ u) (hu_pos : ∀ z, 0 < u z) (y : EuclideanSpace ℝ (Fin 3)) :
    (((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
      (fun z ↦ u z ^ 4) (hu_cd.pow 4).contMDiff (fun z ↦ pow_pos (hu_pos z) 4)).scalarCurvature
        y = -8 * u y ^ (-5 : ℝ) * Laplacian.laplacian u y := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hpow4 : (fun z : EuclideanSpace ℝ (Fin 3) ↦ u z ^ 4) =
      fun z ↦ u z ^ (4 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2)) :=
    funext fun z ↦ by rw [hfin]; norm_num
  have hf_cmd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (fun z ↦ u z ^ (4 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2))) :=
    hpow4 ▸ (hu_cd.pow 4).contMDiff
  have hf_pos : ∀ z, 0 < u z ^ (4 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2)) :=
    fun z ↦ Real.rpow_pos_of_pos (hu_pos z) _
  have hres := TauCeti.Yamabe.scalarCurvature_rescale_eq_rpow_mul_conformalLaplacian
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
    (by rw [hfin]; norm_num) hu_pos (hf := hf_cmd) (hf_pos := hf_pos) y
  have heq_met :
      (((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
          (fun z ↦ u z ^ 4) (hu_cd.pow 4).contMDiff
          (fun z ↦ pow_pos (hu_pos z) 4)).scalarCurvature y =
        (((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
          (fun z ↦ u z ^ (4 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2)))
          hf_cmd hf_pos).scalarCurvature y :=
    ContMDiffRiemannianMetric.scalarCurvature_eq_of_eventually_inner_eq
      (Filter.Eventually.of_forall fun z ↦ by
        ext v w; simp only [ContMDiffRiemannianMetric.rescale_inner, hpow4])
  rw [heq_met, hres]
  have hgrad : DifferentiableAt ℝ (gradient u) y :=
    ((hu_cd.gradient_right (m := 1) (by simp)).differentiable one_ne_zero) y
  have hL := TauCeti.Yamabe.conformalLaplacian_eq_conformalCoefficient_mul_neg_laplacian hgrad
  rw [TauCeti.Yamabe.conformalCoefficient_def, hfin] at hL; norm_num at hL
  have hrb :
      (⟨((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).toRiemannianMetric⟩ :
        RiemannianBundle (fun z : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z)) =
        instRiemannianBundleTangentSpaceRealModelWithCornersSelf :=
    congrArg RiemannianBundle.mk
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ (le_top : (∞ : WithTop ℕ∞) ≤ ω))
  have hcongr (r₁ r₂ : RiemannianBundle (fun z : EuclideanSpace ℝ (Fin 3) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z))
      (h₁ : let _ := r₁; IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 3)) (fun z : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z))
      (h₂ : let _ := r₂; IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 3)) (fun z : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z))
      (hr : r₁ = r₂) :
      (let _ := r₁; let _ := h₁
        TauCeti.Yamabe.conformalLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u y) =
      (let _ := r₂; let _ := h₂
        TauCeti.Yamabe.conformalLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u y) := by
    subst hr; rfl
  have hconf :
      (let _ : RiemannianBundle (fun z : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z) :=
        ⟨((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (EuclideanSpace ℝ (Fin 3)) (fun z : EuclideanSpace ℝ (Fin 3) ↦
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z) :=
        Bundle.instIsContMDiffRiemannianBundle _
      TauCeti.Yamabe.conformalLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u y) =
        -(8 * Laplacian.laplacian u y) :=
    (hcongr _ _ _ _ hrb).trans hL
  rw [hconf, hfin]; norm_num only; ring

/-- The smooth conformal factor $u_m(x) = 1 + \frac{m}{2\sqrt{\|x\|^2 + 1}}$ of the regularized
Plummer / Schwarzschild $3$-manifold of ADM mass $m > -2$. -/
def plummerFactor (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + m / (2 * Real.sqrt (‖x‖ ^ 2 + 1))

theorem plummerFactor_def (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    plummerFactor m x = 1 + m / (2 * Real.sqrt (‖x‖ ^ 2 + 1)) := by rfl

private theorem plummerFactor_lower_bound (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    min 1 (1 + m / 2) ≤ plummerFactor m x := by
  rw [plummerFactor_def]
  have hsq : 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg ‖x‖]
  have hden : 0 < 2 * Real.sqrt (‖x‖ ^ 2 + 1) := by linarith
  by_cases hm0 : 0 ≤ m
  · exact (min_le_left _ _).trans (by linarith [div_nonneg hm0 hden.le])
  · push Not at hm0
    have hdiv : m / 2 ≤ m / (2 * Real.sqrt (‖x‖ ^ 2 + 1)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]; nlinarith
    exact (min_le_right _ _).trans (by linarith)

/-- The regularized Schwarzschild (Plummer) conformal factor $1 + \frac{m}{2\sqrt{\|x\|^2 + 1}}$
is strictly positive everywhere on $\mathbb{R}^3$ whenever $m > -2$. -/
theorem plummerFactor_pos {m : ℝ} (hm : -2 < m) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < plummerFactor m x :=
  (lt_min one_pos (by linarith)).trans_le (plummerFactor_lower_bound m x)

private theorem contDiff_plummerFactor (m : ℝ) : ContDiff ℝ ∞ (plummerFactor m) :=
  contDiff_const.add (contDiff_const.div
    (contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun _ ↦ by positivity))
    fun x ↦ by have : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity); positivity)

/-- The **regularized Schwarzschild (Plummer) $3$-metric**
$g_m = \bigl(1 + \frac{m}{2\sqrt{\|x\|^2 + 1}}\bigr)^4 g_{\mathrm{Euc}}$ on $\mathbb{R}^3$ for
$m > -2$. -/
def plummerMetric (m : ℝ) (hm : -2 < m) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
    (fun x ↦ plummerFactor m x ^ 4)
    ((contDiff_plummerFactor m).pow 4).contMDiff
    (fun x ↦ pow_pos (plummerFactor_pos hm x) 4)

@[simp]
theorem plummerMetric_inner {m : ℝ} (hm : -2 < m) (x : EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (plummerMetric m hm).inner x v w = plummerFactor m x ^ 4 * inner ℝ v w := by
  dsimp only [plummerMetric]
  rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- **Exact scalar curvature of the Plummer $3$-manifold.** Everywhere on $\mathbb{R}^3$,
$R_{g_m}(x) = 12 m u_m(x)^{-5} (\|x\|^2 + 1)^{-5/2}$. -/
theorem plummerMetric_scalarCurvature {m : ℝ} (hm : -2 < m)
    (x : TauCeti.WithMetric (plummerMetric m hm)) :
    let _ : T2Space (TauCeti.WithMetric (plummerMetric m hm)) :=
      (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.t2Space
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (plummerMetric m hm))).scalarCurvature x =
      12 * m * plummerFactor m x.ofWithMetric ^ (-5 : ℝ) *
        (‖x.ofWithMetric‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) := by
  dsimp only
  let _ : T2Space (TauCeti.WithMetric (plummerMetric m hm)) :=
    (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.t2Space
  rw [scalarCurvature_withMetric]; dsimp only [plummerMetric]
  rw [scalarCurvature_conformal_euc3 (contDiff_plummerFactor m) (plummerFactor_pos hm)]
  set y := x.ofWithMetric
  let F : ℝ → ℝ := fun s ↦ 1 + (m / 2) * (s + 1) ^ (-(1 / 2 : ℝ))
  have hF_eq : plummerFactor m = F ∘ fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2 := funext fun z ↦ by
    simp only [Function.comp_apply, plummerFactor_def, F, Real.sqrt_eq_rpow,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2 + 1)]; ring
  have hy1 : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have hF_cd : ContDiffAt ℝ 2 F (‖y‖ ^ 2) :=
    contDiffAt_const.add (contDiffAt_const.mul
      ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hy1.ne'))
  have hF_d1 (s : ℝ) (hs : -1 < s) : HasDerivAt F (-(m / 4) * (s + 1) ^ (-(3 / 2 : ℝ))) s := by
    have hs1 : (s + 1 : ℝ) ≠ 0 := by linarith
    have h := (hasDerivAt_const s (1 : ℝ)).add ((((hasDerivAt_id s).add_const 1).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl hs1)).const_mul (m / 2))
    refine h.congr_deriv ?_; simp only [id_eq]; ring_nf
  have hF_d2 : HasDerivAt (deriv F) ((3 * m / 8) * (‖y‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) (‖y‖ ^ 2) := by
    have hev : deriv F =ᶠ[𝓝 (‖y‖ ^ 2)] fun s ↦ -(m / 4) * (s + 1) ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < ‖y‖ ^ 2)] with s hs
      exact (hF_d1 s hs).deriv
    have h := ((((hasDerivAt_id (‖y‖ ^ 2)).add_const 1).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl hy1.ne')).const_mul (-(m / 4))).congr_of_eventuallyEq hev
    refine h.congr_deriv ?_; simp only [id_eq]; ring_nf
  have hgrad_sq : ‖gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) y‖ ^ 2 =
      4 * ‖y‖ ^ 2 := by
    have hg : gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
      simpa using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)) y
    rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hΔ : Laplacian.laplacian (plummerFactor m) y =
      -(3 * m / 2) * (‖y‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) := by
    rw [hF_eq, hF_cd.laplacian_comp (q := fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)
      (contDiff_norm_sq ℝ).contDiffAt, hgrad_sq, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin, (hF_d1 (‖y‖ ^ 2) (by linarith)).deriv, hF_d2.deriv]
    have hstep : (‖y‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ)) =
        (‖y‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num,
        Real.rpow_add hy1, Real.rpow_one]
    rw [hstep]; norm_num; ring
  rw [hΔ]; ring

/-- The regularized Plummer $3$-manifold has exact ADM mass $m$. -/
theorem plummerMetric_hasADMMass {m : ℝ} (hm : -2 < m) :
    HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric.toWithMetric (plummerMetric m hm)) m := by
  rw [hasADMMass_iff]
  let ρ : ℝ → ℝ := fun r ↦ (1 + m / (2 * Real.sqrt (r ^ 2 + 1))) ^ 4
  have hcoeff (y : EuclideanSpace ℝ (Fin 3)) (_ : (0 : ℝ) < ‖y‖) (i j : Fin 3) :
      pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (TauCeti.WithMetric.toWithMetric (plummerMetric m hm)) y i j =
        ρ ‖y‖ * (if i = j then 1 else 0) := by
    rw [plummerMetric, pulledBackMetricCoeff_toWithMetric_rescale]; simp [plummerFactor_def, ρ]
  have hρ_deriv (r : ℝ) :
      HasDerivAt ρ
        (-2 * m * (1 + m / (2 * Real.sqrt (r ^ 2 + 1))) ^ 3 * r / (r ^ 2 + 1) ^ (3 / 2 : ℝ)) r := by
    have hsq : 0 < r ^ 2 + 1 := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ (-(1 / 2 : ℝ)))
        (-r * (r ^ 2 + 1) ^ (-(3 / 2 : ℝ))) r := by
      convert ((hasDerivAt_pow 2 r).add_const 1).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl hsq.ne') using 1; ring_nf
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + (m / 2) * (s ^ 2 + 1) ^ (-(1 / 2 : ℝ)))
        (-(m / 2) * r * (r ^ 2 + 1) ^ (-(3 / 2 : ℝ))) r := by
      convert (hasDerivAt_const r 1).add (h1.const_mul (m / 2)) using 1; ring
    convert (hasDerivAt_pow 4 (1 + (m / 2) * (r ^ 2 + 1) ^ (-(1 / 2 : ℝ)))).comp r h2 using 1
    · funext s; simp only [Function.comp_apply, ρ, Real.sqrt_eq_rpow,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ s ^ 2 + 1)]; ring
    · have hne1 : (r ^ 2 + 1) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have hne3 : (r ^ 2 + 1) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_ofNat, Nat.reduceSub, Real.sqrt_eq_rpow, Real.rpow_neg hsq.le]
      field_simp [hne1, hne3]; ring
  have hev : admSphereFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric.toWithMetric (plummerMetric m hm)) =ᶠ[atTop]
      fun r ↦ m * (1 + m / (2 * Real.sqrt (r ^ 2 + 1))) ^ 3 *
        (r ^ 3 / (r ^ 2 + 1) ^ (3 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [admSphereFlux_of_radial_conformal (R := 0) (by norm_num) hcoeff hr hr
      (hρ_deriv r).differentiableAt, (hρ_deriv r).deriv]; ring
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun r : ℝ ↦ 1 + m / (2 * Real.sqrt (r ^ 2 + 1))) atTop (𝓝 1) := by
    have hden : Tendsto (fun r : ℝ ↦ 2 * Real.sqrt (r ^ 2 + 1)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos <| Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop two_ne_zero))
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  have h2 : Tendsto (fun r : ℝ ↦ r ^ 3 / (r ^ 2 + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    have hev2 : (fun r : ℝ ↦ r ^ 3 / (r ^ 2 + 1) ^ (3 / 2 : ℝ)) =ᶠ[atTop]
        fun r : ℝ ↦ (1 + r ^ (-2 : ℝ)) ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hfac : r ^ 2 + 1 = r ^ 2 * (1 + r ^ (-2 : ℝ)) := by
        rw [mul_add, mul_one, Real.rpow_neg hr.le, show (2 : ℝ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast, mul_inv_cancel₀ hr2.ne']
      rw [hfac, Real.mul_rpow hr2.le (by positivity), ← Real.rpow_natCast_mul hr.le,
        show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
        div_mul_eq_div_div, div_self (pow_pos hr 3).ne', one_div, ← Real.rpow_neg (by positivity)]
    refine Tendsto.congr' hev2.symm ?_
    have hbase : Tendsto (fun r : ℝ ↦ 1 + r ^ (-2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_rpow_neg_atTop two_pos)
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-(3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hbase
  simpa using ((tendsto_const_nhds.mul (h1.pow 3)).mul h2)

/-- The regularized Plummer $3$-manifold is complete for every $m > -2$. -/
theorem plummerMetric_completeSpace {m : ℝ} (hm : -2 < m) :
    let _ : T3Space (TauCeti.WithMetric (plummerMetric m hm)) :=
      (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.t3Space
    let _ : PreconnectedSpace (TauCeti.WithMetric (plummerMetric m hm)) :=
      withMetric_preconnectedSpace (plummerMetric m hm)
    @CompleteSpace (TauCeti.WithMetric (plummerMetric m hm))
      (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (plummerMetric m hm))).toUniformSpace := by
  let c : ℝ := min 1 (1 + m / 2) ^ 2
  refine completeSpace_withMetric_of_conformal_lower_bound (c := c) _ _
    (sq_pos_of_pos (lt_min one_pos (by linarith))) fun x ↦ ?_
  calc c ^ 2 = (min 1 (1 + m / 2)) ^ 4 := by simp only [c]; ring
    _ ≤ plummerFactor m x ^ 4 :=
      pow_le_pow_left₀ (lt_min one_pos (by linarith)).le (plummerFactor_lower_bound m x) 4

/-- The regularized Plummer $3$-manifold has a single asymptotically flat end of order $\tau = 1$
outside radius $1$. -/
theorem plummerMetric_isAsymptoticallyFlatSingleEnd {m : ℝ} (hm : -2 < m) :
    let _ : T2Space (TauCeti.WithMetric (plummerMetric m hm)) :=
      (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.t2Space
    IsAsymptoticallyFlatSingleEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric (plummerMetric m hm)) 2 1 1
      (TauCeti.WithMetric.toWithMetric (plummerMetric m hm)) := by
  let _ : T2Space (TauCeti.WithMetric (plummerMetric m hm)) :=
    (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.t2Space
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))
  have hh_cd : ContDiff ℝ ∞ h :=
    ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun _ ↦ by positivity
  have hh_fd (x : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt h ((-(‖x‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ))) • innerSL ℝ x) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1 : ℝ)).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl (by positivity : ‖x‖ ^ 2 + 1 ≠ 0)) using 1
    ext v; simp only [smul_apply, smul_eq_mul, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring_nf
  have hpow_le (x : EuclideanSpace ℝ (Fin 3)) (hx : (1 : ℝ) < ‖x‖) (p : ℝ) (hp : p ≤ 0) :
      (‖x‖ ^ 2 + 1) ^ p ≤ ‖x‖ ^ (2 * p) := by
    have hnx : 0 < ‖x‖ := one_pos.trans hx
    have hsq : (‖x‖ ^ 2) ^ p = ‖x‖ ^ (2 * p) := by rw [← Real.rpow_natCast_mul hnx.le]; norm_num
    exact hsq ▸ Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnx)
      (le_add_of_nonneg_right zero_le_one) hp
  have hh0 (x : EuclideanSpace ℝ (Fin 3)) (hx : (1 : ℝ) < ‖x‖) : |h x| ≤ 4 * ‖x‖ ^ (-1 : ℝ) := by
    have hnx : 0 < ‖x‖ := one_pos.trans hx
    rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have h1 := hpow_le x hx (-(1 / 2 : ℝ)) (by norm_num)
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num] at h1
    linarith [Real.rpow_nonneg hnx.le (-1 : ℝ)]
  have hh1 (x : EuclideanSpace ℝ (Fin 3)) (hx : (1 : ℝ) < ‖x‖) :
      ‖fderiv ℝ h x‖ ≤ 4 * ‖x‖ ^ (-2 : ℝ) := by
    have hnx : 0 < ‖x‖ := one_pos.trans hx
    rw [(hh_fd x).fderiv, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
      innerSL_apply_norm]
    have h3 := hpow_le x hx (-(3 / 2 : ℝ)) (by norm_num)
    rw [show (2 : ℝ) * (-(3 / 2 : ℝ)) = -3 by norm_num] at h3
    have hmul : ‖x‖ ^ (-3 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_add_one hnx.ne']; norm_num
    calc (‖x‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ)) * ‖x‖ ≤ ‖x‖ ^ (-3 : ℝ) * ‖x‖ := by gcongr
      _ = ‖x‖ ^ (-2 : ℝ) := hmul
      _ ≤ 4 * ‖x‖ ^ (-2 : ℝ) := by linarith [Real.rpow_nonneg hnx.le (-2 : ℝ)]
  have hh2 (x : EuclideanSpace ℝ (Fin 3)) (hx : (1 : ℝ) < ‖x‖) :
      ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ 4 * ‖x‖ ^ (-3 : ℝ) := by
    have hf_eq : fderiv ℝ h = fun y ↦ (-(‖y‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ))) • innerSL ℝ y :=
      funext fun y ↦ (hh_fd y).fderiv
    have hd_s : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -(‖y‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ)))
        ((3 * (‖x‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ))) • innerSL ℝ x) x := by
      convert (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1 : ℝ)).rpow_const
        (p := -(3 / 2 : ℝ)) (Or.inl (by positivity : ‖x‖ ^ 2 + 1 ≠ 0))).neg using 1
      ext v
      simp only [neg_apply, smul_apply, smul_eq_mul, coe_innerSL_apply, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring_nf
    have hsm := (hd_s.smul (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ (-(‖y‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ))) • innerSL ℝ y) x = _ at hsm
    rw [hf_eq]
    have hnorm :
        ‖fderiv ℝ (fun y ↦ (-(‖y‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ))) • innerSL ℝ y) x‖ ≤
          (‖x‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ)) + 3 * (‖x‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) * ‖x‖ ^ 2 := by
      rw [hsm]
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [smul_apply, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
          innerSL_apply_norm]
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
          Real.norm_of_nonneg (by positivity), innerSL_apply_norm]; ring_nf; exact le_rfl
    have h1_le : (‖x‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) * ‖x‖ ^ 2 ≤ (‖x‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ)) :=
      calc (‖x‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) * ‖x‖ ^ 2
          ≤ (‖x‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) * (‖x‖ ^ 2 + 1) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; gcongr; exact le_add_of_nonneg_right zero_le_one
        _ = (‖x‖ ^ 2 + 1) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + 1)]; norm_num
    have h3 := hpow_le x hx (-(3 / 2 : ℝ)) (by norm_num)
    rw [show (2 : ℝ) * (-(3 / 2 : ℝ)) = -3 by norm_num] at h3; linarith
  refine ⟨isAsymptoticallyFlatEnd_of_one_add_pow_four (a := m / 2) one_pos (by norm_num) ?_
    (TauCeti.WithMetric.toWithMetric_injective _).injOn
    TauCeti.WithMetric.contMDiff_toWithMetric.contMDiffOn
    (fun _ _ ↦ by rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact Function.injective_id)
    (fun y _ i j ↦ ?_) (hh_cd.of_le (by simp)).contDiffOn hh0 hh1 hh2 ?_,
    fun R' _ ↦ ?_, fun R' _ ↦ ?_⟩
  · rw [← TauCeti.WithMetric.coe_homeomorph_symm]
    exact (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.isOpenMap _
      (isOpen_lt continuous_const continuous_norm)
  · rw [plummerMetric, pulledBackMetricCoeff_toWithMetric_rescale]
    congr 1; simp only [plummerFactor_def, h, Real.sqrt_eq_rpow,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2 + 1)]; ring
  · have hscal_eq :
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (TauCeti.WithMetric (plummerMetric m hm))).scalarCurvature
            (TauCeti.WithMetric.toWithMetric (plummerMetric m hm) x)) =
          fun x ↦ 12 * m * plummerFactor m x ^ (-5 : ℝ) * (‖x‖ ^ 2 + 1) ^ (-(5 / 2 : ℝ)) :=
      funext fun x ↦ plummerMetric_scalarCurvature hm _
    rw [hscal_eq]
    have hint_dom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 + ‖x‖ ^ 2) ^ (-(5 : ℝ) / 2)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
      simpa only [neg_div] using integrable_rpow_neg_one_add_norm_sq
        (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (r := (5 : ℝ))
        (by rw [finrank_euclideanSpace_fin]; norm_num)
    let c₀ : ℝ := min 1 (1 + m / 2)
    have hc₀ : 0 < c₀ := lt_min one_pos (by linarith)
    refine (hint_dom.const_mul (12 * |m| * c₀ ^ (-5 : ℝ))).integrableOn.mono' ?_ ?_
    · exact ((continuous_const.mul ((contDiff_plummerFactor m).continuous.rpow_const
        fun x ↦ Or.inl (plummerFactor_pos hm x).ne')).mul
        (((continuous_norm.pow 2).add continuous_const).rpow_const
          fun _ ↦ Or.inl (by positivity : (‖_‖ ^ 2 + 1 : ℝ) ≠ 0))).aestronglyMeasurable
    · filter_upwards with x
      have hpow5 : plummerFactor m x ^ (-5 : ℝ) ≤ c₀ ^ (-5 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hc₀ (plummerFactor_lower_bound m x) (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
        abs_of_pos (Real.rpow_pos_of_pos (plummerFactor_pos hm x) _),
        abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + 1) _),
        add_comm (‖x‖ ^ 2) 1, neg_div]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow5 (by positivity)) (by positivity)
  · have hcompl :
        (TauCeti.WithMetric.toWithMetric (plummerMetric m hm) ''
          {x : EuclideanSpace ℝ (Fin 3) | R' < ‖x‖})ᶜ =
        TauCeti.WithMetric.toWithMetric (plummerMetric m hm) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R' := by
      ext p; simp only [mem_compl_iff, mem_image, mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right]
      refine ⟨fun hp ↦ ⟨p.ofWithMetric, ?_, TauCeti.WithMetric.toWithMetric_ofWithMetric _ p⟩,
        fun ⟨x, hx, heq⟩ ⟨y, hy, heq'⟩ ↦ by
          rw [← heq, TauCeti.WithMetric.toWithMetric_inj] at heq'; subst heq'; linarith⟩
      by_contra hlt; push Not at hlt
      exact hp ⟨p.ofWithMetric, hlt, TauCeti.WithMetric.toWithMetric_ofWithMetric _ p⟩
    rw [hcompl]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R').image
      TauCeti.WithMetric.continuous_toWithMetric
  · rw [← TauCeti.WithMetric.coe_homeomorph_symm]
    exact (TauCeti.WithMetric.homeomorph (plummerMetric m hm)).symm.isClosedMap _
      (isClosed_le continuous_const continuous_norm)

/-- **Base Case (under standard Lean axioms) 2 (strictly positive mass Plummer $3$-manifold).**
For every $m > 0$, the regularized Plummer $3$-manifold is complete, has strictly positive scalar
curvature everywhere, has a single asymptotically flat end of ADM mass $m > 0$, and is not isometric
to $\mathbb{R}^3$. -/
private theorem plummerMetric_pos_mass_witness {m : ℝ} (hm : 0 < m) :
    let hm' : -2 < m := by linarith
    let _ : T3Space (TauCeti.WithMetric (plummerMetric m hm')) :=
      (TauCeti.WithMetric.homeomorph (plummerMetric m hm')).symm.t3Space
    let _ : PreconnectedSpace (TauCeti.WithMetric (plummerMetric m hm')) :=
      withMetric_preconnectedSpace (plummerMetric m hm')
    @CompleteSpace (TauCeti.WithMetric (plummerMetric m hm'))
        (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (TauCeti.WithMetric (plummerMetric m hm'))).toUniformSpace ∧
      (∀ x : TauCeti.WithMetric (plummerMetric m hm'),
        0 < (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (TauCeti.WithMetric (plummerMetric m hm'))).scalarCurvature x) ∧
      IsAsymptoticallyFlatSingleEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (plummerMetric m hm')) 2 1 1
        (TauCeti.WithMetric.toWithMetric (plummerMetric m hm')) ∧
      HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric.toWithMetric (plummerMetric m hm')) m ∧
      IsEmpty (TauCeti.RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (plummerMetric m hm')) (EuclideanSpace ℝ (Fin 3))) := by
  intro hm'
  let _ : T3Space (TauCeti.WithMetric (plummerMetric m hm')) :=
    (TauCeti.WithMetric.homeomorph (plummerMetric m hm')).symm.t3Space
  let _ : PreconnectedSpace (TauCeti.WithMetric (plummerMetric m hm')) :=
    withMetric_preconnectedSpace (plummerMetric m hm')
  have hscal_pos (x : TauCeti.WithMetric (plummerMetric m hm')) :
      0 < (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (plummerMetric m hm'))).scalarCurvature x := by
    rw [plummerMetric_scalarCurvature hm' x]
    have h1 := Real.rpow_pos_of_pos (plummerFactor_pos hm' x.ofWithMetric) (-5 : ℝ)
    positivity
  refine ⟨plummerMetric_completeSpace hm', hscal_pos,
    plummerMetric_isAsymptoticallyFlatSingleEnd hm', plummerMetric_hasADMMass hm', ⟨fun Φ ↦ ?_⟩⟩
  let p0 := TauCeti.WithMetric.toWithMetric (plummerMetric m hm') 0
  have h0 := Φ.isLocalRiemannianIsometry.scalarCurvature_map p0
  rw [scalarCurvature_leviCivitaConnection_model_space] at h0
  exact (hscal_pos p0).ne h0

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (necessity of $R \ge 0$ in the
Positive Mass Theorem).**
For every $-2 < m < 0$, the Plummer $3$-manifold is complete and asymptotically flat with a single
end, yet has strictly negative ADM mass $m < 0$ and strictly negative scalar curvature
everywhere. -/
theorem plummerMetric_neg_mass_counterexample {m : ℝ} (hm_lo : -2 < m) (hm_neg : m < 0) :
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
          (TauCeti.WithMetric (plummerMetric m hm_lo))).scalarCurvature x < 0) := by
  let _ : T3Space (TauCeti.WithMetric (plummerMetric m hm_lo)) :=
    (TauCeti.WithMetric.homeomorph (plummerMetric m hm_lo)).symm.t3Space
  let _ : PreconnectedSpace (TauCeti.WithMetric (plummerMetric m hm_lo)) :=
    withMetric_preconnectedSpace (plummerMetric m hm_lo)
  refine ⟨plummerMetric_completeSpace hm_lo, plummerMetric_isAsymptoticallyFlatSingleEnd hm_lo,
    plummerMetric_hasADMMass hm_lo, fun x ↦ ?_⟩
  rw [plummerMetric_scalarCurvature hm_lo x]
  have h1 := Real.rpow_pos_of_pos (plummerFactor_pos hm_lo x.ofWithMetric) (-5 : ℝ)
  have h2 := Real.rpow_pos_of_pos
    (by positivity : (0 : ℝ) < ‖x.ofWithMetric‖ ^ 2 + 1) (-(5 / 2 : ℝ))
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h1) h2

end PlummerModel

end PaperLib.Geometry.Riemannian

end
