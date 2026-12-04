/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.AsymptoticFlatness
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.Normed.Module.Connected
import PaperLib.Meta.Megatheorem
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Isotropic Spatial Schwarzschild Geometry and Schoen–Yau Positive Mass Theorem

Isotropic spatial Schwarzschild $3$-manifolds (scalar flatness, exact ADM mass, asymptotic flatness,
Kelvin reflection isometry, horizon minimality with exact Penrose equality $A = 16\pi m^2$, and
negative-mass naked-singularity incompleteness) proved under standard Lean axioms, together with
the canonical `megatheorem` pillar for the Schoen–Yau positive mass theorem and its standard
`@[megatheorem_corollary]` consequences.

## Main definitions

- `PaperLib.Geometry.Riemannian.schwarzschildDomain`: exterior radial domain
  $\{x \in \mathbb{R}^3 : \|x\| > r_0\}$.
- `PaperLib.Geometry.Riemannian.schwarzschildFactor`: harmonic conformal factor
  $u_m(x) = 1 + m / (2\|x\|)$.
- `PaperLib.Geometry.Riemannian.isotropicSchwarzschildMetric`,
  `PaperLib.Geometry.Riemannian.positiveMassSchwarzschildMetric`: isotropic spatial Schwarzschild
  $3$-metric.
- `PaperLib.Geometry.Riemannian.schwarzschildExteriorChart`: exterior coordinate chart to
  `TauCeti.WithMetric`.
- `PaperLib.Geometry.Riemannian.schwarzschildKelvinIsometry`: involutive Kelvin reflection isometry
  across $\|x\| = m / 2$.
- `PaperLib.Geometry.Riemannian.schwarzschildHorizonSet`,
  `PaperLib.Geometry.Riemannian.schwarzschildHorizonEmbedding`: minimal horizon sphere
  $\{p : \|p\| = m / 2\}$ and isometric embedding of the round $2$-sphere of radius $2m$.

## Main results

- `PaperLib.Geometry.Riemannian.isotropicSchwarzschildMetric_scalarCurvature_eq_zero`: scalar
  flatness $R \equiv 0$.
- `PaperLib.Geometry.Riemannian.isotropicSchwarzschildMetric_hasADMMass`: exact ADM mass $m$.
- `PaperLib.Geometry.Riemannian.isotropicSchwarzschildMetric_isAsymptoticallyFlatEnd`: asymptotic
  flatness of order $\tau = 1$.
- `PaperLib.Geometry.Riemannian.schwarzschildHorizon_minimal_and_penrose_eq`: horizon minimality
  and exact Penrose equality $A = 16\pi m^2$ (proved under standard Lean axioms).
- `PaperLib.Geometry.Riemannian.isotropicSchwarzschildMetric_neg_mass_counterexample`:
  negative-mass naked-singularity completeness sharpness counterexample (proved under standard
  Lean axioms).
- `PaperLib.Geometry.Riemannian.schoen_yau_positive_mass`: canonical `megatheorem` pillar for the
  Schoen–Yau positive mass theorem ($3 \le \dim M \le 7$).
- Tagged `@[megatheorem_corollary]` consequences:
  `PaperLib.Geometry.Riemannian.schoen_yau_positive_mass_nonneg`,
  `PaperLib.Geometry.Riemannian.schoen_yau_positive_mass_rigidity`,
  `PaperLib.Geometry.Riemannian.schoen_yau_positive_mass_three_dim`,
  `PaperLib.Geometry.Riemannian.schoen_yau_positive_mass_pos_of_exists_scalarCurvature_pos`,
  `PaperLib.Geometry.Riemannian.schoen_yau_positive_mass_pos_of_curvatureTensor_ne_zero`.

## References

- R. Schoen and S.-T. Yau, *On the proof of the positive mass conjecture in general relativity*,
  Comm. Math. Phys. **65** (1979), 45–76. doi:10.1007/BF01940959
- R. Schoen, *Variational theory for the total scalar curvature functional for Riemannian metrics
  and related topics*, in *Topics in Calculus of Variations* (Montecatini Terme, 1987), Lecture
  Notes in Math. **1365**, Springer, Berlin, 1989, pp. 120–154.
- M. Lesourd, R. Unger, and S.-T. Yau, *The positive mass theorem with arbitrary ends*,
  Invent. Math. **236** (2024), 1283–1328. arXiv:2103.02744
- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics **201**, American
  Mathematical Society, Providence, RI, 2019. doi:10.1090/gsm/201
- G. Huisken and T. Ilmanen, *The inverse mean curvature flow and the Riemannian Penrose
  inequality*, J. Differential Geom. **59** (2001), 353–437. doi:10.4310/jdg/1090349447
- P. Petersen, *Riemannian Geometry*, Springer, New York, 1998. doi:10.1007/978-1-4757-6434-5
- J. Jost, *Riemannian Geometry and Geometric Analysis*, Springer, Cham, 2017.
  doi:10.1007/978-3-319-61860-9
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, Boston, 1992.
  doi:10.1007/978-1-4757-2201-7

## Tags

Riemannian geometry, positive mass theorem, Penrose inequality, Schwarzschild metric,
asymptotic flatness, ADM mass, scalar curvature, minimal surface
-/

public section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
open PaperLib.Geometry.MinimalSurface
  Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Isotropic spatial Schwarzschild 3-manifold -/

section SchwarzschildModel

/-- The exterior domain $\{x \in \mathbb{R}^3 : \|x\| > r_0\}$ of the isotropic spatial
Schwarzschild $3$-manifold. -/
def schwarzschildDomain (r₀ : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 3) | r₀ < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩

@[simp]
theorem mem_schwarzschildDomain_iff {r₀ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ schwarzschildDomain r₀ ↔ r₀ < ‖x‖ := Iff.rfl

private theorem connectedSpace_sphere_two :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isConnected_iff_connectedSpace.mp <| isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one

private theorem connectedSpace_schwarzschildDomain {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ConnectedSpace (schwarzschildDomain r₀) := by
  have hprod : IsConnected ((Ioi r₀) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_Ioi.prod (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have himg : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1 • p.2) ''
      ((Ioi r₀) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      (schwarzschildDomain r₀ : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; simp only [mem_image, mem_prod, mem_Ioi, mem_sphere_zero_iff_norm, Prod.exists]
    refine ⟨fun ⟨r, u, ⟨hr, hu⟩, hru⟩ ↦ ?_, fun hx ↦ ?_⟩
    · change r₀ < ‖x‖
      rw [← hru, norm_smul, Real.norm_of_nonneg (hr₀.trans hr.le), hu, mul_one]; exact hr
    · have hnx : 0 < ‖x‖ := hr₀.trans_lt hx
      refine ⟨‖x‖, ‖x‖⁻¹ • x, ⟨hx, ?_⟩, smul_inv_smul₀ hnx.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  exact isConnected_iff_connectedSpace.mp
    (himg ▸ hprod.image _ (continuous_fst.smul continuous_snd).continuousOn)

/-- The harmonic conformal factor $u_m(x) = 1 + \frac{m}{2\|x\|}$ of the isotropic spatial
Schwarzschild $3$-metric of mass $m \in \mathbb{R}$. -/
def schwarzschildFactor (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + m / (2 * ‖x‖)

theorem schwarzschildFactor_def (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    schwarzschildFactor m x = 1 + m / (2 * ‖x‖) := by rfl

@[simp]
theorem schwarzschildFactor_zero (x : EuclideanSpace ℝ (Fin 3)) :
    schwarzschildFactor 0 x = 1 := by
  simp [schwarzschildFactor]

/-- The Schwarzschild conformal factor $u_m(x) = 1 + \frac{m}{2\|x\|}$ is strictly positive on
$\{x \in \mathbb{R}^3 : \|x\| > r_0\}$ whenever $r_0 \ge \max(0, -m / 2)$. -/
theorem schwarzschildFactor_pos {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖) : 0 < schwarzschildFactor m x := by
  have hnx : 0 < ‖x‖ := (le_max_left _ _ |>.trans hr₀).trans_lt hx
  have hm : -m / 2 < ‖x‖ := (le_max_right _ _ |>.trans hr₀).trans_lt hx
  rw [schwarzschildFactor_def, show (1 : ℝ) + m / (2 * ‖x‖) = (2 * ‖x‖ + m) / (2 * ‖x‖) by
    field_simp [hnx.ne']]
  exact div_pos (by linarith) (by positivity)

private theorem contMDiff_schwarzschildFactor_domain (m r₀ : ℝ) (hr₀ : 0 ≤ r₀) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (fun p : schwarzschildDomain r₀ ↦ schwarzschildFactor m p.1) := fun p ↦ by
  rw [contMDiffAt_subtype_iff]
  have hnx : p.1 ≠ 0 := norm_pos_iff.mp (hr₀.trans_lt p.2)
  exact (contDiffAt_const.add (contDiffAt_const.div
    (contDiffAt_const.mul (contDiffAt_id.norm ℝ hnx))
    (mul_ne_zero two_ne_zero (norm_pos_iff.mpr hnx).ne'))).contMDiffAt

/-- The **isotropic spatial Schwarzschild $3$-metric**
$g_m = (1 + m / (2\|x\|))^4 g_{\mathrm{Euc}}$ on $\{x \in \mathbb{R}^3 : \|x\| > r_0\}$
for any $r_0 \ge \max(0, -m/2)$. -/
def isotropicSchwarzschildMetric (m r₀ : ℝ) (hr₀ : max 0 (-m / 2) ≤ r₀) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : schwarzschildDomain r₀ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  (((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).restrictOpenTangentSpace
    (schwarzschildDomain r₀)).rescale
    (fun p ↦ schwarzschildFactor m p.1 ^ 4)
    ((contMDiff_schwarzschildFactor_domain m r₀ ((le_max_left _ _).trans hr₀)).pow 4)
    (fun p ↦ pow_pos (schwarzschildFactor_pos hr₀ p.2) 4)

@[simp]
theorem isotropicSchwarzschildMetric_inner_apply {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀)
    (p : schwarzschildDomain r₀) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    (isotropicSchwarzschildMetric m r₀ hr₀).inner p v w =
      schwarzschildFactor m p.1 ^ 4 *
        inner ℝ (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p v)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p w) := by
  dsimp only [isotropicSchwarzschildMetric]
  rw [ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner]; rfl

private def openWithMetricVec {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)}
    {p : TauCeti.WithMetric g}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) : EuclideanSpace ℝ (Fin 3) :=
  NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p.ofWithMetric
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        TauCeti.WithMetric.ofWithMetric p v))

private theorem openWithMetricVec_def {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)}
    {p : TauCeti.WithMetric g}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    openWithMetricVec v =
      NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p.ofWithMetric
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            TauCeti.WithMetric.ofWithMetric p v)) := rfl

private theorem openWithMetricVec_injective {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)}
    {p : TauCeti.WithMetric g} :
    Function.Injective (openWithMetricVec (p := p)) := by
  intro v w h
  have h1 := (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p.ofWithMetric).injective
    ((NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))).injective h)
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h1
  exact h1

private theorem isotropicSchwarzschildMetric_inner {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀)
    (p : TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    inner ℝ v w = schwarzschildFactor m p.ofWithMetric.1 ^ 4 *
      inner ℝ (openWithMetricVec v) (openWithMetricVec w) := by
  rw [TauCeti.WithMetric.inner_def]
  dsimp only [isotropicSchwarzschildMetric]
  rw [ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- The canonical exterior coordinate chart $\Psi_{m, r_0} : \mathbb{R}^3 \to M_{m, r_0}$ sending
every $x$ with $\|x\| > r_0$ to the corresponding point of
`TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)`. -/
def schwarzschildExteriorChart (m r₀ : ℝ) (hr₀ : max 0 (-m / 2) ≤ r₀)
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀) :=
  let base : schwarzschildDomain r₀ :=
    ⟨(r₀ + 1) • EuclideanSpace.single 0 1, by
      have hpos : 0 < r₀ + 1 := by linarith [le_max_left 0 (-m / 2)]
      change r₀ < ‖(r₀ + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖
      rw [norm_smul, Real.norm_of_nonneg hpos.le]; simp⟩
  if hx : r₀ < ‖x‖ then TauCeti.WithMetric.toWithMetric _ ⟨x, hx⟩
  else TauCeti.WithMetric.toWithMetric _ base

@[simp]
theorem schwarzschildExteriorChart_apply_of_gt {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖) :
    schwarzschildExteriorChart m r₀ hr₀ x =
      TauCeti.WithMetric.toWithMetric (isotropicSchwarzschildMetric m r₀ hr₀)
        ⟨x, mem_schwarzschildDomain_iff.mpr hx⟩ := by
  simp [schwarzschildExteriorChart, hx]

private theorem contMDiffAt_schwarzschildExteriorChart {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (schwarzschildExteriorChart m r₀ hr₀) x := by
  let ψ : EuclideanSpace ℝ (Fin 3) → schwarzschildDomain r₀ :=
    fun z ↦ (schwarzschildExteriorChart m r₀ hr₀ z).ofWithMetric
  have hψ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ψ x := by
    rw [← ContMDiffAt.subtypeVal_comp_iff (schwarzschildDomain r₀)]
    exact contMDiffAt_id.congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((schwarzschildDomain r₀).isOpen.mem_nhds hx) fun z hz ↦ by
        simp [ψ, schwarzschildExteriorChart_apply_of_gt hr₀ hz]
  exact (TauCeti.WithMetric.contMDiff_toWithMetric.contMDiffAt.comp x hψ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ TauCeti.WithMetric.toWithMetric_ofWithMetric _ _)

private theorem openWithMetric_mfderiv {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)}
    {f : N → TauCeti.WithMetric g} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x) (v : TangentSpace I_N x) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f x).ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          TauCeti.WithMetric.ofWithMetric (f x)
          (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x v)) =
      mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y ↦ ((f y).ofWithMetric : EuclideanSpace ℝ (Fin 3))) x v := by
  have h1 := mfderiv_comp_apply x
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (f x)).mdifferentiableAt hf v
  have h2 := mfderiv_comp_apply x
    ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiable (by simp) _)
    ((TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (f x)).mdifferentiableAt.comp x hf) v
  rw [show (fun y ↦ ((f y).ofWithMetric : EuclideanSpace ℝ (Fin 3))) =
    Subtype.val ∘ (TauCeti.WithMetric.ofWithMetric ∘ f) from rfl, h2, h1, mfderiv_subtype_val]
  rfl

private theorem openWithMetricVec_mfderiv {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)}
    {f : N → TauCeti.WithMetric g} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x) (v : TangentSpace I_N x) :
    openWithMetricVec (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x v) =
      NormedSpace.fromTangentSpace ((f x).ofWithMetric : EuclideanSpace ℝ (Fin 3))
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun y ↦ ((f y).ofWithMetric : EuclideanSpace ℝ (Fin 3))) x v) := by
  simp only [openWithMetricVec, openWithMetric_mfderiv hf v]

private theorem pulledBackMetricCoeff_schwarzschildExteriorChart {m r₀ : ℝ}
    (hr₀ : max 0 (-m / 2) ≤ r₀) {x : EuclideanSpace ℝ (Fin 3)} (hx : r₀ < ‖x‖) (i j : Fin 3) :
    pulledBackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (schwarzschildExteriorChart m r₀ hr₀) x
      i j = schwarzschildFactor m x ^ 4 * (if i = j then 1 else 0) := by
  have hmd := (contMDiffAt_schwarzschildExteriorChart hr₀ hx).mdifferentiableAt (by simp)
  have hval (v : EuclideanSpace ℝ (Fin 3)) :
      openWithMetricVec (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (schwarzschildExteriorChart m r₀ hr₀) x v) = v := by
    rw [openWithMetricVec_mfderiv hmd v]
    have hev : (fun y ↦ ((schwarzschildExteriorChart m r₀ hr₀ y).ofWithMetric :
        EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((schwarzschildDomain r₀).isOpen.mem_nhds hx) fun z hz ↦ by
        simp [schwarzschildExteriorChart_apply_of_gt hr₀ hz]
    rw [hev.mfderiv_eq, mfderiv_id]; rfl
  rw [pulledBackMetricCoeff_def, isotropicSchwarzschildMetric_inner, hval, hval,
    show (schwarzschildExteriorChart m r₀ hr₀ x).ofWithMetric.1 = x by
      simp [schwarzschildExteriorChart_apply_of_gt hr₀ hx]]
  have hsing : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single]
    by_cases h : i = j <;> simp [h]
  exact congrArg (schwarzschildFactor m x ^ 4 * ·) hsing

/-- **Scalar flatness of isotropic spatial Schwarzschild.** For every mass $m \in \mathbb{R}$ and
every $r_0 \ge \max(0, -m/2)$, the isotropic spatial Schwarzschild $3$-manifold has identically
vanishing scalar curvature. -/
theorem isotropicSchwarzschildMetric_scalarCurvature_eq_zero {m r₀ : ℝ}
    (hr₀ : max 0 (-m / 2) ≤ r₀)
    (p : TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)) :
    let _ : T2Space (TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)) :=
      (TauCeti.WithMetric.homeomorph (isotropicSchwarzschildMetric m r₀ hr₀)).symm.t2Space
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀))).scalarCurvature p = 0 := by
  dsimp only
  let _ : T2Space (TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)) :=
    (TauCeti.WithMetric.homeomorph (isotropicSchwarzschildMetric m r₀ hr₀)).symm.t2Space
  rw [scalarCurvature_withMetric]
  set x := p.ofWithMetric.1; have hx : r₀ < ‖x‖ := p.ofWithMetric.2
  have hr₀_nn : 0 ≤ r₀ := (le_max_left _ _).trans hr₀
  let a : ℝ := (2 * r₀ + ‖x‖) / 3; let b : ℝ := (r₀ + 2 * ‖x‖) / 3
  have ha_gt : r₀ < a := by simp only [a]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have hb_lt : b < ‖x‖ := by simp only [b]; linarith
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by nlinarith
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z ↦ Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
  let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z ↦ if ‖z‖ ≤ a / 2 then 1 else 1 + χ z * (m / (2 * ‖z‖))
  have hχ_zero (z : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ ≤ a) : χ z = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hba_pos.le)
  have hχ_one (z : EuclideanSpace ℝ (Fin 3)) (hz : b ≤ ‖z‖) : χ z = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hba_pos).mpr (by nlinarith [norm_nonneg z]))
  have hu_pos (z : EuclideanSpace ℝ (Fin 3)) : 0 < u z := by
    by_cases h1 : ‖z‖ ≤ a
    · by_cases h2 : ‖z‖ ≤ a / 2 <;> simp [u, h2, hχ_zero z h1]
    · push Not at h1
      have hsf : 0 < 1 + m / (2 * ‖z‖) := schwarzschildFactor_pos hr₀ (ha_gt.trans h1)
      set t := Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
      have hc0 : 0 ≤ t := Real.smoothTransition.nonneg _
      have hc1 : t ≤ 1 := Real.smoothTransition.le_one _
      rw [show u z = (1 - t) * 1 + t * (1 + m / (2 * ‖z‖)) by
        simp only [u, ite_eq_right (by linarith : ¬ ‖z‖ ≤ a / 2), χ, t]; ring]
      by_cases ht : t = 0
      · rw [ht]; norm_num
      · have : 0 < t := lt_of_le_of_ne hc0 (Ne.symm ht); nlinarith
  have hu_cd : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : ‖z‖ < a
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq <|
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
          fun w hw ↦ by by_cases h2 : ‖w‖ ≤ a / 2 <;> simp [u, h2, hχ_zero w hw.le]
    · push Not at hz
      have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hχ_cd : ContDiffAt ℝ ∞ χ z := Real.smoothTransition.contDiffAt.comp z
        ((((contDiff_norm_sq ℝ).sub contDiff_const).div_const _).contDiffAt)
      exact ((contDiffAt_const (c := (1 : ℝ))).add (hχ_cd.mul
        ((contDiffAt_const (c := m)).div
          ((contDiffAt_const (c := (2 : ℝ))).mul (contDiffAt_id.norm ℝ hne))
        (mul_ne_zero two_ne_zero (norm_pos_iff.mpr hne).ne')))).congr_of_eventuallyEq <|
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (by linarith : a / 2 < ‖z‖)) fun w hw ↦ by
            simp only [u, ite_eq_right (not_le.mpr hw), Pi.div_apply, id_eq]
  let gGlob := ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
    (fun z ↦ u z ^ 4) (hu_cd.pow 4).contMDiff (fun z ↦ pow_pos (hu_pos z) 4)
  have hnbhd : ∀ᶠ q in 𝓝 p.ofWithMetric,
      (isotropicSchwarzschildMetric m r₀ hr₀).inner q =
        (gGlob.restrictOpenTangentSpace (schwarzschildDomain r₀)).inner q := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_norm.comp continuous_subtype_val)).mem_nhds hb_lt] with q hq
    have hq_gt : b < ‖q.1‖ := hq
    ext v w
    simp only [isotropicSchwarzschildMetric, gGlob, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner, u,
      ite_eq_right (by linarith : ¬ ‖q.1‖ ≤ a / 2), hχ_one q.1 hq_gt.le, one_mul,
      schwarzschildFactor_def]
  rw [ContMDiffRiemannianMetric.scalarCurvature_eq_of_eventually_inner_eq hnbhd,
    ContMDiffRiemannianMetric.scalarCurvature_restrictOpenTangentSpace]
  dsimp only [gGlob]; rw [scalarCurvature_conformal_euc3 hu_cd hu_pos x]
  have hev_u : u =ᶠ[𝓝 x] fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 + (m / 2) * ‖z‖ ^ (-1 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hb_lt)
      fun z hz ↦ by
        have hz_gt : b < ‖z‖ := hz
        simp only [u, ite_eq_right (by linarith : ¬ ‖z‖ ≤ a / 2), hχ_one z hz_gt.le, one_mul,
          Real.rpow_neg_one]; ring
  have hΔ : Laplacian.laplacian u x = 0 := by
    have hnx : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ)) x :=
      ((contDiffAt_id.norm ℝ hnx).rpow_const_of_ne (norm_pos_iff.mpr hnx).ne')
    have hadd : (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + (m / 2) * ‖z‖ ^ (-1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) + fun z ↦ (m / 2) • (‖z‖ ^ (-1 : ℝ)) := by
      funext z; simp [smul_eq_mul]
    rw [(InnerProductSpace.laplacian_congr_nhds hev_u).eq_of_nhds, hadd,
      ContDiffAt.laplacian_add contDiffAt_const (hcd.const_smul (m / 2)),
      InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add,
      show (fun z : EuclideanSpace ℝ (Fin 3) ↦ (m / 2) • (‖z‖ ^ (-1 : ℝ))) =
        (m / 2) • fun z ↦ ‖z‖ ^ (-1 : ℝ) from rfl,
      InnerProductSpace.laplacian_smul (m / 2) hcd,
      TauCeti.laplacian_norm_rpow_of_ne (-1 : ℝ) hnx, finrank_euclideanSpace_fin]
    norm_num
  rw [hΔ, mul_zero]

/-- **Exact ADM mass of isotropic spatial Schwarzschild.** For every $m \in \mathbb{R}$ and every
$r_0 \ge \max(0, -m/2)$, the exterior coordinate chart has ADM mass $m$. -/
theorem isotropicSchwarzschildMetric_hasADMMass {m r₀ : ℝ} (hr₀ : max 0 (-m / 2) ≤ r₀) :
    HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (schwarzschildExteriorChart m r₀ hr₀) m := by
  rw [hasADMMass_iff]
  let ρ : ℝ → ℝ := fun r ↦ (1 + m / (2 * r)) ^ 4
  have hρ_deriv {r : ℝ} (hr : 0 < r) :
      HasDerivAt ρ (-2 * m * (1 + m / (2 * r)) ^ 3 / r ^ 2) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (m / 2) * s⁻¹) (-(m / 2) * r⁻¹ ^ 2) r := by
      convert (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_inv hr.ne').const_mul (m / 2)) using 1
      ring
    convert (hasDerivAt_pow 4 (1 + (m / 2) * r⁻¹)).comp r h1 using 1
    · funext s; simp only [Function.comp_apply, ρ]; ring
    · norm_num; field_simp [hr.ne']; ring
  have hev : admSphereFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (schwarzschildExteriorChart m r₀ hr₀) =ᶠ[
      atTop] fun r ↦ m * (1 + m / (2 * r)) ^ 3 := by
    filter_upwards [eventually_gt_atTop (max 0 r₀)] with r hr
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
    have hrR : r₀ < r := (le_max_right _ _).trans_lt hr
    rw [admSphereFlux_of_radial_conformal (R := r₀) (by norm_num)
      (fun y hy i j ↦ pulledBackMetricCoeff_schwarzschildExteriorChart hr₀ hy i j) hr0 hrR
      (hρ_deriv hr0).differentiableAt, (hρ_deriv hr0).deriv]
    field_simp [hr0.ne']
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun r : ℝ ↦ 1 + m / (2 * r)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id))
  simpa using tendsto_const_nhds.mul (h1.pow 3)

/-- The isotropic spatial Schwarzschild $3$-manifold is asymptotically flat of order $\tau = 1$
outside radius $\max(1, r_0 + 1)$ for every $m \in \mathbb{R}$. -/
theorem isotropicSchwarzschildMetric_isAsymptoticallyFlatEnd {m r₀ : ℝ}
    (hr₀ : max 0 (-m / 2) ≤ r₀) :
    let _ : T2Space (TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)) :=
      (TauCeti.WithMetric.homeomorph (isotropicSchwarzschildMetric m r₀ hr₀)).symm.t2Space
    IsAsymptoticallyFlatEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)) 2 (max 1 (r₀ + 1)) 1
      (schwarzschildExteriorChart m r₀ hr₀) := by
  let _ : T2Space (TauCeti.WithMetric (isotropicSchwarzschildMetric m r₀ hr₀)) :=
    (TauCeti.WithMetric.homeomorph (isotropicSchwarzschildMetric m r₀ hr₀)).symm.t2Space
  let R : ℝ := max 1 (r₀ + 1)
  have hR_pos : 0 < R := one_pos.trans_le (le_max_left _ _)
  have hr₀_lt_R : r₀ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ (-1 : ℝ)
  have hh_cd : ContDiffOn ℝ 2 h {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} := fun x hx ↦
    ((contDiffAt_id.norm ℝ (norm_pos_iff.mp (hR_pos.trans hx))).rpow_const_of_ne
      (hR_pos.trans hx).ne').contDiffWithinAt
  have hh0 (x : EuclideanSpace ℝ (Fin 3)) (hx : R < ‖x‖) : |h x| ≤ 4 * ‖x‖ ^ (-1 : ℝ) := by
    have hnx : 0 < ‖x‖ := hR_pos.trans hx
    rw [abs_of_pos (Real.rpow_pos_of_pos hnx _)]; linarith [Real.rpow_pos_of_pos hnx (-1 : ℝ)]
  have hh1 (x : EuclideanSpace ℝ (Fin 3)) (hx : R < ‖x‖) :
      ‖fderiv ℝ h x‖ ≤ 4 * ‖x‖ ^ (-2 : ℝ) := by
    have hnx : 0 < ‖x‖ := hR_pos.trans hx
    rw [(TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) (norm_pos_iff.mp hnx)).fderiv,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hnx _), innerSL_apply_norm]
    have hmul : ‖x‖ ^ (-1 - 2 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_add_one hnx.ne']; norm_num
    rw [hmul]; linarith [Real.rpow_pos_of_pos hnx (-2 : ℝ)]
  have hh2 (x : EuclideanSpace ℝ (Fin 3)) (hx : R < ‖x‖) :
      ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ 4 * ‖x‖ ^ (-3 : ℝ) := by
    have hnx : 0 < ‖x‖ := hR_pos.trans hx
    have hle : ‖iteratedFDeriv ℝ 2 h x‖ ≤ 4 * ‖x‖ ^ (-3 : ℝ) := by
      have h0 := TauCeti.norm_iteratedFDeriv_two_norm_rpow_le (-1 : ℝ) (norm_pos_iff.mp hnx)
      norm_num at h0
      rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnx.le, Real.rpow_natCast]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have heq : fderiv ℝ (fderiv ℝ h) x v w = iteratedFDeriv ℝ 2 h x ![v, w] := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [heq]
    calc ‖iteratedFDeriv ℝ 2 h x ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 h x‖ * ∏ i : Fin 2, ‖(![v, w] : Fin 2 → _) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 h x‖ * (‖v‖ * ‖w‖) := by rw [Fin.prod_univ_two]; rfl
      _ ≤ 4 * ‖x‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖) := by gcongr
      _ = 4 * ‖x‖ ^ (-3 : ℝ) * ‖v‖ * ‖w‖ := by ring
  refine isAsymptoticallyFlatEnd_of_one_add_pow_four (a := m / 2) hR_pos (by norm_num) ?_ ?_ ?_ ?_
    (fun y hy i j ↦ ?_) hh_cd hh0 hh1 hh2 ?_
  · have himg : schwarzschildExteriorChart m r₀ hr₀ '' {x | R < ‖x‖} =
        TauCeti.WithMetric.toWithMetric (isotropicSchwarzschildMetric m r₀ hr₀) ''
          {p : schwarzschildDomain r₀ | R < ‖p.1‖} := by
      ext q; simp only [mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨x, hx, hq⟩ ↦ ⟨⟨x, hr₀_lt_R.trans hx⟩, hx, by
          rwa [← schwarzschildExteriorChart_apply_of_gt hr₀ (hr₀_lt_R.trans hx)]⟩,
        fun ⟨p, hp, hq⟩ ↦ ⟨p.1, hp, by rwa [schwarzschildExteriorChart_apply_of_gt hr₀ p.2]⟩⟩
    rw [himg, ← TauCeti.WithMetric.coe_homeomorph_symm]
    exact (TauCeti.WithMetric.homeomorph _).symm.isOpenMap _
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
  · intro x hx y hy hxy
    rw [schwarzschildExteriorChart_apply_of_gt hr₀ (hr₀_lt_R.trans hx),
      schwarzschildExteriorChart_apply_of_gt hr₀ (hr₀_lt_R.trans hy),
      TauCeti.WithMetric.toWithMetric_inj] at hxy
    exact congrArg Subtype.val hxy
  · exact fun x hx ↦
      (contMDiffAt_schwarzschildExteriorChart hr₀ (hr₀_lt_R.trans hx)).contMDiffWithinAt
  · intro x hx v w hvw
    have hmd := (contMDiffAt_schwarzschildExteriorChart hr₀ (hr₀_lt_R.trans hx)).mdifferentiableAt
      (by simp)
    have hl (u : EuclideanSpace ℝ (Fin 3)) :
        tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (schwarzschildExteriorChart m r₀ hr₀ x).ofWithMetric
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            TauCeti.WithMetric.ofWithMetric (schwarzschildExteriorChart m r₀ hr₀ x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (schwarzschildExteriorChart m r₀ hr₀) x u)) = u := by
      rw [openWithMetric_mfderiv hmd u]
      have hev : (fun y ↦ ((schwarzschildExteriorChart m r₀ hr₀ y).ofWithMetric :
          EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem ((schwarzschildDomain r₀).isOpen.mem_nhds (hr₀_lt_R.trans hx))
          fun z hz ↦ by simp [schwarzschildExteriorChart_apply_of_gt hr₀ hz]
      rw [hev.mfderiv_eq, mfderiv_id]; rfl
    rw [← hl v, ← hl w, hvw]
  · rw [pulledBackMetricCoeff_schwarzschildExteriorChart hr₀ (hr₀_lt_R.trans hy) i j]
    congr 1; simp only [schwarzschildFactor_def, h, Real.rpow_neg_one]; ring
  · simp [isotropicSchwarzschildMetric_scalarCurvature_eq_zero hr₀]

private theorem hasFDerivAt_kelvin {m : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (m ^ 2 / (4 * ‖y‖ ^ 2)) • y)
      ((m ^ 2 / (4 * ‖x‖ ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
        ((m ^ 2 / (2 * ‖x‖ ^ 4)) • innerSL ℝ x).smulRight x) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ m ^ 2 / (4 * ‖y‖ ^ 2))
      ((-(m ^ 2 / (2 * ‖x‖ ^ 4))) • innerSL ℝ x) x := by
    have hinv := ((hasDerivAt_inv (pow_pos hx 2).ne').comp_hasFDerivAt x hsq).const_mul (m ^ 2 / 4)
    convert hinv using 1
    · funext y; simp only [Function.comp_apply]; ring
    · ext v; simp only [smul_apply, smul_eq_mul, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hx.ne']; ring
  refine (hsc.smul (hasFDerivAt_id x)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, id_eq, neg_smul, sub_eq_add_neg]

/-- The positive-mass ($m > 0$) isotropic spatial Schwarzschild $3$-metric on
$\mathbb{R}^3 \setminus \{0\}$. -/
abbrev positiveMassSchwarzschildMetric (m : ℝ) (hm : 0 < m) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : schwarzschildDomain 0 ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  isotropicSchwarzschildMetric m 0
    (max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) zero_le_two))

private def schwarzschildKelvinFun (m : ℝ) (hm : 0 < m)
    (p : TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)) :
    TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm) :=
  TauCeti.WithMetric.toWithMetric _
    ⟨(m ^ 2 / (4 * ‖p.ofWithMetric.1‖ ^ 2)) • p.ofWithMetric.1, by
      have hx : 0 < ‖p.ofWithMetric.1‖ := p.ofWithMetric.2
      change 0 < ‖(m ^ 2 / (4 * ‖p.ofWithMetric.1‖ ^ 2)) • p.ofWithMetric.1‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; positivity⟩

/-- **Kelvin reflection isometry of positive-mass isotropic Schwarzschild.** For $m > 0$, inversion
$x \mapsto \frac{m^2}{4\|x\|^2} x$ across the horizon sphere $\|x\| = m/2$ is an involutive global
Riemannian isometry of the isotropic spatial Schwarzschild $3$-manifold on $\mathbb{R}^3 \setminus
\{0\}$. -/
def schwarzschildKelvinIsometry {m : ℝ} (hm : 0 < m) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm))
      (TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)) :=
  let g := positiveMassSchwarzschildMetric m hm
  let κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (m ^ 2 / (4 * ‖x‖ ^ 2)) • x
  have hκ_norm : ∀ {x : EuclideanSpace ℝ (Fin 3)}, (0 : ℝ) < ‖x‖ →
      ‖κ x‖ = m ^ 2 / (4 * ‖x‖) := fun hx ↦ by
    change ‖(m ^ 2 / (4 * ‖_‖ ^ 2)) • _‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hx.ne']
  have hΦ_inv : ∀ p, schwarzschildKelvinFun m hm (schwarzschildKelvinFun m hm p) = p := fun p ↦
    TauCeti.WithMetric.ofWithMetric_injective <| Subtype.ext <| by
      change κ (κ p.ofWithMetric.1) = p.ofWithMetric.1
      have hx : 0 < ‖p.ofWithMetric.1‖ := p.ofWithMetric.2
      simp only [κ, hκ_norm hx, smul_smul]
      rw [show m ^ 2 / (4 * (m ^ 2 / (4 * ‖p.ofWithMetric.1‖)) ^ 2) *
        (m ^ 2 / (4 * ‖p.ofWithMetric.1‖ ^ 2)) = 1 by field_simp [hm.ne', hx.ne'], one_smul]
  have hκDom_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : schwarzschildDomain 0 ↦ (schwarzschildKelvinFun m hm
        (TauCeti.WithMetric.toWithMetric g p)).ofWithMetric) := fun p ↦ by
    rw [← ContMDiffAt.subtypeVal_comp_iff (schwarzschildDomain 0)]
    change ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : schwarzschildDomain 0 ↦ κ q.1) p
    rw [contMDiffAt_subtype_iff]
    have hne : 4 * ‖p.1‖ ^ 2 ≠ 0 := by have : 0 < ‖p.1‖ := p.2; positivity
    exact ((contDiffAt_const.div (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)
      hne).smul contDiffAt_id).contMDiffAt
  have hΦ_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (schwarzschildKelvinFun m hm) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp
      (hκDom_cd.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
  ⟨⟨⟨schwarzschildKelvinFun m hm, schwarzschildKelvinFun m hm, hΦ_inv, hΦ_inv⟩, hΦ_cd, hΦ_cd⟩,
    fun p v w ↦ by
      set x := p.ofWithMetric.1; have hx : 0 < ‖x‖ := p.ofWithMetric.2
      have hmf (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
          openWithMetricVec (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (schwarzschildKelvinFun m hm) p u) =
            fderiv ℝ κ x (openWithMetricVec u) := by
        rw [openWithMetricVec_mfderiv (hΦ_cd.mdifferentiable (by simp) p) u]
        have hmd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ x :=
          (hasFDerivAt_kelvin hx).differentiableAt.mdifferentiableAt
        have hmd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun q : TauCeti.WithMetric g ↦ (q.ofWithMetric : EuclideanSpace ℝ (Fin 3))) p :=
          (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _ |>.comp p
            (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
        have hcomp := mfderiv_comp_apply p hmd1 hmd2 u
        have hfun : (fun q : TauCeti.WithMetric g ↦
            ((schwarzschildKelvinFun m hm q).ofWithMetric : EuclideanSpace ℝ (Fin 3))) =
            κ ∘ fun q : TauCeti.WithMetric g ↦ (q.ofWithMetric : EuclideanSpace ℝ (Fin 3)) := rfl
        have hbase : NormedSpace.fromTangentSpace x
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun q : TauCeti.WithMetric g ↦ (q.ofWithMetric : EuclideanSpace ℝ (Fin 3))) p u) =
            openWithMetricVec u := by
          have hid := openWithMetricVec_mfderiv (f := (id : TauCeti.WithMetric g → _))
            mdifferentiableAt_id u
          rw [mfderiv_id] at hid
          exact hid.symm
        rw [show ((schwarzschildKelvinFun m hm p).ofWithMetric : EuclideanSpace ℝ (Fin 3)) = κ x
          from rfl, hfun, hcomp, mfderiv_eq_fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        exact congrArg (fderiv ℝ κ x) hbase
      have href_inner (a b : EuclideanSpace ℝ (Fin 3)) :
          inner ℝ (fderiv ℝ κ x a) (fderiv ℝ κ x b) =
            (m ^ 2 / (4 * ‖x‖ ^ 2)) ^ 2 * inner ℝ a b := by
        rw [(hasFDerivAt_kelvin hx).fderiv]
        set c := m ^ 2 / (4 * ‖x‖ ^ 2)
        have hcoef : m ^ 2 / (2 * ‖x‖ ^ 4) = 2 * c / ‖x‖ ^ 2 := by
          dsimp [c]; field_simp [hx.ne']; ring
        rw [hcoef]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, conj_trivial, smul_eq_mul,
          real_inner_self_eq_norm_sq, real_inner_comm x a]
        have hnx : ‖x‖ ≠ 0 := hx.ne'
        field_simp [hnx]; ring
      have hconf_eq : schwarzschildFactor m (κ x) ^ 4 * (m ^ 2 / (4 * ‖x‖ ^ 2)) ^ 2 =
          schwarzschildFactor m x ^ 4 := by
        rw [schwarzschildFactor_def, schwarzschildFactor_def, hκ_norm hx]
        field_simp [hm.ne', hx.ne']; ring
      change inner ℝ
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (schwarzschildKelvinFun m hm) p v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (schwarzschildKelvinFun m hm) p w) = inner ℝ v w
      rw [isotropicSchwarzschildMetric_inner, isotropicSchwarzschildMetric_inner,
        hmf v, hmf w, href_inner, ← mul_assoc]
      exact congrArg (· * _) hconf_eq⟩

@[simp]
theorem schwarzschildKelvinIsometry_ofWithMetric {m : ℝ} (hm : 0 < m)
    (p : TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)) :
    ((schwarzschildKelvinIsometry hm p).ofWithMetric : EuclideanSpace ℝ (Fin 3)) =
      (m ^ 2 / (4 * ‖p.ofWithMetric.1‖ ^ 2)) • p.ofWithMetric.1 := by rfl

/-- The minimal horizon sphere $\{p : \|p\| = m / 2\}$ of the positive-mass ($m > 0$) isotropic
spatial Schwarzschild $3$-manifold. -/
def schwarzschildHorizonSet (m : ℝ) (hm : 0 < m) :
    Set (TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)) :=
  {p | ‖p.ofWithMetric.1‖ = m / 2}

@[simp]
theorem mem_schwarzschildHorizonSet_iff {m : ℝ} {hm : 0 < m}
    {p : TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)} :
    p ∈ schwarzschildHorizonSet m hm ↔ ‖p.ofWithMetric.1‖ = m / 2 := Iff.rfl

/-- The smooth isometric embedding of the round $2$-sphere of radius $2m$ onto the Schwarzschild
minimal horizon $\{p : \|p\| = m / 2\}$. -/
def schwarzschildHorizonEmbedding {m : ℝ} (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (2 * m) (by positivity)) →
    TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm) :=
  fun p ↦ TauCeti.WithMetric.toWithMetric _
    ⟨(m / 2) • (p.ofWithMetric : EuclideanSpace ℝ (Fin 3)), by
      change (0 : ℝ) < ‖(m / 2) • (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))‖
      rw [norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp p.ofWithMetric.2, mul_one]; linarith⟩

@[simp]
theorem schwarzschildHorizonEmbedding_ofWithMetric {m : ℝ} (hm : 0 < m)
    (p : let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (2 * m) (by positivity))) :
    ((schwarzschildHorizonEmbedding hm p).ofWithMetric : EuclideanSpace ℝ (Fin 3)) =
      (m / 2) • (p.ofWithMetric : EuclideanSpace ℝ (Fin 3)) := by rfl

private theorem schwarzschildKelvin_mfderiv_radial {m : ℝ} (hm : 0 < m)
    (p : TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm))
    (hp : ‖p.ofWithMetric.1‖ = m / 2) :
    let gM := positiveMassSchwarzschildMetric m hm
    let ν₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric.toWithMetric gM) p.ofWithMetric
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p.ofWithMetric).symm
          ((NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))).symm
            p.ofWithMetric.1))
    schwarzschildKelvinIsometry hm p = p ∧
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (schwarzschildKelvinIsometry hm) p ν₀ = -ν₀ := by
  let gM := positiveMassSchwarzschildMetric m hm
  set x := p.ofWithMetric.1; have hx : 0 < ‖x‖ := p.ofWithMetric.2
  let Φ := schwarzschildKelvinIsometry hm
  have hfix : Φ p = p :=
    TauCeti.WithMetric.ofWithMetric_injective <| Subtype.ext <| by
      rw [show Φ p = schwarzschildKelvinFun m hm p from rfl]
      change (m ^ 2 / (4 * ‖x‖ ^ 2)) • x = x
      rw [hp, show m ^ 2 / (4 * (m / 2) ^ 2) = 1 by field_simp [hm.ne']; ring, one_smul]
  refine ⟨hfix, ?_⟩
  let ν₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric.toWithMetric gM) p.ofWithMetric
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p.ofWithMetric).symm
        ((NormedSpace.fromTangentSpace x).symm x))
  have hν₀_val : openWithMetricVec ν₀ = x := by
    rw [openWithMetricVec_def,
      show ν₀ = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric.toWithMetric gM) p.ofWithMetric
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p.ofWithMetric).symm
          ((NormedSpace.fromTangentSpace x).symm x)) from rfl,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  let κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ (m ^ 2 / (4 * ‖y‖ ^ 2)) • y
  have hmd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      κ x := (hasFDerivAt_kelvin hx).differentiableAt.mdifferentiableAt
  have hmd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : TauCeti.WithMetric gM ↦ (q.ofWithMetric : EuclideanSpace ℝ (Fin 3))) p :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _ |>.comp p
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
  have hbase : NormedSpace.fromTangentSpace x
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun q : TauCeti.WithMetric gM ↦ (q.ofWithMetric : EuclideanSpace ℝ (Fin 3)))
        p ν₀) = x := by
    have hid := openWithMetricVec_mfderiv (f := (id : TauCeti.WithMetric gM → _))
      mdifferentiableAt_id ν₀
    rw [mfderiv_id] at hid
    exact hid.symm.trans hν₀_val
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Φ : TauCeti.WithMetric gM → TauCeti.WithMetric gM) p :=
    (show ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Φ : TauCeti.WithMetric gM → TauCeti.WithMetric gM) from Φ.contMDiff).mdifferentiable
      (by simp) p
  have hΦval : openWithMetricVec
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ p ν₀) = -x := by
    rw [openWithMetricVec_mfderiv hΦ_md ν₀]
    have hcomp := mfderiv_comp_apply p hmd1 hmd2 ν₀
    have hstep : NormedSpace.fromTangentSpace (κ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (κ ∘ fun q : TauCeti.WithMetric gM ↦ (q.ofWithMetric : EuclideanSpace ℝ (Fin 3))) p ν₀) =
        fderiv ℝ κ x x := by
      rw [hcomp, mfderiv_eq_fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact congrArg (fderiv ℝ κ x) hbase
    rw [show NormedSpace.fromTangentSpace ((Φ p).ofWithMetric : EuclideanSpace ℝ (Fin 3))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun q : TauCeti.WithMetric gM ↦ ((Φ q).ofWithMetric : EuclideanSpace ℝ (Fin 3))) p ν₀) =
        fderiv ℝ κ x x from hstep, (hasFDerivAt_kelvin hx).fderiv]
    simp only [ContinuousLinearMap.id_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, hp]
    rw [show m ^ 2 / (4 * (m / 2) ^ 2) = 1 by field_simp [hm.ne']; ring,
      show m ^ 2 / (2 * (m / 2) ^ 4) * (m / 2) ^ 2 = 2 by field_simp [hm.ne'],
      one_smul, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hcast : ∀ {q₁ q₂ : TauCeti.WithMetric gM}, q₁ = q₂ →
      ∀ (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q₁)
      (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q₂),
      openWithMetricVec v = openWithMetricVec w → v = w := by
    intro q₁ q₂ hq v w hvw; subst hq; exact openWithMetricVec_injective hvw
  refine hcast hfix _ (-ν₀) ?_
  rw [hΦval]
  simp only [openWithMetricVec, map_neg]
  exact (congrArg Neg.neg hν₀_val).symm

private theorem schwarzschildHorizonEmbedding_norm {m : ℝ} (hm : 0 < m)
    (p : let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (2 * m) (by positivity))) :
    ‖(schwarzschildHorizonEmbedding hm p).ofWithMetric.1‖ = m / 2 := by
  change ‖(m / 2) • (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))‖ = m / 2
  rw [norm_smul, Real.norm_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp p.ofWithMetric.2, mul_one]

private theorem schwarzschildHorizonEmbedding_contMDiff {m : ℝ} (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (schwarzschildHorizonEmbedding hm) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine TauCeti.WithMetric.contMDiff_toWithMetric.comp fun p ↦ ?_
  rw [← ContMDiffAt.subtypeVal_comp_iff (schwarzschildDomain 0)]
  exact (contMDiffAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (c := m / 2)).smul
    (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric).contMDiffAt)

private theorem schwarzschildHorizonEmbedding_mfderiv {m : ℝ} (hm : 0 < m)
    (p : let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (2 * m) (by positivity)))
    (v : TangentSpace (𝓡 2) p) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    openWithMetricVec (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (schwarzschildHorizonEmbedding hm) p v) =
      (m / 2) • NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p.ofWithMetric
          (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v)) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [openWithMetricVec_mfderiv
    ((schwarzschildHorizonEmbedding_contMDiff hm).mdifferentiable (by simp) p) v]
  have hmd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ (m / 2) • z) (p.ofWithMetric : _) :=
    ((hasFDerivAt_id _).const_smul (m / 2)).differentiableAt.mdifferentiableAt
  have hmdS : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p.ofWithMetric :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).mdifferentiable
      (n := ∞) (by simp) _
  have hmd2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p :=
    hmdS.comp p (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
  have hcomp1 := mfderiv_comp_apply p hmd1 hmd2 v
  have hcomp2 := mfderiv_comp_apply p hmdS
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt v
  change NormedSpace.fromTangentSpace ((m / 2) • (p.ofWithMetric : EuclideanSpace ℝ (Fin 3)))
    (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((fun z : EuclideanSpace ℝ (Fin 3) ↦ (m / 2) • z) ∘
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)) p v) = _
  rw [hcomp1, hcomp2, mfderiv_eq_fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (m / 2) • z)
      (p.ofWithMetric : EuclideanSpace ℝ (Fin 3)) =
      (m / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((hasFDerivAt_id _).const_smul (m / 2)).fderiv
  rw [hfd]; rfl

private theorem schwarzschildHorizonEmbedding_isIsometricEmbedding {m : ℝ} (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    IsIsometricEmbedding (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (schwarzschildHorizonEmbedding hm) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (2 * m) (by positivity)
  let gM := positiveMassSchwarzschildMetric m hm
  let f : TauCeti.WithMetric gS → TauCeti.WithMetric gM := schwarzschildHorizonEmbedding hm
  have hf_sf (p : TauCeti.WithMetric gS) : schwarzschildFactor m (f p).ofWithMetric.1 = 2 := by
    rw [schwarzschildFactor_def, schwarzschildHorizonEmbedding_norm hm p]; field_simp [hm.ne']; ring
  have hf_inner (p : TauCeti.WithMetric gS) (v w : TangentSpace (𝓡 2) p) :
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p w) = inner ℝ v w := by
    rw [isotropicSchwarzschildMetric_inner, TauCeti.WithMetric.inner_def,
      TauCeti.sphereRoundMetricOfRadius_inner, hf_sf p,
      schwarzschildHorizonEmbedding_mfderiv hm p v, schwarzschildHorizonEmbedding_mfderiv hm p w,
      real_inner_smul_left, real_inner_smul_right]
    have hiso := (isIsometricEmbedding_coe_sphere (E := EuclideanSpace ℝ (Fin 3))
      (n := 2)).inner_mfderiv p.ofWithMetric
      (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v)
      (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p w)
    change 2 ^ 4 * (m / 2 * (m / 2 * inner ℝ _ _)) = _
    rw [show inner ℝ
        (NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p.ofWithMetric
            (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v)))
        (NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p.ofWithMetric
            (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p w))) =
        inner ℝ (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v)
          (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p w) from hiso]
    ring
  rw [isIsometricEmbedding_iff]; refine ⟨?_, hf_inner⟩
  have hinj : Function.Injective f := fun p q hpq ↦
    TauCeti.WithMetric.ofWithMetric_injective (Subtype.ext
      (smul_right_injective _ (by linarith : m / 2 ≠ 0)
        (congrArg (fun r : TauCeti.WithMetric gM ↦ r.ofWithMetric.1) hpq)))
  have hmf_inj (p : TauCeti.WithMetric gS) :
      Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p) :=
    fun v w hvw ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
      have h := hf_inner p (v - w) (v - w)
      rw [map_sub, hvw, sub_self, inner_zero_right, real_inner_self_eq_norm_sq] at h
      exact sq_eq_zero_iff.mp h.symm
  have : CompactSpace (TauCeti.WithMetric gS) :=
    (TauCeti.WithMetric.homeomorph gS).symm.compactSpace
  have : T2Space (TauCeti.WithMetric gM) := (TauCeti.WithMetric.homeomorph gM).symm.t2Space
  exact ⟨(schwarzschildHorizonEmbedding_contMDiff hm).isImmersion_of_injective_mfderiv
    (by simp) hmf_inj, ((schwarzschildHorizonEmbedding_contMDiff hm).continuous.isClosedEmbedding
      hinj).isEmbedding⟩

private theorem schwarzschildHorizonEmbedding_meanCurvature_eq_zero {m : ℝ} (hm : 0 < m)
    (p : let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (2 * m) (by positivity))) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    immersionMeanCurvature (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (schwarzschildHorizonEmbedding hm) p = 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (2 * m) (by positivity)
  let gM := positiveMassSchwarzschildMetric m hm
  let f : TauCeti.WithMetric gS → TauCeti.WithMetric gM := schwarzschildHorizonEmbedding hm
  let Φ := schwarzschildKelvinIsometry hm
  have hfix : ∀ q, Φ (f q) = f q :=
    fun q ↦ (schwarzschildKelvin_mfderiv_radial hm (f q)
      (schwarzschildHorizonEmbedding_norm hm q)).1
  set x := (f p).ofWithMetric.1; have hx : 0 < ‖x‖ := (f p).ofWithMetric.2
  let ν₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (f p) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (TauCeti.WithMetric.toWithMetric gM) (f p).ofWithMetric
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f p).ofWithMetric).symm
        ((NormedSpace.fromTangentSpace x).symm x))
  have hν₀_val : openWithMetricVec ν₀ = x := by
    rw [openWithMetricVec_def,
      show ν₀ = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric.toWithMetric gM) (f p).ofWithMetric
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f p).ofWithMetric).symm
          ((NormedSpace.fromTangentSpace x).symm x)) from rfl,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hν₀_mem : ν₀ ∈
      (LinearMap.range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f p v) ν₀ = 0
    rw [isotropicSchwarzschildMetric_inner, schwarzschildHorizonEmbedding_mfderiv hm p v, hν₀_val]
    change _ * inner ℝ _ ((m / 2) • (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))) = 0
    rw [real_inner_smul_left, real_inner_smul_right]
    have hconst : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖(q : EuclideanSpace ℝ (Fin 3))‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := funext fun q ↦ by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
    have hd := mfderiv_comp_apply p.ofWithMetric
      ((hasStrictFDerivAt_norm_sq
        (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))).hasFDerivAt.differentiableAt.mdifferentiableAt)
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).mdifferentiable
        (n := ∞) (by simp) _)
      (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v)
    have h0 : mfderiv (𝓡 2) 𝓘(ℝ)
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ‖(q : EuclideanSpace ℝ (Fin 3))‖ ^ 2) p.ofWithMetric
        (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v) = 0 := by
      rw [hconst, mfderiv_const]; rfl
    have h0' : (2 : ℝ) * inner ℝ (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
        (NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p.ofWithMetric
            (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v))) = 0 := by
      have hstep := congrArg
        (NormedSpace.fromTangentSpace (‖(p.ofWithMetric : EuclideanSpace ℝ (Fin 3))‖ ^ 2))
        (hd.symm.trans h0)
      rw [mfderiv_eq_fderiv, (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv] at hstep
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, nsmul_eq_mul] using hstep
    have horth : inner ℝ
        (NormedSpace.fromTangentSpace (p.ofWithMetric : EuclideanSpace ℝ (Fin 3))
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p.ofWithMetric
            (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric p v)))
        (p.ofWithMetric : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [real_inner_comm]; linarith
    rw [horth, mul_zero, mul_zero, mul_zero]
  have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ by
    have h1 := hν₀_val
    rw [h0] at h1
    simp only [openWithMetricVec, map_zero] at h1
    have hnx0 : ‖x‖ = 0 := by rw [← h1]; exact norm_zero
    linarith
  have hν₀_neg : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      Φ (f p) ν₀ = -ν₀ :=
    (schwarzschildKelvin_mfderiv_radial hm (f p) (schwarzschildHorizonEmbedding_norm hm p)).2
  have : T2Space (TauCeti.WithMetric gS) := (TauCeti.WithMetric.homeomorph gS).symm.t2Space
  have himm :=
    (schwarzschildHorizonEmbedding_isIsometricEmbedding hm).isIsometricImmersion.mfderiv_injective p
  exact immersionMeanCurvature_eq_zero_of_reflection_codim_one (𝓡 2)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ.isLocalRiemannianIsometry
    ((schwarzschildHorizonEmbedding_contMDiff hm).of_le (by simp))
    hfix himm (by simp) hν₀_mem hν₀_ne hν₀_neg

private theorem riemannianTotalVolume_sphereRoundMetricOfRadius_two {r : ℝ} (hr : 0 < r) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr)) =
      4 * Real.pi * r ^ 2 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr
  let g₀ := TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let g₂ := g₀.rescale (fun _ ↦ r ^ 2) contMDiff_const (fun _ ↦ by positivity)
  have hvol₀ : TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric g₀) = 4 * Real.pi := by
    have heq := (TauCeti.WithMetric.homeomorph g₀).riemannianTotalVolume_eq
      (I := 𝓡 2) (I' := 𝓡 2) fun x v w ↦ by
      rw [TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.inner_def,
        TauCeti.sphereRoundMetric_inner, inner_tangentSpace_sphere]
    rw [heq, riemannianTotalVolume_sphere_two]
  have hvol₂ : TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric g₂) =
      4 * Real.pi * r ^ 2 := by
    rw [TauCeti.WithMetric.riemannianTotalVolume_rescale (I := 𝓡 2) (g := g₀)
        (f := fun _ ↦ r ^ 2) (hf := contMDiff_const) (hf_pos := fun _ ↦ by positivity),
      finrank_euclideanSpace_fin, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num,
      Real.rpow_one, integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def, hvol₀]
  have heqS : TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric gS) =
      TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric g₂) := by
    let Ψ := (TauCeti.WithMetric.homeomorph gS).trans (TauCeti.WithMetric.homeomorph g₂).symm
    have hΨ_eq : (Ψ : TauCeti.WithMetric gS → TauCeti.WithMetric g₂) =
        (TauCeti.WithMetric.toWithMetric g₂) ∘ TauCeti.WithMetric.ofWithMetric := by
      ext x; simp [Ψ, TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.coe_homeomorph_symm]
    refine Ψ.riemannianTotalVolume_eq (I := 𝓡 2) (I' := 𝓡 2) fun x v w ↦ ?_
    rw [hΨ_eq, TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def]
    have hcomp : ∀ u : TangentSpace (𝓡 2) x,
        mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g₂
          x.ofWithMetric) (mfderiv (𝓡 2) (𝓡 2)
            (TauCeti.WithMetric.toWithMetric g₂ ∘ TauCeti.WithMetric.ofWithMetric) x u) =
          mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric x u := fun u ↦ by
      rw [mfderiv_comp x
          ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g₂) _).mdifferentiableAt)
          ((TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt),
        ContinuousLinearMap.comp_apply,
        TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rw [Function.comp_apply, hcomp v, hcomp w]
    simp only [g₂, gS, g₀, Bundle.ContMDiffRiemannianMetric.rescale_inner,
      TauCeti.sphereRoundMetric_inner, TauCeti.sphereRoundMetricOfRadius_inner,
      inner_tangentSpace_sphere]
  exact heqS.trans hvol₂

/-- **Base Case (under standard Lean axioms) 3 (positive-mass Schwarzschild horizon minimality and
exact Penrose equality).** The horizon embedding of the round $2$-sphere of radius $2m$ into
positive-mass isotropic Schwarzschild is a `C^∞` isometric embedding onto
`schwarzschildHorizonSet m hm`, has identically vanishing ambient mean curvature, is a closed
connected minimal surface, and satisfies exact Penrose equality $A = 16\pi m^2$ and
$\sqrt{A / (16\pi)} = m$. -/
theorem schwarzschildHorizon_minimal_and_penrose_eq {m : ℝ} (hm : 0 < m) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S₂ := TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (2 * m) (by positivity))
    IsIsometricEmbedding (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (schwarzschildHorizonEmbedding hm) ∧
      Set.range (schwarzschildHorizonEmbedding hm) = schwarzschildHorizonSet m hm ∧
      (∀ p : S₂, immersionMeanCurvature (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (schwarzschildHorizonEmbedding hm) p = 0) ∧
      IsClosedConnectedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (TauCeti.WithMetric (positiveMassSchwarzschildMetric m hm)) 2
        (schwarzschildHorizonSet m hm) ∧
      TauCeti.riemannianTotalVolume (𝓡 2) S₂ = 16 * Real.pi * m ^ 2 ∧
      Real.sqrt (TauCeti.riemannianTotalVolume (𝓡 2) S₂ / (16 * Real.pi)) = m := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (2 * m) (by positivity)
  have hf_iso := schwarzschildHorizonEmbedding_isIsometricEmbedding hm
  have hH := schwarzschildHorizonEmbedding_meanCurvature_eq_zero hm
  have hrange : Set.range (schwarzschildHorizonEmbedding hm) = schwarzschildHorizonSet m hm := by
    ext q; simp only [mem_range, mem_schwarzschildHorizonSet_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ schwarzschildHorizonEmbedding_norm hm p, fun hq ↦ ?_⟩
    refine ⟨TauCeti.WithMetric.toWithMetric gS ⟨(2 / m) • q.ofWithMetric.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), hq]
        field_simp [hm.ne']⟩, ?_⟩
    apply TauCeti.WithMetric.ofWithMetric_injective; apply Subtype.ext
    change (m / 2) • ((2 / m) • q.ofWithMetric.1) = q.ofWithMetric.1
    rw [smul_smul, show m / 2 * (2 / m) = 1 by field_simp [hm.ne'], one_smul]
  have harea : TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric gS) =
      16 * Real.pi * m ^ 2 := by
    rw [riemannianTotalVolume_sphereRoundMetricOfRadius_two (r := 2 * m) (by positivity)]
    ring
  have hpen : Real.sqrt (TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric gS) /
      (16 * Real.pi)) = m := by
    rw [harea, show 16 * Real.pi * m ^ 2 / (16 * Real.pi) = m ^ 2 by
      field_simp [Real.pi_ne_zero], Real.sqrt_sq hm.le]
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_sphere_two
  have hconn : ConnectedSpace (TauCeti.WithMetric gS) :=
    (TauCeti.WithMetric.homeomorph gS).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph gS).symm.continuous
  have hcomp : CompactSpace (TauCeti.WithMetric gS) :=
    (TauCeti.WithMetric.homeomorph gS).symm.compactSpace
  have ht2 : T2Space (TauCeti.WithMetric gS) := (TauCeti.WithMetric.homeomorph gS).symm.t2Space
  have hne : Nonempty (TauCeti.WithMetric gS) :=
    ⟨TauCeti.WithMetric.toWithMetric gS ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨hf_iso, hrange, hH, isClosedConnectedMinimalSubmanifold_iff.mpr
    ⟨TauCeti.WithMetric gS, inferInstance, ht2, hcomp, hconn, hne,
      inferInstance, inferInstance, inferInstance, inferInstance,
      schwarzschildHorizonEmbedding hm, hf_iso, hrange, hH⟩,
    harea, hpen⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 2 (necessity of completeness in PMT:
negative-mass Schwarzschild naked singularity).** For every $m < 0$, the isotropic spatial
Schwarzschild $3$-manifold on $\{x \in \mathbb{R}^3 : \|x\| > -m/2\}$ is scalar-flat
($R \equiv 0 \ge 0$), asymptotically flat with strictly negative ADM mass $m < 0$, and
**incomplete**. -/
theorem isotropicSchwarzschildMetric_neg_mass_counterexample {m : ℝ} (hm : m < 0) :
    let hr₀ : max 0 (-m / 2) ≤ -m / 2 := by simp [show (0 : ℝ) ≤ -m / 2 by linarith]
    let g := isotropicSchwarzschildMetric m (-m / 2) hr₀
    let _ : T3Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t3Space
    let _ : PreconnectedSpace (TauCeti.WithMetric g) := by
      have := connectedSpace_schwarzschildDomain (r₀ := -m / 2) (by linarith)
      exact withMetric_preconnectedSpace g
    (∀ p : TauCeti.WithMetric g,
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (TauCeti.WithMetric g)).scalarCurvature p = 0) ∧
      IsAsymptoticallyFlatEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (TauCeti.WithMetric g) 2
        (max 1 (-m / 2 + 1)) 1 (schwarzschildExteriorChart m (-m / 2) hr₀) ∧
      HasADMMass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (schwarzschildExteriorChart m (-m / 2) hr₀) m ∧
      ¬ @CompleteSpace (TauCeti.WithMetric g)
          (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (TauCeti.WithMetric g)).toUniformSpace := by
  have hr₀ : max 0 (-m / 2) ≤ -m / 2 := by simp [show (0 : ℝ) ≤ -m / 2 by linarith]
  let g := isotropicSchwarzschildMetric m (-m / 2) hr₀
  let _ : T3Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t3Space
  let _ : ConnectedSpace (schwarzschildDomain (-m / 2)) :=
    connectedSpace_schwarzschildDomain (by linarith)
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := withMetric_preconnectedSpace g
  refine ⟨isotropicSchwarzschildMetric_scalarCurvature_eq_zero hr₀,
    isotropicSchwarzschildMetric_isAsymptoticallyFlatEnd hr₀,
    isotropicSchwarzschildMetric_hasADMMass hr₀, fun hcomp ↦ ?_⟩
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (TauCeti.WithMetric g)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → TauCeti.WithMetric g := fun t ↦ schwarzschildExteriorChart m (-m / 2) hr₀ (t • e₀)
  let seq : ℕ → TauCeti.WithMetric g := fun k ↦ γ (-m / 2 + 1 / ((k : ℝ) + 1))
  have hdist_le {a b : ℝ} (ha : -m / 2 < a) (hb : -m / 2 < b) : dist (γ a) (γ b) ≤ |b - a| := by
    have hseg : ∀ t ∈ segment ℝ a b, -m / 2 < t := fun t ht ↦ by
      rw [segment_eq_image] at ht; obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := ht
      simp only [smul_eq_mul]
      by_cases hu : u = 0
      · rw [hu]; linarith
      · nlinarith [show 0 < u from lt_of_le_of_ne hu0 (Ne.symm hu)]
    have hγ_cd : ∀ t ∈ segment ℝ a b, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 γ t := by
      intro t ht
      have ht_gt : -m / 2 < ‖t • e₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hseg t ht]), he₀, mul_one]; exact hseg t ht
      exact ((contMDiffAt_schwarzschildExteriorChart hr₀ ht_gt).of_le (by simp)).comp t
        ((contMDiff_id (I := 𝓘(ℝ)).smul contMDiff_const).contMDiffAt (n := 1))
    have hγ_norm : ∀ t ∈ segment ℝ a b,
        ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t (b - a)‖ ≤ |b - a| := by
      intro t ht
      have ht_pos : 0 < t := by linarith [hseg t ht]
      have ht_norm : ‖t • e₀‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      have ht_gt : -m / 2 < ‖t • e₀‖ := by rw [ht_norm]; exact hseg t ht
      have hvec : openWithMetricVec (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t (b - a)) =
          (b - a) • e₀ := by
        rw [openWithMetricVec_mfderiv ((hγ_cd t ht).mdifferentiableAt one_ne_zero) (b - a)]
        have hev : (fun s : ℝ ↦ ((γ s).ofWithMetric : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t]
            fun s : ℝ ↦ s • e₀ :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hseg t ht)) fun s hs ↦ by
            have hs_gt : -m / 2 < ‖s • e₀‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [show -m / 2 < s from hs]), he₀,
                mul_one]; exact hs
            simp [γ, schwarzschildExteriorChart_apply_of_gt hr₀ hs_gt]
        have hfd : fderiv ℝ (fun s : ℝ ↦ ((γ s).ofWithMetric : EuclideanSpace ℝ (Fin 3))) t =
            ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • e₀) :=
          hev.fderiv_eq.trans ((hasDerivAt_id t).smul_const e₀).hasFDerivAt.fderiv
        rw [mfderiv_eq_fderiv, hfd]
        simp only [NormedSpace.fromTangentSpace, one_smul]
        rfl
      have hsq : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t (b - a)‖ ^ 2 =
          schwarzschildFactor m (t • e₀) ^ 4 * (b - a) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, isotropicSchwarzschildMetric_inner, hvec,
          show (γ t).ofWithMetric.1 = t • e₀ by
            simp [γ, schwarzschildExteriorChart_apply_of_gt hr₀ ht_gt],
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]
        ring
      have hsf_le : schwarzschildFactor m (t • e₀) ≤ 1 := by
        rw [schwarzschildFactor_def, ht_norm]
        linarith [div_neg_of_neg_of_pos hm (by positivity : (0 : ℝ) < 2 * t)]
      have hpow_le : schwarzschildFactor m (t • e₀) ^ 4 ≤ 1 :=
        (pow_le_pow_left₀ (schwarzschildFactor_pos hr₀ ht_gt).le hsf_le 4).trans_eq (one_pow 4)
      have hle2 : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t (b - a)‖ ^ 2 ≤ |b - a| ^ 2 := by
        rw [hsq, sq_abs]; nlinarith [sq_nonneg (b - a)]
      nlinarith [norm_nonneg (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t (b - a)),
        abs_nonneg (b - a)]
    have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le hγ_cd hγ_norm
    rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hed
  have hseq_cauchy : CauchySeq seq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hle := hdist_le (by linarith : -m / 2 < -m / 2 + 1 / ((j : ℝ) + 1))
      (by linarith : -m / 2 < -m / 2 + 1 / ((k : ℝ) + 1))
    have h1 : 1 / ((j : ℝ) + 1) < ε / 2 := (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hj 1)).trans_lt hN
    have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN
    refine hle.trans_lt ?_
    rw [show (-m / 2 + 1 / ((k : ℝ) + 1)) - (-m / 2 + 1 / ((j : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) by ring, abs_lt]
    constructor <;> linarith
  have : CompleteSpace (TauCeti.WithMetric g) := hcomp
  obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖(seq k).ofWithMetric.1‖) atTop
      (𝓝 ‖lim.ofWithMetric.1‖) :=
    ((continuous_norm.comp (continuous_subtype_val.comp
      TauCeti.WithMetric.continuous_ofWithMetric)).tendsto lim).comp hlim
  have hnorm_eq : (fun k : ℕ ↦ ‖(seq k).ofWithMetric.1‖) =
      fun k : ℕ ↦ -m / 2 + 1 / ((k : ℝ) + 1) := funext fun k ↦ by
    have hk : 0 < -m / 2 + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hgt : -m / 2 < ‖(-m / 2 + 1 / ((k : ℝ) + 1)) • e₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hk.le, he₀, mul_one]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    simp only [seq, γ, schwarzschildExteriorChart_apply_of_gt hr₀ hgt,
      norm_smul, Real.norm_of_nonneg hk.le, he₀, mul_one]
  rw [hnorm_eq] at hnorm_lim
  exact (ne_of_gt lim.ofWithMetric.2) <| tendsto_nhds_unique hnorm_lim <| by
    have h0 := tendsto_const_nhds (x := -m / 2) (f := atTop) |>.add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [one_div] using h0

end SchwarzschildModel

/-! ### 2. Canonical Megatheorems and Standard Corollaries -/

section Megatheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [T3Space M] [PreconnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Schoen–Yau Positive Mass Theorem** (R. Schoen and S.-T. Yau, *On the proof of the positive
mass conjecture in general relativity*, Comm. Math. Phys. **65** (1979), 45–76,
doi:10.1007/BF01940959, 3-dimensional case; R. Schoen, *Variational theory for the total scalar
curvature functional for Riemannian metrics and related topics*, in *Topics in Calculus of
Variations* (Montecatini Terme, 1987), Lecture Notes in Math. **1365**, Springer, Berlin, 1989,
pp. 120–154, higher dimensions `4 ≤ dim M ≤ 7`; see also M. Lesourd, R. Unger, and S.-T. Yau,
*The positive mass theorem with arbitrary ends*, Invent. Math. **236** (2024), 1283–1328,
arXiv:2103.02744, for the extension to arbitrary complete ends in `3 ≤ dim M ≤ 7`).

Let `M` be a regular Hausdorff (`[T3Space M]`), preconnected (`[PreconnectedSpace M]`),
boundaryless (`[I.Boundaryless]`) smooth (`[IsManifold I ∞ M]`) Riemannian manifold modeled on `I`
over a finite-dimensional real normed space `E` of dimension `Module.finrank ℝ E = n + 1` with
`2 ≤ n ≤ 6` (so `3 ≤ dim M ≤ 7`). Assume:
- `(M, g)` is metrically complete with respect to its induced Riemannian distance (`CompleteSpace`
  on `TauCeti.MetricSpace.ofRiemannianMetric I M`);
- the Levi-Civita scalar curvature satisfies `R_g(x) ≥ 0` for all `x : M` (`hR`);
- `Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M` defines a single asymptotically flat end of order
  `τ > (n - 1) / 2` outside radius `R > 0` (`IsAsymptoticallyFlatSingleEnd I M n R τ Ψ`, including
  inner-boundary properness: compact complements `IsCompact (Ψ '' {x | R' < ‖x‖})ᶜ` for all
  `R' ≥ R` and closed exterior shells `IsClosed (Ψ '' {x | R' ≤ ‖x‖})` for all `R' > R`) with
  ADM mass `m : ℝ` (`HasADMMass I Ψ m`).

Then `0 ≤ m`, and if `m = 0` then `(M, g)` admits a global Riemannian isometry onto Euclidean
space (`Nonempty (TauCeti.RiemannianIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) M
(EuclideanSpace ℝ (Fin (n + 1))))`). -/
megatheorem schoen_yau_positive_mass [I.Boundaryless] {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    {R τ m : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (haf : IsAsymptoticallyFlatSingleEnd I M n R τ Ψ)
    (hm : HasADMMass I Ψ m) :
    0 ≤ m ∧
      (m = 0 → Nonempty (TauCeti.RiemannianIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        M (EuclideanSpace ℝ (Fin (n + 1)))))

/-- Nonnegativity of ADM mass under the Schoen–Yau hypotheses. -/
@[megatheorem_corollary]
theorem schoen_yau_positive_mass_nonneg [I.Boundaryless] {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    {R τ m : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (haf : IsAsymptoticallyFlatSingleEnd I M n R τ Ψ) (hm : HasADMMass I Ψ m) : 0 ≤ m :=
  (schoen_yau_positive_mass I M hn2 hn6 hdim hcomp hR haf hm).1

/-- Zero-mass rigidity of the Schoen–Yau positive mass theorem. -/
@[megatheorem_corollary]
theorem schoen_yau_positive_mass_rigidity [I.Boundaryless] {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    {R τ : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (haf : IsAsymptoticallyFlatSingleEnd I M n R τ Ψ) (hm : HasADMMass I Ψ 0) :
    Nonempty (TauCeti.RiemannianIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (schoen_yau_positive_mass I M hn2 hn6 hdim hcomp hR haf hm).2 rfl

/-- The classical 3-dimensional Schoen–Yau positive mass theorem (`n = 2`). -/
@[megatheorem_corollary]
theorem schoen_yau_positive_mass_three_dim [I.Boundaryless] (hdim : Module.finrank ℝ E = 3)
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    {R τ m : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (haf : IsAsymptoticallyFlatSingleEnd I M 2 R τ Ψ) (hm : HasADMMass I Ψ m) :
    0 ≤ m ∧
      (m = 0 → Nonempty (TauCeti.RiemannianIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        M (EuclideanSpace ℝ (Fin 3)))) :=
  schoen_yau_positive_mass I M le_rfl (by norm_num) hdim hcomp hR haf hm

/-- Strict positivity of ADM mass if scalar curvature is strictly positive at some point. -/
@[megatheorem_corollary]
theorem schoen_yau_positive_mass_pos_of_exists_scalarCurvature_pos [I.Boundaryless] {n : ℕ}
    (hn2 : 2 ≤ n) (hn6 : n ≤ 6) (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    (hpos : ∃ x₀ : M, 0 < (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x₀)
    {R τ m : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (haf : IsAsymptoticallyFlatSingleEnd I M n R τ Ψ) (hm : HasADMMass I Ψ m) : 0 < m := by
  have ⟨hge, hrig⟩ := schoen_yau_positive_mass I M hn2 hn6 hdim hcomp hR haf hm
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  obtain ⟨Φ⟩ := hrig h0.symm
  obtain ⟨x₀, hx₀⟩ := hpos
  have heq := Φ.isLocalRiemannianIsometry.scalarCurvature_map x₀
  rw [scalarCurvature_leviCivitaConnection_model_space] at heq
  linarith

/-- Strict positivity of ADM mass if the Riemann curvature tensor is somewhere nonzero. -/
@[megatheorem_corollary]
theorem schoen_yau_positive_mass_pos_of_curvatureTensor_ne_zero [I.Boundaryless] {n : ℕ}
    (hn2 : 2 ≤ n) (hn6 : n ≤ 6) (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : @CompleteSpace M (TauCeti.MetricSpace.ofRiemannianMetric I M).toUniformSpace)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    (hcurv : ∃ (x₀ : M) (u v w : TangentSpace I x₀),
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x₀ u v w ≠ 0)
    {R τ m : ℝ} {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (haf : IsAsymptoticallyFlatSingleEnd I M n R τ Ψ) (hm : HasADMMass I Ψ m) : 0 < m := by
  have ⟨hge, hrig⟩ := schoen_yau_positive_mass I M hn2 hn6 hdim hcomp hR haf hm
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  obtain ⟨Φ⟩ := hrig h0.symm
  obtain ⟨x₀, u, v, w, hne⟩ := hcurv
  have hmap := Φ.isLocalRiemannianIsometry.mfderiv_curvatureTensor x₀ u v w
  rw [curvatureTensor_leviCivitaConnection_model_space] at hmap
  simp only [LinearMap.zero_apply] at hmap
  have hzero : (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x₀ u v w = 0 := by
    have hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) Φ x₀) := by
      obtain ⟨e, he⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv x₀
      intro a b hab
      have : e a = e b := by rwa [he, he]
      exact e.injective this
    exact hinj (by rw [hmap, map_zero])
  exact hne hzero

end Megatheorems

end PaperLib.Geometry.Riemannian

end
