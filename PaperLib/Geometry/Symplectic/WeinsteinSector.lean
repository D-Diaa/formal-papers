/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
public import PaperLib.Geometry.Symplectic.GluedSymplectic
public import PaperLib.Geometry.SymplecticContact.LiouvilleWeinstein
public import TauCeti.Geometry.Manifold.Boundary.OutwardExistence
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.EulerField
public import TauCeti.Geometry.Symplectic.Liouville.Scaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.XDy
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.FiberBundle.Separation

/-!
# Ganatra–Pardon–Shende Liouville and Weinstein Sectors, Stops, and Sectorial Gluing

This module develops Liouville and Weinstein sectors in the sense of Ganatra, Pardon, and Shende,
weighted symplectic boundary collars, the cotangent sector $T^* N$ of any compact smooth manifold
with boundary, sectorial products, symmetric weight-$\frac{1}{2}$ collar gluing, stopped Liouville
structures, and relative skeletons under standard Lean axioms.

## Main declarations

- `PaperLib.LiouvilleSector.IsModelOutward`, `PaperLib.LiouvilleSector.IsBoundaryPreservingFlow`,
  `PaperLib.LiouvilleSector.IsLiouvilleManifoldWithBoundary`,
  `PaperLib.LiouvilleSector.IsSectorDefiningFunction`,
  `PaperLib.LiouvilleSector.IsLiouvilleSector`,
  `PaperLib.LiouvilleSector.symplecticBoundaryLocus`,
  `PaperLib.LiouvilleSector.sectorSkeleton`, `PaperLib.LiouvilleSector.StoppedLiouville`,
  `PaperLib.LiouvilleSector.relativeSkeleton`, `PaperLib.LiouvilleSector.IsWeinsteinPair`,
  `PaperLib.LiouvilleSector.IsWeinsteinSector`, `PaperLib.LiouvilleSector.IsSectorInclusion`.
- `PaperLib.LiouvilleSector.collarLiouvilleForm`, `PaperLib.LiouvilleSector.collarSymplecticForm`,
  `PaperLib.LiouvilleSector.collarBoundaryEmbedding`,
  `PaperLib.LiouvilleSector.boundaryCollar_symplectomorphic`.
- `PaperLib.LiouvilleSector.cotangentEulerFlow`, `PaperLib.LiouvilleSector.cotangentDefiningFun`,
  `PaperLib.LiouvilleSector.cotangentSector_of_manifoldWithBoundary`.
- `PaperLib.LiouvilleSector.productLiouvilleForm`, `PaperLib.LiouvilleSector.product_of_sectors`,
  `PaperLib.LiouvilleSector.collarSwapInvolution`,
  `PaperLib.LiouvilleSector.mpullback_collarSwapInvolution_half`,
  `PaperLib.LiouvilleSector.gluing_along_common_boundary`,
  `PaperLib.LiouvilleSector.pairToSector_relativeCore`.

## References

* S. Ganatra, J. Pardon, and V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. Inst. Hautes Études Sci. **131** (2020), 73–200.
* S. Ganatra, J. Pardon, and V. Shende, *Structural results on wrapped Fukaya categories*,
  Geom. Topol. **24** (2020), no. 5, 2431–2498.
* S. Ganatra, J. Pardon, and V. Shende, *Sectorial descent for wrapped Fukaya categories*,
  J. Amer. Math. Soc. **37** (2024), no. 2, 499–635.
-/

noncomputable section

open Bundle Filter Function Manifold Metric Module Set Symplectic TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.LiouvilleSector

/-! ### 1. Outward Boundary Directions, Liouville Sectors, Stops, and Sectorial Inclusions -/

section OutwardAndFlow

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

variable (I) in
/-- A tangent vector $v \in T_x X$ at a boundary point $x \in \partial X$ is **strictly outward**
for the model with corners $I$ if its preferred-chart coordinate vector $w = d\kappa_x(v) \in E$
pushes $\kappa_x(x) - t w$ into $\mathrm{int}(\mathrm{range}\, I)$ and $\kappa_x(x) + t w$ outside
$\mathrm{range}\, I$ for all sufficiently small $t > 0$. -/
@[expose]
public def IsModelOutward (x : X) (v : TangentSpace I x) : Prop :=
  x ∈ I.boundary X ∧
    let w := NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I x x)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x v)
    (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I x x - t • w ∈ interior (range I)) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I x x + t • w ∉ range I)

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsModelOutward`. -/
public theorem isModelOutward_iff {x : X} {v : TangentSpace I x} :
    IsModelOutward I x v ↔
      x ∈ I.boundary X ∧
        let w := NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I x x)
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x v)
        (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I x x - t • w ∈ interior (range I)) ∧
          (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I x x + t • w ∉ range I) := Iff.rfl

/-- On the $(n + 1)$-dimensional Euclidean half-space model `𝓡∂ (n + 1)`, `IsModelOutward` is
equivalent to `TauCeti.IsOutwardPointing` (negative zeroth-coordinate derivative at the
boundary). -/
public theorem isModelOutward_euclideanHalfSpace_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {x : M} {v : TangentSpace (𝓡∂ (n + 1)) x} :
    IsModelOutward (𝓡∂ (n + 1)) x v ↔ IsOutwardPointing x v := by
  rw [isModelOutward_iff, isOutwardPointing_iff]
  refine and_congr_right fun hx ↦ ?_
  have hx0 : (extChartAt (𝓡∂ (n + 1)) x x) 0 = 0 := by
    have hch := (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      (mem_chart_source _ x)).mp hx
    simpa [extChartAt_coe, modelWithCornersEuclideanHalfSpace_toFun] using hch
  set w := NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡∂ (n + 1)) x x)
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (extChartAt (𝓡∂ (n + 1)) x) x v)
  constructor
  · rintro ⟨hin, -⟩
    rw [eventually_nhdsWithin_iff] at hin
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hin
    have hpos : 0 < ε / 2 := half_pos hε
    have hdist : dist (ε / 2) 0 < ε := by
      rw [Real.dist_0_eq_abs, abs_of_pos hpos]; linarith
    have hmem := hball hdist hpos
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hmem
    change 0 < (extChartAt (𝓡∂ (n + 1)) x x - (ε / 2) • w) 0 at hmem
    have hval : (extChartAt (𝓡∂ (n + 1)) x x - (ε / 2) • w) 0 =
        (extChartAt (𝓡∂ (n + 1)) x x) 0 - (ε / 2) * w 0 := rfl
    have hx0' : (extChartAt (𝓡∂ (n + 1)) x x) 0 = 0 := hx0
    rw [hval, hx0', zero_sub, neg_pos] at hmem
    by_contra hge
    have hnn : 0 ≤ (ε / 2) * w 0 := mul_nonneg hpos.le (not_lt.mp hge)
    linarith
  · intro hw0
    have hx0' : (extChartAt (𝓡∂ (n + 1)) x x) 0 = 0 := hx0
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < (extChartAt (𝓡∂ (n + 1)) x x - t • w) 0
      have hval : (extChartAt (𝓡∂ (n + 1)) x x - t • w) 0 =
          (extChartAt (𝓡∂ (n + 1)) x x) 0 - t * w 0 := rfl
      rw [hval, hx0', zero_sub, neg_pos]
      exact mul_neg_of_pos_of_neg ht hw0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [range_modelWithCornersEuclideanHalfSpace]
      change ¬ (0 ≤ (extChartAt (𝓡∂ (n + 1)) x x + t • w) 0)
      have hval : (extChartAt (𝓡∂ (n + 1)) x x + t • w) 0 =
          (extChartAt (𝓡∂ (n + 1)) x x) 0 + t * w 0 := rfl
      rw [hval, hx0', zero_add, not_le]
      exact mul_neg_of_pos_of_neg ht hw0

private theorem frontier_range_prod_boundaryless {F H' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ F H') [J.Boundaryless] :
    frontier (range (I.prod J)) = frontier (range I) ×ˢ (univ : Set F) := by
  have hrange : range (I.prod J) = range I ×ˢ (univ : Set F) := by
    rw [ModelWithCorners.range_prod, J.range_eq_univ]
  have hint : interior (range (I.prod J)) = interior (range I) ×ˢ (univ : Set F) := by
    rw [hrange, interior_prod_eq, interior_univ]
  rw [frontier, frontier, hint, hrange, closure_prod_eq, closure_univ, prod_sdiff_prod]
  simp

private theorem mem_boundary_prod_boundaryless_iff {F H' V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [TopologicalSpace V] [ChartedSpace H' V] {p : X × V} :
    p ∈ (I.prod J).boundary (X × V) ↔ p.1 ∈ I.boundary X := by
  change extChartAt (I.prod J) p p ∈ frontier (range (I.prod J)) ↔
    extChartAt I p.1 p.1 ∈ frontier (range I)
  rw [extChartAt_prod_apply, frontier_range_prod_boundaryless I J]
  simp

private theorem mem_boundary_cotangentBundle_iff [IsManifold I 1 X]
    {z : CotangentBundle I X} :
    z ∈ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).boundary (CotangentBundle I X) ↔ z.proj ∈ I.boundary X := by
  change extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z ∈
    frontier (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) ↔
    extChartAt I z.proj z.proj ∈ frontier (range I)
  rw [CotangentBundle.extChartAt_apply, frontier_range_prod_boundaryless I 𝓘(ℝ, E →L[ℝ] ℝ)]
  simp

/-- On a product manifold $X \times V$ whose second factor $V$ is boundaryless, `IsModelOutward`
reduces to `IsModelOutward` of the first-factor tangent component. -/
public theorem isModelOutward_prod_boundaryless_iff [IsManifold I 1 X] {F H' V : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [J.Boundaryless] [TopologicalSpace V] [ChartedSpace H' V] [IsManifold J 1 V]
    {p : X × V} {v : TangentSpace (I.prod J) p} :
    IsModelOutward (I.prod J) p v ↔
      IsModelOutward I p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  have hrange : range (I.prod J) = range I ×ˢ (univ : Set F) := by
    rw [ModelWithCorners.range_prod, J.range_eq_univ]
  have hint : interior (range (I.prod J)) = interior (range I) ×ˢ (univ : Set F) := by
    rw [hrange, interior_prod_eq, interior_univ]
  have hmf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (I.prod J) p p)
        (mfderiv (I.prod J) 𝓘(ℝ, E × F) (extChartAt (I.prod J) p) p v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I p.1 p.1)
          (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1 (Manifold.tangentSpaceProdEquiv p v).1),
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt J p.2 p.2)
          (mfderiv J 𝓘(ℝ, F) (extChartAt J p.2) p.2 (Manifold.tangentSpaceProdEquiv p v).2)) := by
    rw [Manifold.tangentSpaceProdEquiv_apply, mfderiv_extChartAt_self, mfderiv_extChartAt_self,
      mfderiv_extChartAt_self]
    rfl
  rw [isModelOutward_iff, isModelOutward_iff, mem_boundary_prod_boundaryless_iff]
  refine and_congr_right fun _ ↦ ?_
  dsimp only
  rw [hmf, extChartAt_prod_apply, hint, hrange]
  simp

/-- On the cotangent bundle $T^* X$ of a smooth manifold $X$, `IsModelOutward` reduces to
`IsModelOutward` of the projected base tangent vector $d\pi_z(v) \in T_{\pi(z)} X$. -/
public theorem isModelOutward_cotangentBundle_iff [IsManifold I ∞ X]
    {z : CotangentBundle I X} {v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z} :
    IsModelOutward (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z v ↔
      IsModelOutward I z.proj (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I X → X) z v) := by
  have hrange : range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) = range I ×ˢ (univ : Set (E →L[ℝ] ℝ)) := by
    rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
  have hint : interior (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) =
      interior (range I) ×ˢ (univ : Set (E →L[ℝ] ℝ)) := by
    rw [hrange, interior_prod_eq, interior_univ]
  let w_z := NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z)
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ))
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) z v)
  let w_base := NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I z.proj z.proj)
    (mfderiv I 𝓘(ℝ, E) (extChartAt I z.proj) z.proj
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I X → X) z v))
  have hfst : w_z.1 = w_base := by
    dsimp only [w_z, w_base]
    rw [mfderiv_extChartAt_self, mfderiv_extChartAt_self, Bundle.mfderiv_proj]
    rfl
  rw [isModelOutward_iff, isModelOutward_iff, mem_boundary_cotangentBundle_iff]
  refine and_congr_right fun _ ↦ ?_
  change ((∀ᶠ t : ℝ in 𝓝[>] 0,
      extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z - t • w_z ∈
        interior (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)))) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z z + t • w_z ∉ range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)))) ↔
    ((∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I z.proj z.proj - t • w_base ∈ interior (range I)) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I z.proj z.proj + t • w_base ∉ range I))
  rw [CotangentBundle.extChartAt_apply, hint, hrange]
  have hsub (t : ℝ) :
      ((extChartAt I z.proj z.proj,
        z.2 ∘L (trivializationAt E (TangentSpace I) z.proj).symmL ℝ z.proj) - t • w_z).1 =
        extChartAt I z.proj z.proj - t • w_base := by
    rw [Prod.fst_sub, Prod.smul_fst, hfst]
  have hadd (t : ℝ) :
      ((extChartAt I z.proj z.proj,
        z.2 ∘L (trivializationAt E (TangentSpace I) z.proj).symmL ℝ z.proj) + t • w_z).1 =
        extChartAt I z.proj z.proj + t • w_base := by
    rw [Prod.fst_add, Prod.smul_fst, hfst]
  simp only [mem_prod, mem_univ, and_true, hsub, hadd]

variable (I) in
/-- A smooth one-parameter group $\Phi \colon \mathbb{R} \to X \to X$ is a **boundary-preserving
flow** of a vector field $Z$ on $X$ if $\Phi$ is jointly $C^\infty$, satisfies $\Phi_0 =
\mathrm{id}$ and $\Phi_{s+t} = \Phi_s \circ \Phi_t$, integrates $Z$ along every orbit, and maps
$\partial X$ into $\partial X$ for all $t \in \mathbb{R}$. -/
@[expose]
public def IsBoundaryPreservingFlow (Z : (x : X) → TangentSpace I x) (Φ : ℝ → X → X) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) ∧
    (∀ x, Φ 0 x = x) ∧
    (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
    (∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Z) ∧
    (∀ t x, x ∈ I.boundary X → Φ t x ∈ I.boundary X)

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsBoundaryPreservingFlow`. -/
public theorem isBoundaryPreservingFlow_iff {Z : (x : X) → TangentSpace I x} {Φ : ℝ → X → X} :
    IsBoundaryPreservingFlow I Z Φ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) ∧
        (∀ x, Φ 0 x = x) ∧
        (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
        (∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Z) ∧
        (∀ t x, x ∈ I.boundary X → Φ t x ∈ I.boundary X) := Iff.rfl

/-- The **symplectic boundary locus** $\{x \in \partial X \mid I_{\mathrm{def}}(x) = 0\}$ cut out
inside $\partial X$ by a sectorial defining function $I_{\mathrm{def}} \colon X \to \mathbb{R}$. -/
@[expose]
public def symplecticBoundaryLocus (I : ModelWithCorners ℝ E H) (I_def : X → ℝ) : Set X :=
  {x ∈ I.boundary X | I_def x = 0}

/-- Membership characterization of `PaperLib.LiouvilleSector.symplecticBoundaryLocus`. -/
public theorem mem_symplecticBoundaryLocus_iff {I_def : X → ℝ} {x : X} :
    x ∈ symplecticBoundaryLocus I I_def ↔ x ∈ I.boundary X ∧ I_def x = 0 := Iff.rfl

/-- The **sector skeleton** $\mathrm{Skel}(\Phi)$ of a global Liouville flow $\Phi \colon
\mathbb{R} \to X \to X$: the set of points $x \in X$ whose forward orbit
$\{\Phi_t(x) \mid t \ge 0\}$ has compact closure in $X$. -/
@[expose]
public def sectorSkeleton (Φ : ℝ → X → X) : Set X :=
  {x : X | IsCompact (closure ((fun t : ℝ ↦ Φ t x) '' Ici 0))}

/-- Membership characterization of `PaperLib.LiouvilleSector.sectorSkeleton`. -/
@[simp]
public theorem mem_sectorSkeleton_iff {Φ : ℝ → X → X} {x : X} :
    x ∈ sectorSkeleton Φ ↔ IsCompact (closure ((fun t : ℝ ↦ Φ t x) '' Ici 0)) := Iff.rfl

/-- The **relative skeleton** $\mathrm{Skel}(\Phi, S)$ of a Liouville flow $\Phi$ relative to a stop
cone $S \subseteq X$: points whose forward orbit either has compact closure or enters $S$ at some
time $t \ge 0$. -/
@[expose]
public def relativeSkeleton (Φ : ℝ → X → X) (S : Set X) : Set X :=
  {x : X | IsCompact (closure ((fun t : ℝ ↦ Φ t x) '' Ici 0)) ∨ ∃ t ≥ (0 : ℝ), Φ t x ∈ S}

/-- Membership characterization of `PaperLib.LiouvilleSector.relativeSkeleton`. -/
public theorem mem_relativeSkeleton_iff {Φ : ℝ → X → X} {S : Set X} {x : X} :
    x ∈ relativeSkeleton Φ S ↔
      IsCompact (closure ((fun t : ℝ ↦ Φ t x) '' Ici 0)) ∨ ∃ t ≥ (0 : ℝ), Φ t x ∈ S := Iff.rfl

/-- With empty stop $S = \emptyset$, the relative skeleton reduces to `sectorSkeleton`. -/
@[simp]
public theorem relativeSkeleton_empty (Φ : ℝ → X → X) :
    relativeSkeleton Φ ∅ = sectorSkeleton Φ := by
  ext x; simp [mem_relativeSkeleton_iff]

/-- Monotonicity of `relativeSkeleton` in the stop $S \subseteq S'$. -/
public theorem relativeSkeleton_mono (Φ : ℝ → X → X) {S S' : Set X} (h : S ⊆ S') :
    relativeSkeleton Φ S ⊆ relativeSkeleton Φ S' := fun _ hx ↦
  hx.elim Or.inl fun ⟨t, ht, hmem⟩ ↦ Or.inr ⟨t, ht, h hmem⟩

end OutwardAndFlow

section SectorStructures

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

variable (I) in
/-- A **Liouville manifold with boundary** $(X, \sigma, \alpha)$ consists of a nondegenerate exact
two-form $\sigma = d\alpha$ whose Liouville vector field $Z$ ($\iota_Z \sigma = \alpha$) is smooth
and generates a global boundary-preserving smooth flow $\Phi$. -/
public structure IsLiouvilleManifoldWithBoundary
    (σ : SmoothTwoForm I X) (α : SmoothForm I X ℝ 1) : Prop where
  /-- Fiberwise nondegeneracy of `σ`. -/
  isNondegenerate : σ.IsNondegenerate
  /-- Exactness `dα = σ`. -/
  mextDeriv_eq : mextDeriv α.1 = σ.1
  /-- Existence of a smooth Liouville vector field with boundary-preserving global flow. -/
  exists_flow :
    ∃ (Z : (x : X) → TangentSpace I x) (Φ : ℝ → X → X),
      ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
        IsBoundaryPreservingFlow I Z Φ

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsLiouvilleManifoldWithBoundary`. -/
public theorem isLiouvilleManifoldWithBoundary_iff {σ : SmoothTwoForm I X}
    {α : SmoothForm I X ℝ 1} :
    IsLiouvilleManifoldWithBoundary I σ α ↔
      σ.IsNondegenerate ∧ mextDeriv α.1 = σ.1 ∧
        ∃ (Z : (x : X) → TangentSpace I x) (Φ : ℝ → X → X),
          ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
            IsBoundaryPreservingFlow I Z Φ :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsLiouvilleManifoldWithBoundary

/-- The two-form of a `IsLiouvilleManifoldWithBoundary` is symplectic. -/
public theorem isSymplectic {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1}
    (h : IsLiouvilleManifoldWithBoundary I σ α) : σ.IsSymplectic where
  isClosed := by rw [SmoothForm.isClosed_def, ← h.mextDeriv_eq, SmoothForm.mextDeriv_mextDeriv]
  isNondegenerate := h.isNondegenerate

/-- Every boundaryless Hausdorff exact symplectic manifold modeled on a complete space with a
complete smooth Liouville vector field is a `IsLiouvilleManifoldWithBoundary`. -/
public theorem of_boundaryless [CompleteSpace E] [I.Boundaryless] [T2Space X]
    {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1} {Z : (x : X) → TangentSpace I x}
    (hnd : σ.IsNondegenerate) (hdα : mextDeriv α.1 = σ.1)
    (hZs : ContMDiff I I.tangent ∞ (T% Z)) (hZα : RoughForm.interior Z σ.1 = α.1)
    (hc : IsCompleteVectorField Z) :
    IsLiouvilleManifoldWithBoundary I σ α where
  isNondegenerate := hnd
  mextDeriv_eq := hdα
  exists_flow := by
    let hZ₁ : ContMDiff I I.tangent 1 (T% Z) := hZs.of_le (by simp)
    refine ⟨Z, fun t x ↦ globalFlow Z hZ₁ hc t x, hZs, hZα, ?_, ?_, ?_, ?_, ?_⟩
    · exact contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hc le_top hZs
    · intro x; exact Flow.map_zero_apply _ x
    · intro s t x; exact Flow.map_add _ s t x
    · intro x; exact isMIntegralCurve_globalFlow hZ₁ hc x
    · intro _ _ hx
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim

end IsLiouvilleManifoldWithBoundary

variable (I) in
/-- A smooth function $I_{\mathrm{def}} \colon X \to \mathbb{R}$ is a **sectorial defining
function** of weight $a > 0$ on an open neighborhood $U$ of $\partial X$ relative to $(\sigma, Z)$
if outside a compact subset $K \subseteq X$ one has $dI_{\mathrm{def}}(Z) = a I_{\mathrm{def}}$ on
$U \setminus K$, and at every boundary point $x \in U \cap \partial X$ the Hamiltonian vector field
$X_{I_{\mathrm{def}}}$ ($\iota_{X_{I_{\mathrm{def}}}} \sigma = dI_{\mathrm{def}}$) points strictly
outward. -/
@[expose]
public def IsSectorDefiningFunction (σ : SmoothTwoForm I X) (Z : (x : X) → TangentSpace I x)
    (U : Set X) (a : ℝ) (I_def : X → ℝ) : Prop :=
  0 < a ∧ IsOpen U ∧ I.boundary X ⊆ U ∧ ContMDiff I 𝓘(ℝ) ∞ I_def ∧
    (∃ K : Set X, IsCompact K ∧ ∀ x ∈ U \ K, mvfderiv I I_def x (Z x) = a * I_def x) ∧
    ∃ X_I : (x : X) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X_I) ∧
      σ.IsHamiltonianVectorField I_def X_I ∧
      ∀ x ∈ U ∩ I.boundary X, IsModelOutward I x (X_I x)

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsSectorDefiningFunction`. -/
public theorem isSectorDefiningFunction_iff {σ : SmoothTwoForm I X} {Z : (x : X) → TangentSpace I x}
    {U : Set X} {a : ℝ} {I_def : X → ℝ} :
    IsSectorDefiningFunction I σ Z U a I_def ↔
      0 < a ∧ IsOpen U ∧ I.boundary X ⊆ U ∧ ContMDiff I 𝓘(ℝ) ∞ I_def ∧
        (∃ K : Set X, IsCompact K ∧ ∀ x ∈ U \ K, mvfderiv I I_def x (Z x) = a * I_def x) ∧
        ∃ X_I : (x : X) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (T% X_I) ∧
          σ.IsHamiltonianVectorField I_def X_I ∧
          ∀ x ∈ U ∩ I.boundary X, IsModelOutward I x (X_I x) := Iff.rfl

variable (I) in
/-- A **Ganatra–Pardon–Shende Liouville sector** $(X, \sigma, \alpha)$ is a Liouville manifold with
boundary whose Liouville vector field admits a sectorial defining function of some positive weight
$a > 0$ on an open neighborhood $U$ of $\partial X$. -/
@[expose]
public def IsLiouvilleSector (σ : SmoothTwoForm I X) (α : SmoothForm I X ℝ 1) : Prop :=
  σ.IsNondegenerate ∧ mextDeriv α.1 = σ.1 ∧
    ∃ (Z : (x : X) → TangentSpace I x) (Φ : ℝ → X → X) (U : Set X) (a : ℝ) (I_def : X → ℝ),
      ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
        IsBoundaryPreservingFlow I Z Φ ∧ IsSectorDefiningFunction I σ Z U a I_def

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsLiouvilleSector`. -/
public theorem isLiouvilleSector_iff {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1} :
    IsLiouvilleSector I σ α ↔
      σ.IsNondegenerate ∧ mextDeriv α.1 = σ.1 ∧
        ∃ (Z : (x : X) → TangentSpace I x) (Φ : ℝ → X → X) (U : Set X) (a : ℝ) (I_def : X → ℝ),
          ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
            IsBoundaryPreservingFlow I Z Φ ∧ IsSectorDefiningFunction I σ Z U a I_def := Iff.rfl

/-- Every boundaryless `IsLiouvilleManifoldWithBoundary` is vacuously a `IsLiouvilleSector` via
$U = \emptyset$ and $I_{\mathrm{def}} = 0$. -/
public theorem IsLiouvilleSector.of_boundaryless [I.Boundaryless]
    {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1}
    (h : IsLiouvilleManifoldWithBoundary I σ α) : IsLiouvilleSector I σ α := by
  obtain ⟨Z, Φ, hZs, hZα, hflow⟩ := h.exists_flow
  refine ⟨h.isNondegenerate, h.mextDeriv_eq, Z, Φ, ∅, 1, fun _ ↦ 0, hZs, hZα, hflow,
    one_pos, isOpen_empty, ?_, contMDiff_const, ⟨∅, isCompact_empty, fun _ hx ↦ hx.1.elim⟩,
    fun _ ↦ 0, Bundle.contMDiff_zeroSection ℝ (TangentSpace I), ?_, fun _ hx ↦ hx.1.elim⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
  · rw [SmoothTwoForm.isHamiltonianVectorField_iff]
    intro x v
    rw [SmoothBundleForm.eval₂_apply, mvfderiv_const, zero_apply]
    exact (σ.1 x).toContinuousMultilinearMap.map_coord_zero 0 rfl

variable (I X) in
/-- A **stopped Liouville structure** packages a Liouville manifold with boundary, its global
boundary-preserving Liouville flow, and a closed stop cone $S \subseteq X$. -/
public structure StoppedLiouville where
  /-- Ambient exact two-form. -/
  symplecticForm : SmoothTwoForm I X
  /-- Liouville primitive one-form. -/
  liouvilleForm : SmoothForm I X ℝ 1
  /-- Liouville vector field. -/
  liouvilleField : (x : X) → TangentSpace I x
  /-- Boundary-preserving global flow of `liouvilleField`. -/
  flow : ℝ → X → X
  /-- Closed stop cone $S \subseteq X$. -/
  stopCone : Set X
  /-- Closedness of the stop cone. -/
  isClosed_stopCone : IsClosed stopCone
  /-- Fiberwise nondegeneracy of `symplecticForm`. -/
  isNondegenerate : symplecticForm.IsNondegenerate
  /-- Exactness `d(liouvilleForm) = symplecticForm`. -/
  mextDeriv_eq : mextDeriv liouvilleForm.1 = symplecticForm.1
  /-- Smoothness of `liouvilleField`. -/
  contMDiff_field : ContMDiff I I.tangent ∞ (T% liouvilleField)
  /-- Liouville equation `ι_Z σ = α`. -/
  interior_eq : RoughForm.interior liouvilleField symplecticForm.1 = liouvilleForm.1
  /-- Flow axioms. -/
  isBoundaryPreservingFlow : IsBoundaryPreservingFlow I liouvilleField flow

variable (I) in
/-- A **Weinstein pair** consists of an ambient Weinstein domain $(W, \sigma_W, \alpha_W,
\varphi_W)$ in $X$ together with a codimension-two hypersurface Weinstein domain
$(F_0, \sigma_0, \alpha_0, \varphi_0)$ in $Y$ ($\dim X = \dim Y + 2$) and a smooth
contact-ribbon embedding $\iota \colon F_0 \times (-\varepsilon, \varepsilon) \hookrightarrow
\partial W$ (a smooth immersion and topological embedding whose restriction to
$\mathrm{int}(F_0) \times (-\varepsilon, \varepsilon)$ has open image in $\partial W$) pulling
$\alpha_W$ back to $dt + \mathrm{pr}_1^* \alpha_0$. -/
@[expose]
public def IsWeinsteinPair {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    [TopologicalSpace H_Y] (J : ModelWithCorners ℝ E_Y H_Y) [TopologicalSpace Y]
    [ChartedSpace H_Y Y] [IsManifold J ∞ Y]
    (σ_W : SmoothTwoForm I X) (α_W : SmoothForm I X ℝ 1) (φ_W : X → ℝ) (W : Set X)
    (σ₀ : SmoothTwoForm J Y) (α₀ : SmoothForm J Y ℝ 1) (φ₀ : Y → ℝ) (F₀ : Set Y) : Prop :=
  IsWeinsteinDomain σ_W α_W φ_W W ∧ IsWeinsteinDomain σ₀ α₀ φ₀ F₀ ∧
    Module.Finite ℝ E ∧ Module.Finite ℝ E_Y ∧
    Module.finrank ℝ E = Module.finrank ℝ E_Y + 2 ∧
    ∃ (ε : ℝ) (_ : 0 < ε) (ι : Y × ℝ → X) (hι : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ ι),
      MapsTo ι (F₀ ×ˢ Ioo (-ε) ε) (frontier W) ∧
      Topology.IsEmbedding (fun p : (F₀ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) ↦ ι p.1) ∧
      IsOpen ((Subtype.val : frontier W → X) ⁻¹' (ι '' (interior F₀ ×ˢ Ioo (-ε) ε))) ∧
      (∀ p ∈ F₀ ×ˢ Ioo (-ε) ε, Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I ι p)) ∧
      ∀ p ∈ F₀ ×ˢ Ioo (-ε) ε, ∀ v : Fin 1 → TangentSpace (J.prod 𝓘(ℝ, ℝ)) p,
        (SmoothForm.mpullback ι hι α_W).1 p v =
          NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p (v 0)).2 +
            (α₀.1 p.1 (fun _ ↦ (Manifold.tangentSpaceProdEquiv p (v 0)).1) : ℝ)

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsWeinsteinPair`. -/
public theorem isWeinsteinPair_iff {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y} [TopologicalSpace Y]
    [ChartedSpace H_Y Y] [IsManifold J ∞ Y]
    {σ_W : SmoothTwoForm I X} {α_W : SmoothForm I X ℝ 1} {φ_W : X → ℝ} {W : Set X}
    {σ₀ : SmoothTwoForm J Y} {α₀ : SmoothForm J Y ℝ 1} {φ₀ : Y → ℝ} {F₀ : Set Y} :
    IsWeinsteinPair I J σ_W α_W φ_W W σ₀ α₀ φ₀ F₀ ↔
      IsWeinsteinDomain σ_W α_W φ_W W ∧ IsWeinsteinDomain σ₀ α₀ φ₀ F₀ ∧
        Module.Finite ℝ E ∧ Module.Finite ℝ E_Y ∧
        Module.finrank ℝ E = Module.finrank ℝ E_Y + 2 ∧
        ∃ (ε : ℝ) (_ : 0 < ε) (ι : Y × ℝ → X) (hι : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ ι),
          MapsTo ι (F₀ ×ˢ Ioo (-ε) ε) (frontier W) ∧
          Topology.IsEmbedding (fun p : (F₀ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) ↦ ι p.1) ∧
          IsOpen ((Subtype.val : frontier W → X) ⁻¹' (ι '' (interior F₀ ×ˢ Ioo (-ε) ε))) ∧
          (∀ p ∈ F₀ ×ˢ Ioo (-ε) ε, Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I ι p)) ∧
          ∀ p ∈ F₀ ×ˢ Ioo (-ε) ε, ∀ v : Fin 1 → TangentSpace (J.prod 𝓘(ℝ, ℝ)) p,
            (SmoothForm.mpullback ι hι α_W).1 p v =
              NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p (v 0)).2 +
                (α₀.1 p.1 (fun _ ↦ (Manifold.tangentSpaceProdEquiv p (v 0)).1) : ℝ) := Iff.rfl

variable (I) in
/-- A **Weinstein sector** $(X, \sigma, \alpha, \varphi)$ is a Liouville sector equipped with a
smooth exhausting Lyapunov function $\varphi \colon X \to \mathbb{R}$ for which the Liouville
vector field $Z$ ($\iota_Z \sigma = \alpha$) is gradient-like for $\varphi$ on the entire manifold
interior $X \setminus \partial X$ and satisfies strict Lyapunov positivity $d\varphi(Z) > 0$ away
from zeros of $Z$ along $\partial X$. -/
@[expose]
public def IsWeinsteinSector (σ : SmoothTwoForm I X) (α : SmoothForm I X ℝ 1)
    (φ : X → ℝ) : Prop :=
  IsLiouvilleSector I σ α ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ c : ℝ, IsCompact {x : X | φ x ≤ c}) ∧
    ∃ Z : (x : X) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
        IsGradientLikeLiouville I Z φ (I.boundary X)ᶜ ∧
        ∀ x ∈ I.boundary X, Z x ≠ 0 → 0 < mvfderiv I φ x (Z x)

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsWeinsteinSector`. -/
public theorem isWeinsteinSector_iff {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1} {φ : X → ℝ} :
    IsWeinsteinSector I σ α φ ↔
      IsLiouvilleSector I σ α ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ c : ℝ, IsCompact {x : X | φ x ≤ c}) ∧
        ∃ Z : (x : X) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
            IsGradientLikeLiouville I Z φ (I.boundary X)ᶜ ∧
            ∀ x ∈ I.boundary X, Z x ≠ 0 → 0 < mvfderiv I φ x (Z x) := Iff.rfl

/-- Every boundaryless Liouville manifold with an exhausting smooth Lyapunov function globally
gradient-like for its Liouville vector field is a `IsWeinsteinSector`. -/
public theorem IsWeinsteinSector.of_boundaryless [I.Boundaryless]
    {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1} {φ : X → ℝ}
    (hL : IsLiouvilleManifoldWithBoundary I σ α)
    (hexh : ∀ c : ℝ, IsCompact {x : X | φ x ≤ c})
    {Z : (x : X) → TangentSpace I x} (hZs : ContMDiff I I.tangent ∞ (T% Z))
    (hZα : RoughForm.interior Z σ.1 = α.1) (hgl : IsGradientLikeLiouville I Z φ univ) :
    IsWeinsteinSector I σ α φ := by
  refine ⟨IsLiouvilleSector.of_boundaryless hL, hgl.contMDiff, hexh, Z, hZs, hZα, ?_, ?_⟩
  · simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using hgl
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- On a finite-dimensional Weinstein sector, the Morse index of $\varphi$ at any interior zero
$p \in X \setminus \partial X$ of the Liouville vector field $Z$ equals the dimension of the stable
subspace of the linearized Liouville field at $p$. -/
public theorem IsWeinsteinSector.manifoldMorseIndex_eq_finrank_stableSubspace
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I X} {α : SmoothForm I X ℝ 1} {φ : X → ℝ}
    (h : IsWeinsteinSector I σ α φ) {Z : (x : X) → TangentSpace I x}
    (hZ : RoughForm.interior Z σ.1 = α.1) {p : X} (hp : p ∉ I.boundary X) (hpZ : Z p = 0) :
    manifoldMorseIndex I φ p = Module.finrank ℝ (linearizedVectorField I Z p).stableSubspace := by
  obtain ⟨hsec, _, _, Z', _, hZ'α, hgl, _⟩ := h
  have hZZ' : Z = Z' := hsec.1.interior_injective (hZ.trans hZ'α.symm)
  subst hZZ'
  exact hgl.manifoldMorseIndex_eq_finrank_stableSubspace hp hpZ

variable (I) in
/-- A **sectorial inclusion** (or exact sectorial embedding) $\iota \colon (X, \alpha_X) \to
(X', \alpha_{X'})$ is an injective smooth immersion satisfying $\iota^* \alpha_{X'} - \alpha_X = df$
for a compactly supported smooth function $f \colon X \to \mathbb{R}$. -/
@[expose]
public def IsSectorInclusion {E' H' X' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [TopologicalSpace X']
    [ChartedSpace H' X'] [IsManifold I' ∞ X']
    (α : SmoothForm I X ℝ 1) (α' : SmoothForm I' X' ℝ 1) (ι : X → X') : Prop :=
  Injective ι ∧ (∀ x, Injective (mfderiv I I' ι x)) ∧
    ∃ f : X → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      PaperLib.Symplectic.IsExactSymplecticMapWith I I' (-α) (-α') ι (-f)

/-- Equivalence characterization of `PaperLib.LiouvilleSector.IsSectorInclusion`. -/
public theorem isSectorInclusion_iff {E' H' X' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X']
    [ChartedSpace H' X'] [IsManifold I' ∞ X']
    {α : SmoothForm I X ℝ 1} {α' : SmoothForm I' X' ℝ 1} {ι : X → X'} :
    IsSectorInclusion I I' α α' ι ↔
      Injective ι ∧ (∀ x, Injective (mfderiv I I' ι x)) ∧
        ∃ f : X → ℝ,
          ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
          PaperLib.Symplectic.IsExactSymplecticMapWith I I' (-α) (-α') ι (-f) := Iff.rfl

/-- Identity map is a `IsSectorInclusion` with zero primitive. -/
public theorem IsSectorInclusion.id (α : SmoothForm I X ℝ 1) :
    IsSectorInclusion I I α α _root_.id := by
  refine ⟨injective_id, fun x ↦ ?_, 0, contMDiff_const, HasCompactSupport.zero, ?_⟩
  · rw [mfderiv_id]; exact injective_id
  · simpa using PaperLib.Symplectic.isExactSymplecticMapWith_id (I₁ := I) (-α)

/-- Composition of `IsSectorInclusion`s is a `IsSectorInclusion` when preimages of compact subsets
under the first map are compact (properness). -/
public theorem IsSectorInclusion.comp {E' H' X' E'' H'' X'' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X'] [ChartedSpace H' X']
    [IsManifold I' ∞ X'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace X''] [ChartedSpace H'' X'']
    [IsManifold I'' ∞ X'']
    {α : SmoothForm I X ℝ 1} {α' : SmoothForm I' X' ℝ 1} {α'' : SmoothForm I'' X'' ℝ 1}
    {ι₁ : X → X'} {ι₂ : X' → X''}
    (h₁ : IsSectorInclusion I I' α α' ι₁) (h₂ : IsSectorInclusion I' I'' α' α'' ι₂)
    (hproper : ∀ K : Set X', IsCompact K → IsCompact (ι₁ ⁻¹' K)) :
    IsSectorInclusion I I'' α α'' (ι₂ ∘ ι₁) := by
  obtain ⟨hinj₁, hd₁, f₁, hf₁, hsupp₁, hex₁⟩ := h₁
  obtain ⟨hinj₂, hd₂, f₂, hf₂, hsupp₂, hex₂⟩ := h₂
  have hsm₁ : ContMDiff I I' ∞ ι₁ := (PaperLib.Symplectic.isExactSymplecticMapWith_iff.mp hex₁).1
  have hsm₂ : ContMDiff I' I'' ∞ ι₂ := (PaperLib.Symplectic.isExactSymplecticMapWith_iff.mp hex₂).1
  refine ⟨hinj₂.comp hinj₁, fun x ↦ ?_, fun x ↦ f₁ x + f₂ (ι₁ x),
    hf₁.add (hf₂.comp hsm₁), ?_, ?_⟩
  · rw [mfderiv_comp x ((hsm₂ (ι₁ x)).mdifferentiableAt (by simp))
      ((hsm₁ x).mdifferentiableAt (by simp))]
    exact (hd₂ (ι₁ x)).comp (hd₁ x)
  · have hc₂ : HasCompactSupport (f₂ ∘ ι₁) :=
      (hproper (tsupport f₂) hsupp₂).of_isClosed_subset (isClosed_tsupport _)
        (((isClosed_tsupport f₂).preimage hsm₁.continuous).closure_subset_iff.mpr
          fun x hx ↦ subset_tsupport f₂ hx)
    exact hsupp₁.add hc₂
  · convert hex₁.comp hex₂ using 1; ext x; simp [Pi.add_apply, neg_add_rev, add_comm]

end SectorStructures
/-! ### 2. Symplectic Boundary Collar & Exact Gauge Equivalence -/
section BoundaryCollar

private theorem contMDiff_prodSwap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
  (contDiff_snd.prodMk contDiff_fst).contMDiff

private def planeSDr : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  ⟨_root_.Prod.realPlaneXDy,
    (isSmoothForm_modelSpace_iff.mpr _root_.Prod.contDiff_realPlaneXDy).mem_smoothBundleForms⟩

private def planeRDs : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  SmoothForm.mpullback Prod.swap contMDiff_prodSwap planeSDr

private theorem planeSDr_apply (p : ℝ × ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planeSDr.1 p v = p.1 * (v 0).2 := _root_.Prod.realPlaneXDy_apply p v

private theorem planeRDs_apply (p : ℝ × ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planeRDs.1 p v = p.2 * (v 0).1 := by
  have hswap : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Prod.swap p (v 0) = ((v 0).2, (v 0).1) := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.fderiv ▸ rfl
  rw [planeRDs, SmoothForm.mpullback_apply, planeSDr_apply, hswap]; rfl

private theorem eval₂_stdSymplectic_plane (p : ℝ × ℝ) (v₀ v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    SmoothBundleForm.eval₂ ((stdSymplecticForm (V := ℝ)).constSmooth) p v₀ v₁ =
      (v₀ : ℝ × ℝ).1 * (v₁ : ℝ × ℝ).2 - (v₀ : ℝ × ℝ).2 * (v₁ : ℝ × ℝ).1 := by
  let u₀ : ℝ × ℝ := v₀; let u₁ : ℝ × ℝ := v₁
  rw [SymplecticForm.fromTangentSpace_constSmooth_apply]
  have heq : (stdSymplecticForm (V := ℝ))
      (NormedSpace.fromTangentSpace p v₀) (NormedSpace.fromTangentSpace p v₁) =
      (stdSymplecticForm (V := ℝ)) u₀ u₁ := rfl
  rw [heq, stdSymplecticForm_apply]
  simp only [RCLike.inner_apply, conj_trivial]; dsimp only [u₀, u₁]; ring

private theorem mextDerivₗ_planeSDr :
    mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeSDr = (stdSymplecticForm (V := ℝ)).constSmooth := by
  apply SmoothBundleForm.ext_eval₂; intro p v₀ v₁
  let u₀ : ℝ × ℝ := v₀; let u₁ : ℝ × ℝ := v₁
  have hlhs : SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeSDr) p v₀ v₁ =
      u₀.1 * u₁.2 - u₁.1 * u₀.2 := by
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, planeSDr,
      TauCeti.Prod.mextDeriv_realPlaneXDy]
    change ((_root_.Prod.realPlaneDx p).wedge (_root_.Prod.realPlaneDy p)) ![u₀, u₁] = _
    rw [ContinuousAlternatingMap.wedge_apply_one_one, _root_.Prod.realPlaneDx_apply,
      _root_.Prod.realPlaneDx_apply, _root_.Prod.realPlaneDy_apply, _root_.Prod.realPlaneDy_apply]
    simp only [Matrix.cons_val_zero]
  rw [hlhs, eval₂_stdSymplectic_plane]; dsimp only [u₀, u₁]; ring

private theorem mextDeriv_planeSDr_eq_std :
    mextDeriv planeSDr.1 = ((stdSymplecticForm (V := ℝ)).constSmooth).1 :=
  (mextDerivₗ_apply 𝓘(ℝ, ℝ × ℝ) 1 planeSDr).symm.trans (congrArg Subtype.val mextDerivₗ_planeSDr)

private theorem mextDeriv_planeRDs_eq_neg_std :
    mextDeriv planeRDs.1 = -((stdSymplecticForm (V := ℝ)).constSmooth).1 := by
  have hd : mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeRDs = -(stdSymplecticForm (V := ℝ)).constSmooth := by
    rw [planeRDs, SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_planeSDr]
    apply SmoothBundleForm.ext_eval₂
    intro p v₀ v₁
    rw [SmoothForm.eval₂_mpullback, SymplecticForm.eval₂_constSmooth_mfderiv_eq]
    have hswap (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
        mvfderiv 𝓘(ℝ, ℝ × ℝ) Prod.swap p u = ((u : ℝ × ℝ).2, (u : ℝ × ℝ).1) := by
      rw [mvfderiv_eq_fderiv]
      exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.fderiv ▸ rfl
    rw [hswap v₀, hswap v₁, stdSymplecticForm_apply]
    rw [SmoothBundleForm.eval₂_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
      ContinuousAlternatingMap.neg_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_stdSymplectic_plane]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  exact (mextDerivₗ_apply 𝓘(ℝ, ℝ × ℝ) 1 planeRDs).symm.trans (congrArg Subtype.val hd)

variable {E_F H_F F : Type*} [NormedAddCommGroup E_F] [NormedSpace ℝ E_F] [TopologicalSpace H_F]
  {I_F : ModelWithCorners ℝ E_F H_F} [TopologicalSpace F] [ChartedSpace H_F F]
  [IsManifold I_F ∞ F]

/-- The **weighted GPS boundary collar Liouville one-form**
$\lambda_{\mathrm{collar}, a} = \mathrm{pr}_1^* \lambda_F + (1 - a) s\,dr - a r\,ds$ on
$F \times (\mathbb{R}_s \times \mathbb{R}_r)$. -/
public def collarLiouvilleForm (α_F : SmoothForm I_F F ℝ 1) (a : ℝ) :
    SmoothForm (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (F × (ℝ × ℝ)) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst α_F +
    SmoothForm.mpullback Prod.snd contMDiff_snd ((1 - a) • planeSDr - a • planeRDs)

/-- The **boundary collar symplectic two-form** $\sigma_F \oplus (ds \wedge dr)$ on
$F \times (\mathbb{R}_s \times \mathbb{R}_r)$. -/
public def collarSymplecticForm (σ_F : SmoothTwoForm I_F F) :
    SmoothTwoForm (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (F × (ℝ × ℝ)) :=
  σ_F.prod (stdSymplecticForm (V := ℝ)).constSmooth

/-- Smooth embedding $\iota_F \colon F \to F \times (\mathbb{R} \times \mathbb{R})$,
$x \mapsto (x, (0, 0))$, of the symplectic boundary leaf space $\{s = 0, r = 0\}$. -/
@[expose]
public def collarBoundaryEmbedding (x : F) : F × (ℝ × ℝ) := (x, (0, 0))

/-- **Ganatra–Pardon–Shende boundary collar splitting & exact weight gauge theorem**:
1. For every weight $a \in \mathbb{R}$, $d\lambda_{\mathrm{collar}, a} = \sigma_F \oplus (ds \wedge
   dr)$, which is symplectic whenever $\sigma_F$ is nondegenerate.
2. The identity map on $F \times (\mathbb{R} \times \mathbb{R})$ is an exact symplectic map from
   weight $a$ to weight $1$ ($\lambda_F - r\,ds$) with explicit primitive $(1 - a) s r$.
3. Pulling back along $\iota_F(x) = (x, (0, 0))$ recovers $\lambda_F$ and $\sigma_F$. -/
public theorem boundaryCollar_symplectomorphic {σ_F : SmoothTwoForm I_F F}
    {α_F : SmoothForm I_F F ℝ 1}
    (hdF : mextDeriv α_F.1 = σ_F.1) (a : ℝ) :
    mextDeriv (collarLiouvilleForm α_F a).1 = (collarSymplecticForm σ_F).1 ∧
      (σ_F.IsNondegenerate → (collarSymplecticForm σ_F).IsSymplectic) ∧
      PaperLib.Symplectic.IsExactSymplecticMapWith (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (I_F.prod 𝓘(ℝ, ℝ × ℝ))
        (-collarLiouvilleForm α_F a) (-collarLiouvilleForm α_F 1) _root_.id
        (fun p : F × (ℝ × ℝ) ↦ (1 - a) * p.2.1 * p.2.2) ∧
      SmoothForm.mpullback collarBoundaryEmbedding
        (show ContMDiff I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) ∞ collarBoundaryEmbedding from
          contMDiff_id.prodMk contMDiff_const)
        (collarLiouvilleForm α_F a) = α_F ∧
      SmoothForm.mpullback collarBoundaryEmbedding
        (show ContMDiff I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) ∞ collarBoundaryEmbedding from
          contMDiff_id.prodMk contMDiff_const)
        (collarSymplecticForm σ_F) = σ_F := by
  have hd_plane : mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 ((1 - a) • planeSDr - a • planeRDs) =
      (stdSymplecticForm (V := ℝ)).constSmooth := by
    apply Subtype.ext
    rw [map_sub, map_smul, map_smul, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul,
      mextDerivₗ_apply, mextDerivₗ_apply, mextDeriv_planeSDr_eq_std, mextDeriv_planeRDs_eq_neg_std]
    funext p; ext v
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
    ring
  have hd_Fₗ : mextDerivₗ I_F 1 α_F = σ_F :=
    Subtype.ext ((mextDerivₗ_apply I_F 1 α_F).trans hdF)
  have hd_collar : mextDerivₗ (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 1 (collarLiouvilleForm α_F a) =
      collarSymplecticForm σ_F := by
    rw [collarLiouvilleForm, map_add, SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.mextDerivₗ_mpullback, hd_Fₗ, hd_plane]
    exact (SmoothTwoForm.prod_def σ_F (stdSymplecticForm (V := ℝ)).constSmooth).symm
  have hsm_emb_inf : ContMDiff I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) ∞ (collarBoundaryEmbedding (F := F)) :=
    contMDiff_id.prodMk (contMDiff_const (c := ((0 : ℝ), (0 : ℝ))))
  have hpull_1form : SmoothForm.mpullback (collarBoundaryEmbedding (F := F)) hsm_emb_inf
      (collarLiouvilleForm α_F a) = α_F := by
    apply Subtype.ext
    funext x; ext v
    simp only [collarLiouvilleForm, map_add, SmoothForm.coe_mpullback,
      Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, mpullback_apply]
    have hsm_emb : ContMDiff I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 1 (collarBoundaryEmbedding (F := F)) :=
      contMDiff_id.prodMk (contMDiff_const (c := ((0 : ℝ), (0 : ℝ))))
    have hmf_fst : mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst (collarBoundaryEmbedding x)
        (mfderiv I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarBoundaryEmbedding x (v 0)) = v 0 := by
      rw [← mfderiv_comp_apply x mdifferentiableAt_fst (hsm_emb.mdifferentiable one_ne_zero x)]
      change mfderiv I_F I_F _root_.id x (v 0) = v 0
      rw [mfderiv_id]; rfl
    have hmf_snd : mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.snd (collarBoundaryEmbedding x)
        (mfderiv I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarBoundaryEmbedding x (v 0)) = 0 := by
      rw [← mfderiv_comp_apply x mdifferentiableAt_snd (hsm_emb.mdifferentiable one_ne_zero x)]
      change mfderiv I_F 𝓘(ℝ, ℝ × ℝ) (fun _ : F ↦ ((0 : ℝ), (0 : ℝ))) x (v 0) = 0
      rw [mfderiv_const]; rfl
    have harg1 : (fun i : Fin 1 ↦ mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst
        (collarBoundaryEmbedding x)
        (mfderiv I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarBoundaryEmbedding x (v i))) =
        v := by ext i; fin_cases i; exact hmf_fst
    have harg2 : (fun i : Fin 1 ↦ mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.snd
        (collarBoundaryEmbedding x)
        (mfderiv I_F (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarBoundaryEmbedding x (v i))) =
        fun _ ↦ 0 := by ext i; fin_cases i; exact hmf_snd
    rw [harg1, harg2]
    let zf : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) := fun _ ↦ 0
    have h0 : (((1 - a) • planeSDr - a • planeRDs).1 ((0 : ℝ), (0 : ℝ))) zf = 0 := by
      simp [zf, planeSDr_apply, planeRDs_apply]
    change α_F.1 x v + (((1 - a) • planeSDr - a • planeRDs).1 ((0 : ℝ), (0 : ℝ))) zf = α_F.1 x v
    rw [h0, add_zero]
  refine ⟨(mextDerivₗ_apply (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 1 (collarLiouvilleForm α_F a)).symm.trans
    (congrArg Subtype.val hd_collar), fun hnd ↦ ?_, ?_, hpull_1form, ?_⟩
  · have hsympF : σ_F.IsSymplectic :=
      ⟨by rw [SmoothForm.isClosed_def, ← hdF, SmoothForm.mextDeriv_mextDeriv], hnd⟩
    exact hsympF.prod (stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth
  · rw [PaperLib.Symplectic.isExactSymplecticMapWith_iff]
    have hsm_g : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (1 - a) * q.1 * q.2) :=
      (contDiff_const.mul contDiff_fst).mul contDiff_snd
    refine ⟨contMDiff_id, hsm_g.contMDiff.comp contMDiff_snd, ?_⟩
    funext p
    ext v
    have hd_g (q : ℝ × ℝ) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ (1 - a) * z.1 * z.2) q w =
          (1 - a) * q.1 * (w : ℝ × ℝ).2 + (1 - a) * q.2 * (w : ℝ × ℝ).1 := by
      rw [mvfderiv_eq_fderiv]
      have hfd : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - a) * z.1 * z.2)
          (((1 - a) * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            q.2 • ((1 - a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
        (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (1 - a)).mul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))).congr_fderiv
          (ContinuousLinearMap.ext fun u ↦ by simp [mul_comm, mul_left_comm, add_comm])
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
      let u : ℝ × ℝ := w
      change (((1 - a) * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          q.2 • ((1 - a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) u =
        (1 - a) * q.1 * u.2 + (1 - a) * q.2 * u.1
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [mextDeriv_ofFunction]
    simp only [collarLiouvilleForm, sub_self, zero_smul, zero_sub, one_smul, map_neg,
      SmoothForm.coe_mpullback, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sub,
      Submodule.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, mpullback_id,
      mpullback_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      planeSDr_apply, planeRDs_apply, smul_eq_mul]
    have hcomp_g : mvfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (fun z : F × (ℝ × ℝ) ↦ (1 - a) * z.2.1 * z.2.2)
        p (v 0) = mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ ↦ (1 - a) * q.1 * q.2) p.2
          (mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.snd p (v 0)) :=
      mvfderiv_comp_apply p (hsm_g.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_snd
        (v 0)
    rw [hcomp_g, hd_g]
    ring
  · rw [← hd_collar, ← SmoothForm.mextDerivₗ_mpullback, hpull_1form, hd_Fₗ]

end BoundaryCollar

/-! ### 3. Cotangent Sector $T^* N$ of a Compact Manifold with Boundary -/

section CotangentSector

/-- Fiberwise radial Euler flow $\Phi_t(q, p) = (q, e^t p)$ on any cotangent bundle $T^* N$. -/
@[expose]
public def cotangentEulerFlow {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N] [ChartedSpace H N]
    (t : ℝ) (z : CotangentBundle I N) : CotangentBundle I N :=
  ⟨z.proj, Real.exp t • z.2⟩

/-- Fiberwise-linear sectorial defining function $I_{\mathrm{def}}(q, p) = p(V(q))$ on $T^* N$
associated to a vector field $V$ on $N$. -/
@[expose]
public def cotangentDefiningFun {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    (V : (q : N) → TangentSpace I q) (z : CotangentBundle I N) : ℝ :=
  z.2 (V z.proj)

private theorem contMDiff_cotangentEulerFlow {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (Function.uncurry (cotangentEulerFlow I (N := N))) := by
  let _ : ContMDiffVectorBundle (⊤ : ℕ∞) (E →L[ℝ] ℝ)
      (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ) I := inferInstance
  intro p
  rw [contMDiffAt_totalSpace_iff]
  have hproj_sm : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) I (⊤ : ℕ∞)
      (fun w : ℝ × CotangentBundle I N ↦ w.2.proj) :=
    (contMDiff_proj (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ)).comp contMDiff_snd
  refine ⟨hproj_sm p, ?_⟩
  let e := trivializationAt (E →L[ℝ] ℝ) (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ) p.2.proj
  have hp_mem : p.2.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p.2.proj
  have hev : (fun w : ℝ × CotangentBundle I N ↦ (e (cotangentEulerFlow I w.1 w.2)).2) =ᶠ[𝓝 p]
      fun w ↦ Real.exp w.1 • (e w.2).2 := by
    have hopen : IsOpen ((Prod.snd : ℝ × CotangentBundle I N → CotangentBundle I N) ⁻¹'
        (TotalSpace.proj ⁻¹' e.baseSet)) :=
      (e.open_baseSet.preimage
        (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
          (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ))).preimage continuous_snd
    filter_upwards [hopen.mem_nhds hp_mem] with w hw
    exact e.linear ℝ hw |>.map_smul (Real.exp w.1) w.2.2
  have hexp : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun w : ℝ × CotangentBundle I N ↦ Real.exp w.1) p :=
    ((Real.contDiff_exp.contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) Real.exp).comp contMDiff_fst) p
  have hsnd_id : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (⊤ : ℕ∞) (Prod.snd : ℝ × CotangentBundle I N → CotangentBundle I N) := contMDiff_snd
  have hsnd_e : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, E →L[ℝ] ℝ) (⊤ : ℕ∞)
      (fun w : ℝ × CotangentBundle I N ↦ (e w.2).2) p :=
    (contMDiffAt_totalSpace_iff.mp (hsnd_id p)).2
  exact (hexp.smul hsnd_e).congr_of_eventuallyEq hev

private theorem contMDiff_cotangentDefiningFun {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {V : (q : N) → TangentSpace I q}
    (hV : ContMDiff I I.tangent ∞ (T% V)) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ (cotangentDefiningFun V) := by
  have : IsManifold I ((⊤ : ℕ∞) + 1) N := by simpa using ‹IsManifold I ∞ N›
  let _ : ContMDiffVectorBundle (⊤ : ℕ∞) E (TangentSpace I : N → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hid : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun z : CotangentBundle I N ↦ z) := contMDiff_id
  have hVl : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I.tangent (⊤ : ℕ∞)
      (fun z : CotangentBundle I N ↦ (⟨z.proj, V z.proj⟩ : TangentBundle I N)) :=
    hV.comp (contMDiff_proj (IB := I) (F := E →L[ℝ] ℝ)
      (E := fun q : N ↦ TangentSpace I q →L[ℝ] ℝ))
  have happ := ContMDiff.clm_bundle_apply (E₂ := Trivial N ℝ) hid hVl
  intro z
  refine ((contMDiffAt_totalSpace_iff.mp (happ z)).2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [Trivial.eq_trivialization N ℝ, cotangentDefiningFun]

private theorem sectorSkeleton_cotangentEulerFlow {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] :
    sectorSkeleton (cotangentEulerFlow I (N := N)) =
      Set.range (zeroSection (E →L[ℝ] ℝ) (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ)) := by
  let _ : ContMDiffVectorBundle (⊤ : ℕ∞) (E →L[ℝ] ℝ)
      (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ) I := inferInstance
  have hproj_cont : Continuous (TotalSpace.proj : CotangentBundle I N → N) :=
    FiberBundle.continuous_proj (E →L[ℝ] ℝ) (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ)
  ext z
  rw [mem_sectorSkeleton_iff]
  constructor
  · intro hcomp
    have hz0 : z.2 = 0 := by
      by_contra hne
      let e := trivializationAt (E →L[ℝ] ℝ) (fun q : N ↦ TangentSpace I q →L[ℝ] ℝ) z.proj
      have hq : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ z.proj
      have hsub_src : closure ((fun t : ℝ ↦ cotangentEulerFlow I t z) '' Ici 0) ⊆ e.source := by
        have hclosed : IsClosed (TotalSpace.proj ⁻¹' {z.proj} : Set (CotangentBundle I N)) :=
          isClosed_singleton.preimage hproj_cont
        have himg : ((fun t : ℝ ↦ cotangentEulerFlow I t z) '' Ici 0) ⊆
            TotalSpace.proj ⁻¹' {z.proj} := by
          rintro _ ⟨t, _, rfl⟩; rfl
        intro w hw
        have hw_proj : w.proj = z.proj := hclosed.closure_subset_iff.mpr himg hw
        exact e.mem_source.mpr (hw_proj ▸ hq)
      have hcomp_img : IsCompact
          ((fun w ↦ (e w).2) '' closure ((fun t : ℝ ↦ cotangentEulerFlow I t z) '' Ici 0)) :=
        hcomp.image_of_continuousOn (e.continuousOn.snd.mono hsub_src)
      obtain ⟨C, hC⟩ := hcomp_img.isBounded.subset_closedBall 0
      let v₀ : E →L[ℝ] ℝ := (e z).2
      have hv₀_ne : v₀ ≠ 0 := by
        intro hv0
        let z₀ : CotangentBundle I N := ⟨z.proj, 0⟩
        have hz_src : z ∈ e.source := e.mem_source.mpr hq
        have hz₀_src : z₀ ∈ e.source := e.mem_source.mpr hq
        have he_z₀ : (e z₀).2 = 0 := by
          have hm := (e.linear ℝ hq).map_smul (0 : ℝ) (0 : TangentSpace I z.proj →L[ℝ] ℝ)
          simpa [z₀] using hm
        have he_eq : e z = e z₀ :=
          Prod.ext ((e.coe_fst hz_src).trans (e.coe_fst hz₀_src).symm) (hv0.trans he_z₀.symm)
        have hz_eq : z = z₀ := e.injOn hz_src hz₀_src he_eq
        rw [hz_eq] at hne
        exact hne rfl
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let t₀ : ℝ := max 0 (Real.log ((max C 0 + 1) / ‖v₀‖))
      have hmem_cl : cotangentEulerFlow I t₀ z ∈
          closure ((fun t : ℝ ↦ cotangentEulerFlow I t z) '' Ici 0) :=
        subset_closure ⟨t₀, le_max_left _ _, rfl⟩
      have hmem_ball := hC ⟨cotangentEulerFlow I t₀ z, hmem_cl, rfl⟩
      rw [mem_closedBall_zero_iff] at hmem_ball
      dsimp only at hmem_ball
      have heval : (e (cotangentEulerFlow I t₀ z)).2 = Real.exp t₀ • v₀ :=
        (e.linear ℝ hq).map_smul (Real.exp t₀) z.2
      rw [heval, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hmem_ball
      have hexp_ge : (max C 0 + 1) / ‖v₀‖ ≤ Real.exp t₀ := by
        rw [← Real.exp_log (div_pos (by linarith [le_max_right C 0]) hv₀_pos)]
        exact Real.exp_le_exp.mpr (le_max_right _ _)
      have hbig : max C 0 + 1 ≤ Real.exp t₀ * ‖v₀‖ := by
        have hm := mul_le_mul_of_nonneg_right hexp_ge hv₀_pos.le
        rwa [div_mul_cancel₀ _ hv₀_pos.ne'] at hm
      linarith [le_max_left C 0]
    cases z with | mk q p =>
      change p = 0 at hz0
      subst hz0
      exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    have himg : ((fun t : ℝ ↦ cotangentEulerFlow I t
        (zeroSection (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) q)) '' Ici 0) =
        {zeroSection (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) q} := by
      ext w
      simp only [mem_image, mem_Ici, mem_singleton_iff]
      refine ⟨?_, fun hw ↦ ⟨0, le_rfl, ?_⟩⟩
      · rintro ⟨t, _, rfl⟩
        dsimp only [cotangentEulerFlow, zeroSection]
        rw [smul_zero]
      · subst hw
        dsimp only [cotangentEulerFlow, zeroSection]
        rw [Real.exp_zero, one_smul]
    rw [himg, isClosed_singleton.closure_eq]
    exact isCompact_singleton

private theorem mfderiv_proj_hamiltonian_cotangentDefiningFun {n : ℕ} {H N : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {V : (q : N) → TangentSpace I q} (hVs : ContMDiff I I.tangent ∞ (T% V))
    (z : CotangentBundle I N) :
    mfderiv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I N → N) z
      ((CotangentBundle.symplecticForm I N).hamiltonianVectorField
        (cotangentDefiningFun V) z) = V z.proj := by
  have hnd : (CotangentBundle.symplecticForm I N).IsNondegenerate :=
    (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate
  have hI_sm : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (cotangentDefiningFun V) := contMDiff_cotangentDefiningFun hVs
  suffices ∀ η : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ,
      η (mfderiv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I N → N) z
        ((CotangentBundle.symplecticForm I N).hamiltonianVectorField
          (cotangentDefiningFun V) z)) = η (V z.proj) by
    let uL : EuclideanSpace ℝ (Fin (n + 1)) :=
      mfderiv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I N → N) z
        ((CotangentBundle.symplecticForm I N).hamiltonianVectorField
          (cotangentDefiningFun V) z)
    let uR : EuclideanSpace ℝ (Fin (n + 1)) := V z.proj
    have heqE : uL = uR := by ext i; exact this (EuclideanSpace.proj i)
    exact heqE
  intro η
  let p₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := z.2
  let c : ℝ → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := fun t ↦ p₀ + t • η
  have hc_fderiv : HasFDerivAt c (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) η) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add p₀).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun r ↦ by simp)
  have hmk := CotangentBundle.hasMFDerivAt_mk (I := I) z.proj (hc := hc_fderiv.hasMFDerivAt)
  let β : ℝ → CotangentBundle I N := fun t ↦
    TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (E := fun q : N ↦ TangentSpace I q →L[ℝ] ℝ) z.proj (c t)
  have hβ0 : β 0 = z :=
    CotangentBundle.ext rfl fun u ↦ by
      let uE : EuclideanSpace ℝ (Fin (n + 1)) := u
      change (p₀ + (0 : ℝ) • η) uE = p₀ uE
      simp
  let w_η : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z := (0, η)
  have hham := (SmoothTwoForm.isHamiltonianVectorField_iff.mp
    (hnd.isHamiltonianVectorField_hamiltonianVectorField (cotangentDefiningFun V))) z w_η
  have hdI : mvfderiv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
      (cotangentDefiningFun V) z w_η = η (V z.proj) := by
    let vE : EuclideanSpace ℝ (Fin (n + 1)) := V z.proj
    let e1 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)
    have hval : (cotangentDefiningFun V ∘ β) = fun t : ℝ ↦ p₀ vE + t * η vE := by
      ext t; change (p₀ + t • η) vE = p₀ vE + t * η vE; simp [add_apply, smul_apply, smul_eq_mul]
    have hd2 : HasDerivAt (fun t : ℝ ↦ p₀ vE + t * η vE) (η vE) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η vE)).const_add (p₀ vE)
    have hlhs : mvfderiv 𝓘(ℝ, ℝ) (cotangentDefiningFun V ∘ β) (0 : ℝ) e1 = η vE := by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, hval, hd2.hasFDerivAt.fderiv]; simp
    have hrhs : ∀ (z' : CotangentBundle I N), β 0 = z' →
        MDifferentiableAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
          (cotangentDefiningFun V) (β 0) →
        mvfderiv 𝓘(ℝ, ℝ) (cotangentDefiningFun V ∘ β) (0 : ℝ) e1 =
          mvfderiv (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) (cotangentDefiningFun V) z'
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1)))
              (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) η) := by
      rintro _ rfl hg; rw [mvfderiv_comp_apply (0 : ℝ) hg hmk.mdifferentiableAt, hmk.mfderiv]
      have hev : (((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) η)) e1 :
          TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) (β 0)) =
          ContinuousLinearMap.inr ℝ _ _ η := by
        change (0, ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • η) = (0, η); simp [one_apply_eq_self]
      exact congrArg (mvfderiv _ (cotangentDefiningFun V) _) hev
    exact (hrhs z hβ0 ((hI_sm.contMDiffAt (x := β 0)).mdifferentiableAt (by simp))).symm.trans hlhs
  rw [hdI, CotangentBundle.eval₂_symplecticForm] at hham
  let vX : EuclideanSpace ℝ (Fin (n + 1)) × (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :=
    (CotangentBundle.symplecticForm I N).hamiltonianVectorField (cotangentDefiningFun V) z
  have hsd : strongDualCotangentSymplecticForm vX (0, η) = η (V z.proj) := hham
  rw [strongDualCotangentSymplecticForm_apply, map_zero, sub_zero] at hsd
  rw [Bundle.mfderiv_proj]; exact hsd

private theorem mvfderiv_cotangentDefiningFun_euler {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {V : (q : N) → TangentSpace I q}
    (hVs : ContMDiff I I.tangent ∞ (T% V)) (z : CotangentBundle I N) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentDefiningFun V) z
      (vectorBundleEulerField I z) = 1 * cotangentDefiningFun V z := by
  have hI_sm : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ (cotangentDefiningFun V) :=
    contMDiff_cotangentDefiningFun hVs
  let γ : ℝ → CotangentBundle I N := fun t ↦ ⟨z.proj, Real.exp t • z.2⟩
  let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)
  have hz0 : γ 0 = z := by
    cases z; dsimp only [γ]; rw [Real.exp_zero, one_smul]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp t * cotangentDefiningFun V z)
      (1 * cotangentDefiningFun V z) 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const (cotangentDefiningFun V z)
  have hfun : (cotangentDefiningFun V ∘ γ) =
      fun t : ℝ ↦ Real.exp t * cotangentDefiningFun V z := by
    ext t; simp [cotangentDefiningFun, γ]
  have hlhs : mvfderiv 𝓘(ℝ, ℝ) (cotangentDefiningFun V ∘ γ) (0 : ℝ) e1 =
      1 * cotangentDefiningFun V z := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hfun, hexp.hasFDerivAt.fderiv]; simp
  have hrhs : ∀ (z' : CotangentBundle I N), γ 0 = z' →
      MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) (cotangentDefiningFun V) (γ 0) →
      HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vectorBundleEulerField I (γ 0))) →
      mvfderiv 𝓘(ℝ, ℝ) (cotangentDefiningFun V ∘ γ) (0 : ℝ) e1 =
        mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentDefiningFun V) z'
          (vectorBundleEulerField I z') := by
    rintro _ rfl hg hm
    rw [mvfderiv_comp_apply (0 : ℝ) hg hm.mdifferentiableAt, hm.mfderiv]
    have hev : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (vectorBundleEulerField I (γ 0))) e1 :
        TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (γ 0)) = vectorBundleEulerField I (γ 0) := by
      change ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • (vectorBundleEulerField I (γ 0) : E × (E →L[ℝ] ℝ)) = _
      simp [one_apply_eq_self]
    exact congrArg (mvfderiv _ (cotangentDefiningFun V) _) hev
  exact (hrhs z hz0 ((hI_sm.contMDiffAt (x := γ 0)).mdifferentiableAt (by simp))
    (isMIntegralCurve_vectorBundleEulerField (I := I) z 0)).symm.trans hlhs

/-- **Cotangent sector theorem (`T^* N`)**: for every compact Hausdorff smooth $(n + 1)$-manifold
with boundary $N$ modeled on $\mathbb{R}^{n+1}_{\ge 0}$, the cotangent bundle
$\bigl(T^* N, \omega_{\mathrm{can}}, -\lambda_{\mathrm{can}}\bigr)$ is a Ganatra–Pardon–Shende
Liouville sector whose sector skeleton under the radial Euler flow equals the zero section
$0_N \subseteq T^* N$. -/
public theorem cotangentSector_of_manifoldWithBoundary {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N]
    [CompactSpace N] [T2Space N] :
    IsLiouvilleSector ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
        (CotangentBundle.symplecticForm (𝓡∂ (n + 1)) N)
        (-CotangentBundle.liouvilleForm (𝓡∂ (n + 1)) N) ∧
      sectorSkeleton (cotangentEulerFlow (𝓡∂ (n + 1)) (N := N)) =
        Set.range (zeroSection (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
          (fun q : N ↦ TangentSpace (𝓡∂ (n + 1)) q →L[ℝ] ℝ)) := by
  have hnd : (CotangentBundle.symplecticForm (𝓡∂ (n + 1)) N).IsNondegenerate :=
    (CotangentBundle.isSymplectic_symplecticForm (I := 𝓡∂ (n + 1)) (M := N)).isNondegenerate
  have hd : mextDeriv (-CotangentBundle.liouvilleForm (𝓡∂ (n + 1)) N).1 =
      (CotangentBundle.symplecticForm (𝓡∂ (n + 1)) N).1 := by
    rw [SmoothForm.neg_toRoughForm, mextDeriv_neg,
      CotangentBundle.symplecticForm_eq_neg_mextDeriv]
  obtain ⟨V, hV_out⟩ := TauCeti.exists_isOutwardPointingField (n := n) (M := N)
  have hVs : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% V) := hV_out.contMDiff
  have hI_sm : ContMDiff ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (cotangentDefiningFun V) := contMDiff_cotangentDefiningFun hVs
  refine ⟨⟨hnd, hd, vectorBundleEulerField (𝓡∂ (n + 1)), cotangentEulerFlow (𝓡∂ (n + 1)), univ, 1,
    cotangentDefiningFun V, contMDiff_vectorBundleEulerField (m := ∞),
    CotangentBundle.symplecticForm_interior_vectorBundleEulerField, ?_, ?_⟩,
    sectorSkeleton_cotangentEulerFlow (𝓡∂ (n + 1))⟩
  · refine ⟨contMDiff_cotangentEulerFlow, fun z ↦ ?_, fun s t z ↦ ?_,
      fun z ↦ isMIntegralCurve_vectorBundleEulerField z, fun t z hz ↦ ?_⟩
    · cases z; dsimp only [cotangentEulerFlow]; rw [Real.exp_zero, one_smul]
    · cases z; dsimp only [cotangentEulerFlow]; rw [Real.exp_add, mul_smul]
    · rw [mem_boundary_cotangentBundle_iff] at hz ⊢; exact hz
  · refine ⟨one_pos, isOpen_univ, subset_univ _, hI_sm,
      ⟨∅, isCompact_empty, fun z _ ↦ mvfderiv_cotangentDefiningFun_euler (𝓡∂ (n + 1)) hVs z⟩,
      (CotangentBundle.symplecticForm (𝓡∂ (n + 1)) N).hamiltonianVectorField
        (cotangentDefiningFun V),
      hnd.contMDiff_hamiltonianVectorField le_rfl (by simpa using hI_sm),
      hnd.isHamiltonianVectorField_hamiltonianVectorField (cotangentDefiningFun V),
      fun z hz ↦ ?_⟩
    rw [isModelOutward_cotangentBundle_iff, isModelOutward_euclideanHalfSpace_iff,
      mfderiv_proj_hamiltonian_cotangentDefiningFun (𝓡∂ (n + 1)) hVs z]
    exact hV_out.isOutwardPointing (mem_boundary_cotangentBundle_iff.mp hz.2)

end CotangentSector

/-! ### 4. Sectorial Products, Symmetric Weight-$1/2$ Gluing, and Relative Cores -/

section ProductsAndGluing

/-- Product Liouville one-form $\mathrm{pr}_1^* \alpha_X + \mathrm{pr}_2^* \alpha_V$ on $X \times
V$. -/
public def productLiouvilleForm {E H X F H' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace V] [ChartedSpace H' V] [IsManifold J ∞ V]
    (α_X : SmoothForm I X ℝ 1) (α_V : SmoothForm J V ℝ 1) :
    SmoothForm (I.prod J) (X × V) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst α_X +
    SmoothForm.mpullback Prod.snd contMDiff_snd α_V

/-- **Product of a Liouville sector with a boundaryless Liouville manifold**: if $(X, \sigma_X,
\alpha_X)$ admits a global sectorial defining function $I_X$ of weight $a > 0$ ($K = \emptyset$, as
holds for all cotangent and collar sectors) and $(V, \sigma_V, \alpha_V)$ is a boundaryless
Liouville manifold, then $(X \times V, \sigma_X \oplus \sigma_V, \alpha_X \oplus \alpha_V)$ is a
Liouville sector with weight-$a$ defining function $I_X \circ \mathrm{pr}_1$ and symplectic boundary
locus $F_X \times V$. -/
public theorem product_of_sectors {E H X F H' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace V] [ChartedSpace H' V]
    [IsManifold J ∞ V]
    {σ_X : SmoothTwoForm I X} {α_X : SmoothForm I X ℝ 1}
    {Z_X : (x : X) → TangentSpace I x} {Φ_X : ℝ → X → X} {a : ℝ} {I_X : X → ℝ}
    {X_I : (x : X) → TangentSpace I x}
    (hnd_X : σ_X.IsNondegenerate) (hd_X : mextDeriv α_X.1 = σ_X.1)
    (hZ_Xs : ContMDiff I I.tangent ∞ (T% Z_X)) (hZ_Xα : RoughForm.interior Z_X σ_X.1 = α_X.1)
    (hflow_X : IsBoundaryPreservingFlow I Z_X Φ_X)
    (ha : 0 < a) (hI_Xs : ContMDiff I 𝓘(ℝ) ∞ I_X)
    (hhom_X : ∀ x : X, mvfderiv I I_X x (Z_X x) = a * I_X x)
    (hXI_s : ContMDiff I I.tangent ∞ (T% X_I))
    (hXI_ham : σ_X.IsHamiltonianVectorField I_X X_I)
    (hXI_out : ∀ x ∈ I.boundary X, IsModelOutward I x (X_I x))
    {σ_V : SmoothTwoForm J V} {α_V : SmoothForm J V ℝ 1}
    (hV : IsLiouvilleManifoldWithBoundary J σ_V α_V) :
    IsLiouvilleSector (I.prod J) (σ_X.prod σ_V) (productLiouvilleForm α_X α_V) ∧
      symplecticBoundaryLocus (I.prod J) (I_X ∘ Prod.fst : X × V → ℝ) =
        symplecticBoundaryLocus I I_X ×ˢ (univ : Set V) := by
  obtain ⟨Z_V, Φ_V, hZ_Vs, hZ_Vα, hflow_V⟩ := hV.exists_flow
  have hd_prod : mextDeriv (productLiouvilleForm α_X α_V).1 = (σ_X.prod σ_V).1 := by
    have hdXₗ : mextDerivₗ I 1 α_X = σ_X := Subtype.ext ((mextDerivₗ_apply I 1 α_X).trans hd_X)
    have hdVₗ : mextDerivₗ J 1 α_V = σ_V :=
      Subtype.ext ((mextDerivₗ_apply J 1 α_V).trans hV.mextDeriv_eq)
    have h1 : mextDerivₗ (I.prod J) 1 (productLiouvilleForm α_X α_V) = σ_X.prod σ_V := by
      rw [productLiouvilleForm, map_add, SmoothForm.mextDerivₗ_mpullback,
        SmoothForm.mextDerivₗ_mpullback, hdXₗ, hdVₗ]
      exact (SmoothTwoForm.prod_def σ_X σ_V).symm
    exact (mextDerivₗ_apply (I.prod J) 1 _).symm.trans (congrArg Subtype.val h1)
  have hint_prod : RoughForm.interior (Manifold.prodVectorField Z_X Z_V) (σ_X.prod σ_V).1 =
      (productLiouvilleForm α_X α_V).1 := by
    funext p; ext v
    rw [RoughForm.interior_apply, SmoothTwoForm.prod_apply]
    have hX := congrArg (fun η : RoughForm I X ℝ 1 ↦
      η p.1 (fun _ ↦ (Manifold.tangentSpaceProdEquiv p (v 0)).1)) hZ_Xα
    have hY := congrArg (fun η : RoughForm J V ℝ 1 ↦
      η p.2 (fun _ ↦ (Manifold.tangentSpaceProdEquiv p (v 0)).2)) hZ_Vα
    rw [RoughForm.interior_apply] at hX hY
    have hf1 : (fun i : Fin 2 ↦ (Manifold.tangentSpaceProdEquiv p
        (Matrix.vecCons (Manifold.prodVectorField Z_X Z_V p) v i)).1) =
        Matrix.vecCons (Z_X p.1) (fun _ ↦ (Manifold.tangentSpaceProdEquiv p (v 0)).1) := by
      ext i
      fin_cases i
      · exact congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_prodVectorField Z_X Z_V p)
      · rfl
    have hf2 : (fun i : Fin 2 ↦ (Manifold.tangentSpaceProdEquiv p
        (Matrix.vecCons (Manifold.prodVectorField Z_X Z_V p) v i)).2) =
        Matrix.vecCons (Z_V p.2) (fun _ ↦ (Manifold.tangentSpaceProdEquiv p (v 0)).2) := by
      ext i
      fin_cases i
      · exact congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_prodVectorField Z_X Z_V p)
      · rfl
    rw [hf1, hf2, hX, hY]
    simp only [productLiouvilleForm, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.mpullback_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · congr 1; ext i; fin_cases i
      rw [Manifold.tangentSpaceProdEquiv_apply, mfderiv_fst]; rfl
    · congr 1; ext i; fin_cases i
      rw [Manifold.tangentSpaceProdEquiv_apply, mfderiv_snd]; rfl
  have hflow_prod : IsBoundaryPreservingFlow (I.prod J) (Manifold.prodVectorField Z_X Z_V)
      (fun t p ↦ (Φ_X t p.1, Φ_V t p.2)) := by
    refine ⟨?_, fun p ↦ Prod.ext (hflow_X.2.1 p.1) (hflow_V.2.1 p.2),
      fun s t p ↦ Prod.ext (hflow_X.2.2.1 s t p.1) (hflow_V.2.2.1 s t p.2),
      fun p t ↦ ?_, fun t p hp ↦ ?_⟩
    · have huX : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod J)) I ∞ (fun q : ℝ × (X × V) ↦ Φ_X q.1 q.2.1) :=
        hflow_X.1.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))
      have huV : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod J)) J ∞ (fun q : ℝ × (X × V) ↦ Φ_V q.1 q.2.2) :=
        hflow_V.1.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
      exact huX.prodMk huV
    · have hp1 := (hflow_X.2.2.2.1 p.1 t).prodMk (hflow_V.2.2.2.1 p.2 t)
      refine hp1.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
      let r' : ℝ := r
      refine Prod.ext ?_ ?_
      · change r' • Z_X (Φ_X t p.1) =
          (r' • Manifold.prodVectorField Z_X Z_V (Φ_X t p.1, Φ_V t p.2)).1
        rw [← Pi.smul_apply (a := r') (f := Manifold.prodVectorField Z_X Z_V),
          ← Manifold.prodVectorField_smul, Manifold.prodVectorField_fst]; rfl
      · change r' • Z_V (Φ_V t p.2) =
          (r' • Manifold.prodVectorField Z_X Z_V (Φ_X t p.1, Φ_V t p.2)).2
        rw [← Pi.smul_apply (a := r') (f := Manifold.prodVectorField Z_X Z_V),
          ← Manifold.prodVectorField_smul, Manifold.prodVectorField_snd]; rfl
    · rw [mem_boundary_prod_boundaryless_iff] at hp ⊢
      exact hflow_X.2.2.2.2 t p.1 hp
  refine ⟨⟨hnd_X.prod hV.isNondegenerate, hd_prod, Manifold.prodVectorField Z_X Z_V,
    fun t p ↦ (Φ_X t p.1, Φ_V t p.2), univ, a, I_X ∘ Prod.fst,
    Manifold.contMDiff_prodVectorField hZ_Xs hZ_Vs, hint_prod, hflow_prod,
    ha, isOpen_univ, subset_univ _, hI_Xs.comp contMDiff_fst,
    ⟨∅, isCompact_empty, fun p _ ↦ ?_⟩,
    Manifold.prodVectorField X_I (fun _ ↦ 0),
    Manifold.contMDiff_prodVectorField hXI_s (Bundle.contMDiff_zeroSection ℝ (TangentSpace J)),
    ?_, fun p hp ↦ ?_⟩, ?_⟩
  · rw [mvfderiv_comp_fst_apply]
    simpa [Function.comp_def] using hhom_X p.1
  · have h0 : σ_V.IsHamiltonianVectorField (fun _ : V ↦ (0 : ℝ)) (fun _ ↦ 0) := by
      rw [SmoothTwoForm.isHamiltonianVectorField_iff]
      intro y w
      rw [SmoothBundleForm.eval₂_apply, mvfderiv_const, zero_apply]
      exact (σ_V.1 y).toContinuousMultilinearMap.map_coord_zero 0 rfl
    have hp := hXI_ham.prod h0
      ((hI_Xs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero)
      ((contMDiff_const : ContMDiff J 𝓘(ℝ) 1 _).mdifferentiable one_ne_zero)
    simpa [Function.comp_def] using hp
  · rw [isModelOutward_prod_boundaryless_iff, Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact hXI_out p.1 (mem_boundary_prod_boundaryless_iff.mp hp.2)
  · ext p
    simp only [mem_symplecticBoundaryLocus_iff, mem_boundary_prod_boundaryless_iff,
      Function.comp_apply, mem_prod, mem_univ, and_true]

/-- Boundary-reversal involution $\tau(x, (s, r)) = (x, (-s, -r))$ swapping incoming and outgoing
boundary collars across $\{r = 0\}$. -/
@[expose]
public def collarSwapInvolution {F : Type*} (p : F × (ℝ × ℝ)) : F × (ℝ × ℝ) :=
  (p.1, -p.2)

/-- **Symmetric weight-$1/2$ collar invariance**: the boundary-reversal involution
$\tau(x, s, r) = (x, -s, -r)$ preserves `collarLiouvilleForm α_F 2⁻¹` identically. -/
public theorem mpullback_collarSwapInvolution_half {E_F H_F F : Type*}
    [NormedAddCommGroup E_F] [NormedSpace ℝ E_F] [TopologicalSpace H_F]
    {I_F : ModelWithCorners ℝ E_F H_F} [TopologicalSpace F] [ChartedSpace H_F F]
    [IsManifold I_F ∞ F] (α_F : SmoothForm I_F F ℝ 1) :
    SmoothForm.mpullback collarSwapInvolution
      (show ContMDiff (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (I_F.prod 𝓘(ℝ, ℝ × ℝ)) ∞ collarSwapInvolution from
        contMDiff_fst.prodMk contMDiff_snd.neg)
      (collarLiouvilleForm α_F (2⁻¹ : ℝ)) =
      collarLiouvilleForm α_F (2⁻¹ : ℝ) := by
  apply Subtype.ext
  funext p
  ext v
  have hτ_sm : ContMDiff (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 1
      (collarSwapInvolution (F := F)) :=
    contMDiff_fst.prodMk contMDiff_snd.neg
  have hfst : mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst (collarSwapInvolution p)
      (mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarSwapInvolution p (v 0)) =
      mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst p (v 0) := by
    rw [← mfderiv_comp_apply p mdifferentiableAt_fst (hτ_sm.mdifferentiable one_ne_zero p)]
    rfl
  have hsnd : mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.snd (collarSwapInvolution p)
      (mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarSwapInvolution p (v 0)) =
      -(mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.snd p (v 0)) := by
    rw [← mfderiv_comp_apply p mdifferentiableAt_snd (hτ_sm.mdifferentiable one_ne_zero p)]
    change mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) (Neg.neg ∘ Prod.snd) p (v 0) = _
    rw [mfderiv_comp_apply p ((contDiff_neg : ContDiff ℝ ∞ (@Neg.neg (ℝ × ℝ) _)).contMDiff
      |>.mdifferentiableAt (by simp)) mdifferentiableAt_snd, mfderiv_eq_fderiv]
    exact ((ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).toContinuousLinearMap.fderiv)
      ▸ rfl
  simp only [collarLiouvilleForm, map_add, SmoothForm.coe_mpullback, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, mpullback_apply, planeSDr_apply, planeRDs_apply,
    smul_eq_mul]
  have harg1 : (fun i : Fin 1 ↦ mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst
      (collarSwapInvolution p)
      (mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) (I_F.prod 𝓘(ℝ, ℝ × ℝ)) collarSwapInvolution p (v i))) =
      fun i : Fin 1 ↦ mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst p (v i) := by
    ext i; fin_cases i; exact hfst
  rw [harg1, hsnd]
  let A : ℝ := α_F.1 p.1 fun i ↦ mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) I_F Prod.fst p (v i)
  let w : ℝ × ℝ := mfderiv (I_F.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) Prod.snd p (v 0)
  change A + ((1 - 2⁻¹) * ((-p.2).1 * (-w).2) - 2⁻¹ * ((-p.2).2 * (-w).1)) =
    A + ((1 - 2⁻¹) * (p.2.1 * w.2) - 2⁻¹ * (p.2.2 * w.1))
  rw [Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, Prod.snd_neg]
  ring

/-- **Gluing Liouville sectors along a common boundary (`SmoothForm.glue`)**: covering the planar
neck $\mathbb{R}_s \times \mathbb{R}_r$ by the two open half-collars $U_{\mathrm{left}} = \{s < 1\}$
and $U_{\mathrm{right}} = \{s > -1\}$, the restricted weight-$\frac{1}{2}$ collar one-forms are
overlap-compatible and glue via `SmoothForm.glue` to a global collar Liouville form
$\frac{1}{2}(s\,dr - r\,ds)$ whose exterior derivative is symplectic and which receives
`IsSectorInclusion`s from both pieces. -/
public theorem gluing_along_common_boundary :
    ∃ (α_global : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1)
      (α_piece : ∀ b : Bool, SmoothForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b) ℝ 1)
      (hcompat : RoughForm.IsCompatible 𝓘(ℝ, ℝ × ℝ)
        (fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) (F := ℝ) (k := 1) (fun b ↦ (α_piece b).1)),
      (∀ p (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p),
        α_global.1 p ![v] = 2⁻¹ * (p.1 * v.2 - p.2 * v.1)) ∧
        SmoothForm.glue (planeHalfPiece_isLocalDiffeomorph ∞) planeHalfPiece_cover α_piece hcompat =
          α_global ∧
        SmoothTwoForm.IsSymplectic (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1
          (SmoothForm.glue (planeHalfPiece_isLocalDiffeomorph ∞) planeHalfPiece_cover α_piece
            hcompat)) ∧
        ∀ b : Bool, IsSectorInclusion 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (α_piece b) α_global
          (Subtype.val : planeHalfPiece b → ℝ × ℝ) := by
  let α_global : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
    (2⁻¹ : ℝ) • planeSDr - (2⁻¹ : ℝ) • planeRDs
  let α_piece : ∀ b : Bool, SmoothForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b) ℝ 1 :=
    fun b ↦ SmoothForm.mpullback (Subtype.val : planeHalfPiece b → ℝ × ℝ)
      (planeHalfPiece_isLocalDiffeomorph ∞ b).contMDiff α_global
  have hcompat : RoughForm.IsCompatible 𝓘(ℝ, ℝ × ℝ)
      (fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) (F := ℝ) (k := 1) (fun b ↦ (α_piece b).1) := by
    have hfun : (fun b ↦ ((α_piece b).1 : RoughForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b) ℝ 1)) =
        fun b ↦ TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (Subtype.val : planeHalfPiece b → ℝ × ℝ) α_global.1 :=
      funext fun b ↦ SmoothForm.coe_mpullback (Subtype.val : planeHalfPiece b → ℝ × ℝ)
        (planeHalfPiece_isLocalDiffeomorph ∞ b).contMDiff α_global
    rw [hfun]
    exact RoughForm.isCompatible_mpullback (I := 𝓘(ℝ, ℝ × ℝ))
      (φ := fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) α_global.1
  have hglue : SmoothForm.glue (planeHalfPiece_isLocalDiffeomorph ∞) planeHalfPiece_cover
      α_piece hcompat = α_global :=
    ((SmoothForm.forall_mpullback_eq_iff (planeHalfPiece_isLocalDiffeomorph ∞)
      planeHalfPiece_cover α_piece hcompat).1 fun _ ↦ rfl).symm
  have hd_global : mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 α_global =
      (stdSymplecticForm (V := ℝ)).constSmooth := by
    apply Subtype.ext
    rw [map_sub, map_smul, map_smul, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul,
      mextDerivₗ_apply, mextDerivₗ_apply, mextDeriv_planeSDr_eq_std, mextDeriv_planeRDs_eq_neg_std]
    funext p; ext v
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
    ring
  refine ⟨α_global, α_piece, hcompat, fun p v ↦ ?_, hglue, ?_, fun b ↦ ?_⟩
  · simp only [α_global, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, planeSDr_apply,
      planeRDs_apply, Matrix.cons_val_zero, smul_eq_mul]
    ring
  · rw [hglue, hd_global]
    exact (stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth
  · refine ⟨Subtype.val_injective, fun y ↦ ?_, fun _ ↦ 0, contMDiff_const,
      HasCompactSupport.zero, ?_⟩
    · exact ((planeHalfPiece_isLocalDiffeomorph ∞ b y).mfderivToContinuousLinearEquiv
        (by simp)).injective
    · rw [PaperLib.Symplectic.isExactSymplecticMapWith_iff]
      have hneg0 : -(fun _ : planeHalfPiece b ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
      rw [hneg0]
      refine ⟨(planeHalfPiece_isLocalDiffeomorph ∞ b).contMDiff, contMDiff_const, ?_⟩
      have hpull_neg : mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : planeHalfPiece b → ℝ × ℝ)
          (-α_global).1 = (-α_piece b).1 := by
        rw [← SmoothForm.coe_mpullback (hf := (planeHalfPiece_isLocalDiffeomorph ∞ b).contMDiff),
          map_neg]
      rw [hpull_neg, sub_self]
      funext y; ext v
      simp only [mextDeriv_ofFunction, mvfderiv_const, Pi.zero_apply,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousAlternatingMap.coe_zero,
        zero_apply]

/-- **Relative core theorem for stopped Liouville flows**:
1. For any stop $S \subseteq X$,
   $\mathrm{Skel}(\Phi, S) = \mathrm{Skel}(\Phi) \cup \bigcup_{t \ge 0} \Phi_t^{-1}(S)$.
2. Whenever the stop cone $C \subseteq X$ is backward-invariant under positive Liouville flow
   ($\forall t \ge 0,\; \Phi_t^{-1}(C) \subseteq C$, as holds for every Liouville cone
   $\mathbb{R} \cdot \mathfrak{f}$ when $0 \in \mathbb{R}$), $\mathrm{Skel}(\Phi, C) =
   \mathrm{Skel}(\Phi) \cup C$. -/
public theorem pairToSector_relativeCore {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X)
    (hΦ₀ : ∀ x, Φ 0 x = x) (S C : Set X)
    (hC_inv : ∀ t : ℝ, 0 ≤ t → Φ t ⁻¹' C ⊆ C) :
    relativeSkeleton Φ S = sectorSkeleton Φ ∪ ⋃ t : {t : ℝ // 0 ≤ t}, Φ t.1 ⁻¹' S ∧
      relativeSkeleton Φ C = sectorSkeleton Φ ∪ C := by
  refine ⟨?_, ?_⟩
  · ext x
    simp [relativeSkeleton, sectorSkeleton]
  · ext x
    simp only [mem_relativeSkeleton_iff, mem_union, mem_sectorSkeleton_iff]
    refine or_congr_right ⟨?_, fun hxC ↦ ⟨0, le_rfl, (hΦ₀ x).symm ▸ hxC⟩⟩
    rintro ⟨t, ht, hmem⟩
    exact hC_inv t ht hmem

end ProductsAndGluing

end PaperLib.LiouvilleSector
