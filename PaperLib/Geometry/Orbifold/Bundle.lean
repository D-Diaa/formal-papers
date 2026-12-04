module

public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.AmenableCategory
public import PaperLib.Geometry.Orbifold.Chart
public import PaperLib.Geometry.Orbifold.Examples
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real

import PaperLib.AlgebraicTopology.SimplicialComplex.EuclideanRealization
import PaperLib.Geometry.Orbifold.Triangulation.OrbifoldInduction
import PaperLib.GroupTheory.Amenable.Elementary
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.Topology.Covering.BalancedProduct.Basic
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Effective Orbifolds, Orbifold Bundles, Triangulation, and Amenable Category

This module develops smooth effective Satake orbifold structures, orbifold bundles with locally
trivialized finite-group quotient charts, the Lebesgue-number mesh-shrinking theorem for iterated
barycentric subdivisions, the Moerdijk–Pronk triangulation theorem for compact effective orbifolds,
and its consequences for the amenable Lusternik–Schnirelmann category.

## Main declarations

* `PaperLib.Geometry.SmoothOrbifoldChartEmbedding`: smooth (`C^∞`) equivariant orbifold chart
  embedding and immersion (with injective `mfderiv` everywhere and injective isotropy
  equivariance), with `ofAnalytic` lifting `OrbifoldChartEmbedding`, plus equal-dimension
  `isLocalDiffeomorph`, `isOpenEmbedding`, and `isOpen_range`.
* `PaperLib.Geometry.EffectiveOrbifoldStructure`: smooth effective `dim`-dimensional orbifold
  atlas with faithful orthogonal isotropy actions and smooth chart-embedding compatibility,
  together with canonical manifold constructors `ofEuclidean`, `ofSmoothManifold`, and the
  compact mirror interval orbifold `unitInterval`.
* `PaperLib.Geometry.OrbifoldBundleChart`, `PaperLib.Geometry.OrbifoldBundle`: orbifold bundles
  `f : C(M, B)` with general fiber `F` locally trivialized as `(F × X_U) / G_U`, together with
  `trivialProd` and `ofSmoothManifold`.
* `PaperLib.Geometry.OrbifoldBundle.isAmenableSubset_preimage_targetSet`: theorem (under standard
  Lean axioms) showing that preimages of orbifold bundle chart neighborhoods are `π₁`-amenable
  when `π₁(F)` admits Følner sets.
* `PaperLib.Geometry.barycentric_mesh_shrink_star_subset`: Lebesgue-number subdivision theorem
  (under standard Lean axioms) shrinking open vertex star pullbacks into any open cover of a
  triangulated compact space.
* `PaperLib.Geometry.exists_triangulation_of_compact_effectiveOrbifold`: Moerdijk–Pronk
  triangulation theorem (proved under standard Lean axioms) for compact Hausdorff effective
  orbifolds.
* `PaperLib.Geometry.OrbifoldBundle.amenableCategory_le_dim_add_one` and
  `PaperLib.Geometry.amenableCategory_le_finrank_add_one`: upper bounds
  `cat_Am(M) ≤ dim + 1` for orbifold bundles with amenable-`π₁` fiber and compact smooth
  manifolds (under standard Lean axioms).
* `PaperLib.Geometry.amenableCategory_circle_le_two`,
  `PaperLib.Geometry.barycentric_mesh_shrink_star_subset_simplex`,
  `PaperLib.Geometry.exists_triangulation_unitInterval_effectiveOrbifold`,
  `PaperLib.Geometry.not_exists_smoothOrbifoldChartEmbedding_cubic`, and
  `PaperLib.Geometry.not_exists_finite_triangulation_euclideanSpace`: concrete witnesses and
  sharpness theorems under standard Lean axioms.

## Implementation notes

Corresponds 1-to-1:
* `\label{ob-def-effective-orbifold}`: `PaperLib.Geometry.SmoothOrbifoldChartEmbedding`,
  `PaperLib.Geometry.SmoothOrbifoldChartEmbedding.isLocalDiffeomorph`,
  `PaperLib.Geometry.SmoothOrbifoldChartEmbedding.isOpenEmbedding`,
  `PaperLib.Geometry.SmoothOrbifoldChartEmbedding.isOpen_range`,
  `PaperLib.Geometry.EffectiveOrbifoldStructure`,
  `PaperLib.Geometry.EffectiveOrbifoldStructure.ofEuclidean`,
  `PaperLib.Geometry.EffectiveOrbifoldStructure.ofSmoothManifold`.
* `\label{ob-def-orbifold-bundle}`: `PaperLib.Geometry.OrbifoldBundleChart`,
  `PaperLib.Geometry.OrbifoldBundle`, `PaperLib.Geometry.OrbifoldBundle.trivialProd`,
  `PaperLib.Geometry.OrbifoldBundle.ofSmoothManifold`.
* `\label{ob-prop-bundle-chart-amenable}`:
  `PaperLib.Geometry.OrbifoldBundle.isAmenableSubset_preimage_targetSet`.
* `\label{ob-thm-barycentric-lebesgue}`:
  `PaperLib.Geometry.barycentric_mesh_shrink_star_subset`.
* `\label{ob-thm-mp99-triangulation}`:
  `PaperLib.Geometry.exists_triangulation_of_compact_effectiveOrbifold`,
  `PaperLib.Geometry.OrbifoldBundle.amenableCategory_le_dim_add_one`,
  `PaperLib.Geometry.amenableCategory_le_finrank_add_one`.
* `\label{ob-prop-witnesses}`: `PaperLib.Geometry.amenableCategory_circle_le_two`,
  `PaperLib.Geometry.barycentric_mesh_shrink_star_subset_simplex`,
  `PaperLib.Geometry.EffectiveOrbifoldStructure.unitInterval`,
  `PaperLib.Geometry.exists_triangulation_unitInterval_effectiveOrbifold`,
  `PaperLib.Geometry.not_exists_smoothOrbifoldChartEmbedding_cubic`,
  `PaperLib.Geometry.not_exists_finite_triangulation_euclideanSpace`.

## References

* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, doi:10.1016/s0019-3577(99)80021-4.
* I. Satake, *On a generalization of the notion of manifold*, Proc. Nat. Acad. Sci. U.S.A. **42**
  (1956), 359–363.
* J. A. Hillman, *Four-Manifolds, Geometries and Knots*, Geom. Topol. Monogr. **5**, Geometry &
  Topology Publications, Coventry, 2002, §7.4.
-/

public section

open Filter Function Set Topology
open PaperLib.Geometry TopologicalSpace PaperLib.TopologicalSpace
open scoped ContDiff Manifold

namespace PaperLib

namespace Geometry

universe u v w v₁ v₂ v₃ uF uM

/-! ### 1. Smooth Orbifold Chart Embeddings and Effective Orbifold Structures -/

section SmoothEmbedding

variable {X : Type u} [TopologicalSpace X] {dim₁ dim₂ dim₃ : ℕ}

/-- A smooth (`C^∞`) equivariant orbifold chart embedding and immersion `f : X_U → X_{U'}`
from `C₁` into `C₂` on `X`, satisfying `Γ_{U'} ∘ f = Γ_U`, injective differential `mfderiv`,
and equivariance under an injective isotropy homomorphism `G_U →* G_{U'}`. -/
structure SmoothOrbifoldChartEmbedding (C₁ : OrbifoldChart.{u, v₁} X dim₁)
    (C₂ : OrbifoldChart.{u, v₂} X dim₂) where
  /-- Underlying map `X_U → X_{U'}`. -/
  toFun : C₁.chartSet → C₂.chartSet
  /-- Smoothness (`C^∞`) between the open Euclidean chart domains. -/
  contMDiff :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂)) ∞
      (fun (x : C₁.chartOpens) ↦ (⟨(toFun x).1, (toFun x).2⟩ : C₂.chartOpens))
  /-- Nondegenerate differential (smooth immersion): `mfderiv` is injective at every point of
  `C₁.chartOpens`. -/
  mfderiv_injective : ∀ x : C₁.chartOpens,
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂))
      (fun (y : C₁.chartOpens) ↦ (⟨(toFun y).1, (toFun y).2⟩ : C₂.chartOpens)) x)
  /-- Topological embedding condition (`IsInducing` and `Injective`). -/
  isEmbedding : IsEmbedding toFun
  /-- Compatibility with the chart projections: `Γ_{U'}(f(x)) = Γ_U(x)`. -/
  proj_apply : ∀ x : C₁.chartSet, C₂.proj (toFun x) = C₁.proj x
  /-- Group-equivariance: existence of an injective isotropy homomorphism `φ : G₁ →* G₂`
  intertwining the chart actions `f(g • x) = φ(g) • f(x)`. -/
  equivariant : ∃ φ : C₁.IsotropyGroup →* C₂.IsotropyGroup,
    Function.Injective φ ∧ ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet),
      toFun (g • x) = φ g • toFun x

namespace SmoothOrbifoldChartEmbedding

variable {C₁ : OrbifoldChart.{u, v₁} X dim₁} {C₂ : OrbifoldChart.{u, v₂} X dim₂}

/-- `FunLike` coercion for `SmoothOrbifoldChartEmbedding`. -/
instance instFunLike :
    FunLike (SmoothOrbifoldChartEmbedding C₁ C₂) C₁.chartSet C₂.chartSet where
  coe := SmoothOrbifoldChartEmbedding.toFun
  coe_injective | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl => rfl

/-- Two smooth orbifold chart embeddings are equal when their underlying functions agree. -/
@[ext]
theorem ext {f g : SmoothOrbifoldChartEmbedding C₁ C₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The underlying continuous map of a smooth orbifold chart embedding. -/
@[expose] def toContinuousMap (f : SmoothOrbifoldChartEmbedding C₁ C₂) :
    C(C₁.chartSet, C₂.chartSet) where
  toFun := f
  continuous_toFun := f.isEmbedding.continuous

/-- Evaluating `f.toContinuousMap` at `x` yields `f x`. -/
@[simp, grind =]
theorem toContinuousMap_apply (f : SmoothOrbifoldChartEmbedding C₁ C₂) (x : C₁.chartSet) :
    f.toContinuousMap x = f x :=
  rfl

/-- Lift an analytic (`⊤`) `OrbifoldChartEmbedding` to a smooth (`∞`)
`SmoothOrbifoldChartEmbedding`. -/
@[expose] def ofAnalytic {C₁' : OrbifoldChart.{u, v} X dim₁}
    {C₂' : OrbifoldChart.{u, v} X dim₂} (f : OrbifoldChartEmbedding C₁' C₂') :
    SmoothOrbifoldChartEmbedding C₁' C₂' where
  toFun := f.toFun
  contMDiff := f.contMDiff.of_le le_top
  mfderiv_injective := f.mfderiv_injective
  isEmbedding := f.isEmbedding
  proj_apply := f.proj_apply
  equivariant := let ⟨φ, hφinj, hφ, _⟩ := f.equivariant; ⟨φ, hφinj, hφ⟩

/-- Evaluating `(ofAnalytic f)` at `x` yields `f x`. -/
@[simp, grind =]
theorem ofAnalytic_apply {C₁' : OrbifoldChart.{u, v} X dim₁}
    {C₂' : OrbifoldChart.{u, v} X dim₂} (f : OrbifoldChartEmbedding C₁' C₂')
    (x : C₁'.chartSet) :
    ofAnalytic f x = f x :=
  rfl

/-- The identity smooth orbifold chart embedding on `C₁`. -/
@[expose] def id (C₁ : OrbifoldChart.{u, v₁} X dim₁) : SmoothOrbifoldChartEmbedding C₁ C₁ where
  toFun x := x
  contMDiff := contMDiff_id
  mfderiv_injective x := by
    change Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) (_root_.id : C₁.chartOpens → C₁.chartOpens) x)
    rw [mfderiv_id]
    exact fun _ _ h ↦ h
  isEmbedding := IsEmbedding.id
  proj_apply _ := rfl
  equivariant := ⟨MonoidHom.id _, Function.injective_id, fun _ _ ↦ rfl⟩

/-- Evaluating `SmoothOrbifoldChartEmbedding.id` at `x` yields `x`. -/
@[simp, grind =]
theorem id_apply (C₁ : OrbifoldChart.{u, v₁} X dim₁) (x : C₁.chartSet) :
    SmoothOrbifoldChartEmbedding.id C₁ x = x :=
  rfl

/-- Composition of two smooth orbifold chart embeddings. -/
@[expose] def comp {C₃ : OrbifoldChart.{u, v₃} X dim₃}
    (g : SmoothOrbifoldChartEmbedding C₂ C₃) (f : SmoothOrbifoldChartEmbedding C₁ C₂) :
    SmoothOrbifoldChartEmbedding C₁ C₃ where
  toFun := g ∘ f
  contMDiff := g.contMDiff.comp f.contMDiff
  mfderiv_injective x := by
    let f_op : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f y).1, (f y).2⟩
    let g_op : C₂.chartOpens → C₃.chartOpens := fun z ↦ ⟨(g z).1, (g z).2⟩
    have hf_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂)) f_op x :=
      (f.contMDiff x).mdifferentiableAt (by simp)
    have hg_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim₃)) g_op (f_op x) :=
      (g.contMDiff (f_op x)).mdifferentiableAt (by simp)
    change Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₃))
        (g_op ∘ f_op) x)
    rw [mfderiv_comp x hg_diff hf_diff]
    exact (g.mfderiv_injective (f_op x)).comp (f.mfderiv_injective x)
  isEmbedding := g.isEmbedding.comp f.isEmbedding
  proj_apply x := (g.proj_apply (f x)).trans (f.proj_apply x)
  equivariant := by
    obtain ⟨φ₁, hφ₁inj, hφ₁⟩ := f.equivariant
    obtain ⟨φ₂, hφ₂inj, hφ₂⟩ := g.equivariant
    refine ⟨φ₂.comp φ₁, hφ₂inj.comp hφ₁inj, fun h x ↦ ?_⟩
    change g.toFun (f.toFun (h • x)) = φ₂ (φ₁ h) • g.toFun (f.toFun x)
    rw [hφ₁, hφ₂]

/-- Evaluating `(g.comp f)` at `x` yields `g (f x)`. -/
@[simp, grind =]
theorem comp_apply {C₃ : OrbifoldChart.{u, v₃} X dim₃}
    (g : SmoothOrbifoldChartEmbedding C₂ C₃) (f : SmoothOrbifoldChartEmbedding C₁ C₂)
    (x : C₁.chartSet) :
    (g.comp f) x = g (f x) :=
  rfl

/-- An equal-dimension smooth orbifold chart embedding is a `C^∞` local diffeomorphism between
the open Euclidean chart domains. -/
theorem isLocalDiffeomorph {C₁' : OrbifoldChart.{u, v₁} X dim₁}
    {C₂' : OrbifoldChart.{u, v₂} X dim₁} (f : SmoothOrbifoldChartEmbedding C₁' C₂') :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) ∞
      (fun (x : C₁'.chartOpens) ↦ (⟨(f x).1, (f x).2⟩ : C₂'.chartOpens)) := by
  rw [isLocalDiffeomorph_iff]
  intro x
  have hIx : ModelWithCorners.IsInteriorPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) x := by
    rw [ModelWithCorners.isInteriorPoint_iff]
    simp [(chartAt _ x).open_target.interior_eq]
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv f.contMDiff.contMDiffOn
    isOpen_univ (Set.mem_univ x) hIx (by simp) (f.mfderiv_injective x) rfl

/-- An equal-dimension smooth orbifold chart embedding is an open embedding
`C₁.chartSet → C₂.chartSet`. -/
theorem isOpenEmbedding {C₁' : OrbifoldChart.{u, v₁} X dim₁}
    {C₂' : OrbifoldChart.{u, v₂} X dim₁} (f : SmoothOrbifoldChartEmbedding C₁' C₂') :
    IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap f.isEmbedding.continuous f.isEmbedding.injective
    f.isLocalDiffeomorph.isOpenMap

/-- The range of an equal-dimension smooth orbifold chart embedding is open in `C₂.chartSet`. -/
theorem isOpen_range {C₁' : OrbifoldChart.{u, v₁} X dim₁}
    {C₂' : OrbifoldChart.{u, v₂} X dim₁} (f : SmoothOrbifoldChartEmbedding C₁' C₂') :
    IsOpen (Set.range f) :=
  f.isOpenEmbedding.isOpen_range

end SmoothOrbifoldChartEmbedding

end SmoothEmbedding

/-- A smooth `dim`-dimensional effective Satake orbifold structure on a topological space `B`:
an open cover by `dim`-dimensional orbifold charts whose finite isotropy groups act faithfully by
linear isometries of `ℝ^dim` and satisfy smooth (`C^∞`) equivariant overlap compatibility. -/
structure EffectiveOrbifoldStructure.{u', v', w'} (B : Type u') [TopologicalSpace B] (dim : ℕ) where
  /-- Index type for the orbifold atlas. -/
  Index : Type w'
  /-- Indexed family of `dim`-dimensional orbifold charts on `B`. -/
  charts : Index → OrbifoldChart.{u', v'} B dim
  /-- The chart target neighborhoods cover `B`. -/
  cover : ⋃ i, (charts i).targetSet = Set.univ
  /-- Effectiveness: each isotropy group acts faithfully on its chart domain. -/
  faithfulSMul : ∀ i, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet
  /-- Linear orthogonal representation of each isotropy group on `ℝ^dim`. -/
  linearAction : ∀ i,
    (charts i).IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim))
  /-- Compatibility of the chart action with `linearAction`. -/
  linearAction_apply : ∀ i (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
    (g • x).1 = linearAction i g x.1
  /-- Smooth atlas compatibility: on every overlap point `b ∈ U_i ∩ U_j`, there exists a chart `k`
  covering `b` that smoothly embeds into both `charts i` and `charts j`. -/
  compat : ∀ (i j : Index) {b : B},
    b ∈ (charts i).targetSet → b ∈ (charts j).targetSet →
    ∃ k : Index, b ∈ (charts k).targetSet ∧
      Nonempty (SmoothOrbifoldChartEmbedding (charts k) (charts i)) ∧
      Nonempty (SmoothOrbifoldChartEmbedding (charts k) (charts j))

private def subsingletonOrbitLift {G α : Type*} [Group G] [MulAction G α]
    [Subsingleton G] : Quotient (MulAction.orbitRel G α) → α :=
  Quotient.lift (fun a : α ↦ a) fun _ _ ⟨g, hg⟩ ↦ by
    change g • _ = _ at hg
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact hg.symm

private lemma mk_subsingletonOrbitLift {G α : Type*} [Group G] [MulAction G α]
    [Subsingleton G] (q : Quotient (MulAction.orbitRel G α)) :
    Quotient.mk'' (subsingletonOrbitLift q) = q :=
  Quotient.inductionOn' q fun _ ↦ rfl

private lemma continuous_subsingletonOrbitLift {G α : Type*} [TopologicalSpace α]
    [Group G] [MulAction G α] [Subsingleton G] :
    Continuous (subsingletonOrbitLift (G := G) (α := α)) :=
  continuous_id.quotient_lift _

private def subsingletonQuotientHomeomorph {G α : Type*} [TopologicalSpace α] [Group G]
    [MulAction G α] [Subsingleton G] : Quotient (MulAction.orbitRel G α) ≃ₜ α where
  toFun := subsingletonOrbitLift
  invFun := Quotient.mk''
  left_inv := mk_subsingletonOrbitLift
  right_inv _ := rfl
  continuous_toFun := continuous_subsingletonOrbitLift
  continuous_invFun := continuous_quotient_mk'

namespace EffectiveOrbifoldStructure

/-- Constructor for `EffectiveOrbifoldStructure` from analytic `OrbifoldChartEmbedding`
compatibilities. -/
def ofOrbifoldChartEmbeddings {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (Index : Type w) (charts : Index → OrbifoldChart.{u, v} B dim)
    (cover : ⋃ i, (charts i).targetSet = Set.univ)
    (faithfulSMul : ∀ i, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i,
      (charts i).IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ i (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1)
    (compat : ∀ (i j : Index) {b : B},
      b ∈ (charts i).targetSet → b ∈ (charts j).targetSet →
      ∃ k : Index, b ∈ (charts k).targetSet ∧
        Nonempty (OrbifoldChartEmbedding (charts k) (charts i)) ∧
        Nonempty (OrbifoldChartEmbedding (charts k) (charts j))) :
    EffectiveOrbifoldStructure.{u, v, w} B dim where
  Index := Index
  charts := charts
  cover := cover
  faithfulSMul := faithfulSMul
  linearAction := linearAction
  linearAction_apply := linearAction_apply
  compat := fun i j {_b} hi hj ↦
    let ⟨k, hk, ⟨e₁⟩, ⟨e₂⟩⟩ := compat i j hi hj
    ⟨k, hk, ⟨SmoothOrbifoldChartEmbedding.ofAnalytic e₁⟩,
      ⟨SmoothOrbifoldChartEmbedding.ofAnalytic e₂⟩⟩

private noncomputable def smoothBallHomeo {M : Type u} [TopologicalSpace M] {dim : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M] (x : M) (r : ℝ)
    (hball : Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x x) r ⊆
      (chartAt (EuclideanSpace ℝ (Fin dim)) x).target) :
    Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x x) r ≃ₜ
      ((chartAt (EuclideanSpace ℝ (Fin dim)) x).source ∩
        (chartAt (EuclideanSpace ℝ (Fin dim)) x) ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x x) r : Set M) where
  toFun z :=
    ⟨(chartAt (EuclideanSpace ℝ (Fin dim)) x).symm z.1,
      (chartAt (EuclideanSpace ℝ (Fin dim)) x).map_target (hball z.2), by
      simp only [Set.mem_preimage,
        (chartAt (EuclideanSpace ℝ (Fin dim)) x).right_inv (hball z.2)]
      exact z.2⟩
  invFun y := ⟨chartAt (EuclideanSpace ℝ (Fin dim)) x y.1, y.2.2⟩
  left_inv z := Subtype.ext ((chartAt (EuclideanSpace ℝ (Fin dim)) x).right_inv (hball z.2))
  right_inv y := Subtype.ext ((chartAt (EuclideanSpace ℝ (Fin dim)) x).left_inv y.2.1)
  continuous_toFun :=
    ((chartAt (EuclideanSpace ℝ (Fin dim)) x).continuousOn_symm.comp_continuous
      continuous_subtype_val fun z ↦ hball z.2).subtype_mk _
  continuous_invFun :=
    ((chartAt (EuclideanSpace ℝ (Fin dim)) x).continuousOn.comp_continuous
      continuous_subtype_val fun y ↦ y.2.1).subtype_mk _

private noncomputable def smoothBallChart {M : Type u} [TopologicalSpace M] {dim : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M] (x : M) (r : ℝ)
    (hball : Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x x) r ⊆
      (chartAt (EuclideanSpace ℝ (Fin dim)) x).target) :
    OrbifoldChart.{u, 0} M dim where
  chartSet := Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x x) r
  isOpen_chartSet := Metric.isOpen_ball
  IsotropyGroup := PUnit
  groupInst := inferInstance
  finiteGroup := inferInstance
  mulAction :=
    { smul _ z := z
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  faithfulSMul := ⟨fun {a b} _ ↦ Subsingleton.elim (α := PUnit) a b⟩
  contMDiff_smul := fun _ ↦ contMDiff_id
  targetSet := (chartAt (EuclideanSpace ℝ (Fin dim)) x).source ∩
    (chartAt (EuclideanSpace ℝ (Fin dim)) x) ⁻¹'
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x x) r
  isOpen_targetSet := (chartAt (EuclideanSpace ℝ (Fin dim)) x).continuousOn.isOpen_inter_preimage
    (chartAt (EuclideanSpace ℝ (Fin dim)) x).open_source Metric.isOpen_ball
  quotientHomeomorph :=
    (subsingletonQuotientHomeomorph (G := PUnit)).trans (smoothBallHomeo x r hball)

private lemma smoothBall_coord_contMDiffAt {M : Type u} [TopologicalSpace M] {dim : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M]
    {x₁ x₂ : M} {z : EuclideanSpace ℝ (Fin dim)}
    (hz₁ : z ∈ (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).target)
    (hz₂ : (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm z ∈
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₂).source) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₂ ∘
        (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm) z := by
  have hopen : IsOpen ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm ≫
      extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂).source := by
    rw [ext_coord_change_source, modelWithCornersSelf_coe, Set.image_id]
    exact (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).continuousOn_symm.isOpen_inter_preimage
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).open_target
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₂).open_source
  have hsrc : z ∈ ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm ≫
      extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂).source := by
    rw [ext_coord_change_source, modelWithCornersSelf_coe, Set.image_id]
    exact ⟨hz₁, hz₂⟩
  have hcoord :
      ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂ ∘
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm)
        ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm ≫
          extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂).source :=
    contDiffOn_ext_coord_change x₂ x₁
  have hcont_on : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₂ ∘ (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm)
      ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm ≫
        extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂).source := by
    simpa [extChartAt, OpenPartialHomeomorph.extend_coe] using hcoord.contMDiffOn
  exact (hcont_on z hsrc).contMDiffAt (hopen.mem_nhds hsrc)

private lemma smoothBall_coord_fderiv_inj {M : Type u} [TopologicalSpace M] {dim : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M]
    {x₁ x₂ : M} {z : EuclideanSpace ℝ (Fin dim)}
    (hz₁ : z ∈ (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).target)
    (hz₂ : (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm z ∈
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₂).source) :
    Function.Injective (fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin dim)) x₂ ∘
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm) z) := by
  let e₁ := chartAt (EuclideanSpace ℝ (Fin dim)) x₁
  let e₂ := chartAt (EuclideanSpace ℝ (Fin dim)) x₂
  let f₀ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := e₂ ∘ e₁.symm
  let g₀ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := e₁ ∘ e₂.symm
  have hf₀_open : IsOpen ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm ≫
      extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂).source := by
    rw [ext_coord_change_source, modelWithCornersSelf_coe, Set.image_id]
    exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hf₀_src : z ∈ ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₁).symm ≫
      extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x₂).source := by
    rw [ext_coord_change_source, modelWithCornersSelf_coe, Set.image_id]
    exact ⟨hz₁, hz₂⟩
  have hf₀_cont := smoothBall_coord_contMDiffAt hz₁ hz₂
  have hg₀_cont : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ g₀ (f₀ z) := by
    refine smoothBall_coord_contMDiffAt (e₂.map_source hz₂) ?_
    change e₂.symm (e₂ (e₁.symm z)) ∈ e₁.source
    rw [e₂.left_inv hz₂]
    exact e₁.map_target hz₁
  have hinv_nhds : (g₀ ∘ f₀) =ᶠ[𝓝 z] _root_.id := by
    refine Filter.eventuallyEq_of_mem (hf₀_open.mem_nhds hf₀_src) fun w hw ↦ ?_
    rw [ext_coord_change_source, modelWithCornersSelf_coe, Set.image_id] at hw
    change w ∈ e₁.target ∧ e₁.symm w ∈ e₂.source at hw
    change e₁ (e₂.symm (e₂ (e₁.symm w))) = w
    rw [e₂.left_inv hw.2, e₁.right_inv hw.1]
  have hid : fderiv ℝ (g₀ ∘ f₀) z = ContinuousLinearMap.id ℝ _ := by
    rw [hinv_nhds.fderiv_eq, fderiv_id]
  rw [fderiv_comp z (hg₀_cont.mdifferentiableAt (by simp)).differentiableAt
    (hf₀_cont.mdifferentiableAt (by simp)).differentiableAt] at hid
  intro v w hvw
  have hvw' := congrArg (fderiv ℝ g₀ (f₀ z)) hvw
  change ((fderiv ℝ g₀ (f₀ z)).comp (fderiv ℝ f₀ z)) v =
    ((fderiv ℝ g₀ (f₀ z)).comp (fderiv ℝ f₀ z)) w at hvw'
  rw [hid] at hvw'
  exact hvw'

private noncomputable def smoothBallChartEmbedding {M : Type u} [TopologicalSpace M] {dim : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M]
    {x₁ x₂ : M} {r₁ r₂ : ℝ}
    (hb₁ : Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x₁ x₁) r₁ ⊆
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).target)
    (hb₂ : Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) x₂ x₂) r₂ ⊆
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₂).target)
    (hsub : (smoothBallChart x₁ r₁ hb₁).targetSet ⊆ (smoothBallChart x₂ r₂ hb₂).targetSet) :
    SmoothOrbifoldChartEmbedding (smoothBallChart x₁ r₁ hb₁) (smoothBallChart x₂ r₂ hb₂) where
  toFun z :=
    let y : (smoothBallChart x₁ r₁ hb₁).targetSet :=
      ⟨(smoothBallHomeo x₁ r₁ hb₁ z).1, (smoothBallHomeo x₁ r₁ hb₁ z).2⟩
    (smoothBallHomeo x₂ r₂ hb₂).symm ⟨y.1, hsub y.2⟩
  contMDiff := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff
      (smoothBallChart x₂ r₂ hb₂).chartOpens _).mp fun z ↦ ?_
    exact (smoothBall_coord_contMDiffAt (hb₁ z.2)
      (hsub (smoothBallHomeo x₁ r₁ hb₁ z).2).1).comp z (contMDiff_subtype_val z)
  mfderiv_injective z₀ := by
    let e₁ := chartAt (EuclideanSpace ℝ (Fin dim)) x₁
    let e₂ := chartAt (EuclideanSpace ℝ (Fin dim)) x₂
    let C₁ := smoothBallChart x₁ r₁ hb₁
    let C₂ := smoothBallChart x₂ r₂ hb₂
    let f_op : C₁.chartOpens → C₂.chartOpens := fun z ↦
      ⟨e₂ (e₁.symm z.1), (hsub (smoothBallHomeo x₁ r₁ hb₁ ⟨z.1, z.2⟩).2).2⟩
    let f₀ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := e₂ ∘ e₁.symm
    have hy₀ : e₁.symm z₀.1 ∈ C₁.targetSet := (smoothBallHomeo x₁ r₁ hb₁ ⟨z₀.1, z₀.2⟩).2
    have hf₀_inj := smoothBall_coord_fderiv_inj (hb₁ z₀.2) (hsub hy₀).1
    intro v w hvw
    have hvw1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (Subtype.val ∘ f_op) z₀) v =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (Subtype.val ∘ f_op) z₀) w := by
      rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
        TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
      exact hvw
    have hvw2 : fderiv ℝ f₀ z₀.1 v = fderiv ℝ f₀ z₀.1 w := by
      change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
            𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (f₀ ∘ Subtype.val) z₀) v =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
            𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (f₀ ∘ Subtype.val) z₀) w at hvw1
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
        TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv] at hvw1
      exact hvw1
    exact hf₀_inj hvw2
  isEmbedding :=
    ((smoothBallHomeo x₂ r₂ hb₂).symm.isEmbedding.comp (IsEmbedding.inclusion hsub)).comp
      (smoothBallHomeo x₁ r₁ hb₁).isEmbedding
  proj_apply z := by
    change (chartAt (EuclideanSpace ℝ (Fin dim)) x₂).symm
        (chartAt (EuclideanSpace ℝ (Fin dim)) x₂
          ((chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm z.1)) =
      (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm z.1
    have hy : (chartAt (EuclideanSpace ℝ (Fin dim)) x₁).symm z.1 ∈
        (smoothBallChart x₁ r₁ hb₁).targetSet :=
      (smoothBallHomeo x₁ r₁ hb₁ z).2
    exact (chartAt (EuclideanSpace ℝ (Fin dim)) x₂).left_inv (hsub hy).1
  equivariant := ⟨1, fun {a b} _ ↦ Subsingleton.elim (α := PUnit) a b,
    fun g _ ↦ by cases g; rfl⟩

/-- Any smooth (`C^∞`) `dim`-manifold `M` (without boundary) carries a canonical
`EffectiveOrbifoldStructure M dim` with trivial isotropy `PUnit` and open-ball chart domains
(hence simply connected). -/
noncomputable def ofSmoothManifold (M : Type u) [TopologicalSpace M] (dim : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M] :
    EffectiveOrbifoldStructure.{u, 0, u} M dim where
  Index := { p : M × ℝ // 0 < p.2 ∧
    Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) p.1 p.1) p.2 ⊆
      (chartAt (EuclideanSpace ℝ (Fin dim)) p.1).target }
  charts i := smoothBallChart i.1.1 i.1.2 i.2.2
  cover := Set.eq_univ_of_forall fun b ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (chartAt (EuclideanSpace ℝ (Fin dim)) b).open_target
      (chartAt (EuclideanSpace ℝ (Fin dim)) b b) (mem_chart_target _ b)
    exact Set.mem_iUnion.mpr ⟨⟨(b, r), hr, hball⟩, mem_chart_source _ b, Metric.mem_ball_self hr⟩
  faithfulSMul _ := ⟨fun {a b} _ ↦ Subsingleton.elim (α := PUnit) a b⟩
  linearAction _ := 1
  linearAction_apply _ _ _ := rfl
  compat i j b hi hj := by
    let e := chartAt (EuclideanSpace ℝ (Fin dim)) b
    let W := e.target ∩ e.symm ⁻¹'
      ((smoothBallChart i.1.1 i.1.2 i.2.2).targetSet ∩
        (smoothBallChart j.1.1 j.1.2 j.2.2).targetSet)
    have hW : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target
      ((smoothBallChart i.1.1 i.1.2 i.2.2).isOpen_targetSet.inter
        (smoothBallChart j.1.1 j.1.2 j.2.2).isOpen_targetSet)
    have hebW : e b ∈ W := ⟨mem_chart_target _ b, by
      simpa [e.left_inv (mem_chart_source _ b)] using ⟨hi, hj⟩⟩
    obtain ⟨r, hr, hballW⟩ := Metric.isOpen_iff.mp hW (e b) hebW
    have hball : Metric.ball (e b) r ⊆ e.target := hballW.trans Set.inter_subset_left
    have hsub_k : (smoothBallChart b r hball).targetSet ⊆
        (smoothBallChart i.1.1 i.1.2 i.2.2).targetSet ∩
          (smoothBallChart j.1.1 j.1.2 j.2.2).targetSet := fun y hy ↦ by
      have hey : e y ∈ Metric.ball (e b) r := hy.2
      have heymem := (hballW hey).2
      rw [Set.mem_preimage, e.left_inv hy.1] at heymem
      exact heymem
    exact ⟨⟨(b, r), hr, hball⟩, ⟨mem_chart_source _ b, Metric.mem_ball_self hr⟩,
      ⟨smoothBallChartEmbedding hball i.2.2 (hsub_k.trans Set.inter_subset_left)⟩,
      ⟨smoothBallChartEmbedding hball j.2.2 (hsub_k.trans Set.inter_subset_right)⟩⟩

/-- Every chart domain of `EffectiveOrbifoldStructure.ofSmoothManifold` is simply connected
(as a nonempty open Euclidean ball). -/
theorem ofSmoothManifold_simplyConnected (M : Type u) [TopologicalSpace M] (dim : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M]
    (i : (ofSmoothManifold M dim).Index) :
    SimplyConnectedSpace ((ofSmoothManifold M dim).charts i).chartSet := by
  change SimplyConnectedSpace (Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) i.1.1 i.1.1) i.1.2)
  have hne : (Metric.ball (chartAt (EuclideanSpace ℝ (Fin dim)) i.1.1 i.1.1) i.1.2).Nonempty :=
    ⟨chartAt (EuclideanSpace ℝ (Fin dim)) i.1.1 i.1.1, Metric.mem_ball_self i.2.1⟩
  exact ((convex_ball _ _).isSimplyConnected hne).simplyConnectedSpace

/-- Every isotropy group in `EffectiveOrbifoldStructure.ofSmoothManifold` is a subsingleton. -/
theorem ofSmoothManifold_subsingleton_isotropy (M : Type u) [TopologicalSpace M] (dim : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M]
    (i : (ofSmoothManifold M dim).Index) :
    Subsingleton ((ofSmoothManifold M dim).charts i).IsotropyGroup := by
  change Subsingleton PUnit
  infer_instance

/-- Canonical `EffectiveOrbifoldStructure` on Euclidean space `ℝ^dim`. -/
noncomputable def ofEuclidean (dim : ℕ) :
    EffectiveOrbifoldStructure.{0, 0, 0} (EuclideanSpace ℝ (Fin dim)) dim :=
  ofSmoothManifold (EuclideanSpace ℝ (Fin dim)) dim

/-- Compact `1`-dimensional effective Satake orbifold structure on `[0, 1]` with
`Equiv.Perm (Fin 2)` mirror charts at `0` and `1`, a regular chart on `(0, 1)`, and smooth
involution overlap embeddings `x ↦ √(1 - x²)`. -/
noncomputable def unitInterval : EffectiveOrbifoldStructure.{0, 0, 0} (Set.Icc (0 : ℝ) 1) 1 :=
  ofOrbifoldChartEmbeddings (Fin 3)
    (fun i ↦ match i with
      | 0 => OrbifoldChart.unitIntervalLeftChart
      | 1 => OrbifoldChart.unitIntervalRightChart
      | 2 => OrbifoldChart.unitIntervalRegularChart)
    (Set.eq_univ_of_forall fun y ↦ by
      rcases lt_or_ge y.1 1 with hy | hy
      · exact Set.mem_iUnion.mpr ⟨0, by
          rw [OrbifoldChart.unitIntervalLeftChart_targetSet]
          exact hy⟩
      · exact Set.mem_iUnion.mpr ⟨1, by
          rw [OrbifoldChart.unitIntervalRightChart_targetSet]
          exact lt_of_lt_of_le zero_lt_one hy⟩)
    (fun i ↦ by
      fin_cases i
      · exact OrbifoldChart.unitIntervalLeftChart_faithfulSMul
      · exact OrbifoldChart.unitIntervalRightChart_faithfulSMul
      · exact ⟨fun {a b} _ ↦
          @Subsingleton.elim _ OrbifoldChart.unitIntervalRegularChart_subsingleton a b⟩)
    (fun i ↦ match i with
      | 0 => OrbifoldChart.unitIntervalLeftLinearAction
      | 1 => OrbifoldChart.unitIntervalRightLinearAction
      | 2 => 1)
    (fun i g x ↦ by
      fin_cases i
      · exact OrbifoldChart.unitIntervalLeftLinearAction_apply g x
      · exact OrbifoldChart.unitIntervalRightLinearAction_apply g x
      · have hsub := OrbifoldChart.unitIntervalRegularChart_subsingleton
        have hg : g = 1 := @Subsingleton.elim _ hsub g 1
        subst hg
        rw [one_smul, map_one]
        rfl)
    (fun i j b hi hj ↦ by
      fin_cases i <;> fin_cases j
      · exact ⟨0, hi, ⟨OrbifoldChartEmbedding.id _⟩, ⟨OrbifoldChartEmbedding.id _⟩⟩
      · refine ⟨2, ?_, ⟨OrbifoldChartEmbedding.unitIntervalRegularToLeft⟩,
          ⟨OrbifoldChartEmbedding.unitIntervalRegularToRight⟩⟩
        simpa using And.intro hj hi
      · exact ⟨2, hj, ⟨OrbifoldChartEmbedding.unitIntervalRegularToLeft⟩,
          ⟨OrbifoldChartEmbedding.id _⟩⟩
      · refine ⟨2, ?_, ⟨OrbifoldChartEmbedding.unitIntervalRegularToRight⟩,
          ⟨OrbifoldChartEmbedding.unitIntervalRegularToLeft⟩⟩
        simpa using And.intro hi hj
      · exact ⟨1, hi, ⟨OrbifoldChartEmbedding.id _⟩, ⟨OrbifoldChartEmbedding.id _⟩⟩
      · exact ⟨2, hj, ⟨OrbifoldChartEmbedding.unitIntervalRegularToRight⟩,
          ⟨OrbifoldChartEmbedding.id _⟩⟩
      · exact ⟨2, hi, ⟨OrbifoldChartEmbedding.id _⟩,
          ⟨OrbifoldChartEmbedding.unitIntervalRegularToLeft⟩⟩
      · exact ⟨2, hi, ⟨OrbifoldChartEmbedding.id _⟩,
          ⟨OrbifoldChartEmbedding.unitIntervalRegularToRight⟩⟩
      · exact ⟨2, hi, ⟨OrbifoldChartEmbedding.id _⟩, ⟨OrbifoldChartEmbedding.id _⟩⟩)

end EffectiveOrbifoldStructure

/-! ### 2. Orbifold Bundles -/

/-- Local trivialization data of an orbifold bundle `f : C(M, B)` over an orbifold chart `C`,
presenting `f⁻¹(C.targetSet)` as `(F × C.chartSet) / C.IsotropyGroup` for a free continuous
action of `C.IsotropyGroup` on the general fiber `F`. -/
structure OrbifoldBundleChart.{uF', uM', u', v'} (F : Type uF') [TopologicalSpace F]
    {M : Type uM'} [TopologicalSpace M] {B : Type u'} [TopologicalSpace B]
    (f : C(M, B)) {dim : ℕ} (C : OrbifoldChart.{u', v'} B dim) where
  /-- Left action of `C.IsotropyGroup` on the fiber `F`. -/
  fiberMulAction : MulAction C.IsotropyGroup F
  /-- Continuity of each group element's action on `F`. -/
  fiberContinuousConstSMul : @ContinuousConstSMul C.IsotropyGroup F _ fiberMulAction.toSMul
  /-- Freeness of the `C.IsotropyGroup`-action on `F`. -/
  fiberIsCancelSMul : @IsCancelSMul C.IsotropyGroup F fiberMulAction.toSMul
  /-- Local bundle homeomorphism `(F × X_U) / G_U ≃ₜ f⁻¹(U)`. -/
  bundleHomeo :
    Quotient (@MulAction.orbitRel C.IsotropyGroup (F × C.chartSet) C.groupInst
      (@Prod.mulAction C.IsotropyGroup F C.chartSet C.groupInst.toMonoid
        fiberMulAction C.mulAction)) ≃ₜ
      (f ⁻¹' C.targetSet)
  /-- Compatibility of `bundleHomeo` with the bundle projection `f` and chart projection `Γ_U`. -/
  proj_bundleHomeo : ∀ (y : F) (x : C.chartSet),
    f ((bundleHomeo (Quotient.mk (@MulAction.orbitRel C.IsotropyGroup (F × C.chartSet) C.groupInst
      (@Prod.mulAction C.IsotropyGroup F C.chartSet C.groupInst.toMonoid
        fiberMulAction C.mulAction))
      (y, x))).1) = C.proj x

/-- An orbifold bundle `f : C(M, B)` with general fiber `F` over a `dim`-dimensional effective
orbifold `B`, equipped with simply connected chart domains and local `(F × X_U) / G_U`
trivializations. -/
structure OrbifoldBundle.{uF', uM', u', v', w'} (F : Type uF') [TopologicalSpace F]
    (M : Type uM') [TopologicalSpace M] (B : Type u') [TopologicalSpace B]
    (f : C(M, B)) (dim : ℕ) where
  /-- Effective orbifold structure on the base space `B`. -/
  orbifold : EffectiveOrbifoldStructure.{u', v', w'} B dim
  /-- Simply connectedness of each local chart domain `X_U`. -/
  simplyConnected_chartSet : ∀ i : orbifold.Index, SimplyConnectedSpace (orbifold.charts i).chartSet
  /-- Local bundle chart data over each chart of `orbifold`. -/
  bundleChart : ∀ i : orbifold.Index, OrbifoldBundleChart F f (orbifold.charts i)

namespace OrbifoldBundle

/-- Access the `i`-th base orbifold chart of an orbifold bundle. -/
@[expose] def chart {F : Type uF} [TopologicalSpace F] {M : Type uM} [TopologicalSpace M]
    {B : Type u} [TopologicalSpace B] {f : C(M, B)} {dim : ℕ}
    (B_orb : OrbifoldBundle.{uF, uM, u, v, w} F M B f dim)
    (i : B_orb.orbifold.Index) : OrbifoldChart.{u, v} B dim :=
  B_orb.orbifold.charts i

/-- Definitional unfolding of `OrbifoldBundle.chart`. -/
theorem chart_def {F : Type uF} [TopologicalSpace F] {M : Type uM} [TopologicalSpace M]
    {B : Type u} [TopologicalSpace B] {f : C(M, B)} {dim : ℕ}
    (B_orb : OrbifoldBundle.{uF, uM, u, v, w} F M B f dim)
    (i : B_orb.orbifold.Index) :
    B_orb.chart i = B_orb.orbifold.charts i :=
  rfl

/-- Trivial product orbifold bundle `F × B → B` over any effective orbifold `B` whose charts
have simply connected domains and subsingleton isotropy groups. -/
noncomputable def trivialProd {F : Type uF} [TopologicalSpace F]
    {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (orb : EffectiveOrbifoldStructure.{u, v, w} B dim)
    (hsc : ∀ i, SimplyConnectedSpace (orb.charts i).chartSet)
    (hiso : ∀ i, Subsingleton (orb.charts i).IsotropyGroup) :
    OrbifoldBundle.{uF, max uF u, u, v, w} F (F × B) B ContinuousMap.snd dim where
  orbifold := orb
  simplyConnected_chartSet := hsc
  bundleChart i :=
    let _ : Subsingleton (orb.charts i).IsotropyGroup := hiso i
    let _ := (orb.charts i).groupInst
    let _ := (orb.charts i).mulAction
    let _ : MulAction (orb.charts i).IsotropyGroup F :=
      { smul _ y := y, one_smul _ := rfl, mul_smul _ _ _ := rfl }
    let _ : ContinuousConstSMul (orb.charts i).IsotropyGroup F := ⟨fun _ ↦ continuous_id⟩
    let _ : IsCancelSMul (orb.charts i).IsotropyGroup F := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
    let homeo :
        Quotient (MulAction.orbitRel (orb.charts i).IsotropyGroup (F × (orb.charts i).chartSet)) ≃ₜ
          (ContinuousMap.snd ⁻¹' (orb.charts i).targetSet : Set (F × B)) :=
      { toFun := Quotient.lift
          (fun p : F × (orb.charts i).chartSet ↦
            (⟨(p.1, (orb.charts i).proj p.2), (orb.charts i).proj_mem_targetSet p.2⟩ :
              (ContinuousMap.snd ⁻¹' (orb.charts i).targetSet : Set (F × B))))
          (fun _ _ ⟨g, hg⟩ ↦ by
            change g • _ = _ at hg; rw [Subsingleton.elim g 1, one_smul] at hg; subst hg; rfl)
        invFun z :=
          Quotient.mk'' (z.1.1,
            subsingletonOrbitLift ((orb.charts i).quotientHomeomorph.symm ⟨z.1.2, z.2⟩))
        left_inv q := Quotient.inductionOn' q fun p ↦ by
          refine @Quotient.sound' _ _ _ _ ⟨1, ?_⟩
          have hq : (orb.charts i).quotientHomeomorph.symm
              ⟨(orb.charts i).proj p.2, (orb.charts i).proj_mem_targetSet p.2⟩ =
              Quotient.mk'' p.2 :=
            (orb.charts i).quotientHomeomorph.symm_apply_apply _
          have hx : subsingletonOrbitLift ((orb.charts i).quotientHomeomorph.symm
              ⟨(orb.charts i).proj p.2, (orb.charts i).proj_mem_targetSet p.2⟩) = p.2 := by
            rw [hq]; rfl
          exact Prod.ext rfl ((one_smul _ _).trans hx.symm)
        right_inv z := by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · change (orb.charts i).proj
                (subsingletonOrbitLift ((orb.charts i).quotientHomeomorph.symm ⟨z.1.2, z.2⟩)) =
              z.1.2
            rw [OrbifoldChart.proj_apply, mk_subsingletonOrbitLift,
              (orb.charts i).quotientHomeomorph.apply_symm_apply]
        continuous_toFun := Continuous.quotient_lift
          (Continuous.subtype_mk
            (continuous_fst.prodMk ((orb.charts i).proj.continuous.comp continuous_snd)) _) _
        continuous_invFun :=
          continuous_quotient_mk'.comp <| Continuous.prodMk
            (continuous_fst.comp continuous_subtype_val)
            (continuous_subsingletonOrbitLift.comp <|
              (orb.charts i).quotientHomeomorph.continuous_symm.comp
                ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
    { fiberMulAction := inferInstance, fiberContinuousConstSMul := inferInstance
      fiberIsCancelSMul := inferInstance, bundleHomeo := homeo, proj_bundleHomeo := fun _ _ ↦ rfl }

/-- Canonical identity orbifold bundle `id : M → M` with `PUnit` fiber on any smooth `C^∞`
manifold `M`. -/
noncomputable def ofSmoothManifold (M : Type u) [TopologicalSpace M] (dim : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M] :
    OrbifoldBundle.{0, u, u, 0, u} PUnit M M (ContinuousMap.id M) dim where
  orbifold := EffectiveOrbifoldStructure.ofSmoothManifold M dim
  simplyConnected_chartSet := EffectiveOrbifoldStructure.ofSmoothManifold_simplyConnected M dim
  bundleChart i :=
    let orb := EffectiveOrbifoldStructure.ofSmoothManifold M dim
    let e_prod := (trivialProd orb
      (EffectiveOrbifoldStructure.ofSmoothManifold_simplyConnected M dim)
      (EffectiveOrbifoldStructure.ofSmoothManifold_subsingleton_isotropy M dim)).bundleChart i
    let homeo_pre :
        (ContinuousMap.snd ⁻¹' (orb.charts i).targetSet : Set (PUnit × M)) ≃ₜ
          (ContinuousMap.id M ⁻¹' (orb.charts i).targetSet : Set M) :=
      { toFun z := ⟨z.1.2, z.2⟩, invFun y := ⟨(PUnit.unit, y.1), y.2⟩
        left_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl), right_inv _ := rfl
        continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
    { fiberMulAction := e_prod.fiberMulAction
      fiberContinuousConstSMul := e_prod.fiberContinuousConstSMul
      fiberIsCancelSMul := e_prod.fiberIsCancelSMul
      bundleHomeo := e_prod.bundleHomeo.trans homeo_pre
      proj_bundleHomeo := fun y x ↦ e_prod.proj_bundleHomeo y x }

end OrbifoldBundle

/-! ### 3. Amenability of Chart Preimages and Barycentric Mesh Shrinking -/

private lemma hasFoelnerSets_of_surjective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Surjective φ) (hG : TauCeti.HasFoelnerSets G) :
    TauCeti.HasFoelnerSets H := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := discreteTopology_bot H
  have : TauCeti.Amenable G := TauCeti.Amenable.of_hasFoelnerSets hG
  let φ' : G →ₜ* H := ⟨φ, continuous_of_discreteTopology⟩
  have : TauCeti.Amenable H := TauCeti.Amenable.of_denseRange φ' hφ.denseRange
  exact TauCeti.Amenable.hasFoelnerSets

private lemma isQuotientCoveringMap_orbit_prod {G : Type*} [Group G] [Finite G]
    {E : Type*} [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousConstSMul G E]
    [IsCancelSMul G E] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G := by
  classical
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun p ↦ ?_
  have hsingle : ∀ g : G, g ≠ 1 → ∃ W ∈ 𝓝 p, ((g • ·) '' W ∩ W).Nonempty → False := by
    intro g hg
    have hne : g • p ≠ p := fun h ↦ hg (IsCancelSMul.eq_one_of_smul h)
    obtain ⟨B, A, hBo, hAo, hgpB, hpA, hdisj⟩ := t2_separation hne
    let W := A ∩ (g • ·) ⁻¹' B
    have hW : W ∈ 𝓝 p :=
      Filter.inter_mem (hAo.mem_nhds hpA)
        ((continuous_const_smul g).continuousAt.preimage_mem_nhds (hBo.mem_nhds hgpB))
    refine ⟨W, hW, ?_⟩
    rintro ⟨w, ⟨w', hw', rfl⟩, hw⟩
    exact hdisj.le_bot ⟨hw'.2, hw.1⟩
  choose W hWmem hWdisj using fun g : {g : G // g ≠ 1} ↦ hsingle g.1 g.2
  have : Fintype G := Fintype.ofFinite G
  let s : Finset {g : G // g ≠ 1} := Finset.univ
  refine ⟨⋂ g ∈ s, W g, (Filter.biInter_finset_mem s).2 fun g _ ↦ hWmem g, fun g hg ↦ ?_⟩
  by_contra hne
  have hg' : ((g • ·) '' W ⟨g, hne⟩ ∩ W ⟨g, hne⟩).Nonempty := by
    obtain ⟨w, ⟨w', hw', rfl⟩, hw⟩ := hg
    exact ⟨g • w', ⟨w', Set.mem_iInter₂.1 hw' ⟨g, hne⟩ (Finset.mem_univ _), rfl⟩,
      Set.mem_iInter₂.1 hw ⟨g, hne⟩ (Finset.mem_univ _)⟩
  exact hWdisj ⟨g, hne⟩ hg'

namespace OrbifoldBundle

/-- For any orbifold bundle `f : C(M, B)` whose general fiber `F` has `π₁(F)` admitting Følner
sets at every basepoint, the preimage `f⁻¹(U_i)` of every orbifold chart neighborhood is an amenable
subset of `M`. -/
theorem isAmenableSubset_preimage_targetSet {F : Type uF} [TopologicalSpace F] [T2Space F]
    {M : Type uM} [TopologicalSpace M] {B : Type u} [TopologicalSpace B]
    {f : C(M, B)} {dim : ℕ} (B_orb : OrbifoldBundle.{uF, uM, u, v, w} F M B f dim)
    (hF : ∀ y : F, TauCeti.HasFoelnerSets (FundamentalGroup F y))
    (i : B_orb.orbifold.Index) :
    TopologicalSpace.IsAmenableSubset (f ⁻¹' (B_orb.orbifold.charts i).targetSet) := by
  rw [TopologicalSpace.isAmenableSubset_iff]
  intro z
  let C := B_orb.orbifold.charts i
  let bc := B_orb.bundleChart i
  let _ := C.groupInst
  let _ := C.finiteGroup
  let _ := C.mulAction
  let _ := C.continuousConstSMul
  let _ := bc.fiberMulAction
  let _ := bc.fiberContinuousConstSMul
  let _ := bc.fiberIsCancelSMul
  let _ : SimplyConnectedSpace C.chartSet := B_orb.simplyConnected_chartSet i
  let Q := Quotient (MulAction.orbitRel C.IsotropyGroup (F × C.chartSet))
  let q : F × C.chartSet → Q := Quotient.mk (MulAction.orbitRel C.IsotropyGroup (F × C.chartSet))
  have _ : IsCancelSMul C.IsotropyGroup (F × C.chartSet) :=
    ⟨fun _ _ _ h ↦ IsCancelSMul.right_cancel' _ _ _ (congrArg Prod.fst h)⟩
  have hqc : IsQuotientCoveringMap q C.IsotropyGroup := isQuotientCoveringMap_orbit_prod
  let q₀ : Q := bc.bundleHomeo.symm z
  obtain ⟨⟨y₀, x₀⟩, hqx⟩ := hqc.surjective q₀
  have hpi_prod : TauCeti.HasFoelnerSets (FundamentalGroup (F × C.chartSet) (y₀, x₀)) := by
    let e₁ : FundamentalGroup (F × C.chartSet) (y₀, x₀) ≃*
        FundamentalGroup F y₀ × FundamentalGroup C.chartSet x₀ :=
      FundamentalGroup.prodMulEquiv y₀ x₀
    let e₂ : FundamentalGroup F y₀ × FundamentalGroup C.chartSet x₀ ≃* FundamentalGroup F y₀ :=
      { toFun p := p.1
        invFun a := (a, 1)
        left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
        right_inv _ := rfl
        map_mul' _ _ := rfl }
    exact ((e₁.trans e₂).hasFoelnerSets_iff).mpr (hF y₀)
  let qMap : C(F × C.chartSet, Q) := ⟨q, hqc.continuous⟩
  let φ : FundamentalGroup (F × C.chartSet) (y₀, x₀) →* FundamentalGroup Q (q (y₀, x₀)) :=
    FundamentalGroup.mapOfEq qMap rfl
  have hrange_foelner : TauCeti.HasFoelnerSets φ.range :=
    hasFoelnerSets_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective hpi_prod
  have hfiber_fin : Finite (q ⁻¹' {q (y₀, x₀)}) := by
    let surj_G : C.IsotropyGroup → q ⁻¹' {q (y₀, x₀)} := fun g ↦
      ⟨g • (y₀, x₀),
        @Quotient.sound' _ (MulAction.orbitRel C.IsotropyGroup (F × C.chartSet))
          (g • (y₀, x₀)) (y₀, x₀) ⟨g, rfl⟩⟩
    have hsurj : Function.Surjective surj_G := by
      rintro ⟨p, hp⟩
      obtain ⟨g, hg⟩ := hqc.apply_eq_iff_mem_orbit.mp hp
      exact ⟨g, Subtype.ext hg⟩
    exact Finite.of_surjective surj_G hsurj
  have hrange_fi : φ.range.FiniteIndex := by
    let p₀ : q ⁻¹' {q (y₀, x₀)} := ⟨(y₀, x₀), rfl⟩
    have hcomap : (MulAction.stabilizer (Equiv.Perm (q ⁻¹' {q (y₀, x₀)})) p₀).comap
        (hqc.isCoveringMap.monodromyPerm (q (y₀, x₀))) = φ.range :=
      hqc.isCoveringMap.comap_stabilizer_monodromyPerm p₀
    rw [← hcomap]
    infer_instance
  have hQ_foelner : TauCeti.HasFoelnerSets (FundamentalGroup Q (q (y₀, x₀))) :=
    (TauCeti.hasFoelnerSets_iff_of_finiteIndex φ.range).mpr hrange_foelner
  let eV : FundamentalGroup (f ⁻¹' C.targetSet) z ≃* FundamentalGroup Q (q (y₀, x₀)) :=
    FundamentalGroup.homeomorphMulEquivOfEq bc.bundleHomeo.symm hqx.symm
  have hV_foelner : TauCeti.HasFoelnerSets (FundamentalGroup (f ⁻¹' C.targetSet) z) :=
    (eV.hasFoelnerSets_iff).mpr hQ_foelner
  exact hasFoelnerSets_of_surjective
    (FundamentalGroup.map (ContinuousMap.subtypeVal (f ⁻¹' C.targetSet)) z).rangeRestrict
    (FundamentalGroup.map (ContinuousMap.subtypeVal (f ⁻¹' C.targetSet)) z).rangeRestrict_surjective
    hV_foelner

end OrbifoldBundle

section IteratedBarycentric

private noncomputable def iterBaryPair {V : Type u} (K : AbstractSimplicialComplex V) :
    ℕ → Σ W : Type u, AbstractSimplicialComplex W
  | 0 => ⟨V, K⟩
  | m + 1 =>
    let p := iterBaryPair K m
    ⟨TauCeti.SetLike.Face p.2.toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        p.2.toPreAbstractSimplicialComplex⟩

private abbrev iterBaryVertex {V : Type u} (K : AbstractSimplicialComplex V) (m : ℕ) : Type u :=
  (iterBaryPair K m).1

private noncomputable abbrev iterBaryComplex {V : Type u} (K : AbstractSimplicialComplex V)
    (m : ℕ) : AbstractSimplicialComplex (iterBaryVertex K m) :=
  (iterBaryPair K m).2

private noncomputable def iterBaryHomeomorph {V : Type u} (K : AbstractSimplicialComplex V) :
    (m : ℕ) → (iterBaryComplex K m).Realization ≃ₜ K.Realization
  | 0 => Homeomorph.refl _
  | m + 1 =>
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (iterBaryComplex K m)).trans (iterBaryHomeomorph K m)

private noncomputable def iterBaryLinearMap {V : Type u} (K : AbstractSimplicialComplex V) :
    (m : ℕ) → (iterBaryVertex K m →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ)
  | 0 => LinearMap.id
  | m + 1 =>
    (iterBaryLinearMap K m).comp
      (AbstractSimplicialComplex.barycentricSubdivisionLinearMap (iterBaryComplex K m))

private theorem iterBaryHomeomorph_val {V : Type u} (K : AbstractSimplicialComplex V) :
    ∀ (m : ℕ) (x : (iterBaryComplex K m).Realization),
      (iterBaryHomeomorph K m x).1 = iterBaryLinearMap K m x.1
  | 0, _ => rfl
  | m + 1, x => by
    dsimp only [iterBaryComplex, iterBaryVertex, iterBaryPair] at x ⊢
    change (iterBaryHomeomorph K m
        (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
          (iterBaryComplex K m) x)).1 =
      (iterBaryLinearMap K m)
        (AbstractSimplicialComplex.barycentricSubdivisionLinearMap (iterBaryComplex K m) x.1)
    rw [iterBaryHomeomorph_val K m,
      AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
      AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val]

private theorem iterBaryComplex_card_le {V : Type u} (K : AbstractSimplicialComplex V) {D : ℕ}
    (hD : ∀ σ ∈ K, σ.card ≤ D) :
    ∀ (m : ℕ) (σ : Finset (iterBaryVertex K m)), σ ∈ iterBaryComplex K m → σ.card ≤ D
  | 0, _, hσ => hD _ hσ
  | m + 1, _, hσ =>
    TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (iterBaryComplex_card_le K hD m) hσ

private noncomputable def iterBaryVertexEucl {V : Type u}
    (K : AbstractSimplicialComplex V) (m : ℕ) (u : iterBaryVertex K m) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun v ↦ (iterBaryLinearMap K m (Finsupp.single u 1)) v)

private theorem iterBaryHomeomorph_eucl_eq_sum {V : Type u} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (m : ℕ) (x : (iterBaryComplex K m).Realization) :
    (K.realizationHomeomorphEuclidean (iterBaryHomeomorph K m x) : EuclideanSpace ℝ V) =
      ∑ u ∈ x.1.support, x.1 u • iterBaryVertexEucl K m u := by
  ext v
  rw [AbstractSimplicialComplex.realizationHomeomorphEuclidean_apply, iterBaryHomeomorph_val]
  have hx : x.1 = ∑ u ∈ x.1.support, x.1 u • Finsupp.single u (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x.1]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Finsupp.smul_single]
  conv_lhs => rw [hx, map_sum]
  rw [Finset.sum_apply']
  have hcoe : (∑ u ∈ x.1.support, x.1 u • iterBaryVertexEucl K m u) v =
      ∑ u ∈ x.1.support, x.1 u * (iterBaryLinearMap K m (Finsupp.single u 1)) v := by
    change (WithLp.ofLp (∑ u ∈ x.1.support, x.1 u • iterBaryVertexEucl K m u)) v = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rfl
  rw [hcoe]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem iterBaryVertexEucl_succ {V : Type u}
    (K : AbstractSimplicialComplex V) (m : ℕ)
    (σ : TauCeti.SetLike.Face (iterBaryComplex K m).toPreAbstractSimplicialComplex) :
    iterBaryVertexEucl K (m + 1) σ =
      (σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, iterBaryVertexEucl K m u := by
  classical
  ext v
  have hL : iterBaryLinearMap K (m + 1) (Finsupp.single (σ : iterBaryVertex K (m + 1)) 1) =
      iterBaryLinearMap K m (AbstractSimplicialComplex.faceBarycenter (iterBaryComplex K m) σ) := by
    change (iterBaryLinearMap K m)
        (AbstractSimplicialComplex.barycentricSubdivisionLinearMap (iterBaryComplex K m)
          (Finsupp.single σ 1)) = _
    rw [AbstractSimplicialComplex.barycentricSubdivisionLinearMap_single]
  have hbar : AbstractSimplicialComplex.faceBarycenter (iterBaryComplex K m) σ =
      (σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, Finsupp.single u (1 : ℝ) := by
    ext w
    rw [AbstractSimplicialComplex.faceBarycenter_apply, Finsupp.smul_apply,
      Finset.sum_apply', smul_eq_mul]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', mul_ite, mul_one, mul_zero]
  have hval : (iterBaryVertexEucl K (m + 1) σ) v =
      (iterBaryLinearMap K m
        ((σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, Finsupp.single u (1 : ℝ))) v := by
    change (iterBaryLinearMap K (m + 1) (Finsupp.single (σ : iterBaryVertex K (m + 1)) 1)) v = _
    rw [hL, hbar]
  rw [hval, map_smul, map_sum, Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul]
  change _ = (WithLp.ofLp ((σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, iterBaryVertexEucl K m u)) v
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rfl

private lemma norm_barycenter_sub_barycenter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Type*} (pos : W → E) {σ₁ σ₂ : Finset W}
    (h1ne : σ₁.Nonempty) (hsub : σ₁ ⊆ σ₂) {k : ℕ} (hk : σ₂.card ≤ k + 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ σ₂, ∀ w ∈ σ₂, ‖pos u - pos w‖ ≤ M) :
    ‖(σ₁.card : ℝ)⁻¹ • ∑ u ∈ σ₁, pos u - (σ₂.card : ℝ)⁻¹ • ∑ w ∈ σ₂, pos w‖ ≤
      ((k : ℝ) / (k + 1)) * M := by
  classical
  have h1pos : (0 : ℝ) < σ₁.card := Nat.cast_pos.mpr h1ne.card_pos
  have h2ne : σ₂.Nonempty := h1ne.mono hsub
  have h2pos : (0 : ℝ) < σ₂.card := Nat.cast_pos.mpr h2ne.card_pos
  set a : E := (σ₁.card : ℝ)⁻¹ • ∑ u ∈ σ₁, pos u
  set b : E := (σ₂.card : ℝ)⁻¹ • ∑ w ∈ σ₂, pos w
  have ha_sum : (σ₁.card : ℝ) • a = ∑ u ∈ σ₁, pos u := by
    rw [smul_smul, mul_inv_cancel₀ h1pos.ne', one_smul]
  have hb_sum : (σ₂.card : ℝ) • b = ∑ w ∈ σ₂, pos w := by
    rw [smul_smul, mul_inv_cancel₀ h2pos.ne', one_smul]
  have hconst2 : (σ₂.card : ℝ) • a = ∑ _ ∈ σ₂, a := by
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hconst1 : (σ₁.card : ℝ) • a = ∑ _ ∈ σ₁, a := by
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hdiff : (σ₂.card : ℝ) • (a - b) = ∑ w ∈ σ₂ \ σ₁, (a - pos w) := by
    rw [smul_sub, hb_sum, hconst2, ← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff hsub (f := fun w ↦ a - pos w)]
    have hzero : ∑ w ∈ σ₁, (a - pos w) = 0 := by
      rw [Finset.sum_sub_distrib, ← hconst1, ha_sum, sub_self]
    rw [hzero, add_zero]
  have hterm : ∀ w ∈ σ₂ \ σ₁, ‖a - pos w‖ ≤ M := by
    intro w hw
    have hw2 : w ∈ σ₂ := (Finset.mem_sdiff.mp hw).1
    have hconst_w : (σ₁.card : ℝ) • pos w = ∑ _ ∈ σ₁, pos w := by
      rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
    have hwa : (σ₁.card : ℝ) • (a - pos w) = ∑ u ∈ σ₁, (pos u - pos w) := by
      rw [smul_sub, ha_sum, hconst_w, ← Finset.sum_sub_distrib]
    have hnorm := calc
      (σ₁.card : ℝ) * ‖a - pos w‖ = ‖(σ₁.card : ℝ) • (a - pos w)‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1pos.le]
      _ = ‖∑ u ∈ σ₁, (pos u - pos w)‖ := by rw [hwa]
      _ ≤ ∑ u ∈ σ₁, ‖pos u - pos w‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ σ₁, M := Finset.sum_le_sum fun u hu ↦ hM u (hsub hu) w hw2
      _ = (σ₁.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hnorm h1pos
  have hnorm2 := calc
    (σ₂.card : ℝ) * ‖a - b‖ = ‖(σ₂.card : ℝ) • (a - b)‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2pos.le]
    _ = ‖∑ w ∈ σ₂ \ σ₁, (a - pos w)‖ := by rw [hdiff]
    _ ≤ ∑ w ∈ σ₂ \ σ₁, ‖a - pos w‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ σ₂ \ σ₁, M := Finset.sum_le_sum fun w hw ↦ hterm w hw
    _ = ((σ₂ \ σ₁).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sdiff : ((σ₂ \ σ₁).card : ℝ) ≤ (σ₂.card : ℝ) - 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    have h12 : σ₁.card ≤ σ₂.card := Finset.card_le_card hsub
    rw [Nat.cast_sub h12]
    have h1ge : (1 : ℝ) ≤ σ₁.card := Nat.one_le_cast.mpr h1ne.card_pos
    linarith
  have hdiv : ‖a - b‖ ≤ (((σ₂.card : ℝ) - 1) / (σ₂.card : ℝ)) * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    calc
      ‖a - b‖ * (σ₂.card : ℝ) = (σ₂.card : ℝ) * ‖a - b‖ := mul_comm _ _
      _ ≤ ((σ₂ \ σ₁).card : ℝ) * M := hnorm2
      _ ≤ ((σ₂.card : ℝ) - 1) * M := mul_le_mul_of_nonneg_right hcard_sdiff hM0
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have h2le : (σ₂.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk
  rw [sub_div, div_self h2pos.ne']
  have hfrac : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring
  rw [hfrac]
  exact sub_le_sub_left (one_div_le_one_div_of_le h2pos h2le) 1

private theorem iterBaryVertexEucl_face_diam_le {V : Type u} [Fintype V]
    (K : AbstractSimplicialComplex V) {k : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ k + 1) :
    ∀ (m : ℕ) (τ : Finset (iterBaryVertex K m)), τ ∈ iterBaryComplex K m →
      ∀ u ∈ τ, ∀ w ∈ τ,
        ‖iterBaryVertexEucl K m u - iterBaryVertexEucl K m w‖ ≤
          ((k : ℝ) / (k + 1)) ^ m * 2
  | 0, _, _, u, _, w, _ => by
    classical
    simp only [pow_zero, one_mul]
    have hnorm1 : ∀ v : V, ‖iterBaryVertexEucl K 0 v‖ ≤ 1 := by
      intro v
      have hstd : iterBaryVertexEucl K 0 v = PreAbstractSimplicialComplex.stdVertex v := by
        ext a
        change (Finsupp.single v (1 : ℝ)) a = _
        rw [PreAbstractSimplicialComplex.stdVertex_apply, Finsupp.single_apply]
        simp only [eq_comm]
      rw [hstd, PreAbstractSimplicialComplex.stdVertex_def, PiLp.norm_single]
      norm_num
    calc
      ‖iterBaryVertexEucl K 0 u - iterBaryVertexEucl K 0 w‖ ≤
          ‖iterBaryVertexEucl K 0 u‖ + ‖iterBaryVertexEucl K 0 w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hnorm1 u) (hnorm1 w)
      _ = 2 := by norm_num
  | m + 1, ρ, hρ, σ₁, hσ₁, σ₂, hσ₂ => by
    classical
    dsimp only [iterBaryVertex, iterBaryComplex, iterBaryPair] at ρ hρ σ₁ hσ₁ σ₂ hσ₂
    have hih := iterBaryVertexEucl_face_diam_le K hdim m
    have hdim_m := iterBaryComplex_card_le K hdim m
    have hM0 : (0 : ℝ) ≤ ((k : ℝ) / (k + 1)) ^ m * 2 := by positivity
    have hnest :=
      TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ hσ₁ hσ₂
    have hpow : ((k : ℝ) / (k + 1)) ^ (m + 1) * 2 =
        ((k : ℝ) / (k + 1)) * (((k : ℝ) / (k + 1)) ^ m * 2) := by
      rw [pow_succ']
      ring
    rw [hpow]
    rcases hnest with h12 | h21
    · change ‖iterBaryVertexEucl K (m + 1) σ₁ - iterBaryVertexEucl K (m + 1) σ₂‖ ≤ _
      rw [iterBaryVertexEucl_succ, iterBaryVertexEucl_succ]
      exact norm_barycenter_sub_barycenter_le (iterBaryVertexEucl K m)
        ((iterBaryComplex K m).isRelLowerSet_faces.prop_of_mem σ₁.2) h12
        (hdim_m σ₂.1 σ₂.2) hM0 (hih σ₂.1 σ₂.2)
    · change ‖iterBaryVertexEucl K (m + 1) σ₁ - iterBaryVertexEucl K (m + 1) σ₂‖ ≤ _
      rw [norm_sub_rev, iterBaryVertexEucl_succ, iterBaryVertexEucl_succ]
      exact norm_barycenter_sub_barycenter_le (iterBaryVertexEucl K m)
        ((iterBaryComplex K m).isRelLowerSet_faces.prop_of_mem σ₂.2) h21
        (hdim_m σ₁.1 σ₁.2) hM0 (hih σ₁.1 σ₁.2)

/-- **Lebesgue-number barycentric subdivision theorem**: given a finite abstract simplicial complex
`K` of combinatorial dimension at most `k`, a homeomorphism `t : K.Realization ≃ₜ B`, and an open
cover `{V_cov i}` of `B`, there exists an iterated barycentric subdivision `K_m` (still of
dimension at most `k`) and a continuous map `p : C(B, |(K_m)'|)` into the first barycentric
subdivision of `K_m` pulling back every open vertex star of `(K_m)'` into some `V_cov i`. -/
theorem barycentric_mesh_shrink_star_subset
    {V : Type u} [Finite V]
    (K : AbstractSimplicialComplex V) {k : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ k + 1)
    {B : Type u} [TopologicalSpace B] (t : K.Realization ≃ₜ B)
    {ι : Type*} (V_cov : ι → Set B) (hopen : ∀ i, IsOpen (V_cov i))
    (hcover : ⋃ i, V_cov i = Set.univ) :
    ∃ (W : Type u) (K_m : AbstractSimplicialComplex W),
      (∀ σ ∈ K_m, σ.card ≤ k + 1) ∧
      ∃ p : C(B, (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K_m.toPreAbstractSimplicialComplex).Realization),
        ∀ σ : TauCeti.SetLike.Face K_m.toPreAbstractSimplicialComplex,
          ∃ i : ι, p ⁻¹' (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K_m.toPreAbstractSimplicialComplex).openStarRealization σ ⊆ V_cov i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eK := K.realizationHomeomorphEuclidean
  let R := K.toPreAbstractSimplicialComplex.realization
  have hcov_open : ∀ i : ι, IsOpen ((eK.symm ⁻¹' (t ⁻¹' V_cov i))) := fun i ↦
    ((hopen i).preimage t.continuous).preimage eK.symm.continuous
  choose W_cov hW_open hW_eq using fun i : ι ↦ isOpen_induced_iff.mp (hcov_open i)
  have hR_cover : R ⊆ ⋃ i, W_cov i := by
    intro r hr
    let y : K.Realization := eK.symm ⟨r, hr⟩
    have hy : t y ∈ ⋃ i, V_cov i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    have hmem : (⟨r, hr⟩ : R) ∈ Subtype.val ⁻¹' W_cov i := by rw [hW_eq i]; exact hi
    exact Set.mem_iUnion.mpr ⟨i, hmem⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    K.toPreAbstractSimplicialComplex.isCompact_realization hW_open hR_cover
  have hratio_lt : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_one hk1]; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by norm_num : (0 : ℝ) < 2)) hratio_lt
  have hmesh : ((k : ℝ) / ((k : ℝ) + 1)) ^ (m + 1) * 2 < δ := by
    have hpow : ((k : ℝ) / ((k : ℝ) + 1)) ^ (m + 1) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ m :=
      pow_le_pow_of_le_one (by positivity) hratio_lt.le (Nat.le_succ m)
    linarith
  let K_m := iterBaryComplex K m
  let K_m' : AbstractSimplicialComplex (iterBaryVertex K (m + 1)) := iterBaryComplex K (m + 1)
  have hdim_m : ∀ σ ∈ K_m, σ.card ≤ k + 1 := iterBaryComplex_card_le K hdim m
  let hHomeo : K_m'.Realization ≃ₜ B := (iterBaryHomeomorph K (m + 1)).trans t
  let p : C(B, K_m'.Realization) := ⟨hHomeo.symm, hHomeo.symm.continuous⟩
  refine ⟨iterBaryVertex K m, K_m, hdim_m, p, fun σ ↦ ?_⟩
  let σ' : iterBaryVertex K (m + 1) := σ
  let c_pt : K_m'.Realization := AbstractSimplicialComplex.vertex K_m' σ'
  let r_pt : EuclideanSpace ℝ V := (eK (iterBaryHomeomorph K (m + 1) c_pt)).1
  have hr_mem : r_pt ∈ R := (eK (iterBaryHomeomorph K (m + 1) c_pt)).2
  obtain ⟨i, hi⟩ := hleb r_pt hr_mem
  refine ⟨i, fun b hb ↦ ?_⟩
  let x : K_m'.Realization := p b
  have hx_star : x ∈ K_m'.openStarRealization σ' := hb
  have hσ_supp : σ' ∈ x.1.support :=
    (K_m'.mem_openStarRealization_iff_mem_support).1 hx_star
  let z_x : EuclideanSpace ℝ V := (eK (iterBaryHomeomorph K (m + 1) x)).1
  have hzx_sum : z_x = ∑ τ ∈ x.1.support, x.1 τ • iterBaryVertexEucl K (m + 1) τ :=
    iterBaryHomeomorph_eucl_eq_sum K (m + 1) x
  have hr_eq : r_pt = iterBaryVertexEucl K (m + 1) σ' := by
    change (eK (iterBaryHomeomorph K (m + 1) c_pt)).1 = _
    rw [iterBaryHomeomorph_eucl_eq_sum K (m + 1) c_pt]
    have hc_val : c_pt.1 = Finsupp.single σ' (1 : ℝ) :=
      AbstractSimplicialComplex.vertex_val K_m' σ'
    have hsupp : c_pt.1.support = {σ'} := hc_val ▸ Finsupp.support_single σ' one_ne_zero
    rw [hsupp, Finset.sum_singleton, hc_val, Finsupp.single_eq_same, one_smul]
  have hdiam : ∀ τ ∈ x.1.support,
      ‖iterBaryVertexEucl K (m + 1) τ - iterBaryVertexEucl K (m + 1) σ'‖ ≤
        ((k : ℝ) / ((k : ℝ) + 1)) ^ (m + 1) * 2 := by
    intro τ hτ
    have hsupp_mem : x.1.support ∈ K_m' := AbstractSimplicialComplex.support_mem K_m' x
    exact iterBaryVertexEucl_face_diam_le K hdim (m + 1) x.1.support hsupp_mem τ hτ σ' hσ_supp
  have hsum1 : ∑ τ ∈ x.1.support, x.1 τ = 1 := by
    simpa [Finsupp.sum] using AbstractSimplicialComplex.Realization.sum_eq_one K_m' x
  have hdiff : z_x - r_pt =
      ∑ τ ∈ x.1.support,
        x.1 τ • (iterBaryVertexEucl K (m + 1) τ - iterBaryVertexEucl K (m + 1) σ') := by
    rw [hzx_sum, hr_eq]
    conv_lhs =>
      rhs; rw [← one_smul ℝ (iterBaryVertexEucl K (m + 1) σ'), ← hsum1, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ (smul_sub _ _ _).symm
  have hdist : dist z_x r_pt < δ := by
    rw [dist_eq_norm, hdiff]
    calc
      ‖∑ τ ∈ x.1.support,
          x.1 τ • (iterBaryVertexEucl K (m + 1) τ - iterBaryVertexEucl K (m + 1) σ')‖ ≤
          ∑ τ ∈ x.1.support,
            ‖x.1 τ • (iterBaryVertexEucl K (m + 1) τ - iterBaryVertexEucl K (m + 1) σ')‖ :=
          norm_sum_le _ _
      _ = ∑ τ ∈ x.1.support,
            x.1 τ * ‖iterBaryVertexEucl K (m + 1) τ - iterBaryVertexEucl K (m + 1) σ'‖ := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [norm_smul,
            Real.norm_of_nonneg (AbstractSimplicialComplex.Realization.nonneg K_m' x τ)]
      _ ≤ ∑ τ ∈ x.1.support, x.1 τ * (((k : ℝ) / ((k : ℝ) + 1)) ^ (m + 1) * 2) :=
          Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left (hdiam τ hτ)
            (AbstractSimplicialComplex.Realization.nonneg K_m' x τ)
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (m + 1) * 2 := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ < δ := hmesh
  have hzx_W : z_x ∈ W_cov i := hi (Metric.mem_ball.mpr hdist)
  have hzx_mem : (eK (iterBaryHomeomorph K (m + 1) x) : R) ∈ Subtype.val ⁻¹' W_cov i := hzx_W
  rw [hW_eq i] at hzx_mem
  have hbx : t (iterBaryHomeomorph K (m + 1) x) = b := hHomeo.apply_symm_apply b
  simpa [hbx] using hzx_mem

end IteratedBarycentric

/-! ### 4. Moerdijk–Pronk Triangulation Theorem and Amenable Category Corollaries -/

/-- **Triangulation of compact Hausdorff effective orbifolds** (I. Moerdijk and D. A. Pronk,
*Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) 10 (1999), 269–293, Proposition 1.2.1,
doi:10.1016/s0019-3577(99)80021-4): every compact Hausdorff `dim`-dimensional effective smooth
orbifold admits a finite triangulation by an abstract simplicial complex of combinatorial dimension
at most `dim`. Compactness is sharp, as witnessed by
`not_exists_finite_triangulation_euclideanSpace`. -/
theorem exists_triangulation_of_compact_effectiveOrbifold
    {B : Type u} [TopologicalSpace B] [T2Space B] [CompactSpace B] {dim : ℕ}
    (orb : EffectiveOrbifoldStructure.{u, v, w} B dim) :
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V),
      (∀ σ ∈ K, σ.card ≤ dim + 1) ∧ Nonempty (K.Realization ≃ₜ B) := by
  refine Orbifold.exists_triangulation_of_compact_orbifoldAtlas orb.charts orb.cover
    orb.faithfulSMul orb.linearAction orb.linearAction_apply fun i j b ⟨hi, hj⟩ ↦ ?_
  obtain ⟨k, hk, ⟨e₁⟩, ⟨e₂⟩⟩ := orb.compat i j hi hj
  exact ⟨k, hk,
    ⟨⟨e₁.toFun, e₁.contMDiff, e₁.mfderiv_injective, e₁.isEmbedding, e₁.proj_apply,
      e₁.equivariant⟩⟩,
    ⟨⟨e₂.toFun, e₂.contMDiff, e₂.mfderiv_injective, e₂.isEmbedding, e₂.proj_apply,
      e₂.equivariant⟩⟩⟩

namespace OrbifoldBundle

/-- **Amenable category upper bound for orbifold bundles**: if `f : C(M, B)` is an orbifold bundle
over a compact Hausdorff `dim`-dimensional effective orbifold `B` whose general fiber `F` has
`π₁(F, y)` admitting Følner sets at every basepoint, then `cat_Am(M) ≤ dim + 1`. -/
theorem amenableCategory_le_dim_add_one
    {F : Type uF} [TopologicalSpace F] [T2Space F]
    {M : Type uM} [TopologicalSpace M]
    {B : Type u} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {f : C(M, B)} {dim : ℕ}
    (B_orb : OrbifoldBundle.{uF, uM, u, v, w} F M B f dim)
    (hF : ∀ y : F, TauCeti.HasFoelnerSets (FundamentalGroup F y)) :
    TopologicalSpace.amenableCategory M ≤ ((dim + 1 : ℕ) : ℕ∞) := by
  obtain ⟨V, _, _, K, hdim, ⟨t⟩⟩ :=
    exists_triangulation_of_compact_effectiveOrbifold B_orb.orbifold
  obtain ⟨W, K_m, hdim_m, p, hp⟩ := barycentric_mesh_shrink_star_subset K hdim t
    (fun i ↦ (B_orb.orbifold.charts i).targetSet)
    (fun i ↦ (B_orb.orbifold.charts i).isOpen_targetSet)
    B_orb.orbifold.cover
  refine TopologicalSpace.amenableCategory_le_of_barycentric_star_cover K_m hdim_m (p.comp f) ?_
  intro σ
  obtain ⟨i, hi⟩ := hp σ
  have ham : TopologicalSpace.IsAmenableSubset (f ⁻¹' (B_orb.orbifold.charts i).targetSet) :=
    B_orb.isAmenableSubset_preimage_targetSet hF i
  exact ham.mono (Set.preimage_mono hi : f ⁻¹' (p ⁻¹' _) ⊆ f ⁻¹' _)

end OrbifoldBundle

/-- **Amenable category upper bound for compact smooth manifolds**: every compact Hausdorff
smooth (`C^∞`) `dim`-manifold `M` satisfies `cat_Am(M) ≤ dim + 1`. -/
theorem amenableCategory_le_finrank_add_one
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {dim : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin dim)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ M] :
    amenableCategory M ≤ ((dim + 1 : ℕ) : ℕ∞) := by
  let B_orb := OrbifoldBundle.ofSmoothManifold M dim
  refine B_orb.amenableCategory_le_dim_add_one fun _ ↦ ?_
  let : TopologicalSpace (FundamentalGroup PUnit PUnit.unit) := ⊥
  have _ : DiscreteTopology (FundamentalGroup PUnit PUnit.unit) := discreteTopology_bot _
  exact TauCeti.Amenable.hasFoelnerSets

/-! ### 5. Concrete Witnesses under Standard Lean Axioms -/

/-- **Witness (under standard Lean axioms) on `S¹`**: the complex unit circle `Circle` satisfies
`cat_Am(Circle) ≤ 2` (in fact `cat_Am(Circle) = 1`) unconditionally under standard Lean axioms,
matching `amenableCategory_le_finrank_add_one` in dimension `1`. -/
theorem amenableCategory_circle_le_two : amenableCategory Circle ≤ 2 := by
  have h1 : amenableCategory Circle ≤ 1 := by
    refine amenableCategory_le_one_of_forall_hasFoelnerSets fun x ↦ ?_
    exact ((Circle.fundamentalGroupMulEquiv x).hasFoelnerSets_iff).mpr
      TauCeti.hasFoelnerSets_multiplicative_int
  exact h1.trans (by norm_num)

/-- **Barycentric mesh shrinking on the `1`-simplex** (under standard Lean axioms): on the
`1`-simplex `⊤` over `Fin 2`, any open cover of its realization admits an iterated barycentric
subdivision pulling back every open vertex star into a cover member. -/
theorem barycentric_mesh_shrink_star_subset_simplex
    {ι : Type*} (V_cov : ι → Set (⊤ : AbstractSimplicialComplex (Fin 2)).Realization)
    (hopen : ∀ i, IsOpen (V_cov i)) (hcover : ⋃ i, V_cov i = Set.univ) :
    ∃ (W : Type) (K_m : AbstractSimplicialComplex W),
      (∀ σ ∈ K_m, σ.card ≤ 2) ∧
      ∃ p : C((⊤ : AbstractSimplicialComplex (Fin 2)).Realization,
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K_m.toPreAbstractSimplicialComplex).Realization),
        ∀ σ : TauCeti.SetLike.Face K_m.toPreAbstractSimplicialComplex,
          ∃ i : ι, p ⁻¹' (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K_m.toPreAbstractSimplicialComplex).openStarRealization σ ⊆ V_cov i :=
  barycentric_mesh_shrink_star_subset (⊤ : AbstractSimplicialComplex (Fin 2))
    (fun σ _ ↦ (Finset.card_le_univ σ).trans (by simp))
    (Homeomorph.refl _) V_cov hopen hcover

/-- **Triangulation under standard Lean axioms on `[0, 1]`**: the compact effective mirror
orbifold `EffectiveOrbifoldStructure.unitInterval` on `[0, 1]` admits a finite `1`-dimensional
triangulation by the `1`-simplex `(⊤ : AbstractSimplicialComplex (Fin 2))`. -/
theorem exists_triangulation_unitInterval_effectiveOrbifold :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V),
      (∀ σ ∈ K, σ.card ≤ 1 + 1) ∧ Nonempty (K.Realization ≃ₜ Set.Icc (0 : ℝ) 1) := by
  let K : AbstractSimplicialComplex (Fin 2) := ⊤
  let e3 : {z : Fin 2 → ℝ | (∀ v, 0 ≤ z v) ∧ ∑ v, z v = 1 ∧
      (Finsupp.equivFunOnFinite.symm z).support ∈ K.toPreAbstractSimplicialComplex} ≃ₜ
      Set.Icc (0 : ℝ) 1 :=
    { toFun z := ⟨z.1 0, z.2.1 0, by
        have hsum := z.2.2.1; rw [Fin.sum_univ_two] at hsum; linarith [z.2.1 1]⟩
      invFun t := ⟨fun i ↦ if i = 0 then t.1 else 1 - t.1,
        fun v ↦ by fin_cases v <;> [exact t.2.1; exact sub_nonneg.mpr t.2.2],
        by rw [Fin.sum_univ_two]; simp,
        by rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
             TauCeti.AbstractSimplicialComplex.mem_top_iff]
           by_cases ht : t.1 = 0
           · exact ⟨1, by simp [ht]⟩
           · exact ⟨0, by simp [ht]⟩⟩
      left_inv z := Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · rfl
        · have hsum := z.2.2.1; rw [Fin.sum_univ_two] at hsum
          change 1 - z.1 0 = z.1 1; linarith
      right_inv _ := rfl
      continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
        fin_cases i <;>
          [exact continuous_subtype_val; exact continuous_const.sub continuous_subtype_val]) _ }
  exact ⟨Fin 2, inferInstance, inferInstance, K,
    fun σ _ ↦ (Finset.card_le_univ σ).trans (by simp),
    ⟨(K.realizationHomeomorphEuclidean.trans
      K.toPreAbstractSimplicialComplex.realizationEquivCoord).trans e3⟩⟩

/-- Sharpness of `mfderiv_injective` on `SmoothOrbifoldChartEmbedding`: although `t ↦ t^3` is a
`C^∞` homeomorphism intertwining `cubicRealChart.proj` and the identity projection of
`ofOpenEuclidean Set.univ isOpen_univ`, no `SmoothOrbifoldChartEmbedding` exists between them
because the differential vanishes at `0`. -/
theorem not_exists_smoothOrbifoldChartEmbedding_cubic :
    ¬ Nonempty (SmoothOrbifoldChartEmbedding OrbifoldChart.cubicRealChart
      (OrbifoldChart.ofOpenEuclidean.{0}
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) isOpen_univ)) := by
  rintro ⟨f⟩
  let C₁ := OrbifoldChart.cubicRealChart
  let C₂ := OrbifoldChart.ofOpenEuclidean.{0}
    (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) isOpen_univ
  let f_op : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f y).1, (f y).2⟩
  let eucl10LM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)) }
  let coordToEucl1LM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id) }
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ coordToEucl1LM ((eucl10LM z) ^ 3)
  have hcomp : (Subtype.val : C₂.chartOpens → EuclideanSpace ℝ (Fin 1)) ∘ f_op =
      h ∘ (Subtype.val : C₁.chartOpens → EuclideanSpace ℝ (Fin 1)) := by
    ext y i
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p.ofLp i)
      ((OrbifoldChart.ofOpenEuclidean_proj_apply.{0} isOpen_univ (f y)).symm.trans
        ((f.proj_apply y).trans (OrbifoldChart.cubicRealChart_proj_apply y)))
  have hu : HasFDerivAt (fun t : ℝ ↦ t ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt
  have hh1 : HasFDerivAt ((fun t : ℝ ↦ t ^ 3) ∘ ⇑eucl10LM)
      ((0 : ℝ →L[ℝ] ℝ).comp eucl10LM) 0 :=
    hu.comp 0 eucl10LM.hasFDerivAt
  have hh0 : HasFDerivAt h (coordToEucl1LM.comp ((0 : ℝ →L[ℝ] ℝ).comp eucl10LM)) 0 :=
    coordToEucl1LM.hasFDerivAt.comp 0 hh1
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at hh0
  let x₀ : C₁.chartOpens :=
    ⟨0, show (0 : EuclideanSpace ℝ (Fin 1)) ∈ C₁.chartSet by
      rw [OrbifoldChart.cubicRealChart_chartSet]; trivial⟩
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x₀ := coordToEucl1LM 1
  have hv_ne : v ≠ 0 := fun hv ↦ by
    have hv0 := congrArg eucl10LM hv; change (1 : ℝ) = 0 at hv0; norm_num at hv0
  have heval (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x₀) :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) f_op x₀) u = 0 := by
    have h1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (Subtype.val ∘ f_op) x₀) u =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) f_op x₀) u :=
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply u
    rw [hcomp] at h1
    rw [← h1, TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := C₁.chartOpens) (f := h) u]
    change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) h 0) u = 0
    rw [mfderiv_eq_fderiv, hh0.fderiv]
    simp
    rfl
  exact hv_ne (f.mfderiv_injective x₀ ((heval v).trans (heval 0).symm))

/-- Compactness sharpness for `exists_triangulation_of_compact_effectiveOrbifold`: although
`EffectiveOrbifoldStructure.ofEuclidean dim` is a `dim`-dimensional effective orbifold for every
`dim`, for `dim ≠ 0` non-compact `ℝ^dim` admits no finite simplicial triangulation. -/
theorem not_exists_finite_triangulation_euclideanSpace (dim : ℕ) [NeZero dim] :
    ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V),
      (∀ σ ∈ K, σ.card ≤ dim + 1) ∧ Nonempty (K.Realization ≃ₜ EuclideanSpace ℝ (Fin dim)) := by
  rintro ⟨V, _, _, K, _, ⟨t⟩⟩
  have : CompactSpace K.toPreAbstractSimplicialComplex.realization :=
    isCompact_iff_compactSpace.mp K.toPreAbstractSimplicialComplex.isCompact_realization
  have : CompactSpace (EuclideanSpace ℝ (Fin dim)) :=
    (K.realizationHomeomorphEuclidean.symm.trans t).compactSpace
  have : Nontrivial (EuclideanSpace ℝ (Fin dim)) :=
    ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), 0, fun h ↦ by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin dim) ↦ p.ofLp ⟨0, NeZero.pos dim⟩) h
      change (1 : ℝ) = 0 at h0; norm_num at h0⟩⟩
  exact (NormedSpace.noncompactSpace (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin dim))).1
    isCompact_univ

end Geometry

end PaperLib
