/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.Disk

/-!
# Exotic Smooth Structures, Submanifold Twists, Corks, and Constellations

This module formalizes the geometric-topological foundations of exotic smooth structures and cork
twisting in dimension four directly on canonical Mathlib and Tau Ceti manifold carriers inside
`namespace PaperLib.LowDimTopology.Cork`:

1. **Exotic smooth pairs and manifold galaxies**: `PaperLib.LowDimTopology.Cork.IsExoticPair`,
   `PaperLib.LowDimTopology.Cork.SmoothAtlas`,
   `PaperLib.LowDimTopology.Cork.SmoothAtlas.Diffeomorphic`,
   `PaperLib.LowDimTopology.Cork.ManifoldGalaxy`, and homeomorphism pullback
   `PaperLib.LowDimTopology.Cork.SmoothAtlas.pullback` / `galaxyClass`
   (`pullback_diffeomorphic_iff`).
2. **Smooth codimension-0 submanifold twists**: generalizing `TauCeti.SphereSurgery`,
   `SubmanifoldTwist` requires `X'` to carry a genuine `C^∞` `(d + 1)`-manifold structure
   (`[ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X'] [IsManifold (𝓡 (d + 1)) ∞ X']`) together
   with a codimension-0 smooth embedding `exteriorOpenEmbedding` on an open neighborhood
   `exteriorOpen ⊆ X` of `submanifoldExterior (𝓡∂ (d + 1)) i` restricting to a closed embedding
   `exteriorEmbedding` on `submanifoldExterior`, and a smooth codimension-0 embedding
   `submanifoldEmbedding : SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X'` with closed range,
   glued along `∂Y` via `f`. Includes `trivialSubmanifoldTwist`, universal property (`desc`,
   `desc_unique`, `hom_ext`) via `ContinuousMap.glueClosedEmbeddings`, smooth diffeomorphism
   transport (`transDiffeomorph`), topological triviality under smooth interior extensions
   (`homeomorphOfExtends`) and smooth rigidity
   (`range_submanifoldEmbedding_eq_of_exteriorEmbedding_eq_val`).
3. **Corks, cork order, `G`-corks, `G`-effectiveness, and constellations**: in dimension four,
   `ExtendsToInterior` (`extendsToInteriorSubgroup`), `IsCork`, `HasCorkOrder`,
   `IsInfiniteOrderCork`, `IsGCork`, `IsGEffective`, and the galaxy constellation embedding
   `IsGEffective.constellationMap` / `constellation` / `subconstellation`.
4. **Concrete witnesses on the closed `4`-ball**: compactness, contractibility, smooth inclusion
   `closedBallFourSmoothEmbedding` into `ℝ⁴` (producing `closedBallFourTrivialTwist`), and the
   smooth antipodal extension on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1`.

## Main declarations

* `PaperLib.LowDimTopology.Cork.IsExoticPair`, `PaperLib.LowDimTopology.Cork.isExoticPair_iff`,
  `PaperLib.LowDimTopology.Cork.IsExoticPair.symm`,
  `PaperLib.LowDimTopology.Cork.IsExoticPair.not_refl`,
  `PaperLib.LowDimTopology.Cork.not_isExoticPair_euclidean_four`.
* `PaperLib.LowDimTopology.Cork.SmoothAtlas`,
  `PaperLib.LowDimTopology.Cork.SmoothAtlas.Diffeomorphic`,
  `PaperLib.LowDimTopology.Cork.SmoothAtlas.equivalence_diffeomorphic`,
  `PaperLib.LowDimTopology.Cork.smoothAtlasSetoid`, `PaperLib.LowDimTopology.Cork.ManifoldGalaxy`,
  `PaperLib.LowDimTopology.Cork.SmoothAtlas.pullback`,
  `PaperLib.LowDimTopology.Cork.SmoothAtlas.pullback_diffeomorphic_iff`,
  `PaperLib.LowDimTopology.Cork.SmoothAtlas.galaxyClass`.
* `PaperLib.LowDimTopology.Cork.submanifoldExterior`,
  `PaperLib.LowDimTopology.Cork.apply_boundary_mem_submanifoldExterior`,
  `PaperLib.LowDimTopology.Cork.submanifoldExteriorBoundary`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.isClosedEmbedding_submanifoldEmbedding`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.isLocalDiffeomorph_exteriorOpenEmbedding`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.range_inter_range`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.exteriorEmbedding_eq_submanifoldEmbedding_iff`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.desc`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.hom_ext`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.desc_unique`,
  `PaperLib.LowDimTopology.Cork.trivialSubmanifoldTwist`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.transDiffeomorph`,
  `PaperLib.LowDimTopology.Cork.SubmanifoldTwist.homeomorphOfExtends`,
  `SubmanifoldTwist.range_submanifoldEmbedding_eq_of_exteriorEmbedding_eq_val`.
* `PaperLib.LowDimTopology.Cork.ExtendsToInterior`,
  `PaperLib.LowDimTopology.Cork.extendsToInterior_iff`,
  `PaperLib.LowDimTopology.Cork.extendsToInterior_one`,
  `PaperLib.LowDimTopology.Cork.ExtendsToInterior.mul`,
  `PaperLib.LowDimTopology.Cork.ExtendsToInterior.inv`,
  `PaperLib.LowDimTopology.Cork.ExtendsToInterior.zpow`,
  `PaperLib.LowDimTopology.Cork.extendsToInteriorSubgroup`, `PaperLib.LowDimTopology.Cork.IsCork`,
  `PaperLib.LowDimTopology.Cork.HasCorkOrder`, `PaperLib.LowDimTopology.Cork.HasCorkOrder.eq`,
  `PaperLib.LowDimTopology.Cork.HasCorkOrder.dvd_of_extendsToInterior`,
  `PaperLib.LowDimTopology.Cork.HasCorkOrder.isCork_of_one_lt`,
  `PaperLib.LowDimTopology.Cork.IsInfiniteOrderCork`,
  `PaperLib.LowDimTopology.Cork.isInfiniteOrderCork_iff_forall_nat`,
  `PaperLib.LowDimTopology.Cork.IsInfiniteOrderCork.not_hasCorkOrder`,
  `PaperLib.LowDimTopology.Cork.IsGCork`,
  `PaperLib.LowDimTopology.Cork.IsGCork.mono`,
  `PaperLib.LowDimTopology.Cork.isGCork_zpowers_iff_isInfiniteOrderCork`,
  `PaperLib.LowDimTopology.Cork.IsGEffective`,
  `PaperLib.LowDimTopology.Cork.IsGEffective.constellationMap`,
  `PaperLib.LowDimTopology.Cork.IsGEffective.constellation`,
  `PaperLib.LowDimTopology.Cork.IsGEffective.restrict`,
  `PaperLib.LowDimTopology.Cork.IsGEffective.subconstellation`.
* `PaperLib.LowDimTopology.Cork.compactSpace_closedBall_four`,
  `PaperLib.LowDimTopology.Cork.contractibleSpace_closedBall_four`,
  `PaperLib.LowDimTopology.Cork.closedBallFourSmoothEmbedding`,
  `PaperLib.LowDimTopology.Cork.closedBallFourTrivialTwist`,
  `PaperLib.LowDimTopology.Cork.closedBallFourNegDiffeomorph`,
  `PaperLib.LowDimTopology.Cork.boundaryClosedBallFourNegDiffeomorph`,
  `PaperLib.LowDimTopology.Cork.extendsToInterior_boundaryClosedBallFourNegDiffeomorph`,
  `PaperLib.LowDimTopology.Cork.not_isCork_closedBall_four_neg`,
  `PaperLib.LowDimTopology.Cork.not_hasCorkOrder_zero`.
-/

public section

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace PaperLib.LowDimTopology.Cork

/-! ### Exotic Smooth Pairs and Manifold Galaxies -/

section ExoticAndGalaxy

universe u

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H]

/-- Two `C^∞` manifolds `X` and `X'` modelled on `I` form an **exotic smooth pair** if they are
homeomorphic yet admit no smooth diffeomorphism between them. -/
@[expose]
def IsExoticPair (I : ModelWithCorners 𝕜 E H) (X X' : Type*)
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H X'] : Prop :=
  Nonempty (X ≃ₜ X') ∧ IsEmpty (X ≃ₘ^∞⟮I, I⟯ X')

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.IsExoticPair`. -/
@[simp]
theorem isExoticPair_iff (I : ModelWithCorners 𝕜 E H) (X X' : Type*)
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H X'] :
    IsExoticPair I X X' ↔ Nonempty (X ≃ₜ X') ∧ IsEmpty (X ≃ₘ^∞⟮I, I⟯ X') := Iff.rfl

/-- Forming an exotic smooth pair is a symmetric relation. -/
theorem IsExoticPair.symm {I : ModelWithCorners 𝕜 E H} {X X' : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H X']
    (h : IsExoticPair I X X') : IsExoticPair I X' X :=
  ⟨h.1.map Homeomorph.symm, ⟨fun e ↦ h.2.false e.symm⟩⟩

/-- No smooth manifold forms an exotic pair with itself. -/
theorem IsExoticPair.not_refl (I : ModelWithCorners 𝕜 E H) (X : Type*)
    [TopologicalSpace X] [ChartedSpace H X] : ¬ IsExoticPair I X X :=
  fun h ↦ h.2.false (Diffeomorph.refl I X ∞)

/-- Non-vacuity / sharpness witness: standard `ℝ⁴` does not form an exotic pair with itself. -/
theorem not_isExoticPair_euclidean_four :
    ¬ IsExoticPair (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  IsExoticPair.not_refl (𝓡 4) (EuclideanSpace ℝ (Fin 4))

/-- A **smooth atlas** on a fixed topological space `X` for the model with corners `I`: a
charted-space atlas valued in `H` making `X` a `C^∞` manifold. -/
structure SmoothAtlas (I : ModelWithCorners 𝕜 E H) (X : Type u) [TopologicalSpace X] where
  /-- The underlying charted-space atlas on `X`. -/
  chartedSpace : ChartedSpace H X
  /-- Compatibility of the atlas with the `C^∞` pseudogroup of `I`. -/
  isManifold : let _ : ChartedSpace H X := chartedSpace; IsManifold I ∞ X

namespace SmoothAtlas

/-- Construct a `SmoothAtlas` from the ambient typeclass instances on `X`. -/
@[expose]
def ofManifold (I : ModelWithCorners 𝕜 E H) (X : Type u)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] : SmoothAtlas I X :=
  ⟨inferInstance, inferInstance⟩

variable {I : ModelWithCorners 𝕜 E H} {X : Type u} [TopologicalSpace X]

/-- Two smooth atlases on `X` are **diffeomorphic** if `X` equipped with the first atlas admits
a `C^∞` diffeomorphism to `X` equipped with the second atlas (not necessarily the identity map). -/
@[expose]
def Diffeomorphic (A₁ A₂ : SmoothAtlas I X) : Prop :=
  Nonempty (@Diffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I X _ A₁.chartedSpace X _ A₂.chartedSpace ∞)

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.SmoothAtlas.Diffeomorphic`. -/
theorem diffeomorphic_iff (A₁ A₂ : SmoothAtlas I X) :
    A₁.Diffeomorphic A₂ ↔
      Nonempty (@Diffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I X _ A₁.chartedSpace X _
        A₂.chartedSpace ∞) := Iff.rfl

/-- Every smooth atlas is diffeomorphic to itself. -/
@[refl]
theorem Diffeomorphic.refl (A : SmoothAtlas I X) : A.Diffeomorphic A :=
  let _ : ChartedSpace H X := A.chartedSpace; ⟨Diffeomorph.refl I X ∞⟩

/-- Diffeomorphism of smooth atlases is symmetric. -/
@[symm]
theorem Diffeomorphic.symm {A₁ A₂ : SmoothAtlas I X} (h : A₁.Diffeomorphic A₂) :
    A₂.Diffeomorphic A₁ :=
  h.map fun e ↦ @Diffeomorph.symm 𝕜 _ E _ _ E _ _ H _ H _ I I X _ A₁.chartedSpace X _
    A₂.chartedSpace ∞ e

/-- Diffeomorphism of smooth atlases is transitive. -/
@[trans]
theorem Diffeomorphic.trans {A₁ A₂ A₃ : SmoothAtlas I X}
    (h₁₂ : A₁.Diffeomorphic A₂) (h₂₃ : A₂.Diffeomorphic A₃) : A₁.Diffeomorphic A₃ := by
  obtain ⟨e₁₂⟩ := h₁₂; obtain ⟨e₂₃⟩ := h₂₃
  exact ⟨@Diffeomorph.trans 𝕜 _ E _ _ E _ _ E _ _ H _ H _ H _ I I I X _ A₁.chartedSpace X _
    A₂.chartedSpace X _ A₃.chartedSpace ∞ e₁₂ e₂₃⟩

variable (I X) in
/-- Diffeomorphism of smooth atlases is an equivalence relation on `SmoothAtlas I X`. -/
theorem equivalence_diffeomorphic : Equivalence (Diffeomorphic (I := I) (X := X)) :=
  ⟨Diffeomorphic.refl, Diffeomorphic.symm, Diffeomorphic.trans⟩

end SmoothAtlas

/-- The setoid of smooth atlases on `X` modulo diffeomorphism. -/
@[expose]
def smoothAtlasSetoid (I : ModelWithCorners 𝕜 E H) (X : Type u) [TopologicalSpace X] :
    Setoid (SmoothAtlas I X) where
  r := SmoothAtlas.Diffeomorphic
  iseqv := SmoothAtlas.equivalence_diffeomorphic I X

/-- The **manifold galaxy** (set of diffeomorphism classes of smooth structures) on a topological
space `X` for the model `I`. -/
abbrev ManifoldGalaxy (I : ModelWithCorners 𝕜 E H) (X : Type u) [TopologicalSpace X] : Type _ :=
  Quotient (smoothAtlasSetoid I X)

namespace SmoothAtlas

variable {I : ModelWithCorners 𝕜 E H} {X : Type u} [TopologicalSpace X]

/-- Pull back a smooth manifold structure on `Y` along a homeomorphism `e : X ≃ₜ Y` to obtain a
smooth atlas on `X`. -/
@[expose]
def pullback {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    (e : X ≃ₜ Y) : SmoothAtlas I X where
  chartedSpace := e.pullbackChartedSpace
  isManifold := Homeomorph.pullback_isManifold I ∞ e

/-- The charted space of a pulled-back smooth atlas is `Homeomorph.pullbackChartedSpace`. -/
@[simp]
theorem pullback_chartedSpace {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (e : X ≃ₜ Y) :
    (pullback (I := I) e).chartedSpace = e.pullbackChartedSpace := rfl

/-- Pulling back smooth atlases along homeomorphisms `e₁ : X ≃ₜ Y₁` and `e₂ : X ≃ₜ Y₂` produces
diffeomorphic atlases on `X` if and only if `Y₁` and `Y₂` are diffeomorphic. -/
theorem pullback_diffeomorphic_iff
    {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace H Y₁] [IsManifold I ∞ Y₁]
    {Y₂ : Type*} [TopologicalSpace Y₂] [ChartedSpace H Y₂] [IsManifold I ∞ Y₂]
    (e₁ : X ≃ₜ Y₁) (e₂ : X ≃ₜ Y₂) :
    (pullback (I := I) e₁).Diffeomorphic (pullback (I := I) e₂) ↔
      Nonempty (Y₁ ≃ₘ^∞⟮I, I⟯ Y₂) := by
  constructor
  · rintro ⟨φ⟩
    let d₁s := @Diffeomorph.symm 𝕜 _ E _ _ E _ _ H _ H _ I I X _ e₁.pullbackChartedSpace Y₁ _ _ ∞
      (e₁.pullbackDiffeomorph I ∞)
    let mid := @Diffeomorph.trans 𝕜 _ E _ _ E _ _ E _ _ H _ H _ H _ I I I Y₁ _ _ X _
      e₁.pullbackChartedSpace X _ e₂.pullbackChartedSpace ∞ d₁s φ
    exact ⟨@Diffeomorph.trans 𝕜 _ E _ _ E _ _ E _ _ H _ H _ H _ I I I Y₁ _ _ X _
      e₂.pullbackChartedSpace Y₂ _ _ ∞ mid (e₂.pullbackDiffeomorph I ∞)⟩
  · rintro ⟨ψ⟩
    let d₂s := @Diffeomorph.symm 𝕜 _ E _ _ E _ _ H _ H _ I I X _ e₂.pullbackChartedSpace Y₂ _ _ ∞
      (e₂.pullbackDiffeomorph I ∞)
    let mid := @Diffeomorph.trans 𝕜 _ E _ _ E _ _ E _ _ H _ H _ H _ I I I X _
      e₁.pullbackChartedSpace Y₁ _ _ Y₂ _ _ ∞ (e₁.pullbackDiffeomorph I ∞) ψ
    exact ⟨@Diffeomorph.trans 𝕜 _ E _ _ E _ _ E _ _ H _ H _ H _ I I I X _
      e₁.pullbackChartedSpace Y₂ _ _ X _ e₂.pullbackChartedSpace ∞ mid d₂s⟩

/-- The class in `ManifoldGalaxy I X` induced by a smooth manifold `Y` via a homeomorphism
`e : X ≃ₜ Y`. -/
@[expose]
def galaxyClass {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    (e : X ≃ₜ Y) : ManifoldGalaxy I X :=
  Quotient.mk (smoothAtlasSetoid I X) (pullback (I := I) e)

/-- Two smooth manifolds homeomorphic to `X` define the same class in `ManifoldGalaxy I X`
precisely when they are diffeomorphic. -/
theorem galaxyClass_eq_iff
    {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace H Y₁] [IsManifold I ∞ Y₁]
    {Y₂ : Type*} [TopologicalSpace Y₂] [ChartedSpace H Y₂] [IsManifold I ∞ Y₂]
    (e₁ : X ≃ₜ Y₁) (e₂ : X ≃ₜ Y₂) :
    galaxyClass (I := I) e₁ = galaxyClass (I := I) e₂ ↔
      Nonempty (Y₁ ≃ₘ^∞⟮I, I⟯ Y₂) := by
  rw [galaxyClass, galaxyClass, Quotient.eq]
  exact pullback_diffeomorphic_iff e₁ e₂

/-- The galaxy class of a smooth manifold `Y` homeomorphic to `X` does not depend on the choice
of homeomorphism `X ≃ₜ Y`. -/
theorem galaxyClass_eq_of_homeomorph
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    (e₁ e₂ : X ≃ₜ Y) :
    galaxyClass (I := I) e₁ = galaxyClass (I := I) e₂ :=
  (galaxyClass_eq_iff e₁ e₂).mpr ⟨Diffeomorph.refl I Y ∞⟩

/-- The standard atlas on `EuclideanSpace ℝ (Fin 4)` witnesses nonemptiness of its manifold
galaxy. -/
theorem nonempty_manifoldGalaxy_euclidean_four :
    Nonempty (ManifoldGalaxy (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  ⟨galaxyClass (I := 𝓡 4) (Homeomorph.refl (EuclideanSpace ℝ (Fin 4)))⟩

end SmoothAtlas

end ExoticAndGalaxy

/-! ### Codimension-0 Submanifold Twists -/

section SubmanifoldTwist

section Exterior

variable {X Y F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] [TopologicalSpace Y] [ChartedSpace H' Y]

/-- The **exterior** of an embedded manifold with boundary `i : Y → X` modelled on `Ibdry`: the
complement in `X` of the image of the manifold interior of `Y`. -/
@[expose]
def submanifoldExterior (Ibdry : ModelWithCorners ℝ F H') (i : Y → X) : Set X :=
  (i '' {y : Y | Ibdry.IsInteriorPoint y})ᶜ

/-- A point lies in the submanifold exterior precisely when it does not lie in the image of the
manifold interior. -/
@[simp]
theorem mem_submanifoldExterior (Ibdry : ModelWithCorners ℝ F H') {i : Y → X} {x : X} :
    x ∈ submanifoldExterior Ibdry i ↔ x ∉ i '' {y : Y | Ibdry.IsInteriorPoint y} :=
  Iff.rfl

/-- For an injective map `i : Y → X`, every boundary point of `Y` maps into the submanifold
exterior. -/
theorem apply_boundary_mem_submanifoldExterior {Ibdry : ModelWithCorners ℝ F H'} {i : Y → X}
    (hi : Function.Injective i) (q : Ibdry.boundary Y) :
    i q.1 ∈ submanifoldExterior Ibdry i := by
  rintro ⟨y, hy, hyq⟩
  rw [hi hyq] at hy
  exact (Ibdry.isBoundaryPoint_iff_not_isInteriorPoint q.1).mp q.2 hy

/-- The canonical inclusion of the boundary `∂Y` into the submanifold exterior of an injective
map `i : Y → X`. -/
@[expose]
def submanifoldExteriorBoundary {Ibdry : ModelWithCorners ℝ F H'} {i : Y → X}
    (hi : Function.Injective i) (q : Ibdry.boundary Y) : submanifoldExterior Ibdry i :=
  ⟨i q.1, apply_boundary_mem_submanifoldExterior hi q⟩

/-- The underlying point in `X` of `submanifoldExteriorBoundary hi q` is `i q.1`. -/
@[simp]
theorem coe_submanifoldExteriorBoundary {Ibdry : ModelWithCorners ℝ F H'} {i : Y → X}
    (hi : Function.Injective i) (q : Ibdry.boundary Y) :
    (submanifoldExteriorBoundary hi q : X) = i q.1 :=
  rfl

/-- The boundary inclusion into the submanifold exterior is continuous whenever `i` is. -/
@[continuity, fun_prop]
theorem continuous_submanifoldExteriorBoundary [TopologicalSpace X]
    (Ibdry : ModelWithCorners ℝ F H') {i : Y → X} (hi : Function.Injective i)
    (hcont : Continuous i) :
    Continuous (submanifoldExteriorBoundary (Ibdry := Ibdry) hi) :=
  (hcont.comp continuous_subtype_val).subtype_mk _

/-- For an injective map `i : Y → X`, a point of `Y` maps into the submanifold exterior if and
only if it is a boundary point of `Y`. -/
theorem apply_mem_submanifoldExterior_iff {Ibdry : ModelWithCorners ℝ F H'} {i : Y → X}
    (hi : Function.Injective i) {y : Y} :
    i y ∈ submanifoldExterior Ibdry i ↔ y ∈ Ibdry.boundary Y := by
  constructor
  · intro h
    refine (Ibdry.isBoundaryPoint_iff_not_isInteriorPoint y).mpr fun hy ↦ h ?_
    exact ⟨y, hy, rfl⟩
  · intro h
    rintro ⟨y', hy', hy'y⟩
    rw [hi hy'y] at hy'
    exact (Ibdry.isBoundaryPoint_iff_not_isInteriorPoint y).mp h hy'

/-- The exterior and the image of `i` cover the ambient space `X`. -/
theorem submanifoldExterior_union_range (Ibdry : ModelWithCorners ℝ F H') (i : Y → X) :
    submanifoldExterior Ibdry i ∪ range i = univ := by
  ext x
  simp only [mem_union, mem_submanifoldExterior, mem_univ, iff_true]
  by_cases hx : x ∈ i '' {y : Y | Ibdry.IsInteriorPoint y}
  · rcases hx with ⟨y, -, rfl⟩
    exact Or.inr ⟨y, rfl⟩
  · exact Or.inl hx

end Exterior

section TwistStruct

universe u v w

variable {d : ℕ}
  {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d + 1)) Y]

/-- A **smooth codimension-0 submanifold twist** along a smooth embedding
`i : SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X` and a boundary self-diffeomorphism
`f : (𝓡∂ (d + 1)).boundary Y ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (𝓡∂ (d + 1)).boundary Y`, recorded intrinsically
inside the smooth `(d + 1)`-manifold `X'`: a codimension-0 smooth embedding `exteriorOpenEmbedding`
extending `exteriorEmbedding` to an open neighborhood `exteriorOpen ⊆ X` of `E(i)`, and a smooth
codimension-0 embedding `submanifoldEmbedding : SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X'`
with closed range, whose ranges cover `X'` and meet strictly along `∂Y`, identifying the exterior
boundary point `q` with `f q` in `Y`. -/
structure SubmanifoldTwist [IsManifold (𝓡 (d + 1)) ∞ X]
    (i : TauCeti.SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X)
    (f : (𝓡∂ (d + 1)).boundary Y ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (𝓡∂ (d + 1)).boundary Y)
    (X' : Type w) [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X']
    [IsManifold (𝓡 (d + 1)) ∞ X'] where
  /-- An open neighborhood in `X` of the submanifold exterior
  `submanifoldExterior (𝓡∂ (d + 1)) i`. -/
  exteriorOpen : TopologicalSpace.Opens X
  /-- The submanifold exterior is contained in `exteriorOpen`. -/
  submanifoldExterior_subset_exteriorOpen :
    submanifoldExterior (𝓡∂ (d + 1)) i ⊆ exteriorOpen
  /-- A codimension-`0` smooth embedding extending the exterior embedding to `exteriorOpen`. -/
  exteriorOpenEmbedding :
    TauCeti.SmoothEmbedding (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ exteriorOpen X'
  /-- The closed topological embedding of the submanifold exterior into the twisted space `X'`. -/
  exteriorEmbedding : submanifoldExterior (𝓡∂ (d + 1)) i → X'
  /-- `exteriorEmbedding` is a closed topological embedding. -/
  isClosedEmbedding_exteriorEmbedding : IsClosedEmbedding exteriorEmbedding
  /-- `exteriorEmbedding` is the restriction of `exteriorOpenEmbedding` to the exterior. -/
  exteriorOpenEmbedding_apply (x : submanifoldExterior (𝓡∂ (d + 1)) i) :
    exteriorOpenEmbedding ⟨x.1, submanifoldExterior_subset_exteriorOpen x.2⟩ = exteriorEmbedding x
  /-- The smooth codimension-`0` embedding of the reglued submanifold `Y` into `X'`. -/
  submanifoldEmbedding : TauCeti.SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X'
  /-- The range of `submanifoldEmbedding` is closed in `X'`. -/
  isClosed_range_submanifoldEmbedding : IsClosed (range submanifoldEmbedding)
  /-- Gluing law: boundary point `q` of the exterior is identified with `f q` in `Y`. -/
  exteriorEmbedding_boundary (q : (𝓡∂ (d + 1)).boundary Y) :
    exteriorEmbedding (submanifoldExteriorBoundary i.isEmbedding.injective q) =
      submanifoldEmbedding (f q).1
  /-- The exterior and the reglued submanifold cover `X'`. -/
  range_union_range : range exteriorEmbedding ∪ range submanifoldEmbedding = univ
  /-- The two pieces meet only along the boundary of `Y`. -/
  range_inter_range_subset :
    range exteriorEmbedding ∩ range submanifoldEmbedding ⊆
      range (fun q : (𝓡∂ (d + 1)).boundary Y ↦ submanifoldEmbedding q.1)

/-- The untwisted smooth decomposition of `X` along a smoothly embedded submanifold `i : Y ↪ X`
with closed exterior and closed range. -/
@[expose]
def trivialSubmanifoldTwist [IsManifold (𝓡 (d + 1)) ∞ X]
    (i : TauCeti.SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X)
    (hclosedE : IsClosed (submanifoldExterior (𝓡∂ (d + 1)) i))
    (hclosedY : IsClosed (range i)) : SubmanifoldTwist i 1 X where
  exteriorOpen := ⊤
  submanifoldExterior_subset_exteriorOpen _ _ := trivial
  exteriorOpenEmbedding := TauCeti.SmoothEmbedding.ofOpens (I := 𝓡 (d + 1)) (n := ∞) ⊤
  exteriorEmbedding := Subtype.val
  isClosedEmbedding_exteriorEmbedding := hclosedE.isClosedEmbedding_subtypeVal
  exteriorOpenEmbedding_apply x := TauCeti.SmoothEmbedding.ofOpens_apply ⊤ ⟨x.1, trivial⟩
  submanifoldEmbedding := i
  isClosed_range_submanifoldEmbedding := hclosedY
  exteriorEmbedding_boundary _ := rfl
  range_union_range := by
    rw [Subtype.range_coe_subtype]
    exact submanifoldExterior_union_range (𝓡∂ (d + 1)) i
  range_inter_range_subset := by
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    exact ⟨⟨y, (apply_mem_submanifoldExterior_iff i.isEmbedding.injective).mp (hy ▸ x.2)⟩, hy⟩

namespace SubmanifoldTwist

attribute [simp] exteriorEmbedding_boundary

variable [IsManifold (𝓡 (d + 1)) ∞ X]
  {i : TauCeti.SmoothEmbedding (𝓡∂ (d + 1)) (𝓡 (d + 1)) ∞ Y X}
  {f : (𝓡∂ (d + 1)).boundary Y ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (𝓡∂ (d + 1)).boundary Y}
  {X' : Type w} [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X']
  [IsManifold (𝓡 (d + 1)) ∞ X']

/-- `T.submanifoldEmbedding` is a closed topological embedding into `X'`. -/
theorem isClosedEmbedding_submanifoldEmbedding (T : SubmanifoldTwist i f X') :
    IsClosedEmbedding T.submanifoldEmbedding :=
  ⟨T.submanifoldEmbedding.isEmbedding, T.isClosed_range_submanifoldEmbedding⟩

/-- `T.exteriorOpenEmbedding` is a `C^∞` local diffeomorphism from `T.exteriorOpen` into `X'`. -/
theorem isLocalDiffeomorph_exteriorOpenEmbedding (T : SubmanifoldTwist i f X') :
    IsLocalDiffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ T.exteriorOpenEmbedding :=
  T.exteriorOpenEmbedding.isLocalDiffeomorph rfl (by simp)

/-- **The two pieces of a submanifold twist meet exactly along the boundary of `Y`.** -/
theorem range_inter_range (T : SubmanifoldTwist i f X') :
    range T.exteriorEmbedding ∩ range T.submanifoldEmbedding =
      range (fun q : (𝓡∂ (d + 1)).boundary Y ↦ T.submanifoldEmbedding q.1) := by
  refine T.range_inter_range_subset.antisymm ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨⟨submanifoldExteriorBoundary i.isEmbedding.injective (f.symm q), ?_⟩, mem_range_self _⟩
  simp

/-- An exterior point and a submanifold point agree in the twisted space precisely when they are
corresponding boundary points under the twisting diffeomorphism `f`. -/
theorem exteriorEmbedding_eq_submanifoldEmbedding_iff (T : SubmanifoldTwist i f X')
    {x : submanifoldExterior (𝓡∂ (d + 1)) i} {y : Y} :
    T.exteriorEmbedding x = T.submanifoldEmbedding y ↔
      ∃ q : (𝓡∂ (d + 1)).boundary Y,
        y = (f q).1 ∧ x = submanifoldExteriorBoundary i.isEmbedding.injective q := by
  constructor
  · intro hxy
    obtain ⟨q₀, hq₀⟩ := T.range_inter_range_subset ⟨⟨x, hxy⟩, ⟨y, rfl⟩⟩
    have hy : q₀.1 = y := T.submanifoldEmbedding.isEmbedding.injective hq₀
    refine ⟨f.symm q₀, by simp [hy], T.isClosedEmbedding_exteriorEmbedding.injective ?_⟩
    rw [hxy, T.exteriorEmbedding_boundary, Diffeomorph.apply_symm_apply, hy]
  · rintro ⟨q, rfl, rfl⟩
    exact T.exteriorEmbedding_boundary q

section Desc

variable {Z : Type*} [TopologicalSpace Z]

/-- **Universal property of a submanifold twist**: continuous maps `a` on the exterior and `b` on
`Y` satisfying `a (∂_E q) = b (f q)` descend to a continuous map on `X'`. -/
@[expose]
def desc (T : SubmanifoldTwist i f X')
    (a : C(submanifoldExterior (𝓡∂ (d + 1)) i, Z)) (b : C(Y, Z))
    (hab : ∀ q : (𝓡∂ (d + 1)).boundary Y,
      a (submanifoldExteriorBoundary i.isEmbedding.injective q) = b (f q).1) :
    C(X', Z) :=
  ContinuousMap.glueClosedEmbeddings a b T.isClosedEmbedding_exteriorEmbedding
    T.isClosedEmbedding_submanifoldEmbedding T.range_union_range fun _ _ hxy ↦ by
      obtain ⟨q, rfl, rfl⟩ := T.exteriorEmbedding_eq_submanifoldEmbedding_iff.1 hxy
      exact hab q

/-- The descended map restricts to `a` on the exterior. -/
@[simp]
theorem desc_exteriorEmbedding (T : SubmanifoldTwist i f X')
    (a : C(submanifoldExterior (𝓡∂ (d + 1)) i, Z)) (b : C(Y, Z))
    (hab : ∀ q : (𝓡∂ (d + 1)).boundary Y,
      a (submanifoldExteriorBoundary i.isEmbedding.injective q) = b (f q).1)
    (x : submanifoldExterior (𝓡∂ (d + 1)) i) :
    T.desc a b hab (T.exteriorEmbedding x) = a x :=
  ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ x

/-- The descended map restricts to `b` on the reglued submanifold `Y`. -/
@[simp]
theorem desc_submanifoldEmbedding (T : SubmanifoldTwist i f X')
    (a : C(submanifoldExterior (𝓡∂ (d + 1)) i, Z)) (b : C(Y, Z))
    (hab : ∀ q : (𝓡∂ (d + 1)).boundary Y,
      a (submanifoldExteriorBoundary i.isEmbedding.injective q) = b (f q).1)
    (y : Y) :
    T.desc a b hab (T.submanifoldEmbedding y) = b y :=
  ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ y

/-- Continuous maps out of a submanifold twist are determined by their restrictions to the two
closed pieces. -/
theorem hom_ext (T : SubmanifoldTwist i f X') {g₁ g₂ : C(X', Z)}
    (hE : ∀ x, g₁ (T.exteriorEmbedding x) = g₂ (T.exteriorEmbedding x))
    (hY : ∀ y, g₁ (T.submanifoldEmbedding y) = g₂ (T.submanifoldEmbedding y)) : g₁ = g₂ :=
  ContinuousMap.ext_of_range_union_range T.range_union_range hE hY

/-- **Uniqueness of the descended map**: any continuous map on `X'` restricting to `a` on the
exterior and `b` on `Y` equals `T.desc a b hab`. -/
theorem desc_unique (T : SubmanifoldTwist i f X')
    {a : C(submanifoldExterior (𝓡∂ (d + 1)) i, Z)} {b : C(Y, Z)}
    (hab : ∀ q : (𝓡∂ (d + 1)).boundary Y,
      a (submanifoldExteriorBoundary i.isEmbedding.injective q) = b (f q).1)
    {g : C(X', Z)} (hE : ∀ x, g (T.exteriorEmbedding x) = a x)
    (hY : ∀ y, g (T.submanifoldEmbedding y) = b y) : g = T.desc a b hab :=
  ContinuousMap.eq_glueClosedEmbeddings hE hY

end Desc

/-- Transport a smooth submanifold twist along a `C^∞` diffeomorphism `e : X' ≃ₘ^∞ X''`. -/
@[expose]
def transDiffeomorph (T : SubmanifoldTwist i f X') {X'' : Type*} [TopologicalSpace X'']
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X''] [IsManifold (𝓡 (d + 1)) ∞ X'']
    (e : X' ≃ₘ^∞⟮𝓡 (d + 1), 𝓡 (d + 1)⟯ X'') : SubmanifoldTwist i f X'' where
  exteriorOpen := T.exteriorOpen
  submanifoldExterior_subset_exteriorOpen := T.submanifoldExterior_subset_exteriorOpen
  exteriorOpenEmbedding := T.exteriorOpenEmbedding.transDiffeomorph e
  exteriorEmbedding := e ∘ T.exteriorEmbedding
  isClosedEmbedding_exteriorEmbedding :=
    e.toHomeomorph.isClosedEmbedding.comp T.isClosedEmbedding_exteriorEmbedding
  exteriorOpenEmbedding_apply x := by
    rw [TauCeti.SmoothEmbedding.transDiffeomorph_apply, T.exteriorOpenEmbedding_apply x]
    rfl
  submanifoldEmbedding := T.submanifoldEmbedding.transDiffeomorph e
  isClosed_range_submanifoldEmbedding := by
    rw [TauCeti.SmoothEmbedding.range_transDiffeomorph]
    exact e.toHomeomorph.isClosed_image.mpr T.isClosed_range_submanifoldEmbedding
  exteriorEmbedding_boundary q := by
    rw [Function.comp_apply, TauCeti.SmoothEmbedding.transDiffeomorph_apply,
      T.exteriorEmbedding_boundary]
  range_union_range := by
    rw [TauCeti.SmoothEmbedding.coe_transDiffeomorph, range_comp, range_comp, ← image_union,
      T.range_union_range, image_univ]
    exact e.toHomeomorph.range_coe
  range_inter_range_subset := by
    rintro z ⟨⟨w₁, rfl⟩, ⟨w₂, hw₂⟩⟩
    rw [TauCeti.SmoothEmbedding.transDiffeomorph_apply] at hw₂
    have hweq : T.submanifoldEmbedding w₂ = T.exteriorEmbedding w₁ := e.injective hw₂
    obtain ⟨q, hq⟩ := T.range_inter_range_subset ⟨⟨w₁, rfl⟩, ⟨w₂, hweq⟩⟩
    exact ⟨q, by
      dsimp only at hq ⊢
      rw [TauCeti.SmoothEmbedding.transDiffeomorph_apply, hq]
      rfl⟩

/-- The exterior open embedding of a transported twist is the composite with `e`. -/
@[simp]
theorem transDiffeomorph_exteriorOpenEmbedding (T : SubmanifoldTwist i f X') {X'' : Type*}
    [TopologicalSpace X''] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X'']
    [IsManifold (𝓡 (d + 1)) ∞ X''] (e : X' ≃ₘ^∞⟮𝓡 (d + 1), 𝓡 (d + 1)⟯ X'') :
    (T.transDiffeomorph e).exteriorOpenEmbedding =
      T.exteriorOpenEmbedding.transDiffeomorph e :=
  rfl

/-- The exterior embedding of a transported twist is the composite with `e`. -/
@[simp]
theorem transDiffeomorph_exteriorEmbedding (T : SubmanifoldTwist i f X') {X'' : Type*}
    [TopologicalSpace X''] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X'']
    [IsManifold (𝓡 (d + 1)) ∞ X''] (e : X' ≃ₘ^∞⟮𝓡 (d + 1), 𝓡 (d + 1)⟯ X'') :
    (T.transDiffeomorph e).exteriorEmbedding = e ∘ T.exteriorEmbedding := rfl

/-- The submanifold embedding of a transported twist is the composite with `e`. -/
@[simp]
theorem transDiffeomorph_submanifoldEmbedding (T : SubmanifoldTwist i f X') {X'' : Type*}
    [TopologicalSpace X''] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X'']
    [IsManifold (𝓡 (d + 1)) ∞ X''] (e : X' ≃ₘ^∞⟮𝓡 (d + 1), 𝓡 (d + 1)⟯ X'') :
    (T.transDiffeomorph e).submanifoldEmbedding =
      T.submanifoldEmbedding.transDiffeomorph e := rfl

/-- **Triviality up to homeomorphism when the twist extends smoothly to the interior**: if `f`
extends to a self-diffeomorphism `F : Y ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ Y` and both the exterior
and `range i` are closed in `X`, then the twisted space `X'` is homeomorphic to `X`. -/
theorem homeomorphOfExtends (T : SubmanifoldTwist i f X')
    (hclosedE : IsClosed (submanifoldExterior (𝓡∂ (d + 1)) i))
    (hclosedY : IsClosed (range i))
    (hF : ∃ F : Y ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ Y,
      ∀ q : (𝓡∂ (d + 1)).boundary Y, F q.1 = (f q).1) :
    Nonempty (X' ≃ₜ X) := by
  obtain ⟨F, hFq⟩ := hF
  have hFsymm : ∀ q : (𝓡∂ (d + 1)).boundary Y, F.symm (f q).1 = q.1 := fun q ↦ by
    rw [← hFq q, F.symm_apply_apply]
  have hiE : IsClosedEmbedding (Subtype.val : submanifoldExterior (𝓡∂ (d + 1)) i → X) :=
    hclosedE.isClosedEmbedding_subtypeVal
  have hiY : IsClosedEmbedding (i : Y → X) := ⟨i.isEmbedding, hclosedY⟩
  have hcov : range (Subtype.val : submanifoldExterior (𝓡∂ (d + 1)) i → X) ∪ range i = univ := by
    rw [Subtype.range_coe_subtype]
    exact submanifoldExterior_union_range (𝓡∂ (d + 1)) i
  let fwdE : C(submanifoldExterior (𝓡∂ (d + 1)) i, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let fwdY : C(Y, X) := ⟨fun y ↦ i (F.symm y), i.isEmbedding.continuous.comp F.symm.continuous⟩
  have hfwd_agree : ∀ q : (𝓡∂ (d + 1)).boundary Y,
      fwdE (submanifoldExteriorBoundary i.isEmbedding.injective q) = fwdY (f q).1 := fun q ↦ by
    change i q.1 = i (F.symm (f q).1)
    rw [hFsymm q]
  let fwd : C(X', X) := T.desc fwdE fwdY hfwd_agree
  let bwdE : C(submanifoldExterior (𝓡∂ (d + 1)) i, X') :=
    ⟨T.exteriorEmbedding, T.isClosedEmbedding_exteriorEmbedding.continuous⟩
  let bwdY : C(Y, X') :=
    ⟨fun y ↦ T.submanifoldEmbedding (F y),
      T.submanifoldEmbedding.isEmbedding.continuous.comp F.continuous⟩
  have hbwd_agree : ∀ (x : submanifoldExterior (𝓡∂ (d + 1)) i) (y : Y),
      x.1 = i y → bwdE x = bwdY y := fun x y hxy ↦ by
    have hyB : y ∈ (𝓡∂ (d + 1)).boundary Y :=
      (apply_mem_submanifoldExterior_iff i.isEmbedding.injective).mp (hxy ▸ x.2)
    let q : (𝓡∂ (d + 1)).boundary Y := ⟨y, hyB⟩
    have hx : x = submanifoldExteriorBoundary i.isEmbedding.injective q := Subtype.ext hxy
    change T.exteriorEmbedding x = T.submanifoldEmbedding (F y)
    rw [hx, T.exteriorEmbedding_boundary q, hFq q]
  let bwd : C(X, X') := ContinuousMap.glueClosedEmbeddings bwdE bwdY hiE hiY hcov hbwd_agree
  have hfwdE : ∀ x, fwd (T.exteriorEmbedding x) = x.1 :=
    T.desc_exteriorEmbedding fwdE fwdY hfwd_agree
  have hfwdY : ∀ y, fwd (T.submanifoldEmbedding y) = i (F.symm y) :=
    T.desc_submanifoldEmbedding fwdE fwdY hfwd_agree
  have hbwdE : ∀ x : submanifoldExterior (𝓡∂ (d + 1)) i, bwd x.1 = T.exteriorEmbedding x :=
    ContinuousMap.glueClosedEmbeddings_apply_left bwdE bwdY hiE hiY hcov hbwd_agree
  have hbwdY : ∀ y : Y, bwd (i y) = T.submanifoldEmbedding (F y) :=
    ContinuousMap.glueClosedEmbeddings_apply_right bwdE bwdY hiE hiY hcov hbwd_agree
  have hleft : ∀ x' : X', bwd (fwd x') = x' := fun x' ↦
    congrArg (fun g : C(X', X') ↦ g x') <|
      T.hom_ext (g₁ := bwd.comp fwd) (g₂ := ContinuousMap.id X')
        (fun x ↦ by change bwd (fwd (T.exteriorEmbedding x)) = _; rw [hfwdE, hbwdE]; rfl)
        (fun y ↦ by
          change bwd (fwd (T.submanifoldEmbedding y)) = _
          rw [hfwdY, hbwdY, F.apply_symm_apply]; rfl)
  have hright : ∀ x : X, fwd (bwd x) = x := fun x ↦
    congrArg (fun g : C(X, X) ↦ g x) <|
      ContinuousMap.ext_of_range_union_range (f := fwd.comp bwd) (g := ContinuousMap.id X) hcov
        (fun x ↦ by change fwd (bwd x.1) = _; rw [hbwdE, hfwdE]; rfl)
        (fun y ↦ by
          change fwd (bwd (i y)) = _
          rw [hbwdY, hfwdY, F.symm_apply_apply]; rfl)
  exact ⟨⟨fwd, bwd, hleft, hright⟩, fwd.continuous, bwd.continuous⟩

/-- **Smooth-rigidity range identity**: if a submanifold twist `T : SubmanifoldTwist i f X` fixes
the exterior `E(i)` identically (`T.exteriorEmbedding = Subtype.val`), then the reglued smooth
embedding `T.submanifoldEmbedding` has the exact same image as `i`. -/
theorem range_submanifoldEmbedding_eq_of_exteriorEmbedding_eq_val
    (T : SubmanifoldTwist i f X) (hval : ∀ x : submanifoldExterior (𝓡∂ (d + 1)) i,
      T.exteriorEmbedding x = x.1) :
    range T.submanifoldEmbedding = range i := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : (𝓡∂ (d + 1)).IsBoundaryPoint y
    · let q : (𝓡∂ (d + 1)).boundary Y := ⟨f.symm ⟨y, hy⟩, (f.symm ⟨y, hy⟩).2⟩
      have hbd : T.exteriorEmbedding (submanifoldExteriorBoundary i.isEmbedding.injective q) =
          T.submanifoldEmbedding y := by
        simp [q]
      rw [hval] at hbd
      exact ⟨q.1, hbd⟩
    · have hyInt : (𝓡∂ (d + 1)).IsInteriorPoint y :=
        ((𝓡∂ (d + 1)).isBoundaryPoint_iff_not_isInteriorPoint y).not_left.mp hy
      by_contra hnot
      have hmem : T.submanifoldEmbedding y ∈ submanifoldExterior (𝓡∂ (d + 1)) i := by
        intro ⟨y', _, hy'⟩
        exact hnot ⟨y', hy'⟩
      have hEq : T.exteriorEmbedding ⟨T.submanifoldEmbedding y, hmem⟩ =
          T.submanifoldEmbedding y := hval _
      rcases T.exteriorEmbedding_eq_submanifoldEmbedding_iff.mp hEq with ⟨q, hq, _⟩
      have hbd' : (𝓡∂ (d + 1)).IsBoundaryPoint y := hq ▸ (f q).2
      exact hy hbd'
  · rintro ⟨y, rfl⟩
    by_cases hy : (𝓡∂ (d + 1)).IsBoundaryPoint y
    · let q : (𝓡∂ (d + 1)).boundary Y := ⟨y, hy⟩
      have hbd := T.exteriorEmbedding_boundary q
      rw [hval] at hbd
      exact ⟨(f q).1, hbd.symm⟩
    · have hyInt : (𝓡∂ (d + 1)).IsInteriorPoint y :=
        ((𝓡∂ (d + 1)).isBoundaryPoint_iff_not_isInteriorPoint y).not_left.mp hy
      have hnotE : i y ∉ range T.exteriorEmbedding := by
        rintro ⟨x, hx⟩
        rw [hval] at hx
        exact (apply_boundary_mem_submanifoldExterior i.isEmbedding.injective
          ⟨y, (apply_mem_submanifoldExterior_iff i.isEmbedding.injective).mp (hx ▸ x.2)⟩)
          ⟨y, hyInt, rfl⟩
      have huniv : i y ∈ range T.exteriorEmbedding ∪ range T.submanifoldEmbedding := by
        rw [T.range_union_range]; trivial
      exact huniv.resolve_left hnotE

end SubmanifoldTwist

end TwistStruct

end SubmanifoldTwist

/-! ### Corks, Cork Order, G-Corks, G-Effectiveness, and Constellations -/

section CorkTheory

universe u

section BoundaryTheory

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]

/-- A boundary self-diffeomorphism `f` of a smooth `4`-manifold with boundary `Y` **extends to the
interior** if it is the boundary restriction of a smooth self-diffeomorphism `F` of `Y`. -/
@[expose]
def ExtendsToInterior (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) : Prop :=
  ∃ F : Y ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Y, ∀ q : (𝓡∂ 4).boundary Y, F q.1 = (f q).1

/-- Definitional characterization of `PaperLib.LowDimTopology.Cork.ExtendsToInterior`. -/
theorem extendsToInterior_iff (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) :
    ExtendsToInterior f ↔
      ∃ F : Y ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Y, ∀ q : (𝓡∂ 4).boundary Y, F q.1 = (f q).1 := Iff.rfl

/-- The identity boundary diffeomorphism extends to the interior via `Diffeomorph.refl`. -/
@[simp]
theorem extendsToInterior_one :
    ExtendsToInterior (1 : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) := ⟨1, fun _ ↦ rfl⟩

/-- Boundary diffeomorphisms extending to the interior are closed under composition. -/
theorem ExtendsToInterior.mul {f g : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (hf : ExtendsToInterior f) (hg : ExtendsToInterior g) : ExtendsToInterior (f * g) := by
  obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
  refine ⟨F * G, fun q ↦ ?_⟩
  simp only [Diffeomorph.mul_apply, hG q, hF (g q)]

/-- Boundary diffeomorphisms extending to the interior are closed under inversion. -/
theorem ExtendsToInterior.inv {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (hf : ExtendsToInterior f) : ExtendsToInterior f⁻¹ := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨F⁻¹, fun q ↦ ?_⟩
  have h1 : F (f⁻¹ q).1 = q.1 := by simpa [Diffeomorph.inv_apply] using hF (f⁻¹ q)
  simpa [Diffeomorph.inv_apply] using (congrArg F.symm h1).symm

variable (Y) in
/-- The subgroup of boundary self-diffeomorphisms of `Y` that extend smoothly to `Y`. -/
@[expose]
def extendsToInteriorSubgroup :
    Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) where
  carrier := {f | ExtendsToInterior f}
  mul_mem' := ExtendsToInterior.mul
  one_mem' := extendsToInterior_one
  inv_mem' := ExtendsToInterior.inv

/-- Membership in `PaperLib.LowDimTopology.Cork.extendsToInteriorSubgroup Y` is
`ExtendsToInterior`. -/
@[simp]
theorem mem_extendsToInteriorSubgroup (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) :
    f ∈ extendsToInteriorSubgroup Y ↔ ExtendsToInterior f := Iff.rfl

/-- Natural powers of a boundary diffeomorphism extending to the interior also extend. -/
theorem ExtendsToInterior.pow {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (hf : ExtendsToInterior f) (n : ℕ) : ExtendsToInterior (f ^ n) :=
  (extendsToInteriorSubgroup Y).pow_mem hf n

/-- Integer powers of a boundary diffeomorphism extending to the interior also extend. -/
theorem ExtendsToInterior.zpow {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (hf : ExtendsToInterior f) (n : ℤ) : ExtendsToInterior (f ^ n) :=
  (extendsToInteriorSubgroup Y).zpow_mem hf n

/-- A **cork** is a compact contractible smooth `4`-manifold `Y` with boundary together with a
smooth self-diffeomorphism `f` of `∂Y` that does not extend to a self-diffeomorphism of `Y`. -/
@[expose]
def IsCork (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) : Prop :=
  CompactSpace Y ∧ ContractibleSpace Y ∧ ¬ ExtendsToInterior f

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.IsCork`. -/
theorem isCork_iff (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) :
    IsCork f ↔ CompactSpace Y ∧ ContractibleSpace Y ∧ ¬ ExtendsToInterior f := Iff.rfl

/-- Smooth diffeomorphism non-loophole: no smooth boundary-preserving diffeomorphism
`F : Y ≃ₘ^∞ Y` can exist for a cork `(Y, f)`. -/
theorem not_isCork_of_exists_diffeomorph
    {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (h : ∃ F : Y ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Y, ∀ q : (𝓡∂ 4).boundary Y, F q.1 = (f q).1) :
    ¬ IsCork f := fun hcork ↦ hcork.2.2 h

/-- A cork `(Y, f)` **has cork order `n`** if `Y` is compact and contractible, `n` is positive,
`f ^ n` extends smoothly over `Y`, and no smaller positive power `f ^ k` (`0 < k < n`) extends. -/
@[expose]
def HasCorkOrder (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) (n : ℕ) : Prop :=
  CompactSpace Y ∧ ContractibleSpace Y ∧ 0 < n ∧
    ExtendsToInterior (f ^ n) ∧ ∀ k : ℕ, 0 < k → k < n → ¬ ExtendsToInterior (f ^ k)

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.HasCorkOrder`. -/
theorem hasCorkOrder_iff (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) (n : ℕ) :
    HasCorkOrder f n ↔
      CompactSpace Y ∧ ContractibleSpace Y ∧ 0 < n ∧
        ExtendsToInterior (f ^ n) ∧ ∀ k : ℕ, 0 < k → k < n → ¬ ExtendsToInterior (f ^ k) :=
  Iff.rfl

/-- No boundary diffeomorphism can have cork order `0`. -/
@[simp]
theorem not_hasCorkOrder_zero (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) :
    ¬ HasCorkOrder f 0 :=
  fun h ↦ lt_irrefl 0 h.2.2.1

/-- Cork order is unique whenever it exists. -/
theorem HasCorkOrder.eq {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y} {m n : ℕ}
    (hm : HasCorkOrder f m) (hn : HasCorkOrder f n) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hn.2.2.2.2 m hm.2.2.1 hlt hm.2.2.2.1
  · exact hm.2.2.2.2 n hn.2.2.1 hgt hn.2.2.2.1

/-- If `f` has cork order `n`, then every natural exponent `m` for which `f ^ m` extends smoothly
to `Y` is divisible by `n`. -/
theorem HasCorkOrder.dvd_of_extendsToInterior
    {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y} {n m : ℕ}
    (hn : HasCorkOrder f n) (hm : ExtendsToInterior (f ^ m)) : n ∣ m := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hrem
  have hpos : 0 < m % n := Nat.pos_of_ne_zero hrem
  have hlt : m % n < n := Nat.mod_lt m hn.2.2.1
  have hmod : ExtendsToInterior (f ^ (m % n)) := by
    have hpow : f ^ (m % n) = f ^ m * ((f ^ n) ^ (m / n))⁻¹ := by
      have hdiv : m % n + n * (m / n) = m := by
        rw [add_comm]
        exact Nat.div_add_mod m n
      rw [← pow_mul, eq_mul_inv_iff_mul_eq, ← pow_add, hdiv]
    rw [hpow]
    exact hm.mul ((hn.2.2.2.1.pow (m / n)).inv)
  exact hn.2.2.2.2 (m % n) hpos hlt hmod

/-- Any boundary diffeomorphism of cork order `n > 1` defines a cork. -/
theorem HasCorkOrder.isCork_of_one_lt
    {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y} {n : ℕ}
    (hn : HasCorkOrder f n) (h1 : 1 < n) : IsCork f :=
  ⟨hn.1, hn.2.1, by simpa using hn.2.2.2.2 1 one_pos h1⟩

/-- An **infinite-order cork** is a compact contractible smooth `4`-manifold `Y` with boundary
together with a boundary self-diffeomorphism `f` no nonzero integer power of which extends
smoothly to `Y`. -/
@[expose]
def IsInfiniteOrderCork (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) : Prop :=
  CompactSpace Y ∧ ContractibleSpace Y ∧ ∀ k : ℤ, k ≠ 0 → ¬ ExtendsToInterior (f ^ k)

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.IsInfiniteOrderCork`. -/
theorem isInfiniteOrderCork_iff (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) :
    IsInfiniteOrderCork f ↔
      CompactSpace Y ∧ ContractibleSpace Y ∧ ∀ k : ℤ, k ≠ 0 → ¬ ExtendsToInterior (f ^ k) :=
  Iff.rfl

/-- An infinite-order cork is equivalently characterized by non-extension of all positive natural
powers `f ^ n` (`n > 0`). -/
theorem isInfiniteOrderCork_iff_forall_nat
    (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y) :
    IsInfiniteOrderCork f ↔
      CompactSpace Y ∧ ContractibleSpace Y ∧ ∀ n : ℕ, 0 < n → ¬ ExtendsToInterior (f ^ n) := by
  constructor
  · rintro ⟨hc, hct, hall⟩
    refine ⟨hc, hct, fun n hn ↦ ?_⟩
    simpa [zpow_natCast] using hall (n : ℤ) (Int.natCast_ne_zero.mpr hn.ne')
  · rintro ⟨hc, hct, hnat⟩
    refine ⟨hc, hct, fun k hk hkext ↦ ?_⟩
    cases k with
    | ofNat n =>
      have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hk)
      exact hnat n hn (by simpa [zpow_natCast] using hkext)
    | negSucc n =>
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have hinv : ExtendsToInterior (f ^ (n + 1)) := by
        simpa [zpow_negSucc] using hkext.inv
      exact hnat (n + 1) hpos hinv

/-- Every infinite-order cork is a cork. -/
theorem IsInfiniteOrderCork.isCork {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (h : IsInfiniteOrderCork f) : IsCork f :=
  ⟨h.1, h.2.1, by simpa using h.2.2 1 one_ne_zero⟩

/-- An infinite-order cork cannot have any finite cork order `n`. -/
theorem IsInfiniteOrderCork.not_hasCorkOrder
    {f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y}
    (h : IsInfiniteOrderCork f) (n : ℕ) : ¬ HasCorkOrder f n :=
  fun hn ↦ ((isInfiniteOrderCork_iff_forall_nat f).mp h).2.2 n hn.2.2.1 hn.2.2.2.1

/-- A **`G`-cork** is a compact contractible smooth `4`-manifold `Y` with boundary together with a
subgroup `G` of boundary self-diffeomorphisms meeting `extendsToInteriorSubgroup Y` trivially. -/
@[expose]
def IsGCork (G : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)) : Prop :=
  CompactSpace Y ∧ ContractibleSpace Y ∧ ∀ g ∈ G, g ≠ 1 → ¬ ExtendsToInterior g

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.IsGCork`. -/
theorem isGCork_iff (G : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)) :
    IsGCork G ↔ CompactSpace Y ∧ ContractibleSpace Y ∧ ∀ g ∈ G, g ≠ 1 → ¬ ExtendsToInterior g :=
  Iff.rfl

/-- Every subgroup `H ≤ G` of a `G`-cork is an `H`-cork. -/
theorem IsGCork.mono {H G : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)}
    (hG : IsGCork G) (hHG : H ≤ G) : IsGCork H :=
  ⟨hG.1, hG.2.1, fun g hg ↦ hG.2.2 g (hHG hg)⟩

/-- A `G`-cork is equivalently a compact contractible smooth `4`-manifold `Y` for which
`G ⊓ extendsToInteriorSubgroup Y = ⊥`. -/
theorem isGCork_iff_disjoint (G : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)) :
    IsGCork G ↔
      CompactSpace Y ∧ ContractibleSpace Y ∧ Disjoint G (extendsToInteriorSubgroup Y) := by
  rw [isGCork_iff, Subgroup.disjoint_def]
  constructor
  · rintro ⟨hc, hct, h⟩
    refine ⟨hc, hct, fun {g} hg hext ↦ ?_⟩
    by_contra hne
    exact h g hg hne hext
  · rintro ⟨hc, hct, h⟩
    exact ⟨hc, hct, fun g hg hne hext ↦ hne (h hg hext)⟩

/-- When `f` has infinite order in the boundary diffeomorphism group (equivalently, `f ^ k ≠ 1` for
all `k ≠ 0`), the cyclic subgroup `Subgroup.zpowers f` makes `Y` a `G`-cork if and only if
`(Y, f)` is an infinite-order cork. -/
theorem isGCork_zpowers_iff_isInfiniteOrderCork
    (f : (𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)
    (hinf : ∀ k : ℤ, k ≠ 0 → f ^ k ≠ 1) :
    IsGCork (Subgroup.zpowers f) ↔ IsInfiniteOrderCork f := by
  rw [isGCork_iff, isInfiniteOrderCork_iff]
  constructor
  · rintro ⟨hc, hct, h⟩
    refine ⟨hc, hct, fun k hk ↦ h (f ^ k) ⟨k, rfl⟩ (hinf k hk)⟩
  · rintro ⟨hc, hct, h⟩
    refine ⟨hc, hct, ?_⟩
    rintro g ⟨k, rfl⟩ hne
    have hk : k ≠ 0 := by
      rintro rfl
      exact hne (zpow_zero f)
    exact h k hk

end BoundaryTheory

section EffectivenessAndConstellations

universe v w

variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X]
  (i : TauCeti.SmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ Y X)
  (G : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y))
  (X' : G → Type w)
  [∀ g : G, TopologicalSpace (X' g)]
  [∀ g : G, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (X' g)]
  [∀ g : G, IsManifold (𝓡 4) ∞ (X' g)]

/-- A smoothly embedded `G`-cork `i : Y ↪ X` is **`G`-effective** on a family of smooth
`4`-manifolds `X' : G → Type w` if each `X' g` is a smooth submanifold twist of `X` along `(i, g)`
and distinct elements `g₁ ≠ g₂` in `G` produce pairwise non-diffeomorphic smooth `4`-manifolds. -/
@[expose]
def IsGEffective : Prop :=
  (∀ g : G, Nonempty (SubmanifoldTwist i g.1 (X' g))) ∧
    ∀ g₁ g₂ : G, g₁ ≠ g₂ → IsEmpty ((X' g₁) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (X' g₂))

/-- Definitional unfolding of `PaperLib.LowDimTopology.Cork.IsGEffective`. -/
theorem isGEffective_iff :
    IsGEffective i G X' ↔
      (∀ g : G, Nonempty (SubmanifoldTwist i g.1 (X' g))) ∧
        ∀ g₁ g₂ : G, g₁ ≠ g₂ → IsEmpty ((X' g₁) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (X' g₂)) :=
  Iff.rfl

namespace IsGEffective

variable {i G X'}

/-- Restricting a `G`-effective cork twist to any subgroup `H ≤ G` yields an `H`-effective cork
twist. -/
theorem restrict (heff : IsGEffective i G X')
    {H : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)} (hHG : H ≤ G) :
    IsGEffective i H (fun h : H ↦ X' ⟨h.1, hHG h.2⟩) :=
  ⟨fun h ↦ heff.1 ⟨h.1, hHG h.2⟩,
    fun h₁ h₂ hne ↦ heff.2 ⟨h₁.1, hHG h₁.2⟩ ⟨h₂.1, hHG h₂.2⟩ fun heq ↦
      hne (Subtype.ext (congrArg (fun g : G ↦ g.1) heq))⟩

/-- For distinct elements `g₁ ≠ g₂` of a `G`-effective cork twist homeomorphic to `X`, the
manifolds `X' g₁` and `X' g₂` form an exotic smooth pair. -/
theorem isExoticPair_of_ne (heff : IsGEffective i G X')
    (hhomeo : ∀ g : G, Nonempty (X ≃ₜ X' g)) {g₁ g₂ : G} (hne : g₁ ≠ g₂) :
    IsExoticPair (𝓡 4) (X' g₁) (X' g₂) :=
  ⟨⟨(Classical.choice (hhomeo g₁)).symm.trans (Classical.choice (hhomeo g₂))⟩, heff.2 g₁ g₂ hne⟩

/-- Given a `G`-effective family of cork twists all homeomorphic to `X`, the induced embedding
`G ↪ ManifoldGalaxy (𝓡 4) X` sends each `g : G` to the smooth-structure class of `X' g`. -/
@[expose]
def constellationMap (heff : IsGEffective i G X')
    (hhomeo : ∀ g : G, Nonempty (X ≃ₜ X' g)) :
    G ↪ ManifoldGalaxy (𝓡 4) X where
  toFun g := SmoothAtlas.galaxyClass (I := 𝓡 4) (Classical.choice (hhomeo g))
  inj' g₁ g₂ h := by
    by_contra hne
    have hd : Nonempty ((X' g₁) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (X' g₂)) :=
      (SmoothAtlas.galaxyClass_eq_iff (Classical.choice (hhomeo g₁))
        (Classical.choice (hhomeo g₂))).mp h
    exact (heff.2 g₁ g₂ hne).false (Classical.choice hd)

/-- Evaluation formula for `PaperLib.LowDimTopology.Cork.IsGEffective.constellationMap`: the value
at `g` is the galaxy class of `X' g` via any homeomorphism `e : X ≃ₜ X' g`. -/
theorem constellationMap_apply_eq (heff : IsGEffective i G X')
    (hhomeo : ∀ g : G, Nonempty (X ≃ₜ X' g)) (g : G) (e : X ≃ₜ X' g) :
    heff.constellationMap hhomeo g = SmoothAtlas.galaxyClass (I := 𝓡 4) e :=
  SmoothAtlas.galaxyClass_eq_of_homeomorph (Classical.choice (hhomeo g)) e

/-- The **constellation** of smooth structures on `X` realized by a `G`-effective cork twist:
the range of `constellationMap` inside `ManifoldGalaxy (𝓡 4) X`. -/
@[expose]
def constellation (heff : IsGEffective i G X')
    (hhomeo : ∀ g : G, Nonempty (X ≃ₜ X' g)) :
    Set (ManifoldGalaxy (𝓡 4) X) :=
  range (heff.constellationMap hhomeo)

/-- Membership in `PaperLib.LowDimTopology.Cork.IsGEffective.constellation`. -/
theorem mem_constellation_iff (heff : IsGEffective i G X')
    (hhomeo : ∀ g : G, Nonempty (X ≃ₜ X' g)) (c : ManifoldGalaxy (𝓡 4) X) :
    c ∈ heff.constellation hhomeo ↔ ∃ g : G, heff.constellationMap hhomeo g = c :=
  Iff.rfl

/-- The subconstellation associated to a subgroup `H ≤ G` is a subset of the `G`-constellation. -/
theorem subconstellation (heff : IsGEffective i G X')
    (hhomeo : ∀ g : G, Nonempty (X ≃ₜ X' g))
    {H : Subgroup ((𝓡∂ 4).boundary Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary Y)} (hHG : H ≤ G) :
    (heff.restrict hHG).constellation (fun h : H ↦ hhomeo ⟨h.1, hHG h.2⟩) ⊆
      heff.constellation hhomeo := by
  rintro c ⟨h, rfl⟩
  refine ⟨⟨h.1, hHG h.2⟩, ?_⟩
  rw [heff.constellationMap_apply_eq hhomeo ⟨h.1, hHG h.2⟩
      (Classical.choice (hhomeo ⟨h.1, hHG h.2⟩))]
  exact ((heff.restrict hHG).constellationMap_apply_eq
    (fun h' : H ↦ hhomeo ⟨h'.1, hHG h'.2⟩) h (Classical.choice (hhomeo ⟨h.1, hHG h.2⟩))).symm

end IsGEffective

end EffectivenessAndConstellations

end CorkTheory

/-! ### Concrete Witnesses on the Standard Closed 4-Ball -/

section ClosedBallWitnesses

/-- Local dimension instance `Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4)` enabling
the closed `4`-ball manifold instances from `TauCeti.Geometry.Manifold.Instances.ClosedBall`. -/
theorem finrank_euclideanSpace_four_fact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_euclideanSpace_four_fact

/-- The closed unit `4`-ball in `EuclideanSpace ℝ (Fin 4)` is compact. -/
theorem compactSpace_closedBall_four :
    CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The closed unit `4`-ball in `EuclideanSpace ℝ (Fin 4)` is contractible. -/
theorem contractibleSpace_closedBall_four :
    ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Metric.contractibleSpace_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := 1) zero_le_one

private noncomputable def closedBallInversionAmbientChart
    (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  { toFun := fun z ↦ EuclideanGeometry.inversion (-e₀) √2 (φ z)
    invFun := fun w ↦ φ.symm (EuclideanGeometry.inversion (-e₀) √2 w)
    source := {z | φ z ≠ -e₀}
    target := {w | w ≠ -e₀}
    map_source' := fun _ hz ↦ (EuclideanGeometry.inversion_eq_center (by positivity)).not.mpr hz
    map_target' := fun w hw ↦ by
      change φ (φ.symm (EuclideanGeometry.inversion (-e₀) √2 w)) ≠ -e₀
      rw [φ.apply_symm_apply]
      exact (EuclideanGeometry.inversion_eq_center (by positivity)).not.mpr hw
    left_inv' := fun z _ ↦ by
      simp [EuclideanGeometry.inversion_inversion _ (by positivity : (√2 : ℝ) ≠ 0)]
    right_inv' := fun w _ ↦ by
      simp [EuclideanGeometry.inversion_inversion _ (by positivity : (√2 : ℝ) ≠ 0)]
    open_source := isOpen_ne_fun φ.continuous continuous_const
    open_target := isOpen_ne_fun continuous_id continuous_const
    continuousOn_toFun :=
      ContinuousOn.inversion continuousOn_const continuousOn_const φ.continuous.continuousOn
        fun _ hz ↦ hz
    continuousOn_invFun :=
      φ.symm.continuous.comp_continuousOn <|
        ContinuousOn.inversion continuousOn_const continuousOn_const continuousOn_id
          fun _ hw ↦ hw }

/-- The inclusion of the closed unit `4`-ball into `ℝ⁴` is a `C^∞` immersion. -/
theorem isImmersion_subtypeVal_closedBall_four :
    Manifold.IsImmersion (𝓡∂ 4) (𝓡 4) ∞
      (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) := by
  let L0 : (EuclideanSpace ℝ (Fin 4) × (Fin 0 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := Prod.fst
      invFun := fun v ↦ (v, 0)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun x ↦ ?_
  obtain ⟨φ, hxφ, -⟩ := TauCeti.exists_chartAt_closedBall_eq (n := 4) x
  let ψ := closedBallInversionAmbientChart φ
  have hψAtlas : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn ψ ?_ ?_
    · rw [contMDiffOn_iff_contDiffOn]
      intro z hz
      exact ((EuclideanGeometry.contDiffAt_inversion (R := √2) (x := φ z) hz).comp z
        φ.toContinuousLinearEquiv.contDiff.contDiffAt).contDiffWithinAt.of_le le_top
    · rw [contMDiffOn_iff_contDiffOn]
      intro w hw
      exact (φ.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp w
        (EuclideanGeometry.contDiffAt_inversion (R := √2) (x := w) hw)).contDiffWithinAt.of_le
        le_top
  have hxDom : x ∈ (TauCeti.closedBallChart φ).source := by
    rw [TauCeti.closedBallChart_source]
    exact hxφ
  refine (Manifold.IsImmersionAtOfComplement.mk_of_charts L0 (TauCeti.closedBallChart φ) ψ hxDom
    hxφ (IsManifold.maximalAtlas_subset_of_le le_top
      (IsManifold.subset_maximalAtlas (TauCeti.atlas_closedBall
        (E := EuclideanSpace ℝ (Fin 4)) (n := 4) ▸ mem_range_self φ)))
    hψAtlas (fun y hy ↦ by rw [TauCeti.closedBallChart_source] at hy; exact hy)
    fun u hu ↦ ?_).isImmersionAt
  rw [OpenPartialHomeomorph.extend_target', TauCeti.closedBallChart_target, image_univ,
    range_modelWithCornersEuclideanHalfSpace] at hu
  have hu0 : 0 ≤ u 0 := hu
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersEuclideanHalfSpace_symm_apply_of_le hu0, TauCeti.closedBallChart_symm_apply_coe,
    ψ, closedBallInversionAmbientChart, OpenPartialHomeomorph.coe_mk, φ.apply_symm_apply,
    EuclideanGeometry.inversion_inversion _ (by positivity : (√2 : ℝ) ≠ 0),
    modelWithCornersSelf_coe, id_eq]
  rfl

/-- Smooth codimension-`0` embedding of the closed unit `4`-ball `D⁴` into `ℝ⁴`. -/
@[expose]
def closedBallFourSmoothEmbedding :
    TauCeti.SmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding Subtype.val
    ⟨isImmersion_subtypeVal_closedBall_four, IsEmbedding.subtypeVal⟩

/-- Evaluation of `closedBallFourSmoothEmbedding` on `D⁴`. -/
@[simp]
theorem coe_closedBallFourSmoothEmbedding :
    ⇑closedBallFourSmoothEmbedding =
      (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The exterior of `closedBallFourSmoothEmbedding` in `ℝ⁴` is closed (complement of the open
unit ball). -/
theorem isClosed_submanifoldExterior_closedBall_four :
    IsClosed (submanifoldExterior (𝓡∂ 4) closedBallFourSmoothEmbedding) := by
  have hEq : submanifoldExterior (𝓡∂ 4) closedBallFourSmoothEmbedding =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)ᶜ := by
    ext x
    simp only [mem_submanifoldExterior, mem_compl_iff, mem_ball, dist_zero_right, mem_image,
      coe_closedBallFourSmoothEmbedding, not_exists, not_and]
    constructor
    · intro hx hxlt
      exact hx ⟨x, mem_closedBall_zero_iff.mpr hxlt.le⟩
        (TauCeti.isInteriorPoint_closedBall_iff.mpr hxlt) rfl
    · intro hx y hy hyx
      subst hyx
      exact hx (TauCeti.isInteriorPoint_closedBall_iff.mp hy)
  rw [hEq]
  exact isClosed_compl_iff.mpr Metric.isOpen_ball

/-- Positive concrete smooth-twist witness: `D⁴ ↪ ℝ⁴` forms a nontrivial smooth
`SubmanifoldTwist` along `1` on `ℝ⁴` with nonempty interior and exterior. -/
@[expose]
def closedBallFourTrivialTwist :
    SubmanifoldTwist closedBallFourSmoothEmbedding 1 (EuclideanSpace ℝ (Fin 4)) :=
  trivialSubmanifoldTwist closedBallFourSmoothEmbedding
    isClosed_submanifoldExterior_closedBall_four
    (by
      rw [coe_closedBallFourSmoothEmbedding, Subtype.range_coe_subtype]
      exact Metric.isClosed_closedBall)

/-- The smooth antipodal self-diffeomorphism `x ↦ -x` of the closed unit `4`-ball. -/
@[expose]
def closedBallFourNegDiffeomorph :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (LinearIsometryEquiv.neg ℝ :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)).unitClosedBallDiffeomorph

/-- Evaluation of `closedBallFourNegDiffeomorph` on ambient coordinates. -/
@[simp]
theorem coe_closedBallFourNegDiffeomorph_apply
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((closedBallFourNegDiffeomorph x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = -(x : EuclideanSpace ℝ (Fin 4)) := by
  simp [closedBallFourNegDiffeomorph]

/-- The smooth antipodal self-diffeomorphism of the boundary `∂D⁴ ≅ S³` of the closed unit
`4`-ball. -/
@[expose]
def boundaryClosedBallFourNegDiffeomorph :
    (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hmem : ∀ q : (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      closedBallFourNegDiffeomorph q.1 ∈
        (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun q ↦
    TauCeti.isBoundaryPoint_closedBall_iff.mpr (by
      rw [coe_closedBallFourNegDiffeomorph_apply, norm_neg,
        TauCeti.isBoundaryPoint_closedBall_iff.mp q.2])
  have hinv : ∀ q : (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      closedBallFourNegDiffeomorph (closedBallFourNegDiffeomorph q.1) = q.1 := fun q ↦
    Subtype.ext (by simp [coe_closedBallFourNegDiffeomorph_apply])
  have hsmooth : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun q : (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ↦
        (⟨closedBallFourNegDiffeomorph q.1, hmem q⟩ :
          (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    (TauCeti.contMDiff_iff_comp_subtypeVal_boundary (n := 3)).mpr <|
      closedBallFourNegDiffeomorph.contMDiff.comp
        (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := 3)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)).contMDiff
  exact ⟨⟨fun q ↦ ⟨closedBallFourNegDiffeomorph q.1, hmem q⟩,
    fun q ↦ ⟨closedBallFourNegDiffeomorph q.1, hmem q⟩,
    fun q ↦ Subtype.ext (hinv q), fun q ↦ Subtype.ext (hinv q)⟩, hsmooth, hsmooth⟩

/-- Evaluation of `boundaryClosedBallFourNegDiffeomorph` in the closed unit `4`-ball. -/
@[simp]
theorem boundaryClosedBallFourNegDiffeomorph_apply_val
    (q : (𝓡∂ 4).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (boundaryClosedBallFourNegDiffeomorph q).1 = closedBallFourNegDiffeomorph q.1 := rfl

/-- Positive extension witness: the antipodal involution on `∂D⁴` extends smoothly over `D⁴` via
`closedBallFourNegDiffeomorph`. -/
theorem extendsToInterior_boundaryClosedBallFourNegDiffeomorph :
    ExtendsToInterior boundaryClosedBallFourNegDiffeomorph :=
  ⟨closedBallFourNegDiffeomorph, fun _ ↦ rfl⟩

/-- Sharpness witness: although `D⁴` is compact and contractible, the antipodal involution on
`∂D⁴` extends smoothly to `D⁴` and therefore does not form a cork. -/
theorem not_isCork_closedBall_four_neg :
    ¬ IsCork boundaryClosedBallFourNegDiffeomorph := fun h ↦
  h.2.2 extendsToInterior_boundaryClosedBallFourNegDiffeomorph

end ClosedBallWitnesses

end PaperLib.LowDimTopology.Cork
