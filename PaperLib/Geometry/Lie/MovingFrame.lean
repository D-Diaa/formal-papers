/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SecondKindCoordinates
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.Transversality.Basic
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Equivariant Moving Frames, Regular Actions, and Fels--Olver Existence

Manifold-level foundations of equivariant moving frames on finite-dimensional smooth real Lie
groups `G` acting smoothly on finite-dimensional smooth real manifolds `M`
(see `PaperLib.Geometry.Lie.MovingFrameRecurrence` for Maurer--Cartan recurrence and curve
reconstruction):

1. **Free, locally free, semi-regular, and regular Lie group actions**:
   `MulAction.IsFreeOn`, `LieGroup.IsLocallyFreeOn`, `LieGroup.orbitDimension`,
   `LieGroup.IsSemiRegularActionOn`, `LieGroup.IsRegularActionAt`, and
   `LieGroup.IsRegularActionOn`.
2. **Moving frames, cross-sections, and invariantization**:
   `LieGroup.leftMovingFrame`, `LieGroup.IsRightMovingFrameOn`,
   `LieGroup.IsInvariantRightMovingFrameOn`, `LieGroup.IsLeftMovingFrameOn`,
   `LieGroup.IsLocallyEquivariantMovingFrameOn`, `LieGroup.IsRegularCrossSectionOn`,
   `LieGroup.IsSmoothCrossSectionOn`, `LieGroup.rightMovingFrameOfSection`, and
   `LieGroup.invariantize`.
3. **Existence theorems (Fels--Olver 1999, Theorem 4.4)**:
   `LieGroup.exists_isLocallyEquivariantMovingFrameOn_iff`,
   `LieGroup.exists_isInvariantRightMovingFrameOn_and_isSmoothCrossSectionOn`, and
   `LieGroup.exists_isRightMovingFrameOn_iff`.

## Main declarations

* `MulAction.IsFreeOn`, `LieGroup.IsLocallyFreeOn`, `LieGroup.orbitDimension`,
  `LieGroup.IsSemiRegularActionOn`, `LieGroup.IsRegularActionAt`, `LieGroup.IsRegularActionOn`
* `LieGroup.leftMovingFrame`, `LieGroup.IsRightMovingFrameOn`,
  `LieGroup.IsInvariantRightMovingFrameOn`, `LieGroup.IsLeftMovingFrameOn`,
  `LieGroup.IsLocallyEquivariantMovingFrameOn`, `LieGroup.IsRegularCrossSectionOn`,
  `LieGroup.IsSmoothCrossSectionOn`, `LieGroup.rightMovingFrameOfSection`,
  `LieGroup.invariantize`
* `LieGroup.exists_isLocallyEquivariantMovingFrameOn_iff`,
  `LieGroup.exists_isInvariantRightMovingFrameOn_and_isSmoothCrossSectionOn`,
  `LieGroup.exists_isRightMovingFrameOn_iff`
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff LieGroup Manifold

namespace MulAction

section FreeAction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- An action of a group `G` on `X` is *free* on a subset `V ⊆ X` if every point `z ∈ V` has
trivial stabilizer: `g • z = z → g = 1`. -/
@[expose] def IsFreeOn (V : Set X) : Prop :=
  ∀ ⦃z : X⦄, z ∈ V → ∀ g : G, g • z = z → g = 1

/-- Unfolding lemma for `MulAction.IsFreeOn`. -/
theorem isFreeOn_def (V : Set X) :
    IsFreeOn G V ↔ ∀ ⦃z : X⦄, z ∈ V → ∀ g : G, g • z = z → g = 1 :=
  Iff.rfl

/-- An action is free on `V` iff the stabilizer subgroup at every `z ∈ V` is `⊥`. -/
@[simp]
theorem isFreeOn_iff_stabilizer_eq_bot (V : Set X) :
    IsFreeOn G V ↔ ∀ ⦃z : X⦄, z ∈ V → stabilizer G z = ⊥ := by
  refine ⟨fun h z hz ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ h hz g hg, ?_⟩
  intro h z hz g hg
  exact (Subgroup.eq_bot_iff_forall _).mp (h hz) g hg

variable {G}

/-- Freeness is monotone with respect to subset inclusion. -/
theorem IsFreeOn.mono {U V : Set X} (h : IsFreeOn G V) (hUV : U ⊆ V) :
    IsFreeOn G U :=
  fun _ hz g hg ↦ h (hUV hz) g hg

/-- At any point of a set on which `G` acts freely, the stabilizer subgroup is trivial. -/
theorem IsFreeOn.stabilizer_eq_bot {V : Set X} (h : IsFreeOn G V) {z : X} (hz : z ∈ V) :
    stabilizer G z = ⊥ :=
  (isFreeOn_iff_stabilizer_eq_bot G V).mp h hz

end FreeAction

end MulAction

namespace LieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Local Freeness, Orbit Dimension, Semi-Regularity, and Regularity -/

section ActionRegularity

/-- An action of a topological group `G` on `X` is *locally free* on `V ⊆ X` if the stabilizer
subgroup `MulAction.stabilizer G z` carries the discrete topology for every `z ∈ V`. -/
@[expose] def IsLocallyFreeOn (G : Type*) {X : Type*} [TopologicalSpace G] [Group G]
    [MulAction G X] (V : Set X) : Prop :=
  ∀ ⦃z : X⦄, z ∈ V → DiscreteTopology (MulAction.stabilizer G z)

/-- Unfolding lemma for `LieGroup.IsLocallyFreeOn`. -/
theorem isLocallyFreeOn_def (G : Type*) {X : Type*} [TopologicalSpace G] [Group G]
    [MulAction G X] (V : Set X) :
    IsLocallyFreeOn G V ↔ ∀ ⦃z : X⦄, z ∈ V → DiscreteTopology (MulAction.stabilizer G z) :=
  Iff.rfl

/-- Local freeness is monotone with respect to subset inclusion. -/
theorem IsLocallyFreeOn.mono {G : Type*} {X : Type*} [TopologicalSpace G] [Group G]
    [MulAction G X] {U V : Set X} (h : IsLocallyFreeOn G V) (hUV : U ⊆ V) :
    IsLocallyFreeOn G U :=
  fun _ hz ↦ h (hUV hz)

/-- Every free action is locally free. -/
theorem IsLocallyFreeOn.of_isFreeOn {G : Type*} {X : Type*} [TopologicalSpace G] [Group G]
    [MulAction G X] {V : Set X} (h : MulAction.IsFreeOn G V) :
    IsLocallyFreeOn G V := fun z hz ↦ by
  let _ : Subsingleton (MulAction.stabilizer G z) :=
    ⟨fun a b ↦ Subtype.ext ((h hz a.1 a.2).trans (h hz b.1 b.2).symm)⟩
  exact inferInstance

/-- On a smooth Lie group action, local freeness on `V` is equivalent to triviality of the
infinitesimal isotropy subalgebra at every point of `V`. -/
theorem isLocallyFreeOn_iff_isotropy_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [BoundarylessManifold I' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] (V : Set M) :
    IsLocallyFreeOn G V ↔
      ∀ ⦃z : M⦄, z ∈ V → (InfinitesimalAction.fundamental I G I' M).isotropy z = ⊥ := by
  refine ⟨fun h z hz ↦ (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot
    (I := I) (G := G) (I' := I') (M := M)).mp (h hz), fun h z hz ↦ ?_⟩
  exact (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot
    (I := I) (G := G) (I' := I') (M := M)).mpr (h hz)

/-- On a smooth Lie group action, local freeness on `V` is equivalent to injectivity of
`ξ ↦ fundamentalVectorField I' ξ z` at every `z ∈ V`. -/
theorem isLocallyFreeOn_iff_injective_fundamentalVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [BoundarylessManifold I' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] (V : Set M) :
    IsLocallyFreeOn G V ↔
      ∀ ⦃z : M⦄, z ∈ V →
        Function.Injective (fun ξ : GroupLieAlgebra I G ↦ fundamentalVectorField I' ξ z) := by
  rw [isLocallyFreeOn_iff_isotropy_eq_bot (I := I) (I' := I')]
  have heq : ∀ z : M, (fun ξ : GroupLieAlgebra I G ↦ fundamentalVectorField I' ξ z) =
      (InfinitesimalAction.fundamental I G I' M).eval z := fun z ↦ funext fun ξ ↦ by
    rw [InfinitesimalAction.eval_apply, TauCeti.InfinitesimalAction.fundamental_apply]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [heq z]
    exact ((InfinitesimalAction.fundamental I G I' M).isotropy_eq_bot_iff z).mp (h hz)
  · apply ((InfinitesimalAction.fundamental I G I' M).isotropy_eq_bot_iff z).mpr
    rw [← heq z]
    exact h hz

/-- Pointwise orbit tangent dimension `dim (𝔤 · x)` at `x : M`. -/
@[expose] def orbitDimension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (x : M) : ℕ :=
  Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)

/-- Unfolding lemma for `LieGroup.orbitDimension`. -/
theorem orbitDimension_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (x : M) :
    orbitDimension I G I' x =
      Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) :=
  rfl

/-- At a locally free point `x` (`isotropy x = ⊥`), the orbit tangent dimension equals `dim G`. -/
theorem orbitDimension_eq_of_isotropy_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {x : M} (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    orbitDimension I G I' x = Module.finrank ℝ (GroupLieAlgebra I G) := by
  rw [orbitDimension_def]
  exact InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ x hx

/-- A smooth action of `G` on `M` is *semi-regular* on `V ⊆ M` if all `G`-orbits in `V` have
constant tangent dimension. -/
@[expose] def IsSemiRegularActionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (V : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ V → y ∈ V → orbitDimension I G I' x = orbitDimension I G I' y

/-- Unfolding lemma for `LieGroup.IsSemiRegularActionOn`. -/
theorem isSemiRegularActionOn_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (V : Set M) :
    IsSemiRegularActionOn I G I' V ↔
      ∀ ⦃x y : M⦄, x ∈ V → y ∈ V → orbitDimension I G I' x = orbitDimension I G I' y :=
  Iff.rfl

/-- Semi-regularity is monotone with respect to subset inclusion. -/
theorem IsSemiRegularActionOn.mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {U V : Set M} (h : IsSemiRegularActionOn I G I' V) (hUV : U ⊆ V) :
    IsSemiRegularActionOn I G I' U :=
  fun _ _ hx hy ↦ h (hUV hx) (hUV hy)

/-- Any locally free smooth Lie group action on `V` is semi-regular on `V`. -/
theorem IsLocallyFreeOn.isSemiRegularActionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [BoundarylessManifold I' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {V : Set M} (h : IsLocallyFreeOn G V) :
    IsSemiRegularActionOn I G I' V := by
  intro x y hx hy
  have hbot := (isLocallyFreeOn_iff_isotropy_eq_bot (I := I) (I' := I') V).mp h
  rw [orbitDimension_eq_of_isotropy_eq_bot I G I' (hbot hx),
    orbitDimension_eq_of_isotropy_eq_bot I G I' (hbot hy)]

/-- Pointwise orbit regularity: a point `x : M` has arbitrarily small neighborhoods `N ∈ 𝓝 x`
whose intersection with every `G`-orbit is connected (`IsPreconnected`). -/
@[expose] def IsRegularActionAt (G : Type*) {M : Type*} [Group G] [TopologicalSpace M]
    [MulAction G M] (x : M) : Prop :=
  ∀ ⦃W : Set M⦄, W ∈ 𝓝 x → ∃ N ∈ 𝓝 x, N ⊆ W ∧ ∀ y : M, IsPreconnected (N ∩ MulAction.orbit G y)

/-- Unfolding lemma for `LieGroup.IsRegularActionAt`. -/
theorem isRegularActionAt_def (G : Type*) {M : Type*} [Group G] [TopologicalSpace M]
    [MulAction G M] (x : M) :
    IsRegularActionAt G x ↔
      ∀ ⦃W : Set M⦄, W ∈ 𝓝 x →
        ∃ N ∈ 𝓝 x, N ⊆ W ∧ ∀ y : M, IsPreconnected (N ∩ MulAction.orbit G y) :=
  Iff.rfl

/-- An action of `G` on `M` is *regular* on `V ⊆ M` if it is semi-regular on `V` and every
point `x ∈ V` has arbitrarily small neighborhoods intersecting each orbit in a connected
subset. -/
@[expose] def IsRegularActionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (V : Set M) : Prop :=
  IsSemiRegularActionOn I G I' V ∧ ∀ ⦃x : M⦄, x ∈ V → IsRegularActionAt G x

/-- Unfolding lemma for `LieGroup.IsRegularActionOn`. -/
theorem isRegularActionOn_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (V : Set M) :
    IsRegularActionOn I G I' V ↔
      IsSemiRegularActionOn I G I' V ∧ ∀ ⦃x : M⦄, x ∈ V → IsRegularActionAt G x :=
  Iff.rfl

/-- Regularity of a group action is monotone with respect to subset inclusion. -/
theorem IsRegularActionOn.mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {U V : Set M} (h : IsRegularActionOn I G I' V) (hUV : U ⊆ V) :
    IsRegularActionOn I G I' U :=
  ⟨h.1.mono hUV, fun _ hx ↦ h.2 (hUV hx)⟩

end ActionRegularity

/-! ### 2. Moving Frames, Regular Cross-Sections, and Invariantization -/

section MovingFrameDefs

variable {G : Type*} [Group G] {X : Type*}

/-- Left moving frame `ρ̄(z) = ρ(z)⁻¹` associated with a right moving frame `ρ`. -/
@[expose] def leftMovingFrame (ρ : X → G) (z : X) : G :=
  (ρ z)⁻¹

/-- Defining formula for `LieGroup.leftMovingFrame`. -/
theorem leftMovingFrame_def (ρ : X → G) :
    leftMovingFrame ρ = fun z ↦ (ρ z)⁻¹ :=
  rfl

/-- Evaluation rule for `LieGroup.leftMovingFrame`. -/
@[simp]
theorem leftMovingFrame_apply (ρ : X → G) (z : X) :
    leftMovingFrame ρ z = (ρ z)⁻¹ :=
  rfl

/-- Product `ρ̄(z) * ρ(z) = 1`. -/
theorem leftMovingFrame_mul_self (ρ : X → G) (z : X) :
    leftMovingFrame ρ z * ρ z = 1 :=
  inv_mul_cancel (ρ z)

/-- Product `ρ(z) * ρ̄(z) = 1`. -/
theorem self_mul_leftMovingFrame (ρ : X → G) (z : X) :
    ρ z * leftMovingFrame ρ z = 1 :=
  mul_inv_cancel (ρ z)

variable [MulAction G X]

/-- A map `ρ : X → G` is a *right moving frame* on `U ⊆ X` if `ρ(g • z) = ρ(z) * g⁻¹` whenever
both `z` and `g • z` belong to `U`. -/
@[expose] def IsRightMovingFrameOn (U : Set X) (ρ : X → G) : Prop :=
  ∀ ⦃z : X⦄, z ∈ U → ∀ g : G, g • z ∈ U → ρ (g • z) = ρ z * g⁻¹

/-- Unfolding lemma for `LieGroup.IsRightMovingFrameOn`. -/
theorem isRightMovingFrameOn_def (U : Set X) (ρ : X → G) :
    IsRightMovingFrameOn U ρ ↔
      ∀ ⦃z : X⦄, z ∈ U → ∀ g : G, g • z ∈ U → ρ (g • z) = ρ z * g⁻¹ :=
  Iff.rfl

/-- A map `ρ : X → G` is a *global right moving frame* on a `G`-invariant subset `V ⊆ X` if
`V` is `G`-invariant and `ρ(g • z) = ρ(z) * g⁻¹` for all `z ∈ V` and `g : G`. -/
@[expose] def IsInvariantRightMovingFrameOn (V : Set X) (ρ : X → G) : Prop :=
  (∀ ⦃z : X⦄, z ∈ V → ∀ g : G, g • z ∈ V) ∧
    ∀ ⦃z : X⦄, z ∈ V → ∀ g : G, ρ (g • z) = ρ z * g⁻¹

/-- Unfolding lemma for `LieGroup.IsInvariantRightMovingFrameOn`. -/
theorem isInvariantRightMovingFrameOn_def (V : Set X) (ρ : X → G) :
    IsInvariantRightMovingFrameOn V ρ ↔
      (∀ ⦃z : X⦄, z ∈ V → ∀ g : G, g • z ∈ V) ∧
        ∀ ⦃z : X⦄, z ∈ V → ∀ g : G, ρ (g • z) = ρ z * g⁻¹ :=
  Iff.rfl

/-- Any global right moving frame on a `G`-invariant set restricts to a right moving frame on
any subset. -/
theorem IsInvariantRightMovingFrameOn.isRightMovingFrameOn {V : Set X} {ρ : X → G}
    (hρ : IsInvariantRightMovingFrameOn V ρ) :
    IsRightMovingFrameOn V ρ :=
  fun _ hz g _ ↦ hρ.2 hz g

/-- A map `ρ̄ : X → G` is a *left moving frame* on `U ⊆ X` if `ρ̄(g • z) = g * ρ̄(z)` whenever
both `z` and `g • z` belong to `U`. -/
@[expose] def IsLeftMovingFrameOn (U : Set X) (ρbar : X → G) : Prop :=
  ∀ ⦃z : X⦄, z ∈ U → ∀ g : G, g • z ∈ U → ρbar (g • z) = g * ρbar z

/-- Unfolding lemma for `LieGroup.IsLeftMovingFrameOn`. -/
theorem isLeftMovingFrameOn_def (U : Set X) (ρbar : X → G) :
    IsLeftMovingFrameOn U ρbar ↔
      ∀ ⦃z : X⦄, z ∈ U → ∀ g : G, g • z ∈ U → ρbar (g • z) = g * ρbar z :=
  Iff.rfl

/-- The group inverse of a right moving frame on `U` is a left moving frame on `U`. -/
theorem IsRightMovingFrameOn.isLeftMovingFrameOn {U : Set X} {ρ : X → G}
    (hρ : IsRightMovingFrameOn U ρ) :
    IsLeftMovingFrameOn U (leftMovingFrame ρ) := by
  intro z hz g hgz
  simp only [leftMovingFrame_apply, hρ hz g hgz, mul_inv_rev, inv_inv]

/-- The group inverse of a left moving frame on `U` is a right moving frame on `U`. -/
theorem IsLeftMovingFrameOn.isRightMovingFrameOn {U : Set X} {ρbar : X → G}
    (hρbar : IsLeftMovingFrameOn U ρbar) :
    IsRightMovingFrameOn U (fun z ↦ (ρbar z)⁻¹) := by
  intro z hz g hgz
  simp only [hρbar hz g hgz, mul_inv_rev]

/-- Any right moving frame on `U` forces the `G`-action to be free on `U`. -/
theorem IsRightMovingFrameOn.isFreeOn {U : Set X} {ρ : X → G}
    (hρ : IsRightMovingFrameOn U ρ) :
    MulAction.IsFreeOn G U := by
  intro z hz g hfix
  have heq : ρ (g • z) = ρ z * g⁻¹ := hρ hz g (by rwa [hfix])
  rw [hfix] at heq
  have h1 : ρ z * 1 = ρ z * g⁻¹ := by simpa using heq
  have hg : (1 : G) = g⁻¹ := mul_left_cancel h1
  simpa using congrArg Inv.inv hg.symm

/-- A map `ρ : X → G` is a *locally equivariant right moving frame* on `U ⊆ X` (over a
topological group `G`) if at every `z ∈ U` there is a neighborhood `O ∈ 𝓝 (1 : G)` such that
`g • z ∈ U` and `ρ(g • z) = ρ(z) * g⁻¹` for all `g ∈ O`. -/
@[expose] def IsLocallyEquivariantMovingFrameOn [TopologicalSpace G] (U : Set X) (ρ : X → G) :
    Prop :=
  ∀ ⦃z : X⦄, z ∈ U → ∃ O ∈ 𝓝 (1 : G), ∀ g ∈ O, g • z ∈ U ∧ ρ (g • z) = ρ z * g⁻¹

/-- Unfolding lemma for `LieGroup.IsLocallyEquivariantMovingFrameOn`. -/
theorem isLocallyEquivariantMovingFrameOn_def [TopologicalSpace G] (U : Set X) (ρ : X → G) :
    IsLocallyEquivariantMovingFrameOn U ρ ↔
      ∀ ⦃z : X⦄, z ∈ U → ∃ O ∈ 𝓝 (1 : G), ∀ g ∈ O, g • z ∈ U ∧ ρ (g • z) = ρ z * g⁻¹ :=
  Iff.rfl

/-- Any global right moving frame on a `G`-invariant set is locally equivariant. -/
theorem IsInvariantRightMovingFrameOn.isLocallyEquivariantMovingFrameOn [TopologicalSpace G]
    {V : Set X} {ρ : X → G} (hρ : IsInvariantRightMovingFrameOn V ρ) :
    IsLocallyEquivariantMovingFrameOn V ρ :=
  fun _ hz ↦ ⟨Set.univ, Filter.univ_mem, fun g _ ↦ ⟨hρ.1 hz g, hρ.2 hz g⟩⟩

/-- Existence of a locally equivariant moving frame on `U` implies local freeness on `U`. -/
theorem IsLocallyEquivariantMovingFrameOn.isLocallyFreeOn [TopologicalSpace G]
    [SeparatelyContinuousMul G] {U : Set X} {ρ : X → G}
    (hρ : IsLocallyEquivariantMovingFrameOn U ρ) :
    IsLocallyFreeOn G U := by
  intro z hz
  obtain ⟨O, hO, hOe⟩ := hρ hz
  have hsub : ((Subtype.val : MulAction.stabilizer G z → G) ⁻¹' O) ⊆ ({1} : Set _) := by
    rintro ⟨g, hg⟩ hmem
    change g ∈ O at hmem
    have hfix : g • z = z := hg
    have heq := (hOe g hmem).2
    rw [hfix] at heq
    have h1 : ρ z * 1 = ρ z * g⁻¹ := by simpa using heq
    have hginv : (1 : G) = g⁻¹ := mul_left_cancel h1
    ext
    exact inv_injective (by simpa using hginv.symm)
  have hnhds : ({(1 : MulAction.stabilizer G z)} : Set _) ∈ 𝓝 (1 : MulAction.stabilizer G z) :=
    Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (by simpa using hO)) hsub
  have hopen1 : IsOpen ({(1 : MulAction.stabilizer G z)} : Set _) :=
    isOpen_iff_mem_nhds.mpr fun a ha ↦ by rcases ha with rfl; exact hnhds
  exact discreteTopology_of_isOpen_singleton_one hopen1

/-- A *regular cross-section* `K ⊆ X` for a `G`-invariant domain `V ⊆ X` is a subset meeting
every `G`-orbit in `V` in a unique point: `∀ z ∈ V, ∃! g : G, g • z ∈ K`. -/
@[expose] def IsRegularCrossSectionOn (V K : Set X) : Prop :=
  (∀ ⦃z : X⦄, z ∈ V → ∀ g : G, g • z ∈ V) ∧
    (∀ ⦃z : X⦄, z ∈ V → ∃! g : G, g • z ∈ K)

/-- Unfolding lemma for `LieGroup.IsRegularCrossSectionOn`. -/
theorem isRegularCrossSectionOn_def (V K : Set X) :
    IsRegularCrossSectionOn (G := G) V K ↔
      (∀ ⦃z : X⦄, z ∈ V → ∀ g : G, g • z ∈ V) ∧
        (∀ ⦃z : X⦄, z ∈ V → ∃! g : G, g • z ∈ K) :=
  Iff.rfl

/-- The canonical right moving frame determined by a regular cross-section `K` on `V`: for
`z ∈ V`, `rightMovingFrameOfSection hK z` is the unique `g ∈ G` satisfying `g • z ∈ K`. -/
def rightMovingFrameOfSection {V K : Set X} (hK : IsRegularCrossSectionOn (G := G) V K)
    (z : X) : G := by
  classical
  exact if hz : z ∈ V then (hK.2 hz).choose else 1

/-- Normalization property of `rightMovingFrameOfSection`: `ρ(z) • z ∈ K` for all `z ∈ V`. -/
theorem rightMovingFrameOfSection_mem {V K : Set X}
    (hK : IsRegularCrossSectionOn (G := G) V K) {z : X} (hz : z ∈ V) :
    rightMovingFrameOfSection hK z • z ∈ K := by
  classical
  dsimp only [rightMovingFrameOfSection]
  split_ifs
  exact (hK.2 hz).choose_spec.1

/-- Uniqueness of the normalizing group element for a regular cross-section. -/
theorem rightMovingFrameOfSection_unique {V K : Set X}
    (hK : IsRegularCrossSectionOn (G := G) V K) {z : X} (hz : z ∈ V)
    {g : G} (hg : g • z ∈ K) :
    g = rightMovingFrameOfSection hK z := by
  classical
  dsimp only [rightMovingFrameOfSection]
  split_ifs
  exact (hK.2 hz).choose_spec.2 g hg

/-- A regular cross-section canonically determines a global right moving frame on `V`. -/
theorem rightMovingFrameOfSection_isInvariantRightMovingFrameOn {V K : Set X}
    (hK : IsRegularCrossSectionOn (G := G) V K) :
    IsInvariantRightMovingFrameOn V (rightMovingFrameOfSection hK) := by
  refine ⟨hK.1, fun z hz g ↦ ?_⟩
  symm
  apply rightMovingFrameOfSection_unique hK (hK.1 hz g)
  rw [mul_smul, inv_smul_smul]
  exact rightMovingFrameOfSection_mem hK hz

/-- On any `G`-invariant subset `V`, a global right moving frame exists iff there exists a
regular cross-section `K` on `V`. -/
theorem exists_isInvariantRightMovingFrameOn_iff_exists_isRegularCrossSectionOn (V : Set X) :
    (∃ ρ : X → G, IsInvariantRightMovingFrameOn V ρ) ↔
      ∃ K : Set X, IsRegularCrossSectionOn (G := G) V K := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ, hinv, heq⟩
    refine ⟨{w ∈ V | ρ w = 1}, hinv, fun z hz ↦ ?_⟩
    refine ⟨ρ z, ⟨hinv hz (ρ z), by rw [heq hz (ρ z), mul_inv_cancel]⟩, fun g ⟨_, hg⟩ ↦ ?_⟩
    have heq' : ρ (g • z) = ρ z * g⁻¹ := heq hz g
    rw [hg] at heq'
    have h1 : ρ z * g⁻¹ = 1 := heq'.symm
    have hg1 : g⁻¹ = (ρ z)⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact inv_injective hg1
  · rintro ⟨K, hK⟩
    exact ⟨rightMovingFrameOfSection hK, rightMovingFrameOfSection_isInvariantRightMovingFrameOn hK⟩

/-- Invariantization `ι(F)(z) = F(ρ(z) • z)` of a function `F : X → α` with respect to a right
moving frame `ρ : X → G`. -/
@[expose] def invariantize {α : Type*} (ρ : X → G) (F : X → α) (z : X) : α :=
  F (ρ z • z)

/-- Unfolding lemma for `LieGroup.invariantize`. -/
theorem invariantize_def {α : Type*} (ρ : X → G) (F : X → α) :
    invariantize ρ F = fun z ↦ F (ρ z • z) :=
  rfl

/-- Evaluation rule for `LieGroup.invariantize`. -/
@[simp]
theorem invariantize_apply {α : Type*} (ρ : X → G) (F : X → α) (z : X) :
    invariantize ρ F z = F (ρ z • z) :=
  rfl

/-- Invariance of `ι(F)` under `G`: if `ρ` is a right moving frame on `U` and both `z, g • z ∈ U`,
then `ι(F)(g • z) = ι(F)(z)`. -/
theorem invariantize_eq_of_isRightMovingFrameOn {α : Type*} {U : Set X} {ρ : X → G}
    (hρ : IsRightMovingFrameOn U ρ) (F : X → α) {z : X} (hz : z ∈ U) {g : G} (hgz : g • z ∈ U) :
    invariantize ρ F (g • z) = invariantize ρ F z := by
  simp only [invariantize_apply, hρ hz g hgz, mul_smul, inv_smul_smul]

/-- Invariantization leaves already `G`-invariant functions unchanged. -/
theorem invariantize_eq_of_invariant {α : Type*} (ρ : X → G) {F : X → α}
    (hF : ∀ (g : G) (z : X), F (g • z) = F z) (z : X) :
    invariantize ρ F z = F z :=
  hF (ρ z) z

/-- Phantom invariants: if `ρ(z) • z ∈ K` and `F` is constant on `K`, then `ι(F)(z) = c`. -/
theorem phantomInvariant_eq_const {α : Type*} {K : Set X} {ρ : X → G} {F : X → α} {c : α}
    {z : X} (hsec : ρ z • z ∈ K) (hconst : ∀ ⦃w : X⦄, w ∈ K → F w = c) :
    invariantize ρ F z = c :=
  hconst hsec

/-- Left moving-frame reconstruction identity: `ρ̄(z) • (ρ(z) • z) = z`. -/
theorem leftMovingFrame_smul_invariantize (ρ : X → G) (z : X) :
    leftMovingFrame ρ z • (ρ z • z) = z := by
  simp [leftMovingFrame_apply]

end MovingFrameDefs

section SmoothCrossSectionDef

/-- A smooth embedded cross-section `K ⊆ M` of codimension `dim G` through `U ⊆ M` transverse to
the `G`-orbits at every `k ∈ K ∩ U`: `T_k M = (𝔤 · k) ⊕ T_k K`. -/
@[expose] def IsSmoothCrossSectionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    (U K : Set M) : Prop :=
  ∃ d : ℕ, d + Module.finrank ℝ E = Module.finrank ℝ E' ∧
    Manifold.IsEmbeddedSubmanifold I' ∞ d K ∧
    ∀ ⦃k : M⦄, k ∈ K ∩ U →
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent k)
        (Manifold.submanifoldTangentSubspace I' K k)

/-- Unfolding lemma for `LieGroup.IsSmoothCrossSectionOn`. -/
theorem isSmoothCrossSectionOn_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    (U K : Set M) :
    IsSmoothCrossSectionOn I G I' U K ↔
      ∃ d : ℕ, d + Module.finrank ℝ E = Module.finrank ℝ E' ∧
        Manifold.IsEmbeddedSubmanifold I' ∞ d K ∧
        ∀ ⦃k : M⦄, k ∈ K ∩ U →
          IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent k)
            (Manifold.submanifoldTangentSubspace I' K k) :=
  Iff.rfl

end SmoothCrossSectionDef

/-! ### 3. Fels--Olver (1999) Theorem 4.4: Local and Regular Moving Frame Existence -/

section MovingFrameExistence

private theorem exists_open_connected_ball_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    [BoundarylessManifold I G] {g₀ : G} {O : Set G} (hO : IsOpen O) (hg₀ : g₀ ∈ O) :
    ∃ B : Set G, IsOpen B ∧ IsConnected B ∧ g₀ ∈ B ∧ B ⊆ O := by
  let φ := extChartAt I g₀
  have htar : φ.target ∈ 𝓝 (φ g₀) :=
    mem_interior_iff_mem_nhds.mp
      ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp
        (BoundarylessManifold.isInteriorPoint (I := I) (x := g₀)))
  have hpre : φ.symm ⁻¹' O ∈ 𝓝 (φ g₀) := by
    have hcont : ContinuousAt φ.symm (φ g₀) :=
      (continuousOn_extChartAt_symm g₀).continuousAt htar
    refine hcont.preimage_mem_nhds ?_
    rw [φ.left_inv (mem_extChartAt_source g₀)]
    exact hO.mem_nhds hg₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre htar)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ g₀) r, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_extChartAt g₀).isOpen_inter_preimage
      (isOpen_extChartAt_source g₀) Metric.isOpen_ball
  · have himg : φ.source ∩ φ ⁻¹' Metric.ball (φ g₀) r = φ.symm '' Metric.ball (φ g₀) r := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_image]
      refine ⟨fun ⟨hy, hyb⟩ ↦ ⟨φ y, hyb, φ.left_inv hy⟩, fun ⟨w, hwb, hwy⟩ ↦ ?_⟩
      have hwtar : w ∈ φ.target := (hball hwb).2
      rw [← hwy]
      exact ⟨φ.map_target hwtar, by simpa [φ.right_inv hwtar] using hwb⟩
    rw [himg]
    have hconv : IsConnected (Metric.ball (φ g₀) r) :=
      ⟨⟨φ g₀, Metric.mem_ball_self hr⟩, (convex_ball (φ g₀) r).isPreconnected⟩
    exact IsConnected.image hconv φ.symm
      ((continuousOn_extChartAt_symm g₀).mono fun w hw ↦ (hball hw).2)
  · exact ⟨mem_extChartAt_source g₀, Metric.mem_ball_self hr⟩
  · intro y ⟨hy, hyb⟩
    have hsub := (hball hyb).1
    simpa [mem_preimage, φ.left_inv hy] using hsub

private theorem countable_isPreconnected_subsingleton_normed
    {W : Type*} [NormedAddCommGroup W]
    {S : Set W} (hSc : S.Countable) (hSp : IsPreconnected S) :
    S.Subsingleton := by
  intro w₀ hw₀ w₁ hw₁
  by_contra hne
  let f : W → ℝ := fun w ↦ ‖w - w₀‖
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).norm
  have hTp : IsPreconnected (f '' S) := hSp.image f hf_cont.continuousOn
  have hTc : (f '' S).Countable := hSc.image f
  have h0 : (0 : ℝ) ∈ f '' S := ⟨w₀, hw₀, by simp [f]⟩
  have h1 : f w₁ ∈ f '' S := ⟨w₁, hw₁, rfl⟩
  have hr : 0 < f w₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hicc : Set.Icc (0 : ℝ) (f w₁) ⊆ f '' S := hTp.Icc_subset h0 h1
  have hcc : (Set.Icc (0 : ℝ) (f w₁)).Countable := hTc.mono hicc
  exact absurd hcc (Cardinal.Real.Icc_countable_iff.not.mpr (not_le.mpr hr))

private theorem exists_chartSlice_movingFrame_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {x₀ : M} (hx₀ : (InfinitesimalAction.fundamental I G I' M).isotropy x₀ = ⊥) :
    ∃ (W : Submodule ℝ E') (V_G : Set G) (V_W : Set W) (U : Set M),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x₀) W ∧
      IsOpen V_G ∧ (1 : G) ∈ V_G ∧
      IsOpen V_W ∧ (0 : W) ∈ V_W ∧
      IsOpen U ∧ x₀ ∈ U ∧
      ∃ (Φ : G × W → M) (Ψ : PartialDiffeomorph I' (I.prod 𝓘(ℝ, W)) M (G × W) ∞),
        Φ = (fun p : G × W ↦
          p.1 • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (p.2 : E'))) ∧
        U ⊆ Ψ.source ∧
        V_G ×ˢ V_W ⊆ Ψ.target ∧
        ContMDiffOn (I.prod 𝓘(ℝ, W)) I' ∞ Φ (V_G ×ˢ V_W) ∧
        Ψ '' U = V_G ×ˢ V_W ∧
        (∀ p ∈ V_G ×ˢ V_W, Φ p ∈ U ∧ Ψ (Φ p) = p) ∧
        (∀ y ∈ U, Ψ y ∈ V_G ×ˢ V_W ∧ Φ (Ψ y) = y) := by
  let ot : Submodule ℝ E' := (InfinitesimalAction.fundamental I G I' M).orbitTangent x₀
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl ot
  let φ := extChartAt I' x₀
  let Φ : G × W → M := fun p ↦ p.1 • φ.symm (φ x₀ + (p.2 : E'))
  have hΦ : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, W)) I' ∞ Φ (1, 0) :=
    TauCeti.isLocalDiffeomorphAt_smul_extChartAt_symm (I := I) (I' := I') hx₀ hW
  let Ψ := hΦ.localInverse
  have hΦ0 : Φ (1, 0) = x₀ := by
    change (1 : G) • φ.symm (φ x₀ + ((0 : W) : E')) = x₀
    rw [Submodule.coe_zero, add_zero, φ.left_inv (mem_extChartAt_source x₀), one_smul]
  have h1 : Ψ.target ∈ 𝓝 ((1 : G), (0 : W)) := Ψ.open_target.mem_nhds hΦ.localInverse_mem_target
  have h2 : Φ ⁻¹' Ψ.source ∈ 𝓝 ((1 : G), (0 : W)) :=
    hΦ.contMDiffAt.continuousAt.preimage_mem_nhds
      (Ψ.open_source.mem_nhds hΦ.localInverse_mem_source)
  have htar_φ : interior φ.target ∈ 𝓝 (φ x₀) :=
    isOpen_interior.mem_nhds ((ModelWithCorners.isInteriorPoint_iff (I := I')).mp
      (BoundarylessManifold.isInteriorPoint (I := I') (x := x₀)))
  have h3 : (fun p : G × W ↦ φ x₀ + (p.2 : E')) ⁻¹' interior φ.target ∈ 𝓝 ((1 : G), (0 : W)) := by
    have hcont : Continuous (fun p : G × W ↦ φ x₀ + (p.2 : E')) :=
      continuous_const.add (continuous_subtype_val.comp continuous_snd)
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using htar_φ
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
  let V_G := interior A
  let V_W := interior B
  let U := Ψ.source ∩ Ψ ⁻¹' (V_G ×ˢ V_W)
  have hVG : IsOpen V_G := isOpen_interior
  have h1VG : (1 : G) ∈ V_G := mem_interior_iff_mem_nhds.mpr hA
  have hVW : IsOpen V_W := isOpen_interior
  have h0VW : (0 : W) ∈ V_W := mem_interior_iff_mem_nhds.mpr hB
  have hprod_sub : V_G ×ˢ V_W ⊆
      Ψ.target ∩ (Φ ⁻¹' Ψ.source ∩ (fun p : G × W ↦ φ x₀ + (p.2 : E')) ⁻¹' interior φ.target) :=
    (Set.prod_mono interior_subset interior_subset).trans hAB
  have hU_open : IsOpen U :=
    Ψ.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_source (hVG.prod hVW)
  have hx₀_U : x₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa [hΦ0] using hΦ.localInverse_mem_source
    · change Ψ x₀ ∈ V_G ×ˢ V_W
      dsimp only [Ψ]
      rw [← hΦ0, hΦ.localInverse_left_inv hΦ.localInverse_mem_target]
      exact ⟨h1VG, h0VW⟩
  have hΦ_smooth : ContMDiffOn (I.prod 𝓘(ℝ, W)) I' ∞ Φ (V_G ×ˢ V_W) := by
    have hlin : ContMDiff (I.prod 𝓘(ℝ, W)) 𝓘(ℝ, E') ∞
        (fun p : G × W ↦ φ x₀ + (p.2 : E')) :=
      contMDiff_const.add ((Submodule.subtypeL W).contMDiff.comp contMDiff_snd)
    have hsub_tar : V_G ×ˢ V_W ⊆ (fun p : G × W ↦ φ x₀ + (p.2 : E')) ⁻¹' φ.target := fun p hp ↦ by
      have hm : φ x₀ + (p.2 : E') ∈ interior φ.target := (hprod_sub hp).2.2
      exact interior_subset (s := φ.target) hm
    have hsymm : ContMDiffOn (I.prod 𝓘(ℝ, W)) I' ∞
        (fun p : G × W ↦ φ.symm (φ x₀ + (p.2 : E'))) (V_G ×ˢ V_W) :=
      (contMDiffOn_extChartAt_symm x₀).comp hlin.contMDiffOn hsub_tar
    exact (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk hsymm)
  refine ⟨W, V_G, V_W, U, hW, hVG, h1VG, hVW, h0VW, hU_open, hx₀_U, Φ, Ψ, rfl,
    inter_subset_left, fun p hp ↦ (hprod_sub hp).1, hΦ_smooth, ?_, ?_, ?_⟩
  · ext p
    refine ⟨?_, fun hp ↦ ⟨Φ p, ⟨(hprod_sub hp).2.1, ?_⟩, hΦ.localInverse_left_inv (hprod_sub hp).1⟩⟩
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · change Ψ (Φ p) ∈ V_G ×ˢ V_W
      dsimp only [Ψ]
      simpa [hΦ.localInverse_left_inv (hprod_sub hp).1] using hp
  · intro p hp
    have hp_t : p ∈ Ψ.target := (hprod_sub hp).1
    have hp_s : Φ p ∈ Ψ.source := (hprod_sub hp).2.1
    refine ⟨⟨hp_s, ?_⟩, hΦ.localInverse_left_inv hp_t⟩
    change Ψ (Φ p) ∈ V_G ×ˢ V_W
    dsimp only [Ψ]
    simpa [hΦ.localInverse_left_inv hp_t] using hp
  · intro y ⟨hy_s, hy_p⟩
    exact ⟨hy_p, hΦ.localInverse_right_inv hy_s⟩

/-- **Local Fels--Olver (1999) existence theorem**: a smooth locally equivariant right moving
frame exists on an open neighborhood of `x₀` if and only if the action is locally free on an open
neighborhood of `x₀`. -/
theorem exists_isLocallyEquivariantMovingFrameOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (x₀ : M) :
    (∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ ρ : M → G, ContMDiffOn I' I ∞ ρ U ∧ IsLocallyEquivariantMovingFrameOn U ρ) ↔
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ IsLocallyFreeOn G U := by
  let _ : ContinuousMul G := ⟨(contMDiff_mul I ∞).continuous⟩
  constructor
  · rintro ⟨U, hU, hx₀, ρ, _, hρ⟩
    exact ⟨U, hU, hx₀, hρ.isLocallyFreeOn⟩
  · rintro ⟨U₀, _, hx₀U₀, hfree⟩
    have hx₀ : (InfinitesimalAction.fundamental I G I' M).isotropy x₀ = ⊥ :=
      (isLocallyFreeOn_iff_isotropy_eq_bot (I := I) (I' := I') U₀).mp hfree hx₀U₀
    obtain ⟨W, V_G, V_W, U, _, hVG, _, _, _, hU, hx₀U, Φ, Ψ, hΦdef, hUsub, _, _, _, hp_map,
      hy_map⟩ := exists_chartSlice_movingFrame_data (I := I) (I' := I') hx₀
    let ρ : M → G := fun y ↦ (Ψ y).1⁻¹
    have hρ_smooth : ContMDiffOn I' I ∞ ρ U :=
      (_root_.contMDiff_inv I ∞).comp_contMDiffOn
        (contMDiff_fst.comp_contMDiffOn (Ψ.contMDiffOn.mono hUsub))
    refine ⟨U, hU, hx₀U, ρ, hρ_smooth, fun z hz ↦ ?_⟩
    obtain ⟨⟨hzG, hzW⟩, hΦz⟩ := hy_map z hz
    let O : Set G := (fun g : G ↦ g * (Ψ z).1) ⁻¹' V_G
    have hO : O ∈ 𝓝 (1 : G) :=
      (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
        (hVG.mem_nhds (by simpa using hzG))
    refine ⟨O, hO, fun g hg ↦ ?_⟩
    have hgw : (g * (Ψ z).1, (Ψ z).2) ∈ V_G ×ˢ V_W := ⟨hg, hzW⟩
    have hgz_eq : g • z = Φ (g * (Ψ z).1, (Ψ z).2) := by
      calc g • z = g • Φ (Ψ z) := by rw [hΦz]
        _ = g • ((Ψ z).1 • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E'))) := by
          rw [hΦdef]
        _ = (g * (Ψ z).1) • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) := by
          rw [mul_smul]
        _ = Φ (g * (Ψ z).1, (Ψ z).2) := by rw [hΦdef]
    obtain ⟨hmem, hΨ⟩ := hp_map (g * (Ψ z).1, (Ψ z).2) hgw
    refine ⟨hgz_eq ▸ hmem, ?_⟩
    dsimp only [ρ]
    rw [hgz_eq, hΨ, mul_inv_rev]

private theorem isCompl_range_ker_of_bijective_comp
    {𝕜 V₁ V₂ V₃ : Type*} [Field 𝕜] [AddCommGroup V₁] [Module 𝕜 V₁]
    [AddCommGroup V₂] [Module 𝕜 V₂] [AddCommGroup V₃] [Module 𝕜 V₃]
    {L : V₁ →ₗ[𝕜] V₂} {T : V₂ →ₗ[𝕜] V₃} (hbij : Function.Bijective (T ∘ₗ L)) :
    IsCompl (LinearMap.range L) (LinearMap.ker T) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun v ⟨⟨x, hx⟩, hker⟩ ↦ ?_, fun v _ ↦ ?_⟩
  · subst hx
    have h0 : (T ∘ₗ L) x = 0 := hker
    have hx0 : x = 0 := hbij.1 (by simpa using h0)
    simp [hx0]
  · obtain ⟨x, hx⟩ := hbij.2 (T v)
    have hsub : v - L x ∈ LinearMap.ker T := by
      simp only [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (by simpa using hx.symm)
    have hv : v = L x + (v - L x) := by abel
    rw [hv]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hsub

private theorem isSmoothCrossSectionOn_of_chartSlice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {x₀ : M} {W : Submodule ℝ E'}
    (hx₀ : (InfinitesimalAction.fundamental I G I' M).isotropy x₀ = ⊥)
    (hW : IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x₀) W)
    {V_G B_G : Set G} {V_W B_W : Set W} {U₁ : Set M}
    {Φ : G × W → M} {Ψ : PartialDiffeomorph I' (I.prod 𝓘(ℝ, W)) M (G × W) ∞}
    (hΦdef : Φ = (fun p : G × W ↦
      p.1 • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (p.2 : E'))))
    (hU₁_open : IsOpen U₁) (hU₁_sub : U₁ ⊆ Ψ.source)
    (hBG_open : IsOpen B_G) (h1BG : (1 : G) ∈ B_G)
    (hBG_sub : B_G ⊆ V_G) (hBG_src : B_G ⊆ (extChartAt I (1 : G)).source)
    (hBW_open : IsOpen B_W) (hBW_sub : B_W ⊆ V_W)
    (hp_map : ∀ p ∈ V_G ×ˢ V_W, Φ p ∈ U₁ ∧ Ψ (Φ p) = p)
    (hy_map : ∀ y ∈ U₁, Ψ y ∈ V_G ×ˢ V_W ∧ Φ (Ψ y) = y)
    (V : Set M) :
    IsSmoothCrossSectionOn I G I' V
      ((fun w : W ↦ (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E'))) '' B_W) := by
  let _ : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).continuous⟩
  let K := (fun w : W ↦ (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E'))) '' B_W
  let d := Module.finrank ℝ W
  have hfin_ot := orbitDimension_eq_of_isotropy_eq_bot I G I' hx₀
  rw [orbitDimension_def] at hfin_ot
  have hfin_sum : Module.finrank ℝ (GroupLieAlgebra I G) + d = Module.finrank ℝ E' := by
    rw [← hfin_ot]
    exact Submodule.finrank_add_eq_of_isCompl hW
  have hfin_G : Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E := rfl
  have hd_sum : d + Module.finrank ℝ E = Module.finrank ℝ E' := by omega
  have hd_le : d ≤ Module.finrank ℝ E' := by omega
  have hcod_eq : Module.finrank ℝ E = Module.finrank ℝ (Fin (Module.finrank ℝ E' - d) → ℝ) := by
    rw [Module.finrank_fin_fun]
    omega
  let e_fin := LinearEquiv.ofFinrankEq E (Fin (Module.finrank ℝ E' - d) → ℝ) hcod_eq
  let L_E : E →L[ℝ] (Fin (Module.finrank ℝ E' - d) → ℝ) :=
    e_fin.toLinearMap.toContinuousLinearMap
  let e_G := extChartAt I (1 : G)
  let U₂ := U₁ ∩ Ψ ⁻¹' (B_G ×ˢ B_W)
  have hU₂_open : IsOpen U₂ :=
    (Ψ.contMDiffOn.mono hU₁_sub).continuousOn.isOpen_inter_preimage hU₁_open
      (hBG_open.prod hBW_open)
  let g_sub : M → (Fin (Module.finrank ℝ E' - d) → ℝ) := fun y ↦ L_E (e_G (Ψ y).1 - e_G 1)
  have hg_smooth : ContMDiffOn I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) ∞ g_sub U₂ := by
    have hΨ1 : ContMDiffOn I' I ∞ (fun y ↦ (Ψ y).1) U₂ :=
      contMDiff_fst.comp_contMDiffOn (Ψ.contMDiffOn.mono (inter_subset_left.trans hU₁_sub))
    have heG : ContMDiffOn I' 𝓘(ℝ, E) ∞ (fun y ↦ e_G (Ψ y).1) U₂ :=
      (contMDiffOn_extChartAt (I := I) (x := (1 : G))).comp hΨ1
        (fun y hy ↦ (extChartAt_source I (1 : G)) ▸ hBG_src hy.2.1)
    exact L_E.contMDiff.comp_contMDiffOn (heG.sub contMDiffOn_const)
  have hKU₂ : K ∩ U₂ = {z ∈ U₂ | g_sub z = 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w, hwB, rfl⟩, hzU₂⟩
      have hw : (1, w) ∈ V_G ×ˢ V_W := ⟨hBG_sub h1BG, hBW_sub hwB⟩
      have hz_eq : (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E')) = Φ (1, w) := by
        rw [hΦdef]; exact (one_smul G _).symm
      dsimp only at hzU₂ ⊢
      rw [hz_eq]
      refine ⟨hz_eq ▸ hzU₂, ?_⟩
      dsimp only [g_sub]
      rw [(hp_map (1, w) hw).2]
      simp
    · rintro ⟨hzU₂, hgz⟩
      have hsub0 : e_G (Ψ z).1 - e_G 1 = 0 := by
        have hinj : Function.Injective L_E := e_fin.injective
        exact hinj (by simpa [g_sub] using hgz)
      have heG_eq : e_G (Ψ z).1 = e_G 1 := sub_eq_zero.mp hsub0
      have hfst : (Ψ z).1 = 1 := by
        have := congrArg e_G.symm heG_eq
        rwa [e_G.left_inv (hBG_src hzU₂.2.1),
          e_G.left_inv (mem_extChartAt_source (1 : G))] at this
      have hΦz : z = (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) := by
        have h := (hy_map z hzU₂.1).2
        conv_lhs => rw [← h, hΦdef]
        dsimp only
        rw [hfst, one_smul]
      exact ⟨⟨(Ψ z).2, hzU₂.2.2, hΦz.symm⟩, hzU₂⟩
  have hloc_subm : ∀ k ∈ K, ∃ (Uk : Set M) (gk : M → (Fin (Module.finrank ℝ E' - d) → ℝ)),
      IsOpen Uk ∧ k ∈ Uk ∧
      ContMDiffOn I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) ∞ gk Uk ∧
      K ∩ Uk = {z ∈ Uk | gk z = 0} ∧
      Function.Surjective (mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) gk k) ∧
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent k)
        (Manifold.submanifoldTangentSubspace I' K k) := by
    rintro _ ⟨w, hwB, rfl⟩
    let k := (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E'))
    have hk_eq : k = Φ (1, w) := by rw [hΦdef]; exact (one_smul G _).symm
    have hkU₂ : k ∈ U₂ := by
      have hw : (1, w) ∈ V_G ×ˢ V_W := ⟨hBG_sub h1BG, hBW_sub hwB⟩
      rw [hk_eq]
      refine ⟨(hp_map (1, w) hw).1, ?_⟩
      change Ψ (Φ (1, w)) ∈ B_G ×ˢ B_W
      rw [(hp_map (1, w) hw).2]
      exact ⟨h1BG, hwB⟩
    have hev : (fun a : G ↦ g_sub (a • k)) =ᶠ[𝓝 (1 : G)]
        (fun a : G ↦ L_E (e_G a - e_G 1)) := by
      filter_upwards [hBG_open.mem_nhds h1BG] with a haB
      have ha_eq : a • k = Φ (a, w) := by rw [hΦdef]
      have haw : (a, w) ∈ V_G ×ˢ V_W := ⟨hBG_sub haB, hBW_sub hwB⟩
      rw [ha_eq]
      simp only [g_sub, (hp_map (a, w) haw).2]
    have hg_diff : MDifferentiableAt I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) g_sub k :=
      (hg_smooth.mdifferentiableOn (by simp) k hkU₂).mdifferentiableAt (hU₂_open.mem_nhds hkU₂)
    have horb_diff : MDifferentiableAt I I' (fun a : G ↦ a • k) 1 :=
      ContMDiffSMul.mdifferentiableAt_smul_const (I := I) (I' := I') k 1
    let Φ_G : PartialDiffeomorph I 𝓘(ℝ, E) G E ∞ :=
      TauCeti.extChartPartialDiffeomorph I ∞ (1 : G)
    have h1Φ : (1 : G) ∈ Φ_G.source :=
      (TauCeti.mem_extChartPartialDiffeomorph_source I ∞ (1 : G)).mpr
        (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
    have heG_inv : (mfderiv I 𝓘(ℝ, E) e_G 1).IsInvertible := by
      have hloc := (Φ_G.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ h1Φ).isInvertible_mfderiv (by simp)
      have hce : (Φ_G : G → E) = e_G := TauCeti.coe_extChartPartialDiffeomorph I ∞ (1 : G)
      rwa [show mfderiv I 𝓘(ℝ, E) Φ_G 1 = mfderiv I 𝓘(ℝ, E) e_G 1 from by rw [hce]] at hloc
    have haff : HasFDerivAt (fun v : E ↦ L_E (v - e_G 1)) L_E (e_G 1) := by
      have hsub : HasFDerivAt (fun v : E ↦ v - e_G 1) (ContinuousLinearMap.id ℝ E) (e_G 1) :=
        (hasFDerivAt_id (e_G 1)).sub_const (e_G 1)
      simpa using L_E.hasFDerivAt.comp (e_G 1) hsub
    have heG_diff : MDifferentiableAt I 𝓘(ℝ, E) e_G 1 := by
      have hmd := (contMDiffOn_extChartAt (I := I) (n := ∞) (x := (1 : G))).mdifferentiableOn
        (by simp) 1 (by simp)
      rw [← extChartAt_source I (1 : G)] at hmd
      exact hmd.mdifferentiableAt (extChartAt_source_mem_nhds (1 : G))
    have hcomp_deriv : mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ)
        (fun a : G ↦ L_E (e_G a - e_G 1)) 1 =
        L_E.comp (mfderiv I 𝓘(ℝ, E) e_G 1) := by
      change mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ)
        ((fun v : E ↦ L_E (v - e_G 1)) ∘ e_G) 1 = _
      rw [mfderiv_comp 1 haff.hasMFDerivAt.mdifferentiableAt heG_diff, haff.hasMFDerivAt.mfderiv]
      rfl
    let T : TangentSpace I' k →ₗ[ℝ] (Fin (Module.finrank ℝ E' - d) → ℝ) :=
      (mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) g_sub k).toLinearMap
    let L : GroupLieAlgebra I G →ₗ[ℝ] TangentSpace I' k :=
      (InfinitesimalAction.fundamental I G I' M).eval k
    have hTL : (T ∘ₗ L) = (L_E.comp (mfderiv I 𝓘(ℝ, E) e_G 1)).toLinearMap := by
      refine LinearMap.ext fun ξ ↦ ?_
      change mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) g_sub k
          ((InfinitesimalAction.fundamental I G I' M).eval k ξ) =
        L_E (mfderiv I 𝓘(ℝ, E) e_G 1 ξ)
      have hcomp_k : mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ)
          (fun a : G ↦ g_sub (a • k)) 1 ξ =
          mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) g_sub k
            (mfderiv I I' (fun a : G ↦ a • k) 1 ξ) := by
        change mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ)
            (g_sub ∘ fun a : G ↦ a • k) 1 ξ = _
        rw [mfderiv_comp_apply_of_eq 1 hg_diff horb_diff (one_smul G k) ξ]
      rw [InfinitesimalAction.eval_apply, TauCeti.InfinitesimalAction.fundamental_apply,
        fundamentalVectorField_apply, ← hcomp_k, hev.mfderiv_eq, hcomp_deriv]
      rfl
    have hbij : Function.Bijective (T ∘ₗ L) := by
      rw [hTL]
      exact e_fin.bijective.comp heG_inv.bijective
    have hsurj : Function.Surjective
        (mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℝ E' - d) → ℝ) g_sub k) := fun y ↦ by
      obtain ⟨ξ, hξ⟩ := hbij.2 y
      exact ⟨L ξ, hξ⟩
    have hker := Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      (I := I') (r := ∞) (by simp) hU₂_open hkU₂ (by exact ⟨w, hwB, rfl⟩)
      hg_smooth hKU₂ hsurj
    have hcomp_sub : IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent k)
        (Manifold.submanifoldTangentSubspace I' K k) := by
      rw [hker, InfinitesimalAction.orbitTangent_eq_range]
      exact isCompl_range_ker_of_bijective_comp hbij
    exact ⟨U₂, g_sub, hU₂_open, hkU₂, hg_smooth, hKU₂, hsurj, hcomp_sub⟩
  refine ⟨d, hd_sum, ?_, fun k hk ↦ ?_⟩
  · refine Manifold.isEmbeddedSubmanifold_of_local_submersion (I := I') (r := ∞) (by simp) hd_le ?_
    intro k hk
    obtain ⟨Uk, gk, hUk, hkUk, hgk, hKUk, hsurj, _⟩ := hloc_subm k hk
    exact ⟨Uk, gk, hUk, hkUk, hgk, hKUk, hsurj⟩
  · obtain ⟨_, _, _, _, _, _, _, hcomp_sub⟩ := hloc_subm k hk.1
    exact hcomp_sub

/-- **Existence of an invariant smooth right moving frame and smooth regular cross-section
(Fels--Olver 1999, Theorem 4.4)**: if a second-countable finite-dimensional Lie group `G` acts
freely and regularly on an open neighborhood of `x₀ : M`, then there exist a `G`-invariant open
neighborhood `V` of `x₀`, a smooth regular cross-section `K ⊆ V` (which is a `C^∞` embedded
submanifold of codimension `dim G` transverse to the `G`-orbits), and a smooth global right moving
frame `ρ : M → G` on `V` (`IsInvariantRightMovingFrameOn V ρ`) normalizing onto `K`. -/
theorem exists_isInvariantRightMovingFrameOn_and_isSmoothCrossSectionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [SecondCountableTopology G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    {x₀ : M} {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hfree : MulAction.IsFreeOn G U) (hreg : IsRegularActionOn I G I' U) :
    ∃ (V K : Set M) (ρ : M → G),
      IsOpen V ∧ x₀ ∈ V ∧ K ⊆ V ∧ x₀ ∈ K ∧
      ContMDiffOn I' I ∞ ρ V ∧
      IsInvariantRightMovingFrameOn V ρ ∧
      IsRegularCrossSectionOn (G := G) V K ∧
      IsSmoothCrossSectionOn I G I' V K ∧
      ∀ ⦃z : M⦄, z ∈ V → ρ z • z ∈ K := by
  let _ : ContinuousMul G := ⟨(contMDiff_mul I ∞).continuous⟩
  let _ : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).continuous⟩
  have hx₀_iso : (InfinitesimalAction.fundamental I G I' M).isotropy x₀ = ⊥ :=
    (isLocallyFreeOn_iff_isotropy_eq_bot (I := I) (I' := I') U).mp
      (IsLocallyFreeOn.of_isFreeOn hfree) hx₀
  obtain ⟨W, V_G, V_W, U₁, hW, hVG, h1VG, hVW, h0VW, hU₁, hx₀U₁, Φ, Ψ, hΦdef, hU₁_sub, _,
    hΦ_smooth, _, hp_map, hy_map⟩ := exists_chartSlice_movingFrame_data (I := I) (I' := I') hx₀_iso
  obtain ⟨N, hN_nhds, hN_sub, hN_conn⟩ := hreg.2 hx₀ ((hU.inter hU₁).mem_nhds ⟨hx₀, hx₀U₁⟩)
  have hΦ0 : Φ (1, 0) = x₀ := by
    rw [hΦdef]; dsimp only
    rw [Submodule.coe_zero, add_zero, (extChartAt I' x₀).left_inv (mem_extChartAt_source x₀),
      one_smul]
  have hΦ_cont0 : ContinuousAt Φ ((1 : G), (0 : W)) :=
    hΦ_smooth.continuousOn.continuousAt ((hVG.prod hVW).mem_nhds ⟨h1VG, h0VW⟩)
  have hx₀_int : x₀ ∈ interior N := mem_interior_iff_mem_nhds.mpr hN_nhds
  have hnhds1 : Φ ⁻¹' interior N ∈ 𝓝 ((1 : G), (0 : W)) :=
    hΦ_cont0.preimage_mem_nhds (by simpa [hΦ0] using isOpen_interior.mem_nhds hx₀_int)
  have hnhds2 : (V_G ∩ (extChartAt I (1 : G)).source) ×ˢ V_W ∈ 𝓝 ((1 : G), (0 : W)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Filter.inter_mem (hVG.mem_nhds h1VG) (extChartAt_source_mem_nhds (1 : G)))
      (hVW.mem_nhds h0VW)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem hnhds1 hnhds2)
  let B_G := interior A
  let B_W := interior B
  have hBG_open : IsOpen B_G := isOpen_interior
  have h1BG : (1 : G) ∈ B_G := mem_interior_iff_mem_nhds.mpr hA
  have hBW_open : IsOpen B_W := isOpen_interior
  have h0BW : (0 : W) ∈ B_W := mem_interior_iff_mem_nhds.mpr hB
  have hBG_sub : B_G ⊆ V_G := fun g hg ↦
    ((hAB (⟨interior_subset hg, interior_subset h0BW⟩ : (g, (0 : W)) ∈ A ×ˢ B)).2.1).1
  have hBG_src : B_G ⊆ (extChartAt I (1 : G)).source := fun g hg ↦
    ((hAB (⟨interior_subset hg, interior_subset h0BW⟩ : (g, (0 : W)) ∈ A ×ˢ B)).2.1).2
  have hBW_sub : B_W ⊆ V_W := fun w hw ↦
    (hAB (⟨interior_subset h1BG, interior_subset hw⟩ : ((1 : G), w) ∈ A ×ˢ B)).2.2
  let U₂ := U₁ ∩ Ψ ⁻¹' (B_G ×ˢ B_W)
  have hU₂_open : IsOpen U₂ :=
    (Ψ.contMDiffOn.mono hU₁_sub).continuousOn.isOpen_inter_preimage hU₁
      (hBG_open.prod hBW_open)
  have hU₂_subN : U₂ ⊆ N := fun y ⟨hy₁, hyP⟩ ↦ by
    have hΦp := (hAB ⟨interior_subset hyP.1, interior_subset hyP.2⟩).1
    rw [← (hy_map y hy₁).2]
    exact interior_subset hΦp
  let ρ₀ : M → G := fun y ↦ (Ψ y).1⁻¹
  have hρ₀_smooth : ContMDiffOn I' I ∞ ρ₀ U₂ :=
    (_root_.contMDiff_inv I ∞).comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn (Ψ.contMDiffOn.mono (inter_subset_left.trans hU₁_sub)))
  have h_w_eq : ∀ {z : M} {g : G}, z ∈ U₂ → g • z ∈ U₂ → (Ψ (g • z)).2 = (Ψ z).2 := by
    intro z g hz hgz
    obtain ⟨ℬ, hℬ_count, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis G
    have : Countable ↥ℬ := hℬ_count.to_subtype
    let S : Set G := {a : G | a • z ∈ U₁}
    let f : G → W := fun a ↦ (Ψ (a • z)).2
    have hf_loc : ∀ a₀ ∈ S, ∃ O : Set G, IsOpen O ∧ a₀ ∈ O ∧ O ⊆ S ∧
        ∀ a ∈ O, f a = f a₀ := by
      intro a₀ ha₀
      obtain ⟨⟨ha₀G, ha₀W⟩, hΦa₀⟩ := hy_map (a₀ • z) ha₀
      let O : Set G := (fun a : G ↦ (a * a₀⁻¹) * (Ψ (a₀ • z)).1) ⁻¹' V_G
      have hO_open : IsOpen O :=
        hVG.preimage (((continuous_id.mul continuous_const).mul continuous_const))
      have ha₀O : a₀ ∈ O := by simp [O, ha₀G]
      have haz : ∀ a : G, a • z = Φ ((a * a₀⁻¹) * (Ψ (a₀ • z)).1, (Ψ (a₀ • z)).2) := fun a ↦ by
        calc a • z = (a * a₀⁻¹) • (a₀ • z) := by rw [mul_smul, inv_smul_smul]
          _ = (a * a₀⁻¹) • Φ (Ψ (a₀ • z)) := by rw [hΦa₀]
          _ = (a * a₀⁻¹) • ((Ψ (a₀ • z)).1 •
                (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (a₀ • z)).2 : E'))) := by
            rw [hΦdef]
          _ = ((a * a₀⁻¹) * (Ψ (a₀ • z)).1) •
                (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (a₀ • z)).2 : E')) := by
            rw [← mul_smul]
          _ = Φ ((a * a₀⁻¹) * (Ψ (a₀ • z)).1, (Ψ (a₀ • z)).2) := by rw [hΦdef]
      refine ⟨O, hO_open, ha₀O, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · have hpair : ((a * a₀⁻¹) * (Ψ (a₀ • z)).1, (Ψ (a₀ • z)).2) ∈ V_G ×ˢ V_W := ⟨ha, ha₀W⟩
        change a • z ∈ U₁
        rw [haz a]
        exact (hp_map _ hpair).1
      · have hpair : ((a * a₀⁻¹) * (Ψ (a₀ • z)).1, (Ψ (a₀ • z)).2) ∈ V_G ×ˢ V_W := ⟨ha, ha₀W⟩
        dsimp only [f]
        rw [haz a, (hp_map _ hpair).2]
    classical
    let gmap : ↥ℬ → W := fun B ↦ if hB : B.1.Nonempty then f hB.some else 0
    have hfS_sub : f '' S ⊆ Set.range gmap := by
      rintro _ ⟨a₀, ha₀, rfl⟩
      obtain ⟨O, hO_open, ha₀O, _, hOconst⟩ := hf_loc a₀ ha₀
      obtain ⟨B, hBℬ, ha₀B, hBO⟩ := hℬ_basis.exists_subset_of_mem_open ha₀O hO_open
      have hBne : B.Nonempty := ⟨a₀, ha₀B⟩
      refine ⟨⟨B, hBℬ⟩, ?_⟩
      simp only [gmap, dite_eq_left hBne]
      exact hOconst hBne.some (hBO hBne.some_mem)
    have hcount_img : (f '' S).Countable := (Set.countable_range gmap).mono hfS_sub
    let πW : M → W := fun y ↦ (Ψ y).2
    have hsub_img : πW '' (N ∩ MulAction.orbit G z) ⊆ f '' S := by
      rintro _ ⟨y, ⟨hyN, a, rfl⟩, rfl⟩
      exact ⟨a, (hN_sub hyN).2, rfl⟩
    have hcount_π : (πW '' (N ∩ MulAction.orbit G z)).Countable := hcount_img.mono hsub_img
    have hconn_π : IsPreconnected (πW '' (N ∩ MulAction.orbit G z)) :=
      (hN_conn z).image πW
        ((continuous_snd.comp_continuousOn (Ψ.contMDiffOn.continuousOn)).mono
          fun y ⟨hyN, _⟩ ↦ hU₁_sub (hN_sub hyN).2)
    have hsub_π := countable_isPreconnected_subsingleton_normed hcount_π hconn_π
    exact hsub_π ⟨g • z, ⟨hU₂_subN hgz, g, rfl⟩, rfl⟩ ⟨z, ⟨hU₂_subN hz, 1, one_smul G z⟩, rfl⟩
  have hρ₀_rmf : IsRightMovingFrameOn U₂ ρ₀ := by
    intro z hz g hgz
    have hw := h_w_eq hz hgz
    have hσ_mem : (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) ∈ U := by
      have hp : (1, (Ψ z).2) ∈ B_G ×ˢ B_W := ⟨h1BG, hz.2.2⟩
      have hU2 : Φ (1, (Ψ z).2) ∈ U₂ := by
        refine ⟨(hp_map (1, (Ψ z).2) ⟨hBG_sub h1BG, hBW_sub hz.2.2⟩).1, ?_⟩
        change Ψ (Φ (1, (Ψ z).2)) ∈ B_G ×ˢ B_W
        rw [(hp_map (1, (Ψ z).2) ⟨hBG_sub h1BG, hBW_sub hz.2.2⟩).2]
        exact hp
      have hU_sub : Φ (1, (Ψ z).2) ∈ U := (hN_sub (hU₂_subN hU2)).1
      rw [hΦdef] at hU_sub
      dsimp only at hU_sub
      rwa [one_smul] at hU_sub
    have hsmul_eq : (Ψ (g • z)).1 •
        (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) =
        (g * (Ψ z).1) • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) := by
      have h1 : (Ψ (g • z)).1 •
          (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) = g • z := by
        calc (Ψ (g • z)).1 •
              (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E'))
            = (Ψ (g • z)).1 •
                (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (g • z)).2 : E')) := by
              rw [hw]
          _ = Φ (Ψ (g • z)) := by rw [hΦdef]
          _ = g • z := (hy_map (g • z) hgz.1).2
      have h2 : (g * (Ψ z).1) •
          (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) = g • z := by
        calc (g * (Ψ z).1) •
              (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E'))
            = g • ((Ψ z).1 •
                (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E'))) := mul_smul _ _ _
          _ = g • Φ (Ψ z) := by rw [hΦdef]
          _ = g • z := by rw [(hy_map z hz.1).2]
      exact h1.trans h2.symm
    have hact_eq : (((g * (Ψ z).1)⁻¹ * (Ψ (g • z)).1)) •
        ((extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E'))) =
        (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ z).2 : E')) := by
      rw [mul_smul, hsmul_eq, inv_smul_smul]
    have h_g_eq : (Ψ (g • z)).1 = g * (Ψ z).1 := by
      have h1 := hfree hσ_mem _ hact_eq
      exact (inv_mul_eq_one.mp h1).symm
    dsimp only [ρ₀]
    rw [h_g_eq, mul_inv_rev]
  let K := (fun w : W ↦ (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E'))) '' B_W
  let V : Set M := ⋃ g : G, (fun y : M ↦ g⁻¹ • y) ⁻¹' U₂
  have hV_open : IsOpen V := isOpen_iUnion fun g ↦ hU₂_open.preimage (continuous_const_smul g⁻¹)
  have hU₂V : U₂ ⊆ V := fun y hy ↦ Set.mem_iUnion.mpr ⟨1, by simpa using hy⟩
  have hKV : K ⊆ V := by
    rintro _ ⟨w, hwB, rfl⟩
    refine hU₂V ?_
    have hw : (1, w) ∈ V_G ×ˢ V_W := ⟨hBG_sub h1BG, hBW_sub hwB⟩
    have hΦ1w : Φ (1, w) = (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E')) := by
      rw [hΦdef]; exact one_smul G _
    dsimp only
    rw [← hΦ1w]
    refine ⟨(hp_map (1, w) hw).1, ?_⟩
    change Ψ (Φ (1, w)) ∈ B_G ×ˢ B_W
    rw [(hp_map (1, w) hw).2]
    exact ⟨h1BG, hwB⟩
  have hx₀K : x₀ ∈ K := ⟨0, h0BW, by
    dsimp only
    rw [Submodule.coe_zero, add_zero, (extChartAt I' x₀).left_inv (mem_extChartAt_source x₀)]⟩
  have hx₀V : x₀ ∈ V := hKV hx₀K
  have hV_inv : ∀ ⦃z : M⦄, z ∈ V → ∀ g : G, g • z ∈ V := by
    intro z hz h
    obtain ⟨g₀, hg₀⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨h * g₀, ?_⟩
    change ((h * g₀)⁻¹ • (h • z)) ∈ U₂
    rwa [mul_inv_rev, mul_smul, inv_smul_smul]
  have hK_reg : IsRegularCrossSectionOn (G := G) V K := by
    refine ⟨hV_inv, fun z hz ↦ ?_⟩
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hz
    change g⁻¹ • z ∈ U₂ at hg
    let y := g⁻¹ • z
    let h := (Ψ y).1
    let w := (Ψ y).2
    refine ⟨h⁻¹ * g⁻¹, ⟨⟨w, hg.2.2, ?_⟩, fun b hb ↦ ?_⟩⟩
    · rw [mul_smul]
      have hy_eq : h • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E')) = y := by
        calc h • (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E'))
            = Φ (Ψ y) := by rw [hΦdef]
          _ = y := (hy_map y hg.1).2
      dsimp only
      change (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + (w : E')) = h⁻¹ • y
      rw [← hy_eq, inv_smul_smul]
    · rcases hb with ⟨w', hw'B, hbw'⟩
      have hbw_eq : (b * g) • y = Φ (1, w') := by
        rw [mul_smul, show g • y = z from smul_inv_smul g z, ← hbw', hΦdef]
        exact (one_smul G _).symm
      have hΦ1w' : Φ (1, w') ∈ U₂ := by
        have hw' : (1, w') ∈ V_G ×ˢ V_W := ⟨hBG_sub h1BG, hBW_sub hw'B⟩
        refine ⟨(hp_map (1, w') hw').1, ?_⟩
        change Ψ (Φ (1, w')) ∈ B_G ×ˢ B_W
        rw [(hp_map (1, w') hw').2]
        exact ⟨h1BG, hw'B⟩
      have heq_rmf := hρ₀_rmf hg (b * g) (hbw_eq ▸ hΦ1w')
      have hρ_one : ρ₀ (Φ (1, w')) = 1 := by
        dsimp only [ρ₀]
        rw [(hp_map (1, w') ⟨hBG_sub h1BG, hBW_sub hw'B⟩).2, inv_one]
      rw [hbw_eq, hρ_one] at heq_rmf
      have hprod1 : (1 : G) = ρ₀ y * (b * g)⁻¹ := heq_rmf
      have hbg_eq : b * g = ρ₀ y := by
        have := congrArg (· * (b * g)) hprod1
        simpa [mul_assoc] using this
      calc b = (b * g) * g⁻¹ := by simp [mul_assoc]
        _ = h⁻¹ * g⁻¹ := by rw [hbg_eq]
  let ρ := rightMovingFrameOfSection hK_reg
  have hρ_smooth : ContMDiffOn I' I ∞ ρ V := by
    intro z hz
    obtain ⟨g₀, hg₀⟩ := Set.mem_iUnion.mp hz
    let Vz : Set M := (fun y : M ↦ g₀⁻¹ • y) ⁻¹' U₂
    have hVz_open : IsOpen Vz := hU₂_open.preimage (continuous_const_smul g₀⁻¹)
    have hzVz : z ∈ Vz := hg₀
    have hVz_sub : Vz ⊆ V := fun y hy ↦ Set.mem_iUnion.mpr ⟨g₀, hy⟩
    have hloc_eq : Set.EqOn ρ (fun y ↦ ρ₀ (g₀⁻¹ • y) * g₀⁻¹) Vz := by
      intro y hy
      have hyV := hVz_sub hy
      symm
      apply rightMovingFrameOfSection_unique hK_reg hyV
      refine ⟨(Ψ (g₀⁻¹ • y)).2, hy.2.2, ?_⟩
      have heq_y : (Ψ (g₀⁻¹ • y)).1 •
          (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (g₀⁻¹ • y)).2 : E')) = g₀⁻¹ • y := by
        calc (Ψ (g₀⁻¹ • y)).1 •
              (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (g₀⁻¹ • y)).2 : E'))
            = Φ (Ψ (g₀⁻¹ • y)) := by rw [hΦdef]
          _ = g₀⁻¹ • y := (hy_map (g₀⁻¹ • y) hy.1).2
      dsimp only
      calc (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (g₀⁻¹ • y)).2 : E'))
          = ρ₀ (g₀⁻¹ • y) • ((Ψ (g₀⁻¹ • y)).1 •
              (extChartAt I' x₀).symm (extChartAt I' x₀ x₀ + ((Ψ (g₀⁻¹ • y)).2 : E'))) := by
            dsimp only [ρ₀]; rw [inv_smul_smul]
        _ = ρ₀ (g₀⁻¹ • y) • (g₀⁻¹ • y) := by rw [heq_y]
        _ = (ρ₀ (g₀⁻¹ • y) * g₀⁻¹) • y := (mul_smul _ _ _).symm
    have h_act_smooth : ContMDiff I' I' ∞ (fun y : M ↦ g₀⁻¹ • y) :=
      (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).comp
        (contMDiff_const.prodMk contMDiff_id)
    have h_loc_smooth : ContMDiffOn I' I ∞ (fun y : M ↦ ρ₀ (g₀⁻¹ • y) * g₀⁻¹) Vz :=
      (contMDiff_mul_right (I := I) (n := ∞) (a := g₀⁻¹)).comp_contMDiffOn
        (hρ₀_smooth.comp h_act_smooth.contMDiffOn fun y hy ↦ hy)
    exact (((h_loc_smooth.congr hloc_eq) z hzVz).contMDiffAt
      (hVz_open.mem_nhds hzVz)).contMDiffWithinAt
  refine ⟨V, K, ρ, hV_open, hx₀V, hKV, hx₀K, hρ_smooth,
    rightMovingFrameOfSection_isInvariantRightMovingFrameOn hK_reg, hK_reg,
    isSmoothCrossSectionOn_of_chartSlice hx₀_iso hW hΦdef hU₁ hU₁_sub hBG_open h1BG hBG_sub
      hBG_src hBW_open hBW_sub hp_map hy_map V,
    fun z hz ↦ rightMovingFrameOfSection_mem hK_reg hz⟩

/-- **Global/regular Fels--Olver (1999) Theorem 4.4**: a smooth equivariant right moving frame
exists on an open neighborhood of `x₀` if and only if the action is free and regular on an open
neighborhood of `x₀` (for any second-countable finite-dimensional real Lie group `G`). -/
theorem exists_isRightMovingFrameOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [SecondCountableTopology G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] (x₀ : M) :
    (∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ ρ : M → G, ContMDiffOn I' I ∞ ρ U ∧ IsRightMovingFrameOn U ρ) ↔
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ MulAction.IsFreeOn G U ∧ IsRegularActionOn I G I' U := by
  let _ : ContinuousMul G := ⟨(contMDiff_mul I ∞).continuous⟩
  let _ : ContinuousInv G := ⟨(_root_.contMDiff_inv I ∞).continuous⟩
  let _ : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).continuous⟩
  constructor
  · rintro ⟨U, hU, hx₀, ρ, hρ_smooth, hρ_rmf⟩
    refine ⟨U, hU, hx₀, hρ_rmf.isFreeOn,
      (IsLocallyFreeOn.of_isFreeOn hρ_rmf.isFreeOn).isSemiRegularActionOn, fun x hx W₀ hW₀ ↦ ?_⟩
    have hx_iso : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
      (isLocallyFreeOn_iff_isotropy_eq_bot (I := I) (I' := I') U).mp
        (IsLocallyFreeOn.of_isFreeOn hρ_rmf.isFreeOn) hx
    obtain ⟨W, V_G, V_W, U_x, _, hVG, h1VG, hVW, h0VW, hU_x, _, Φ, Ψ, hΦdef, hU_x_sub, _,
      hΦ_smooth, _, hp_map, hy_map⟩ := exists_chartSlice_movingFrame_data (I := I) (I' := I') hx_iso
    let W₁ := U ∩ interior W₀
    have hW₁_open : IsOpen W₁ := hU.inter isOpen_interior
    have hxW₁ : x ∈ W₁ := ⟨hx, mem_interior_iff_mem_nhds.mpr hW₀⟩
    have hΦ0 : Φ (1, 0) = x := by
      rw [hΦdef]; dsimp only
      rw [Submodule.coe_zero, add_zero, (extChartAt I' x).left_inv (mem_extChartAt_source x),
        one_smul]
    have hΦ_cont0 : ContinuousAt Φ ((1 : G), (0 : W)) :=
      hΦ_smooth.continuousOn.continuousAt ((hVG.prod hVW).mem_nhds ⟨h1VG, h0VW⟩)
    have hnhdsW₁ : Φ ⁻¹' W₁ ∈ 𝓝 ((1 : G), (0 : W)) :=
      hΦ_cont0.preimage_mem_nhds (by simpa [hΦ0] using hW₁_open.mem_nhds hxW₁)
    have hnhds_VW : (V_G ×ˢ V_W) ∈ 𝓝 ((1 : G), (0 : W)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (hVG.mem_nhds h1VG) (hVW.mem_nhds h0VW)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem hnhdsW₁ hnhds_VW)
    let O_G := interior A
    let O_W := interior B
    have hOG_open : IsOpen O_G := isOpen_interior
    have h1OG : (1 : G) ∈ O_G := mem_interior_iff_mem_nhds.mpr hA
    have hOW_open : IsOpen O_W := isOpen_interior
    have h0OW : (0 : W) ∈ O_W := mem_interior_iff_mem_nhds.mpr hB
    have hOG_sub : O_G ⊆ V_G := fun g hg ↦
      ((hAB (⟨interior_subset hg, interior_subset h0OW⟩ : (g, (0 : W)) ∈ A ×ˢ B)).2).1
    have hOW_sub : O_W ⊆ V_W := fun w hw ↦
      ((hAB (⟨interior_subset h1OG, interior_subset hw⟩ : ((1 : G), w) ∈ A ×ˢ B)).2).2
    let σ : W → M := fun w ↦ (extChartAt I' x).symm (extChartAt I' x x + (w : E'))
    have hσ_eq : ∀ w : W, Φ (1, w) = σ w := fun w ↦ by rw [hΦdef]; exact one_smul G _
    have hσ_cont : ContinuousAt σ 0 := by
      have h1 : ContinuousAt (fun w : W ↦ Φ (1, w)) 0 :=
        hΦ_cont0.comp (continuous_const.prodMk continuous_id).continuousAt
      simpa [hσ_eq] using h1
    have hρ_cont : ContinuousAt ρ (σ 0) := by
      have hσ0 : σ 0 = x := by
        dsimp only [σ]
        rw [Submodule.coe_zero, add_zero, (extChartAt I' x).left_inv (mem_extChartAt_source x)]
      rw [hσ0]
      exact hρ_smooth.continuousOn.continuousAt (hU.mem_nhds hx)
    have hsnd : ContinuousAt (fun p : W × W ↦ σ p.2) (0, 0) :=
      ContinuousAt.comp (g := σ) (f := Prod.snd) (x := ((0 : W), (0 : W)))
        hσ_cont continuousAt_snd
    have hfst : ContinuousAt (fun p : W × W ↦ σ p.1) (0, 0) :=
      ContinuousAt.comp (g := σ) (f := Prod.fst) (x := ((0 : W), (0 : W)))
        hσ_cont continuousAt_fst
    have hf_cont : ContinuousAt (fun p : W × W ↦ (ρ (σ p.2))⁻¹ * ρ (σ p.1)) (0, 0) :=
      (ContinuousAt.comp (g := ρ) (f := fun p : W × W ↦ σ p.2) (x := ((0 : W), (0 : W)))
        hρ_cont hsnd).inv.mul
        (ContinuousAt.comp (g := ρ) (f := fun p : W × W ↦ σ p.1) (x := ((0 : W), (0 : W)))
          hρ_cont hfst)
    have hnhds_BW : (fun p : W × W ↦ (ρ (σ p.2))⁻¹ * ρ (σ p.1)) ⁻¹' O_G ∈ 𝓝 ((0 : W), (0 : W)) :=
      hf_cont.preimage_mem_nhds (by simpa using hOG_open.mem_nhds h1OG)
    obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := mem_nhds_prod_iff.mp hnhds_BW
    let B_W := interior (O_W ∩ (B₁ ∩ B₂))
    have hBW_open : IsOpen B_W := isOpen_interior
    have h0BW : (0 : W) ∈ B_W :=
      mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (hOW_open.mem_nhds h0OW)
        (Filter.inter_mem hB₁ hB₂))
    have hBW_sub_OW : B_W ⊆ O_W := interior_subset.trans inter_subset_left
    have hBW_sub_VW : B_W ⊆ V_W := hBW_sub_OW.trans hOW_sub
    have hBW_mul : ∀ w₁ ∈ B_W, ∀ w₂ ∈ B_W, (ρ (σ w₂))⁻¹ * ρ (σ w₁) ∈ O_G := fun w₁ hw₁ w₂ hw₂ ↦
      hB₁₂ (⟨(interior_subset hw₁).2.1, (interior_subset hw₂).2.2⟩ : (w₁, w₂) ∈ B₁ ×ˢ B₂)
    obtain ⟨B_G, hBG_open, hBG_conn, h1BG, hBG_sub_OG⟩ :=
      exists_open_connected_ball_subset (I := I) hOG_open h1OG
    have hBG_sub_VG : B_G ⊆ V_G := hBG_sub_OG.trans hOG_sub
    let N := U_x ∩ Ψ ⁻¹' (B_G ×ˢ B_W)
    have hN_open : IsOpen N :=
      (Ψ.contMDiffOn.mono hU_x_sub).continuousOn.isOpen_inter_preimage hU_x
        (hBG_open.prod hBW_open)
    have hxN : x ∈ N := by
      have hp : (1, (0 : W)) ∈ V_G ×ˢ V_W := ⟨h1VG, h0VW⟩
      rw [← hΦ0]
      refine ⟨(hp_map _ hp).1, ?_⟩
      change Ψ (Φ (1, 0)) ∈ B_G ×ˢ B_W
      rw [(hp_map _ hp).2]
      exact ⟨h1BG, h0BW⟩
    have hN_sub_W₀ : N ⊆ W₀ := fun y ⟨hyU_x, hyP⟩ ↦ by
      have hmem : Ψ y ∈ A ×ˢ B := ⟨interior_subset (hBG_sub_OG hyP.1),
        interior_subset (hBW_sub_OW hyP.2)⟩
      have hΦy : Φ (Ψ y) ∈ W₁ := (hAB hmem).1
      rw [(hy_map y hyU_x).2] at hΦy
      exact interior_subset hΦy.2
    refine ⟨N, hN_open.mem_nhds hxN, hN_sub_W₀, fun y ↦ ?_⟩
    by_cases hne : (N ∩ MulAction.orbit G y).Nonempty
    · obtain ⟨z₀, hz₀N, hz₀orb⟩ := hne
      let w₀ := (Ψ z₀).2
      have hw₀B : w₀ ∈ B_W := hz₀N.2.2
      have hΦz₀ : Φ (Ψ z₀) = z₀ := (hy_map z₀ hz₀N.1).2
      have horb_eq : MulAction.orbit G y = MulAction.orbit G (σ w₀) := by
        have horb1 : MulAction.orbit G z₀ = MulAction.orbit G y := MulAction.orbit_eq_iff.mpr hz₀orb
        have h_g0_eq : (Ψ z₀).1 • σ w₀ = z₀ := by
          simpa [σ, w₀, hΦdef] using hΦz₀
        exact horb1.symm.trans (MulAction.orbit_eq_iff.mpr ⟨(Ψ z₀).1, h_g0_eq⟩)
      have hinter_eq : N ∩ MulAction.orbit G y = (fun g : G ↦ g • σ w₀) '' B_G := by
        ext z
        constructor
        · rintro ⟨hzN, hzorb⟩
          rw [horb_eq] at hzorb
          obtain ⟨h, hh⟩ := hzorb
          dsimp only at hh
          let w₁ := (Ψ z).2
          have hw₁B : w₁ ∈ B_W := hzN.2.2
          have hΦz : Φ (Ψ z) = z := (hy_map z hzN.1).2
          have hz_eq : (Ψ z).1 • σ w₁ = z := by
            simpa [σ, w₁, hΦdef] using hΦz
          let k := (Ψ z).1⁻¹ * h
          have hk_eq : k • σ w₀ = σ w₁ := by
            calc k • σ w₀ = (Ψ z).1⁻¹ • (h • σ w₀) := mul_smul _ _ _
              _ = (Ψ z).1⁻¹ • z := congrArg _ hh
              _ = (Ψ z).1⁻¹ • ((Ψ z).1 • σ w₁) := congrArg _ hz_eq.symm
              _ = σ w₁ := inv_smul_smul _ _
          have hσ_U : ∀ {w : W}, w ∈ B_W → σ w ∈ U := fun {w} hwB ↦ by
            have hmem : ((1 : G), w) ∈ A ×ˢ B :=
              ⟨interior_subset h1OG, interior_subset (hBW_sub_OW hwB)⟩
            rw [← hσ_eq w]
            exact (hAB hmem).1.1
          have hk_rmf : ρ (σ w₁) = ρ (σ w₀) * k⁻¹ := by
            rw [← hk_eq]; exact hρ_rmf (hσ_U hw₀B) k (hk_eq ▸ hσ_U hw₁B)
          have hk_val : k = (ρ (σ w₁))⁻¹ * ρ (σ w₀) := by
            have := congrArg (fun a : G ↦ (ρ (σ w₁))⁻¹ * a * k) hk_rmf
            simpa [mul_assoc] using this
          have hk_OG : k ∈ O_G := hk_val ▸ hBW_mul w₀ hw₀B w₁ hw₁B
          have hΦ_eq : Φ (k, w₀) = Φ (1, w₁) := by
            rw [hΦdef]; dsimp only; rw [one_smul]; exact hk_eq
          have hkw₀_eq := congrArg Ψ hΦ_eq
          rw [(hp_map (k, w₀) ⟨hOG_sub hk_OG, hBW_sub_VW hw₀B⟩).2,
            (hp_map (1, w₁) ⟨h1VG, hBW_sub_VW hw₁B⟩).2] at hkw₀_eq
          have hw01 : w₀ = w₁ := (Prod.ext_iff.mp hkw₀_eq).2
          refine ⟨(Ψ z).1, hzN.2.1, ?_⟩; dsimp only; rw [hw01]; exact hz_eq
        · rintro ⟨g, hgB, rfl⟩
          have hgV : g ∈ V_G := hBG_sub_VG hgB
          have hgw_eq : g • σ w₀ = Φ (g, w₀) := by rw [hΦdef]
          refine ⟨?_, by rw [horb_eq]; exact ⟨g, rfl⟩⟩
          change g • σ w₀ ∈ N
          rw [hgw_eq]
          refine ⟨(hp_map (g, w₀) ⟨hgV, hBW_sub_VW hw₀B⟩).1, ?_⟩
          change Ψ (Φ (g, w₀)) ∈ B_G ×ˢ B_W
          rw [(hp_map (g, w₀) ⟨hgV, hBW_sub_VW hw₀B⟩).2]; exact ⟨hgB, hw₀B⟩
      rw [hinter_eq]
      exact hBG_conn.isPreconnected.image (fun g : G ↦ g • σ w₀)
        (continuous_id.smul continuous_const).continuousOn
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty
  · rintro ⟨U, hU, hx₀, hfree, hreg⟩
    obtain ⟨V, _, ρ, hV, hx₀V, _, _, hρ_smooth, hρ_inv, _, _, _⟩ :=
      exists_isInvariantRightMovingFrameOn_and_isSmoothCrossSectionOn hU hx₀ hfree hreg
    exact ⟨V, hV, hx₀V, ρ, hρ_smooth, hρ_inv.isRightMovingFrameOn⟩

end MovingFrameExistence

end LieGroup
