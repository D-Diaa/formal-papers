/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Tilings, Period Bounds, and Self-Similar Aperiodicity

Topological, metric, and Lebesgue measure-theoretic foundations for region and full-space tilings,
translational periods and period subgroups, uniform inradius period lower bounds,
contracting-composition self-similar aperiodicity, Euclidean local finiteness, and planar and
dyadic sharpness benchmarks. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.EuclideanGeometry.IsRegionTiling`, `PaperLib.EuclideanGeometry.IsSpaceTiling`:
  region and full-space tilings by index collections with nonempty pairwise disjoint interiors.
* `PaperLib.EuclideanGeometry.HasTilingPeriod`, `PaperLib.EuclideanGeometry.IsPeriodicTiling`,
  `PaperLib.EuclideanGeometry.tilingPeriodAddSubgroup`: translational periods, periodicity, and the
  additive period subgroup under an additive shift action.
* `PaperLib.EuclideanGeometry.unitSquareAt`, `PaperLib.EuclideanGeometry.intGridCorner`,
  `PaperLib.EuclideanGeometry.unitSquareTile`, `PaperLib.EuclideanGeometry.intGridTiling`,
  `PaperLib.EuclideanGeometry.dyadicIntervalTiling`,
  `PaperLib.EuclideanGeometry.dyadicUnitSubinterval`: canonical integer unit-square grid tiling
  and dyadic interval sharpness constructions.

## Main results

* `PaperLib.EuclideanGeometry.IsRegionTiling.subset`,
  `PaperLib.EuclideanGeometry.IsRegionTiling.union`,
  `PaperLib.EuclideanGeometry.isRegionTiling_image_injective_iff`,
  `PaperLib.EuclideanGeometry.isRegionTiling_image_homeomorph_iff`,
  `PaperLib.EuclideanGeometry.isRegionTiling_image_affineEquiv_iff`: restriction, union,
  reindexing, and homeomorphic, isometric, and invertible-affine tiling invariances.
* `PaperLib.EuclideanGeometry.two_mul_le_norm_of_hasTilingPeriod`,
  `PaperLib.EuclideanGeometry.tilingPeriodAddSubgroup_inter_ball_eq_singleton_zero`: uniform
  inradius period lower bound `2 * r ≤ ‖a‖` and metric discreteness of the period subgroup.
* `PaperLib.EuclideanGeometry.not_isPeriodicTiling_of_contracting_composition`,
  `PaperLib.EuclideanGeometry.not_isPeriodicTiling_of_isSpaceTiling_smul_composition`:
  contracting-composition self-similar aperiodicity in real normed spaces.
* `PaperLib.EuclideanGeometry.finite_inter_ball_of_pairwiseDisjoint_interior`,
  `PaperLib.EuclideanGeometry.ncard_inter_ball_le_of_pairwiseDisjoint_interior`,
  `PaperLib.EuclideanGeometry.finite_inter_isBounded_of_pairwiseDisjoint_interior`: Lebesgue
  volume-packing local finiteness and explicit ball-intersection cardinality bounds on `ℝᵈ`.
* `PaperLib.EuclideanGeometry.isSpaceTiling_intGridTiling`,
  `PaperLib.EuclideanGeometry.isPeriodicTiling_intGridTiling`,
  `PaperLib.EuclideanGeometry.one_le_norm_of_hasTilingPeriod_intGridTiling`,
  `PaperLib.EuclideanGeometry.exists_periodic_contracting_family_without_uniform_inradius`,
  `PaperLib.EuclideanGeometry.infinite_inter_ball_dyadicUnitSubinterval`: sharpness of the period
  lower bound and necessity of uniform positive inradius.

## References

* L. Sadun, *Topology of Tiling Spaces*, University Lecture Series **46**, American Mathematical
  Society, Providence, RI, 2008, doi:10.1090/ulect/046.

## Tags

tiling, Euclidean space, periodic tiling, aperiodicity, local finiteness, volume packing
-/

public section

namespace PaperLib.EuclideanGeometry

open Filter Topology

/-! ### 1. Region tilings, full-space tilings, and geometric invariances -/

section RegionAndSpaceTilings

variable {E E' ι κ : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- A collection `T` of tile indices is a region tiling of `U ⊆ E` with respect to `reg : ι → Set E`
if every tile in `T` has nonempty topological interior, distinct tiles in `T` have disjoint open
interiors, and `⋃ t ∈ T, reg t = U`. -/
@[expose] def IsRegionTiling (reg : ι → Set E) (U : Set E) (T : Set ι) : Prop :=
  (∀ t ∈ T, (interior (reg t)).Nonempty) ∧
    T.PairwiseDisjoint (fun t ↦ interior (reg t)) ∧ (⋃ t ∈ T, reg t) = U

/-- Definitional unfolding of `IsRegionTiling`. -/
theorem isRegionTiling_def (reg : ι → Set E) (U : Set E) (T : Set ι) :
    IsRegionTiling reg U T = ((∀ t ∈ T, (interior (reg t)).Nonempty) ∧
      T.PairwiseDisjoint (fun t ↦ interior (reg t)) ∧ (⋃ t ∈ T, reg t) = U) := rfl

/-- Characterization of `IsRegionTiling` by nonempty pairwise-disjoint interiors and exact cover. -/
@[grind =]
theorem isRegionTiling_iff {reg : ι → Set E} {U : Set E} {T : Set ι} :
    IsRegionTiling reg U T ↔ (∀ t ∈ T, (interior (reg t)).Nonempty) ∧
      T.PairwiseDisjoint (fun t ↦ interior (reg t)) ∧ (⋃ t ∈ T, reg t) = U := Iff.rfl

/-- Every tile in a region tiling has nonempty topological interior. -/
theorem IsRegionTiling.interior_nonempty {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : IsRegionTiling reg U T) {t : ι} (ht : t ∈ T) : (interior (reg t)).Nonempty := h.1 t ht

/-- Distinct tiles in a region tiling have pairwise disjoint open interiors. -/
theorem IsRegionTiling.pairwiseDisjoint_interior {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : IsRegionTiling reg U T) : T.PairwiseDisjoint (fun t ↦ interior (reg t)) := h.2.1

/-- The regions indexed by a region tiling of `U` cover `U` exactly. -/
theorem IsRegionTiling.iUnion_eq {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : IsRegionTiling reg U T) : (⋃ t ∈ T, reg t) = U := h.2.2

/-- A collection `T` of tile indices is a full-space tiling of `E` if it tiles `Set.univ`. -/
@[expose] def IsSpaceTiling (reg : ι → Set E) (T : Set ι) : Prop := IsRegionTiling reg Set.univ T

/-- Definitional unfolding of `IsSpaceTiling`. -/
theorem isSpaceTiling_def (reg : ι → Set E) (T : Set ι) :
    IsSpaceTiling reg T = IsRegionTiling reg Set.univ T := rfl

/-- Characterization of `IsSpaceTiling` as a region tiling of `Set.univ`. -/
@[simp, grind =]
theorem isSpaceTiling_iff {reg : ι → Set E} {T : Set ι} :
    IsSpaceTiling reg T ↔ IsRegionTiling reg Set.univ T := Iff.rfl

/-- The empty tile set is a region tiling of `U` if and only if `U` is empty. -/
@[simp, grind =]
theorem isRegionTiling_empty_iff {reg : ι → Set E} {U : Set E} :
    IsRegionTiling reg U ∅ ↔ U = ∅ := by
  simp [isRegionTiling_iff, eq_comm]

/-- In a nonempty topological space, every full-space tiling is nonempty. -/
theorem IsSpaceTiling.nonempty [Nonempty E] {reg : ι → Set E} {T : Set ι}
    (h : IsSpaceTiling reg T) : T.Nonempty := by
  by_contra hT
  rw [Set.not_nonempty_iff_eq_empty] at hT
  subst hT
  exact Set.univ_nonempty.ne_empty (isRegionTiling_empty_iff.mp h)

/-- A singleton `{t₀}` tiles `reg t₀` if and only if `reg t₀` has nonempty interior. -/
@[simp, grind =]
theorem isRegionTiling_singleton_iff {reg : ι → Set E} {t₀ : ι} :
    IsRegionTiling reg (reg t₀) {t₀} ↔ (interior (reg t₀)).Nonempty := by
  simp [isRegionTiling_iff]

/-- Every tile in a region tiling has nonempty region. -/
theorem IsRegionTiling.nonempty_reg {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : IsRegionTiling reg U T) {t : ι} (ht : t ∈ T) : (reg t).Nonempty :=
  (h.interior_nonempty ht).mono interior_subset

/-- Every tile in a region tiling is contained in the tiled region `U`. -/
theorem IsRegionTiling.subset_of_mem {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : IsRegionTiling reg U T) {t : ι} (ht : t ∈ T) : reg t ⊆ U :=
  h.iUnion_eq ▸ Set.subset_biUnion_of_mem ht

/-- Because tiles have nonempty pairwise disjoint open interiors, `reg` is injective on `T`. -/
theorem IsRegionTiling.injOn_reg {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : IsRegionTiling reg U T) : T.InjOn reg := by
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra hne
  obtain ⟨x, hx⟩ := h.interior_nonempty ht₁
  exact Set.disjoint_left.mp (h.pairwiseDisjoint_interior ht₁ ht₂ hne) hx
    (by dsimp only; rwa [← heq])

/-- Restricting a region tiling `T` to `S ⊆ T` yields a region tiling of `⋃ t ∈ S, reg t`. -/
theorem IsRegionTiling.subset {reg : ι → Set E} {U : Set E} {T S : Set ι}
    (h : IsRegionTiling reg U T) (hST : S ⊆ T) : IsRegionTiling reg (⋃ t ∈ S, reg t) S :=
  ⟨fun t ht ↦ h.1 t (hST ht), h.2.1.subset hST, rfl⟩

/-- Merging two region tilings whose distinct tiles have disjoint open interiors yields a region
tiling of the union of their covered regions. -/
theorem IsRegionTiling.union {reg : ι → Set E} {U₁ U₂ : Set E} {T₁ T₂ : Set ι}
    (h₁ : IsRegionTiling reg U₁ T₁) (h₂ : IsRegionTiling reg U₂ T₂)
    (hdisj : ∀ t₁ ∈ T₁, ∀ t₂ ∈ T₂, t₁ ≠ t₂ → Disjoint (interior (reg t₁)) (interior (reg t₂))) :
    IsRegionTiling reg (U₁ ∪ U₂) (T₁ ∪ T₂) := by
  refine ⟨fun t ht ↦ ht.elim (h₁.1 t) (h₂.1 t), fun t₁ ht₁ t₂ ht₂ hne ↦ ?_, ?_⟩
  · rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂
    · exact h₁.2.1 ht₁ ht₂ hne
    · exact hdisj t₁ ht₁ t₂ ht₂ hne
    · exact (hdisj t₂ ht₂ t₁ ht₁ hne.symm).symm
    · exact h₂.2.1 ht₁ ht₂ hne
  · rw [Set.biUnion_union, h₁.2.2, h₂.2.2]

/-- Injective reindexing preserves and reflects region tilings. -/
theorem isRegionTiling_image_injective_iff {reg : ι → Set E} {U : Set E} {f : κ → ι}
    (hf : Function.Injective f) {S : Set κ} :
    IsRegionTiling reg U (f '' S) ↔ IsRegionTiling (reg ∘ f) U S := by
  refine ⟨fun ⟨hne, hdisj, hunion⟩ ↦ ⟨fun s hs ↦ hne (f s) ⟨s, hs, rfl⟩,
    fun s₁ hs₁ s₂ hs₂ hne' ↦ hdisj ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ (hf.ne hne'), ?_⟩,
    fun ⟨hne, hdisj, hunion⟩ ↦ ⟨fun _ ⟨s, hs, h⟩ ↦ h ▸ hne s hs,
      fun _ ⟨s₁, hs₁, h₁⟩ _ ⟨s₂, hs₂, h₂⟩ hne' ↦
        h₁ ▸ h₂ ▸ hdisj hs₁ hs₂ fun hs ↦ hne' (h₁ ▸ h₂ ▸ congrArg f hs), ?_⟩⟩ <;>
    simpa only [Set.biUnion_image, Function.comp_apply] using hunion

/-- Injective reindexing preserves and reflects full-space tilings. -/
theorem isSpaceTiling_image_injective_iff {reg : ι → Set E} {f : κ → ι}
    (hf : Function.Injective f) {S : Set κ} :
    IsSpaceTiling reg (f '' S) ↔ IsSpaceTiling (reg ∘ f) S :=
  isRegionTiling_image_injective_iff hf

/-- Bijective reindexing along `e : κ ≃ ι` preserves and reflects region tilings. -/
theorem isRegionTiling_equiv_iff {reg : ι → Set E} {U : Set E} (e : κ ≃ ι) {S : Set κ} :
    IsRegionTiling reg U (e '' S) ↔ IsRegionTiling (reg ∘ e) U S :=
  isRegionTiling_image_injective_iff e.injective

/-- Homeomorphisms preserve and reflect region tilings. -/
theorem isRegionTiling_image_homeomorph_iff {reg : ι → Set E} {U : Set E} {T : Set ι}
    (h : E ≃ₜ E') : IsRegionTiling (fun t ↦ h '' reg t) (h '' U) T ↔ IsRegionTiling reg U T := by
  refine ⟨fun ⟨hne, hdisj, hunion⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hne, hdisj, hunion⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    have h1 : (interior (h '' reg t)).Nonempty := hne t ht
    rw [← h.image_interior] at h1
    exact h1.of_image
  · intro t₁ ht₁ t₂ ht₂ hne'
    have hd : Disjoint (interior (h '' reg t₁)) (interior (h '' reg t₂)) := hdisj ht₁ ht₂ hne'
    rwa [← h.image_interior, ← h.image_interior, Set.disjoint_image_iff h.injective] at hd
  · apply h.injective.image_injective
    rwa [Set.image_iUnion₂]
  · intro t ht
    rw [← h.image_interior]
    exact (hne t ht).image h
  · intro t₁ ht₁ t₂ ht₂ hne'
    change Disjoint (interior (h '' reg t₁)) (interior (h '' reg t₂))
    rw [← h.image_interior, ← h.image_interior, Set.disjoint_image_iff h.injective]
    exact hdisj ht₁ ht₂ hne'
  · rw [← Set.image_iUnion₂, hunion]

/-- Homeomorphisms preserve and reflect full-space tilings. -/
theorem isSpaceTiling_image_homeomorph_iff {reg : ι → Set E} {T : Set ι} (h : E ≃ₜ E') :
    IsSpaceTiling (fun t ↦ h '' reg t) T ↔ IsSpaceTiling reg T := by
  rw [isSpaceTiling_iff, isSpaceTiling_iff, ← Set.image_univ_of_surjective h.surjective]
  exact isRegionTiling_image_homeomorph_iff h

end RegionAndSpaceTilings

section IsometryInvariances

variable {M M' ι : Type*} [PseudoMetricSpace M] [PseudoMetricSpace M']

/-- Surjective metric isometries preserve and reflect region tilings. -/
theorem isRegionTiling_image_isometryEquiv_iff {reg : ι → Set M} {U : Set M} {T : Set ι}
    (g : M ≃ᵢ M') : IsRegionTiling (fun t ↦ g '' reg t) (g '' U) T ↔ IsRegionTiling reg U T :=
  isRegionTiling_image_homeomorph_iff g.toHomeomorph

/-- Surjective metric isometries preserve and reflect full-space tilings. -/
theorem isSpaceTiling_image_isometryEquiv_iff {reg : ι → Set M} {T : Set ι} (g : M ≃ᵢ M') :
    IsSpaceTiling (fun t ↦ g '' reg t) T ↔ IsSpaceTiling reg T :=
  isSpaceTiling_image_homeomorph_iff g.toHomeomorph

end IsometryInvariances

section ContinuousAffineInvariances

variable {V₁ P₁ V₂ P₂ ι : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
  [TopologicalSpace P₁] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂] [TopologicalSpace P₂]

/-- Continuous real affine equivalences preserve and reflect region tilings. -/
theorem isRegionTiling_image_continuousAffineEquiv_iff {reg : ι → Set P₁} {U : Set P₁}
    {T : Set ι} (A : P₁ ≃ᴬ[ℝ] P₂) :
    IsRegionTiling (fun t ↦ A '' reg t) (A '' U) T ↔ IsRegionTiling reg U T :=
  isRegionTiling_image_homeomorph_iff A.toHomeomorph

/-- Continuous real affine equivalences preserve and reflect full-space tilings. -/
theorem isSpaceTiling_image_continuousAffineEquiv_iff {reg : ι → Set P₁} {T : Set ι}
    (A : P₁ ≃ᴬ[ℝ] P₂) : IsSpaceTiling (fun t ↦ A '' reg t) T ↔ IsSpaceTiling reg T :=
  isSpaceTiling_image_homeomorph_iff A.toHomeomorph

end ContinuousAffineInvariances

section FiniteDimAffineInvariances

variable {V V' ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- Finite-dimensional real affine equivalences preserve and reflect region tilings. -/
theorem isRegionTiling_image_affineEquiv_iff {reg : ι → Set V} {U : Set V} {T : Set ι}
    (A : V ≃ᵃ[ℝ] V') : IsRegionTiling (fun t ↦ A '' reg t) (A '' U) T ↔ IsRegionTiling reg U T :=
  isRegionTiling_image_homeomorph_iff ⟨A.toEquiv, A.toAffineMap.continuous_of_finiteDimensional,
    A.symm.toAffineMap.continuous_of_finiteDimensional⟩

/-- Finite-dimensional real affine equivalences preserve and reflect full-space tilings. -/
theorem isSpaceTiling_image_affineEquiv_iff {reg : ι → Set V} {T : Set ι} (A : V ≃ᵃ[ℝ] V') :
    IsSpaceTiling (fun t ↦ A '' reg t) T ↔ IsSpaceTiling reg T :=
  isSpaceTiling_image_homeomorph_iff ⟨A.toEquiv, A.toAffineMap.continuous_of_finiteDimensional,
    A.symm.toAffineMap.continuous_of_finiteDimensional⟩

end FiniteDimAffineInvariances

section TranslationAndSmulInvariances

variable {ι : Type*}

/-- Left vector translation preserves and reflects region tilings. -/
theorem isRegionTiling_image_add_left_iff {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {reg : ι → Set G} {U : Set G} {T : Set ι} (a : G) :
    IsRegionTiling (fun t ↦ (a + ·) '' reg t) ((a + ·) '' U) T ↔ IsRegionTiling reg U T :=
  isRegionTiling_image_homeomorph_iff (Homeomorph.addLeft a)

/-- Nonzero scalar dilation on a real normed space preserves and reflects region tilings. -/
theorem isRegionTiling_image_smul_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {reg : ι → Set V} {U : Set V} {T : Set ι} {c : ℝ} (hc : c ≠ 0) :
    IsRegionTiling (fun t ↦ (c • ·) '' reg t) ((c • ·) '' U) T ↔ IsRegionTiling reg U T :=
  isRegionTiling_image_homeomorph_iff (Homeomorph.smulOfNeZero c hc)

end TranslationAndSmulInvariances

/-! ### 2. Translational symmetries, periods, and the period subgroup -/

section PeriodsAndSubgroup

variable {E ι : Type*}

/-- An element `a : E` is a period of `T : Set ι` under `shift` if `shift a '' T = T`. -/
@[expose] def HasTilingPeriod (shift : E → ι → ι) (T : Set ι) (a : E) : Prop :=
  shift a '' T = T

/-- Definitional unfolding of `HasTilingPeriod`. -/
theorem hasTilingPeriod_def (shift : E → ι → ι) (T : Set ι) (a : E) :
    HasTilingPeriod shift T a = (shift a '' T = T) := rfl

/-- Characterization of `HasTilingPeriod` as set invariance under `shift a`. -/
@[simp, grind =]
theorem hasTilingPeriod_iff {shift : E → ι → ι} {T : Set ι} {a : E} :
    HasTilingPeriod shift T a ↔ shift a '' T = T := Iff.rfl

/-- Applying a period shift `shift a` maps every tile in `T` back into `T`. -/
theorem HasTilingPeriod.shift_mem {shift : E → ι → ι} {T : Set ι} {a : E}
    (h : HasTilingPeriod shift T a) {t : ι} (ht : t ∈ T) : shift a t ∈ T :=
  h ▸ ⟨t, ht, rfl⟩

/-- A tile collection `T` is periodic under `shift` if it admits a nonzero period `a ≠ 0`. -/
@[expose] def IsPeriodicTiling [Zero E] (shift : E → ι → ι) (T : Set ι) : Prop :=
  ∃ a : E, a ≠ 0 ∧ HasTilingPeriod shift T a

/-- Definitional unfolding of `IsPeriodicTiling`. -/
theorem isPeriodicTiling_def [Zero E] (shift : E → ι → ι) (T : Set ι) :
    IsPeriodicTiling shift T = (∃ a : E, a ≠ 0 ∧ HasTilingPeriod shift T a) := rfl

/-- Characterization of `IsPeriodicTiling` by existence of a nonzero period. -/
@[grind =]
theorem isPeriodicTiling_iff [Zero E] {shift : E → ι → ι} {T : Set ι} :
    IsPeriodicTiling shift T ↔ ∃ a : E, a ≠ 0 ∧ HasTilingPeriod shift T a := Iff.rfl

/-- A tile collection `T` is non-periodic if and only if every period of `T` equals `0`. -/
theorem not_isPeriodicTiling_iff [Zero E] {shift : E → ι → ι} {T : Set ι} :
    ¬ IsPeriodicTiling shift T ↔ ∀ a : E, HasTilingPeriod shift T a → a = 0 := by
  simp only [isPeriodicTiling_iff, not_exists, not_and]
  exact ⟨fun h a ha ↦ Classical.not_not.mp (fun hne ↦ h a hne ha), fun h a hne ha ↦ hne (h a ha)⟩

/-- Shifting a region tiling `T` along any translation-compatible `shift a` tiles `(a + ·) '' U`. -/
theorem IsRegionTiling.image_shift [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {reg : ι → Set E} {shift : E → ι → ι} {U : Set E} {T : Set ι} {a : E}
    (hT : IsRegionTiling reg U T) (hshift : ∀ t ∈ T, reg (shift a t) = (a + ·) '' reg t) :
    IsRegionTiling reg ((a + ·) '' U) (shift a '' T) := by
  have htr := (isRegionTiling_image_add_left_iff a).mpr hT
  refine ⟨fun _ ⟨t, ht, hs⟩ ↦ hs ▸ (hshift t ht).symm ▸ htr.1 t ht, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    change Disjoint (interior (reg (shift a t₁))) (interior (reg (shift a t₂)))
    rw [hshift t₁ ht₁, hshift t₂ ht₂]
    exact htr.2.1 ht₁ ht₂ fun h ↦ hne (congrArg (shift a) h)
  · rw [Set.biUnion_image, Set.iUnion₂_congr hshift, htr.2.2]

/-- Shifting a full-space tiling `T` along any translation-compatible `shift a` tiles `E`. -/
theorem IsSpaceTiling.image_shift [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {reg : ι → Set E} {shift : E → ι → ι} {T : Set ι} {a : E} (hT : IsSpaceTiling reg T)
    (hshift : ∀ t ∈ T, reg (shift a t) = (a + ·) '' reg t) : IsSpaceTiling reg (shift a '' T) := by
  have h := IsRegionTiling.image_shift hT hshift
  rwa [Set.image_univ_of_surjective (add_left_surjective a)] at h

/-- If `T` tiles `U` with period `a` under a translation-compatible shift, `(a + ·) '' U = U`. -/
theorem IsRegionTiling.image_add_left_eq_of_hasTilingPeriod [Add E] [TopologicalSpace E]
    {reg : ι → Set E} {shift : E → ι → ι} {U : Set E} {T : Set ι} {a : E}
    (hT : IsRegionTiling reg U T) (hshift : ∀ t ∈ T, reg (shift a t) = (a + ·) '' reg t)
    (hper : HasTilingPeriod shift T a) : (a + ·) '' U = U := by
  rw [← hT.iUnion_eq, Set.image_iUnion₂, ← Set.iUnion₂_congr hshift, ← Set.biUnion_image, hper]

/-- If `shift 0` fixes every element of `T`, then `0` is a period of `T`. -/
theorem HasTilingPeriod.zero [Zero E] {shift : E → ι → ι} {T : Set ι}
    (h0 : ∀ t ∈ T, shift 0 t = t) : HasTilingPeriod shift T 0 :=
  (Set.image_congr h0).trans (Set.image_id T)

/-- Closure of periods under addition when `shift (a + b)` factors as `shift a ∘ shift b`. -/
theorem HasTilingPeriod.add [Add E] {shift : E → ι → ι} {T : Set ι} {a b : E}
    (ha : HasTilingPeriod shift T a) (hb : HasTilingPeriod shift T b)
    (hadd : ∀ t, shift (a + b) t = shift a (shift b t)) : HasTilingPeriod shift T (a + b) := by
  rw [hasTilingPeriod_iff] at ha hb ⊢
  rw [show shift (a + b) = shift a ∘ shift b from funext hadd, Set.image_comp, hb, ha]

/-- Closure of periods under negation for an additive shift action on `ι`. -/
theorem HasTilingPeriod.neg [AddGroup E] {shift : E → ι → ι} {T : Set ι} {a : E}
    (ha : HasTilingPeriod shift T a) (h0 : ∀ t, shift 0 t = t)
    (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) : HasTilingPeriod shift T (-a) := by
  rw [hasTilingPeriod_iff] at ha ⊢
  refine Set.Subset.antisymm ?_ fun t ht ↦
    ⟨shift a t, ha ▸ ⟨t, ht, rfl⟩, by rw [← hadd, neg_add_cancel, h0]⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [← ha] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  rwa [← hadd, neg_add_cancel, h0]

/-- Closure of periods under subtraction for an additive shift action on `ι`. -/
theorem HasTilingPeriod.sub [AddGroup E] {shift : E → ι → ι} {T : Set ι} {a b : E}
    (ha : HasTilingPeriod shift T a) (hb : HasTilingPeriod shift T b) (h0 : ∀ t, shift 0 t = t)
    (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) : HasTilingPeriod shift T (a - b) :=
  sub_eq_add_neg a b ▸ ha.add (hb.neg h0 hadd) (hadd a (-b))

/-- Closure of periods under natural-number multiples for an additive shift action on `ι`. -/
theorem HasTilingPeriod.nsmul [AddMonoid E] {shift : E → ι → ι} {T : Set ι} {a : E}
    (ha : HasTilingPeriod shift T a) (h0 : ∀ t, shift 0 t = t)
    (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) (n : ℕ) :
    HasTilingPeriod shift T (n • a) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact HasTilingPeriod.zero fun t _ ↦ h0 t
  | succ k ih =>
    rw [succ_nsmul]
    exact ih.add ha (hadd (k • a) a)

/-- Closure of periods under integer multiples for an additive shift action on `ι`. -/
theorem HasTilingPeriod.zsmul [AddGroup E] {shift : E → ι → ι} {T : Set ι} {a : E}
    (ha : HasTilingPeriod shift T a) (h0 : ∀ t, shift 0 t = t)
    (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) (k : ℤ) :
    HasTilingPeriod shift T (k • a) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact ha.nsmul h0 hadd n
  | negSucc n =>
    rw [negSucc_zsmul]
    exact (ha.nsmul h0 hadd (n + 1)).neg h0 hadd

/-- The additive subgroup of periods of `T` with respect to an additive shift action `shift`. -/
@[expose] def tilingPeriodAddSubgroup [AddGroup E] (shift : E → ι → ι) (h0 : ∀ t, shift 0 t = t)
    (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) (T : Set ι) : AddSubgroup E where
  carrier := {a : E | HasTilingPeriod shift T a}
  zero_mem' := HasTilingPeriod.zero fun t _ ↦ h0 t
  add_mem' ha hb := ha.add hb (hadd _ _)
  neg_mem' ha := ha.neg h0 hadd

/-- Carrier set of `tilingPeriodAddSubgroup`. -/
theorem tilingPeriodAddSubgroup_def [AddGroup E] (shift : E → ι → ι) (h0 : ∀ t, shift 0 t = t)
    (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) (T : Set ι) :
    (tilingPeriodAddSubgroup shift h0 hadd T : Set E) = {a : E | HasTilingPeriod shift T a} := rfl

/-- Membership characterization for `tilingPeriodAddSubgroup`. -/
@[simp, grind =]
theorem mem_tilingPeriodAddSubgroup_iff [AddGroup E] {shift : E → ι → ι}
    {h0 : ∀ t, shift 0 t = t} {hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)}
    {T : Set ι} {a : E} :
    a ∈ tilingPeriodAddSubgroup shift h0 hadd T ↔ HasTilingPeriod shift T a := Iff.rfl

/-- Under an additive shift action, `T` is periodic iff its period subgroup is nontrivial. -/
theorem isPeriodicTiling_iff_tilingPeriodAddSubgroup_ne_bot [AddGroup E] {shift : E → ι → ι}
    (h0 : ∀ t, shift 0 t = t) (hadd : ∀ x y t, shift (x + y) t = shift x (shift y t)) (T : Set ι) :
    IsPeriodicTiling shift T ↔ tilingPeriodAddSubgroup shift h0 hadd T ≠ ⊥ := by
  rw [ne_eq, AddSubgroup.eq_bot_iff_forall]
  simp only [mem_tilingPeriodAddSubgroup_iff, isPeriodicTiling_iff]
  exact ⟨fun ⟨a, hne, ha⟩ h ↦ hne (h a ha), fun h ↦ by
    push Not at h
    obtain ⟨a, ha, hne⟩ := h
    exact ⟨a, hne, ha⟩⟩

end PeriodsAndSubgroup

/-! ### 3. Bounded-tile fixed-point freeness and uniform inradius period bound -/

section PeriodBounds

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, no bounded nonempty set equals its left translate by `a ≠ 0`. -/
theorem image_add_left_ne_self_of_isBounded {S : Set E} (hS : Bornology.IsBounded S)
    (hne : S.Nonempty) {a : E} (ha : a ≠ 0) : (a + ·) '' S ≠ S := by
  intro heq
  obtain ⟨x₀, hx₀⟩ := hne
  have hmem : ∀ n : ℕ, (n : ℝ) • a + x₀ ∈ S := fun n ↦ by
    induction n with
    | zero => simpa using hx₀
    | succ k ih =>
      have hstep : a + ((k : ℝ) • a + x₀) ∈ S := heq ▸ ⟨(k : ℝ) • a + x₀, ih, rfl⟩
      rwa [show ((k + 1 : ℕ) : ℝ) • a + x₀ = a + ((k : ℝ) • a + x₀) by
        push_cast; rw [add_smul, one_smul]; abel]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖x₀‖) / ‖a‖)
  have hgt : C + ‖x₀‖ < (n : ℝ) * ‖a‖ := (div_lt_iff₀ (norm_pos_iff.mpr ha)).mp hn
  have hle : (n : ℝ) * ‖a‖ ≤ C + ‖x₀‖ := calc
    (n : ℝ) * ‖a‖ = ‖((n : ℝ) • a + x₀) - x₀‖ := by
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ ‖(n : ℝ) • a + x₀‖ + ‖x₀‖ := norm_sub_le _ _
    _ ≤ C + ‖x₀‖ := by linarith [hC _ (hmem n)]
  exact hgt.not_ge hle

/-- If `reg t` is bounded and nonempty and `reg (shift a t) = (a + ·) '' reg t`, then no nonzero
vector `a ≠ 0` fixes `t`. -/
theorem shift_ne_self_of_isBounded {reg : ι → Set E} {shift : E → ι → ι} {t : ι} {a : E}
    (hbdd : Bornology.IsBounded (reg t)) (hne : (reg t).Nonempty)
    (hshift : reg (shift a t) = (a + ·) '' reg t) (ha : a ≠ 0) : shift a t ≠ t := fun hfix ↦
  image_add_left_ne_self_of_isBounded hbdd hne ha (by rw [← hshift, hfix])

/-- **Uniform inradius lower bound on nonzero periods**: if `T` has pairwise disjoint open
interiors, `t ∈ T` is bounded and its interior contains `Metric.ball c r` of radius `r > 0`,
`reg (shift a t) = (a + ·) '' reg t`, and `a ≠ 0` is a period of `T`, then `2 * r ≤ ‖a‖`. -/
theorem two_mul_le_norm_of_hasTilingPeriod {reg : ι → Set E} {shift : E → ι → ι}
    {T : Set ι} {t : ι} {c a : E} {r : ℝ} (ht : t ∈ T) (hbdd : Bornology.IsBounded (reg t))
    (hr : 0 < r) (hball : Metric.ball c r ⊆ interior (reg t))
    (hdisj : T.PairwiseDisjoint (fun s ↦ interior (reg s)))
    (hshift : reg (shift a t) = (a + ·) '' reg t) (hper : HasTilingPeriod shift T a) (ha : a ≠ 0) :
    2 * r ≤ ‖a‖ := by
  have hc_mem : c ∈ reg t := interior_subset (hball (Metric.mem_ball_self hr))
  have hne_shift : shift a t ≠ t := shift_ne_self_of_isBounded hbdd ⟨c, hc_mem⟩ hshift ha
  have hd_int : Disjoint (interior (reg t)) (interior (reg (shift a t))) :=
    hdisj ht (hper.shift_mem ht) hne_shift.symm
  have hball_shift : Metric.ball (a + c) r ⊆ interior (reg (shift a t)) := fun y hy ↦ by
    have hint : (a + ·) '' interior (reg t) = interior ((a + ·) '' reg t) :=
      (Homeomorph.addLeft a).image_interior (reg t)
    rw [hshift, ← hint]
    refine ⟨-a + y, hball ?_, by simp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rwa [show (-a + y) - c = y - (a + c) by abel]
  by_contra hlt
  push Not at hlt
  let m : E := c + (1 / 2 : ℝ) • a
  have hm₁ : m ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, show m - c = (1 / 2 : ℝ) • a by simp [m],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hm₂ : m ∈ Metric.ball (a + c) r := by
    have hm_sub : m - (a + c) = (-(1 / 2 : ℝ)) • a := by simp only [m]; module
    rw [Metric.mem_ball, dist_eq_norm, hm_sub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith
  exact Set.disjoint_left.mp hd_int (hball hm₁) (hball_shift hm₂)

/-- Region-tiling specialization of `two_mul_le_norm_of_hasTilingPeriod`. -/
theorem IsRegionTiling.two_mul_le_norm_of_hasTilingPeriod {reg : ι → Set E} {shift : E → ι → ι}
    {U : Set E} {T : Set ι} {t : ι} {c a : E} {r : ℝ} (hT : IsRegionTiling reg U T) (ht : t ∈ T)
    (hbdd : Bornology.IsBounded (reg t)) (hr : 0 < r) (hball : Metric.ball c r ⊆ interior (reg t))
    (hshift : reg (shift a t) = (a + ·) '' reg t) (hper : HasTilingPeriod shift T a) (ha : a ≠ 0) :
    2 * r ≤ ‖a‖ :=
  PaperLib.EuclideanGeometry.two_mul_le_norm_of_hasTilingPeriod ht hbdd hr hball
    hT.pairwiseDisjoint_interior hshift hper ha

/-- Distinct periods `a ≠ b` under an additive shift action are separated by at least `2 * r`. -/
theorem two_mul_le_norm_sub_of_hasTilingPeriod {reg : ι → Set E} {shift : E → ι → ι}
    {T : Set ι} {t : ι} {c a b : E} {r : ℝ} (h0 : ∀ s, shift 0 s = s)
    (hadd : ∀ x y s, shift (x + y) s = shift x (shift y s)) (ht : t ∈ T)
    (hbdd : Bornology.IsBounded (reg t)) (hr : 0 < r) (hball : Metric.ball c r ⊆ interior (reg t))
    (hdisj : T.PairwiseDisjoint (fun s ↦ interior (reg s)))
    (hshift : ∀ x, reg (shift x t) = (x + ·) '' reg t)
    (ha : HasTilingPeriod shift T a) (hb : HasTilingPeriod shift T b) (hab : a ≠ b) :
    2 * r ≤ ‖a - b‖ :=
  two_mul_le_norm_of_hasTilingPeriod ht hbdd hr hball hdisj (hshift (a - b))
    (ha.sub hb h0 hadd) (sub_ne_zero.mpr hab)

/-- Metric discreteness of the period subgroup: `Metric.ball 0 (2 * r)` meets
`tilingPeriodAddSubgroup` only at `0`. -/
theorem tilingPeriodAddSubgroup_inter_ball_eq_singleton_zero {reg : ι → Set E} {shift : E → ι → ι}
    {T : Set ι} {t : ι} {c : E} {r : ℝ} (h0 : ∀ s, shift 0 s = s)
    (hadd : ∀ x y s, shift (x + y) s = shift x (shift y s)) (ht : t ∈ T)
    (hbdd : Bornology.IsBounded (reg t)) (hr : 0 < r) (hball : Metric.ball c r ⊆ interior (reg t))
    (hdisj : T.PairwiseDisjoint (fun s ↦ interior (reg s)))
    (hshift : ∀ x, reg (shift x t) = (x + ·) '' reg t) :
    (tilingPeriodAddSubgroup shift h0 hadd T : Set E) ∩ Metric.ball 0 (2 * r) = {0} := by
  ext a
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_tilingPeriodAddSubgroup_iff,
    Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  refine ⟨fun ⟨ha, hlt⟩ ↦ ?_, fun h ↦ h ▸ ⟨HasTilingPeriod.zero fun s _ ↦ h0 s, by simp; linarith⟩⟩
  by_contra hne
  exact hlt.not_ge (two_mul_le_norm_of_hasTilingPeriod ht hbdd hr hball hdisj (hshift a) ha hne)

end PeriodBounds

/-! ### 4. Contracting composition and self-similar aperiodicity -/

section ContractingComposition

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Contracting-composition self-similar aperiodicity theorem**: if `ℱ` is a family of nonempty
pairwise-interior-disjoint tile collections with bounded tiles of uniform inradius `r > 0`, and for
some `0 ≤ lam < 1` every `T ∈ ℱ` admits a composed `T' ∈ ℱ` transporting every nonzero period `a` of
`T` to a nonzero period `a'` of `T'` with `‖a'‖ ≤ lam * ‖a‖`, then every `T ∈ ℱ` is non-periodic. -/
theorem not_isPeriodicTiling_of_contracting_composition {reg : ι → Set E} {shift : E → ι → ι}
    {ℱ : Set (Set ι)} {r lam : ℝ} (hr : 0 < r) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hne : ∀ T ∈ ℱ, T.Nonempty) (hdisj : ∀ T ∈ ℱ, T.PairwiseDisjoint (fun t ↦ interior (reg t)))
    (hbdd : ∀ T ∈ ℱ, ∀ t ∈ T, Bornology.IsBounded (reg t))
    (hinrad : ∀ T ∈ ℱ, ∀ t ∈ T, ∃ c : E, Metric.ball c r ⊆ interior (reg t))
    (hshift : ∀ a : E, ∀ T ∈ ℱ, ∀ t ∈ T, reg (shift a t) = (a + ·) '' reg t)
    (hcomp : ∀ T ∈ ℱ, ∃ T' ∈ ℱ, ∀ a : E, a ≠ 0 → HasTilingPeriod shift T a →
      ∃ a' : E, a' ≠ 0 ∧ HasTilingPeriod shift T' a' ∧ ‖a'‖ ≤ lam * ‖a‖) :
    ∀ T ∈ ℱ, ¬ IsPeriodicTiling shift T := by
  rintro T₀ hT₀ ⟨a₀, ha₀, hper₀⟩
  -- Step 1: Iterate period contraction to produce nonzero periods of norm `≤ lam ^ n * ‖a₀‖`.
  have hseq : ∀ n : ℕ, ∃ T ∈ ℱ, ∃ a : E,
      a ≠ 0 ∧ HasTilingPeriod shift T a ∧ ‖a‖ ≤ lam ^ n * ‖a₀‖ := fun n ↦ by
    induction n with
    | zero => exact ⟨T₀, hT₀, a₀, ha₀, hper₀, by simp⟩
    | succ k ih =>
      obtain ⟨T_k, hTk, a_k, hak, hperk, hnormk⟩ := ih
      obtain ⟨T', hT', hstep⟩ := hcomp T_k hTk
      obtain ⟨a', ha', hper', hnorm'⟩ := hstep a_k hak hperk
      refine ⟨T', hT', a', ha', hper', hnorm'.trans ?_⟩
      simpa only [← mul_assoc, ← pow_succ'] using mul_le_mul_of_nonneg_left hnormk hlam₀
  -- Step 2: Combine with the uniform inradius period lower bound `2 * r ≤ ‖a_n‖`.
  have hbound : ∀ n : ℕ, 2 * r ≤ lam ^ n * ‖a₀‖ := fun n ↦ by
    obtain ⟨T_n, hTn, a_n, han, hpern, hnormn⟩ := hseq n
    obtain ⟨t_n, htn⟩ := hne T_n hTn
    obtain ⟨c_n, hcn⟩ := hinrad T_n hTn t_n htn
    exact (two_mul_le_norm_of_hasTilingPeriod htn (hbdd T_n hTn t_n htn) hr hcn (hdisj T_n hTn)
      (hshift a_n T_n hTn t_n htn) hpern han).trans hnormn
  -- Step 3: Derive a contradiction as `lam ^ n * ‖a₀‖ → 0 < 2 * r`.
  have htend : Tendsto (fun n : ℕ ↦ lam ^ n * ‖a₀‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀ hlam₁).mul_const ‖a₀‖
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by positivity : 0 < 2 * r))).exists
  exact hN.not_ge (hbound N)

/-- Scalar-contraction specialization for families of full-space tilings: if `0 < |μ| < 1` and
every `T ∈ ℱ` admits `T' ∈ ℱ` transporting every nonzero period `a` of `T` to `μ • a`, then every
`T ∈ ℱ` is non-periodic. -/
theorem not_isPeriodicTiling_of_isSpaceTiling_smul_composition {reg : ι → Set E}
    {shift : E → ι → ι} {ℱ : Set (Set ι)} {r μ : ℝ} (hr : 0 < r) (hμ₀ : μ ≠ 0) (hμ₁ : |μ| < 1)
    (htiling : ∀ T ∈ ℱ, IsSpaceTiling reg T) (hbdd : ∀ T ∈ ℱ, ∀ t ∈ T, Bornology.IsBounded (reg t))
    (hinrad : ∀ T ∈ ℱ, ∀ t ∈ T, ∃ c : E, Metric.ball c r ⊆ interior (reg t))
    (hshift : ∀ a : E, ∀ T ∈ ℱ, ∀ t ∈ T, reg (shift a t) = (a + ·) '' reg t)
    (hcomp : ∀ T ∈ ℱ, ∃ T' ∈ ℱ, ∀ a : E, a ≠ 0 → HasTilingPeriod shift T a →
      HasTilingPeriod shift T' (μ • a)) : ∀ T ∈ ℱ, ¬ IsPeriodicTiling shift T := by
  refine not_isPeriodicTiling_of_contracting_composition hr (abs_nonneg μ) hμ₁
    (fun T hT ↦ (htiling T hT).nonempty) (fun T hT ↦ (htiling T hT).pairwiseDisjoint_interior)
    hbdd hinrad hshift fun T hT ↦ ?_
  obtain ⟨T', hT', hstep⟩ := hcomp T hT
  refine ⟨T', hT', fun a ha hper ↦ ⟨μ • a, smul_ne_zero hμ₀ ha, hstep a ha hper, ?_⟩⟩
  rw [norm_smul, Real.norm_eq_abs]

end ContractingComposition

/-! ### 5. Lebesgue volume packing and local finiteness in Euclidean space -/

section LocalFiniteness

variable {ι : Type*} {d : ℕ}

private lemma finite_and_card_le_inter_ball_aux
    {reg : ι → Set (EuclideanSpace ℝ (Fin d))} {T : Set ι} {D r R : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (hdisj : T.PairwiseDisjoint (fun t ↦ interior (reg t)))
    (hD : 0 ≤ D) (hbdd : ∀ t ∈ T, Bornology.IsBounded (reg t))
    (hdiam : ∀ t ∈ T, Metric.diam (reg t) ≤ D) (hr : 0 < r)
    (hinrad : ∀ t ∈ T, ∃ c : EuclideanSpace ℝ (Fin d), Metric.ball c r ⊆ interior (reg t))
    (hR : 0 < R) (F : Finset ι)
    (hF : (↑F : Set ι) ⊆ {t ∈ T | (reg t ∩ Metric.ball x₀ R).Nonempty}) :
    (F.card : ℝ) ≤ ((R + D) / r) ^ d := by
  -- Step 1: Select an inscribed `r`-ball inside each tile of `F`, all contained in `B(x₀, R + D)`.
  choose c hc using fun t : F ↦ hinrad t.1 (hF t.2).1
  have hRD : 0 < R + D := by linarith
  have hsub_outer : ∀ t : F, Metric.ball (c t) r ⊆ Metric.ball x₀ (R + D) := fun t z hz ↦ by
    obtain ⟨p, hp_reg, hp_ball⟩ := (hF t.2).2
    have hzp : dist z p ≤ D :=
      (Metric.dist_le_diam_of_mem (hbdd t.1 (hF t.2).1) (interior_subset (hc t hz)) hp_reg).trans
        (hdiam t.1 (hF t.2).1)
    rw [Metric.mem_ball] at hp_ball ⊢
    exact (dist_triangle z p x₀).trans_lt (by linarith)
  -- Step 2: Compare `d`-dimensional Lebesgue volumes of the disjoint `r`-balls and `B(x₀, R + D)`.
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) := MeasureTheory.volume
  let ω := μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)
  have hω_top : ω < ⊤ := MeasureTheory.measure_ball_lt_top
  have hdisj_balls : (F.attach : Set {x // x ∈ F}).PairwiseDisjoint
      (fun t ↦ Metric.ball (c t) r) := fun t₁ _ t₂ _ hne ↦
    (hdisj (hF t₁.2).1 (hF t₂.2).1 (Subtype.coe_ne_coe.mpr hne)).mono (hc t₁) (hc t₂)
  have hmeas_le : (∑ t ∈ F.attach, μ (Metric.ball (c t) r)) ≤ μ (Metric.ball x₀ (R + D)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj_balls
      fun _ _ ↦ Metric.isOpen_ball.measurableSet]
    exact MeasureTheory.measure_mono (Set.iUnion₂_subset fun t _ ↦ hsub_outer t)
  have hball_vol : ∀ (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x ρ) = ENNReal.ofReal (ρ ^ d) * ω := fun x ρ hρ ↦ by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using μ.addHaar_ball_of_pos x hρ
  simp only [hball_vol _ hr, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    hball_vol x₀ hRD, ← mul_assoc] at hmeas_le
  -- Step 3: Cancel `ω` and divide by `r ^ d > 0`.
  have hcancel : (F.card : ENNReal) * ENNReal.ofReal (r ^ d) ≤ ENNReal.ofReal ((R + D) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hω_pos.ne' hω_top.ne).mp hmeas_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] at hcancel
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr
    ((ENNReal.ofReal_le_ofReal_iff (pow_nonneg hRD.le d)).mp hcancel)

/-- **Lebesgue volume-packing local finiteness**: in `EuclideanSpace ℝ (Fin d)`, any
pairwise-interior-disjoint family `T` of bounded tiles of diameter `≤ D` (`D ≥ 0`) whose interiors
each contain an open ball of fixed radius `r > 0` has only finitely many tiles intersecting any open
ball `Metric.ball x₀ R`. -/
theorem finite_inter_ball_of_pairwiseDisjoint_interior
    {reg : ι → Set (EuclideanSpace ℝ (Fin d))} {T : Set ι} {D r R : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (hdisj : T.PairwiseDisjoint (fun t ↦ interior (reg t)))
    (hD : 0 ≤ D) (hbdd : ∀ t ∈ T, Bornology.IsBounded (reg t))
    (hdiam : ∀ t ∈ T, Metric.diam (reg t) ≤ D) (hr : 0 < r)
    (hinrad : ∀ t ∈ T, ∃ c : EuclideanSpace ℝ (Fin d), Metric.ball c r ⊆ interior (reg t)) :
    {t ∈ T | (reg t ∩ Metric.ball x₀ R).Nonempty}.Finite := by
  rcases le_or_gt R 0 with hR | hR
  · refine Set.Finite.subset Set.finite_empty fun t ⟨_, p, _, hp⟩ ↦ ?_
    simp [Metric.ball_eq_empty.mpr hR] at hp
  · by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (⌊((R + D) / r) ^ d⌋₊ + 1)
    have hle := finite_and_card_le_inter_ball_aux x₀ hdisj hD hbdd hdiam hr hinrad hR F hF_sub
    have hgt : ((R + D) / r) ^ d < (F.card : ℝ) := by
      rw [hF_card]
      exact_mod_cast Nat.lt_floor_add_one (((R + D) / r) ^ d)
    exact hgt.not_ge hle

/-- Explicit Lebesgue volume-ratio bound on the number of tiles intersecting `Metric.ball x₀ R` for
`R > 0`. -/
theorem ncard_inter_ball_le_of_pairwiseDisjoint_interior
    {reg : ι → Set (EuclideanSpace ℝ (Fin d))} {T : Set ι} {D r R : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (hdisj : T.PairwiseDisjoint (fun t ↦ interior (reg t)))
    (hD : 0 ≤ D) (hbdd : ∀ t ∈ T, Bornology.IsBounded (reg t))
    (hdiam : ∀ t ∈ T, Metric.diam (reg t) ≤ D) (hr : 0 < r)
    (hinrad : ∀ t ∈ T, ∃ c : EuclideanSpace ℝ (Fin d), Metric.ball c r ⊆ interior (reg t))
    (hR : 0 < R) :
    ({t ∈ T | (reg t ∩ Metric.ball x₀ R).Nonempty}.ncard : ℝ) ≤ ((R + D) / r) ^ d := by
  have hfin := finite_inter_ball_of_pairwiseDisjoint_interior (R := R) x₀ hdisj hD hbdd hdiam hr
    hinrad
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finite_and_card_le_inter_ball_aux x₀ hdisj hD hbdd hdiam hr hinrad hR hfin.toFinset
    fun t ht ↦ hfin.mem_toFinset.mp ht

/-- Under bounded diameter and uniform positive inradius in `EuclideanSpace ℝ (Fin d)`, only
finitely many tiles of `T` can intersect any bounded subset `K`. -/
theorem finite_inter_isBounded_of_pairwiseDisjoint_interior
    {reg : ι → Set (EuclideanSpace ℝ (Fin d))} {T : Set ι} {D r : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    (hdisj : T.PairwiseDisjoint (fun t ↦ interior (reg t)))
    (hD : 0 ≤ D) (hbdd : ∀ t ∈ T, Bornology.IsBounded (reg t))
    (hdiam : ∀ t ∈ T, Metric.diam (reg t) ≤ D) (hr : 0 < r)
    (hinrad : ∀ t ∈ T, ∃ c : EuclideanSpace ℝ (Fin d), Metric.ball c r ⊆ interior (reg t)) :
    {t ∈ T | (reg t ∩ K).Nonempty}.Finite := by
  obtain ⟨R, hsub⟩ := hK.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  exact (finite_inter_ball_of_pairwiseDisjoint_interior (R := R) 0
    hdisj hD hbdd hdiam hr hinrad).subset fun _ ⟨ht, p, hp₁, hp₂⟩ ↦ ⟨ht, p, hp₁, hsub hp₂⟩

end LocalFiniteness

/-! ### 6. Planar grid benchmarks and sharpness of uniform positive inradius -/

section Benchmarks

private lemma coord_mem_Ioo_of_ball_subset {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ε a b : ℝ} (hε : 0 < ε) (hball : Metric.ball x ε ⊆ S)
    (i : Fin d) (hIcc : ∀ y ∈ S, a ≤ y i ∧ y i ≤ b) : a < x i ∧ x i < b := by
  have hnorm : ‖(ε / 2) • EuclideanSpace.single i (1 : ℝ)‖ < ε := by
    rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    linarith
  have hsub := hIcc _ (hball (show dist (x - (ε / 2) • EuclideanSpace.single i 1) x < ε by
    simpa [dist_eq_norm] using hnorm))
  have hadd := hIcc _ (hball (show dist (x + (ε / 2) • EuclideanSpace.single i 1) x < ε by
    simpa [dist_eq_norm] using hnorm))
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    ↓reduceIte, smul_eq_mul, mul_one] at hsub hadd
  exact ⟨by linarith [hsub.1], by linarith [hadd.2]⟩

private lemma image_affine_Icc {a b c d : ℝ} (ha : 0 < a) :
    (fun x ↦ a * x + b) '' Set.Icc c d = Set.Icc (a * c + b) (a * d + b) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨(y - b) / a,
    ⟨(le_div_iff₀' ha).mpr (by linarith [h1]), (div_le_iff₀' ha).mpr (by linarith [h2])⟩,
    by field_simp; ring⟩⟩
  rintro ⟨x, ⟨h1, h2⟩, rfl⟩
  exact ⟨by nlinarith [h1, ha], by nlinarith [h2, ha]⟩

/-- Closed axis-parallel unit square `[v 0, v 0 + 1] × [v 1, v 1 + 1]` at lower-left corner `v`. -/
@[expose] def unitSquareAt (v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | v 0 ≤ x 0 ∧ x 0 ≤ v 0 + 1 ∧ v 1 ≤ x 1 ∧ x 1 ≤ v 1 + 1}

/-- Definitional unfolding of `unitSquareAt`. -/
theorem unitSquareAt_def (v : EuclideanSpace ℝ (Fin 2)) :
    unitSquareAt v = {x | v 0 ≤ x 0 ∧ x 0 ≤ v 0 + 1 ∧ v 1 ≤ x 1 ∧ x 1 ≤ v 1 + 1} := rfl

/-- Coordinatewise membership characterization for `unitSquareAt`. -/
@[grind =]
theorem mem_unitSquareAt_iff {v x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareAt v ↔ v 0 ≤ x 0 ∧ x 0 ≤ v 0 + 1 ∧ v 1 ≤ x 1 ∧ x 1 ≤ v 1 + 1 := Iff.rfl

/-- Embedding `(m, n) ↦ (m, n)` of `ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def intGridCorner (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (p.1 : ℝ) + EuclideanSpace.single 1 (p.2 : ℝ)

/-- Definitional unfolding of `intGridCorner`. -/
theorem intGridCorner_def (p : ℤ × ℤ) :
    intGridCorner p = EuclideanSpace.single 0 (p.1 : ℝ) + EuclideanSpace.single 1 (p.2 : ℝ) := rfl

/-- First coordinate of `intGridCorner p`. -/
@[simp, grind =]
theorem intGridCorner_apply_zero (p : ℤ × ℤ) : intGridCorner p 0 = p.1 := by
  simp [intGridCorner_def]

/-- Second coordinate of `intGridCorner p`. -/
@[simp, grind =]
theorem intGridCorner_apply_one (p : ℤ × ℤ) : intGridCorner p 1 = p.2 := by
  simp [intGridCorner_def]

/-- The integer lattice embedding `intGridCorner` is injective. -/
theorem intGridCorner_injective : Function.Injective intGridCorner := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Prod.ext (by simpa using congrArg (fun x ↦ x 0) h) (by simpa using congrArg (fun x ↦ x 1) h)

/-- Closed unit-square tile `[m, m + 1] × [n, n + 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def unitSquareTile (p : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitSquareAt (intGridCorner p)

/-- Definitional unfolding of `unitSquareTile`. -/
theorem unitSquareTile_def (p : ℤ × ℤ) : unitSquareTile p = unitSquareAt (intGridCorner p) := rfl

/-- Coordinatewise membership characterization for `unitSquareTile`. -/
@[grind =]
theorem mem_unitSquareTile_iff {p : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareTile p ↔
      (p.1 : ℝ) ≤ x 0 ∧ x 0 ≤ p.1 + 1 ∧ (p.2 : ℝ) ≤ x 1 ∧ x 1 ≤ p.2 + 1 := by
  simp [unitSquareTile_def, mem_unitSquareAt_iff]

/-- The integer corner lattice `Λ = Set.range intGridCorner` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def intGridTiling : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range intGridCorner

/-- Definitional unfolding of `intGridTiling`. -/
theorem intGridTiling_def : intGridTiling = Set.range intGridCorner := rfl

/-- Membership characterization for `intGridTiling`. -/
@[grind =]
theorem mem_intGridTiling_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ intGridTiling ↔ ∃ p : ℤ × ℤ, intGridCorner p = v := Iff.rfl

/-- Exact open interior `(v 0, v 0 + 1) × (v 1, v 1 + 1)` of `unitSquareAt v`. -/
theorem interior_unitSquareAt (v : EuclideanSpace ℝ (Fin 2)) :
    interior (unitSquareAt v) =
      {x | v 0 < x 0 ∧ x 0 < v 0 + 1 ∧ v 1 < x 1 ∧ x 1 < v 1 + 1} := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (interior_maximal
    (fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩)
    ((isOpen_lt continuous_const hc0).and ((isOpen_lt hc0 continuous_const).and
      ((isOpen_lt continuous_const hc1).and (isOpen_lt hc1 continuous_const)))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨h0a, h0b⟩ := coord_mem_Ioo_of_ball_subset hε hball 0 fun _ hy ↦ ⟨hy.1, hy.2.1⟩
  obtain ⟨h1a, h1b⟩ := coord_mem_Ioo_of_ball_subset hε hball 1 fun _ hy ↦ ⟨hy.2.2.1, hy.2.2.2⟩
  exact ⟨h0a, h0b, h1a, h1b⟩

/-- Every unit square `unitSquareAt v` is bounded with diameter at most `√2`. -/
theorem isBounded_and_diam_unitSquareAt_le (v : EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded (unitSquareAt v) ∧ Metric.diam (unitSquareAt v) ≤ Real.sqrt 2 := by
  have hdist : ∀ x ∈ unitSquareAt v, ∀ y ∈ unitSquareAt v, dist x y ≤ Real.sqrt 2 := by
    intro x hx y hy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    apply Real.sqrt_le_sqrt
    have h0 : (x 0 - y 0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1, hy.1, hy.2.1]
    have h1 : (x 1 - y 1) ^ 2 ≤ 1 := by nlinarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
    simpa only [Real.dist_eq, sq_abs] using by linarith
  exact ⟨Metric.isBounded_iff.mpr ⟨Real.sqrt 2, hdist⟩,
    Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) hdist⟩

/-- The open disk of radius `1 / 2` at `v + (1 / 2, 1 / 2)` lies in `interior (unitSquareAt v)`. -/
theorem ball_subset_interior_unitSquareAt (v : EuclideanSpace ℝ (Fin 2)) :
    Metric.ball (v + EuclideanSpace.single 0 (1 / 2 : ℝ) + EuclideanSpace.single 1 (1 / 2 : ℝ))
      (1 / 2) ⊆ interior (unitSquareAt v) := by
  let c := v + EuclideanSpace.single 0 (1 / 2 : ℝ) + EuclideanSpace.single 1 (1 / 2 : ℝ)
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h0 : |z 0 - (v 0 + 1 / 2)| < 1 / 2 := by
    simpa [c] using (PiLp.norm_apply_le _ 0).trans_lt hz
  have h1 : |z 1 - (v 1 + 1 / 2)| < 1 / 2 := by
    simpa [c] using (PiLp.norm_apply_le _ 1).trans_lt hz
  rw [abs_lt] at h0 h1
  rw [interior_unitSquareAt]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Translation compatibility: `unitSquareAt (a + v) = (a + ·) '' unitSquareAt v`. -/
theorem unitSquareAt_add (a v : EuclideanSpace ℝ (Fin 2)) :
    unitSquareAt (a + v) = (a + ·) '' unitSquareAt v := by
  ext x
  refine ⟨fun hx ↦ ⟨x - a, ?_, by simp⟩, fun ⟨y, hy, h⟩ ↦ h ▸ ?_⟩
  · simp only [mem_unitSquareAt_iff, PiLp.add_apply, PiLp.sub_apply] at hx ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [mem_unitSquareAt_iff, PiLp.add_apply] at hy ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The `ℤ × ℤ` family `[m, m + 1] × [n, n + 1]` is a full-space tiling of `ℝ²`. -/
theorem isSpaceTiling_unitSquareTile : IsSpaceTiling unitSquareTile (Set.univ : Set (ℤ × ℤ)) := by
  have hInt {a b : ℤ} {r : ℝ} (hab : a ≠ b) (ha : (a : ℝ) < r ∧ r < a + 1)
      (hb : (b : ℝ) < r ∧ r < b + 1) : False := by
    rcases lt_or_gt_of_ne hab with h | h
    · linarith [ha.2, hb.1, show (a : ℝ) + 1 ≤ b by exact_mod_cast Int.add_one_le_iff.mpr h]
    · linarith [hb.2, ha.1, show (b : ℝ) + 1 ≤ a by exact_mod_cast Int.add_one_le_iff.mpr h]
  refine ⟨fun p _ ↦ ⟨_, ball_subset_interior_unitSquareAt (intGridCorner p)
    (Metric.mem_ball_self (by norm_num))⟩, fun p₁ _ p₂ _ hne ↦ ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    dsimp only at hx₁ hx₂
    rw [unitSquareTile_def, interior_unitSquareAt] at hx₁ hx₂
    simp only [Set.mem_ofPred_eq, intGridCorner_apply_zero, intGridCorner_apply_one] at hx₁ hx₂
    exact (not_and_or.mp (mt (fun h : p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 ↦ Prod.ext h.1 h.2) hne)).elim
      (fun h ↦ hInt h ⟨hx₁.1, hx₁.2.1⟩ ⟨hx₂.1, hx₂.2.1⟩)
      (fun h ↦ hInt h ⟨hx₁.2.2.1, hx₁.2.2.2⟩ ⟨hx₂.2.2.1, hx₂.2.2.2⟩)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, mem_unitSquareTile_iff, iff_true]
    exact ⟨(⌊x 0⌋, ⌊x 1⌋), trivial, Int.floor_le (x 0), (Int.lt_floor_add_one (x 0)).le,
      Int.floor_le (x 1), (Int.lt_floor_add_one (x 1)).le⟩

/-- The integer corner lattice `intGridTiling` is a full-space tiling under `unitSquareAt`. -/
theorem isSpaceTiling_intGridTiling : IsSpaceTiling unitSquareAt intGridTiling := by
  rw [intGridTiling_def, ← Set.image_univ,
    isSpaceTiling_image_injective_iff intGridCorner_injective]
  exact isSpaceTiling_unitSquareTile

/-- The basis vector `(1, 0)` is a period of `intGridTiling` of norm `2 * (1 / 2) = 1`. -/
theorem hasTilingPeriod_intGridTiling_single_zero :
    HasTilingPeriod (· + ·) intGridTiling (EuclideanSpace.single 0 (1 : ℝ)) ∧
      ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 2 * (1 / 2 : ℝ) := by
  refine ⟨?_, by rw [PiLp.norm_single]; norm_num⟩
  rw [hasTilingPeriod_iff]
  ext v
  simp only [Set.mem_image, mem_intGridTiling_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨m, n⟩, rfl⟩, rfl⟩
    exact ⟨(m + 1, n), by ext i; fin_cases i <;> simp [intGridCorner_def, Int.cast_add, add_comm]⟩
  · rintro ⟨⟨m, n⟩, rfl⟩
    refine ⟨intGridCorner (m - 1, n), ⟨(m - 1, n), rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [intGridCorner_def, Int.cast_sub]

/-- The planar integer unit-square grid `intGridTiling` is a periodic full-space tiling. -/
theorem isPeriodicTiling_intGridTiling : IsPeriodicTiling (· + ·) intGridTiling :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), fun h0 ↦ by
    have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun x ↦ x 0) h0
    norm_num at h1, hasTilingPeriod_intGridTiling_single_zero.1⟩

/-- Every nonzero period `a` of `intGridTiling` satisfies `1 ≤ ‖a‖`, attained by `(1, 0)`. -/
theorem one_le_norm_of_hasTilingPeriod_intGridTiling {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ≠ 0) (hper : HasTilingPeriod (· + ·) intGridTiling a) : 1 ≤ ‖a‖ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intGridTiling :=
    ⟨(0, 0), by ext i; fin_cases i <;> simp [intGridCorner_def]⟩
  linarith [IsRegionTiling.two_mul_le_norm_of_hasTilingPeriod isSpaceTiling_intGridTiling h0_mem
    (isBounded_and_diam_unitSquareAt_le 0).1 (by norm_num : (0 : ℝ) < 1 / 2)
    (ball_subset_interior_unitSquareAt 0) (unitSquareAt_add a 0) hper ha]

/-- The `k`-th dyadic closed-interval tiling `{[m * 2⁻¹ ^ k, (m + 1) * 2⁻¹ ^ k] | m : ℤ}` of `ℝ`. -/
@[expose] noncomputable def dyadicIntervalTiling (k : ℕ) : Set (Set ℝ) :=
  Set.range fun m : ℤ ↦ Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ k) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k)

/-- Definitional unfolding of `dyadicIntervalTiling`. -/
theorem dyadicIntervalTiling_def (k : ℕ) : dyadicIntervalTiling k =
    Set.range fun m : ℤ ↦ Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ k) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k) := rfl

/-- Membership characterization for `dyadicIntervalTiling`. -/
@[grind =]
theorem mem_dyadicIntervalTiling_iff {k : ℕ} {S : Set ℝ} : S ∈ dyadicIntervalTiling k ↔
    ∃ m : ℤ, Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ k) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k) = S := Iff.rfl

/-- **Sharpness of uniform positive inradius**: `Set.range dyadicIntervalTiling` consists of
periodic full-space tilings of `ℝ` with bounded tiles of nonempty open interior and admits a
`1 / 2`-contracting period transport, yet every member has nonzero periods down to `0`. -/
theorem exists_periodic_contracting_family_without_uniform_inradius :
    let shift : ℝ → Set ℝ → Set ℝ := fun a S ↦ (a + ·) '' S
    let ℱ : Set (Set (Set ℝ)) := Set.range dyadicIntervalTiling
    (∀ T ∈ ℱ, IsSpaceTiling id T) ∧
      (∀ T ∈ ℱ, ∀ S ∈ T, Bornology.IsBounded S ∧ (interior S).Nonempty ∧
        Metric.ball (0 : ℝ) 0 ⊆ interior S) ∧
      (∀ T ∈ ℱ, ∃ T' ∈ ℱ, ∀ a : ℝ, a ≠ 0 → HasTilingPeriod shift T a →
        ∃ a' : ℝ, a' ≠ 0 ∧ HasTilingPeriod shift T' a' ∧ ‖a'‖ ≤ (1 / 2 : ℝ) * ‖a‖) ∧
      (∀ T ∈ ℱ, IsPeriodicTiling shift T) ∧
      (∀ ε > (0 : ℝ), ∃ T ∈ ℱ, ∃ a : ℝ, a ≠ 0 ∧ HasTilingPeriod shift T a ∧ ‖a‖ < ε) := by
  intro shift ℱ
  have hδ_pos : ∀ k : ℕ, (0 : ℝ) < (2⁻¹ : ℝ) ^ k := fun _ ↦ by positivity
  -- Step 1: Relate `dyadicIntervalTiling (k + 1)` to `dyadicIntervalTiling k` via doubling.
  let dbl : Set ℝ → Set ℝ := fun S ↦ ((2 : ℝ) * ·) '' S
  have hdbl_inj : Function.Injective dbl :=
    (mul_right_injective₀ (two_ne_zero' ℝ)).image_injective
  have hdbl_tiling : ∀ k : ℕ, dbl '' dyadicIntervalTiling (k + 1) = dyadicIntervalTiling k := by
    intro k
    have hIcc : ∀ m : ℤ,
        dbl (Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ (k + 1))) =
          Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ k) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k) := fun m ↦ by
      simpa only [add_zero, dbl, pow_succ, ← mul_assoc, mul_comm (2 : ℝ),
        inv_mul_cancel_right₀ (two_ne_zero' ℝ)] using image_affine_Icc (a := 2) (b := 0)
          (c := (m : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) (d := ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ (k + 1))
          zero_lt_two
    ext S
    simp only [Set.mem_image, mem_dyadicIntervalTiling_iff]
    exact ⟨by rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, (hIcc m).symm⟩,
      by rintro ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, hIcc m⟩⟩
  have hdbl_shift : ∀ (a : ℝ) (S : Set ℝ), dbl (shift (a / 2) S) = shift a (dbl S) := fun a S ↦ by
    ext x
    simp only [dbl, shift, Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨2 * z, ⟨z, hz, rfl⟩, by ring⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨a / 2 + z, ⟨z, hz, rfl⟩, by ring⟩⟩
  -- Step 2: Establish the explicit period `2⁻¹ ^ k` of `dyadicIntervalTiling k`.
  have hper_δ : ∀ k : ℕ, HasTilingPeriod shift (dyadicIntervalTiling k) ((2⁻¹ : ℝ) ^ k) := by
    intro k
    have hIcc : ∀ m : ℤ,
        shift ((2⁻¹ : ℝ) ^ k) (Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ k) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k)) =
          Set.Icc (((m + 1 : ℤ) : ℝ) * (2⁻¹ : ℝ) ^ k)
            ((((m + 1 : ℤ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ k) := fun m ↦ by
      have h := image_affine_Icc (a := 1) (b := (2⁻¹ : ℝ) ^ k)
        (c := (m : ℝ) * (2⁻¹ : ℝ) ^ k) (d := ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k) zero_lt_one
      simp only [one_mul, add_comm _ ((2⁻¹ : ℝ) ^ k)] at h
      rw [show (shift ((2⁻¹ : ℝ) ^ k) _) = _ from h]
      congr 1 <;> push_cast <;> ring
    rw [hasTilingPeriod_iff]
    ext S
    simp only [Set.mem_image, mem_dyadicIntervalTiling_iff]
    exact ⟨by rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m + 1, (hIcc m).symm⟩,
      by rintro ⟨m, rfl⟩; refine ⟨_, ⟨m - 1, rfl⟩, ?_⟩; simpa using hIcc (m - 1)⟩
  -- Step 3: Assemble full-space tiling, boundedness, period contraction, and small periods.
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have hδ := hδ_pos k
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      dsimp only [id]
      rw [interior_Icc]
      exact Set.nonempty_Ioo.mpr (by linarith)
    · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      dsimp only [id] at hx₁ hx₂
      rw [interior_Icc, Set.mem_Ioo] at hx₁ hx₂
      have hm_ne : m₁ ≠ m₂ := fun hm ↦ hne (congrArg
        (fun m : ℤ ↦ Set.Icc ((m : ℝ) * (2⁻¹ : ℝ) ^ k) (((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ k)) hm)
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · nlinarith [show (m₁ : ℝ) + 1 ≤ m₂ by exact_mod_cast Int.add_one_le_iff.mpr hlt]
      · nlinarith [show (m₂ : ℝ) + 1 ≤ m₁ by exact_mod_cast Int.add_one_le_iff.mpr hgt]
    · ext x
      simp only [Set.mem_iUnion, mem_dyadicIntervalTiling_iff, id_eq, Set.mem_univ, iff_true]
      exact ⟨_, ⟨⌊x / (2⁻¹ : ℝ) ^ k⌋, rfl⟩, (le_div_iff₀ hδ).mp (Int.floor_le _),
        ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩
    refine ⟨Metric.isBounded_Icc _ _, ?_, by simp⟩
    rw [interior_Icc]
    have hδ := hδ_pos k
    exact Set.nonempty_Ioo.mpr (by linarith)
  · rintro _ ⟨k, rfl⟩
    refine ⟨dyadicIntervalTiling (k + 1), ⟨k + 1, rfl⟩, fun a ha hper ↦
      ⟨a / 2, div_ne_zero ha two_ne_zero, ?_, ?_⟩⟩
    · rw [hasTilingPeriod_iff] at hper ⊢
      apply hdbl_inj.image_injective
      rw [← Set.image_comp, show dbl ∘ shift (a / 2) = shift a ∘ dbl from funext (hdbl_shift a),
        Set.image_comp, hdbl_tiling k, hper]
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_two' ℝ)]
      linarith
  · rintro _ ⟨k, rfl⟩
    exact ⟨(2⁻¹ : ℝ) ^ k, (hδ_pos k).ne', hper_δ k⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).eventually (gt_mem_nhds hε)).exists
    refine ⟨dyadicIntervalTiling k, ⟨k, rfl⟩, (2⁻¹ : ℝ) ^ k, (hδ_pos k).ne', hper_δ k, ?_⟩
    rwa [Real.norm_of_nonneg (hδ_pos k).le]

/-- The `n`-th dyadic subinterval `[2⁻¹ ^ (n + 1), 2⁻¹ ^ n]` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def dyadicUnitSubinterval (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | (2⁻¹ : ℝ) ^ (n + 1) ≤ x 0 ∧ x 0 ≤ (2⁻¹ : ℝ) ^ n}

/-- Definitional unfolding of `dyadicUnitSubinterval`. -/
theorem dyadicUnitSubinterval_def (n : ℕ) :
    dyadicUnitSubinterval n = {x | (2⁻¹ : ℝ) ^ (n + 1) ≤ x 0 ∧ x 0 ≤ (2⁻¹ : ℝ) ^ n} := rfl

/-- Coordinatewise membership characterization for `dyadicUnitSubinterval`. -/
@[grind =]
theorem mem_dyadicUnitSubinterval_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ dyadicUnitSubinterval n ↔ (2⁻¹ : ℝ) ^ (n + 1) ≤ x 0 ∧ x 0 ≤ (2⁻¹ : ℝ) ^ n := Iff.rfl

/-- **Sharpness of uniform positive inradius in local finiteness**: in `EuclideanSpace ℝ (Fin 1)`,
the dyadic family `dyadicUnitSubinterval` has pairwise disjoint nonempty open interiors and bounded
tiles of diameter `≤ 1`, yet infinitely many tiles intersect `Metric.ball 0 1`. -/
theorem infinite_inter_ball_dyadicUnitSubinterval :
    (∀ n : ℕ, (interior (dyadicUnitSubinterval n)).Nonempty) ∧
      (Set.univ : Set ℕ).PairwiseDisjoint (fun n ↦ interior (dyadicUnitSubinterval n)) ∧
      (∀ n : ℕ, Bornology.IsBounded (dyadicUnitSubinterval n) ∧
        Metric.diam (dyadicUnitSubinterval n) ≤ 1) ∧
      (∀ n : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 0 ⊆
        interior (dyadicUnitSubinterval n)) ∧
      {n ∈ (Set.univ : Set ℕ) |
        (dyadicUnitSubinterval n ∩ Metric.ball 0 1).Nonempty}.Infinite := by
  -- Step 1: Identify the open interior `(2⁻¹ ^ (n + 1), 2⁻¹ ^ n)` and its midpoint in `B(0, 1)`.
  have hint_sub : ∀ n : ℕ, interior (dyadicUnitSubinterval n) =
      {x : EuclideanSpace ℝ (Fin 1) | (2⁻¹ : ℝ) ^ (n + 1) < x 0 ∧ x 0 < (2⁻¹ : ℝ) ^ n} := fun n ↦ by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := PiLp.continuous_apply 2 _ 0
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (interior_maximal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
      ((isOpen_lt continuous_const hc0).and (isOpen_lt hc0 continuous_const)))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    exact coord_mem_Ioo_of_ball_subset hε hball 0 fun _ hy ↦ ⟨hy.1, hy.2⟩
  have hmid : ∀ n : ℕ, EuclideanSpace.single (0 : Fin 1) ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ n) ∈
      interior (dyadicUnitSubinterval n) ∩ Metric.ball 0 1 := fun n ↦ by
    have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
    have hp_le : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by
      rw [hint_sub]
      simp only [Set.mem_ofPred_eq, PiLp.single_apply, ↓reduceIte, pow_succ]
      exact ⟨by linarith, by linarith⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    linarith
  -- Step 2: Verify disjointness, diameter `≤ 1`, and infinite intersection with `B(0, 1)`.
  refine ⟨fun n ↦ ⟨_, (hmid n).1⟩, fun m _ n _ hne ↦ Set.disjoint_left.mpr fun x hxm hxn ↦ ?_,
    fun n ↦ ?_, fun _ ↦ by simp, ?_⟩
  · dsimp only at hxm hxn
    rw [hint_sub] at hxm hxn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hxm.1, hxn.2, show (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ (m + 1) from
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)]
    · linarith [hxn.1, hxm.2, show (2⁻¹ : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ (n + 1) from
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)]
  · have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 1) := by positivity
    have hp_le : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdist : ∀ x ∈ dyadicUnitSubinterval n, ∀ y ∈ dyadicUnitSubinterval n, dist x y ≤ 1 := by
      intro x hx y hy
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    exact ⟨Metric.isBounded_iff.mpr ⟨1, hdist⟩, Metric.diam_le_of_forall_dist_le zero_le_one hdist⟩
  · have heq : {n ∈ (Set.univ : Set ℕ) |
        (dyadicUnitSubinterval n ∩ Metric.ball 0 1).Nonempty} = Set.univ :=
      Set.eq_univ_of_forall fun n ↦ ⟨trivial, _, interior_subset (hmid n).1, (hmid n).2⟩
    rw [heq]
    exact Set.infinite_univ

end Benchmarks

end PaperLib.EuclideanGeometry
