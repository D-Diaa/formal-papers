module

public import PaperLib.Geometry.MetricMagnitude.Compact
public import PaperLib.Geometry.MetricMagnitude.HeineBorel
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Star

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Tractable Metric Spaces and Continuity of Magnitude

This module introduces tractable metric spaces (`Metric.IsTractable`) — positive definite,
Heine–Borel (`ProperSpace`) metric spaces in which every closed ball of positive radius has finite
magnitude — and develops their permanence, compactness, neighborhood, singleton-continuity, and
finite-vs-compact continuity theory.

## Main declarations

* `Metric.IsTractable`, `Metric.isTractable_def`, `Metric.IsTractable.isPosDef`,
  `Metric.IsTractable.properSpace`, `Metric.IsTractable.hasFiniteMag_closedBall`,
  `Metric.IsTractable.completeSpace`, `Metric.IsTractable.hasFiniteMag_of_isBounded`,
  `Metric.IsTractable.hasFiniteMag_of_isCompact`,
  `Metric.IsTractable.compactMagnitude_lt_top_of_isCompact`,
  `Metric.IsTractable.hasFiniteMag_nonemptyCompacts`, `Metric.IsTractable.compactMag_le_of_subset`,
  `Isometry.isTractable_of_isClosed_range`, `IsometryEquiv.isTractable_iff`.
* `Metric.isTractable_of_finite`, `Metric.isTractable_subsingleton`,
  `Metric.not_isTractable_Ioo_zero_one`: finite/subsingleton base cases and non-tractable witness.
* `Metric.IsTractable.isClosed_of_subtype`, `Metric.IsTractable.subtype_iff_isClosed`: closedness
  characterization of tractable subspaces.
* `Metric.compact_tractable_tfae`, `Metric.isTractable_and_isBounded_univ_iff_compactSpace`,
  `Metric.isTractable_and_compactSpace_iff`, `Metric.isTractable_iff_of_compactSpace`:
  characterizations of compact tractable spaces.
* `Metric.exists_tractable_nhds_of_eventually_hasFiniteMag`,
  `Metric.exists_tractable_nhds_of_continuousAt_compactMag`,
  `Metric.exists_tractable_nhds_of_continuousAt_compactMagnitude`: existence of tractable
  neighborhoods in locally compact positive definite spaces.
* `Metric.IsTractable.continuousAt_compactMag_singleton_iff_finiteMag`,
  `Metric.onePointProperty_compact_of_continuousAt_singleton`,
  `Metric.onePointProperty_finset_of_continuousAt_singleton`,
  `Metric.onePointProperty_compact_iff_continuousAt_singleton_of_locallyConical`,
  `Metric.IsTractable.onePointProperty_compact_iff_continuousAt_singleton_normedSpace`,
  `Metric.IsTractable.onePointProperty_compact_tfae_normedSpace`,
  `Metric.convex_onePointProperty_compact_tfae_of_locallyConical`: singleton continuity of
  magnitude and the one-point property on tractable star-shaped, convex, and normed spaces.
* `Metric.IsTractable.properSpace_nonemptyCompacts`,
  `Metric.IsTractable.completeSpace_nonemptyCompacts`,
  `Metric.IsTractable.isCompletion_nonemptyCompacts`,
  `Metric.IsTractable.uniformContinuous_compactMag_iff_finiteMag`,
  `Metric.IsTractable.lipschitzWith_compactMag_iff_finiteMag`,
  `Metric.IsTractable.compactMag_continuous_tfae`,
  `Metric.IsTractable.continuous_finiteMag_of_continuous_compactMag`: completion, uniform/Lipschitz
  continuity, and global continuity equivalences between finite and compact magnitude.
-/

@[expose] public section

open Set Filter PaperLib
open scoped Pointwise Topology

namespace Metric

/-! ### Definition and basic API of tractable metric spaces -/

section Basic

/-- A metric space `M` is *tractable* if it is positive definite, Heine–Borel (`ProperSpace`), and
every closed ball of positive radius has finite magnitude. -/
def IsTractable (M : Type*) [MetricSpace M] : Prop :=
  IsPosDef M ∧ ProperSpace M ∧ ∀ (x : M) {r : ℝ}, 0 < r → HasFiniteMag (closedBall x r)

lemma isTractable_def (M : Type*) [MetricSpace M] :
    IsTractable M ↔ IsPosDef M ∧ ProperSpace M ∧
      ∀ (x : M) {r : ℝ}, 0 < r → HasFiniteMag (closedBall x r) :=
  Iff.rfl

/-- Every tractable metric space is positive definite. -/
theorem IsTractable.isPosDef {M : Type*} [MetricSpace M] (hM : IsTractable M) : IsPosDef M :=
  hM.1

/-- Every tractable metric space is proper (Heine–Borel). -/
theorem IsTractable.properSpace {M : Type*} [MetricSpace M] (hM : IsTractable M) :
    ProperSpace M :=
  hM.2.1

/-- In a tractable metric space, every closed ball of positive radius has finite magnitude. -/
theorem IsTractable.hasFiniteMag_closedBall {M : Type*} [MetricSpace M] (hM : IsTractable M)
    (x : M) {r : ℝ} (hr : 0 < r) : HasFiniteMag (closedBall x r) :=
  hM.2.2 x hr

/-- Every tractable metric space is complete. -/
theorem IsTractable.completeSpace {M : Type*} [MetricSpace M] (hM : IsTractable M) :
    CompleteSpace M := by
  have := hM.properSpace
  exact completeSpace_of_properSpace

/-- In a tractable metric space, every bounded subset has finite magnitude. -/
theorem IsTractable.hasFiniteMag_of_isBounded {M : Type*} [MetricSpace M] (hM : IsTractable M)
    {B : Set M} (hB : Bornology.IsBounded B) : HasFiniteMag B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact hasFiniteMag_empty
  · obtain ⟨r, hr_pos, hBr⟩ := hB.subset_closedBall_lt 0 x
    exact hasFiniteMag_mono hBr (hM.hasFiniteMag_closedBall x hr_pos)

/-- In a tractable metric space, every compact subset has finite magnitude. -/
theorem IsTractable.hasFiniteMag_of_isCompact {M : Type*} [MetricSpace M] (hM : IsTractable M)
    {K : Set M} (hK : IsCompact K) : HasFiniteMag K :=
  hM.hasFiniteMag_of_isBounded hK.isBounded

/-- In a tractable metric space, every compact subset has extended-real magnitude `< ⊤`. -/
theorem IsTractable.compactMagnitude_lt_top_of_isCompact {M : Type*} [MetricSpace M]
    (hM : IsTractable M) {K : Set M} (hK : IsCompact K) : compactMagnitude K < ⊤ :=
  (hasFiniteMag_iff_compactMagnitude_lt_top K).mp (hM.hasFiniteMag_of_isCompact hK)

/-- In a tractable metric space, every `K : TopologicalSpace.NonemptyCompacts M` has finite
magnitude. -/
theorem IsTractable.hasFiniteMag_nonemptyCompacts {M : Type*} [MetricSpace M] (hM : IsTractable M)
    (K : TopologicalSpace.NonemptyCompacts M) : HasFiniteMag (K : Set M) :=
  hM.hasFiniteMag_of_isCompact K.isCompact

/-- In a tractable metric space, `compactMag` is inclusion-monotone on bounded sets. -/
theorem IsTractable.compactMag_le_of_subset {M : Type*} [MetricSpace M] (hM : IsTractable M)
    {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) (hK₂ : Bornology.IsBounded K₂) :
    compactMag K₁ ≤ compactMag K₂ :=
  compactMag_mono hsub (hM.hasFiniteMag_of_isBounded hK₂)

/-- An isometry with closed range into a tractable metric space pulls back tractability. -/
theorem _root_.Isometry.isTractable_of_isClosed_range {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} (hf : Isometry f) (hN : IsTractable N) (hcl : IsClosed (Set.range f)) :
    IsTractable M := by
  have := hN.properSpace
  refine ⟨hf.isPosDef hN.isPosDef, ⟨fun x r ↦ ?_⟩, fun x r hr ↦ ?_⟩
  · have himg : f '' closedBall x r = closedBall (f x) r ∩ Set.range f := by
      ext y
      simp only [Set.mem_image, mem_closedBall, Set.mem_inter_iff, Set.mem_range]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by simpa [hf.dist_eq] using hz, z, rfl⟩
      · rintro ⟨hy, z, rfl⟩
        exact ⟨z, by simpa [hf.dist_eq] using hy, rfl⟩
    exact hf.isUniformInducing.isInducing.isCompact_iff.mpr
      (himg ▸ (isCompact_closedBall (f x) r).inter_right hcl)
  · rw [← hf.hasFiniteMag_image (closedBall x r)]
    refine hasFiniteMag_mono ?_ (hN.hasFiniteMag_closedBall (f x) hr)
    rintro _ ⟨y, hy, rfl⟩
    simpa [mem_closedBall, hf.dist_eq] using hy

/-- Tractability is invariant under `IsometryEquiv`. -/
theorem _root_.IsometryEquiv.isTractable_iff {M N : Type*} [MetricSpace M] [MetricSpace N]
    (e : M ≃ᵢ N) : IsTractable M ↔ IsTractable N :=
  ⟨fun hM ↦ e.symm.isometry.isTractable_of_isClosed_range hM
      (by rw [e.symm.surjective.range_eq]; exact isClosed_univ),
   fun hN ↦ e.isometry.isTractable_of_isClosed_range hN
      (by rw [e.surjective.range_eq]; exact isClosed_univ)⟩

end Basic

/-! ### Tractable subspaces and base-case / sharpness witnesses -/

section SubspacesAndWitnesses

/-- Every tractable subspace of a metric space is closed. -/
theorem IsTractable.isClosed_of_subtype {M : Type*} [MetricSpace M] {A : Set M}
    (hA : IsTractable ↥A) : IsClosed A := by
  have := hA.completeSpace
  exact (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed

/-- A subspace of a tractable metric space is tractable if and only if it is closed. -/
theorem IsTractable.subtype_iff_isClosed {M : Type*} [MetricSpace M] (hM : IsTractable M)
    {A : Set M} : IsTractable ↥A ↔ IsClosed A :=
  ⟨IsTractable.isClosed_of_subtype, fun hA ↦
    isometry_subtype_coe.isTractable_of_isClosed_range hM (by simpa using hA)⟩

/-- Every finite positive definite metric space is tractable. -/
theorem isTractable_of_finite {M : Type*} [MetricSpace M] [Finite M] (hpd : IsPosDef M) :
    IsTractable M := by
  refine ⟨hpd, ⟨fun x r ↦ (Set.toFinite _).isCompact⟩, fun x r _ ↦ ?_⟩
  have hfin : (closedBall x r).Finite := Set.toFinite _
  rw [← hfin.coe_toFinset]
  exact hasFiniteMagAt_finset hfin.toFinset 1

/-- Every subsingleton metric space is tractable. -/
theorem isTractable_subsingleton {M : Type*} [MetricSpace M] [Subsingleton M] : IsTractable M := by
  refine isTractable_of_finite fun F ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | _
  · exact Matrix.posDef_of_isEmpty _
  · have hmat : MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-1)) = 1 := by
      ext a b
      obtain rfl : a = b := Subtype.ext (Subsingleton.elim a.1 b.1)
      simp
    rw [hmat]
    exact Matrix.PosDef.one

/-- Sharpness witness: the open interval `(0, 1) ⊆ ℝ` is not tractable. -/
theorem not_isTractable_Ioo_zero_one : ¬ IsTractable ↥(Set.Ioo (0 : ℝ) 1) := by
  intro hT
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hT.isClosed_of_subtype.closure_eq, closure_Ioo zero_ne_one]
    exact Set.left_mem_Icc.mpr zero_le_one
  exact lt_irrefl 0 h0.1

end SubspacesAndWitnesses

/-! ### Compact tractable spaces -/

section CompactTractable

/-- Characterization of compact tractable metric spaces (`proposition:compact-tractable-spaces`). -/
theorem compact_tractable_tfae (M : Type*) [MetricSpace M] :
    List.TFAE
      [IsTractable M ∧ Bornology.IsBounded (Set.univ : Set M),
       IsTractable M ∧ CompactSpace M,
       IsPosDef M ∧ CompactSpace M ∧ HasFiniteMag (Set.univ : Set M)] := by
  tfae_have 1 → 2 := by
    rintro ⟨hT, hbdd⟩
    have := hT.properSpace
    exact ⟨hT, isCompact_univ_iff.mp (isCompact_of_isClosed_isBounded isClosed_univ hbdd)⟩
  tfae_have 2 → 3 := fun ⟨hT, hC⟩ ↦
    ⟨hT.isPosDef, hC, hT.hasFiniteMag_of_isCompact isCompact_univ⟩
  tfae_have 3 → 1 := fun ⟨hpd, hC, hfin⟩ ↦
    ⟨⟨hpd, ⟨fun _ _ ↦ isClosed_closedBall.isCompact⟩,
      fun _ _ _ ↦ hasFiniteMag_mono (Set.subset_univ _) hfin⟩, isCompact_univ.isBounded⟩
  tfae_finish

/-- A metric space is tractable and bounded if and only if it is tractable and compact. -/
theorem isTractable_and_isBounded_univ_iff_compactSpace (M : Type*) [MetricSpace M] :
    IsTractable M ∧ Bornology.IsBounded (Set.univ : Set M) ↔ IsTractable M ∧ CompactSpace M :=
  (compact_tractable_tfae M).out 1 2

/-- A metric space is tractable and compact if and only if it is positive definite, compact, and
has finite magnitude. -/
theorem isTractable_and_compactSpace_iff (M : Type*) [MetricSpace M] :
    IsTractable M ∧ CompactSpace M ↔
      IsPosDef M ∧ CompactSpace M ∧ HasFiniteMag (Set.univ : Set M) :=
  (compact_tractable_tfae M).out 2 3

/-- A compact metric space is tractable if and only if it is positive definite and has finite
magnitude. -/
theorem isTractable_iff_of_compactSpace (M : Type*) [MetricSpace M] [CompactSpace M] :
    IsTractable M ↔ IsPosDef M ∧ HasFiniteMag (Set.univ : Set M) := by
  have h := isTractable_and_compactSpace_iff M
  exact ⟨fun hT ↦ let ⟨hpd, _, hfin⟩ := h.mp ⟨hT, inferInstance⟩; ⟨hpd, hfin⟩,
    fun ⟨hpd, hfin⟩ ↦ (h.mpr ⟨hpd, inferInstance, hfin⟩).1⟩

end CompactTractable

/-! ### Tractable neighborhoods in locally compact positive definite spaces -/

section LocallyCompactNhds

private lemma cthickening_dist_le {M : Type*} [MetricSpace M]
    (K : TopologicalSpace.NonemptyCompacts M) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact (cthickening δ (K : Set M))) :
    dist (⟨⟨cthickening δ (K : Set M), hcomp⟩,
      K.nonempty.mono (self_subset_cthickening (K : Set M))⟩ :
      TopologicalSpace.NonemptyCompacts M) K ≤ δ :=
  TopologicalSpace.NonemptyCompacts.dist_le_of_subset_cthickening hδ.le Subset.rfl
    ((self_subset_cthickening (K : Set M)).trans (self_subset_cthickening _))

private lemma isTractable_subtype_of_isCompact {M : Type*} [MetricSpace M]
    (hpd : IsPosDef M) {T : Set M} (hcomp : IsCompact T) (hfin : HasFiniteMag T) :
    IsTractable ↥T := by
  have : CompactSpace ↥T := isCompact_iff_compactSpace.mp hcomp
  have hfin_univ : HasFiniteMag (Set.univ : Set ↥T) := by
    have himg : ((↑) : ↥T → M) '' (Set.univ : Set ↥T) = T := by simp
    rwa [← isometry_subtype_coe.hasFiniteMag_image, himg]
  exact (isTractable_iff_of_compactSpace ↥T).mpr ⟨hpd.subtype T, hfin_univ⟩

/-- In a locally compact positive definite metric space, if `HasFiniteMag` holds on a Hausdorff
neighborhood of a nonempty compact set `K`, then `K` admits a tractable neighborhood `T` in
`𝓝ˢ K` on which `HasFiniteMag` is total. -/
theorem exists_tractable_nhds_of_eventually_hasFiniteMag {M : Type*} [MetricSpace M]
    [LocallyCompactSpace M] (hpd : IsPosDef M) (K : TopologicalSpace.NonemptyCompacts M)
    (hnhds : ∀ᶠ L : TopologicalSpace.NonemptyCompacts M in 𝓝 K, HasFiniteMag (L : Set M)) :
    ∃ T : Set M, T ∈ 𝓝ˢ (K : Set M) ∧ IsTractable ↥T ∧
      ∀ L : TopologicalSpace.NonemptyCompacts ↥T, HasFiniteMag (L : Set ↥T) := by
  obtain ⟨r, hr_pos, hr_comp⟩ := K.isCompact.exists_isCompact_cthickening
  obtain ⟨ε, hε_pos, hε_fin⟩ := Metric.eventually_nhds_iff.mp hnhds
  let δ : ℝ := min r (ε / 2)
  have hδ_pos : 0 < δ := lt_min hr_pos (half_pos hε_pos)
  have hT_comp : IsCompact (cthickening δ (K : Set M)) :=
    hr_comp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) _)
  let T : Set M := cthickening δ (K : Set M)
  let T_nc : TopologicalSpace.NonemptyCompacts M :=
    ⟨⟨T, hT_comp⟩, K.nonempty.mono (self_subset_cthickening (K : Set M))⟩
  have hT_dist : dist T_nc K < ε :=
    (cthickening_dist_le K hδ_pos hT_comp).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hε_pos))
  have hT_tract : IsTractable ↥T := isTractable_subtype_of_isCompact hpd hT_comp (hε_fin hT_dist)
  exact ⟨T, cthickening_mem_nhdsSet (K : Set M) hδ_pos, hT_tract,
    hT_tract.hasFiniteMag_nonemptyCompacts⟩

/-- Locally compact neighborhood proposition (real-valued guarded form): if `HasFiniteMag` holds on
a neighborhood of `K` and `compactMag` is continuous at `K`, then `K` admits a tractable
neighborhood `T ∈ 𝓝ˢ K` with `compactMag T ≤ compactMag K + 1` and total `HasFiniteMag`. -/
theorem exists_tractable_nhds_of_continuousAt_compactMag {M : Type*} [MetricSpace M]
    [LocallyCompactSpace M] (hpd : IsPosDef M) (K : TopologicalSpace.NonemptyCompacts M)
    (hnhds : ∀ᶠ L : TopologicalSpace.NonemptyCompacts M in 𝓝 K, HasFiniteMag (L : Set M))
    (hcont : ContinuousAt (fun L : TopologicalSpace.NonemptyCompacts M ↦
      compactMag (L : Set M)) K) :
    ∃ T : Set M, T ∈ 𝓝ˢ (K : Set M) ∧ IsTractable ↥T ∧
      (∀ L : TopologicalSpace.NonemptyCompacts ↥T, HasFiniteMag (L : Set ↥T)) ∧
      compactMag T ≤ compactMag (K : Set M) + 1 := by
  obtain ⟨r, hr_pos, hr_comp⟩ := K.isCompact.exists_isCompact_cthickening
  obtain ⟨ε₁, hε₁_pos, hε₁_fin⟩ := Metric.eventually_nhds_iff.mp hnhds
  obtain ⟨ε₂, hε₂_pos, hε₂_cont⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let δ : ℝ := min r (min (ε₁ / 2) (ε₂ / 2))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos))
  have hT_comp : IsCompact (cthickening δ (K : Set M)) :=
    hr_comp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) _)
  let T : Set M := cthickening δ (K : Set M)
  let T_nc : TopologicalSpace.NonemptyCompacts M :=
    ⟨⟨T, hT_comp⟩, K.nonempty.mono (self_subset_cthickening (K : Set M))⟩
  have hT_dist_le : dist T_nc K ≤ δ := cthickening_dist_le K hδ_pos hT_comp
  have hT_fin : HasFiniteMag T := hε₁_fin <|
    hT_dist_le.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hε₁_pos))
  have hT_bound : compactMag T ≤ compactMag (K : Set M) + 1 := by
    have hlt := hε₂_cont <|
      hT_dist_le.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (half_lt_self hε₂_pos))
    rw [Real.dist_eq] at hlt
    change |compactMag T - compactMag (K : Set M)| < 1 at hlt
    linarith [(abs_lt.mp hlt).2]
  have hT_tract : IsTractable ↥T := isTractable_subtype_of_isCompact hpd hT_comp hT_fin
  exact ⟨T, cthickening_mem_nhdsSet (K : Set M) hδ_pos, hT_tract,
    hT_tract.hasFiniteMag_nonemptyCompacts, hT_bound⟩

/-- Locally compact neighborhood proposition (`EReal` form): if `compactMagnitude K < ⊤` and
`compactMagnitude` is continuous at `K`, then `K` admits a tractable neighborhood `T` in `𝓝ˢ K`
on which `HasFiniteMag` is total. -/
theorem exists_tractable_nhds_of_continuousAt_compactMagnitude {M : Type*} [MetricSpace M]
    [LocallyCompactSpace M] (hpd : IsPosDef M) (K : TopologicalSpace.NonemptyCompacts M)
    (hlt : compactMagnitude (K : Set M) < ⊤)
    (hcont : ContinuousAt (fun L : TopologicalSpace.NonemptyCompacts M ↦
      compactMagnitude (L : Set M)) K) :
    ∃ T : Set M, T ∈ 𝓝ˢ (K : Set M) ∧ IsTractable ↥T ∧
      ∀ L : TopologicalSpace.NonemptyCompacts ↥T, HasFiniteMag (L : Set ↥T) := by
  have hnhds_lt : ∀ᶠ L : TopologicalSpace.NonemptyCompacts M in 𝓝 K,
      compactMagnitude (L : Set M) < ⊤ :=
    hcont.eventually (isOpen_Iio.mem_nhds hlt)
  have hnhds : ∀ᶠ L : TopologicalSpace.NonemptyCompacts M in 𝓝 K,
      HasFiniteMag (L : Set M) := by
    filter_upwards [hnhds_lt] with L hL
    exact (hasFiniteMag_iff_compactMagnitude_lt_top (L : Set M)).mpr hL
  have hne_bot : compactMagnitude (K : Set M) ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le (zero_le_compactMagnitudeAt (K : Set M) 1))
  have hcont_toReal : ContinuousAt (fun L : TopologicalSpace.NonemptyCompacts M ↦
      (compactMagnitude (L : Set M)).toReal) K :=
    (EReal.tendsto_toReal hlt.ne hne_bot).comp hcont
  have hcont_real : ContinuousAt (fun L : TopologicalSpace.NonemptyCompacts M ↦
      compactMag (L : Set M)) K := by
    refine hcont_toReal.congr ?_
    filter_upwards [hnhds] with L hL
    exact (compactMagAt_eq_toReal_compactMagnitudeAt hL).symm
  obtain ⟨T, hT_nhds, hT_tract, hT_fin, _⟩ :=
    exists_tractable_nhds_of_continuousAt_compactMag hpd K hnhds hcont_real
  exact ⟨T, hT_nhds, hT_tract, hT_fin⟩

end LocallyCompactNhds

/-! ### Singleton continuity and the one-point property -/

section SingletonContinuity

private lemma dist_singleton_nonemptyCompacts_le_iff {M : Type*} [MetricSpace M]
    (K : TopologicalSpace.NonemptyCompacts M) (x : M) {δ : ℝ} (hδ : 0 ≤ δ) :
    dist K {x} ≤ δ ↔ (K : Set M) ⊆ closedBall x δ := by
  constructor
  · intro h y hy
    have hcth := TopologicalSpace.NonemptyCompacts.subset_cthickening_of_dist_le h hy
    rw [TopologicalSpace.NonemptyCompacts.coe_singleton] at hcth
    have hinf := (mem_cthickening_iff_infDist_le (Set.singleton_nonempty x) hδ).mp hcth
    simpa [infDist_singleton, mem_closedBall] using hinf
  · intro hsub
    obtain ⟨y₀, hy₀⟩ := K.nonempty
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, TopologicalSpace.NonemptyCompacts.coe_singleton]
    refine hausdorffDist_le_of_mem_dist hδ
      (fun y hy ↦ ⟨x, Set.mem_singleton x, mem_closedBall.mp (hsub hy)⟩)
      (fun z hz ↦ ⟨y₀, hy₀, by
        rw [Set.mem_singleton_iff.mp hz, dist_comm]
        exact mem_closedBall.mp (hsub hy₀)⟩)

private lemma dist_singleton_nonemptyCompacts_lt_iff {M : Type*} [MetricSpace M]
    (K : TopologicalSpace.NonemptyCompacts M) (x : M) {δ : ℝ} :
    dist K {x} < δ ↔ ∀ y ∈ (K : Set M), dist y x < δ := by
  constructor
  · intro h y hy
    have hsub := (dist_singleton_nonemptyCompacts_le_iff K x dist_nonneg).mp le_rfl
    exact (mem_closedBall.mp (hsub hy)).trans_lt h
  · intro h
    obtain ⟨y₁, hy₁K, hy₁max⟩ := K.isCompact.exists_isMaxOn K.nonempty
      (continuous_id.dist continuous_const).continuousOn
    have hle : dist K {x} ≤ dist y₁ x :=
      (dist_singleton_nonemptyCompacts_le_iff K x dist_nonneg).mpr fun y hy ↦ hy₁max hy
    exact hle.trans_lt (h y₁ hy₁K)

/-- In any tractable metric space `M`, continuity of `compactMag` at a singleton `{x}` in
`NonemptyCompacts M` is equivalent to continuity of `finiteMag` at `{x}` in `NonemptyFinset M`. -/
theorem IsTractable.continuousAt_compactMag_singleton_iff_finiteMag {M : Type*} [MetricSpace M]
    (hT : IsTractable M) (x : M) :
    ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) {x} ↔
      ContinuousAt (fun F : NonemptyFinset M ↦ finiteMag F.1)
        ⟨{x}, Finset.singleton_nonempty x⟩ := by
  let xFin : NonemptyFinset M := ⟨{x}, Finset.singleton_nonempty x⟩
  have hxFin_eq : NonemptyFinset.toNonemptyCompacts xFin =
      ({x} : TopologicalSpace.NonemptyCompacts M) := by
    ext y; simp [xFin]
  constructor
  · intro hcont
    have hcomp : ContinuousAt ((fun K : TopologicalSpace.NonemptyCompacts M ↦
        compactMag (K : Set M)) ∘ NonemptyFinset.toNonemptyCompacts) xFin := by
      rw [← hxFin_eq] at hcont
      exact hcont.comp isometry_toNonemptyCompacts.continuous.continuousAt
    exact hcomp.congr (Eventually.of_forall fun F ↦ (compactMag_finset hT.isPosDef F.1).2)
  · intro hcont
    rw [Metric.continuousAt_iff] at hcont ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun K hK ↦ ?_⟩
    rw [TopologicalSpace.NonemptyCompacts.coe_singleton, compactMag_singleton, Real.dist_eq]
    have hK_lt := (dist_singleton_nonemptyCompacts_lt_iff K x).mp hK
    have hK_le : compactMag (K : Set M) ≤ 1 + ε / 2 := by
      refine compactMagAt_le_of_forall fun F hFK ↦ ?_
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · rw [finiteMagAt_empty]; linarith
      · let Fne : NonemptyFinset M := ⟨F, hFne⟩
        have hF_dist : dist Fne xFin < δ := by
          change dist (NonemptyFinset.toNonemptyCompacts Fne)
            (NonemptyFinset.toNonemptyCompacts xFin) < δ
          rw [hxFin_eq, dist_singleton_nonemptyCompacts_lt_iff]
          exact fun y hy ↦ hK_lt y (hFK hy)
        have hmag := hδ hF_dist
        rw [finiteMag_singleton, finiteMag_eq_finiteMagAt_one, Real.dist_eq] at hmag
        linarith [(abs_lt.mp hmag).2]
    have h1_le : 1 ≤ compactMag (K : Set M) :=
      one_le_compactMag K.nonempty (hT.hasFiniteMag_nonemptyCompacts K)
    rw [abs_of_nonneg (sub_nonneg.mpr h1_le)]
    linarith

private lemma affineScale_image_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : V) (t : ℝ) (A : Set V) :
    (fun y : V ↦ s + t • (y - s)) '' A = (fun z : V ↦ (s - t • s) + z) '' (t • A) := by
  ext z
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨t • y, ⟨y, hy, rfl⟩, by rw [smul_sub]; abel⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by rw [smul_sub]; abel⟩

private lemma compactMagAt_eq_compactMag_affineScale {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {s : V} {t : ℝ} (ht : 0 < t) {K L : Set ↥S}
    (hKL : ((↑) : ↥S → V) '' L =
      (fun y : V ↦ s + t • (y - s)) '' (((↑) : ↥S → V) '' K)) :
    (HasFiniteMagAt K t ↔ HasFiniteMag L) ∧ compactMagAt K t = compactMag L := by
  have h1 := isometry_subtype_coe (s := S)
  have h2 : Isometry (fun z : V ↦ (s - t • s) + z) := isometry_add_left (s - t • s)
  exact ⟨by rw [← h1.hasFiniteMag_image L, hKL, affineScale_image_eq, h2.hasFiniteMag_image,
      hasFiniteMag_smul_iff _ ht, h1.hasFiniteMagAt_image],
    by rw [← h1.compactMag_image L, hKL, affineScale_image_eq, h2.compactMag_image,
      compactMag_smul _ ht, h1.compactMagAt_image]⟩

/-- On a tractable subset `S` of a real normed space that is star-shaped at `s ∈ S`, continuity of
`compactMag` at `{s}` implies that every nonempty compact subset of `S` has the one-point
property. -/
theorem onePointProperty_compact_of_continuousAt_singleton {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} (hT : IsTractable ↥S) {s : V} (hs : s ∈ S)
    (hstar : StarConvex ℝ s S)
    (hcont : ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts ↥S ↦
      compactMag (K : Set ↥S)) ({⟨s, hs⟩} : TopologicalSpace.NonemptyCompacts ↥S)) :
    ∀ K : TopologicalSpace.NonemptyCompacts ↥S, HasOnePointProperty (K : Set ↥S) := by
  intro K
  obtain ⟨R, hR_pos, hKR⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 ⟨s, hs⟩
  have hscale_mem : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ↥S, s + t • (x.1 - s) ∈ S :=
    fun _ ht x ↦ hstar.add_smul_sub_mem x.2 ht.1.le ht.2
  have hscale_nc : ∀ t (ht : t ∈ Set.Ioc (0 : ℝ) 1),
      ∃ L : TopologicalSpace.NonemptyCompacts ↥S,
        ((↑) : ↥S → V) '' (L : Set ↥S) =
          (fun y : V ↦ s + t • (y - s)) '' (((↑) : ↥S → V) '' (K : Set ↥S)) ∧
        (L : Set ↥S) ⊆ closedBall ⟨s, hs⟩ (t * R) := by
    intro t ht
    let φ : ↥S → ↥S := fun x ↦ ⟨s + t • (x.1 - s), hscale_mem t ht x⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk
      (continuous_const.add (continuous_const.smul (continuous_subtype_val.sub continuous_const))) _
    refine ⟨K.map φ hφ_cont, ?_, ?_⟩
    · ext z
      simp only [TopologicalSpace.NonemptyCompacts.coe_map, Set.mem_image, φ]
      exact ⟨fun ⟨_, ⟨x, hxK, rfl⟩, hz⟩ ↦ ⟨x.1, ⟨x, hxK, rfl⟩, hz⟩,
        fun ⟨_, ⟨x, hxK, rfl⟩, hz⟩ ↦
          ⟨⟨s + t • (x.1 - s), hscale_mem t ht x⟩, ⟨x, hxK, rfl⟩, hz⟩⟩
    · rintro _ ⟨x, hxK, rfl⟩
      rw [mem_closedBall, Subtype.dist_eq]
      change dist (s + t • (x.1 - s)) s ≤ t * R
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      have hxR : ‖x.1 - s‖ ≤ R := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using mem_closedBall.mp (hKR hxK)
      exact mul_le_mul_of_nonneg_left hxR ht.1.le
  have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt (K : Set ↥S) t := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨L, hKL, _⟩ := hscale_nc t ht
    exact (compactMagAt_eq_compactMag_affineScale ht.1 hKL).1.mpr
      (hT.hasFiniteMag_nonemptyCompacts L)
  refine ⟨K.nonempty, hfin, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let t₀ : ℝ := min (δ / (2 * R)) 1
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) zero_lt_one
  filter_upwards [Ioc_mem_nhdsGT ht₀_pos] with t ht
  have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  obtain ⟨L, hKL, hL_sub⟩ := hscale_nc t ht_Ioc
  have hL_dist_le : dist L ({⟨s, hs⟩} : TopologicalSpace.NonemptyCompacts ↥S) ≤ t * R :=
    (dist_singleton_nonemptyCompacts_le_iff L ⟨s, hs⟩ (mul_pos ht.1 hR_pos).le).mpr hL_sub
  have htR_lt : t * R < δ := by
    have hmul : t * R ≤ (δ / (2 * R)) * R :=
      mul_le_mul_of_nonneg_right (ht.2.trans (min_le_left _ _)) hR_pos.le
    have hsimp : (δ / (2 * R)) * R = δ / 2 := by field_simp [hR_pos.ne']
    linarith [half_lt_self hδ_pos]
  have hcont_L := hδ (hL_dist_le.trans_lt htR_lt)
  rw [TopologicalSpace.NonemptyCompacts.coe_singleton, compactMag_singleton] at hcont_L
  rwa [(compactMagAt_eq_compactMag_affineScale ht.1 hKL).2]

/-- On a tractable subset `S` of a real normed space that is star-shaped at `s ∈ S`, continuity of
`finiteMag` at `{s}` implies that every nonempty finite subset of `S` has the one-point
property. -/
theorem onePointProperty_finset_of_continuousAt_singleton {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} (hT : IsTractable ↥S) {s : V} (hs : s ∈ S)
    (hstar : StarConvex ℝ s S)
    (hcont : ContinuousAt (fun F : NonemptyFinset ↥S ↦ finiteMag F.1)
      ⟨{⟨s, hs⟩}, Finset.singleton_nonempty _⟩) :
    ∀ F : NonemptyFinset ↥S, HasOnePointProperty (F.1 : Set ↥S) :=
  fun F ↦ onePointProperty_compact_of_continuousAt_singleton hT hs hstar
    ((hT.continuousAt_compactMag_singleton_iff_finiteMag ⟨s, hs⟩).mpr hcont)
    F.toNonemptyCompacts

/-- On a tractable subset `S` of a real normed space that is star-shaped and locally conical at
`s ∈ S`, the compact one-point property on `S` is equivalent to continuity of `compactMag` at
`{s}`. -/
theorem onePointProperty_compact_iff_continuousAt_singleton_of_locallyConical {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} (hT : IsTractable ↥S) {s : V}
    (hs : s ∈ S) (hstar : StarConvex ℝ s S)
    (hcone : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ S,
      ‖y - s‖ ≤ t * r → s + t⁻¹ • (y - s) ∈ S) :
    (∀ K : TopologicalSpace.NonemptyCompacts ↥S, HasOnePointProperty (K : Set ↥S)) ↔
      ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts ↥S ↦ compactMag (K : Set ↥S))
        ({⟨s, hs⟩} : TopologicalSpace.NonemptyCompacts ↥S) := by
  refine ⟨fun hopp ↦ ?_, onePointProperty_compact_of_continuousAt_singleton hT hs hstar⟩
  obtain ⟨r, hr_pos, hr_cone⟩ := hcone
  have := hT.properSpace
  let B₁ : TopologicalSpace.NonemptyCompacts ↥S :=
    ⟨⟨closedBall ⟨s, hs⟩ r, isCompact_closedBall _ r⟩,
      ⟨⟨s, hs⟩, mem_closedBall_self hr_pos.le⟩⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlim := Metric.tendsto_nhds.mp (hopp B₁).tendsto_compactMagAt ε hε
  obtain ⟨t, ht_Ioc, ht_close⟩ :
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, dist (compactMagAt (B₁ : Set ↥S) t) 1 < ε :=
    (Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one) hlim).exists
  refine ⟨t * r, mul_pos ht_Ioc.1 hr_pos, fun K hK ↦ ?_⟩
  have hK_sub : (K : Set ↥S) ⊆ closedBall ⟨s, hs⟩ (t * r) :=
    (dist_singleton_nonemptyCompacts_le_iff K ⟨s, hs⟩ (mul_pos ht_Ioc.1 hr_pos).le).mp hK.le
  let φ_img : Set ↥S :=
    (fun x : ↥S ↦ ⟨s + t • (x.1 - s), hstar.add_smul_sub_mem x.2 ht_Ioc.1.le ht_Ioc.2⟩) ''
      (B₁ : Set ↥S)
  have hL_sub_φ : closedBall (⟨s, hs⟩ : ↥S) (t * r) ⊆ φ_img := by
    intro y hy
    have hynorm : ‖y.1 - s‖ ≤ t * r := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using mem_closedBall.mp hy
    let x : ↥S := ⟨s + t⁻¹ • (y.1 - s), hr_cone t ht_Ioc y.1 y.2 hynorm⟩
    have hxB₁ : x ∈ (B₁ : Set ↥S) := by
      change dist x ⟨s, hs⟩ ≤ r
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖s + t⁻¹ • (y.1 - s) - s‖ ≤ r
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_Ioc.1.le)]
      calc t⁻¹ * ‖y.1 - s‖ ≤ t⁻¹ * (t * r) :=
            mul_le_mul_of_nonneg_left hynorm (inv_nonneg.mpr ht_Ioc.1.le)
        _ = r := by field_simp [ht_Ioc.1.ne']
    refine ⟨x, hxB₁, Subtype.ext ?_⟩
    change s + t • ((s + t⁻¹ • (y.1 - s)) - s) = y.1
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht_Ioc.1.ne', one_smul, add_sub_cancel]
  have hφ_img_val : ((↑) : ↥S → V) '' φ_img =
      (fun y : V ↦ s + t • (y - s)) '' (((↑) : ↥S → V) '' (B₁ : Set ↥S)) := by
    ext z
    simp only [φ_img, Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, hz⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦
        ⟨⟨s + t • (x.1 - s), hstar.add_smul_sub_mem x.2 ht_Ioc.1.le ht_Ioc.2⟩,
          ⟨x, hx, rfl⟩, hz⟩⟩
  have hφ_bdd : Bornology.IsBounded φ_img := by
    refine (isBounded_closedBall (x := (⟨s, hs⟩ : ↥S)) (r := t * r)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    change ‖s + t • (x.1 - s) - s‖ ≤ t * r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_Ioc.1.le]
    have hx_le : ‖x.1 - s‖ ≤ r := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using mem_closedBall.mp hx
    exact mul_le_mul_of_nonneg_left hx_le ht_Ioc.1.le
  have hK_le : compactMag (K : Set ↥S) ≤ compactMagAt (B₁ : Set ↥S) t := by
    rw [(compactMagAt_eq_compactMag_affineScale ht_Ioc.1 hφ_img_val).2]
    exact hT.compactMag_le_of_subset (hK_sub.trans hL_sub_φ) hφ_bdd
  have h1_le : 1 ≤ compactMag (K : Set ↥S) :=
    one_le_compactMag K.nonempty (hT.hasFiniteMag_nonemptyCompacts K)
  rw [TopologicalSpace.NonemptyCompacts.coe_singleton, compactMag_singleton, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr h1_le)]
  rw [Real.dist_eq] at ht_close
  linarith [(abs_lt.mp ht_close).2]

/-- On a tractable real normed vector space `V`, every nonempty compact subset has the one-point
property if and only if `compactMag` is continuous at `{s}` for a given `s : V`. -/
theorem IsTractable.onePointProperty_compact_iff_continuousAt_singleton_normedSpace {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hT : IsTractable V) (s : V) :
    (∀ K : TopologicalSpace.NonemptyCompacts V, HasOnePointProperty (K : Set V)) ↔
      ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts V ↦ compactMag (K : Set V))
        ({s} : TopologicalSpace.NonemptyCompacts V) := by
  let e : ↥(Set.univ : Set V) ≃ᵢ V :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, Set.mem_univ x⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      isometry_toFun := isometry_subtype_coe }
  have hiff := onePointProperty_compact_iff_continuousAt_singleton_of_locallyConical
    (e.isTractable_iff.mpr hT) (Set.mem_univ s) (starConvex_univ s)
    ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  let Φ : TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V) →
      TopologicalSpace.NonemptyCompacts V := fun K ↦ K.map e e.continuous
  let Ψ : TopologicalSpace.NonemptyCompacts V →
      TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V) :=
    fun K ↦ K.map e.symm e.symm.continuous
  have hΦ_iso : Isometry Φ := fun _ _ ↦ by
    rw [edist_dist, edist_dist]; congr 1; exact hausdorffDist_image e.isometry
  have hΨ_iso : Isometry Ψ := fun _ _ ↦ by
    rw [edist_dist, edist_dist]; congr 1; exact hausdorffDist_image e.symm.isometry
  have hΦ_sing : Φ ({⟨s, Set.mem_univ s⟩} :
      TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V)) =
      ({s} : TopologicalSpace.NonemptyCompacts V) := by
    ext x; simp [Φ, e]
  have hΨ_sing : Ψ ({s} : TopologicalSpace.NonemptyCompacts V) =
      ({⟨s, Set.mem_univ s⟩} : TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V)) := by
    ext x
    simp only [Ψ, TopologicalSpace.NonemptyCompacts.coe_map,
      TopologicalSpace.NonemptyCompacts.coe_singleton, Set.image_singleton,
      Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  have hmap_opp : (∀ K : TopologicalSpace.NonemptyCompacts V, HasOnePointProperty (K : Set V)) ↔
      ∀ K : TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V),
        HasOnePointProperty (K : Set ↥(Set.univ : Set V)) :=
    ⟨fun h K ↦ (e.isometry.hasOnePointProperty_image_iff (K : Set _)).mp
        (by simpa only [Φ, TopologicalSpace.NonemptyCompacts.coe_map] using h (Φ K)),
     fun h K ↦ (e.symm.isometry.hasOnePointProperty_image_iff (K : Set V)).mp
        (by simpa only [Ψ, TopologicalSpace.NonemptyCompacts.coe_map] using h (Ψ K))⟩
  have hmap_cont : ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V) ↦
      compactMag (K : Set ↥(Set.univ : Set V))) ({⟨s, Set.mem_univ s⟩}) ↔
      ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts V ↦
        compactMag (K : Set V)) {s} := by
    constructor
    · intro h
      have hcomp : ContinuousAt ((fun K :
          TopologicalSpace.NonemptyCompacts ↥(Set.univ : Set V) ↦
          compactMag (K : Set ↥(Set.univ : Set V))) ∘ Ψ) {s} := by
        rw [← hΨ_sing] at h
        exact h.comp hΨ_iso.continuous.continuousAt
      refine hcomp.congr (Eventually.of_forall fun K ↦ ?_)
      simp only [Function.comp_apply, Ψ, TopologicalSpace.NonemptyCompacts.coe_map]
      exact e.symm.isometry.compactMag_image (K : Set V)
    · intro h
      have hcomp : ContinuousAt ((fun K : TopologicalSpace.NonemptyCompacts V ↦
          compactMag (K : Set V)) ∘ Φ) ({⟨s, Set.mem_univ s⟩}) := by
        rw [← hΦ_sing] at h
        exact h.comp hΦ_iso.continuous.continuousAt
      refine hcomp.congr (Eventually.of_forall fun K ↦ ?_)
      simp only [Function.comp_apply, Φ, TopologicalSpace.NonemptyCompacts.coe_map]
      exact e.isometry.compactMag_image (K : Set _)
  exact hmap_opp.trans (hiff.trans hmap_cont)

/-- Three-way equivalence between the compact one-point property and singleton continuity on a
tractable real normed vector space. -/
theorem IsTractable.onePointProperty_compact_tfae_normedSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hT : IsTractable V) :
    List.TFAE
      [∀ K : TopologicalSpace.NonemptyCompacts V, HasOnePointProperty (K : Set V),
       ∀ x : V, ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts V ↦
         compactMag (K : Set V)) {x},
       ∃ x : V, ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts V ↦
         compactMag (K : Set V)) {x}] := by
  tfae_have 1 → 2 := fun h x ↦
    (hT.onePointProperty_compact_iff_continuousAt_singleton_normedSpace x).mp h
  tfae_have 2 → 3 := fun h ↦ ⟨0, h 0⟩
  tfae_have 3 → 1 := fun ⟨x, hx⟩ ↦
    (hT.onePointProperty_compact_iff_continuousAt_singleton_normedSpace x).mpr hx
  tfae_finish

/-- Three-way equivalence on a tractable convex subset `C` that is locally conical at each of its
points. -/
theorem convex_onePointProperty_compact_tfae_of_locallyConical {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} (hT : IsTractable ↥C) (hconv : Convex ℝ C)
    (hcone : ∀ s ∈ C, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ C,
      ‖y - s‖ ≤ t * r → s + t⁻¹ • (y - s) ∈ C) :
    List.TFAE
      [∀ K : TopologicalSpace.NonemptyCompacts ↥C, HasOnePointProperty (K : Set ↥C),
       ∀ x : ↥C, ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts ↥C ↦
         compactMag (K : Set ↥C)) {x},
       C = ∅ ∨ ∃ x : ↥C, ContinuousAt (fun K : TopologicalSpace.NonemptyCompacts ↥C ↦
         compactMag (K : Set ↥C)) {x}] := by
  tfae_have 1 → 2 := fun h x ↦
    (onePointProperty_compact_iff_continuousAt_singleton_of_locallyConical hT x.2
      (hconv.starConvex x.2) (hcone x.1 x.2)).mp h
  tfae_have 2 → 3 := fun h ↦ by
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx⟩, h ⟨x, hx⟩⟩
  tfae_have 3 → 1 := by
    rintro (rfl | ⟨x, hx⟩)
    · exact fun K ↦ K.nonempty.elim fun x ↦ x.2.elim
    · exact (onePointProperty_compact_iff_continuousAt_singleton_of_locallyConical hT x.2
        (hconv.starConvex x.2) (hcone x.1 x.2)).mpr hx
  tfae_finish

end SingletonContinuity

/-! ### Compact vs. finite magnitude continuity on tractable spaces -/

section CompactVsFiniteContinuity

private def mapSubtypeNonemptyFinset {M : Type*} {B : Set M} (F : NonemptyFinset ↥B) :
    NonemptyFinset M :=
  ⟨F.1.map ⟨Subtype.val, Subtype.val_injective⟩, F.2.map⟩

private lemma isometry_mapSubtypeNonemptyFinset {M : Type*} [MetricSpace M] (B : Set M) :
    Isometry (mapSubtypeNonemptyFinset (M := M) (B := B)) := by
  intro F G
  rw [edist_dist, edist_dist]
  congr 1
  change hausdorffDist ((F.1.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset M) : Set M)
      ((G.1.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset M) : Set M) =
    hausdorffDist (F.1 : Set ↥B) (G.1 : Set ↥B)
  rw [Finset.coe_map, Finset.coe_map]
  exact hausdorffDist_image isometry_subtype_coe

private lemma finiteMag_mapSubtypeNonemptyFinset {M : Type*} [MetricSpace M] {B : Set M}
    (F : NonemptyFinset ↥B) :
    finiteMag (mapSubtypeNonemptyFinset F).1 = finiteMag F.1 :=
  isometry_subtype_coe.finiteMag_map Subtype.val_injective F.1

/-- For a tractable metric space `M`, `TopologicalSpace.NonemptyCompacts M` is proper. -/
theorem IsTractable.properSpace_nonemptyCompacts {M : Type*} [MetricSpace M] (hT : IsTractable M) :
    ProperSpace (TopologicalSpace.NonemptyCompacts M) := by
  have := hT.properSpace
  infer_instance

/-- For a tractable metric space `M`, `TopologicalSpace.NonemptyCompacts M` is complete. -/
theorem IsTractable.completeSpace_nonemptyCompacts {M : Type*} [MetricSpace M]
    (hT : IsTractable M) : CompleteSpace (TopologicalSpace.NonemptyCompacts M) := by
  have := hT.properSpace_nonemptyCompacts
  infer_instance

/-- For a tractable metric space `M`, `TopologicalSpace.NonemptyCompacts M` is a proper complete
metric space containing `Metric.NonemptyFinset M` as a dense isometric subspace. -/
theorem IsTractable.isCompletion_nonemptyCompacts {M : Type*} [MetricSpace M] (hT : IsTractable M) :
    ProperSpace (TopologicalSpace.NonemptyCompacts M) ∧
      CompleteSpace (TopologicalSpace.NonemptyCompacts M) ∧
      DenseRange (NonemptyFinset.toNonemptyCompacts (M := M)) :=
  ⟨hT.properSpace_nonemptyCompacts, hT.completeSpace_nonemptyCompacts,
    denseRange_toNonemptyCompacts⟩

/-- On a tractable metric space `M`, `compactMag` is uniformly continuous on `NonemptyCompacts M`
if and only if `finiteMag` is uniformly continuous on `NonemptyFinset M`. -/
theorem IsTractable.uniformContinuous_compactMag_iff_finiteMag {M : Type*} [MetricSpace M]
    (hT : IsTractable M) :
    UniformContinuous (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) ↔
      UniformContinuous (fun F : NonemptyFinset M ↦ finiteMag F.1) := by
  constructor
  · intro huc
    have hcomp := huc.comp isometry_toNonemptyCompacts.uniformContinuous
    have heq : (fun F : NonemptyFinset M ↦ finiteMag F.1) =
        (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) ∘
          NonemptyFinset.toNonemptyCompacts := by
      ext F
      exact ((compactMag_finset hT.isPosDef F.1).2).symm
    rwa [heq]
  · intro huc
    have hi_u : IsUniformInducing (NonemptyFinset.toNonemptyCompacts (M := M)) :=
      isometry_toNonemptyCompacts.isUniformInducing
    have hi_d : DenseRange (NonemptyFinset.toNonemptyCompacts (M := M)) :=
      denseRange_toNonemptyCompacts
    have hi_di : IsDenseInducing (NonemptyFinset.toNonemptyCompacts (M := M)) :=
      hi_u.isDenseInducing hi_d
    let g : TopologicalSpace.NonemptyCompacts M → ℝ :=
      hi_di.extend (fun F : NonemptyFinset M ↦ finiteMag F.1)
    have hg_uc : UniformContinuous g := uniformContinuous_uniformly_extend hi_u hi_d huc
    have hg_eq : ∀ F : NonemptyFinset M, g F.toNonemptyCompacts = finiteMag F.1 :=
      fun F ↦ hi_di.extend_eq huc.continuous F
    have hcoinc : g = fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M) := by
      ext K
      exact (forall_hasFiniteMag_and_eq_compactMag_of_continuous hT.isPosDef hg_uc.continuous
        hg_eq K).2
    rwa [← hcoinc]

/-- On a tractable metric space `M`, `compactMag` is `C`-Lipschitz on `NonemptyCompacts M` if and
only if `finiteMag` is `C`-Lipschitz on `NonemptyFinset M`. -/
theorem IsTractable.lipschitzWith_compactMag_iff_finiteMag {M : Type*} [MetricSpace M]
    (hT : IsTractable M) (C : NNReal) :
    LipschitzWith C (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) ↔
      LipschitzWith C (fun F : NonemptyFinset M ↦ finiteMag F.1) := by
  constructor
  · intro hlip
    have hcomp := hlip.comp isometry_toNonemptyCompacts.lipschitzWith
    rw [mul_one] at hcomp
    have heq : (fun F : NonemptyFinset M ↦ finiteMag F.1) =
        (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)) ∘
          NonemptyFinset.toNonemptyCompacts := by
      ext F
      exact ((compactMag_finset hT.isPosDef F.1).2).symm
    rwa [heq]
  · intro hlip
    have hcont : Continuous (fun K : TopologicalSpace.NonemptyCompacts M ↦
        compactMag (K : Set M)) :=
      (hT.uniformContinuous_compactMag_iff_finiteMag.mpr hlip.uniformContinuous).continuous
    rw [lipschitzWith_iff_dist_le_mul]
    intro K L
    have hdense : DenseRange (Prod.map (NonemptyFinset.toNonemptyCompacts (M := M))
        (NonemptyFinset.toNonemptyCompacts (M := M))) :=
      denseRange_toNonemptyCompacts.prodMap denseRange_toNonemptyCompacts
    have hclosed : IsClosed {p : TopologicalSpace.NonemptyCompacts M ×
        TopologicalSpace.NonemptyCompacts M |
        dist (compactMag (p.1 : Set M)) (compactMag (p.2 : Set M)) ≤ C * dist p.1 p.2} :=
      isClosed_le ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd))
        (continuous_const.mul (continuous_fst.dist continuous_snd))
    exact hdense.induction_on (p := fun p : TopologicalSpace.NonemptyCompacts M ×
        TopologicalSpace.NonemptyCompacts M ↦
        dist (compactMag (p.1 : Set M)) (compactMag (p.2 : Set M)) ≤ C * dist p.1 p.2)
      (K, L) hclosed fun ⟨F, G⟩ ↦ by
        change dist (compactMag (F.toNonemptyCompacts : Set M))
            (compactMag (G.toNonemptyCompacts : Set M)) ≤
          C * dist F.toNonemptyCompacts G.toNonemptyCompacts
        rw [NonemptyFinset.toNonemptyCompacts_coe, NonemptyFinset.toNonemptyCompacts_coe,
          (compactMag_finset hT.isPosDef F.1).2, (compactMag_finset hT.isPosDef G.1).2,
          isometry_toNonemptyCompacts.dist_eq]
        exact hlip.dist_le_mul F G

/-- Equivalent characterizations of global continuity of `compactMag` on `NonemptyCompacts M` for a
tractable metric space `M` (`proposition:compact-and-finite-magnitude-continuity`, item 3). -/
theorem IsTractable.compactMag_continuous_tfae {M : Type*} [MetricSpace M] (hT : IsTractable M) :
    List.TFAE
      [Continuous (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M)),
       ∀ B : Set M, Bornology.IsBounded B →
         UniformContinuous (fun F : NonemptyFinset ↥B ↦ finiteMag F.1),
       ∀ (x : M) {r : ℝ}, 0 < r →
         UniformContinuous (fun F : NonemptyFinset ↥(closedBall x r) ↦ finiteMag F.1)] := by
  have := hT.properSpace_nonemptyCompacts
  tfae_have 1 → 2 := by
    intro hcont B hB
    rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · rw [Metric.uniformContinuous_iff]
      exact fun _ _ ↦ ⟨1, zero_lt_one, fun F ↦ F.2.elim fun x _ ↦ x.2.elim⟩
    · obtain ⟨R, hR_pos, hBR⟩ := hB.subset_closedBall_lt 0 x₀
      let ψ : NonemptyFinset ↥B → TopologicalSpace.NonemptyCompacts M :=
        fun F ↦ (mapSubtypeNonemptyFinset F).toNonemptyCompacts
      have hψ_uc : UniformContinuous ψ :=
        (isometry_toNonemptyCompacts.comp (isometry_mapSubtypeNonemptyFinset B)).uniformContinuous
      have hψ_maps : ∀ F : NonemptyFinset ↥B,
          ψ F ∈ closedBall ({x₀} : TopologicalSpace.NonemptyCompacts M) R := by
        intro F
        rw [mem_closedBall, dist_singleton_nonemptyCompacts_le_iff _ x₀ hR_pos.le]
        intro y hy
        simp only [ψ, NonemptyFinset.toNonemptyCompacts_coe, mapSubtypeNonemptyFinset,
          Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hy
        obtain ⟨z, _, rfl⟩ := hy
        exact hBR z.2
      have huc_ball : UniformContinuousOn
          (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M))
          (closedBall ({x₀} : TopologicalSpace.NonemptyCompacts M) R) :=
        (isCompact_closedBall _ R).uniformContinuousOn_of_continuous hcont.continuousOn
      have hcomp_uc : UniformContinuous
          (fun F : NonemptyFinset ↥B ↦ compactMag (ψ F : Set M)) := by
        rw [← uniformContinuousOn_univ]
        exact huc_ball.comp hψ_uc.uniformContinuousOn fun F _ ↦ hψ_maps F
      have heq : (fun F : NonemptyFinset ↥B ↦ finiteMag F.1) =
          fun F : NonemptyFinset ↥B ↦ compactMag (ψ F : Set M) := by
        ext F
        simp only [ψ, NonemptyFinset.toNonemptyCompacts_coe,
          (compactMag_finset hT.isPosDef _).2, finiteMag_mapSubtypeNonemptyFinset]
      rwa [heq]
  tfae_have 2 → 3 := fun h x r _ ↦ h (closedBall x r) isBounded_closedBall
  tfae_have 3 → 1 := by
    intro hball
    let D : Set (TopologicalSpace.NonemptyCompacts M) :=
      Set.range (NonemptyFinset.toNonemptyCompacts (M := M))
    have hD : Dense D := denseRange_toNonemptyCompacts
    let f : ↥D → ℝ := fun K ↦ compactMag (K.1 : Set M)
    have hrestr : ∀ B : Set ↥D, Bornology.IsBounded B →
        UniformContinuous (B.domRestrict f) := by
      intro B hB
      rcases B.eq_empty_or_nonempty with rfl | ⟨K₀, _⟩
      · rw [Metric.uniformContinuous_iff]
        exact fun _ _ ↦ ⟨1, zero_lt_one, fun x ↦ x.2.elim⟩
      · obtain ⟨a, _⟩ := K₀.1.nonempty
        obtain ⟨r₁, hr₁_pos, hB_r₁⟩ := hB.subset_closedBall_lt 0 K₀
        obtain ⟨r₂, hr₂_pos, hK₀_r₂⟩ :=
          K₀.1.isCompact.isBounded.subset_closedBall_lt 0 a
        let R : ℝ := r₁ + r₂ + 1
        have hR_pos : 0 < R := by positivity
        have hsub_R : ∀ K : ↥B, (K.1.1 : Set M) ⊆ closedBall a R := by
          intro K x hxK
          have hcth : x ∈ cthickening r₁ (K₀.1 : Set M) :=
            TopologicalSpace.NonemptyCompacts.subset_cthickening_of_dist_le
              (mem_closedBall.mp (hB_r₁ K.2)) hxK
          have hinf_lt : infDist x (K₀.1 : Set M) < r₁ + 1 := by
            have hle := (mem_cthickening_iff_infDist_le K₀.1.nonempty hr₁_pos.le).mp hcth
            linarith
          obtain ⟨y, hyK₀, hxy⟩ := (infDist_lt_iff K₀.1.nonempty).mp hinf_lt
          rw [mem_closedBall]
          calc dist x a ≤ dist x y + dist y a := dist_triangle x y a
            _ ≤ (r₁ + 1) + r₂ := add_le_add hxy.le (mem_closedBall.mp (hK₀_r₂ hyK₀))
            _ = R := by ring
        classical
        let lift : ↥B → NonemptyFinset ↥(closedBall a R) := fun K ↦
          let F : NonemptyFinset M := K.1.2.choose
          have hF : F.toNonemptyCompacts = K.1.1 := K.1.2.choose_spec
          have hF_sub : ∀ x ∈ F.1, x ∈ closedBall a R := fun x hx ↦
            hsub_R K (by rw [← hF]; exact hx)
          let emb : ↥F.1 ↪ ↥(closedBall a R) :=
            ⟨fun x ↦ ⟨x.1, hF_sub x.1 x.2⟩,
              fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(closedBall a R) ↦ z.1) h)⟩
          ⟨F.1.attach.map emb, (Finset.attach_nonempty_iff.mpr F.2).map⟩
        have hlift_coe : ∀ K : ↥B,
            (mapSubtypeNonemptyFinset (lift K)).toNonemptyCompacts = K.1.1 := by
          intro K
          have hx_iff : ∀ x : M, x ∈ (K.1.1 : Set M) ↔ x ∈ K.1.2.choose.1 := fun x ↦
            (congrArg (fun L : TopologicalSpace.NonemptyCompacts M ↦ x ∈ (L : Set M))
              K.1.2.choose_spec).symm.to_iff
          ext x
          simp only [mapSubtypeNonemptyFinset, NonemptyFinset.toNonemptyCompacts_coe, lift,
            Finset.mem_coe, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
            true_and, Subtype.exists, exists_and_right, exists_eq_right, hx_iff]
          exact ⟨fun ⟨_, w, hb, h⟩ ↦ (show w = x from congrArg Subtype.val h) ▸ hb,
            fun hx ↦ ⟨hsub_R K ((hx_iff x).mpr hx), x, hx, rfl⟩⟩
        have hlift_iso : Isometry lift := fun K₁ K₂ ↦ by
          rw [← (isometry_toNonemptyCompacts.comp
            (isometry_mapSubtypeNonemptyFinset (closedBall a R))).edist_eq]
          change edist (mapSubtypeNonemptyFinset (lift K₁)).toNonemptyCompacts
            (mapSubtypeNonemptyFinset (lift K₂)).toNonemptyCompacts = edist K₁ K₂
          rw [hlift_coe K₁, hlift_coe K₂]; rfl
        have huc_comp : UniformContinuous (fun K : ↥B ↦ finiteMag (lift K).1) :=
          (hball a hR_pos).comp hlift_iso.uniformContinuous
        have heq : B.domRestrict f = fun K : ↥B ↦ finiteMag (lift K).1 := by
          ext K
          change compactMag (K.1.1 : Set M) = finiteMag (lift K).1
          rw [← hlift_coe K, NonemptyFinset.toNonemptyCompacts_coe,
            (compactMag_finset hT.isPosDef _).2, finiteMag_mapSubtypeNonemptyFinset]
        rwa [heq]
    obtain ⟨g, ⟨hg_cont, hg_eq⟩, _⟩ :=
      (existsUnique_continuous_extension_of_dense hD f).mpr hrestr
    have hg_fin : ∀ F : NonemptyFinset M, g F.toNonemptyCompacts = finiteMag F.1 := fun F ↦ by
      have h := hg_eq ⟨F.toNonemptyCompacts, ⟨F, rfl⟩⟩
      change g F.toNonemptyCompacts = compactMag (F.toNonemptyCompacts : Set M) at h
      rwa [NonemptyFinset.toNonemptyCompacts_coe, (compactMag_finset hT.isPosDef F.1).2] at h
    have hcoinc : g = fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M) :=
      funext fun K ↦ (forall_hasFiniteMag_and_eq_compactMag_of_continuous hT.isPosDef hg_cont
        hg_fin K).2
    rwa [← hcoinc]
  tfae_finish

/-- On a tractable metric space `M`, continuity of `compactMag` on `NonemptyCompacts M` implies
continuity of `finiteMag` on `NonemptyFinset M`. -/
theorem IsTractable.continuous_finiteMag_of_continuous_compactMag {M : Type*} [MetricSpace M]
    (hT : IsTractable M)
    (hcont : Continuous (fun K : TopologicalSpace.NonemptyCompacts M ↦ compactMag (K : Set M))) :
    Continuous (fun F : NonemptyFinset M ↦ finiteMag F.1) :=
  (hcont.comp isometry_toNonemptyCompacts.continuous).congr fun F ↦
    (compactMag_finset hT.isPosDef F.1).2

end CompactVsFiniteContinuity

end Metric
