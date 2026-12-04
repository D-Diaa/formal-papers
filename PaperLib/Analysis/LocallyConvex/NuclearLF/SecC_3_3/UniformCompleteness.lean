/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform Completeness, Cauchy Nets, Cauchy Filter-Bases, and Quasi-Completeness

Canonical uniformity invariance of completeness and quasi-completeness for uniform additive groups,
the dictionary between Cauchy nets and Cauchy filter-bases via tail filter-bases and pointed-set
nets, quasi-completeness via bounded Cauchy nets and filter-bases (including closure stability of
von Neumann boundedness without `T1Space`), boundedness of Cauchy sequences, and the equivalence
of completeness, sequential completeness, quasi-completeness, and metric completeness in
first-countable topological vector spaces.

## Main declarations

- `IsTopologicalAddGroup.completeSpace_rightUniformSpace_iff`,
  `IsTopologicalAddGroup.quasiCompleteSpace_rightUniformSpace_iff`: invariance of `CompleteSpace`
  and `QuasiCompleteSpace` under identification with `IsTopologicalAddGroup.rightUniformSpace`.
- `Filter.tailFilterBasis`, `Filter.mem_tailFilterBasis_iff`, `Filter.tailFilterBasis_filter`,
  `Filter.cauchySeq_iff_isCauchy_tailFilterBasis`, `Filter.tendsto_iff_tailFilterBasis_le`,
  `Filter.cauchySeq_iff_mem_nhds_zero`: tail filter-bases of nets and their Cauchy/convergence
  identities.
- `FilterBasis.IsCauchy`, `FilterBasis.isCauchy_def`, `FilterBasis.isCauchy_iff`,
  `FilterBasis.isCauchy_iff_mem_uniformity`, `FilterBasis.isCauchy_iff_mem_nhds_zero`: Cauchy
  filter-bases and their entourage and zero-neighborhood characterizations.
- `FilterBasis.PointedSet`, `FilterBasis.PointedSet.instPreorder`, `FilterBasis.PointedSet.le_iff`,
  `FilterBasis.PointedSet.instIsDirectedOrder`, `FilterBasis.PointedSet.nonempty_of_neBot`,
  `FilterBasis.net`, `FilterBasis.net_def`, `FilterBasis.net_apply`, `FilterBasis.map_net_atTop`,
  `FilterBasis.cauchySeq_net_iff`, `FilterBasis.tendsto_net_iff`: canonical net of a filter-basis.
- `CompleteSpace.exists_tendsto_of_cauchySeq`, `CompleteSpace.exists_filter_le_of_isCauchy`,
  `UniformSpace.completeSpace_tfae`, `IsTopologicalAddGroup.completeSpace_rightUniformSpace_tfae`:
  equivalences of completeness via Cauchy filters, Cauchy nets, and Cauchy filter-bases.
- `FilterBasis.IsVonNBounded`, `FilterBasis.isVonNBounded_def`, `FilterBasis.isVonNBounded_iff`,
  `FilterBasis.isVonNBounded_iff_exists_mem_filter`, `Filter.isVonNBounded_tailFilterBasis_iff`,
  `Bornology.IsVonNBounded.closure_of_regularSpace`,
  `Bornology.IsVonNBounded.closure_of_isTopologicalAddGroup`: von Neumann bounded filter-bases
  and closure preservation without separation axioms.
- `Bornology.quasiCompleteSpace_tfae`,
  `QuasiCompleteSpace.exists_tendsto_of_cauchySeq_of_isVonNBounded_tail`,
  `QuasiCompleteSpace.not_exists_isVonNBounded_tail_of_not_tendsto`,
  `CauchySeq.isVonNBounded_range`: characterizations of quasi-completeness and boundedness of
  Cauchy sequences.
- `UniformSpace.completeSpace_tfae_of_firstCountable`,
  `UniformSpace.exists_metricSpace_completeSpace_iff`,
  `UniformSpace.euclideanSpace_complex_fin_two_completeSpace_witness`,
  `FilterBasis.isCauchy_isVonNBounded_euclideanSpace`,
  `FilterBasis.not_isCauchy_not_isVonNBounded_euclideanSpace`: first-countable / metrizable TVS
  equivalences and concrete witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- Section C.3.3 (uniform completeness, Cauchy nets, Cauchy filter-bases, quasi-completeness, and
  first-countable / metrizable topological vector spaces):
  - Canonical TVS uniformity invariance:
    `IsTopologicalAddGroup.completeSpace_rightUniformSpace_iff`,
    `IsTopologicalAddGroup.quasiCompleteSpace_rightUniformSpace_iff`.
  - Dictionary between Cauchy nets and Cauchy filter-bases (cf. Narici–Beckenstein,
    *Topological Vector Spaces*, §3.1, Thm. 3.1.6; Schaefer, *Topological Vector Spaces*,
    Ch. I, pp. 6–10): `Filter.tailFilterBasis`, `FilterBasis.IsCauchy`, `FilterBasis.PointedSet`,
    `FilterBasis.net`, `UniformSpace.completeSpace_tfae`,
    `IsTopologicalAddGroup.completeSpace_rightUniformSpace_tfae`.
  - Quasi-completeness and boundedness of Cauchy sequences (cf. Bourbaki, *Topological Vector
    Spaces*, Ch. III, §1.6): `FilterBasis.IsVonNBounded`,
    `Bornology.IsVonNBounded.closure_of_isTopologicalAddGroup`,
    `Bornology.quasiCompleteSpace_tfae`,
    `QuasiCompleteSpace.exists_tendsto_of_cauchySeq_of_isVonNBounded_tail`,
    `CauchySeq.isVonNBounded_range`.
  - First-countable and metrizable TVSs: `UniformSpace.completeSpace_tfae_of_firstCountable`,
    `UniformSpace.exists_metricSpace_completeSpace_iff`.
-/

@[expose] public section

universe u v

open Filter Set Topology UniformSpace
open scoped Pointwise Uniformity

/-! ### Canonical Uniformity and Completeness Invariance -/

namespace IsTopologicalAddGroup

section Invariance

variable {E : Type*} [AddGroup E] [UniformSpace E] [IsUniformAddGroup E]

/-- In a uniform additive group, completeness with respect to the canonical right uniformity
`IsTopologicalAddGroup.rightUniformSpace E` coincides with `CompleteSpace E`. -/
theorem completeSpace_rightUniformSpace_iff :
    @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E) ↔ CompleteSpace E := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]

/-- In a uniform additive group with scalar action by a seminormed ring `𝕜`, quasi-completeness
with respect to `IsTopologicalAddGroup.rightUniformSpace E` coincides with
`QuasiCompleteSpace 𝕜 E`. -/
theorem quasiCompleteSpace_rightUniformSpace_iff {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E] :
    @QuasiCompleteSpace 𝕜 E _ (IsTopologicalAddGroup.rightUniformSpace E) _ _ ↔
      QuasiCompleteSpace 𝕜 E := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]

end Invariance

end IsTopologicalAddGroup

/-! ### Tail Filter-Bases and Cauchy Filter-Bases -/

namespace Filter

section TailFilterBasis

variable {ι : Type v} {α : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- The tail filter-basis associated to a net `u : ι → α` indexed by a nonempty directed preorder,
consisting of the tail images `{u '' Set.Ici i | i : ι}`. -/
def tailFilterBasis (u : ι → α) : FilterBasis α where
  sets := {s : Set α | ∃ i : ι, u '' Set.Ici i = s}
  nonempty :=
    let ⟨i⟩ := ‹Nonempty ι›
    ⟨u '' Set.Ici i, i, rfl⟩
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨u '' Set.Ici k, ⟨k, rfl⟩,
      subset_inter (image_mono (Ici_subset_Ici.mpr hik))
        (image_mono (Ici_subset_Ici.mpr hjk))⟩

/-- Membership characterization for `Filter.tailFilterBasis`. -/
@[simp, grind =]
theorem mem_tailFilterBasis_iff {u : ι → α} {s : Set α} :
    s ∈ Filter.tailFilterBasis u ↔ ∃ i : ι, u '' Set.Ici i = s :=
  Iff.rfl

/-- The filter generated by `Filter.tailFilterBasis u` is `Filter.atTop.map u`. -/
@[simp, grind =]
theorem tailFilterBasis_filter (u : ι → α) :
    (Filter.tailFilterBasis u).filter = Filter.atTop.map u := by
  ext s
  simp only [FilterBasis.mem_filter_iff, mem_tailFilterBasis_iff, (atTop_basis.map u).mem_iff,
    true_and, exists_exists_eq_and]

/-- A net `u : ι → α` tends to a filter `l` along `Filter.atTop` if and only if the filter
generated by its tail filter-basis is finer than `l`. -/
theorem tendsto_iff_tailFilterBasis_le {u : ι → α} {l : Filter α} :
    Filter.Tendsto u Filter.atTop l ↔ (Filter.tailFilterBasis u).filter ≤ l := by
  rw [tailFilterBasis_filter]
  rfl

end TailFilterBasis

end Filter

namespace FilterBasis

section IsCauchy

variable {α : Type u} [UniformSpace α]

/-- A filter-basis `B` on a uniform space `α` is Cauchy if its generated filter `B.filter` is a
Cauchy filter. -/
def IsCauchy (B : FilterBasis α) : Prop :=
  Cauchy B.filter

/-- Definitional equality for `FilterBasis.IsCauchy`. -/
theorem isCauchy_def (B : FilterBasis α) : B.IsCauchy = Cauchy B.filter :=
  rfl

/-- Characterization of `FilterBasis.IsCauchy` as `Cauchy B.filter`. -/
@[simp, grind =]
theorem isCauchy_iff (B : FilterBasis α) : B.IsCauchy ↔ Cauchy B.filter :=
  Iff.rfl

/-- A filter-basis `B` on a uniform space is Cauchy if and only if `B.filter` is nontrivial
(`NeBot`) and every entourage contains `s ×ˢ s` for some `s ∈ B`. -/
theorem isCauchy_iff_mem_uniformity (B : FilterBasis α) :
    B.IsCauchy ↔ B.filter.NeBot ∧ ∀ U ∈ 𝓤 α, ∃ s ∈ B, s ×ˢ s ⊆ U := by
  rw [isCauchy_iff, cauchy_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ ?_
  constructor
  · rintro ⟨t, ht, htU⟩
    obtain ⟨s, hs, hst⟩ := B.mem_filter_iff.mp ht
    exact ⟨s, hs, (Set.prod_mono hst hst).trans htU⟩
  · rintro ⟨s, hs, hsU⟩
    exact ⟨s, B.mem_filter_of_mem hs, hsU⟩

end IsCauchy

section IsCauchyUniformAddGroup

variable {E : Type u} [AddGroup E] [UniformSpace E] [IsUniformAddGroup E]

/-- In a uniform additive group, a filter-basis `B` is Cauchy if and only if `B.filter` is
nontrivial (`NeBot`) and for every zero-neighborhood `V ∈ 𝓝 (0 : E)` there exists `s ∈ B` with
`s - s ⊆ V`. -/
theorem isCauchy_iff_mem_nhds_zero (B : FilterBasis E) :
    B.IsCauchy ↔ B.filter.NeBot ∧ ∀ V ∈ 𝓝 (0 : E), ∃ s ∈ B, s - s ⊆ V := by
  rw [B.isCauchy_iff_mem_uniformity]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h V hV
    have hU : (fun p : E × E ↦ p.1 - p.2) ⁻¹' V ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero_swapped E]
      exact preimage_mem_comap hV
    obtain ⟨s, hs, hsU⟩ := h _ hU
    exact ⟨s, hs, Set.sub_subset_iff.mpr fun x hx y hy ↦ hsU (mk_mem_prod hx hy)⟩
  · intro h U hU
    rw [uniformity_eq_comap_nhds_zero_swapped E, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨s, hs, hsV⟩ := h V hV
    refine ⟨s, hs, fun p hp ↦ hVU ?_⟩
    exact Set.sub_subset_iff.mp hsV p.1 hp.1 p.2 hp.2

end IsCauchyUniformAddGroup

end FilterBasis

namespace Filter

section CauchyTail

variable {ι : Type v} {α : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- A net `u : ι → α` indexed by a nonempty directed preorder is a Cauchy net if and only if its
tail filter-basis `Filter.tailFilterBasis u` is Cauchy. -/
theorem cauchySeq_iff_isCauchy_tailFilterBasis [UniformSpace α] {u : ι → α} :
    CauchySeq u ↔ (Filter.tailFilterBasis u).IsCauchy := by
  rw [FilterBasis.isCauchy_iff, tailFilterBasis_filter]
  rfl

/-- In a uniform additive group, a net `u : ι → E` indexed by a nonempty directed preorder is
Cauchy if and only if for every zero-neighborhood `V ∈ 𝓝 (0 : E)` there exists `i₀` such that
`u i - u j ∈ V` for all `i ≥ i₀` and `j ≥ i₀`. -/
theorem cauchySeq_iff_mem_nhds_zero {E : Type u} [AddGroup E] [UniformSpace E]
    [IsUniformAddGroup E] {u : ι → E} :
    CauchySeq u ↔ ∀ V ∈ 𝓝 (0 : E), ∃ i₀ : ι, ∀ i ≥ i₀, ∀ j ≥ i₀, u i - u j ∈ V := by
  rw [cauchySeq_iff_isCauchy_tailFilterBasis, FilterBasis.isCauchy_iff_mem_nhds_zero,
    tailFilterBasis_filter]
  have hne : (Filter.atTop.map u).NeBot := inferInstance
  refine (and_iff_right hne).trans (forall₂_congr fun V _ ↦ ?_)
  simp only [mem_tailFilterBasis_iff, exists_exists_eq_and, Set.sub_subset_iff, mem_image,
    mem_Ici, forall_exists_index, and_imp]
  constructor
  · rintro ⟨i₀, hi₀⟩
    exact ⟨i₀, fun i hi j hj ↦ hi₀ _ i hi rfl _ j hj rfl⟩
  · rintro ⟨i₀, hi₀⟩
    exact ⟨i₀, fun _ i hi hx _ j hj hy ↦ hx ▸ hy ▸ hi₀ i hi j hj⟩

end CauchyTail

end Filter

/-! ### Canonical Net of a Filter-Basis -/

namespace FilterBasis

section PointedSet

variable {α : Type u}

/-- The type of pointed basis sets `{(s, x) | s ∈ B ∧ x ∈ s}` associated to a filter-basis `B`,
preordered by reverse inclusion of the first component. -/
def PointedSet (B : FilterBasis α) : Type u :=
  {p : Set α × α // p.1 ∈ B ∧ p.2 ∈ p.1}

/-- Preorder on `B.PointedSet` given by reverse inclusion of the chosen basis sets:
`p ≤ q ↔ q.1.1 ⊆ p.1.1`. -/
instance PointedSet.instPreorder (B : FilterBasis α) : Preorder B.PointedSet where
  le p q := q.1.1 ⊆ p.1.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ hpq hqr := hqr.trans hpq

/-- Characterization of the preorder relation on `B.PointedSet`. -/
@[simp, grind =]
theorem PointedSet.le_iff {B : FilterBasis α} {p q : B.PointedSet} :
    p ≤ q ↔ q.1.1 ⊆ p.1.1 :=
  Iff.rfl

/-- If `B.filter` is nontrivial (`NeBot`), then `B.PointedSet` is a directed preorder. -/
instance PointedSet.instIsDirectedOrder (B : FilterBasis α) [hB : B.filter.NeBot] :
    IsDirectedOrder B.PointedSet :=
  ⟨fun p q ↦ by
    obtain ⟨s, hs, hspq⟩ := B.inter_sets p.2.1 q.2.1
    obtain ⟨x, hx⟩ := hB.nonempty_of_mem (B.mem_filter_of_mem hs)
    exact ⟨⟨(s, x), hs, hx⟩, hspq.trans inter_subset_left, hspq.trans inter_subset_right⟩⟩

/-- If `B.filter` is nontrivial (`NeBot`), then `B.PointedSet` is nonempty. -/
theorem PointedSet.nonempty_of_neBot {B : FilterBasis α} (hB : B.filter.NeBot) :
    Nonempty B.PointedSet := by
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨x, hx⟩ := hB.nonempty_of_mem (B.mem_filter_of_mem hs)
  exact ⟨⟨(s, x), hs, hx⟩⟩

/-- The canonical net associated to a filter-basis `B`, sending each pointed basis set `(s, x)`
to its distinguished point `x`. -/
def net (B : FilterBasis α) : B.PointedSet → α :=
  fun p ↦ p.1.2

/-- Definitional equality for `FilterBasis.net`. -/
theorem net_def (B : FilterBasis α) : B.net = fun p ↦ p.1.2 :=
  rfl

/-- Evaluation of the canonical net `B.net` at a pointed basis set `p`. -/
@[simp, grind =]
theorem net_apply (B : FilterBasis α) (p : B.PointedSet) : B.net p = p.1.2 :=
  rfl

/-- When `B.filter` is nontrivial (`NeBot`), the pushforward of `Filter.atTop` along `B.net`
equals `B.filter`. -/
theorem map_net_atTop {B : FilterBasis α} (hB : B.filter.NeBot) :
    Filter.atTop.map B.net = B.filter := by
  have hne : Nonempty B.PointedSet := PointedSet.nonempty_of_neBot hB
  ext t
  simp only [mem_map, mem_atTop_sets, mem_preimage, net_apply, B.mem_filter_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.1.1, p.2.1, fun x hx ↦ ?_⟩
    exact hp ⟨(p.1.1, x), p.2.1, hx⟩ Subset.rfl
  · rintro ⟨s, hs, hst⟩
    obtain ⟨x, hx⟩ := hB.nonempty_of_mem (B.mem_filter_of_mem hs)
    exact ⟨⟨(s, x), hs, hx⟩, fun q hq ↦ hst (hq q.2.2)⟩

/-- When `B.filter` is nontrivial (`NeBot`), the canonical net `B.net` is Cauchy if and only if
the filter-basis `B` is Cauchy. -/
theorem cauchySeq_net_iff [UniformSpace α] {B : FilterBasis α} (hB : B.filter.NeBot) :
    CauchySeq B.net ↔ B.IsCauchy := by
  rw [CauchySeq, B.map_net_atTop hB, B.isCauchy_iff]

/-- When `B.filter` is nontrivial (`NeBot`), the canonical net `B.net` converges to `x` if and
only if `B.filter ≤ 𝓝 x`. -/
theorem tendsto_net_iff [TopologicalSpace α] {B : FilterBasis α} (hB : B.filter.NeBot) (x : α) :
    Filter.Tendsto B.net Filter.atTop (𝓝 x) ↔ B.filter ≤ 𝓝 x := by
  rw [Filter.Tendsto, B.map_net_atTop hB]

end PointedSet

end FilterBasis

/-! ### Completeness via Cauchy Nets and Cauchy Filter-Bases -/

section Completeness

private lemma asBasis_filter_eq {α : Type*} (f : Filter α) : f.asBasis.filter = f := by
  ext s
  simp only [FilterBasis.mem_filter_iff, Filter.asBasis]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ Filter.mem_of_superset ht hts, fun hs ↦ ⟨s, hs, Subset.rfl⟩⟩

namespace CompleteSpace

/-- In a complete uniform space, every Cauchy net indexed by an arbitrary preorder in any universe
`Type v` converges to a limit. -/
theorem exists_tendsto_of_cauchySeq {ι : Type v} {α : Type u} [Preorder ι] [UniformSpace α]
    [CompleteSpace α] {u : ι → α} (hu : CauchySeq u) :
    ∃ x : α, Filter.Tendsto u Filter.atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete hu

/-- In a complete uniform space, every Cauchy filter-basis converges to a limit. -/
theorem exists_filter_le_of_isCauchy {α : Type u} [UniformSpace α] [CompleteSpace α]
    {B : FilterBasis α} (hB : B.IsCauchy) : ∃ x : α, B.filter ≤ 𝓝 x :=
  CompleteSpace.complete hB

end CompleteSpace

namespace UniformSpace

/-- Equivalence of uniform completeness with convergence of all Cauchy nets (indexed in the same
universe) and convergence of all Cauchy filter-bases. -/
theorem completeSpace_tfae (α : Type u) [UniformSpace α] :
    List.TFAE
      [ CompleteSpace α,
        ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (u : ι → α),
          CauchySeq u → ∃ x : α, Filter.Tendsto u Filter.atTop (𝓝 x),
        ∀ B : FilterBasis α, B.IsCauchy → ∃ x : α, B.filter ≤ 𝓝 x ] := by
  tfae_have 1 → 2 := fun _ _ _ _ _ _ hu ↦ CompleteSpace.exists_tendsto_of_cauchySeq hu
  tfae_have 2 → 3 := fun h B hB ↦ by
    have hne : B.filter.NeBot := hB.1
    have hnonempty : Nonempty B.PointedSet := FilterBasis.PointedSet.nonempty_of_neBot hne
    obtain ⟨x, hx⟩ := h B.PointedSet B.net ((B.cauchySeq_net_iff hne).mpr hB)
    exact ⟨x, (B.tendsto_net_iff hne x).mp hx⟩
  tfae_have 3 → 1 := fun h ↦ ⟨fun {f} hf ↦ by
    have hB : f.asBasis.IsCauchy := by
      rwa [FilterBasis.isCauchy_iff, asBasis_filter_eq]
    obtain ⟨x, hx⟩ := h f.asBasis hB
    rw [asBasis_filter_eq] at hx
    exact ⟨x, hx⟩⟩
  tfae_finish

end UniformSpace

namespace IsTopologicalAddGroup

/-- For any commutative topological additive group `E`, completeness with respect to its canonical
right uniformity `IsTopologicalAddGroup.rightUniformSpace E` is equivalent to convergence of
right-uniform Cauchy nets, right-uniform Cauchy filter-bases, and their explicit zero-neighborhood
characterizations. -/
theorem completeSpace_rightUniformSpace_tfae (E : Type u) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] :
    List.TFAE
      [ @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E),
        ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (u : ι → E),
          @CauchySeq E ι (IsTopologicalAddGroup.rightUniformSpace E) _ u →
            ∃ x : E, Filter.Tendsto u Filter.atTop (𝓝 x),
        ∀ B : FilterBasis E,
          @FilterBasis.IsCauchy E (IsTopologicalAddGroup.rightUniformSpace E) B →
            ∃ x : E, B.filter ≤ 𝓝 x,
        ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (u : ι → E),
          (∀ V ∈ 𝓝 (0 : E), ∃ i₀ : ι, ∀ i ≥ i₀, ∀ j ≥ i₀, u i - u j ∈ V) →
            ∃ x : E, Filter.Tendsto u Filter.atTop (𝓝 x),
        ∀ B : FilterBasis E, B.filter.NeBot → (∀ V ∈ 𝓝 (0 : E), ∃ s ∈ B, s - s ⊆ V) →
          ∃ x : E, B.filter ≤ 𝓝 x ] := by
  let u : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have hu : @IsUniformAddGroup E u _ := isUniformAddGroup_of_addCommGroup
  have h123 := @UniformSpace.completeSpace_tfae E u
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 2 ↔ 4 := by
    refine forall_congr' fun ι ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ forall_congr' fun net ↦ ?_
    rw [@Filter.cauchySeq_iff_mem_nhds_zero ι _ _ _ E _ u hu net]
  tfae_have 3 ↔ 5 := by
    refine forall_congr' fun B ↦ ?_
    rw [@FilterBasis.isCauchy_iff_mem_nhds_zero E _ u hu B, and_imp]
  tfae_finish

end IsTopologicalAddGroup

end Completeness

/-! ### Von Neumann Bounded Filter-Bases and Quasi-Completeness -/

namespace FilterBasis

section VonNBounded

variable (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [Zero E] [SMul 𝕜 E] [TopologicalSpace E]

/-- A filter-basis `B` on `E` is von Neumann bounded over `𝕜` if it contains a von Neumann bounded
member. -/
def IsVonNBounded (B : FilterBasis E) : Prop :=
  ∃ s ∈ B, Bornology.IsVonNBounded 𝕜 s

/-- Definitional equality for `FilterBasis.IsVonNBounded`. -/
theorem isVonNBounded_def (B : FilterBasis E) :
    B.IsVonNBounded 𝕜 = ∃ s ∈ B, Bornology.IsVonNBounded 𝕜 s :=
  rfl

/-- Characterization of `FilterBasis.IsVonNBounded`. -/
@[simp, grind =]
theorem isVonNBounded_iff (B : FilterBasis E) :
    B.IsVonNBounded 𝕜 ↔ ∃ s ∈ B, Bornology.IsVonNBounded 𝕜 s :=
  Iff.rfl

/-- A filter-basis `B` is von Neumann bounded if and only if its generated filter `B.filter`
contains a von Neumann bounded set. -/
theorem isVonNBounded_iff_exists_mem_filter (B : FilterBasis E) :
    B.IsVonNBounded 𝕜 ↔ ∃ t ∈ B.filter, Bornology.IsVonNBounded 𝕜 t := by
  constructor
  · rintro ⟨s, hs, hsb⟩
    exact ⟨s, B.mem_filter_of_mem hs, hsb⟩
  · rintro ⟨t, ht, htb⟩
    obtain ⟨s, hs, hst⟩ := B.mem_filter_iff.mp ht
    exact ⟨s, hs, htb.subset hst⟩

end VonNBounded

end FilterBasis

namespace Filter

/-- The tail filter-basis of a net `u : ι → E` is von Neumann bounded if and only if `u` admits a
von Neumann bounded tail `u '' Set.Ici i₀`. -/
theorem isVonNBounded_tailFilterBasis_iff (𝕜 : Type*) {ι : Type v} {E : Type u}
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [SeminormedRing 𝕜] [Zero E] [SMul 𝕜 E]
    [TopologicalSpace E] {u : ι → E} :
    (Filter.tailFilterBasis u).IsVonNBounded 𝕜 ↔
      ∃ i₀ : ι, Bornology.IsVonNBounded 𝕜 (u '' Set.Ici i₀) := by
  simp only [FilterBasis.isVonNBounded_iff, mem_tailFilterBasis_iff, exists_exists_eq_and]

end Filter

namespace Bornology

section ClosureVonNBounded

/-- The closure of a von Neumann bounded set is von Neumann bounded in any regular space with
continuous constant scalar multiplication by a normed division ring (without requiring
`T1Space`). -/
theorem IsVonNBounded.closure_of_regularSpace {𝕜 E : Type*} [NormedDivisionRing 𝕜] [Zero E]
    [MulAction 𝕜 E] [TopologicalSpace E] [RegularSpace E] [ContinuousConstSMul 𝕜 E]
    {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (_root_.closure s) := by
  intro V hV
  obtain ⟨W, hW_nhds, hW_closed, hWV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨r, hr_pos, hr⟩ := (hs hW_nhds).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc ↦ ?_⟩
  have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
  exact (closure_minimal (hr c hc) (isClosedMap_smul_of_ne_zero hc0 W hW_closed)).trans
    (smul_set_mono hWV)

/-- The closure of a von Neumann bounded set is von Neumann bounded in any topological additive
group with continuous constant scalar multiplication by a normed division ring (without requiring
`T1Space`). -/
theorem IsVonNBounded.closure_of_isTopologicalAddGroup {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [AddGroup E] [MulAction 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (_root_.closure s) :=
  hs.closure_of_regularSpace

end ClosureVonNBounded

section QuasiComplete

/-- Characterization of quasi-completeness in terms of bounded Cauchy filters, bounded Cauchy
filter-bases, and Cauchy nets with a von Neumann bounded tail (without requiring `T1Space`). -/
theorem quasiCompleteSpace_tfae (𝕜 : Type*) (E : Type u) [NormedDivisionRing 𝕜] [Zero E]
    [MulAction 𝕜 E] [UniformSpace E] [ContinuousConstSMul 𝕜 E] :
    List.TFAE
      [ QuasiCompleteSpace 𝕜 E,
        ∀ f : Filter E, Cauchy f → (∃ s ∈ f, Bornology.IsVonNBounded 𝕜 s) → ∃ x : E, f ≤ 𝓝 x,
        ∀ B : FilterBasis E, B.IsCauchy → B.IsVonNBounded 𝕜 → ∃ x : E, B.filter ≤ 𝓝 x,
        ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (u : ι → E),
          CauchySeq u → (∃ i₀ : ι, Bornology.IsVonNBounded 𝕜 (u '' Set.Ici i₀)) →
            ∃ x : E, Filter.Tendsto u Filter.atTop (𝓝 x) ] := by
  tfae_have 1 → 2 := fun hqc f hf ⟨s, hsf, hsb⟩ ↦ by
    have hcl_complete : IsComplete (_root_.closure s) :=
      hqc.quasiComplete hsb.closure_of_regularSpace isClosed_closure
    have hle : f ≤ 𝓟 (_root_.closure s) :=
      Filter.le_principal_iff.mpr (Filter.mem_of_superset hsf subset_closure)
    obtain ⟨x, -, hx⟩ := hcl_complete f hf hle
    exact ⟨x, hx⟩
  tfae_have 2 → 3 := fun h B hB hBb ↦
    h B.filter hB ((B.isVonNBounded_iff_exists_mem_filter 𝕜).mp hBb)
  tfae_have 3 → 4 := fun h ι _ _ _ u hu hbd ↦ by
    obtain ⟨x, hx⟩ := h (Filter.tailFilterBasis u)
      (Filter.cauchySeq_iff_isCauchy_tailFilterBasis.mp hu)
      ((Filter.isVonNBounded_tailFilterBasis_iff 𝕜).mpr hbd)
    exact ⟨x, Filter.tendsto_iff_tailFilterBasis_le.mpr hx⟩
  tfae_have 4 → 1 := fun h ↦ ⟨fun s hsb hs_cl f hf hfs ↦ by
    have hne : f.asBasis.filter.NeBot := by
      rw [asBasis_filter_eq]
      exact hf.1
    have hnonempty : Nonempty f.asBasis.PointedSet :=
      FilterBasis.PointedSet.nonempty_of_neBot hne
    have hBc : f.asBasis.IsCauchy := by
      rwa [FilterBasis.isCauchy_iff, asBasis_filter_eq]
    have hcs : CauchySeq f.asBasis.net := (f.asBasis.cauchySeq_net_iff hne).mpr hBc
    have hs_mem : s ∈ f.asBasis := Filter.le_principal_iff.mp hfs
    obtain ⟨x₀, hx₀⟩ := hf.1.nonempty_of_mem (Filter.le_principal_iff.mp hfs)
    let p₀ : f.asBasis.PointedSet := ⟨(s, x₀), hs_mem, hx₀⟩
    have htail_sub : f.asBasis.net '' Set.Ici p₀ ⊆ s := by
      rintro _ ⟨q, hq, rfl⟩
      exact hq q.2.2
    obtain ⟨x, hx⟩ := h f.asBasis.PointedSet f.asBasis.net hcs ⟨p₀, hsb.subset htail_sub⟩
    have hfle : f ≤ 𝓝 x := by
      rw [← asBasis_filter_eq f]
      exact (f.asBasis.tendsto_net_iff hne x).mp hx
    have hcluster : ClusterPt x (𝓟 s) := by
      rw [ClusterPt]
      exact hf.1.mono (le_inf hfle hfs)
    have hxs : x ∈ s := hs_cl.closure_eq ▸ mem_closure_iff_clusterPt.mpr hcluster
    exact ⟨x, hxs, hfle⟩⟩
  tfae_finish

end QuasiComplete

end Bornology

namespace QuasiCompleteSpace

section ArbitraryUniverse

variable {ι : Type v} {𝕜 : Type*} {E : Type u} [Preorder ι] [NormedDivisionRing 𝕜] [Zero E]
  [MulAction 𝕜 E] [UniformSpace E] [ContinuousConstSMul 𝕜 E] [QuasiCompleteSpace 𝕜 E]

/-- In a quasi-complete space, every Cauchy net `u : ι → E` (indexed by an arbitrary preorder in
any universe `Type v`) admitting a von Neumann bounded tail converges to a limit. -/
theorem exists_tendsto_of_cauchySeq_of_isVonNBounded_tail {u : ι → E} (hu : CauchySeq u)
    (hbd : ∃ i₀ : ι, Bornology.IsVonNBounded 𝕜 (u '' Set.Ici i₀)) :
    ∃ x : E, Filter.Tendsto u Filter.atTop (𝓝 x) := by
  obtain ⟨i₀, hi₀⟩ := hbd
  have hcl_complete : IsComplete (closure (u '' Set.Ici i₀)) :=
    QuasiCompleteSpace.quasiComplete hi₀.closure_of_regularSpace isClosed_closure
  have htail_mem : u '' Set.Ici i₀ ∈ Filter.atTop.map u :=
    Filter.mem_map.mpr
      (Filter.mem_of_superset (Filter.Ici_mem_atTop i₀) (Set.subset_preimage_image u (Set.Ici i₀)))
  have hle : Filter.atTop.map u ≤ 𝓟 (closure (u '' Set.Ici i₀)) :=
    Filter.le_principal_iff.mpr (Filter.mem_of_superset htail_mem subset_closure)
  obtain ⟨x, -, hx⟩ := hcl_complete (Filter.atTop.map u) hu hle
  exact ⟨x, hx⟩

/-- Contrapositive of `exists_tendsto_of_cauchySeq_of_isVonNBounded_tail`: a non-convergent Cauchy
net in a quasi-complete space cannot admit any von Neumann bounded tail. -/
theorem not_exists_isVonNBounded_tail_of_not_tendsto {u : ι → E} (hu : CauchySeq u)
    (h : ∀ x : E, ¬ Filter.Tendsto u Filter.atTop (𝓝 x)) :
    ¬ ∃ i₀ : ι, Bornology.IsVonNBounded 𝕜 (u '' Set.Ici i₀) :=
  fun hbd ↦
    let ⟨x, hx⟩ := exists_tendsto_of_cauchySeq_of_isVonNBounded_tail hu hbd
    h x hx

end ArbitraryUniverse

end QuasiCompleteSpace

/-- Every `ℕ`-indexed Cauchy sequence in a uniform topological vector space has von Neumann bounded
range. -/
theorem CauchySeq.isVonNBounded_range (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    {u : ℕ → E} (hu : CauchySeq u) : Bornology.IsVonNBounded 𝕜 (Set.range u) :=
  hu.totallyBounded_range.isVonNBounded 𝕜

/-! ### First-Countable and Metrizable Topological Vector Spaces -/

namespace UniformSpace

section FirstCountable

variable (𝕜 : Type*) (E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [u : UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [FirstCountableTopology E]

/-- In a first-countable uniform topological vector space, completeness, sequential completeness,
and quasi-completeness are all equivalent. -/
theorem completeSpace_tfae_of_firstCountable :
    List.TFAE
      [ CompleteSpace E,
        ∀ s : ℕ → E, CauchySeq s → ∃ x : E, Filter.Tendsto s Filter.atTop (𝓝 x),
        QuasiCompleteSpace 𝕜 E ] := by
  tfae_have 1 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun _ s hs ↦ by
    have hbd : Bornology.IsVonNBounded 𝕜 (s '' Set.Ici 0) :=
      (hs.isVonNBounded_range 𝕜).subset (Set.image_subset_range s (Set.Ici 0))
    exact QuasiCompleteSpace.exists_tendsto_of_cauchySeq_of_isVonNBounded_tail hs ⟨0, hbd⟩
  tfae_have 2 → 1 := fun hseq ↦ by
    have hcg : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    exact UniformSpace.complete_of_cauchySeq_tendsto hseq
  tfae_finish

/-- Every first-countable `T0Space` uniform topological vector space admits a compatible
`MetricSpace` structure whose uniformity coincides with the given `UniformSpace` and in which
metric completeness coincides with uniform completeness, sequential completeness, and
quasi-completeness. -/
theorem exists_metricSpace_completeSpace_iff [T0Space E] :
    ∃ m : MetricSpace E,
      m.toUniformSpace = u ∧
        (@CompleteSpace E m.toUniformSpace ↔ CompleteSpace E) ∧
        (@CompleteSpace E m.toUniformSpace ↔
          ∀ s : ℕ → E, CauchySeq s → ∃ x : E, Filter.Tendsto s Filter.atTop (𝓝 x)) ∧
        (@CompleteSpace E m.toUniformSpace ↔ QuasiCompleteSpace 𝕜 E) := by
  have hcg : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let m : MetricSpace E := UniformSpace.metricSpace E
  have htfae := completeSpace_tfae_of_firstCountable 𝕜 E
  exact ⟨m, rfl, Iff.rfl, htfae.out 1 2, htfae.out 1 3⟩

end FirstCountable

/-! ### Concrete Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

/-- Concrete nontrivial witness on `EuclideanSpace ℂ (Fin 2)`: nontriviality, metrizability,
completeness, sequential completeness, and quasi-completeness all hold simultaneously. -/
theorem euclideanSpace_complex_fin_two_completeSpace_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      TopologicalSpace.MetrizableSpace (EuclideanSpace ℂ (Fin 2)) ∧
      CompleteSpace (EuclideanSpace ℂ (Fin 2)) ∧
      (∀ s : ℕ → EuclideanSpace ℂ (Fin 2), CauchySeq s →
        ∃ x : EuclideanSpace ℂ (Fin 2), Filter.Tendsto s Filter.atTop (𝓝 x)) ∧
      QuasiCompleteSpace ℂ (EuclideanSpace ℂ (Fin 2)) := by
  have htfae := completeSpace_tfae_of_firstCountable ℂ (EuclideanSpace ℂ (Fin 2))
  have hcomp : CompleteSpace (EuclideanSpace ℂ (Fin 2)) := inferInstance
  refine ⟨⟨⟨EuclideanSpace.single 0 (1 : ℂ), 0, ?_⟩⟩, inferInstance, hcomp,
    (htfae.out 1 2).mp hcomp, inferInstance⟩
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
  simp at h0

end UniformSpace

namespace FilterBasis

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)`: the tail filter-basis of the constant zero
sequence is both Cauchy and von Neumann bounded over `ℂ`. -/
theorem isCauchy_isVonNBounded_euclideanSpace :
    let B : FilterBasis (EuclideanSpace ℂ (Fin 2)) :=
      Filter.tailFilterBasis (fun _ : ℕ ↦ (0 : EuclideanSpace ℂ (Fin 2)))
    B.IsCauchy ∧ B.IsVonNBounded ℂ := by
  refine ⟨(Filter.cauchySeq_iff_isCauchy_tailFilterBasis).mp (cauchySeq_const 0),
    (Filter.isVonNBounded_tailFilterBasis_iff ℂ).mpr ⟨0, ?_⟩⟩
  refine (Bornology.isVonNBounded_singleton (𝕜 := ℂ) (0 : EuclideanSpace ℂ (Fin 2))).subset ?_
  rintro _ ⟨_, _, rfl⟩
  exact Set.mem_singleton 0

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the tail filter-basis of the unbounded
sequence `n ↦ (n : ℂ) • e₀` is neither Cauchy nor von Neumann bounded over `ℂ`. -/
theorem not_isCauchy_not_isVonNBounded_euclideanSpace :
    let u : ℕ → EuclideanSpace ℂ (Fin 2) :=
      fun n ↦ (n : ℂ) • EuclideanSpace.single 0 (1 : ℂ)
    ¬ (Filter.tailFilterBasis u).IsCauchy ∧ ¬ (Filter.tailFilterBasis u).IsVonNBounded ℂ := by
  intro u
  have hnorm : ∀ n : ℕ, ‖u n‖ = n := fun n ↦ by
    simp [u, norm_smul]
  have hnot_bdd : ¬ (Filter.tailFilterBasis u).IsVonNBounded ℂ := by
    rw [Filter.isVonNBounded_tailFilterBasis_iff]
    rintro ⟨N, hN⟩
    obtain ⟨R, hR⟩ := (NormedSpace.image_isVonNBounded_iff (𝕜 := ℂ)).mp hN
    obtain ⟨k, hk⟩ := exists_nat_gt (max R (N : ℝ))
    have hNk : N ≤ k := Nat.cast_le.mp ((le_max_right R (N : ℝ)).trans hk.le)
    have hle : (k : ℝ) ≤ R := hnorm k ▸ hR k hNk
    exact (hle.trans (le_max_left R (N : ℝ))).not_gt hk
  refine ⟨fun hC ↦ hnot_bdd ?_, hnot_bdd⟩
  have hcs : CauchySeq u := Filter.cauchySeq_iff_isCauchy_tailFilterBasis.mpr hC
  exact (Filter.isVonNBounded_tailFilterBasis_iff ℂ).mpr
    ⟨0, (hcs.isVonNBounded_range ℂ).subset (Set.image_subset_range u (Set.Ici 0))⟩

end FilterBasis
