/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.IsLocalHomeomorph

import TauCeti.Topology.OpenPartialHomeomorph.Baire
import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.OpenPartialHomeomorph.SimplyConnected

/-!
# Local Topological Invariants, Compact Cutoffs, Meagreness, and Simple Connectivity

This module extends the `TauCeti` open partial homeomorphism foundations under standard Lean axioms
with bidirectional local topological invariants, a typeclass-free compact cutoff extension operator,
local-homeomorphism transport of punctured neighbourhoods and the Baire property, and sharpness
witnesses on `ℝ`.

## Main definitions

* `PaperLib.OpenPartialHomeomorph.extendOffCompact`: extends `g ∘ e` from `e.source` to all of
  `X` by a constant fallback value `c` outside `e.source` without `[Decidable (x ∈ e.source)]`
  binders.

## Main results

* `PaperLib.OpenPartialHomeomorph.isCompact_image_iff_of_subset_source` and
  `PaperLib.OpenPartialHomeomorph.isCompact_symm_image_iff_of_subset_target`: compactness
  equivalences for images and inverse images of subsets contained in the source or target.
* `PaperLib.OpenPartialHomeomorph.isClosed_image_of_isCompact` and
  `PaperLib.OpenPartialHomeomorph.isClosed_symm_image_of_closure_subset_source`: ambient closedness
  of forward images of compact subsets into Hausdorff spaces and of inverse images of closed subsets
  whose image closure stays inside `e.source`.
* `PaperLib.OpenPartialHomeomorph.not_isClosed_image_univ_univUnitBall_real`: sharpness witness on
  `ℝ` showing that `OpenPartialHomeomorph.univUnitBall` sends the closed set `Set.univ` to the
  open unit ball `Metric.ball (0 : ℝ) 1`, which is not closed in `ℝ`.
* `PaperLib.OpenPartialHomeomorph.map_nhdsNE_eq`,
  `PaperLib.OpenPartialHomeomorph.symm_map_nhdsNE_eq`,
  `PaperLib.OpenPartialHomeomorph.mem_nhdsNE_iff`,
  `PaperLib.OpenPartialHomeomorph.mem_nhdsNE_iff_preimage`,
  `PaperLib.OpenPartialHomeomorph.nhdsNE_neBot_iff`,
  `PaperLib.IsLocalHomeomorph.map_nhdsNE_eq`, and
  `PaperLib.IsLocalHomeomorph.nhdsNE_neBot_iff`: exact punctured neighbourhood filter equalities,
  membership equivalences, and non-isolation equivalences.
* `PaperLib.OpenPartialHomeomorph.eventuallyConst_comp_symm_iff`: unconditional equivalence between
  eventual constancy of `f` near `x` and eventual constancy of its coordinate representative
  `z ↦ e₂ (f (e₁.symm z))` near `e₁ x`, requiring zero continuity assumptions on `f`.
* `PaperLib.OpenPartialHomeomorph.extendOffCompact_def`,
  `PaperLib.OpenPartialHomeomorph.extendOffCompact_apply_of_mem`,
  `PaperLib.OpenPartialHomeomorph.extendOffCompact_apply_of_notMem`,
  `PaperLib.OpenPartialHomeomorph.extendOffCompact_eq_of_notMem_symm_image`, and
  `PaperLib.OpenPartialHomeomorph.continuous_extendOffCompact`: evaluation, support-complement, and
  continuity API for `extendOffCompact`.
* `PaperLib.OpenPartialHomeomorph.isMeagre_image_iff`,
  `PaperLib.OpenPartialHomeomorph.isMeagre_symm_image_iff`,
  `PaperLib.IsLocalHomeomorph.baireSpace`, and
  `PaperLib.PartialHomeomorph.isSimplyConnected_image_iff`: bidirectional preservation of
  meagreness and simple connectivity, and pullback of `BaireSpace` along any `IsLocalHomeomorph`.
* `PaperLib.OpenPartialHomeomorph.not_exists_mem_nhds_isPathConnected_sdiff_singleton_real`:
  one-dimensional sharpness witness showing that no neighbourhood `B` of `0` in `ℝ` has `B \ {0}`
  path-connected, confirming sharpness of `1 < Module.rank ℝ E` in
  `OpenPartialHomeomorph.exists_mem_nhds_isSimplyConnected_isPathConnected_sdiff_singleton`.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris; Addison-Wesley Publishing Co., Chapters I and II, MR205210.
* [R. Engelking, *General topology*][engelking1989] (1989), Heldermann Verlag, Berlin,
  Section 3.9, ISBN 3-88538-006-4, MR1039321.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press, Chapter 1,
  ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

open partial homeomorphism, local homeomorphism, punctured neighbourhood, Baire space,
simple connectivity
-/

public section

namespace PaperLib

open Filter Function Metric Set Topology

namespace OpenPartialHomeomorph

open _root_.OpenPartialHomeomorph (image_source_eq_target univUnitBall univUnitBall_source
  univUnitBall_target)

section CompactAndClosed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : _root_.OpenPartialHomeomorph X Y)

/-- For a subset `s ⊆ e.source`, the forward image `e '' s` is compact in `Y` if and only if `s` is
compact in `X`. -/
theorem isCompact_image_iff_of_subset_source {s : Set X} (hse : s ⊆ e.source) :
    IsCompact (e '' s) ↔ IsCompact s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_of_continuousOn (e.continuousOn.mono hse)⟩
  have hst : e '' s ⊆ e.target := (image_mono hse).trans e.image_source_subset
  rw [← e.symm_image_image_of_subset_source hse]
  exact h.image_of_continuousOn (e.continuousOn_symm.mono hst)

/-- For a subset `t ⊆ e.target`, the inverse image `e.symm '' t` is compact in `X` if and only if
`t` is compact in `Y`. -/
theorem isCompact_symm_image_iff_of_subset_target {t : Set Y} (hte : t ⊆ e.target) :
    IsCompact (e.symm '' t) ↔ IsCompact t :=
  isCompact_image_iff_of_subset_source e.symm hte

/-- The forward image under `e` of a compact subset `s ⊆ e.source` is closed in the ambient space
`Y` when `Y` is Hausdorff. -/
theorem isClosed_image_of_isCompact [T2Space Y] {s : Set X} (hs : IsCompact s)
    (hse : s ⊆ e.source) : IsClosed (e '' s) :=
  ((isCompact_image_iff_of_subset_source e hse).mpr hs).isClosed

/-- The inverse image `e.symm '' t` of a closed subset `t ⊆ e.target` is closed in the ambient
space `X` whenever `closure (e.symm '' t) ⊆ e.source`, without any compactness assumption. -/
theorem isClosed_symm_image_of_closure_subset_source {t : Set Y} (ht : IsClosed t)
    (hte : t ⊆ e.target) (hclosure : closure (e.symm '' t) ⊆ e.source) :
    IsClosed (e.symm '' t) :=
  e.symm.isClosed_image_of_closure_subset_target ht hte hclosure

end CompactAndClosed

/-- Sharpness witness for `OpenPartialHomeomorph.isClosed_image_of_closure_subset_target`: the open
unit-ball homeomorphism `OpenPartialHomeomorph.univUnitBall` on `ℝ` has source `Set.univ`, which is
closed in `ℝ`, yet its image `univUnitBall '' Set.univ = Metric.ball 0 1` is not closed in `ℝ`
because its closure `Metric.closedBall 0 1` leaves `univUnitBall.target`. -/
theorem not_isClosed_image_univ_univUnitBall_real :
    ¬ IsClosed ((univUnitBall : _root_.OpenPartialHomeomorph ℝ ℝ) '' (Set.univ : Set ℝ)) := by
  have himg :
      (univUnitBall : _root_.OpenPartialHomeomorph ℝ ℝ) '' (Set.univ : Set ℝ) = ball (0 : ℝ) 1 := by
    rw [← univUnitBall_source (E := ℝ), image_source_eq_target, univUnitBall_target]
  rw [himg]
  intro hcl
  have h1 : (1 : ℝ) ∈ closure (ball (0 : ℝ) 1) := by
    rw [closure_ball (0 : ℝ) one_ne_zero, mem_closedBall_iff_norm]
    norm_num
  have h1' : (1 : ℝ) ∈ ball (0 : ℝ) 1 := hcl.closure_eq ▸ h1
  rw [mem_ball_iff_norm] at h1'
  norm_num at h1'

section NhdsNE

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : _root_.OpenPartialHomeomorph X Y)

/-- An open partial homeomorphism maps the punctured neighbourhood filter `𝓝[≠] x` at any point
`x ∈ e.source` onto the punctured neighbourhood filter `𝓝[≠] (e x)`. -/
theorem map_nhdsNE_eq {x : X} (hx : x ∈ e.source) :
    map e (𝓝[≠] x) = 𝓝[≠] (e x) := by
  refine le_antisymm (e.tendsto_nhdsNE hx) ?_
  have hsymm : Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
    simpa only [e.left_inv hx] using e.symm.tendsto_nhdsNE (e.map_source hx)
  refine le_map_of_right_inverse ?_ hsymm
  exact eventually_nhdsWithin_of_eventually_nhds (e.eventually_right_inverse' hx)

/-- The inverse `e.symm` maps the punctured neighbourhood filter `𝓝[≠] (e x)` onto `𝓝[≠] x` for
every `x ∈ e.source`. -/
theorem symm_map_nhdsNE_eq {x : X} (hx : x ∈ e.source) :
    map e.symm (𝓝[≠] (e x)) = 𝓝[≠] x :=
  (map_nhdsNE_eq e.symm (e.map_source hx)).trans (by rw [e.left_inv hx])

/-- For `x ∈ e.source`, a set `t ⊆ Y` belongs to the punctured neighbourhood filter `𝓝[≠] (e x)`
if and only if `e.source ∩ e ⁻¹' t` belongs to `𝓝[≠] x`. -/
theorem mem_nhdsNE_iff {x : X} (hx : x ∈ e.source) {t : Set Y} :
    t ∈ 𝓝[≠] (e x) ↔ e.source ∩ e ⁻¹' t ∈ 𝓝[≠] x := by
  rw [← map_nhdsNE_eq e hx, mem_map]
  exact ⟨fun ht ↦ inter_mem (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)) ht,
    fun ht ↦ mem_of_superset ht inter_subset_right⟩

/-- Unintersected preimage form of `PaperLib.OpenPartialHomeomorph.mem_nhdsNE_iff`: for
`x ∈ e.source`, `t ∈ 𝓝[≠] (e x)` holds if and only if `e ⁻¹' t ∈ 𝓝[≠] x`. -/
theorem mem_nhdsNE_iff_preimage {x : X} (hx : x ∈ e.source) {t : Set Y} :
    t ∈ 𝓝[≠] (e x) ↔ e ⁻¹' t ∈ 𝓝[≠] x := by
  rw [← map_nhdsNE_eq e hx, mem_map]

/-- A point `x ∈ e.source` is non-isolated in `X` (`(𝓝[≠] x).NeBot`) if and only if its image
`e x` is non-isolated in `Y` (`(𝓝[≠] (e x)).NeBot`). -/
theorem nhdsNE_neBot_iff {x : X} (hx : x ∈ e.source) :
    (𝓝[≠] x).NeBot ↔ (𝓝[≠] (e x)).NeBot := by
  rw [← map_nhdsNE_eq e hx, map_neBot_iff]

end NhdsNE

section EventuallyConst

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- Given open partial homeomorphisms `e₁ : OpenPartialHomeomorph X Z` and
`e₂ : OpenPartialHomeomorph Y W`, a map `f : X → Y`, and a point `x ∈ e₁.source` such that
`f (e₁.symm z) ∈ e₂.source` for all `z` in a neighbourhood of `e₁ x`, the coordinate representative
`z ↦ e₂ (f (e₁.symm z))` is eventually constant near `e₁ x` if and only if `f` is eventually
constant near `x` (with no continuity assumption on `f`). -/
theorem eventuallyConst_comp_symm_iff {f : X → Y} {x : X}
    (e₁ : _root_.OpenPartialHomeomorph X Z) (e₂ : _root_.OpenPartialHomeomorph Y W)
    (hx : x ∈ e₁.source) (hZ2 : ∀ᶠ z in 𝓝 (e₁ x), f (e₁.symm z) ∈ e₂.source) :
    EventuallyConst (fun z ↦ e₂ (f (e₁.symm z))) (𝓝 (e₁ x)) ↔ EventuallyConst f (𝓝 x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_tendsto (e₁.tendsto_symm hx)).comp e₂⟩
  refine ((h.comp_tendsto (e₁.continuousAt hx)).comp e₂.symm).congr ?_
  filter_upwards [e₁.open_source.mem_nhds hx,
    (e₁.continuousAt hx).tendsto.eventually hZ2] with y hy hy'
  rw [e₁.left_inv hy] at hy'
  simp only [Function.comp_apply, e₁.left_inv hy, e₂.left_inv hy']

end EventuallyConst

section ExtendOffCompact

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Extends the coordinate pullback `x ↦ g (e x)` from `e.source` to the whole space `X` by
assigning the constant value `c` outside `e.source`, using classical decidability internally so no
`[Decidable (x ∈ e.source)]` binder is leaked into signatures. -/
noncomputable def extendOffCompact (e : _root_.OpenPartialHomeomorph X Y) (g : Y → Z) (c : Z)
    (x : X) : Z :=
  @ite Z (x ∈ e.source) (Classical.propDecidable _) (g (e x)) c

/-- Explicit piecewise formula for `PaperLib.OpenPartialHomeomorph.extendOffCompact`. -/
theorem extendOffCompact_def (e : _root_.OpenPartialHomeomorph X Y) (g : Y → Z) (c : Z)
    (x : X) :
    extendOffCompact e g c x =
      @ite Z (x ∈ e.source) (Classical.propDecidable _) (g (e x)) c := by
  rfl

/-- Evaluating `PaperLib.OpenPartialHomeomorph.extendOffCompact` at a point `x ∈ e.source` yields
`g (e x)`. -/
@[simp, grind =]
theorem extendOffCompact_apply_of_mem (e : _root_.OpenPartialHomeomorph X Y) (g : Y → Z) (c : Z)
    {x : X} (hx : x ∈ e.source) :
    extendOffCompact e g c x = g (e x) := by
  classical
  simp only [extendOffCompact_def, hx, ↓reduceIte]

/-- Evaluating `PaperLib.OpenPartialHomeomorph.extendOffCompact` at a point `x ∉ e.source` yields
the fallback constant `c`. -/
@[simp, grind =]
theorem extendOffCompact_apply_of_notMem (e : _root_.OpenPartialHomeomorph X Y) (g : Y → Z)
    (c : Z) {x : X} (hx : x ∉ e.source) :
    extendOffCompact e g c x = c := by
  classical
  simp only [extendOffCompact_def, hx, ↓reduceIte]

/-- If `g` equals `c` outside `K`, then `extendOffCompact e g c` equals `c` at every point outside
`e.symm '' K` (whether inside or outside `e.source`). -/
theorem extendOffCompact_eq_of_notMem_symm_image (e : _root_.OpenPartialHomeomorph X Y)
    {g : Y → Z} {K : Set Y} {c : Z} (hgK : ∀ z ∉ K, g z = c) {x : X}
    (hx : x ∉ e.symm '' K) :
    extendOffCompact e g c x = c := by
  by_cases hxs : x ∈ e.source
  · rw [extendOffCompact_apply_of_mem e g c hxs]
    exact hgK (e x) fun heK ↦ hx ⟨e x, heK, e.left_inv hxs⟩
  · exact extendOffCompact_apply_of_notMem e g c hxs

/-- If `X` is Hausdorff, `g : Y → Z` is continuous, `K ⊆ e.target` is compact, and `g z = c` for
all `z ∉ K`, then the extension `extendOffCompact e g c : X → Z` is continuous on all of `X`. -/
theorem continuous_extendOffCompact [T2Space X] [TopologicalSpace Z]
    (e : _root_.OpenPartialHomeomorph X Y) {g : Y → Z} (hg : Continuous g) {K : Set Y}
    (hK : IsCompact K) (hKt : K ⊆ e.target) {c : Z} (hgK : ∀ z ∉ K, g z = c) :
    Continuous (extendOffCompact e g c) := by
  classical
  rw [show extendOffCompact e g c = fun z ↦ if z ∈ e.source then g (e z) else c from
    funext (extendOffCompact_def e g c)]
  exact e.continuous_ite_source_of_eq_off_compact hg.continuousOn hK hKt fun z _ ↦ hgK z

end ExtendOffCompact

section Baire

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : _root_.OpenPartialHomeomorph X Y)

/-- For a subset `s ⊆ e.source`, the forward image `e '' s` is meagre in `Y` if and only if `s` is
meagre in `X`. -/
theorem isMeagre_image_iff {s : Set X} (hse : s ⊆ e.source) :
    IsMeagre (e '' s) ↔ IsMeagre s := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.isMeagre_image h hse⟩
  have hst : e '' s ⊆ e.target := (image_mono hse).trans e.image_source_subset
  rw [← e.symm_image_image_of_subset_source hse]
  exact e.symm.isMeagre_image h hst

/-- For a subset `t ⊆ e.target`, the inverse image `e.symm '' t` is meagre in `X` if and only if
`t` is meagre in `Y`. -/
theorem isMeagre_symm_image_iff {t : Set Y} (hte : t ⊆ e.target) :
    IsMeagre (e.symm '' t) ↔ IsMeagre t :=
  isMeagre_image_iff e.symm hte

end Baire

/-- One-dimensional sharpness witness for
`OpenPartialHomeomorph.exists_mem_nhds_isSimplyConnected_isPathConnected_sdiff_singleton`: no
neighbourhood `B` of `0` in `ℝ` has `B \ {0}` path-connected, because `B \ {0}` contains both
`-(δ / 2)` and `δ / 2` for a small radius `δ > 0` while omitting `0`. -/
theorem not_exists_mem_nhds_isPathConnected_sdiff_singleton_real :
    ¬ ∃ B ∈ 𝓝 (0 : ℝ), IsPathConnected (B \ {0}) := by
  rintro ⟨B, hB, hpc⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hB
  have hhalf : δ / 2 > 0 := half_pos hδ
  have hpos : δ / 2 ∈ B \ {0} := by
    refine ⟨hball ?_, ne_of_gt hhalf⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    linarith
  have hneg : -(δ / 2) ∈ B \ {0} := by
    refine ⟨hball ?_, ne_of_lt (neg_lt_zero.mpr hhalf)⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hhalf]
    linarith
  have h0 : (0 : ℝ) ∈ B \ {0} :=
    hpc.isConnected.isPreconnected.Icc_subset hneg hpos ⟨by linarith, by linarith⟩
  exact h0.2 rfl

end OpenPartialHomeomorph

namespace IsLocalHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local homeomorphism maps the punctured neighbourhood filter `𝓝[≠] x` at every point `x : X`
onto `𝓝[≠] (f x)`. -/
theorem map_nhdsNE_eq {f : X → Y} (hf : _root_.IsLocalHomeomorph f) (x : X) :
    map f (𝓝[≠] x) = 𝓝[≠] (f x) := by
  obtain ⟨e, hx, rfl⟩ := hf x
  exact PaperLib.OpenPartialHomeomorph.map_nhdsNE_eq e hx

/-- Under a local homeomorphism `f : X → Y`, a point `x : X` is non-isolated if and only if its
image `f x` is non-isolated in `Y`. -/
theorem nhdsNE_neBot_iff {f : X → Y} (hf : _root_.IsLocalHomeomorph f) {x : X} :
    (𝓝[≠] x).NeBot ↔ (𝓝[≠] (f x)).NeBot := by
  rw [← map_nhdsNE_eq hf x, map_neBot_iff]

/-- If `φ : X → Y` is a local homeomorphism into a Baire space `Y`, then `X` is a Baire space. -/
theorem baireSpace {φ : X → Y} (hφ : _root_.IsLocalHomeomorph φ) [BaireSpace Y] :
    BaireSpace X where
  baire_property f hof hdf := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨x, hxU⟩
    obtain ⟨e, hxe, rfl⟩ := hφ x
    have hWsub : U ∩ e.source ⊆ e.source := inter_subset_right
    have hmeagre : IsMeagre (⋃ n, (f n)ᶜ) :=
      isMeagre_iUnion fun n ↦
        (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hof n, hdf n⟩).2.isMeagre
    by_contra hdisj
    have hUsub : U ∩ e.source ⊆ ⋃ n, (f n)ᶜ := fun z hz ↦ by
      rw [← compl_iInter, mem_compl_iff]
      exact fun hzI ↦ hdisj ⟨z, hz.1, hzI⟩
    exact not_isMeagre_of_isOpen
      (e.isOpen_image_of_subset_source (hUo.inter e.open_source) hWsub)
      ⟨e x, mem_image_of_mem e ⟨hxU, hxe⟩⟩
      (e.isMeagre_image (hmeagre.mono hUsub) hWsub)

end IsLocalHomeomorph

namespace PartialHomeomorph

/-- For any partial homeomorphism `φ` and subset `S ⊆ φ.source`, the forward image `φ '' S` is
simply connected if and only if `S` is simply connected. -/
theorem isSimplyConnected_image_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : _root_.PartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source) :
    IsSimplyConnected (φ '' S) ↔ IsSimplyConnected S := by
  refine ⟨fun h ↦ ?_, φ.isSimplyConnected_image hS⟩
  have hSt : φ '' S ⊆ φ.target := (image_mono hS).trans φ.image_source_subset
  rw [← φ.symm_image_image_of_subset_source hS]
  exact φ.symm.isSimplyConnected_image hSt h

end PartialHomeomorph

end PaperLib
