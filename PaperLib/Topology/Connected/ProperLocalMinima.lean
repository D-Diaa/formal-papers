/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Local and Global Minima Loci of Proper Maps and Connectedness Criteria

This module develops global-minima and local-minima loci of functions on subsets of topological
spaces (`PaperLib.TopologicalSpace.globalMinimaOn`, `PaperLib.TopologicalSpace.localMinimaOn`),
proves attainment of global and local minima for proper lower-bounded maps on closed subsets
without separation or local-connectedness assumptions on the domain, establishes Hitchin's
topological connectedness criterion deducing preconnectedness and connectedness of a closed subset
from that of its local-minima locus, derives ambient-space, subspace, and nonnegative zero-locus
specializations, and constructs the quadratic model together with four real sharpness
counterexamples.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.globalMinimaOn`: the global-minima locus
  `{x ∈ s | IsMinOn f s x}` of `f : X → β` on `s ⊆ X`.
- `PaperLib.TopologicalSpace.localMinimaOn`: the local-minima locus
  `{x ∈ s | IsLocalMinOn f s x}` of `f : X → β` on `s ⊆ X`.
- `PaperLib.TopologicalSpace.twoRaySet`, `PaperLib.TopologicalSpace.expSqPiecewise`,
  `PaperLib.TopologicalSpace.openClosedRaySet`: real-line counterexample domains and piecewise
  non-proper test function.

## Main results

- `PaperLib.TopologicalSpace.mem_globalMinimaOn_iff`,
  `PaperLib.TopologicalSpace.mem_localMinimaOn_iff`,
  `PaperLib.TopologicalSpace.mem_localMinimaOn_iff_exists_mem_nhds`,
  `PaperLib.TopologicalSpace.globalMinimaOn_subset_localMinimaOn`,
  `PaperLib.TopologicalSpace.isClosed_globalMinimaOn`: basic membership, inclusion, and
  closedness properties of minima loci.
- `PaperLib.OrderIso.isMinOn_comp_iff`, `PaperLib.OrderIso.globalMinimaOn_comp`,
  `PaperLib.OrderIso.isLocalMinOn_comp_iff`, `PaperLib.OrderIso.localMinimaOn_comp`,
  `PaperLib.Equiv.isMinOn_comp_iff`, `PaperLib.Equiv.globalMinimaOn_comp_preimage`,
  `PaperLib.Equiv.image_globalMinimaOn_comp`, `PaperLib.Homeomorph.isMinOn_comp_iff`,
  `PaperLib.Homeomorph.globalMinimaOn_comp_preimage`,
  `PaperLib.Homeomorph.isLocalMinOn_comp_iff`, `PaperLib.Homeomorph.localMinimaOn_comp_preimage`,
  `PaperLib.Homeomorph.image_localMinimaOn_comp`,
  `PaperLib.TopologicalSpace.localMinimaOn_inter_isOpen`,
  `PaperLib.TopologicalSpace.localMinimaOn_eq_inter_of_isOpen`: invariance under order
  isomorphisms and homeomorphisms and open-set localization.
- `PaperLib.IsProperMap.nonempty_globalMinimaOn`, `PaperLib.IsProperMap.nonempty_localMinimaOn`,
  `PaperLib.IsProperMap.nonempty_localMinimaOn_inter_of_relClopen`: attainment of minima for
  proper lower-bounded maps on nonempty closed subsets and nonempty relatively clopen subsets.
- `PaperLib.IsPreconnected.of_localMinimaOn_isProperMap`,
  `PaperLib.IsConnected.of_localMinimaOn_isProperMap`,
  `PaperLib.PreconnectedSpace.of_isLocalMin_isProperMap`,
  `PaperLib.ConnectedSpace.of_isLocalMin_isProperMap`,
  `PaperLib.PreconnectedSpace.of_localMinimaOn_isProperMap`,
  `PaperLib.ConnectedSpace.of_localMinimaOn_isProperMap`,
  `PaperLib.IsPreconnected.of_zeroLocus_isProperMap`,
  `PaperLib.IsConnected.of_zeroLocus_isProperMap`,
  `PaperLib.PreconnectedSpace.of_zeroLocus_isProperMap`,
  `PaperLib.ConnectedSpace.of_zeroLocus_isProperMap`: Hitchin connectedness criteria and
  nonnegative zero-locus specializations.
- `PaperLib.TopologicalSpace.isProperMap_and_minimaOn_sq_real`,
  `PaperLib.TopologicalSpace.localMinimaOn_expSqPiecewise_twoRaySet`,
  `PaperLib.TopologicalSpace.localMinimaOn_id_twoRaySet`,
  `PaperLib.TopologicalSpace.localMinimaOn_sq_pair_neg_one_one`,
  `PaperLib.TopologicalSpace.localMinimaOn_sq_openClosedRaySet`:
  quadratic model and four sharpness counterexamples on `ℝ`.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966),
  Hermann / Addison-Wesley, Ch. I, §10 (Proper mappings), MR205210.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 3 (§3.7) & Ch. 6, ISBN 3-88538-006-4, MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), 2nd ed., Prentice Hall, Ch. 3 (Connectedness
  and Compactness), ISBN 0-13-181629-2.

## Tags

proper map, local minimum, global minimum, connectedness, extrema
-/

public section

namespace PaperLib

section GlobalMinimaPreorder

variable {X Y β γ : Type*} [Preorder β] [Preorder γ]

namespace TopologicalSpace

/-- For a map `f : X → β` into a preordered type and a subset `s ⊆ X`, the *global-minima locus*
of `f` on `s` is `{x ∈ s | ∀ y ∈ s, f x ≤ f y}`. -/
def globalMinimaOn (f : X → β) (s : Set X) : Set X :=
  {x : X | x ∈ s ∧ IsMinOn f s x}

/-- Membership in `globalMinimaOn f s` means belonging to `s` and minimizing `f` on `s`. -/
@[grind =]
lemma mem_globalMinimaOn_iff {f : X → β} {s : Set X} {x : X} :
    x ∈ globalMinimaOn f s ↔ x ∈ s ∧ IsMinOn f s x := by
  rfl

/-- Every point of `globalMinimaOn f s` belongs to `s`. -/
lemma globalMinimaOn_subset {f : X → β} {s : Set X} : globalMinimaOn f s ⊆ s :=
  fun _ hx ↦ hx.1

/-- The global-minima locus on the empty set is empty. -/
@[simp]
lemma globalMinimaOn_empty (f : X → β) : globalMinimaOn f (∅ : Set X) = ∅ := by
  ext x; simp [mem_globalMinimaOn_iff]

/-- The global-minima locus of `f` on `Set.univ` is `{x : X | ∀ y, f x ≤ f y}`. -/
@[simp]
lemma globalMinimaOn_univ (f : X → β) :
    globalMinimaOn f Set.univ = {x : X | ∀ y, f x ≤ f y} := by
  ext x; simp [mem_globalMinimaOn_iff, isMinOn_univ_iff]

/-- If `0 ≤ f x` on `s`, every zero of `f` in `s` belongs to `globalMinimaOn f s`. -/
lemma zeroLocus_subset_globalMinimaOn [Zero β] {f : X → β} {s : Set X}
    (h0 : ∀ x ∈ s, 0 ≤ f x) : {x : X | x ∈ s ∧ f x = 0} ⊆ globalMinimaOn f s :=
  fun _ ⟨hxs, hfx⟩ ↦ ⟨hxs, fun y hy ↦ hfx.le.trans (h0 y hy)⟩

end TopologicalSpace

/-- Postcomposition with an order isomorphism preserves `IsMinOn`. -/
@[scoped simp]
lemma OrderIso.isMinOn_comp_iff (e : β ≃o γ) {f : X → β} {s : Set X} {x : X} :
    IsMinOn (e ∘ f) s x ↔ IsMinOn f s x := by
  simp [isMinOn_iff]

/-- Postcomposition with an order isomorphism leaves `globalMinimaOn` unchanged. -/
@[simp]
lemma OrderIso.globalMinimaOn_comp (e : β ≃o γ) (f : X → β) (s : Set X) :
    TopologicalSpace.globalMinimaOn (e ∘ f) s = TopologicalSpace.globalMinimaOn f s := by
  ext x; simp [TopologicalSpace.mem_globalMinimaOn_iff]

/-- Precomposition with an equivalence `h : Y ≃ X` pulls `IsMinOn` back to `h ⁻¹' s`. -/
lemma Equiv.isMinOn_comp_iff (h : Y ≃ X) {f : X → β} {s : Set X} {y : Y} :
    IsMinOn (f ∘ h) (h ⁻¹' s) y ↔ IsMinOn f s (h y) := by
  simp only [isMinOn_iff, Set.mem_preimage, Function.comp_apply]
  exact ⟨fun hy x hx ↦ by simpa using hy (h.symm x) (by simpa using hx), fun hy z hz ↦ hy (h z) hz⟩

/-- Precomposition with `h : Y ≃ X` pulls `globalMinimaOn f s` back to
`h ⁻¹' globalMinimaOn f s`. -/
lemma Equiv.globalMinimaOn_comp_preimage (h : Y ≃ X) (f : X → β) (s : Set X) :
    TopologicalSpace.globalMinimaOn (f ∘ h) (h ⁻¹' s) =
      h ⁻¹' TopologicalSpace.globalMinimaOn f s := by
  ext y
  simp [TopologicalSpace.mem_globalMinimaOn_iff, Equiv.isMinOn_comp_iff h]

/-- Applying `h : Y ≃ X` maps `globalMinimaOn (f ∘ h) t` onto `globalMinimaOn f (h '' t)`. -/
lemma Equiv.image_globalMinimaOn_comp (h : Y ≃ X) (f : X → β) (t : Set Y) :
    h '' TopologicalSpace.globalMinimaOn (f ∘ h) t =
      TopologicalSpace.globalMinimaOn f (h '' t) := by
  conv_lhs => rw [← Set.preimage_image_eq t h.injective]
  rw [Equiv.globalMinimaOn_comp_preimage h, h.surjective.image_preimage]

end GlobalMinimaPreorder

section GlobalMinimaPartialOrder

variable {X β : Type*} [PartialOrder β]

/-- When `β` is partially ordered, any two global minimizers of `f` on `s` have equal values. -/
lemma TopologicalSpace.apply_eq_of_mem_globalMinimaOn {f : X → β} {s : Set X} {x y : X}
    (hx : x ∈ TopologicalSpace.globalMinimaOn f s)
    (hy : y ∈ TopologicalSpace.globalMinimaOn f s) : f x = f y :=
  le_antisymm (hx.2 hy.1) (hy.2 hx.1)

end GlobalMinimaPartialOrder

section LocalMinimaOn

open scoped Topology

variable {X Y β γ : Type*} [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y]
  [Preorder β] [Preorder γ]

namespace TopologicalSpace

/-- For a map `f : X → β` from a topological space into a preordered type and a subset `s ⊆ X`,
the *local-minima locus* of `f` on `s` is `{x ∈ s | IsLocalMinOn f s x}`. -/
def localMinimaOn (f : X → β) (s : Set X) : Set X :=
  {x : X | x ∈ s ∧ IsLocalMinOn f s x}

/-- Membership in `localMinimaOn f s` means belonging to `s` and satisfying `IsLocalMinOn f s x`.
-/
@[grind =]
lemma mem_localMinimaOn_iff {f : X → β} {s : Set X} {x : X} :
    x ∈ localMinimaOn f s ↔ x ∈ s ∧ IsLocalMinOn f s x := by
  rfl

/-- Explicit neighborhood-filter characterization of `localMinimaOn f s`. -/
lemma mem_localMinimaOn_iff_exists_mem_nhds {f : X → β} {s : Set X} {x : X} :
    x ∈ localMinimaOn f s ↔ x ∈ s ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ s ∩ U, f x ≤ f y := by
  refine and_congr_right' ?_
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  exact ⟨fun h ↦ ⟨_, h, fun y hy ↦ hy.2 hy.1⟩,
    fun ⟨U, hU, hle⟩ ↦ Filter.mem_of_superset hU fun y hyU hys ↦ hle y ⟨hys, hyU⟩⟩

/-- Every point of `localMinimaOn f s` belongs to `s`. -/
lemma localMinimaOn_subset {f : X → β} {s : Set X} : localMinimaOn f s ⊆ s :=
  fun _ hx ↦ hx.1

/-- The local-minima locus on the empty set is empty. -/
@[simp]
lemma localMinimaOn_empty (f : X → β) : localMinimaOn f (∅ : Set X) = ∅ := by
  ext x; simp [mem_localMinimaOn_iff]

/-- Every global minimum of `f` on `s` belongs to `localMinimaOn f s`. -/
lemma globalMinimaOn_subset_localMinimaOn {f : X → β} {s : Set X} :
    globalMinimaOn f s ⊆ localMinimaOn f s :=
  fun _ hx ↦ ⟨hx.1, hx.2.isLocalMinOn⟩

/-- The local-minima locus of `f` on `Set.univ` coincides with `{x : X | IsLocalMin f x}`. -/
@[simp]
lemma localMinimaOn_univ (f : X → β) :
    localMinimaOn f Set.univ = {x : X | IsLocalMin f x} := by
  ext x; simp [mem_localMinimaOn_iff, isLocalMinOn_univ_iff]

/-- A point `x` of the subspace `s` is an ambient local minimum of `z ↦ f z` on `s` if and only if
`IsLocalMinOn f s x` holds. -/
lemma isLocalMin_comp_subtypeVal_iff {f : X → β} {s : Set X} {x : s} :
    IsLocalMin (fun z : s ↦ f z) x ↔ IsLocalMinOn f s x := by
  have hmap : Filter.map Subtype.val (𝓝 x) = 𝓝[s] (x : X) := by
    rw [Topology.IsEmbedding.subtypeVal.map_nhds_eq, Subtype.range_coe]
  rw [IsLocalMinOn, IsMinFilter, ← hmap, Filter.eventually_map]
  rfl

/-- The image under `Subtype.val` of the ambient local minima of `z ↦ f z` on `s` equals
`localMinimaOn f s`. -/
lemma image_val_isLocalMin_comp_subtypeVal (f : X → β) (s : Set X) :
    Subtype.val '' {x : s | IsLocalMin (fun z : s ↦ f z) x} = localMinimaOn f s := by
  ext x; simp [mem_localMinimaOn_iff, isLocalMin_comp_subtypeVal_iff, and_comm]

/-- At any point `x` of an open set `U ⊆ X`, `IsLocalMinOn f (s ∩ U) x ↔ IsLocalMinOn f s x`. -/
lemma isLocalMinOn_inter_isOpen_iff {f : X → β} {s U : Set X} {x : X}
    (hU : IsOpen U) (hxU : x ∈ U) : IsLocalMinOn f (s ∩ U) x ↔ IsLocalMinOn f s x := by
  have hnhds : 𝓝[s ∩ U] x = 𝓝[s] x := by
    rw [Set.inter_comm]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU.mem_nhds hxU))
  simp [IsLocalMinOn, hnhds]

/-- Intersecting `s` with an open set `U ⊆ X` intersects `localMinimaOn f s` with `U`. -/
lemma localMinimaOn_inter_isOpen {f : X → β} {s U : Set X} (hU : IsOpen U) :
    localMinimaOn f (s ∩ U) = localMinimaOn f s ∩ U := by
  ext x
  exact ⟨fun ⟨⟨hxs, hxU⟩, hmin⟩ ↦ ⟨⟨hxs, (isLocalMinOn_inter_isOpen_iff hU hxU).mp hmin⟩, hxU⟩,
    fun ⟨⟨hxs, hmin⟩, hxU⟩ ↦ ⟨⟨hxs, hxU⟩, (isLocalMinOn_inter_isOpen_iff hU hxU).mpr hmin⟩⟩

/-- If `u ⊆ s` is relatively open in `s`, then `localMinimaOn f u = localMinimaOn f s ∩ u`. -/
theorem localMinimaOn_eq_inter_of_isOpen {f : X → β} {s u : Set X}
    (hu : ∃ U, IsOpen U ∧ s ∩ U = u) : localMinimaOn f u = localMinimaOn f s ∩ u := by
  rcases hu with ⟨U, hU, rfl⟩
  rw [localMinimaOn_inter_isOpen hU]
  ext x
  exact ⟨fun hx ↦ ⟨hx.1, hx.1.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩

/-- If `u ⊆ s` is relatively open in `s`, then `globalMinimaOn f u ⊆ localMinimaOn f s ∩ u`. -/
theorem globalMinimaOn_subset_localMinimaOn_inter {f : X → β} {s u : Set X}
    (hu : ∃ U, IsOpen U ∧ s ∩ U = u) : globalMinimaOn f u ⊆ localMinimaOn f s ∩ u := by
  rw [← localMinimaOn_eq_inter_of_isOpen hu]
  exact globalMinimaOn_subset_localMinimaOn

end TopologicalSpace

/-- Postcomposition with an order isomorphism preserves `IsLocalMinOn`. -/
@[scoped simp]
lemma OrderIso.isLocalMinOn_comp_iff (e : β ≃o γ) {f : X → β} {s : Set X} {x : X} :
    IsLocalMinOn (e ∘ f) s x ↔ IsLocalMinOn f s x :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_mono e.symm.monotone,
    fun h ↦ h.comp_mono e.monotone⟩

/-- Postcomposition with an order isomorphism leaves `localMinimaOn` unchanged. -/
@[simp]
lemma OrderIso.localMinimaOn_comp (e : β ≃o γ) (f : X → β) (s : Set X) :
    TopologicalSpace.localMinimaOn (e ∘ f) s = TopologicalSpace.localMinimaOn f s := by
  ext x; simp [TopologicalSpace.mem_localMinimaOn_iff]

/-- Precomposition with `h : Y ≃ₜ X` pulls `IsMinOn` back to `h ⁻¹' s`. -/
lemma Homeomorph.isMinOn_comp_iff (h : Y ≃ₜ X) {f : X → β} {s : Set X} {y : Y} :
    IsMinOn (f ∘ h) (h ⁻¹' s) y ↔ IsMinOn f s (h y) :=
  Equiv.isMinOn_comp_iff h.toEquiv

/-- Precomposition with `h : Y ≃ₜ X` pulls `globalMinimaOn f s` back to
`h ⁻¹' globalMinimaOn f s`. -/
lemma Homeomorph.globalMinimaOn_comp_preimage (h : Y ≃ₜ X) (f : X → β) (s : Set X) :
    TopologicalSpace.globalMinimaOn (f ∘ h) (h ⁻¹' s) =
      h ⁻¹' TopologicalSpace.globalMinimaOn f s :=
  Equiv.globalMinimaOn_comp_preimage h.toEquiv f s

/-- Applying `h : Y ≃ₜ X` maps `globalMinimaOn (f ∘ h) t` onto `globalMinimaOn f (h '' t)`. -/
lemma Homeomorph.image_globalMinimaOn_comp (h : Y ≃ₜ X) (f : X → β) (t : Set Y) :
    h '' TopologicalSpace.globalMinimaOn (f ∘ h) t =
      TopologicalSpace.globalMinimaOn f (h '' t) :=
  Equiv.image_globalMinimaOn_comp h.toEquiv f t

/-- Precomposition with `h : Y ≃ₜ X` pulls `IsLocalMinOn` back to `h ⁻¹' s`. -/
lemma Homeomorph.isLocalMinOn_comp_iff (h : Y ≃ₜ X) {f : X → β} {s : Set X} {y : Y} :
    IsLocalMinOn (f ∘ h) (h ⁻¹' s) y ↔ IsLocalMinOn f s (h y) := by
  have hmap : Filter.map h (𝓝[h ⁻¹' s] y) = 𝓝[s] (h y) := by
    rw [h.isEmbedding.map_nhdsWithin_eq, h.surjective.image_preimage]
  rw [IsLocalMinOn, IsLocalMinOn, IsMinFilter, IsMinFilter, ← hmap, Filter.eventually_map]
  rfl

/-- Precomposition with `h : Y ≃ₜ X` pulls `localMinimaOn f s` back to `h ⁻¹' localMinimaOn f s`.
-/
lemma Homeomorph.localMinimaOn_comp_preimage (h : Y ≃ₜ X) (f : X → β) (s : Set X) :
    TopologicalSpace.localMinimaOn (f ∘ h) (h ⁻¹' s) =
      h ⁻¹' TopologicalSpace.localMinimaOn f s := by
  ext y
  simp [TopologicalSpace.mem_localMinimaOn_iff, Homeomorph.isLocalMinOn_comp_iff h]

/-- Applying `h : Y ≃ₜ X` maps `localMinimaOn (f ∘ h) t` onto `localMinimaOn f (h '' t)`. -/
lemma Homeomorph.image_localMinimaOn_comp (h : Y ≃ₜ X) (f : X → β) (t : Set Y) :
    h '' TopologicalSpace.localMinimaOn (f ∘ h) t =
      TopologicalSpace.localMinimaOn f (h '' t) := by
  conv_lhs => rw [← Set.preimage_image_eq t h.injective]
  rw [Homeomorph.localMinimaOn_comp_preimage h, h.surjective.image_preimage]

end LocalMinimaOn

section ClosedGlobalMinimaOn

variable {X β : Type*} [_root_.TopologicalSpace X] [Preorder β] [_root_.TopologicalSpace β]
  [ClosedIicTopology β]

/-- On a closed subset `s ⊆ X`, `globalMinimaOn f s` is closed whenever `f` is continuous on `s`
and initial intervals in `β` are closed. -/
theorem TopologicalSpace.isClosed_globalMinimaOn {f : X → β} {s : Set X}
    (hs : IsClosed s) (hf : ContinuousOn f s) :
    IsClosed (TopologicalSpace.globalMinimaOn f s) := by
  have heq :
      TopologicalSpace.globalMinimaOn f s = s ∩ ⋂ y ∈ s, (s ∩ f ⁻¹' Set.Iic (f y)) := by
    ext x
    simp only [TopologicalSpace.mem_globalMinimaOn_iff, isMinOn_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun hx ↦ ⟨hx.1, fun y _ ↦ ⟨hx.1, hx.2 y ‹_›⟩⟩,
      fun ⟨hxs, hx⟩ ↦ ⟨hxs, fun y hy ↦ (hx y hy).2⟩⟩
  rw [heq]
  exact hs.inter (isClosed_biInter fun y _ ↦ hf.preimage_isClosed_of_isClosed hs isClosed_Iic)

end ClosedGlobalMinimaOn

section ProperAttainment

variable {X β : Type*} [_root_.TopologicalSpace X] [LinearOrder β] [_root_.TopologicalSpace β]
  [ClosedIicTopology β] [CompactIccSpace β]

/-- A proper map `f : X → β` into a linearly ordered space with closed initial intervals and
compact closed intervals attains a global minimum on every nonempty closed subset `s ⊆ X` on which
`f` is bounded below, without separation or local-connectedness assumptions on `X`. -/
theorem IsProperMap.nonempty_globalMinimaOn {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty) (hbdd : BddBelow (f '' s)) :
    (TopologicalSpace.globalMinimaOn f s).Nonempty := by
  -- Step 1: Restrict `s` to the compact sublevel `K = s ∩ f ⁻¹' [c, f x₀]`.
  rcases hne with ⟨x₀, hx₀⟩
  rcases hbdd with ⟨c, hc⟩
  have hcx₀ : c ≤ f x₀ := hc ⟨x₀, hx₀, rfl⟩
  let K : Set X := s ∩ f ⁻¹' Set.Icc c (f x₀)
  have hK_comp : IsCompact K := (hf.isCompact_preimage isCompact_Icc).inter_left hs
  have hx₀K : x₀ ∈ K := ⟨hx₀, hcx₀, le_rfl⟩
  -- Step 2: Minimize `f` on `K` and extend to all of `s` by totality of `≤`.
  rcases hK_comp.exists_isMinOn ⟨x₀, hx₀K⟩ hf.continuous.continuousOn with ⟨x, hxK, hxmin⟩
  refine ⟨x, hxK.1, fun y hy ↦ ?_⟩
  rcases le_total (f y) (f x₀) with hyx₀ | hx₀y
  · exact hxmin ⟨hy, hc ⟨y, hy, rfl⟩, hyx₀⟩
  · exact (hxmin hx₀K).trans hx₀y

/-- A proper map `f : X → β` attains a local minimum on every nonempty closed subset `s ⊆ X` on
which `f` is bounded below. -/
theorem IsProperMap.nonempty_localMinimaOn {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty) (hbdd : BddBelow (f '' s)) :
    (TopologicalSpace.localMinimaOn f s).Nonempty :=
  (IsProperMap.nonempty_globalMinimaOn hf hs hne hbdd).mono
    TopologicalSpace.globalMinimaOn_subset_localMinimaOn

/-- Pointwise lower-bound specialization of `PaperLib.IsProperMap.nonempty_globalMinimaOn`. -/
theorem IsProperMap.nonempty_globalMinimaOn_of_forall_le {f : X → β} {s : Set X} {c : β}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty) (hc : ∀ x ∈ s, c ≤ f x) :
    (TopologicalSpace.globalMinimaOn f s).Nonempty :=
  IsProperMap.nonempty_globalMinimaOn hf hs hne ⟨c, by rintro _ ⟨x, hx, rfl⟩; exact hc x hx⟩

/-- Pointwise lower-bound specialization of `PaperLib.IsProperMap.nonempty_localMinimaOn`. -/
theorem IsProperMap.nonempty_localMinimaOn_of_forall_le {f : X → β} {s : Set X} {c : β}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty) (hc : ∀ x ∈ s, c ≤ f x) :
    (TopologicalSpace.localMinimaOn f s).Nonempty :=
  (IsProperMap.nonempty_globalMinimaOn_of_forall_le hf hs hne hc).mono
    TopologicalSpace.globalMinimaOn_subset_localMinimaOn

/-- Nonnegative specialization of `PaperLib.IsProperMap.nonempty_globalMinimaOn`. -/
theorem IsProperMap.nonempty_globalMinimaOn_of_nonneg [Zero β] {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ f x) :
    (TopologicalSpace.globalMinimaOn f s).Nonempty :=
  IsProperMap.nonempty_globalMinimaOn_of_forall_le hf hs hne h0

/-- Nonnegative specialization of `PaperLib.IsProperMap.nonempty_localMinimaOn`. -/
theorem IsProperMap.nonempty_localMinimaOn_of_nonneg [Zero β] {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ f x) :
    (TopologicalSpace.localMinimaOn f s).Nonempty :=
  IsProperMap.nonempty_localMinimaOn_of_forall_le hf hs hne h0

/-- If `f : X → β` is proper and bounded below on `s`, then every nonempty closed subset `u ⊆ X`
that is relatively open in `s` meets `localMinimaOn f s`. -/
theorem IsProperMap.nonempty_localMinimaOn_inter_of_relClopen {f : X → β} {s u : Set X}
    (hf : _root_.IsProperMap f) (hbdd : BddBelow (f '' s))
    (hu_ne : u.Nonempty) (hu_closed : IsClosed u) (hu_open : ∃ U, IsOpen U ∧ s ∩ U = u) :
    (TopologicalSpace.localMinimaOn f s ∩ u).Nonempty := by
  have hus : u ⊆ s := by rcases hu_open with ⟨U, _, rfl⟩; exact Set.inter_subset_left
  rw [← TopologicalSpace.localMinimaOn_eq_inter_of_isOpen hu_open]
  exact IsProperMap.nonempty_localMinimaOn hf hu_closed hu_ne (hbdd.mono (Set.image_mono hus))

end ProperAttainment

section ZeroLocusCharacterization

variable {X β : Type*} [_root_.TopologicalSpace X] [Preorder β] [Zero β]

namespace TopologicalSpace

/-- If `0 ≤ f` on `s` and `f` vanishes on `localMinimaOn f s`, then
`globalMinimaOn f s = {x ∈ s | f x = 0}`. -/
theorem globalMinimaOn_eq_zeroLocus {f : X → β} {s : Set X}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin0 : ∀ x ∈ localMinimaOn f s, f x = 0) :
    globalMinimaOn f s = {x : X | x ∈ s ∧ f x = 0} :=
  Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, hmin0 x (globalMinimaOn_subset_localMinimaOn hx)⟩)
    (zeroLocus_subset_globalMinimaOn h0)

/-- If `0 ≤ f` on `s` and `f` vanishes on `localMinimaOn f s`, then
`localMinimaOn f s = {x ∈ s | f x = 0}`. -/
theorem localMinimaOn_eq_zeroLocus {f : X → β} {s : Set X}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin0 : ∀ x ∈ localMinimaOn f s, f x = 0) :
    localMinimaOn f s = {x : X | x ∈ s ∧ f x = 0} :=
  Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, hmin0 x hx⟩)
    ((zeroLocus_subset_globalMinimaOn h0).trans globalMinimaOn_subset_localMinimaOn)

/-- If `0 ≤ f` on `s` and `f` vanishes on `localMinimaOn f s`, then
`localMinimaOn f s = globalMinimaOn f s`. -/
theorem localMinimaOn_eq_globalMinimaOn_of_eq_zero {f : X → β} {s : Set X}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin0 : ∀ x ∈ localMinimaOn f s, f x = 0) :
    localMinimaOn f s = globalMinimaOn f s := by
  rw [localMinimaOn_eq_zeroLocus h0 hmin0, globalMinimaOn_eq_zeroLocus h0 hmin0]

/-- If `0 ≤ f` everywhere and `f` vanishes at every ambient local minimum, then
`{x : X | IsLocalMin f x} = {x : X | f x = 0}`. -/
theorem setOf_isLocalMin_eq_zeroLocus {f : X → β}
    (h0 : ∀ x, 0 ≤ f x) (hmin0 : ∀ x, IsLocalMin f x → f x = 0) :
    {x : X | IsLocalMin f x} = {x : X | f x = 0} := by
  simpa using localMinimaOn_eq_zeroLocus (s := Set.univ)
    (fun x _ ↦ h0 x) (fun x hx ↦ hmin0 x (by simpa using hx))

end TopologicalSpace

end ZeroLocusCharacterization

section HitchinConnectedness

variable {X β : Type*} [_root_.TopologicalSpace X] [LinearOrder β] [_root_.TopologicalSpace β]
  [ClosedIicTopology β] [CompactIccSpace β]

private lemma relClosed_inter_of_subset_union_disjoint {s U V : Set X}
    (hs : IsClosed s) (hV : IsOpen V) (hcov : s ⊆ U ∪ V) (hdisj : ¬ (s ∩ (U ∩ V)).Nonempty) :
    IsClosed (s ∩ U) := by
  have heq : s ∩ U = s ∩ Vᶜ := by
    ext x
    exact ⟨fun ⟨hxs, hxU⟩ ↦ ⟨hxs, fun hxV ↦ hdisj ⟨x, hxs, hxU, hxV⟩⟩,
      fun ⟨hxs, hxV⟩ ↦ ⟨hxs, (hcov hxs).resolve_right hxV⟩⟩
  exact heq ▸ hs.inter hV.isClosed_compl

/-- Hitchin's preconnectedness criterion: for proper `f : X → β` bounded below on a closed subset
`s ⊆ X`, preconnectedness of `localMinimaOn f s` implies preconnectedness of `s`. -/
theorem IsPreconnected.of_localMinimaOn_isProperMap {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hbdd : BddBelow (f '' s))
    (hmin : IsPreconnected (TopologicalSpace.localMinimaOn f s)) : IsPreconnected s := by
  intro U V hU hV hcov hsU hsV
  by_contra hdisj
  have hdisj' : ¬ (s ∩ (V ∩ U)).Nonempty := by rwa [Set.inter_comm V U]
  -- Step 1: Exhibit local minima in both clopen pieces `s ∩ U` and `s ∩ V`.
  rcases IsProperMap.nonempty_localMinimaOn_inter_of_relClopen hf hbdd hsU
    (relClosed_inter_of_subset_union_disjoint hs hV hcov hdisj) ⟨U, hU, rfl⟩ with ⟨x, hx₁, _, hxU⟩
  rcases IsProperMap.nonempty_localMinimaOn_inter_of_relClopen hf hbdd hsV
    (relClosed_inter_of_subset_union_disjoint hs hU (Set.union_comm U V ▸ hcov) hdisj')
    ⟨V, hV, rfl⟩ with ⟨y, hy₁, _, hyV⟩
  -- Step 2: Preconnectedness of `localMinimaOn f s` forces `U` and `V` to meet inside `s`.
  rcases hmin U V hU hV (TopologicalSpace.localMinimaOn_subset.trans hcov) ⟨x, hx₁, hxU⟩
    ⟨y, hy₁, hyV⟩ with ⟨z, hz, hzUV⟩
  exact hdisj ⟨z, hz.1, hzUV⟩

/-- Hitchin's connectedness criterion: for proper `f : X → β` bounded below on a closed subset
`s ⊆ X`, connectedness of `localMinimaOn f s` implies connectedness of `s`. -/
theorem IsConnected.of_localMinimaOn_isProperMap {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hbdd : BddBelow (f '' s))
    (hmin : IsConnected (TopologicalSpace.localMinimaOn f s)) : IsConnected s :=
  ⟨hmin.nonempty.mono TopologicalSpace.localMinimaOn_subset,
    IsPreconnected.of_localMinimaOn_isProperMap hf hs hbdd hmin.isPreconnected⟩

/-- Ambient preconnectedness criterion from `{x : X | IsLocalMin f x}` for a proper lower-bounded
map `f : X → β`. -/
theorem PreconnectedSpace.of_isLocalMin_isProperMap {f : X → β}
    (hf : _root_.IsProperMap f) (hbdd : BddBelow (Set.range f))
    (hmin : IsPreconnected {x : X | IsLocalMin f x}) : _root_.PreconnectedSpace X := by
  rw [preconnectedSpace_iff_univ]
  exact IsPreconnected.of_localMinimaOn_isProperMap hf isClosed_univ
    (Set.image_univ.symm ▸ hbdd) ((TopologicalSpace.localMinimaOn_univ f).symm ▸ hmin)

/-- Ambient connectedness criterion from `{x : X | IsLocalMin f x}` for a proper lower-bounded map
`f : X → β`. -/
theorem ConnectedSpace.of_isLocalMin_isProperMap {f : X → β}
    (hf : _root_.IsProperMap f) (hbdd : BddBelow (Set.range f))
    (hmin : IsConnected {x : X | IsLocalMin f x}) : _root_.ConnectedSpace X := by
  rw [connectedSpace_iff_univ]
  exact IsConnected.of_localMinimaOn_isProperMap hf isClosed_univ
    (Set.image_univ.symm ▸ hbdd) ((TopologicalSpace.localMinimaOn_univ f).symm ▸ hmin)

/-- Subspace preconnectedness criterion from `localMinimaOn f s` for proper lower-bounded `f`. -/
theorem PreconnectedSpace.of_localMinimaOn_isProperMap {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hbdd : BddBelow (f '' s))
    (hmin : _root_.PreconnectedSpace (TopologicalSpace.localMinimaOn f s)) :
    _root_.PreconnectedSpace s :=
  Subtype.preconnectedSpace (IsPreconnected.of_localMinimaOn_isProperMap hf hs hbdd
    (isPreconnected_iff_preconnectedSpace.mpr hmin))

/-- Subspace connectedness criterion from `localMinimaOn f s` for proper lower-bounded `f`. -/
theorem ConnectedSpace.of_localMinimaOn_isProperMap {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s) (hbdd : BddBelow (f '' s))
    (hmin : _root_.ConnectedSpace (TopologicalSpace.localMinimaOn f s)) :
    _root_.ConnectedSpace s :=
  Subtype.connectedSpace (IsConnected.of_localMinimaOn_isProperMap hf hs hbdd
    (isConnected_iff_connectedSpace.mpr hmin))

/-- Nonemptiness of `{x ∈ s | f x = 0}` for a proper nonnegative map on a nonempty closed `s`
vanishing on `localMinimaOn f s`. -/
theorem IsProperMap.nonempty_zeroLocus_of_localMinimaOn_eq_zero [Zero β] {f : X → β}
    {s : Set X} (hf : _root_.IsProperMap f) (hs : IsClosed s) (hne : s.Nonempty)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin0 : ∀ x ∈ TopologicalSpace.localMinimaOn f s, f x = 0) :
    {x : X | x ∈ s ∧ f x = 0}.Nonempty := by
  rw [← TopologicalSpace.localMinimaOn_eq_zeroLocus h0 hmin0]
  exact IsProperMap.nonempty_localMinimaOn_of_nonneg hf hs hne h0

/-- Preconnectedness of a closed `s` from preconnectedness of `{x ∈ s | f x = 0}` for proper
nonnegative `f` vanishing on `localMinimaOn f s`. -/
theorem IsPreconnected.of_zeroLocus_isProperMap [Zero β] {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin0 : ∀ x ∈ TopologicalSpace.localMinimaOn f s, f x = 0)
    (hzero : IsPreconnected {x : X | x ∈ s ∧ f x = 0}) : IsPreconnected s := by
  refine IsPreconnected.of_localMinimaOn_isProperMap hf hs
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx⟩ ?_
  rwa [TopologicalSpace.localMinimaOn_eq_zeroLocus h0 hmin0]

/-- Connectedness of a closed `s` from connectedness of `{x ∈ s | f x = 0}` for proper nonnegative
`f` vanishing on `localMinimaOn f s`. -/
theorem IsConnected.of_zeroLocus_isProperMap [Zero β] {f : X → β} {s : Set X}
    (hf : _root_.IsProperMap f) (hs : IsClosed s)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin0 : ∀ x ∈ TopologicalSpace.localMinimaOn f s, f x = 0)
    (hzero : IsConnected {x : X | x ∈ s ∧ f x = 0}) : IsConnected s := by
  refine IsConnected.of_localMinimaOn_isProperMap hf hs
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx⟩ ?_
  rwa [TopologicalSpace.localMinimaOn_eq_zeroLocus h0 hmin0]

/-- Ambient `PreconnectedSpace` criterion from `{x : X | f x = 0}` for proper nonnegative `f`
vanishing at every local minimum. -/
theorem PreconnectedSpace.of_zeroLocus_isProperMap [Zero β] {f : X → β}
    (hf : _root_.IsProperMap f) (h0 : ∀ x, 0 ≤ f x) (hmin0 : ∀ x, IsLocalMin f x → f x = 0)
    (hzero : IsPreconnected {x : X | f x = 0}) : _root_.PreconnectedSpace X := by
  refine PreconnectedSpace.of_isLocalMin_isProperMap hf ⟨0, by rintro _ ⟨x, rfl⟩; exact h0 x⟩ ?_
  rwa [TopologicalSpace.setOf_isLocalMin_eq_zeroLocus h0 hmin0]

/-- Ambient `ConnectedSpace` criterion from `{x : X | f x = 0}` for proper nonnegative `f`
vanishing at every local minimum. -/
theorem ConnectedSpace.of_zeroLocus_isProperMap [Zero β] {f : X → β}
    (hf : _root_.IsProperMap f) (h0 : ∀ x, 0 ≤ f x) (hmin0 : ∀ x, IsLocalMin f x → f x = 0)
    (hzero : IsConnected {x : X | f x = 0}) : _root_.ConnectedSpace X := by
  refine ConnectedSpace.of_isLocalMin_isProperMap hf ⟨0, by rintro _ ⟨x, rfl⟩; exact h0 x⟩ ?_
  rwa [TopologicalSpace.setOf_isLocalMin_eq_zeroLocus h0 hmin0]

end HitchinConnectedness

section RealSharpness

open scoped Topology

namespace TopologicalSpace

private lemma isProperMap_sq_real_aux : _root_.IsProperMap (fun x : ℝ ↦ x ^ 2) := by
  simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using TauCeti.isProperMap_norm_sq_sub (0 : ℝ)

private lemma not_isLocalMinOn_of_forall_pos_exists_lt {X β : Type*} [PseudoMetricSpace X]
    [LinearOrder β] {f : X → β} {s : Set X} {x : X}
    (h : ∀ ε > 0, ∃ y ∈ s, dist y x < ε ∧ f y < f x) : ¬ IsLocalMinOn f s x := by
  intro hmin
  rcases Metric.mem_nhdsWithin_iff.mp hmin with ⟨ε, hε, hball⟩
  rcases h ε hε with ⟨y, hys, hyε, hlt⟩
  exact not_le_of_gt hlt (hball ⟨hyε, hys⟩)

private lemma exists_pos_lt_and_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ δ ≤ η :=
  ⟨min (ε / 2) η, lt_min (half_pos hε) hη,
    (min_le_left _ _).trans_lt (half_lt_self hε), min_le_right _ _⟩

private lemma not_isLocalMinOn_of_sub_mem {f : ℝ → ℝ} {s : Set ℝ} {x η : ℝ} (hη : 0 < η)
    (hmem : ∀ δ, 0 < δ → δ ≤ η → x - δ ∈ s) (hlt : ∀ δ, 0 < δ → δ ≤ η → f (x - δ) < f x) :
    ¬ IsLocalMinOn f s x :=
  not_isLocalMinOn_of_forall_pos_exists_lt fun _ hε ↦ by
    rcases exists_pos_lt_and_le hε hη with ⟨δ, hδ, hδε, hδη⟩
    refine ⟨x - δ, hmem δ hδ hδη, ?_, hlt δ hδ hδη⟩
    rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]

private lemma not_isLocalMinOn_of_add_mem {f : ℝ → ℝ} {s : Set ℝ} {x η : ℝ} (hη : 0 < η)
    (hmem : ∀ δ, 0 < δ → δ ≤ η → x + δ ∈ s) (hlt : ∀ δ, 0 < δ → δ ≤ η → f (x + δ) < f x) :
    ¬ IsLocalMinOn f s x :=
  not_isLocalMinOn_of_forall_pos_exists_lt fun _ hε ↦ by
    rcases exists_pos_lt_and_le hε hη with ⟨δ, hδ, hδε, hδη⟩
    refine ⟨x + δ, hmem δ hδ hδη, ?_, hlt δ hδ hδη⟩
    rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]

private lemma localMinimaOn_eq_singleton_of_not_isLocalMinOn {f : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (ha : a ∈ localMinimaOn f s) (hnot : ∀ x ∈ s, x ≠ a → ¬ IsLocalMinOn f s x) :
    localMinimaOn f s = {a} := by
  ext x
  simp only [mem_localMinimaOn_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxs, hmin⟩ ↦ by_contra fun hne ↦ hnot x hxs hne hmin, fun h ↦ h ▸ ha⟩

private lemma not_isPreconnected_of_subset_Iio_union_Ioi {s : Set ℝ} {c a b : ℝ}
    (has : a ∈ s) (hbs : b ∈ s) (hac : a < c) (hcb : c < b)
    (hsub : ∀ x ∈ s, x < c ∨ c < x) : ¬ IsPreconnected s := by
  intro hconn
  rcases hconn (Set.Iio c) (Set.Ioi c) isOpen_Iio isOpen_Ioi hsub
    ⟨a, has, hac⟩ ⟨b, hbs, hcb⟩ with ⟨x, _, hxlt, hxgt⟩
  exact lt_asymm hxlt hxgt

/-- The set of ambient local minima of `y ↦ y ^ 2` on `ℝ` is `{0}`. -/
theorem setOf_isLocalMin_sq_real : {x : ℝ | IsLocalMin (fun y : ℝ ↦ y ^ 2) x} = {0} := by
  rw [← localMinimaOn_univ]
  refine localMinimaOn_eq_singleton_of_not_isLocalMinOn
    ⟨Set.mem_univ 0, IsMinOn.isLocalMinOn fun y _ ↦ by simpa using sq_nonneg y⟩ fun x _ hx0 ↦ ?_
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · exact not_isLocalMinOn_of_add_mem (η := -x / 2) (by linarith)
      (fun _ _ _ ↦ Set.mem_univ _) (fun _ hδ hδη ↦ by nlinarith)
  · exact not_isLocalMinOn_of_sub_mem (η := x / 2) (half_pos hxpos)
      (fun _ _ _ ↦ Set.mem_univ _) (fun _ hδ hδη ↦ by nlinarith)

/-- On `ℝ`, `localMinimaOn (fun y ↦ y ^ 2) Set.univ = {0}`. -/
theorem localMinimaOn_sq_univ_real : localMinimaOn (fun y : ℝ ↦ y ^ 2) Set.univ = {0} := by
  rw [localMinimaOn_univ, setOf_isLocalMin_sq_real]

/-- On `ℝ`, `globalMinimaOn (fun y ↦ y ^ 2) Set.univ = {0}`. -/
theorem globalMinimaOn_sq_univ_real : globalMinimaOn (fun y : ℝ ↦ y ^ 2) Set.univ = {0} := by
  rw [← localMinimaOn_eq_globalMinimaOn_of_eq_zero (fun x _ ↦ sq_nonneg x) fun x hx ↦ by
    rw [localMinimaOn_sq_univ_real, Set.mem_singleton_iff] at hx; simp [hx]]
  exact localMinimaOn_sq_univ_real

/-- Quadratic model summary: `x ↦ x ^ 2` on `ℝ` is proper and nonnegative with both
`localMinimaOn` and `globalMinimaOn` on `Set.univ` equal to `{0}`. -/
theorem isProperMap_and_minimaOn_sq_real :
    _root_.IsProperMap (fun x : ℝ ↦ x ^ 2) ∧ (∀ x : ℝ, 0 ≤ x ^ 2) ∧
      localMinimaOn (fun x : ℝ ↦ x ^ 2) Set.univ = {0} ∧
      globalMinimaOn (fun x : ℝ ↦ x ^ 2) Set.univ = {0} :=
  ⟨isProperMap_sq_real_aux, sq_nonneg, localMinimaOn_sq_univ_real, globalMinimaOn_sq_univ_real⟩

-- Non-vacuity check: connectedness of `ℝ` deduced from Hitchin's criterion on `x ↦ x ^ 2`.
private lemma connectedSpace_real_of_sq_proper : _root_.ConnectedSpace ℝ :=
  PaperLib.ConnectedSpace.of_zeroLocus_isProperMap isProperMap_sq_real_aux sq_nonneg
    (fun x hx ↦ by
      have hx0 : x ∈ ({0} : Set ℝ) := setOf_isLocalMin_sq_real ▸ hx
      rw [Set.mem_singleton_iff.mp hx0]; norm_num)
    (by
      have hzero : {x : ℝ | x ^ 2 = 0} = {0} := by ext x; simp
      exact hzero ▸ isConnected_singleton)

/-- The closed disconnected subset `(-∞, -1] ∪ [1, ∞)` of `ℝ`. -/
def twoRaySet : Set ℝ := Set.Iic (-1) ∪ Set.Ici 1

/-- Membership characterization for `PaperLib.TopologicalSpace.twoRaySet`. -/
@[simp, grind =]
lemma mem_twoRaySet_iff {x : ℝ} : x ∈ twoRaySet ↔ x ≤ -1 ∨ 1 ≤ x := by
  rfl

/-- The union `twoRaySet` of two closed rays in `ℝ` is closed. -/
lemma isClosed_twoRaySet : IsClosed twoRaySet := isClosed_Iic.union isClosed_Ici

/-- The subset `twoRaySet` is not preconnected. -/
lemma not_isPreconnected_twoRaySet : ¬ IsPreconnected twoRaySet :=
  not_isPreconnected_of_subset_Iio_union_Ioi (c := 0)
    (Or.inl le_rfl) (Or.inr le_rfl) (by norm_num) (by norm_num)
    (by rintro x (hx | hx); exacts [Or.inl (by linarith [Set.mem_Iic.mp hx]),
      Or.inr (by linarith [Set.mem_Ici.mp hx])])

/-- The closed subset `twoRaySet` is not connected. -/
theorem not_isConnected_twoRaySet : ¬ IsConnected twoRaySet :=
  fun h ↦ not_isPreconnected_twoRaySet h.isPreconnected

/-- The piecewise map on `ℝ` equal to `Real.exp x` for `x ≤ 0` and `(x - 1) ^ 2` for `0 < x`. -/
noncomputable def expSqPiecewise (x : ℝ) : ℝ :=
  if x ≤ 0 then Real.exp x else (x - 1) ^ 2

/-- For `x ≤ 0`, `expSqPiecewise x` evaluates to `Real.exp x`. -/
lemma expSqPiecewise_of_nonpos {x : ℝ} (hx : x ≤ 0) : expSqPiecewise x = Real.exp x := by
  rw [expSqPiecewise, ite_eq_left hx]

/-- For `0 < x`, `expSqPiecewise x` evaluates to `(x - 1) ^ 2`. -/
lemma expSqPiecewise_of_pos {x : ℝ} (hx : 0 < x) : expSqPiecewise x = (x - 1) ^ 2 := by
  rw [expSqPiecewise, ite_eq_right hx.not_ge]

/-- Evaluation of `expSqPiecewise` at `0`. -/
@[simp, grind =]
lemma expSqPiecewise_zero : expSqPiecewise 0 = 1 := by
  rw [expSqPiecewise_of_nonpos le_rfl, Real.exp_zero]

/-- Evaluation of `expSqPiecewise` at `1`. -/
@[simp, grind =]
lemma expSqPiecewise_one : expSqPiecewise 1 = 0 := by
  rw [expSqPiecewise_of_pos zero_lt_one]; norm_num

/-- The piecewise map `expSqPiecewise` is nonnegative everywhere on `ℝ`. -/
lemma expSqPiecewise_nonneg (x : ℝ) : 0 ≤ expSqPiecewise x := by
  rcases le_or_gt x 0 with hx | hx
  · exact expSqPiecewise_of_nonpos hx ▸ (Real.exp_pos x).le
  · exact expSqPiecewise_of_pos hx ▸ sq_nonneg (x - 1)

/-- The piecewise map `expSqPiecewise` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_expSqPiecewise : Continuous expSqPiecewise := by
  have hfun : expSqPiecewise = fun x : ℝ ↦ if x ≤ 0 then Real.exp x else (x - 1) ^ 2 := rfl
  rw [hfun]
  exact Real.continuous_exp.if_le (by fun_prop) continuous_id continuous_const
    fun x hx ↦ by rw [hx, Real.exp_zero]; norm_num

/-- The continuous nonnegative map `expSqPiecewise` is not proper on `ℝ`. -/
theorem not_isProperMap_expSqPiecewise : ¬ _root_.IsProperMap expSqPiecewise := by
  intro hf
  have hcomp : IsCompact (expSqPiecewise ⁻¹' Set.Icc (0 : ℝ) 1) :=
    hf.isCompact_preimage isCompact_Icc
  rcases hcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  let x : ℝ := -(|R| + 1)
  have hx0 : x ≤ 0 := by linarith [abs_nonneg R]
  have hxmem : x ∈ expSqPiecewise ⁻¹' Set.Icc 0 1 := by
    simp only [Set.mem_preimage, Set.mem_Icc, expSqPiecewise_of_nonpos hx0]
    exact ⟨(Real.exp_pos x).le, Real.exp_le_one_iff.mpr hx0⟩
  have hball := hR hxmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
  have hxabs : |x| = |R| + 1 := by
    dsimp [x]; rw [abs_neg, abs_of_nonneg (by positivity)]
  linarith [le_abs_self R]

/-- The image of `twoRaySet` under `expSqPiecewise` is bounded below. -/
theorem bddBelow_image_expSqPiecewise_twoRaySet : BddBelow (expSqPiecewise '' twoRaySet) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact expSqPiecewise_nonneg x⟩

/-- Sharpness of properness: on the closed disconnected set `twoRaySet`, the continuous
nonnegative non-proper map `expSqPiecewise` has `localMinimaOn expSqPiecewise twoRaySet = {1}`. -/
theorem localMinimaOn_expSqPiecewise_twoRaySet :
    localMinimaOn expSqPiecewise twoRaySet = {1} := by
  refine localMinimaOn_eq_singleton_of_not_isLocalMinOn ⟨Or.inr le_rfl,
    IsMinOn.isLocalMinOn fun y _ ↦ expSqPiecewise_one.symm ▸ expSqPiecewise_nonneg y⟩
    fun x hxs hne ↦ ?_
  rcases hxs with hxle | hxge
  · have hx1 : x ≤ -1 := Set.mem_Iic.mp hxle
    refine not_isLocalMinOn_of_sub_mem zero_lt_one
      (fun δ hδ _ ↦ Or.inl (Set.mem_Iic.mpr (by linarith))) fun δ hδ _ ↦ ?_
    rw [expSqPiecewise_of_nonpos (by linarith), expSqPiecewise_of_nonpos (by linarith)]
    exact Real.exp_lt_exp.mpr (by linarith)
  · have hxgt : 1 < x := lt_of_le_of_ne (Set.mem_Ici.mp hxge) hne.symm
    refine not_isLocalMinOn_of_sub_mem (η := (x - 1) / 2) (by linarith)
      (fun δ _ hδη ↦ Or.inr (Set.mem_Ici.mpr (by linarith))) fun δ hδ hδη ↦ ?_
    rw [expSqPiecewise_of_pos (by linarith), expSqPiecewise_of_pos (by linarith)]
    nlinarith

/-- On `twoRaySet`, `localMinimaOn expSqPiecewise twoRaySet` is connected. -/
theorem isConnected_localMinimaOn_expSqPiecewise_twoRaySet :
    IsConnected (localMinimaOn expSqPiecewise twoRaySet) :=
  localMinimaOn_expSqPiecewise_twoRaySet ▸ isConnected_singleton

/-- The identity map on `ℝ` is not bounded below on `twoRaySet`. -/
theorem not_bddBelow_image_id_twoRaySet : ¬ BddBelow ((id : ℝ → ℝ) '' twoRaySet) := by
  rintro ⟨c, hc⟩
  let x : ℝ := min (-1) (c - 1)
  have hcx : c ≤ x := hc ⟨x, Or.inl (min_le_left _ _), rfl⟩
  linarith [min_le_right (-1) (c - 1)]

/-- Sharpness of lower-boundedness: on the closed disconnected set `twoRaySet`, the proper map
`id : ℝ → ℝ` has `localMinimaOn id twoRaySet = {1}`. -/
theorem localMinimaOn_id_twoRaySet : localMinimaOn (id : ℝ → ℝ) twoRaySet = {1} := by
  refine localMinimaOn_eq_singleton_of_not_isLocalMinOn ⟨Or.inr le_rfl, ?_⟩ fun x hxs hne ↦ ?_
  · refine (isLocalMinOn_inter_isOpen_iff isOpen_Ioi zero_lt_one).mp ?_
    have hinter : twoRaySet ∩ Set.Ioi 0 = Set.Ici 1 := by
      ext y
      simp only [Set.mem_inter_iff, mem_twoRaySet_iff, Set.mem_Ioi, Set.mem_Ici]
      exact ⟨fun ⟨hy, hy0⟩ ↦ hy.resolve_left (by linarith), fun hy ↦ ⟨Or.inr hy, by linarith⟩⟩
    exact hinter ▸ IsMinOn.isLocalMinOn fun y hy ↦ hy
  · rcases hxs with hxle | hxge
    · have hx1 : x ≤ -1 := Set.mem_Iic.mp hxle
      exact not_isLocalMinOn_of_sub_mem zero_lt_one
        (fun δ hδ _ ↦ Or.inl (Set.mem_Iic.mpr (by linarith))) (fun δ hδ _ ↦ by simp [hδ])
    · have hxgt : 1 < x := lt_of_le_of_ne (Set.mem_Ici.mp hxge) hne.symm
      exact not_isLocalMinOn_of_sub_mem (η := (x - 1) / 2) (by linarith)
        (fun δ _ hδη ↦ Or.inr (Set.mem_Ici.mpr (by linarith))) (fun δ hδ _ ↦ by simp [hδ])

/-- On `twoRaySet`, `localMinimaOn id twoRaySet` is connected. -/
theorem isConnected_localMinimaOn_id_twoRaySet :
    IsConnected (localMinimaOn (id : ℝ → ℝ) twoRaySet) :=
  localMinimaOn_id_twoRaySet ▸ isConnected_singleton

/-- Sharpness of preconnectedness of the local-minima locus: on `{-1, 1} ⊆ ℝ`, `x ↦ x ^ 2` has
`localMinimaOn (fun x ↦ x ^ 2) {-1, 1} = {-1, 1}`. -/
theorem localMinimaOn_sq_pair_neg_one_one :
    localMinimaOn (fun x : ℝ ↦ x ^ 2) ({-1, 1} : Set ℝ) = {-1, 1} := by
  refine Set.Subset.antisymm localMinimaOn_subset
    (Set.Subset.trans ?_ globalMinimaOn_subset_localMinimaOn)
  intro x hx
  refine ⟨hx, fun y hy ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- The two-point subset `{-1, 1} ⊆ ℝ` is not preconnected. -/
theorem not_isPreconnected_pair_neg_one_one : ¬ IsPreconnected ({-1, 1} : Set ℝ) :=
  not_isPreconnected_of_subset_Iio_union_Ioi (c := 0)
    (Or.inl rfl) (Or.inr rfl) (by norm_num) (by norm_num)
    (by rintro x (rfl | rfl) <;> norm_num)

/-- On `{-1, 1} ⊆ ℝ`, `localMinimaOn (fun x ↦ x ^ 2) {-1, 1}` is not preconnected. -/
theorem not_isPreconnected_localMinimaOn_sq_pair_neg_one_one :
    ¬ IsPreconnected (localMinimaOn (fun x : ℝ ↦ x ^ 2) ({-1, 1} : Set ℝ)) := by
  rw [localMinimaOn_sq_pair_neg_one_one]
  exact not_isPreconnected_pair_neg_one_one

/-- The non-closed disconnected subset `(-∞, -1) ∪ [0, ∞)` of `ℝ`. -/
def openClosedRaySet : Set ℝ := Set.Iio (-1) ∪ Set.Ici 0

/-- Membership characterization for `PaperLib.TopologicalSpace.openClosedRaySet`. -/
@[simp, grind =]
lemma mem_openClosedRaySet_iff {x : ℝ} : x ∈ openClosedRaySet ↔ x < -1 ∨ 0 ≤ x := by
  rfl

/-- The subset `openClosedRaySet` is not closed in `ℝ`. -/
theorem not_isClosed_openClosedRaySet : ¬ IsClosed openClosedRaySet := by
  intro hclosed
  have hmem : (-1 : ℝ) ∈ closure openClosedRaySet := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨-1 - ε / 2, Or.inl (Set.mem_Iio.mpr (by linarith)), ?_⟩
    rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hnot : (-1 : ℝ) ∉ openClosedRaySet := by simp only [mem_openClosedRaySet_iff]; norm_num
  exact hnot (hclosed.closure_eq ▸ hmem)

/-- The subset `openClosedRaySet` is not preconnected. -/
theorem not_isPreconnected_openClosedRaySet : ¬ IsPreconnected openClosedRaySet :=
  not_isPreconnected_of_subset_Iio_union_Ioi (c := -1 / 2)
    (a := -2) (b := 0) (Or.inl (by norm_num)) (Or.inr le_rfl) (by norm_num) (by norm_num)
    (by rintro x (hx | hx); exacts [Or.inl (by linarith [Set.mem_Iio.mp hx]),
      Or.inr (by linarith [Set.mem_Ici.mp hx])])

/-- The subset `openClosedRaySet` is not connected. -/
theorem not_isConnected_openClosedRaySet : ¬ IsConnected openClosedRaySet :=
  fun h ↦ not_isPreconnected_openClosedRaySet h.isPreconnected

/-- Sharpness of closedness of `s`: on the non-closed disconnected set `openClosedRaySet`, the
proper nonnegative map `x ↦ x ^ 2` has `localMinimaOn (fun x ↦ x ^ 2) openClosedRaySet = {0}`. -/
theorem localMinimaOn_sq_openClosedRaySet :
    localMinimaOn (fun x : ℝ ↦ x ^ 2) openClosedRaySet = {0} := by
  refine localMinimaOn_eq_singleton_of_not_isLocalMinOn
    ⟨Or.inr le_rfl, IsMinOn.isLocalMinOn fun y _ ↦ by simpa using sq_nonneg y⟩ fun x hxs hne ↦ ?_
  rcases hxs with hxlt | hxge
  · have hx1 : x < -1 := Set.mem_Iio.mp hxlt
    exact not_isLocalMinOn_of_add_mem (η := (-1 - x) / 2) (by linarith)
      (fun δ _ hδη ↦ Or.inl (Set.mem_Iio.mpr (by linarith))) fun δ hδ hδη ↦ by nlinarith
  · have hxgt : 0 < x := lt_of_le_of_ne (Set.mem_Ici.mp hxge) hne.symm
    exact not_isLocalMinOn_of_sub_mem (η := x / 2) (half_pos hxgt)
      (fun δ _ hδη ↦ Or.inr (Set.mem_Ici.mpr (by linarith))) fun δ hδ hδη ↦ by nlinarith

/-- On `openClosedRaySet`, `localMinimaOn (fun x ↦ x ^ 2) openClosedRaySet` is connected. -/
theorem isConnected_localMinimaOn_sq_openClosedRaySet :
    IsConnected (localMinimaOn (fun x : ℝ ↦ x ^ 2) openClosedRaySet) :=
  localMinimaOn_sq_openClosedRaySet ▸ isConnected_singleton

-- Positive and negative witness for `globalMinimaOn` and `localMinimaOn` on `ℝ` via `x ↦ x ^ 2`.
example :
    ∃ (X β : Type) (_ : _root_.TopologicalSpace X) (_ : LinearOrder β)
      (_ : Nontrivial X) (_ : Nontrivial β) (f : X → β) (s : Set X) (x y : X),
      x ∈ s ∧ y ∈ s ∧ x ∈ globalMinimaOn f s ∧ x ∈ localMinimaOn f s ∧
        y ∉ localMinimaOn f s ∧ y ∉ globalMinimaOn f s :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x ↦ x ^ 2, Set.univ, 0, 1, Set.mem_univ 0, Set.mem_univ 1,
    globalMinimaOn_sq_univ_real ▸ Set.mem_singleton (0 : ℝ),
    localMinimaOn_sq_univ_real ▸ Set.mem_singleton (0 : ℝ),
    by rw [localMinimaOn_sq_univ_real]; simp,
    by rw [globalMinimaOn_sq_univ_real]; simp⟩

-- Strict-inclusion witness separating `localMinimaOn` from `globalMinimaOn`.
example :
    ∃ (X β : Type) (_ : _root_.TopologicalSpace X) (_ : LinearOrder β)
      (_ : Nontrivial X) (_ : Nontrivial β) (f : X → β) (s : Set X) (x : X),
      x ∈ localMinimaOn f s ∧ x ∉ globalMinimaOn f s := by
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    id, twoRaySet, 1, localMinimaOn_id_twoRaySet ▸ Set.mem_singleton (1 : ℝ), ?_⟩
  intro hglob
  have hle : (1 : ℝ) ≤ -1 := hglob.2 (Or.inl le_rfl)
  linarith

-- Non-vacuity check for `PaperLib.IsConnected.of_localMinimaOn_isProperMap` on `ℝ` via `x ↦ x ^ 2`.
example :
    ∃ (X β : Type) (_ : _root_.TopologicalSpace X) (_ : LinearOrder β)
      (_ : _root_.TopologicalSpace β) (_ : ClosedIicTopology β) (_ : CompactIccSpace β)
      (_ : Nontrivial X) (_ : Nontrivial β) (f : X → β) (s : Set X),
      _root_.IsProperMap f ∧ ¬ Function.Injective f ∧ IsClosed s ∧ BddBelow (f '' s) ∧
        IsConnected (localMinimaOn f s) ∧ IsConnected s := by
  have : _root_.ConnectedSpace ℝ := connectedSpace_real_of_sq_proper
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun x ↦ x ^ 2, Set.univ, isProperMap_sq_real_aux, ?_,
    isClosed_univ, ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg x⟩,
    localMinimaOn_sq_univ_real ▸ isConnected_singleton, isConnected_univ⟩
  intro hinj
  have h1 : (-1 : ℝ) = 1 := hinj (by norm_num)
  linarith

end TopologicalSpace

end RealSharpness

end PaperLib
