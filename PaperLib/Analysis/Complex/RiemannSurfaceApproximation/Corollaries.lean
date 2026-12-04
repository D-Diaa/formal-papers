/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Basic
public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Megatheorems

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.ConnectedComponents

/-!
# Global Mergelyan, Runge Hull Characterization, and Non-Critical Runge Corollaries

This module combines the topological and one-point compactification theory of
`PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Basic` with the approximation pillars of
`PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Megatheorems` to establish:

* hole-freeness under adjoining singletons (`holes_union_singleton_eq_empty`,
  `holes_singleton_eq_empty`), proved in Lean under standard Lean axioms via punctured
  coordinate-ball connectedness;
* `holes`- and `HasBEHProperty`-formulations of Boivin's Carleman approximation theorem on closed
  subsets (`boivin_carleman_approx_iff_holes_and_beh`,
  `isCarlemanApproxSet_of_holes_eq_empty_of_hasBEHProperty`,
  `isCarlemanApproxSet_of_interior_eq_empty`);
* **Bishop's global Mergelyan theorem** (`isCarlemanApproxSet_of_isCompact_holes_eq_empty`,
  `isUniformApproxSet_of_isCompact`, `bishop_mergelyan_approx`) on hole-free compact sets;
* the **Runge hull identity** `holomorphicHull K = K ∪ holes K` (`holomorphicHull_eq_union_holes`),
  compactness of `holomorphicHull K` (`isCompact_holomorphicHull`), and equivalence of holomorphic
  convexity with `holes K = ∅` (`isHolomorphicallyConvex_iff_holes_eq_empty`,
  `IsHolomorphicallyConvex.holes_eq_empty`);
* **Forstnerič's non-critical Runge theorem** on holomorphically convex compact sets
  (`forstneric_noncritical_runge`).

## Main declarations

* `PaperLib.RiemannSurface.holes_union_singleton_eq_empty`,
  `PaperLib.RiemannSurface.holes_singleton_eq_empty`
* `PaperLib.RiemannSurface.boivin_carleman_approx_iff_holes_and_beh`,
  `PaperLib.RiemannSurface.isCarlemanApproxSet_of_holes_eq_empty_of_hasBEHProperty`,
  `PaperLib.RiemannSurface.isCarlemanApproxSet_of_interior_eq_empty`
* `PaperLib.RiemannSurface.isCarlemanApproxSet_of_isCompact_holes_eq_empty`,
  `PaperLib.RiemannSurface.isUniformApproxSet_of_isCompact`,
  `PaperLib.RiemannSurface.bishop_mergelyan_approx`
* `PaperLib.RiemannSurface.holomorphicHull_eq_union_holes`,
  `PaperLib.RiemannSurface.isCompact_holomorphicHull`,
  `PaperLib.RiemannSurface.isHolomorphicallyConvex_iff_holes_eq_empty`,
  `PaperLib.RiemannSurface.IsHolomorphicallyConvex.holes_eq_empty`
* `PaperLib.RiemannSurface.forstneric_noncritical_runge`
-/

public section

open Filter RiemannSurface Set Topology
open scoped Manifold OnePoint

universe u

namespace PaperLib.RiemannSurface

/-! ### Punctured-disc hole-freeness under adjoining singletons -/

section SingletonHoles

/-- Adjoining a single point to a closed hole-free subset of a `T₁` complex-charted space creates
no holes: `holes (E ∪ {p}) = ∅`. -/
theorem holes_union_singleton_eq_empty {X : Type u} [TopologicalSpace X] [T1Space X]
    [ChartedSpace ℂ X] {E : Set X} (hE : IsClosed E) (h : holes E = ∅) (p : X) :
    holes (E ∪ {p}) = ∅ := by
  by_cases hp : p ∈ E
  · simpa [union_eq_self_of_subset_right (singleton_subset_iff.mpr hp)] using h
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  rw [holes_eq_empty_iff_isConnected_compl_onePoint (hE.union isClosed_singleton)]
  let Y := ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))
  have : ConnectedSpace Y := (holes_eq_empty_iff_connectedSpace_compl_onePoint hE).mp h
  let yp : Y := ⟨(p : OnePoint X), fun ⟨w, hw, hwp⟩ ↦ hp (OnePoint.coe_injective hwp ▸ hw)⟩
  have hpre : IsPreconnected ({yp}ᶜ : Set Y) := by
    refine TauCeti.isPreconnected_compl_of_isDiscrete isClosed_singleton
      Set.subsingleton_singleton.isDiscrete ?_
    rintro _ rfl U hU
    rw [nhds_induced, mem_comap] at hU
    obtain ⟨W, hW, hUW⟩ := hU
    have hU₀ : Eᶜ ∩ OnePoint.some ⁻¹' W ∈ 𝓝 p :=
      inter_mem (hE.isOpen_compl.mem_nhds hp)
        (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hW)
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [← Complex.basisOneI.mk_eq_rank'']
      simp
    obtain ⟨V₀, hV₀_nhds, hV₀_sub, hV₀_conn⟩ :=
      TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source hrank
        (chartAt ℂ p) (mem_chart_source ℂ p) hU₀
    let V : Set Y := Subtype.val ⁻¹' (OnePoint.some '' V₀)
    have hV_nhds : V ∈ 𝓝 yp := by
      rw [nhds_induced]
      exact preimage_mem_comap (OnePoint.isOpenEmbedding_coe.image_mem_nhds.mpr hV₀_nhds)
    have hVU : V ⊆ U := by
      rintro ⟨z, hzE⟩ ⟨q, hqV₀, rfl⟩
      exact hUW ((hV₀_sub hqV₀).2)
    have himg : Subtype.val '' (V \ {yp}) = OnePoint.some '' (V₀ \ {p}) := by
      ext z
      constructor
      · rintro ⟨⟨_, hzE⟩, ⟨⟨q, hqV₀, rfl⟩, hne⟩, rfl⟩
        exact ⟨q, ⟨hqV₀, fun hqp ↦ hne (Subtype.ext (congrArg OnePoint.some hqp))⟩, rfl⟩
      · rintro ⟨q, ⟨hqV₀, hqp⟩, rfl⟩
        have hqE : (q : OnePoint X) ∈ (OnePoint.some '' E)ᶜ :=
          fun ⟨w, hw, hwq⟩ ↦ (hV₀_sub hqV₀).1 (OnePoint.coe_injective hwq ▸ hw)
        exact ⟨⟨(q : OnePoint X), hqE⟩,
          ⟨⟨q, hqV₀, rfl⟩, fun heq ↦ hqp (OnePoint.coe_injective (congrArg Subtype.val heq))⟩,
          rfl⟩
    obtain ⟨q₀, hq₀⟩ := hV₀_conn.nonempty
    have hq₀E : (q₀ : OnePoint X) ∈ (OnePoint.some '' E)ᶜ :=
      fun ⟨w, hw, hwq⟩ ↦ (hV₀_sub hq₀.1).1 (OnePoint.coe_injective hwq ▸ hw)
    have hV_sdiff_ne : (V \ {yp}).Nonempty :=
      ⟨⟨(q₀ : OnePoint X), hq₀E⟩, ⟨q₀, hq₀.1, rfl⟩,
        fun heq ↦ hq₀.2 (OnePoint.coe_injective (congrArg Subtype.val heq))⟩
    have hV_sdiff_pre : IsPreconnected (V \ {yp}) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ (hV₀_conn.image OnePoint.some OnePoint.continuous_coe.continuousOn).isPreconnected)
    exact ⟨V, hV_nhds, hVU, hV_sdiff_ne, hV_sdiff_pre⟩
  have himg_compl : Subtype.val '' ({yp}ᶜ : Set Y) =
      ((OnePoint.some '' (E ∪ {p}))ᶜ : Set (OnePoint X)) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwE⟩, hw_ne, rfl⟩
      rw [image_union, compl_union, image_singleton]
      exact ⟨hwE, fun hwp ↦ hw_ne (Subtype.ext hwp)⟩
    · intro hz
      rw [image_union, compl_union, image_singleton] at hz
      exact ⟨⟨z, hz.1⟩, fun hzp ↦ hz.2 (congrArg Subtype.val hzp), rfl⟩
  exact ⟨⟨∞, OnePoint.infty_notMem_image_coe⟩,
    himg_compl ▸ hpre.image Subtype.val continuous_subtype_val.continuousOn⟩

/-- On a non-compact preconnected `T₁` complex-charted space, every singleton is hole-free. -/
theorem holes_singleton_eq_empty {X : Type u} [TopologicalSpace X] [T1Space X]
    [PreconnectedSpace X] [ChartedSpace ℂ X] (hOpen : ¬ CompactSpace X) (p : X) :
    holes ({p} : Set X) = ∅ := by
  simpa using holes_union_singleton_eq_empty isClosed_empty
    (holes_empty_of_not_compactSpace hOpen) p

end SingletonHoles

/-! ### Global Mergelyan, Runge hull, and non-critical Runge corollaries -/

section OpenRiemannSurfaceCorollaries

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Boivin's Carleman characterization in terms of `holes` and `HasBEHProperty`**: on an open
Riemann surface `X`, a proper closed subset `E ≠ Set.univ` is a Carleman approximation set if and
only if `holes E = ∅`, `HasBEHProperty E`, and `HasConditionG E`. -/
@[megatheorem_corollary]
theorem boivin_carleman_approx_iff_holes_and_beh (hOpen : ¬ CompactSpace X) {E : Set X}
    (hE : IsClosed E) (hProper : E ≠ Set.univ) :
    IsCarlemanApproxSet E ↔ holes E = ∅ ∧ HasBEHProperty E ∧ HasConditionG E := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  rw [boivin_carleman_approx_iff hOpen hE hProper,
    ← holes_eq_empty_iff_isConnected_compl_onePoint hE,
    ← hasBEHProperty_iff_locallyConnectedSpace_compl_onePoint hE]

/-- **Carleman sufficiency in terms of `holes` and `HasBEHProperty`**: on an open Riemann surface
`X`, every closed subset `E` with `holes E = ∅`, `HasBEHProperty E`, and `HasConditionG E` is a
Carleman approximation set. -/
@[megatheorem_corollary]
theorem isCarlemanApproxSet_of_holes_eq_empty_of_hasBEHProperty (hOpen : ¬ CompactSpace X)
    {E : Set X} (hE : IsClosed E) (hHoles : holes E = ∅) (hBEH : HasBEHProperty E)
    (hG : HasConditionG E) :
    IsCarlemanApproxSet E := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  exact boivin_carleman_approx hOpen hE
    ((holes_eq_empty_iff_isConnected_compl_onePoint hE).mp hHoles)
    ((hasBEHProperty_iff_locallyConnectedSpace_compl_onePoint hE).mp hBEH) hG

/-- Every closed subset `E` of an open Riemann surface with empty interior, `holes E = ∅`, and
`HasBEHProperty E` is a Carleman approximation set. -/
@[megatheorem_corollary]
theorem isCarlemanApproxSet_of_interior_eq_empty (hOpen : ¬ CompactSpace X) {E : Set X}
    (hE : IsClosed E) (hHoles : holes E = ∅) (hBEH : HasBEHProperty E)
    (hint : interior E = ∅) :
    IsCarlemanApproxSet E :=
  isCarlemanApproxSet_of_holes_eq_empty_of_hasBEHProperty hOpen hE hHoles hBEH
    (hasConditionG_of_interior_eq_empty hE hint)

/-- Every hole-free compact subset of an open Riemann surface is a Carleman approximation set. -/
@[megatheorem_corollary]
theorem isCarlemanApproxSet_of_isCompact_holes_eq_empty (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsCompact K) (hK_holes : holes K = ∅) :
    IsCarlemanApproxSet K := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  exact isCarlemanApproxSet_of_holes_eq_empty_of_hasBEHProperty hOpen hK.isClosed hK_holes
    (hasBEHProperty_of_isCompact hK) (hasConditionG_of_isCompact hK)

/-- Every hole-free compact subset of an open Riemann surface is a uniform approximation set. -/
@[megatheorem_corollary]
theorem isUniformApproxSet_of_isCompact (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsCompact K) (hK_holes : holes K = ∅) :
    IsUniformApproxSet K :=
  (isCarlemanApproxSet_of_isCompact_holes_eq_empty hOpen hK hK_holes).isUniformApproxSet

/-- **Bishop's Global Mergelyan Theorem**: on an open Riemann surface `X`, every function
`f : X → ℂ` continuous on a hole-free compact set `K` and holomorphic on `interior K` can be
uniformly approximated on `K` within any `ε > 0` by a global holomorphic function `F : X → ℂ`. -/
@[megatheorem_corollary]
theorem bishop_mergelyan_approx (hOpen : ¬ CompactSpace X) {K : Set X} (hK : IsCompact K)
    (hK_holes : holes K = ∅) {f : X → ℂ} (hf : MemClassA f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ K, ‖F p - f p‖ < ε :=
  (isUniformApproxSet_iff.mp (isUniformApproxSet_of_isCompact hOpen hK hK_holes)).2 f hf ε hε

/-- **Runge hull characterization**: on an open Riemann surface `X`, the holomorphic hull of every
compact subset `K : Set X` equals `K ∪ holes K`. -/
@[megatheorem_corollary]
theorem holomorphicHull_eq_union_holes (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsCompact K) :
    holomorphicHull K = K ∪ holes K := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  refine Subset.antisymm (fun p hp ↦ ?_) (union_holes_subset_holomorphicHull hOpen hK)
  by_contra hpL
  let L : Set X := K ∪ holes K
  have hL_comp : IsCompact L := isCompact_union_holes hK
  have hLp_comp : IsCompact (L ∪ {p}) := hL_comp.union isCompact_singleton
  have hLp_holes : holes (L ∪ {p}) = ∅ :=
    holes_union_singleton_eq_empty hL_comp.isClosed (holes_union_holes_eq_empty K) p
  obtain ⟨U₁, U₂, hU₁, hU₂, hLU₁, hpU₂, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact hL_comp isCompact_singleton
      (disjoint_singleton_right.mpr hpL)
  classical
  let g : X → ℂ := fun x ↦ if x ∈ U₂ then 1 else 0
  have hg_nhd : IsHolomorphicOnNhd g (L ∪ {p}) := by
    refine isHolomorphicOnNhd_iff.mpr ⟨U₁ ∪ U₂, hU₁.union hU₂, union_subset_union hLU₁ hpU₂, ?_⟩
    rintro x (hx₁ | hx₂)
    · have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hU₁.mem_nhds hx₁] with y hy
        simp [g, hdisj.notMem_of_mem_left hy]
      exact ((mdifferentiable_const (c := (0 : ℂ)) x).congr_of_eventuallyEq
        hev).mdifferentiableWithinAt
    · have hev : g =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hU₂.mem_nhds hx₂] with y hy
        simp [g, hy]
      exact ((mdifferentiable_const (c := (1 : ℂ)) x).congr_of_eventuallyEq
        hev).mdifferentiableWithinAt
  obtain ⟨F, hF, hF_approx⟩ :=
    bishop_mergelyan_approx hOpen hLp_comp hLp_holes hg_nhd.memClassA
      (by norm_num : (0 : ℝ) < 1 / 3)
  have hK_le : ∀ q ∈ K, ‖F q‖ ≤ 1 / 3 := by
    intro q hqK
    have hqL : q ∈ L := Or.inl hqK
    have hq_not_U₂ : q ∉ U₂ := hdisj.notMem_of_mem_left (hLU₁ hqL)
    have hlt := hF_approx q (Or.inl hqL)
    simpa [g, hq_not_U₂] using hlt.le
  have hFp_le : ‖F p‖ ≤ 1 / 3 := mem_holomorphicHull_iff.mp hp F hF (1 / 3) hK_le
  have hFp_one : ‖F p - 1‖ < 1 / 3 := by
    have hp_in_U₂ : p ∈ U₂ := hpU₂ (mem_singleton p)
    simpa [g, hp_in_U₂] using hF_approx p (Or.inr (mem_singleton p))
  have hone_le : (1 : ℝ) ≤ ‖1 - F p‖ + ‖F p‖ := by
    simpa using norm_add_le (1 - F p) (F p)
  rw [norm_sub_rev] at hFp_one
  linarith

/-- On an open Riemann surface, the holomorphic hull of every compact set is compact. -/
@[megatheorem_corollary]
theorem isCompact_holomorphicHull (hOpen : ¬ CompactSpace X) {K : Set X} (hK : IsCompact K) :
    IsCompact (holomorphicHull K) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  rw [holomorphicHull_eq_union_holes hOpen hK]
  exact isCompact_union_holes hK

/-- **Characterization of holomorphic convexity**: on an open Riemann surface `X`, a compact set
`K` is holomorphically convex (`holomorphicHull K = K`) if and only if `holes K = ∅`. -/
@[megatheorem_corollary]
theorem isHolomorphicallyConvex_iff_holes_eq_empty (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsCompact K) :
    IsHolomorphicallyConvex K ↔ holes K = ∅ := by
  rw [isHolomorphicallyConvex_iff, holomorphicHull_eq_union_holes hOpen hK]
  refine ⟨fun ⟨_, heq⟩ ↦ eq_empty_of_forall_notMem fun x hx ↦ ?_,
    fun h ↦ ⟨hK, by rw [h, union_empty]⟩⟩
  exact (holes_disjoint_self K).notMem_of_mem_left (heq ▸ Or.inr hx) hx

/-- Every holomorphically convex compact subset of an open Riemann surface has no holes. -/
@[megatheorem_corollary]
theorem IsHolomorphicallyConvex.holes_eq_empty (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsHolomorphicallyConvex K) :
    holes K = ∅ :=
  (isHolomorphicallyConvex_iff_holes_eq_empty hOpen (isHolomorphicallyConvex_iff.mp hK).1).mp hK

/-- **Forstnerič's Non-Critical Runge Theorem on Holomorphically Convex Compact Sets**: on an open
Riemann surface `X`, every function `f : X → ℂ` non-critical on an open neighborhood of a
holomorphically convex compact set `K` can be uniformly approximated on `K` within any `ε > 0` by
a globally non-critical holomorphic function `F : X → ℂ`. -/
@[megatheorem_corollary]
theorem forstneric_noncritical_runge (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsHolomorphicallyConvex K) {f : X → ℂ} (hf : IsNonCriticalOnNhd f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : X → ℂ, IsNonCritical F ∧ ∀ p ∈ K, ‖F p - f p‖ < ε :=
  forstneric_noncritical_runge_holes hOpen (isHolomorphicallyConvex_iff.mp hK).1
    (IsHolomorphicallyConvex.holes_eq_empty hOpen hK) hf hε

end OpenRiemannSurfaceCorollaries

end PaperLib.RiemannSurface

end
