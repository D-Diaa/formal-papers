/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ConnectedComponents

/-!
# Topological Hulls, One-Point Compactification, and Non-Critical Cauchy Stability

This module develops the topological and complex-analytic foundations for Runge, Mergelyan, and
Carleman approximation on Riemann surfaces:

* characterizations of `holes E = ∅` via connectedness of `(OnePoint.some '' E)ᶜ` in the one-point
  compactification `OnePoint X`, together with stability of `holes E = ∅` under intersections;
* equivalence of the bounded exhaustion hull property (`HasBEHProperty E`), local connectedness of
  `(OnePoint.some '' E)ᶜ` at `∞` (`IsLocallyConnectedAtInftyCompl E`), and global local
  connectedness of `↥((OnePoint.some '' E)ᶜ)`;
* openness and frontier properties of `holes E`, compactness and hole-freeness of `K ∪ holes K`,
  sufficient conditions for `HasConditionG`, hole-free compact exhaustions, and the maximum-modulus
  inclusion `K ∪ holes K ⊆ holomorphicHull K` on connected non-compact Hausdorff Riemann surfaces;
* uniform coordinate-ball radii on compact sets, Cauchy derivative stability of `IsNonCriticalOn`,
  and locally uniform convergence of exhaustion sequences to globally non-critical holomorphic maps.

## Main declarations

* `RiemannSurface.isConnected_onePoint`,
  `RiemannSurface.holes_eq_empty_iff_isConnected_compl_onePoint`,
  `RiemannSurface.holes_eq_empty_iff_connectedSpace_compl_onePoint`,
  `RiemannSurface.holes_inter_eq_empty`
* `RiemannSurface.IsLocallyConnectedAtInftyCompl`,
  `RiemannSurface.hasBEHProperty_iff_isLocallyConnectedAtInftyCompl`,
  `RiemannSurface.hasBEHProperty_iff_locallyConnectedSpace_compl_onePoint`,
  `RiemannSurface.hasBEHProperty_of_isCompact`
* `RiemannSurface.hasConditionG_of_interior_eq_empty`,
  `RiemannSurface.hasConditionG_of_isCompact`,
  `RiemannSurface.isOpen_holes_of_isClosed`,
  `RiemannSurface.isClosed_union_holes_of_isClosed`,
  `RiemannSurface.frontier_holes_subset_of_isClosed`,
  `RiemannSurface.holes_union_holes_eq_empty`,
  `RiemannSurface.isCompact_union_holes`,
  `RiemannSurface.exists_compactExhaustion_holes_eq_empty`,
  `RiemannSurface.union_holes_subset_holomorphicHull`
* `RiemannSurface.exists_radius_chart_cover`,
  `RiemannSurface.exists_delta_isNonCriticalOn_of_sup_lt`,
  `RiemannSurface.nonCriticalExhaustionStep`,
  `RiemannSurface.tendstoUniformlyOn_isNonCritical_of_sum_lt`,
  `RiemannSurface.exists_pos_seq_tendstoUniformlyOn_isNonCritical`
-/

public section

open Filter Function Set Topology
open scoped Manifold OnePoint

namespace RiemannSurface

/-! ### Basic topological properties of holes and condition `(G)` -/

section HolesBasic

variable {X : Type*} [TopologicalSpace X]

/-- Filling in the holes of any subset leaves no remaining holes. -/
@[simp]
theorem holes_union_holes_eq_empty (E : Set X) : holes (E ∪ holes E) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨hxEU, hx_comp⟩ := mem_holes_iff.mp hx
  have hxE : x ∈ Eᶜ := fun h ↦ hxEU (Or.inl h)
  have hxH : x ∉ holes E := fun h ↦ hxEU (Or.inr h)
  have hsub : connectedComponentIn Eᶜ x ⊆ (E ∪ holes E)ᶜ := by
    rintro y hy (hyE | hyH)
    · exact connectedComponentIn_subset Eᶜ x hy hyE
    · exact hxH (mem_holes_of_mem_connectedComponentIn hyH
        ((connectedComponentIn_eq hy).symm ▸ mem_connectedComponentIn hxE))
  have heq : connectedComponentIn Eᶜ x = connectedComponentIn (E ∪ holes E)ᶜ x :=
    Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxE) hsub)
      (connectedComponentIn_mono x (compl_subset_compl.mpr subset_union_left))
  exact hxH (mem_holes_iff.mpr ⟨hxE, heq ▸ hx_comp⟩)

/-- Every closed set with empty interior satisfies Gauthier's condition `(G)`. -/
theorem hasConditionG_of_interior_eq_empty {E : Set X} (hE : IsClosed E)
    (hint : interior E = ∅) : HasConditionG E := by
  rw [hasConditionG_iff]
  refine ⟨hE, fun K hK ↦ ⟨K, hK, Subset.rfl, fun p hp ↦ ?_⟩⟩
  rw [hint] at hp
  exact False.elim hp

end HolesBasic

section ConditionGCompact

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Every compact set in a Hausdorff space satisfies Gauthier's condition `(G)`. -/
theorem hasConditionG_of_isCompact {K : Set X} (hK : IsCompact K) : HasConditionG K := by
  rw [hasConditionG_iff]
  refine ⟨hK.isClosed, fun K₀ hK₀ ↦ ⟨K₀ ∪ K, hK₀.union hK, subset_union_left, ?_⟩⟩
  rintro p _ ⟨_, ⟨q, hq_cc, hq_compl⟩⟩
  exact hq_compl (Or.inr (interior_subset (connectedComponentIn_subset (interior K) p hq_cc)))

end ConditionGCompact

section LocallyConnectedHoles

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- For a closed subset `E` of a locally connected space, `holes E` is open. -/
theorem isOpen_holes_of_isClosed {E : Set X} (hE : IsClosed E) : IsOpen (holes E) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxE : x ∈ Eᶜ := (mem_holes_iff.mp hx).1
  exact mem_of_superset
    (hE.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxE))
    fun _ hy ↦ mem_holes_of_mem_connectedComponentIn hx hy

/-- For a closed subset `E` of a locally connected space, `E ∪ holes E` is closed. -/
theorem isClosed_union_holes_of_isClosed {E : Set X} (hE : IsClosed E) :
    IsClosed (E ∪ holes E) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxE : x ∈ Eᶜ := fun h ↦ hx (Or.inl h)
  refine mem_of_superset
    (hE.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxE))
    fun y hy hyU ↦ hx (Or.inr ?_)
  exact mem_holes_of_mem_connectedComponentIn
    (hyU.resolve_left (connectedComponentIn_subset Eᶜ x hy))
    ((connectedComponentIn_eq hy).symm ▸ mem_connectedComponentIn hxE)

/-- For a closed subset `E` of a locally connected space, the frontier of `holes E` is contained in
`E`. -/
theorem frontier_holes_subset_of_isClosed {E : Set X} (hE : IsClosed E) :
    frontier (holes E) ⊆ E := by
  intro x hx
  have hxU : x ∈ E ∪ holes E :=
    closure_minimal subset_union_right (isClosed_union_holes_of_isClosed hE) hx.1
  exact hxU.resolve_right fun hxH ↦
    hx.2 ((isOpen_holes_of_isClosed hE).interior_eq.symm ▸ hxH)

end LocallyConnectedHoles

/-! ### One-point compactification characterization of holes -/

section OnePointConnected

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- The one-point compactification of a non-compact preconnected space is connected. -/
theorem isConnected_onePoint (hOpen : ¬ CompactSpace X) : ConnectedSpace (OnePoint X) := by
  have : NoncompactSpace X := not_compactSpace_iff.mp hOpen
  infer_instance

end OnePointConnected

section OnePointPartitionHelper

variable {X : Type*} [TopologicalSpace X]

private lemma holes_eq_empty_imp_compl_subset_of_open_partition {E : Set X} (hE : IsClosed E)
    (h : holes E = ∅) {A B : Set (OnePoint X)} (hA : IsOpen A) (hB : IsOpen B) (hinf : ∞ ∈ A)
    (hcov : ((OnePoint.some '' E)ᶜ : Set (OnePoint X)) ⊆ A ∪ B)
    (hdisj : ((OnePoint.some '' E)ᶜ : Set (OnePoint X)) ∩ (A ∩ B) = ∅) :
    ¬ (((OnePoint.some '' E)ᶜ : Set (OnePoint X)) ∩ B).Nonempty := by
  rintro ⟨z, hzE, hzB⟩
  induction z using OnePoint.rec with
  | infty => exact eq_empty_iff_forall_notMem.mp hdisj ∞ ⟨hzE, hinf, hzB⟩
  | coe x =>
    have hxE : x ∈ Eᶜ := fun hx ↦ hzE ⟨x, hx, rfl⟩
    obtain ⟨hK_closed, hK_comp⟩ := (OnePoint.isOpen_iff_of_mem hinf).mp hA
    let U₁ : Set X := Eᶜ ∩ OnePoint.some ⁻¹' B
    let U₂ : Set X := Eᶜ ∩ OnePoint.some ⁻¹' A
    have hU₁ : IsOpen U₁ := hE.isOpen_compl.inter (hB.preimage OnePoint.continuous_coe)
    have hU₂ : IsOpen U₂ := hE.isOpen_compl.inter (hA.preimage OnePoint.continuous_coe)
    have hdisj' : Disjoint U₁ U₂ := by
      refine disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
      have hyE' : (y : OnePoint X) ∈ (OnePoint.some '' E)ᶜ :=
        fun ⟨w, hw, hwy⟩ ↦ hy₁.1 (OnePoint.coe_injective hwy ▸ hw)
      exact eq_empty_iff_forall_notMem.mp hdisj (y : OnePoint X) ⟨hyE', hy₂.2, hy₁.2⟩
    have hcc_sub : connectedComponentIn Eᶜ x ⊆ U₁ := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU₁ hU₂ hdisj'
        (fun y hy ↦ ?_) ⟨x, mem_connectedComponentIn hxE, hxE, hzB⟩
      have hyc : y ∈ Eᶜ := connectedComponentIn_subset Eᶜ x hy
      have hyE' : (y : OnePoint X) ∈ (OnePoint.some '' E)ᶜ :=
        fun ⟨w, hw, hwy⟩ ↦ hyc (OnePoint.coe_injective hwy ▸ hw)
      exact (hcov hyE').elim (fun hyA ↦ Or.inr ⟨hyc, hyA⟩) (fun hyB ↦ Or.inl ⟨hyc, hyB⟩)
    have hcc_K : connectedComponentIn Eᶜ x ⊆ (OnePoint.some ⁻¹' A)ᶜ := fun y hy hyA ↦
      hdisj'.le_bot ⟨hcc_sub hy, connectedComponentIn_subset Eᶜ x hy, hyA⟩
    have hcl_comp : IsCompact (closure (connectedComponentIn Eᶜ x)) :=
      hK_comp.of_isClosed_subset isClosed_closure (closure_minimal hcc_K hK_closed)
    exact eq_empty_iff_forall_notMem.mp h x (mem_holes_iff.mpr ⟨hxE, hcl_comp⟩)

end OnePointPartitionHelper

section OnePointHoles

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

private lemma isOpen_sdiff_connectedComponentIn_compl {E : Set X} (hE : IsClosed E) (x : X) :
    IsOpen (Eᶜ \ connectedComponentIn Eᶜ x) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hyE, hyC⟩
  refine mem_of_superset
    (hE.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyE))
    fun z hz ↦ ⟨connectedComponentIn_subset Eᶜ y hz, fun hzC ↦ hyC ?_⟩
  exact ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzC).symm) ▸
    mem_connectedComponentIn hyE

private lemma exists_disjoint_open_cover_compl_of_mem_holes {S : Set X} (hS : IsClosed S) {x : X}
    (hx : x ∈ holes S) :
    ∃ A B : Set (OnePoint X), IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      ((OnePoint.some '' S)ᶜ : Set (OnePoint X)) ⊆ A ∪ B ∧ (x : OnePoint X) ∈ A ∧ ∞ ∈ B := by
  obtain ⟨hxS, hx_comp⟩ := mem_holes_iff.mp hx
  let C : Set X := connectedComponentIn Sᶜ x
  let A : Set (OnePoint X) := OnePoint.some '' C
  let B : Set (OnePoint X) := OnePoint.some '' (Sᶜ \ C) ∪ (OnePoint.some '' closure C)ᶜ
  have hA : IsOpen A := OnePoint.isOpen_image_coe.mpr hS.isOpen_compl.connectedComponentIn
  have hB : IsOpen B :=
    (OnePoint.isOpen_image_coe.mpr (isOpen_sdiff_connectedComponentIn_compl hS x)).union
      (OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closure, hx_comp⟩)
  have hdisj : Disjoint A B := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨y, hyC, rfl⟩ (⟨y', ⟨_, hy'C⟩, hyy'⟩ | hz_cl)
    · exact hy'C (OnePoint.coe_injective hyy' ▸ hyC)
    · exact hz_cl ⟨y, subset_closure hyC, rfl⟩
  have hcov : ((OnePoint.some '' S)ᶜ : Set (OnePoint X)) ⊆ A ∪ B := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact Or.inr (Or.inr OnePoint.infty_notMem_image_coe)
    | coe y =>
      have hyS : y ∈ Sᶜ := fun hy ↦ hz ⟨y, hy, rfl⟩
      exact (em (y ∈ C)).elim (fun hyC ↦ Or.inl ⟨y, hyC, rfl⟩)
        (fun hyC ↦ Or.inr (Or.inl ⟨y, ⟨hyS, hyC⟩, rfl⟩))
  exact ⟨A, B, hA, hB, hdisj, hcov, ⟨x, mem_connectedComponentIn hxS, rfl⟩,
    Or.inr OnePoint.infty_notMem_image_coe⟩

/-- For a closed subset `E` of a locally connected space `X`, `holes E = ∅` if and only if
`(OnePoint.some '' E)ᶜ` is connected in the one-point compactification `OnePoint X`. -/
theorem holes_eq_empty_iff_isConnected_compl_onePoint {E : Set X} (hE : IsClosed E) :
    holes E = ∅ ↔ IsConnected ((OnePoint.some '' E)ᶜ : Set (OnePoint X)) := by
  let Ys : Set (OnePoint X) := (OnePoint.some '' E)ᶜ
  have hinf_mem : (∞ : OnePoint X) ∈ Ys := OnePoint.infty_notMem_image_coe
  constructor
  · intro h
    refine ⟨⟨∞, hinf_mem⟩, fun A B hA hB hcov hYA hYB ↦ ?_⟩
    by_contra hAB
    have hdisj : Ys ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.mp hAB
    rcases hcov hinf_mem with hinfA | hinfB
    · exact holes_eq_empty_imp_compl_subset_of_open_partition hE h hA hB hinfA hcov hdisj hYB
    · rw [union_comm] at hcov
      rw [inter_comm A B] at hdisj
      exact holes_eq_empty_imp_compl_subset_of_open_partition hE h hB hA hinfB hcov hdisj hYA
  · intro hconn
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨A, B, hA, hB, hdisj, hcov, hxA, hinfB⟩ :=
      exists_disjoint_open_cover_compl_of_mem_holes hE hx
    have hxY : (x : OnePoint X) ∈ Ys :=
      fun ⟨w, hw, hwx⟩ ↦ (mem_holes_iff.mp hx).1 (OnePoint.coe_injective hwx ▸ hw)
    obtain ⟨z, -, hzA, hzB⟩ :=
      hconn.isPreconnected A B hA hB hcov ⟨(x : OnePoint X), hxY, hxA⟩ ⟨∞, hinf_mem, hinfB⟩
    exact hdisj.le_bot ⟨hzA, hzB⟩

/-- Subtype `ConnectedSpace` form of `holes_eq_empty_iff_isConnected_compl_onePoint`. -/
theorem holes_eq_empty_iff_connectedSpace_compl_onePoint {E : Set X} (hE : IsClosed E) :
    holes E = ∅ ↔ ConnectedSpace ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X)) := by
  rw [holes_eq_empty_iff_isConnected_compl_onePoint hE, isConnected_iff_connectedSpace]

/-- In a locally connected space, the intersection of two closed hole-free sets is hole-free. -/
theorem holes_inter_eq_empty {E E' : Set X} (hE : IsClosed E) (hE' : IsClosed E')
    (h : holes E = ∅) (h' : holes E' = ∅) :
    holes (E ∩ E') = ∅ := by
  rw [holes_eq_empty_iff_isConnected_compl_onePoint (hE.inter hE'),
    image_inter OnePoint.coe_injective, compl_inter]
  exact IsConnected.union
    ⟨∞, OnePoint.infty_notMem_image_coe, OnePoint.infty_notMem_image_coe⟩
    ((holes_eq_empty_iff_isConnected_compl_onePoint hE).mp h)
    ((holes_eq_empty_iff_isConnected_compl_onePoint hE').mp h')

end OnePointHoles

/-! ### BEH property and local connectedness of `(OnePoint.some '' E)ᶜ` -/

section BEHDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset `E : Set X` is **locally connected at `∞` in the complement** if the point at
infinity `∞` admits a neighborhood basis of open connected neighborhoods in the subspace
`↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))`. -/
def IsLocallyConnectedAtInftyCompl (E : Set X) : Prop :=
  let Y := ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))
  (𝓝 (⟨(∞ : OnePoint X), by simp⟩ : Y)).HasBasis
    (fun V : Set Y ↦ IsOpen V ∧ ⟨(∞ : OnePoint X), by simp⟩ ∈ V ∧ IsConnected V) id

/-- Definitional unfolding of `RiemannSurface.IsLocallyConnectedAtInftyCompl`. -/
theorem isLocallyConnectedAtInftyCompl_def (E : Set X) :
    IsLocallyConnectedAtInftyCompl E ↔
      let Y := ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))
      (𝓝 (⟨(∞ : OnePoint X), by simp⟩ : Y)).HasBasis
        (fun V : Set Y ↦ IsOpen V ∧ ⟨(∞ : OnePoint X), by simp⟩ ∈ V ∧ IsConnected V) id :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsLocallyConnectedAtInftyCompl`. -/
@[simp, grind =]
theorem isLocallyConnectedAtInftyCompl_iff {E : Set X} :
    IsLocallyConnectedAtInftyCompl E ↔
      let Y := ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))
      (𝓝 (⟨(∞ : OnePoint X), by simp⟩ : Y)).HasBasis
        (fun V : Set Y ↦ IsOpen V ∧ ⟨(∞ : OnePoint X), by simp⟩ ∈ V ∧ IsConnected V) id :=
  Iff.rfl

end BEHDefs

section BEHEquivHelper

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

private lemma holes_union_closure_holes_eq_empty {E K : Set X} (hE : IsClosed E)
    (hK : IsClosed K) : holes (E ∪ (K ∪ closure (holes (E ∪ K)))) = ∅ := by
  let L : Set X := K ∪ closure (holes (E ∪ K))
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨hxEL, hx_comp⟩ := mem_holes_iff.mp hx
  have hxEK : x ∈ (E ∪ K)ᶜ := fun h ↦ hxEL (h.imp id fun hxK ↦ subset_union_left hxK)
  have hx_not_cl : x ∉ closure (holes (E ∪ K)) := fun h ↦ hxEL (Or.inr (Or.inr h))
  let Wc : Set X := connectedComponentIn (E ∪ K)ᶜ x
  have hWc_open : IsOpen Wc := (hE.union hK).isOpen_compl.connectedComponentIn
  have hdisj_h : Disjoint Wc (holes (E ∪ K)) :=
    disjoint_left.mpr fun z hzWc hzH ↦ hx_not_cl (subset_closure
      (mem_holes_of_mem_connectedComponentIn hzH
        ((connectedComponentIn_eq hzWc).symm ▸ mem_connectedComponentIn hxEK)))
  have hdisj_cl : Disjoint Wc (closure (holes (E ∪ K))) := hdisj_h.closure_right hWc_open
  have hWc_sub : Wc ⊆ (E ∪ L)ᶜ := by
    rintro z hz (hzE | hzK | hzcl)
    · exact connectedComponentIn_subset (E ∪ K)ᶜ x hz (Or.inl hzE)
    · exact connectedComponentIn_subset (E ∪ K)ᶜ x hz (Or.inr hzK)
    · exact hdisj_cl.le_bot ⟨hz, hzcl⟩
  have hWc_eq : connectedComponentIn (E ∪ K)ᶜ x = connectedComponentIn (E ∪ L)ᶜ x :=
    Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxEK) hWc_sub)
      (connectedComponentIn_mono x
        (compl_subset_compl.mpr (union_subset_union_right E subset_union_left)))
  have hx_comp' : IsCompact (closure (connectedComponentIn (E ∪ K)ᶜ x)) := hWc_eq.symm ▸ hx_comp
  exact hx_not_cl (subset_closure (mem_holes_iff.mpr ⟨hxEK, hx_comp'⟩))

end BEHEquivHelper

section BEHEquiv

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]

/-- For a closed subset `E` of a locally connected Hausdorff space `X`, `E` has the BEH property
if and only if `↥((OnePoint.some '' E)ᶜ)` is locally connected at `∞`. -/
theorem hasBEHProperty_iff_isLocallyConnectedAtInftyCompl {E : Set X} (hE : IsClosed E) :
    HasBEHProperty E ↔ IsLocallyConnectedAtInftyCompl E := by
  rw [hasBEHProperty_iff, isLocallyConnectedAtInftyCompl_iff]
  let Y := ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))
  let pInf : Y := ⟨(∞ : OnePoint X), by simp⟩
  constructor
  · rintro ⟨-, hBEH⟩
    refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, ?_⟩
    · rw [nhds_induced, mem_comap] at hU
      obtain ⟨W, hW_nhds, hUW⟩ := hU
      obtain ⟨W₀, hW₀W, hW₀_open, hinfW₀⟩ := mem_nhds_iff.mp hW_nhds
      obtain ⟨hK_closed, hK_comp⟩ := (OnePoint.isOpen_iff_of_mem hinfW₀).mp hW₀_open
      let K : Set X := (OnePoint.some ⁻¹' W₀)ᶜ
      let L : Set X := K ∪ closure (holes (E ∪ K))
      have hL_closed : IsClosed L := hK_closed.union isClosed_closure
      have hL_comp : IsCompact L := hK_comp.union (hBEH K hK_comp)
      have hV_amb_conn : IsConnected ((OnePoint.some '' (E ∪ L))ᶜ : Set (OnePoint X)) :=
        (holes_eq_empty_iff_isConnected_compl_onePoint (hE.union hL_closed)).mp
          (holes_union_closure_holes_eq_empty hE hK_closed)
      let V : Set Y := Subtype.val ⁻¹' ((OnePoint.some '' L)ᶜ : Set (OnePoint X))
      have hV_open : IsOpen V :=
        (OnePoint.isOpen_compl_image_coe.mpr ⟨hL_closed, hL_comp⟩).preimage continuous_subtype_val
      have hpV : pInf ∈ V := OnePoint.infty_notMem_image_coe
      have hV_img : Subtype.val '' V = ((OnePoint.some '' (E ∪ L))ᶜ : Set (OnePoint X)) := by
        ext z
        refine ⟨?_, fun hz ↦ by rw [image_union, compl_union] at hz; exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩⟩
        rintro ⟨⟨w, hwE⟩, hwL, rfl⟩
        rw [image_union, compl_union]
        exact ⟨hwE, hwL⟩
      have hV_conn : IsConnected V :=
        ⟨⟨pInf, hpV⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (hV_img ▸ hV_amb_conn).isPreconnected⟩
      refine ⟨V, ⟨hV_open, hpV, hV_conn⟩, fun y hy ↦ hUW (hW₀W ?_)⟩
      rcases y with ⟨z, hzE⟩
      induction z using OnePoint.rec with
      | infty => exact hinfW₀
      | coe x => exact by_contra fun hxW₀ ↦ hy ⟨x, Or.inl hxW₀, rfl⟩
    · rintro ⟨V, ⟨hV_open, hpV, -⟩, hVU⟩
      exact mem_nhds_iff.mpr ⟨V, hVU, hV_open, hpV⟩
  · intro hLC
    refine ⟨hE, fun K hK ↦ ?_⟩
    let U : Set Y := Subtype.val ⁻¹' ((OnePoint.some '' K)ᶜ : Set (OnePoint X))
    have hU_open : IsOpen U :=
      (OnePoint.isOpen_compl_image_coe.mpr ⟨hK.isClosed, hK⟩).preimage continuous_subtype_val
    obtain ⟨N, ⟨hN_open, hpN, hN_conn⟩, hNU⟩ :=
      (Filter.hasBasis_iff.mp hLC U).mp (hU_open.mem_nhds OnePoint.infty_notMem_image_coe)
    obtain ⟨W, hW_open, hNW⟩ := isOpen_induced_iff.mp hN_open
    have hinfW : (∞ : OnePoint X) ∈ W := show pInf ∈ Subtype.val ⁻¹' W from hNW ▸ hpN
    obtain ⟨hK'_closed, hK'_comp⟩ := (OnePoint.isOpen_iff_of_mem hinfW).mp hW_open
    let L : Set X := K ∪ (OnePoint.some ⁻¹' W)ᶜ
    have hsub : holes (E ∪ K) ⊆ L := by
      intro x hx
      by_contra hxL
      have hxEK : x ∈ (E ∪ K)ᶜ := (mem_holes_iff.mp hx).1
      have hxE : x ∉ E := fun h ↦ hxEK (Or.inl h)
      have hxW : (x : OnePoint X) ∈ W := by_contra fun hxW' ↦ hxL (Or.inr hxW')
      let yx : Y := ⟨(x : OnePoint X), fun ⟨w, hw, hwx⟩ ↦ hxE (OnePoint.coe_injective hwx ▸ hw)⟩
      have hyxN : yx ∈ N := hNW ▸ hxW
      obtain ⟨A, B, hA, hB, hdisj, hcov, hxA, hinfB⟩ :=
        exists_disjoint_open_cover_compl_of_mem_holes (hE.union hK.isClosed) hx
      have hN_img_conn : IsConnected (Subtype.val '' N) :=
        hN_conn.image Subtype.val continuous_subtype_val.continuousOn
      have hN_cov : Subtype.val '' N ⊆ A ∪ B := by
        rintro _ ⟨⟨z, hzE⟩, hyN, rfl⟩
        refine hcov ?_
        rw [image_union, compl_union]
        exact ⟨hzE, hNU hyN⟩
      obtain ⟨z, -, hzA, hzB⟩ := hN_img_conn.isPreconnected A B hA hB hN_cov
        ⟨(x : OnePoint X), ⟨yx, hyxN, rfl⟩, hxA⟩ ⟨∞, ⟨pInf, hpN, rfl⟩, hinfB⟩
      exact hdisj.le_bot ⟨hzA, hzB⟩
    exact (hK.union hK'_comp).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (hK.isClosed.union hK'_closed))

/-- For a closed subset `E` of a locally connected Hausdorff space `X`, `E` has the BEH property
if and only if `↥((OnePoint.some '' E)ᶜ)` is a locally connected topological space. -/
theorem hasBEHProperty_iff_locallyConnectedSpace_compl_onePoint {E : Set X} (hE : IsClosed E) :
    HasBEHProperty E ↔ LocallyConnectedSpace ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X)) := by
  rw [hasBEHProperty_iff_isLocallyConnectedAtInftyCompl hE, isLocallyConnectedAtInftyCompl_iff,
    locallyConnectedSpace_iff_hasBasis_isOpen_isConnected]
  let Y := ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X))
  refine ⟨fun hinf ⟨z, hzE⟩ ↦ ?_, fun hall ↦ hall ⟨(∞ : OnePoint X), by simp⟩⟩
  induction z using OnePoint.rec with
  | infty => exact hinf
  | coe x =>
    have hxE : x ∈ Eᶜ := fun hx ↦ hzE ⟨x, hx, rfl⟩
    let j : ↥Eᶜ → Y := fun w ↦
      ⟨(w.1 : OnePoint X), fun ⟨u, hu, huw⟩ ↦ w.2 (OnePoint.coe_injective huw ▸ hu)⟩
    have hj_comp : Subtype.val ∘ j = OnePoint.some ∘ Subtype.val := rfl
    have hj_emb : IsOpenEmbedding j := by
      have h1 : IsOpenEmbedding (Subtype.val ∘ j) :=
        hj_comp ▸ OnePoint.isOpenEmbedding_coe.comp hE.isOpen_compl.isOpenEmbedding_subtypeVal
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (Topology.IsInducing.subtypeVal.continuous_iff.mpr h1.continuous)
        (fun _ _ hab ↦ h1.injective (congrArg Subtype.val hab)) fun s hs ↦ ?_
      have hWs : Subtype.val ⁻¹' ((Subtype.val ∘ j) '' s) = j '' s := by
        ext u
        simp only [mem_preimage, Function.comp_apply, mem_image, Subtype.ext_iff]
      exact hWs ▸ (h1.isOpenMap s hs).preimage continuous_subtype_val
    have : LocallyConnectedSpace ↥Eᶜ := hE.isOpen_compl.locallyConnectedSpace
    have hjx : j ⟨x, hxE⟩ = ⟨(x : OnePoint X), hzE⟩ := rfl
    rw [← hjx, ← hj_emb.map_nhds_eq ⟨x, hxE⟩]
    refine ((LocallyConnectedSpace.open_connected_basis (⟨x, hxE⟩ : ↥Eᶜ)).map j).to_hasBasis ?_ ?_
    · rintro V ⟨hV_open, hxV, hV_conn⟩
      exact ⟨j '' V, ⟨hj_emb.isOpenMap V hV_open, ⟨⟨x, hxE⟩, hxV, rfl⟩,
        hV_conn.image j hj_emb.continuous.continuousOn⟩, Subset.rfl⟩
    · rintro V ⟨hV_open, hxV, -⟩
      have hxW₀ : (⟨x, hxE⟩ : ↥Eᶜ) ∈ j ⁻¹' V := hxV
      refine ⟨connectedComponentIn (j ⁻¹' V) ⟨x, hxE⟩,
        ⟨(hV_open.preimage hj_emb.continuous).connectedComponentIn,
          mem_connectedComponentIn hxW₀, isConnected_connectedComponentIn_iff.mpr hxW₀⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact connectedComponentIn_subset (j ⁻¹' V) ⟨x, hxE⟩ hw

end BEHEquiv

/-! ### Compact hole-filling, hole-free exhaustions, and maximum modulus hull inclusion -/

section CompactHoles

variable {X : Type*} [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]
  [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- In a preconnected, locally connected, weakly locally compact Hausdorff space, `K ∪ holes K`
is compact for every compact set `K`. -/
theorem isCompact_union_holes {K : Set X} (hK : IsCompact K) : IsCompact (K ∪ holes K) := by
  by_cases hc : CompactSpace X
  · exact (isClosed_union_holes_of_isClosed hK.isClosed).isCompact
  · have : NoncompactSpace X := not_compactSpace_iff.mp hc
    have heq : K ∪ holes K = {x : X | IsCompact (closure (connectedComponentIn Kᶜ x))} := by
      ext x
      by_cases hx : x ∈ K
      · simp [hx, TauCeti.isCompact_closure_connectedComponentIn_compl_of_mem hx]
      · simp [hx]
    rw [heq]
    exact hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl
      TauCeti.not_isCompact_connectedComponent

/-- Every compact set has the BEH property. -/
theorem hasBEHProperty_of_isCompact {K : Set X} (hK : IsCompact K) : HasBEHProperty K := by
  rw [hasBEHProperty_iff]
  refine ⟨hK.isClosed, fun K' hK' ↦ ?_⟩
  have hL : IsCompact ((K ∪ K') ∪ holes (K ∪ K')) := isCompact_union_holes (hK.union hK')
  exact hL.of_isClosed_subset isClosed_closure (closure_minimal subset_union_right hL.isClosed)

end CompactHoles

section HoleFreeExhaustion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- Every non-compact, preconnected, locally connected, locally compact, second-countable
Hausdorff space admits a compact exhaustion `K : ℕ → Set X` starting at `K 0 = ∅` such that
`holes (K n) = ∅` for every `n`. -/
theorem exists_compactExhaustion_holes_eq_empty (hOpen : ¬ CompactSpace X) :
    ∃ K : ℕ → Set X, K 0 = ∅ ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧ (⋃ n, K n) = Set.univ ∧ ∀ n, holes (K n) = ∅ := by
  let C : CompactExhaustion X := (CompactExhaustion.choice X).shiftr
  let K : ℕ → Set X := fun n ↦ C n ∪ holes (C n)
  refine ⟨K, ?_, fun n ↦ isCompact_union_holes (C.isCompact n), fun n p hp ↦ ?_, ?_,
    fun n ↦ holes_union_holes_eq_empty (C n)⟩
  · change ∅ ∪ holes (∅ : Set X) = ∅
    rw [holes_empty_of_not_compactSpace hOpen, union_empty]
  · rcases hp with hpC | hpH
    · exact interior_mono subset_union_left (C.subset_interior_succ n hpC)
    · obtain ⟨hp_compl, hp_comp⟩ := mem_holes_iff.mp hpH
      let W : Set X := connectedComponentIn (C n)ᶜ p
      have hW_open : IsOpen W := (C.isCompact n).isClosed.isOpen_compl.connectedComponentIn
      have hWK : W ⊆ K (n + 1) := fun q hqW ↦ by
        by_cases hqC : q ∈ C (n + 1)
        · exact Or.inl hqC
        · refine Or.inr (mem_holes_iff.mpr ⟨hqC, ?_⟩)
          have hqW' : q ∈ connectedComponentIn (C n)ᶜ p := hqW
          have hsub : connectedComponentIn (C (n + 1))ᶜ q ⊆ W :=
            (connectedComponentIn_mono q (compl_subset_compl.mpr (C.subset_succ n))).trans_eq
              (connectedComponentIn_eq hqW').symm
          exact hp_comp.of_isClosed_subset isClosed_closure (closure_mono hsub)
      exact mem_interior.mpr ⟨W, hWK, hW_open, mem_connectedComponentIn hp_compl⟩
  · exact Subset.antisymm (subset_univ _) (C.iUnion_eq ▸ iUnion_mono fun _ ↦ subset_union_left)

end HoleFreeExhaustion

section HolomorphicHullInclusion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- On a connected non-compact Hausdorff Riemann surface, `K ∪ holes K` is contained in the
holomorphic hull `holomorphicHull K` for every compact set `K`. -/
theorem union_holes_subset_holomorphicHull (hOpen : ¬ CompactSpace X) {K : Set X}
    (hK : IsCompact K) : K ∪ holes K ⊆ holomorphicHull K := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  rintro p (hpK | hpH)
  · exact subset_holomorphicHull K hpK
  · rw [mem_holomorphicHull_iff]
    intro f hf c hc
    obtain ⟨hp_compl, hC_comp⟩ := mem_holes_iff.mp hpH
    let C : Set X := connectedComponentIn Kᶜ p
    have hpC : p ∈ C := mem_connectedComponentIn hp_compl
    have hC_open : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
    have hfr_sub : frontier C ⊆ K := by
      simpa only [compl_compl] using
        TauCeti.frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl p
    have hfr_ne : (frontier C).Nonempty := by
      by_contra hfr_empty
      have hC_univ : C = Set.univ :=
        (isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hfr_empty)).eq_univ
          ⟨p, hpC⟩
      have hcl_univ : closure C = Set.univ := by simp [hC_univ]
      exact hOpen (isCompact_univ_iff.mp (hcl_univ ▸ hC_comp))
    obtain ⟨q₁, hq₁_fr⟩ := hfr_ne
    obtain ⟨q₀, hq₀_cl, hq₀_max⟩ :=
      hC_comp.exists_isMaxOn ⟨p, subset_closure hpC⟩ hf.continuous.norm.continuousOn
    by_cases hq₀C : q₀ ∈ C
    · have hconst : EventuallyConst f (𝓝 q₀) := by
        by_contra hnc
        have himg_nhds : f '' C ∈ 𝓝 (f q₀) :=
          TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst (.of_forall hf) hnc
            (image_mem_map (hC_open.mem_nhds hq₀C))
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg_nhds
        by_cases hfq₀ : f q₀ = 0
        · have hw_ball : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (f q₀) ε := by
            rw [Metric.mem_ball, hfq₀, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (half_pos hε).le]
            exact half_lt_self hε
          obtain ⟨q, hqC, hfq⟩ := hball hw_ball
          have hle : ‖f q‖ ≤ ‖f q₀‖ := hq₀_max (subset_closure hqC)
          rw [hfq, hfq₀, norm_zero, Complex.norm_real,
            Real.norm_of_nonneg (half_pos hε).le] at hle
          linarith
        · have hn_pos : 0 < ‖f q₀‖ := norm_pos_iff.mpr hfq₀
          let t : ℝ := 1 + (ε / 2) / ‖f q₀‖
          let w : ℂ := (t : ℂ) * f q₀
          have hw_sub : w - f q₀ = (((ε / 2) / ‖f q₀‖ : ℝ) : ℂ) * f q₀ := by
            simp only [w, t]; push_cast; ring
          have hw_ball : w ∈ Metric.ball (f q₀) ε := by
            rw [Metric.mem_ball, dist_eq_norm, hw_sub, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (half_pos hε).le hn_pos.le),
              div_mul_cancel₀ _ hn_pos.ne']
            exact half_lt_self hε
          obtain ⟨q, hqC, hfq⟩ := hball hw_ball
          have hle : ‖f q‖ ≤ ‖f q₀‖ := hq₀_max (subset_closure hqC)
          have ht_pos : 0 < t := by positivity
          have hnorm_w : ‖w‖ = ‖f q₀‖ + ε / 2 := by
            simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, t]
            field_simp [hn_pos.ne']
          rw [hfq, hnorm_w] at hle
          linarith
      rw [TauCeti.RiemannSurface.apply_eq_of_eventuallyConst hf hconst p,
        ← TauCeti.RiemannSurface.apply_eq_of_eventuallyConst hf hconst q₁]
      exact hc q₁ (hfr_sub hq₁_fr)
    · exact (hq₀_max (subset_closure hpC)).trans
        (hc q₀ (hfr_sub (hC_open.frontier_eq.symm ▸ ⟨hq₀_cl, hq₀C⟩)))

end HolomorphicHullInclusion

/-! ### Uniform chart radius, Cauchy stability, and exhaustion convergence -/

section ChartRadius

variable {X : Type*} [TopologicalSpace X]

/-- Given a compact subset `K ⊆ interior H` covered by open partial homeomorphisms `e j` into `ℂ`,
there exists a uniform radius `0 < r ≤ 1` such that every `p ∈ K` lies in `(e j).source` for some
`j` with `Metric.ball (e j p) r ⊆ e j '' (H ∩ (e j).source)`. -/
theorem exists_radius_chart_cover {K H : Set X} (hK : IsCompact K) (hKH : K ⊆ interior H)
    {ι : Type*} (e : ι → OpenPartialHomeomorph X ℂ) (hcov : K ⊆ ⋃ j, (e j).source) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ p ∈ K, ∃ j : ι, p ∈ (e j).source ∧ Metric.ball (e j p) r ⊆ e j '' (H ∩ (e j).source) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, zero_lt_one, le_rfl, fun _ hp ↦ False.elim hp⟩
  obtain ⟨j₀, -⟩ := mem_iUnion.mp (hcov hp₀)
  have : Nonempty ι := ⟨j₀⟩
  have hpoint : ∀ p ∈ K, ∃ (j : ι) (rp : ℝ), 0 < rp ∧ rp ≤ 1 ∧ p ∈ (e j).source ∧
      Metric.ball (e j p) (2 * rp) ⊆ e j '' (H ∩ (e j).source) := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hp)
    have hopen : IsOpen (e j '' (interior H ∩ (e j).source)) :=
      (e j).isOpen_image_of_subset_source (isOpen_interior.inter (e j).open_source)
        inter_subset_right
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp hopen (e j p) (mem_image_of_mem _ ⟨hKH hp, hj⟩)
    refine ⟨j, min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, min_le_right _ _, hj, ?_⟩
    refine (Metric.ball_subset_ball ?_).trans
      (hball.trans (image_mono (inter_subset_inter_left _ interior_subset)))
    linarith [min_le_left (ε / 2) 1]
  choose! j rp hrp_pos hrp_le hj_src hrp_ball using hpoint
  let W : X → Set X := fun q ↦ (e (j q)).source ∩ e (j q) ⁻¹' Metric.ball (e (j q) q) (rp q)
  obtain ⟨t, htK, hsub⟩ := hK.elim_nhds_subcover W fun q hq ↦
    ((e (j q)).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hj_src q hq, Metric.mem_ball_self (hrp_pos q hq)⟩
  obtain ⟨q₀, hq₀t, -⟩ := mem_iUnion₂.mp (hsub hp₀)
  have ht_ne : t.Nonempty := ⟨q₀, hq₀t⟩
  let r : ℝ := t.inf' ht_ne rp
  refine ⟨r, (Finset.lt_inf'_iff ht_ne).mpr fun q hq ↦ hrp_pos q (htK q hq),
    (Finset.inf'_le rp hq₀t).trans (hrp_le q₀ (htK q₀ hq₀t)), fun p hp ↦ ?_⟩
  obtain ⟨q, hqt, hp_src, hp_dist⟩ := mem_iUnion₂.mp (hsub hp)
  refine ⟨j q, hp_src, fun ζ hζ ↦ hrp_ball q (htK q hqt) ?_⟩
  rw [mem_preimage, Metric.mem_ball] at hp_dist
  rw [Metric.mem_ball] at hζ ⊢
  calc
    dist ζ (e (j q) q) ≤ dist ζ (e (j q) p) + dist (e (j q) p) (e (j q) q) := dist_triangle _ _ _
    _ < r + rp q := add_lt_add hζ hp_dist
    _ ≤ 2 * rp q := by linarith [Finset.inf'_le rp hqt]

end ChartRadius

section ChartDerivHelpers

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

private lemma differentiableAt_comp_chartAt_symm_of_mem {g : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (q : X) {z : ℂ} (hz : z ∈ (chartAt ℂ q).target)
    (hzU : (chartAt ℂ q).symm z ∈ U) :
    DifferentiableAt ℂ (g ∘ (chartAt ℂ q).symm) z := by
  have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g ((chartAt ℂ q).symm z) :=
    hg.mdifferentiableAt (hU.mem_nhds hzU)
  have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ q).symm z :=
    mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) q) hz
  exact mdifferentiableAt_iff_differentiableAt.mp (hg_at.comp z hsymm)

private lemma isNonCriticalAt_iff_deriv_comp_chartAt_symm_ne_zero {g : X → ℂ} {q p : X}
    (hp : p ∈ (chartAt ℂ q).source) (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g p) :
    IsNonCriticalAt g p ↔ deriv (g ∘ (chartAt ℂ q).symm) (chartAt ℂ q p) ≠ 0 := by
  rw [isNonCriticalAt_iff]
  have hp_ext : p ∈ (extChartAt 𝓘(ℂ) q).source := by simpa only [extChartAt_source] using hp
  have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ q).symm (chartAt ℂ q p) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) q) ((chartAt ℂ q).map_source hp)
  have hg' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g ((chartAt ℂ q).symm (chartAt ℂ q p)) := by
    simpa only [(chartAt ℂ q).left_inv hp] using hg
  have hg_diff : DifferentiableAt ℂ (g ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q p) := by
    simpa using mdifferentiableAt_iff_differentiableAt.mp (hg'.comp (chartAt ℂ q p) hsymm)
  have hmfd : mfderiv 𝓘(ℂ) 𝓘(ℂ) g p = 0 ↔
      fderiv ℂ (g ∘ (chartAt ℂ q).symm) (chartAt ℂ q p) = 0 := by
    simpa using TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hp_ext hg_diff
  refine ⟨fun ⟨_, hne⟩ hd ↦ hne (hmfd.mpr ?_), fun hd ↦ ⟨hg, fun hm ↦ hd ?_⟩⟩
  · ext
    simpa [fderiv_apply_one_eq_deriv] using hd
  · simpa [fderiv_apply_one_eq_deriv] using DFunLike.congr_fun (hmfd.mp hm) 1

end ChartDerivHelpers

section CauchyStability

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

private lemma exists_chart_deriv_lower_bound {H U : Set X} (hH : IsCompact H) (hU : IsOpen U)
    (hHU : H ⊆ U) {f : X → ℂ} (hf : IsNonCriticalOn f U) {q : X} (hqH : q ∈ H) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hρ_ball : Metric.ball (chartAt ℂ q q) (2 * ρ) ⊆ chartAt ℂ q '' (U ∩ (chartAt ℂ q).source)) :
    ∃ mq : ℝ, 0 < mq ∧
      ∀ p ∈ H ∩ ((chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' Metric.ball (chartAt ℂ q q) ρ),
        mq ≤ ‖deriv (f ∘ (chartAt ℂ q).symm) (chartAt ℂ q p)‖ := by
  let c := chartAt ℂ q
  have hcb_sub : Metric.closedBall (c q) ρ ⊆ c '' (U ∩ c.source) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρ_ball
  have hcb_tgt : Metric.closedBall (c q) ρ ⊆ c.target := by
    refine hcb_sub.trans ?_
    rintro _ ⟨y, ⟨-, hy_src⟩, rfl⟩
    exact c.map_source hy_src
  let Lq : Set X := c.symm '' Metric.closedBall (c q) ρ
  have hLq_comp : IsCompact Lq :=
    (isCompact_closedBall (c q) ρ).image_of_continuousOn (c.continuousOn_symm.mono hcb_tgt)
  have hHLq_comp : IsCompact (H ∩ Lq) := hH.inter_right hLq_comp.isClosed
  have hq_mem : q ∈ H ∩ Lq :=
    ⟨hqH, c q, Metric.mem_closedBall_self hρ_pos.le, c.left_inv (mem_chart_source ℂ q)⟩
  have hf_ball : DifferentiableOn ℂ (f ∘ c.symm) (Metric.ball (c q) (2 * ρ)) := by
    intro z hz
    obtain ⟨y, ⟨hyU, hy_src⟩, rfl⟩ := hρ_ball hz
    refine (differentiableAt_comp_chartAt_symm_of_mem hU hf.mdifferentiableOn q
      (c.map_source hy_src) ?_).differentiableWithinAt
    change (chartAt ℂ q).symm (chartAt ℂ q y) ∈ U
    rwa [(chartAt ℂ q).left_inv hy_src]
  have hd_cont : ContinuousOn (deriv (f ∘ c.symm)) (Metric.ball (c q) (2 * ρ)) := fun z hz ↦
    ((hf_ball.analyticAt (Metric.isOpen_ball.mem_nhds hz)).deriv).continuousAt.continuousWithinAt
  have hHLq_src : H ∩ Lq ⊆ c.source := by
    rintro _ ⟨-, w, hw, rfl⟩
    exact c.map_target (hcb_tgt hw)
  have hHLq_ball : MapsTo c (H ∩ Lq) (Metric.ball (c q) (2 * ρ)) := by
    rintro y ⟨-, w, hw, rfl⟩
    rw [c.right_inv (hcb_tgt hw)]
    exact Metric.closedBall_subset_ball (by linarith) hw
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hHLq_comp.exists_isMinOn ⟨q, hq_mem⟩
    ((hd_cont.comp (c.continuousOn.mono hHLq_src) hHLq_ball).norm)
  have hf_pmin : IsNonCriticalAt f p_min := isNonCriticalOn_iff.mp hf p_min (hHU hp_min_mem.1)
  have hd_ne : deriv (f ∘ c.symm) (c p_min) ≠ 0 :=
    (isNonCriticalAt_iff_deriv_comp_chartAt_symm_ne_zero (hHLq_src hp_min_mem)
      hf_pmin.mdifferentiableAt).mp hf_pmin
  refine ⟨‖deriv (f ∘ c.symm) (c p_min)‖, norm_pos_iff.mpr hd_ne, fun p ⟨hpH, hpV⟩ ↦
    hp_min_le ⟨hpH, c p, Metric.ball_subset_closedBall hpV.2, c.left_inv hpV.1⟩⟩

/-- **Cauchy stability of non-criticality**: if `f` is non-critical on an open neighborhood `U` of
a compact set `H` and `K ⊆ interior H` is compact, then there exists `δ > 0` such that every
holomorphic `g : X → ℂ` on `U` within `δ` of `f` on `H` is non-critical on `K`. -/
theorem exists_delta_isNonCriticalOn_of_sup_lt {K H U : Set X} (hK : IsCompact K)
    (hH : IsCompact H) (hKH : K ⊆ interior H) (hU : IsOpen U) (hHU : H ⊆ U) {f : X → ℂ}
    (hf : IsNonCriticalOn f U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U →
      (∀ p ∈ H, ‖f p - g p‖ < δ) → IsNonCriticalOn g K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ isNonCriticalOn_iff.mpr fun _ hp ↦ False.elim hp⟩
  have hrad : ∀ q ∈ H, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball (chartAt ℂ q q) (2 * ρ) ⊆ chartAt ℂ q '' (U ∩ (chartAt ℂ q).source) := by
    intro q hq
    have hopen : IsOpen (chartAt ℂ q '' (U ∩ (chartAt ℂ q).source)) :=
      (chartAt ℂ q).isOpen_image_of_subset_source (hU.inter (chartAt ℂ q).open_source)
        inter_subset_right
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (chartAt ℂ q q)
      (mem_image_of_mem _ ⟨hHU hq, mem_chart_source ℂ q⟩)
    exact ⟨ε / 2, half_pos hε, by simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hball⟩
  choose! ρ hρ_pos hρ_ball using hrad
  let V : X → Set X := fun q ↦
    (chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' Metric.ball (chartAt ℂ q q) (ρ q)
  have hV_open : ∀ q, IsOpen (V q) := fun q ↦
    (chartAt ℂ q).isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨t, htH, hH_cov⟩ := hH.elim_nhds_subcover V fun q hq ↦
    (hV_open q).mem_nhds ⟨mem_chart_source ℂ q, Metric.mem_ball_self (hρ_pos q hq)⟩
  obtain ⟨q₀, hq₀t, -⟩ := mem_iUnion₂.mp (hH_cov (interior_subset (hKH hp₀)))
  have ht_ne : t.Nonempty := ⟨q₀, hq₀t⟩
  have hmin_q : ∀ q ∈ t, ∃ mq : ℝ, 0 < mq ∧
      ∀ p ∈ H ∩ V q, mq ≤ ‖deriv (f ∘ (chartAt ℂ q).symm) (chartAt ℂ q p)‖ := fun q hqt ↦
    exists_chart_deriv_lower_bound hH hU hHU hf (htH q hqt) (hρ_pos q (htH q hqt))
      (hρ_ball q (htH q hqt))
  choose! mq hmq_pos hmq_le using hmin_q
  let m : ℝ := t.inf' ht_ne mq
  have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr fun q hqt ↦ hmq_pos q hqt
  let e : ↥t → OpenPartialHomeomorph X ℂ :=
    fun q ↦ (chartAt ℂ q.1).restrOpen (V q.1) (hV_open q.1)
  have he_src : ∀ q : ↥t, (e q).source = V q.1 := fun q ↦
    inter_eq_right.mpr inter_subset_left
  have hK_cov_e : K ⊆ ⋃ q : ↥t, (e q).source := fun p hpK ↦ by
    obtain ⟨q, hqt, hpV⟩ := mem_iUnion₂.mp (hH_cov (interior_subset (hKH hpK)))
    exact mem_iUnion.mpr ⟨⟨q, hqt⟩, by rwa [he_src]⟩
  obtain ⟨r, hr_pos, -, hr_ball⟩ := exists_radius_chart_cover hK hKH e hK_cov_e
  let δ : ℝ := m * r / 4
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun g hg hfg ↦ isNonCriticalOn_iff.mpr fun p hpK ↦ ?_⟩
  obtain ⟨⟨q, hqt⟩, hp_esrc, hp_rball⟩ := hr_ball p hpK
  rw [he_src] at hp_esrc hp_rball
  let c := chartAt ℂ q
  have hpH : p ∈ H := interior_subset (hKH hpK)
  have hg_at_p : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g p := hg.mdifferentiableAt (hU.mem_nhds (hHU hpH))
  rw [isNonCriticalAt_iff_deriv_comp_chartAt_symm_ne_zero hp_esrc.1 hg_at_p]
  have hm_le_f : m ≤ ‖deriv (f ∘ c.symm) (c p)‖ :=
    (Finset.inf'_le mq hqt).trans (hmq_le q hqt p ⟨hpH, hp_esrc⟩)
  have hball_U : ∀ ζ ∈ Metric.ball (c p) r, ζ ∈ c.target ∧ c.symm ζ ∈ U ∧ c.symm ζ ∈ H := by
    intro ζ hζ
    obtain ⟨y, ⟨hyH, hyV⟩, hcy⟩ := hp_rball hζ
    change c y = ζ at hcy
    rw [← hcy]
    have hsymm_cy : c.symm (c y) = y := c.left_inv hyV.1
    exact ⟨c.map_source hyV.1, by rw [hsymm_cy]; exact hHU hyH, by rw [hsymm_cy]; exact hyH⟩
  have hf_on_r : DifferentiableOn ℂ (f ∘ c.symm) (Metric.ball (c p) r) := fun ζ hζ ↦
    (differentiableAt_comp_chartAt_symm_of_mem hU hf.mdifferentiableOn q
      (hball_U ζ hζ).1 (hball_U ζ hζ).2.1).differentiableWithinAt
  have hg_on_r : DifferentiableOn ℂ (g ∘ c.symm) (Metric.ball (c p) r) := fun ζ hζ ↦
    (differentiableAt_comp_chartAt_symm_of_mem hU hg q
      (hball_U ζ hζ).1 (hball_U ζ hζ).2.1).differentiableWithinAt
  let h : ℂ → ℂ := fun ζ ↦ f (c.symm ζ) - g (c.symm ζ)
  have hh_on_r : DifferentiableOn ℂ h (Metric.ball (c p) r) := hf_on_r.sub hg_on_r
  have hhalf_pos : 0 < r / 2 := half_pos hr_pos
  have hcl_sub : closure (Metric.ball (c p) (r / 2)) ⊆ Metric.ball (c p) r :=
    (closure_ball (c p) hhalf_pos.ne').trans_subset
      (Metric.closedBall_subset_ball (half_lt_self hr_pos))
  have hh_dc : DiffContOnCl ℂ h (Metric.ball (c p) (r / 2)) :=
    ⟨hh_on_r.mono (Metric.ball_subset_ball (half_lt_self hr_pos).le),
      (hh_on_r.mono hcl_sub).continuousOn⟩
  have hh_sphere : ∀ ζ ∈ Metric.sphere (c p) (r / 2), ‖h ζ‖ ≤ δ := fun ζ hζ ↦
    (hfg (c.symm ζ) (hball_U ζ
      (hcl_sub (closure_ball (c p) hhalf_pos.ne' ▸ Metric.sphere_subset_closedBall hζ))).2.2).le
  have hcauchy : ‖deriv h (c p)‖ ≤ δ / (r / 2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf_pos hh_dc hh_sphere
  have hnhds_cp : Metric.ball (c p) r ∈ 𝓝 (c p) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)
  have hderiv_sub : deriv h (c p) = deriv (f ∘ c.symm) (c p) - deriv (g ∘ c.symm) (c p) :=
    deriv_sub (hf_on_r.differentiableAt hnhds_cp) (hg_on_r.differentiableAt hnhds_cp)
  have hquot : δ / (r / 2) = m / 2 := by simp only [δ]; field_simp [hr_pos.ne']; ring
  intro hd_zero
  rw [hd_zero, sub_zero] at hderiv_sub
  rw [hderiv_sub, hquot] at hcauchy
  linarith

/-- Step threshold for non-critical convergence along a compact exhaustion `K`: equals `1` at
`n = 0`, and at `n + 1` gives a positive Cauchy stability threshold from
`exists_delta_isNonCriticalOn_of_sup_lt` for `K n ⊆ interior (K (n + 1))` and `fn`. -/
noncomputable def nonCriticalExhaustionStep (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ interior (K (n + 1))) (n : ℕ) (fn : X → ℂ)
    (hfn : IsNonCriticalOnNhd fn (K n)) : ℝ :=
  Nat.casesOn n (fun _ ↦ (1 : ℝ))
    (fun m hfm ↦
      let h := isNonCriticalOnNhd_iff.mp hfm
      (exists_delta_isNonCriticalOn_of_sup_lt (hK m) (hK (m + 1)) (hsub m)
        h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2).choose)
    hfn

/-- Definitional characterization of `RiemannSurface.nonCriticalExhaustionStep`. -/
theorem nonCriticalExhaustionStep_def (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ interior (K (n + 1))) (n : ℕ) (fn : X → ℂ)
    (hfn : IsNonCriticalOnNhd fn (K n)) :
    nonCriticalExhaustionStep K hK hsub n fn hfn =
      Nat.casesOn n (fun _ ↦ (1 : ℝ))
        (fun m hfm ↦
          let h := isNonCriticalOnNhd_iff.mp hfm
          (exists_delta_isNonCriticalOn_of_sup_lt (hK m) (hK (m + 1)) (hsub m)
            h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2).choose)
        hfn := by
  rw [nonCriticalExhaustionStep]

@[simp]
theorem nonCriticalExhaustionStep_zero (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ interior (K (n + 1))) (fn : X → ℂ)
    (hfn : IsNonCriticalOnNhd fn (K 0)) :
    nonCriticalExhaustionStep K hK hsub 0 fn hfn = 1 := by
  rw [nonCriticalExhaustionStep]
  rfl

/-- `nonCriticalExhaustionStep` is strictly positive for every `n`. -/
theorem nonCriticalExhaustionStep_pos (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ interior (K (n + 1))) (n : ℕ) (fn : X → ℂ)
    (hfn : IsNonCriticalOnNhd fn (K n)) :
    0 < nonCriticalExhaustionStep K hK hsub n fn hfn := by
  rw [nonCriticalExhaustionStep]
  cases n with
  | zero => exact zero_lt_one' ℝ
  | succ m =>
    let h := isNonCriticalOnNhd_iff.mp hfn
    exact (exists_delta_isNonCriticalOn_of_sup_lt (hK m) (hK (m + 1)) (hsub m)
      h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2).choose_spec.1

/-- Any globally holomorphic function `g : X → ℂ` within `nonCriticalExhaustionStep` of `fn` on
`K (n + 1)` is non-critical on `K n`. -/
theorem isNonCriticalOn_of_lt_nonCriticalExhaustionStep (K : ℕ → Set X)
    (hK : ∀ n, IsCompact (K n)) (hsub : ∀ n, K n ⊆ interior (K (n + 1))) (n : ℕ) (fn : X → ℂ)
    (hfn : IsNonCriticalOnNhd fn (K (n + 1))) {g : X → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hdist : ∀ p ∈ K (n + 1),
      ‖fn p - g p‖ < nonCriticalExhaustionStep K hK hsub (n + 1) fn hfn) :
    IsNonCriticalOn g (K n) := by
  rw [nonCriticalExhaustionStep] at hdist
  let h := isNonCriticalOnNhd_iff.mp hfn
  exact (exists_delta_isNonCriticalOn_of_sup_lt (hK n) (hK (n + 1)) (hsub n)
    h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2).choose_spec.2 g
    hg.mdifferentiableOn hdist

/-- **Exhaustion convergence to a globally non-critical holomorphic map**: if `f n` is non-critical
near `K n` along a compact exhaustion `K` and the step errors `δ n` satisfy
`∑' k, δ (n + k) < nonCriticalExhaustionStep K hK hsub n (f n) (hf n)` for all `n ≥ 1`, then `f`
converges uniformly on compact sets to a globally non-critical holomorphic map `F : X → ℂ`. -/
theorem tendstoUniformlyOn_isNonCritical_of_sum_lt {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ interior (K (n + 1))) (hcov : (⋃ n, K n) = Set.univ)
    {f : ℕ → X → ℂ} (hf : ∀ n, IsNonCriticalOnNhd (f n) (K n)) {δ : ℕ → ℝ}
    (hδ_pos : ∀ n, 0 < δ n)
    (hsum : ∀ n ≥ 1, Summable (fun k ↦ δ (n + k)) ∧
      (∑' k, δ (n + k)) < nonCriticalExhaustionStep K hK hsub n (f n) (hf n))
    (hstep : ∀ n : ℕ, ∀ p ∈ K n, ‖f (n + 1) p - f n p‖ < δ n) :
    ∃ F : X → ℂ, IsNonCritical F ∧ ∀ C : Set X, IsCompact C → TendstoUniformlyOn f F atTop C := by
  let KE : CompactExhaustion X := ⟨K, hK, hsub, hcov⟩
  have hsum_δ : Summable δ :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.add_comm 1] using (hsum 1 le_rfl).1)
  have hsum_shift : ∀ m : ℕ, Summable (fun k ↦ δ (m + k)) := fun m ↦ by
    simpa only [Nat.add_comm m] using (summable_nat_add_iff m).mpr hsum_δ
  have htelescope : ∀ (n d : ℕ), ∀ p ∈ K n,
      ‖f (n + d) p - f n p‖ ≤ ∑ k ∈ Finset.range d, δ (n + k) := by
    intro n d p hp
    induction d with
    | zero => simp
    | succ d ih =>
      have hp_nd : p ∈ K (n + d) := KE.subset (Nat.le_add_right n d) hp
      have htri : ‖f (n + (d + 1)) p - f n p‖ ≤
          ‖f (n + d + 1) p - f (n + d) p‖ + ‖f (n + d) p - f n p‖ := by
        simpa only [Nat.add_assoc, sub_add_sub_cancel] using
          norm_add_le (f (n + d + 1) p - f (n + d) p) (f (n + d) p - f n p)
      rw [Finset.sum_range_succ]
      linarith [hstep (n + d) p hp_nd]
  have htail_le : ∀ (n N : ℕ), n ≤ N → ∀ p ∈ K n, ‖f N p - f n p‖ ≤ ∑' k, δ (n + k) := by
    intro n N hnN p hp
    have h1 := htelescope n (N - n) p hp
    rw [Nat.add_sub_of_le hnN] at h1
    exact h1.trans ((hsum_shift n).sum_le_tsum (Finset.range (N - n)) fun k _ ↦ (hδ_pos _).le)
  have htendsto_tail : Tendsto (fun N ↦ ∑' k, δ (N + k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using _root_.tendsto_sum_nat_add δ
  have hucauchy : ∀ m : ℕ, UniformCauchySeqOn f atTop (K m) := fun m ↦
    Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.mp (htendsto_tail.eventually (gt_mem_nhds (half_pos hε)))
      let N₁ := max m N₀
      refine ⟨N₁, fun M hM N hN p hp ↦ ?_⟩
      have hpN₁ : p ∈ K N₁ := KE.subset (le_max_left m N₀) hp
      have hM_le := htail_le N₁ M hM p hpN₁
      have hN_le := htail_le N₁ N hN p hpN₁
      have htail_lt : (∑' k, δ (N₁ + k)) < ε / 2 := hN₀ N₁ (le_max_right m N₀)
      rw [dist_eq_norm]
      have htri : ‖f M p - f N p‖ ≤ ‖f M p - f N₁ p‖ + ‖f N p - f N₁ p‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (f M p - f N₁ p) (f N p - f N₁ p)
      linarith
  let F : X → ℂ := fun p ↦ limUnder atTop (fun n ↦ f n p)
  have hpt : ∀ p : X, Tendsto (fun n ↦ f n p) atTop (𝓝 (F p)) := fun p ↦ by
    obtain ⟨m, hm⟩ := KE.exists_mem p
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete ((hucauchy m).cauchySeq hm)
    simpa only [F, hz.limUnder_eq] using hz
  have hunif_compact : ∀ C : Set X, IsCompact C → TendstoUniformlyOn f F atTop C := fun C hC ↦ by
    obtain ⟨m, hm⟩ := KE.exists_superset_of_isCompact hC
    exact ((hucauchy m).tendstoUniformlyOn_of_tendsto fun p _ ↦ hpt p).mono hm
  have hF_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := fun p ↦ by
    obtain ⟨m, hm⟩ := KE.exists_mem p
    let c := chartAt ℂ p
    let W : Set ℂ := c '' (interior (K (m + 1)) ∩ c.source)
    have hW_open : IsOpen W :=
      c.isOpen_image_of_subset_source (isOpen_interior.inter c.open_source) inter_subset_right
    have hloc : TendstoLocallyUniformlyOn (fun n ↦ f n ∘ c.symm) (F ∘ c.symm) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hW_open]
      intro L hLW hL
      have hL_tgt : L ⊆ c.target := by
        refine hLW.trans ?_
        rintro _ ⟨y, ⟨-, hy_src⟩, rfl⟩
        exact c.map_source hy_src
      have hunif_L := hunif_compact (c.symm '' L)
        (hL.image_of_continuousOn (c.continuousOn_symm.mono hL_tgt))
      rw [Metric.tendstoUniformlyOn_iff] at hunif_L ⊢
      exact fun ε hε ↦ (hunif_L ε hε).mono fun _ hn z hz ↦ hn (c.symm z) (mem_image_of_mem _ hz)
    have hev_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n ∘ c.symm) W := by
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn z hz
      obtain ⟨y, ⟨hy_int, hy_src⟩, rfl⟩ := hz
      obtain ⟨Un, hUn_open, hKn_Un, hfn_nc⟩ := isNonCriticalOnNhd_iff.mp (hf n)
      refine (differentiableAt_comp_chartAt_symm_of_mem hUn_open hfn_nc.mdifferentiableOn p
        (c.map_source hy_src) ?_).differentiableWithinAt
      change (chartAt ℂ p).symm (chartAt ℂ p y) ∈ Un
      rw [(chartAt ℂ p).left_inv hy_src]
      exact hKn_Un (KE.subset hn (interior_subset hy_int))
    have hF_cp : DifferentiableAt ℂ (F ∘ c.symm) (c p) :=
      (hloc.differentiableOn hev_diff hW_open).differentiableAt
        (hW_open.mem_nhds (mem_image_of_mem _ ⟨hsub m hm, mem_chart_source ℂ p⟩))
    exact TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
      (by simpa using hF_cp)
  refine ⟨F, isNonCritical_iff.mpr fun p ↦ ?_, hunif_compact⟩
  obtain ⟨n, hn⟩ := KE.exists_mem p
  have hF_dist : ∀ q ∈ K (n + 1),
      ‖f (n + 1) q - F q‖ <
        nonCriticalExhaustionStep K hK hsub (n + 1) (f (n + 1)) (hf (n + 1)) := fun q hq ↦ by
    have hle : ‖F q - f (n + 1) q‖ ≤ ∑' k, δ ((n + 1) + k) :=
      le_of_tendsto (((hpt q).sub_const (f (n + 1) q)).norm)
        (eventually_atTop.mpr ⟨n + 1, fun N hN ↦ htail_le (n + 1) N hN q hq⟩)
    rw [norm_sub_rev] at hle
    exact hle.trans_lt (hsum (n + 1) (Nat.le_add_left 1 n)).2
  exact isNonCriticalOn_iff.mp
    (isNonCriticalOn_of_lt_nonCriticalExhaustionStep K hK hsub n (f (n + 1)) (hf (n + 1))
      hF_mdiff hF_dist) p hn

/-- Given a compact exhaustion `K` and functions `f n` non-critical near `K n`, there exists a
sequence of positive tolerances `δ : ℕ → ℝ` such that whenever `‖f (n + 1) p - f n p‖ < δ n` on
`K n` for all `n`, `f` converges uniformly on compact sets to a globally non-critical map `F`. -/
theorem exists_pos_seq_tendstoUniformlyOn_isNonCritical {K : ℕ → Set X}
    (hK : ∀ n, IsCompact (K n)) (hsub : ∀ n, K n ⊆ interior (K (n + 1)))
    (hcov : (⋃ n, K n) = Set.univ) {f : ℕ → X → ℂ}
    (hf : ∀ n, IsNonCriticalOnNhd (f n) (K n)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧
      ((∀ n : ℕ, ∀ p ∈ K n, ‖f (n + 1) p - f n p‖ < δ n) →
        ∃ F : X → ℂ, IsNonCritical F ∧
          ∀ C : Set X, IsCompact C → TendstoUniformlyOn f F atTop C) := by
  let step : ℕ → ℝ := fun m ↦ nonCriticalExhaustionStep K hK hsub m (f m) (hf m)
  have hstep_pos : ∀ m, 0 < step m := fun m ↦
    nonCriticalExhaustionStep_pos K hK hsub m (f m) (hf m)
  let δ : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k then
      ((1 : ℝ) / 2) ^ (k + 2) * (Finset.Icc 1 k).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩ step
    else 1
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by
    simp only [δ]
    split_ifs with hk
    · exact mul_pos (pow_pos (by norm_num) _) ((Finset.lt_inf'_iff _).mpr fun m _ ↦ hstep_pos m)
    · exact zero_lt_one
  refine ⟨δ, hδ_pos, tendstoUniformlyOn_isNonCritical_of_sum_lt hK hsub hcov hf hδ_pos
    fun n hn ↦ ?_⟩
  have hcn_pos : 0 < step n := hstep_pos n
  have hmaj : ∀ j : ℕ, δ (n + j) ≤ (step n / 4) * ((1 : ℝ) / 2) ^ j := fun j ↦ by
    have hnj : 1 ≤ n + j := hn.trans (Nat.le_add_right n j)
    have hinf_le : (Finset.Icc 1 (n + j)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnj⟩⟩ step ≤
        step n := Finset.inf'_le step (Finset.mem_Icc.mpr ⟨hn, Nat.le_add_right n j⟩)
    have hpow_le : ((1 : ℝ) / 2) ^ (n + j + 2) ≤ ((1 : ℝ) / 2) ^ (j + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hδ_eq : δ (n + j) = ((1 : ℝ) / 2) ^ (n + j + 2) *
        (Finset.Icc 1 (n + j)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnj⟩⟩ step := by
      simp only [δ, hnj, ↓reduceDIte]
    rw [hδ_eq]
    calc
      ((1 : ℝ) / 2) ^ (n + j + 2) *
          (Finset.Icc 1 (n + j)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnj⟩⟩ step
        ≤ ((1 : ℝ) / 2) ^ (j + 2) * step n :=
          mul_le_mul hpow_le hinf_le
            (le_of_lt ((Finset.lt_inf'_iff _).mpr fun m _ ↦ hstep_pos m)) (by positivity)
      _ = (step n / 4) * ((1 : ℝ) / 2) ^ j := by ring
  have hgeom_sum : Summable (fun j : ℕ ↦ (step n / 4) * ((1 : ℝ) / 2) ^ j) :=
    summable_geometric_two.mul_left (step n / 4)
  have hsum_nj : Summable (fun j : ℕ ↦ δ (n + j)) :=
    Summable.of_nonneg_of_le (fun j ↦ (hδ_pos (n + j)).le) hmaj hgeom_sum
  refine ⟨hsum_nj, ?_⟩
  calc
    (∑' j, δ (n + j)) ≤ ∑' j : ℕ, (step n / 4) * ((1 : ℝ) / 2) ^ j :=
      hsum_nj.tsum_le_tsum hmaj hgeom_sum
    _ = (step n / 4) * ∑' j : ℕ, ((1 : ℝ) / 2) ^ j := tsum_mul_left
    _ = (step n / 4) * 2 := by rw [tsum_geometric_two]
    _ = step n / 2 := by ring
    _ < step n := half_lt_self hcn_pos

end CauchyStability

end RiemannSurface

end
