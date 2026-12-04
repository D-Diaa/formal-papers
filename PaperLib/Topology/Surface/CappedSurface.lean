/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import PaperLib.Topology.Surface.BorderedSubsurface
public import TauCeti.Analysis.Complex.Circle

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.Surface.BorderedSubsurfaceBicollar
import TauCeti.Topology.Circle.AddCircle

/-!
# Capping Compact Bordered Surfaces with Closed Disks

This module constructs the closed topological surface `PaperLib.CappedBorderedSurface P` obtained
by capping every boundary circle component of a compact bordered subsurface
`P : PaperLib.CompactBorderedSubsurface S` with a closed unit disk, equips it with its compact
connected Hausdorff quotient topology, and proves that it is a topological $2$-manifold without
boundary.

## Main declarations

- `PaperLib.CappedBorderedSurface`: the closed surface $\widehat{P}$ obtained by capping all
  boundary circles of `P` with closed unit disks.
- `PaperLib.CappedBorderedSurface.centers`, `PaperLib.CappedBorderedSurface.centers_def`,
  `PaperLib.CappedBorderedSurface.finite_centers`: the finite set of disk centers in $\widehat{P}$.
- `PaperLib.CappedBorderedSurface.isTopologicalSurface`: $\widehat{P}$ is a compact connected
  topological $2$-manifold without boundary.

## References

- Ian Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106 (1963),
  259–269, DOI: `10.1090/s0002-9947-1963-0143186-0`.
- Béla von Kerékjártó, *Vorlesungen über Topologie*, Springer, Berlin, 1923.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

universe u v

namespace PaperLib

/-! ### 1. Capped Closed Surface Construction -/

namespace CappedConstruction

/-- Connected components of the intrinsic manifold boundary of a compact bordered subsurface `P`. -/
abbrev BndComp {S : Type u} [TopologicalSpace S] (P : CompactBorderedSubsurface S) : Type u :=
  ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)

/-- Chosen circle homeomorphism identifying the unit circle `sphere (0 : ℂ) 1` with the `c`-th
boundary component of `P`. -/
def bndCircleEquiv {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) (c : BndComp P) :
    sphere (0 : ℂ) 1 ≃ₜ ↥((ConnectedComponents.mk : _ → _) ⁻¹' {c}) :=
  Circle.homeomorphSphere.symm.trans
    (Classical.choice (P.connectedComponent_boundary_homeomorph_circle c)).symm

/-- Disjoint union pre-quotient space `↥P.carrier ⊕ (BndComp P × closedBall (0 : ℂ) 1)` before
identifying boundary circles with capping disk boundaries. -/
abbrev CapPre {S : Type u} [TopologicalSpace S] (P : CompactBorderedSubsurface S) : Type u :=
  ↥P.carrier ⊕ (BndComp P × closedBall (0 : ℂ) 1)

/-- Gluing equivalence relation on `CapPre P` identifying each `(c, z)` (`‖z‖ = 1`) with its
image under `bndCircleEquiv P c`. -/
@[expose] def CapRel {S : Type u} [TopologicalSpace S] (P : CompactBorderedSubsurface S) :
    CapPre P → CapPre P → Prop
  | Sum.inl p, Sum.inl q => p = q
  | Sum.inr a, Sum.inr b => a = b
  | Sum.inl p, Sum.inr (c, z) =>
      ∃ hz : z.1 ∈ sphere (0 : ℂ) 1, (bndCircleEquiv P c ⟨z.1, hz⟩).1.1 = p
  | Sum.inr (c, z), Sum.inl p =>
      ∃ hz : z.1 ∈ sphere (0 : ℂ) 1, (bndCircleEquiv P c ⟨z.1, hz⟩).1.1 = p

private lemma capRel_trans_inr {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) {c₁ c₂ : BndComp P} {z₁ z₂ : closedBall (0 : ℂ) 1}
    {p : ↥P.carrier} (h1 : z₁.1 ∈ sphere (0 : ℂ) 1) (hp1 : (bndCircleEquiv P c₁ ⟨z₁.1, h1⟩).1.1 = p)
    (h2 : z₂.1 ∈ sphere (0 : ℂ) 1) (hp2 : (bndCircleEquiv P c₂ ⟨z₂.1, h2⟩).1.1 = p) :
    (c₁, z₁) = (c₂, z₂) := by
  have hmem : (bndCircleEquiv P c₁ ⟨z₁.1, h1⟩).1 = (bndCircleEquiv P c₂ ⟨z₂.1, h2⟩).1 :=
    Subtype.ext (hp1.trans hp2.symm)
  have hc : c₁ = c₂ := by
    have hm1 := (bndCircleEquiv P c₁ ⟨z₁.1, h1⟩).2
    have hm2 := (bndCircleEquiv P c₂ ⟨z₂.1, h2⟩).2
    rw [mem_preimage, mem_singleton_iff] at hm1 hm2
    rw [← hm1, ← hm2, hmem]
  subst hc
  have hz := congrArg Subtype.val ((bndCircleEquiv P c₁).injective (Subtype.ext hmem))
  exact Prod.ext rfl (Subtype.ext hz)

/-- `CapRel P` is an equivalence relation on `CapPre P`. -/
lemma capRel_equivalence {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) : Equivalence (CapRel P) where
  refl x := by cases x <;> rfl
  symm {x y} h := by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  trans {x y z} hxy hyz := by
    cases x with
    | inl px =>
      cases y with
      | inl py => cases z with
        | inl pz => exact hxy.trans hyz
        | inr cz => exact hxy ▸ hyz
      | inr cy => cases z with
        | inl pz =>
          obtain ⟨_, hp1⟩ := hxy; obtain ⟨_, hp2⟩ := hyz
          exact hp1.symm.trans hp2
        | inr cz =>
          have hcz : cy = cz := hyz; subst hcz; exact hxy
    | inr cx =>
      cases y with
      | inl py => cases z with
        | inl pz => exact hyz ▸ hxy
        | inr cz =>
          obtain ⟨h1, hp1⟩ := hxy; obtain ⟨h2, hp2⟩ := hyz
          exact capRel_trans_inr P h1 hp1 h2 hp2
      | inr cy =>
        have hcy : cx = cy := hxy; subst hcy; exact hyz

/-- Setoid on `CapPre P` induced by `CapRel P`. -/
@[expose] def capSetoid {S : Type u} [TopologicalSpace S] (P : CompactBorderedSubsurface S) :
    Setoid (CapPre P) :=
  ⟨CapRel P, capRel_equivalence P⟩

end CappedConstruction

open CappedConstruction

/-- The closed topological surface obtained by capping every boundary circle component of a compact
bordered subsurface `P : CompactBorderedSubsurface S` with a closed unit disk. -/
@[ext]
structure CappedBorderedSurface {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) : Type u where
  mk_ ::
  /-- Underlying quotient class in `Quotient (capSetoid P)`. -/
  toQuot : Quotient (capSetoid P)

namespace CappedBorderedSurface

section BasicTopology

variable {S : Type u} [TopologicalSpace S] (P : CompactBorderedSubsurface S)

instance instTopologicalSpace : TopologicalSpace (CappedBorderedSurface P) :=
  TopologicalSpace.induced CappedBorderedSurface.toQuot inferInstance

/-- Homeomorphism identifying `CappedBorderedSurface P` with `Quotient (capSetoid P)`. -/
def toQuotientEquiv : CappedBorderedSurface P ≃ₜ Quotient (capSetoid P) where
  toFun := CappedBorderedSurface.toQuot
  invFun := CappedBorderedSurface.mk_
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Canonical quotient map `CapPre P → CappedBorderedSurface P`. -/
@[expose] def mk : CapPre P → CappedBorderedSurface P :=
  fun a ↦ ⟨Quotient.mk (capSetoid P) a⟩

lemma mk_surjective : Function.Surjective (mk P) := fun y ↦ by
  obtain ⟨a, ha⟩ := Quotient.exists_rep y.toQuot
  exact ⟨a, CappedBorderedSurface.ext ha⟩

lemma isQuotientMap_mk : IsQuotientMap (mk P) :=
  (toQuotientEquiv P).symm.isQuotientMap.comp isQuotientMap_quotient_mk'

lemma mk_eq_iff {a b : CapPre P} : mk P a = mk P b ↔ CapRel P a b := by
  constructor
  · intro h
    exact (Quotient.eq (r := capSetoid P)).mp (congrArg CappedBorderedSurface.toQuot h)
  · intro h
    exact congrArg CappedBorderedSurface.mk_ ((Quotient.eq (r := capSetoid P)).mpr h)

/-- The finite set of centers of the capping closed disks inside `CappedBorderedSurface P`. -/
@[expose] def centers : Set (CappedBorderedSurface P) :=
  Set.range fun c : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) ↦
    mk P (Sum.inr (c, ⟨0, mem_closedBall_self zero_le_one⟩))

theorem centers_def :
    centers P = Set.range
      fun c : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) ↦
        mk P (Sum.inr (c, ⟨0, mem_closedBall_self zero_le_one⟩)) := by rfl

theorem finite_centers : (centers P).Finite := by
  have : Finite (BndComp P) := P.finite_connectedComponents_boundary
  exact Set.finite_range _

private lemma capPre_compact_t2 [T2Space S] :
    CompactSpace (CapPre P) ∧ T2Space (CapPre P) := by
  have : CompactSpace ↥P.carrier := isCompact_iff_compactSpace.mp P.isCompact
  have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
  have : DiscreteTopology (BndComp P) :=
    inferInstanceAs (DiscreteTopology (ConnectedComponents _))
  have : Finite (BndComp P) := P.finite_connectedComponents_boundary
  have : CompactSpace (BndComp P) := Finite.compactSpace
  have : T2Space (BndComp P) := DiscreteTopology.toT2Space
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact ⟨inferInstance, inferInstance⟩

instance instCompactSpace [T2Space S] : CompactSpace (CappedBorderedSurface P) :=
  have := (capPre_compact_t2 P).1
  (mk_surjective P).compactSpace (isQuotientMap_mk P).continuous

instance instConnectedSpace : ConnectedSpace (CappedBorderedSurface P) := by
  rw [connectedSpace_iff_univ]
  let base : CappedBorderedSurface P := mk P (Sum.inl ⟨P.nonempty.some, P.nonempty.some_mem⟩)
  refine ⟨⟨base, mem_univ _⟩, ?_⟩
  let A_P : Set (CappedBorderedSurface P) := (fun p : ↥P.carrier ↦ mk P (Sum.inl p)) '' Set.univ
  have : ConnectedSpace ↥P.carrier := isConnected_iff_connectedSpace.mp P.isConnected
  have hAP_conn : IsConnected A_P :=
    isConnected_univ.image _ ((isQuotientMap_mk P).continuous.comp continuous_inl).continuousOn
  have hbase_AP : base ∈ A_P := ⟨⟨P.nonempty.some, P.nonempty.some_mem⟩, mem_univ _, rfl⟩
  let A_c : BndComp P → Set (CappedBorderedSurface P) := fun c ↦
    (fun z : closedBall (0 : ℂ) 1 ↦ mk P (Sum.inr (c, z))) '' Set.univ
  have hAc_conn : ∀ c, IsConnected (A_c c) := fun c ↦ by
    have : ConnectedSpace ↥(closedBall (0 : ℂ) 1) :=
      isConnected_iff_connectedSpace.mp
        ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.mpr zero_le_one))
    exact isConnected_univ.image _
      ((isQuotientMap_mk P).continuous.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id))).continuousOn
  have hAc_meet : ∀ c, (A_P ∩ A_c c).Nonempty := fun c ↦ by
    let z₁ : sphere (0 : ℂ) 1 := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
    refine ⟨mk P (Sum.inr (c, ⟨1, sphere_subset_closedBall z₁.2⟩)), ?_,
      ⟨⟨1, sphere_subset_closedBall z₁.2⟩, mem_univ _, rfl⟩⟩
    refine ⟨(bndCircleEquiv P c z₁).1.1, mem_univ _, ?_⟩
    rw [mk_eq_iff]
    exact ⟨z₁.2, rfl⟩
  have huniv_eq : (Set.univ : Set (CappedBorderedSurface P)) =
      ⋃₀ ((fun c ↦ A_P ∪ A_c c) '' Set.univ ∪ {A_P}) := by
    ext y; simp only [mem_univ, mem_sUnion, mem_union, mem_image, mem_singleton_iff, true_iff]
    obtain ⟨x, rfl⟩ := mk_surjective P y
    rcases x with p | ⟨c, z⟩
    · exact ⟨A_P, Or.inr rfl, p, mem_univ _, rfl⟩
    · exact ⟨A_P ∪ A_c c, Or.inl ⟨c, trivial, rfl⟩, Or.inr ⟨z, mem_univ _, rfl⟩⟩
  rw [huniv_eq]
  refine isPreconnected_sUnion base _ ?_ ?_
  · rintro _ (⟨c, -, rfl⟩ | rfl)
    · exact Or.inl hbase_AP
    · exact hbase_AP
  · rintro _ (⟨c, -, rfl⟩ | rfl)
    · exact hAP_conn.isPreconnected.union' (hAc_meet c) (hAc_conn c).isPreconnected
    · exact hAP_conn.isPreconnected

private lemma isClosedMap_mk [T2Space S] : IsClosedMap (mk P) := by
  have : CompactSpace (CapPre P) := (capPre_compact_t2 P).1
  have : T2Space (CapPre P) := (capPre_compact_t2 P).2
  have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
  have : DiscreteTopology (BndComp P) :=
    inferInstanceAs (DiscreteTopology (ConnectedComponents _))
  have : Finite (BndComp P) := P.finite_connectedComponents_boundary
  intro K hK
  rw [← isOpen_compl_iff, ← (isQuotientMap_mk P).isOpen_preimage, preimage_compl, isOpen_compl_iff]
  have hpre_eq : mk P ⁻¹' (mk P '' K) =
      K ∪
        (Sum.inl '' (⋃ c : BndComp P,
          (fun w : sphere (0 : ℂ) 1 ↦ (bndCircleEquiv P c w).1.1) ''
            {w : sphere (0 : ℂ) 1 | Sum.inr (c, ⟨w.1, sphere_subset_closedBall w.2⟩) ∈ K})) ∪
        (Sum.inr '' (⋃ c : BndComp P,
          (fun w : sphere (0 : ℂ) 1 ↦
            (c, (⟨w.1, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1))) ''
            {w : sphere (0 : ℂ) 1 | Sum.inl (bndCircleEquiv P c w).1.1 ∈ K})) := by
    ext a; constructor
    · rintro ⟨b, hbK, hab⟩
      rw [mk_eq_iff] at hab
      rcases b with pb | ⟨cb, zb⟩ <;> rcases a with pa | ⟨ca, za⟩
      · change pb = pa at hab; subst hab; exact Or.inl (Or.inl hbK)
      · obtain ⟨hz, hpa⟩ := hab
        refine Or.inr ⟨(ca, za), mem_iUnion.mpr ⟨ca, ⟨⟨za.1, hz⟩, ?_,
          Prod.ext rfl (Subtype.ext rfl)⟩⟩, rfl⟩
        change Sum.inl (bndCircleEquiv P ca ⟨za.1, hz⟩).1.1 ∈ K
        rw [hpa]; exact hbK
      · obtain ⟨hz, hpb⟩ := hab
        exact Or.inl (Or.inr ⟨pa, mem_iUnion.mpr ⟨cb, ⟨⟨zb.1, hz⟩, hbK, hpb⟩⟩, rfl⟩)
      · change (cb, zb) = (ca, za) at hab; cases hab; exact Or.inl (Or.inl hbK)
    · rintro ((haK | ⟨pa, ha_u, rfl⟩) | ⟨⟨ca, za⟩, ha_u, rfl⟩)
      · exact ⟨a, haK, rfl⟩
      · obtain ⟨c, w, hwK, rfl⟩ := mem_iUnion.mp ha_u
        exact ⟨Sum.inr (c, ⟨w.1, sphere_subset_closedBall w.2⟩), hwK,
          (mk_eq_iff P).mpr ⟨w.2, rfl⟩⟩
      · obtain ⟨c, w, hwK, heq⟩ := mem_iUnion.mp ha_u
        have h1 : c = ca := congrArg Prod.fst heq
        have h2 : (⟨w.1, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1) = za :=
          congrArg Prod.snd heq
        subst h1; rw [← h2]
        exact ⟨Sum.inl (bndCircleEquiv P c w).1.1, hwK, (mk_eq_iff P).mpr ⟨w.2, rfl⟩⟩
  rw [hpre_eq]
  refine (hK.union ?_).union ?_
  · have hcomp : IsCompact (⋃ c : BndComp P,
        (fun w : sphere (0 : ℂ) 1 ↦ (bndCircleEquiv P c w).1.1) ''
          {w : sphere (0 : ℂ) 1 | Sum.inr (c, ⟨w.1, sphere_subset_closedBall w.2⟩) ∈ K}) := by
      refine isCompact_iUnion fun c ↦ ?_
      have hcl : IsClosed {w : sphere (0 : ℂ) 1 |
          Sum.inr (c, ⟨w.1, sphere_subset_closedBall w.2⟩) ∈ K} :=
        hK.preimage (continuous_inr.comp (continuous_const.prodMk
          (Continuous.subtype_mk continuous_subtype_val _)))
      exact hcl.isCompact.image (continuous_subtype_val.comp
        (continuous_subtype_val.comp (bndCircleEquiv P c).continuous))
    exact IsClosedEmbedding.inl.isClosedMap _ hcomp.isClosed
  · have hcomp : IsCompact (⋃ c : BndComp P,
        (fun w : sphere (0 : ℂ) 1 ↦
          (c, (⟨w.1, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1))) ''
          {w : sphere (0 : ℂ) 1 | Sum.inl (bndCircleEquiv P c w).1.1 ∈ K}) := by
      refine isCompact_iUnion fun c ↦ ?_
      have hcl : IsClosed {w : sphere (0 : ℂ) 1 |
          Sum.inl (bndCircleEquiv P c w).1.1 ∈ K} :=
        hK.preimage (continuous_inl.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp (bndCircleEquiv P c).continuous)))
      exact hcl.isCompact.image (continuous_const.prodMk
        (Continuous.subtype_mk continuous_subtype_val _))
    exact IsClosedEmbedding.inr.isClosedMap _ hcomp.isClosed

instance instT2Space [T2Space S] : T2Space (CappedBorderedSurface P) := by
  have : CompactSpace (CapPre P) := (capPre_compact_t2 P).1
  have : T2Space (CapPre P) := (capPre_compact_t2 P).2
  have : NormalSpace (CapPre P) := T4Space.toNormalSpace
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨ax, rfl⟩ := mk_surjective P x
  obtain ⟨ay, rfl⟩ := mk_surjective P y
  have hsx : IsClosed ({mk P ax} : Set (CappedBorderedSurface P)) := by
    rw [← image_singleton]; exact isClosedMap_mk P _ isClosed_singleton
  have hsy : IsClosed ({mk P ay} : Set (CappedBorderedSurface P)) := by
    rw [← image_singleton]; exact isClosedMap_mk P _ isClosed_singleton
  have hcl_x : IsClosed (mk P ⁻¹' {mk P ax}) := hsx.preimage (isQuotientMap_mk P).continuous
  have hcl_y : IsClosed (mk P ⁻¹' {mk P ay}) := hsy.preimage (isQuotientMap_mk P).continuous
  have hdisj : Disjoint (mk P ⁻¹' {mk P ax}) (mk P ⁻¹' {mk P ay}) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hxy (hx.symm.trans hy)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := normal_separation hcl_x hcl_y hdisj
  refine ⟨(mk P '' Uᶜ)ᶜ, (mk P '' Vᶜ)ᶜ, (isClosedMap_mk P _ hUo.isClosed_compl).isOpen_compl,
    (isClosedMap_mk P _ hVo.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, haU, haeq⟩; exact haU (hxU (show a ∈ mk P ⁻¹' {mk P ax} from haeq))
  · rintro ⟨a, haV, haeq⟩; exact haV (hyV (show a ∈ mk P ⁻¹' {mk P ay} from haeq))
  · rw [Set.disjoint_left]
    intro z hzU hzV
    obtain ⟨a, rfl⟩ := mk_surjective P z
    exact Set.disjoint_left.mp hUV
      (by_contra fun ha ↦ hzU ⟨a, ha, rfl⟩) (by_contra fun ha ↦ hzV ⟨a, ha, rfl⟩)

lemma isQuotientMap_restrict_of_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : IsQuotientMap q) {U : Set Y} (hU : IsOpen (q ⁻¹' U)) :
    IsQuotientMap (fun x : ↥(q ⁻¹' U) ↦ (⟨q x.1, x.2⟩ : U)) := by
  classical
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ by
    rw [isOpen_coinduced]
    refine ⟨fun hs ↦ hs.preimage ((hq.continuous.comp continuous_subtype_val).subtype_mk _),
      fun hs ↦ ?_⟩
    have h_pre : q ⁻¹' (Subtype.val '' s) =
        Subtype.val '' ((fun x : ↥(q ⁻¹' U) ↦ (⟨q x.1, x.2⟩ : U)) ⁻¹' s) := by
      ext a; constructor
      · rintro ⟨y, hys, hy_eq⟩
        have haU : q a ∈ U := hy_eq ▸ y.2
        refine ⟨⟨a, haU⟩, ?_, rfl⟩
        have hy' : (⟨q a, haU⟩ : U) = y := Subtype.ext hy_eq.symm
        change (⟨q a, haU⟩ : U) ∈ s; rw [hy']; exact hys
      · rintro ⟨⟨a', ha'⟩, ha's, rfl⟩; exact ⟨⟨q a', ha'⟩, ha's, rfl⟩
    have h_img_open : IsOpen (Subtype.val '' s) := by
      rw [← hq.isOpen_preimage, h_pre]
      exact (IsOpen.isOpenEmbedding_subtypeVal hU).isOpenMap _ hs
    simpa [Subtype.coe_preimage_self] using
      h_img_open.preimage (continuous_subtype_val : Continuous (Subtype.val : U → Y))⟩, fun y ↦ ?_⟩
  exact ⟨⟨(hq.surjective y.1).choose,
    by rw [mem_preimage, (hq.surjective y.1).choose_spec]; exact y.2⟩,
    Subtype.ext (hq.surjective y.1).choose_spec⟩

private def openPartialHomeomorphOfOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (e : ↥U ≃ₜ ↥W) (x₀ : X) : OpenPartialHomeomorph X (ℝ × ℝ) := by
  classical
  exact
    { toFun := fun x ↦ if hx : x ∈ U then (e ⟨x, hx⟩).1 else (0, 0)
      invFun := fun p ↦ if hp : p ∈ W then (e.symm ⟨p, hp⟩).1 else x₀
      source := U
      target := W
      map_source' := fun x hx ↦ by simp [hx]
      map_target' := fun p hp ↦ by simp [hp]
      left_inv' := fun x hx ↦ by
        have he : (e ⟨x, hx⟩).1 ∈ W := (e ⟨x, hx⟩).2
        simp only [hx, he, ↓reduceDIte]
        exact congrArg Subtype.val (e.left_inv ⟨x, hx⟩)
      right_inv' := fun p hp ↦ by
        have he : (e.symm ⟨p, hp⟩).1 ∈ U := (e.symm ⟨p, hp⟩).2
        simp only [hp, he, ↓reduceDIte]
        exact congrArg Subtype.val (e.right_inv ⟨p, hp⟩)
      open_source := hU
      open_target := hW
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp e.continuous).congr fun x ↦ by
          dsimp [Set.domRestrict]; simp [x.2]
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp e.symm.continuous).congr fun p ↦ by
          dsimp [Set.domRestrict]; simp [p.2] }

private lemma secondCountable_of_finite_open_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUcov : (⋃ i, U i) = Set.univ) (hUsc : ∀ i, SecondCountableTopology ↥(U i)) :
    SecondCountableTopology X := by
  classical
  choose B hB_cnt _ hB_bas using fun i ↦ @TopologicalSpace.exists_countable_basis ↥(U i) _ (hUsc i)
  let B_all : Set (Set X) := ⋃ i : ι, (fun s : Set ↥(U i) ↦ Subtype.val '' s) '' B i
  refine ⟨⟨B_all, countable_iUnion fun i ↦ (hB_cnt i).image _, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · intro t ht
    rw [mem_iUnion] at ht
    obtain ⟨i, s, hs, rfl⟩ := ht
    exact (IsOpen.isOpenEmbedding_subtypeVal (hUo i)).isOpenMap _ ((hB_bas i).isOpen hs)
  · intro x V hxV hVo
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov.symm ▸ mem_univ x)
    obtain ⟨s, hsB, hxs, hsV⟩ :=
      (hB_bas i).isOpen_iff.mp (hVo.preimage continuous_subtype_val) ⟨x, hxi⟩ hxV
    refine ⟨Subtype.val '' s, mem_iUnion.mpr ⟨i, s, hsB, rfl⟩, ⟨⟨x, hxi⟩, hxs, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩; exact hsV hu

/-- Open image of `interior P.carrier` inside `CappedBorderedSurface P`. -/
@[expose] def openInt : Set (CappedBorderedSurface P) :=
  mk P '' (Sum.inl '' (Subtype.val ⁻¹' interior P.carrier))

lemma preimage_openInt (hS : _root_.IsTopologicalSurface S) :
    mk P ⁻¹' openInt P = Sum.inl '' (Subtype.val ⁻¹' interior P.carrier) := by
  ext a; constructor
  · rintro ⟨b, ⟨pb, hpb, rfl⟩, hab⟩
    rw [mk_eq_iff] at hab
    rcases a with pa | ⟨ca, za⟩
    · change pb = pa at hab; subst hab; exact ⟨pb, hpb, rfl⟩
    · obtain ⟨hz, hpa⟩ := hab
      exfalso
      have hb_bd := (bndCircleEquiv P ca ⟨za.1, hz⟩).1.2
      rw [hpa] at hb_bd
      exact (CompactBorderedSubsurface.notMem_manifoldBoundary2_iff_mem_interior
        hS P.isSurfaceWithBoundary pb.2 |>.mpr hpb) hb_bd
  · rintro ⟨pa, hpa, rfl⟩; exact ⟨Sum.inl pa, ⟨pa, hpa, rfl⟩, rfl⟩

lemma isOpen_openInt (hS : _root_.IsTopologicalSurface S) : IsOpen (openInt P) := by
  rw [← (isQuotientMap_mk P).isOpen_preimage, preimage_openInt P hS]
  exact isOpenMap_inl _ (isOpen_interior.preimage continuous_subtype_val)

/-- Homeomorphism identifying `interior P.carrier` with `openInt P`. -/
def homeomorphOpenInt (hS : _root_.IsTopologicalSurface S) :
    ↥(interior P.carrier) ≃ₜ ↥(openInt P) := by
  classical
  let f : ↥(interior P.carrier) → ↥(openInt P) := fun x ↦
    ⟨mk P (Sum.inl ⟨x.1, interior_subset x.2⟩),
     ⟨Sum.inl ⟨x.1, interior_subset x.2⟩, ⟨⟨x.1, interior_subset x.2⟩, x.2, rfl⟩, rfl⟩⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have hmk := congrArg Subtype.val h
    rw [mk_eq_iff] at hmk
    have hpair : (⟨x₁.1, interior_subset x₁.2⟩ : ↥P.carrier) = ⟨x₂.1, interior_subset x₂.2⟩ := hmk
    exact Subtype.ext (congrArg (Subtype.val : ↥P.carrier → S) hpair)
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨_, ⟨p, hp, rfl⟩, hy⟩ := y.2
    exact ⟨⟨p.1, hp⟩, Subtype.ext hy⟩
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact ((isQuotientMap_mk P).continuous.comp
      (continuous_inl.comp (Continuous.subtype_mk continuous_subtype_val _))).subtype_mk _
  · have hpre_open : IsOpen (mk P ⁻¹' openInt P) :=
      (isOpen_openInt P hS).preimage (isQuotientMap_mk P).continuous
    let q_res := fun a : ↥(mk P ⁻¹' openInt P) ↦ (⟨mk P a.1, a.2⟩ : ↥(openInt P))
    have hq_res : IsQuotientMap q_res :=
      isQuotientMap_restrict_of_isOpen (isQuotientMap_mk P) hpre_open
    rw [hq_res.continuous_iff]
    refine ((Continuous.sumElim continuous_subtype_val
        (continuous_const (y := P.nonempty.some))).comp
      continuous_subtype_val).subtype_mk (fun a ↦ by
        obtain ⟨p, hp, hpa⟩ := (preimage_openInt P hS).subset a.2
        simp only [Function.comp_apply, ← hpa, Sum.elim_inl]; exact hp) |>.congr fun a ↦ ?_
    apply Subtype.ext
    obtain ⟨p, hp, hpa⟩ := (preimage_openInt P hS).subset a.2
    have h_eq : q_res a = f ⟨p.1, hp⟩ := Subtype.ext (congrArg (mk P) hpa.symm)
    change _ = (e.symm (q_res a)).1
    rw [h_eq, show f ⟨p.1, hp⟩ = e ⟨p.1, hp⟩ from rfl, e.symm_apply_apply]
    simp [← hpa]

private def openDisk (c : BndComp P) : Set (CappedBorderedSurface P) :=
  mk P '' (Sum.inr '' (({c} : Set (BndComp P)) ×ˢ
    {z : closedBall (0 : ℂ) 1 | z.1 ∈ ball (0 : ℂ) 1}))

private lemma preimage_openDisk (c : BndComp P) :
    mk P ⁻¹' openDisk P c = Sum.inr '' (({c} : Set (BndComp P)) ×ˢ
      {z : closedBall (0 : ℂ) 1 | z.1 ∈ ball (0 : ℂ) 1}) := by
  ext a; constructor
  · rintro ⟨b, ⟨⟨cb, zb⟩, ⟨rfl, hzb⟩, rfl⟩, hab⟩
    rw [mk_eq_iff] at hab
    rcases a with pa | ⟨ca, za⟩
    · obtain ⟨hz, -⟩ := hab
      exfalso
      have h1 := mem_sphere_zero_iff_norm.mp hz
      have h2 := mem_ball_zero_iff.mp hzb
      linarith
    · have hpair : (cb, zb) = (ca, za) := hab
      have h1 : cb = ca := congrArg Prod.fst hpair
      have h2 : zb = za := congrArg Prod.snd hpair
      cases h1; cases h2
      exact ⟨(cb, zb), ⟨rfl, hzb⟩, rfl⟩
  · rintro ⟨⟨ca, za⟩, hmem, rfl⟩; exact ⟨Sum.inr (ca, za), ⟨(ca, za), hmem, rfl⟩, rfl⟩

private lemma isOpen_openDisk (c : BndComp P) : IsOpen (openDisk P c) := by
  have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
  have : DiscreteTopology (BndComp P) := inferInstanceAs (DiscreteTopology (ConnectedComponents _))
  rw [← (isQuotientMap_mk P).isOpen_preimage, preimage_openDisk P c]
  exact isOpenMap_inr _ ((isOpen_discrete _).prod (isOpen_ball.preimage continuous_subtype_val))

private def homeomorphOpenDisk (c : BndComp P) : ball (0 : ℂ) 1 ≃ₜ ↥(openDisk P c) := by
  classical
  let f : ball (0 : ℂ) 1 → ↥(openDisk P c) := fun z ↦
    ⟨mk P (Sum.inr (c, ⟨z.1, ball_subset_closedBall z.2⟩)),
     ⟨Sum.inr (c, ⟨z.1, ball_subset_closedBall z.2⟩),
      ⟨(c, ⟨z.1, ball_subset_closedBall z.2⟩), ⟨rfl, z.2⟩, rfl⟩, rfl⟩⟩
  have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ by
    have hmk := congrArg Subtype.val h
    rw [mk_eq_iff] at hmk
    have hpair : (c, (⟨z₁.1, ball_subset_closedBall z₁.2⟩ : closedBall (0 : ℂ) 1)) =
        (c, ⟨z₂.1, ball_subset_closedBall z₂.2⟩) := hmk
    exact Subtype.ext (congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) (congrArg Prod.snd hpair))
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨_, ⟨⟨_, z⟩, ⟨rfl, hz⟩, rfl⟩, hy⟩ := y.2
    exact ⟨⟨z.1, hz⟩, Subtype.ext hy⟩
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact ((isQuotientMap_mk P).continuous.comp (continuous_inr.comp
      (continuous_const.prodMk (Continuous.subtype_mk continuous_subtype_val _)))).subtype_mk _
  · have hpre_open : IsOpen (mk P ⁻¹' openDisk P c) :=
      (isOpen_openDisk P c).preimage (isQuotientMap_mk P).continuous
    let q_res := fun a : ↥(mk P ⁻¹' openDisk P c) ↦ (⟨mk P a.1, a.2⟩ : ↥(openDisk P c))
    have hq_res : IsQuotientMap q_res :=
      isQuotientMap_restrict_of_isOpen (isQuotientMap_mk P) hpre_open
    rw [hq_res.continuous_iff]
    refine ((Continuous.sumElim (continuous_const (y := (0 : ℂ)))
      (continuous_subtype_val.comp continuous_snd)).comp continuous_subtype_val).subtype_mk
      (fun a ↦ by
        obtain ⟨⟨_, z⟩, ⟨-, hz⟩, hza⟩ := (preimage_openDisk P c).subset a.2
        simp only [Function.comp_apply, ← hza, Sum.elim_inr]
        exact hz) |>.congr fun a ↦ ?_
    apply Subtype.ext
    obtain ⟨⟨_, z⟩, ⟨rfl, hz⟩, hza⟩ := (preimage_openDisk P c).subset a.2
    have h_eq : q_res a = f ⟨z.1, hz⟩ := Subtype.ext (congrArg (mk P) hza.symm)
    change _ = (e.symm (q_res a)).1
    rw [h_eq, show f ⟨z.1, hz⟩ = e ⟨z.1, hz⟩ from rfl, e.symm_apply_apply]
    simp [← hza]

/-- Preimage of the open bicollar neighborhood `openCol P col c` inside `CapPre P`. -/
@[expose] def preCol
    (col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier)
    (c : BndComp P) : Set (CapPre P) :=
  Sum.inl '' (col '' (((ConnectedComponents.mk : _ → _) ⁻¹' {c}) ×ˢ Set.univ)) ∪
    Sum.inr '' (({c} : Set (BndComp P)) ×ˢ {z : closedBall (0 : ℂ) 1 | 0 < ‖(z : ℂ)‖})

/-- Open bicollar neighborhood around the `c`-th boundary circle inside
`CappedBorderedSurface P`. -/
@[expose] def openCol
    (col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier)
    (c : BndComp P) : Set (CappedBorderedSurface P) :=
  mk P '' preCol P col c

lemma preimage_openCol
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) :
    mk P ⁻¹' openCol P col c = preCol P col c := by
  ext a; constructor
  · rintro ⟨b, hb, hab⟩
    rw [mk_eq_iff] at hab
    rcases hb with ⟨pb, ⟨⟨bx, t⟩, ⟨hbx, -⟩, rfl⟩, rfl⟩ | ⟨⟨cb, zb⟩, ⟨rfl, hzb⟩, rfl⟩
    · rcases a with pa | ⟨ca, za⟩
      · change col (bx, t) = pa at hab; subst hab
        exact Or.inl ⟨col (bx, t), ⟨(bx, t), ⟨hbx, mem_univ _⟩, rfl⟩, rfl⟩
      · obtain ⟨hz, hpa⟩ := hab
        have hbd : col (bx, t) ∈ TopologicalSpace.manifoldBoundary2 ↥P.carrier := by
          rw [← hpa]; exact (bndCircleEquiv P ca ⟨za.1, hz⟩).1.2
        have ht0 : (t : ℝ) = 0 := by
          by_contra hne
          exact hcol_nbd bx t (lt_of_le_of_ne t.2.1 (Ne.symm hne)) hbd
        have hteq : t = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext ht0
        rw [hteq, hcol_zero bx] at hpa
        have hmk : (bndCircleEquiv P ca ⟨za.1, hz⟩).1 = bx := Subtype.ext hpa
        have hca : ca = c := by
          rw [← (bndCircleEquiv P ca ⟨za.1, hz⟩).2, hmk]; exact hbx
        subst hca
        refine Or.inr ⟨(ca, za), ⟨rfl, ?_⟩, rfl⟩
        change 0 < ‖(za : ℂ)‖; rw [mem_sphere_zero_iff_norm.mp hz]; exact zero_lt_one
    · rcases a with pa | ⟨ca, za⟩
      · obtain ⟨hz, hpa⟩ := hab; subst hpa
        refine Or.inl ⟨_, ⟨((bndCircleEquiv P cb ⟨zb.1, hz⟩).1, ⟨0, le_rfl, zero_lt_one⟩),
          ⟨(bndCircleEquiv P cb ⟨zb.1, hz⟩).2, mem_univ _⟩, rfl⟩, ?_⟩
        rw [hcol_zero]
      · have hpair : (cb, zb) = (ca, za) := hab
        have h1 : cb = ca := congrArg Prod.fst hpair
        have h2 : zb = za := congrArg Prod.snd hpair
        cases h1; cases h2
        exact Or.inr ⟨(cb, zb), ⟨rfl, hzb⟩, rfl⟩
  · intro ha; exact ⟨a, ha, rfl⟩

lemma isOpen_openCol
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) :
    IsOpen (openCol P col c) := by
  have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
  have : DiscreteTopology (BndComp P) := inferInstanceAs (DiscreteTopology (ConnectedComponents _))
  rw [← (isQuotientMap_mk P).isOpen_preimage, preimage_openCol P hcol_zero hcol_nbd c]
  refine (isOpenMap_inl _ (hcol_emb.isOpenMap _ ?_)).union (isOpenMap_inr _ ?_)
  · exact ((isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe).prod isOpen_univ
  · exact (isOpen_discrete _).prod
      ((isOpen_lt continuous_const continuous_norm).preimage continuous_subtype_val)

/-- Bicollar homeomorphism identifying `Circle × Ioo (-1) 1` with `openCol P col c`. -/
noncomputable def homeomorphOpenCol
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) :
    Circle × Set.Ioo (-1 : ℝ) 1 ≃ₜ ↥(openCol P col c) := by
  classical
  let fwd : Circle × Set.Ioo (-1 : ℝ) 1 → ↥(openCol P col c) := fun p ↦
    if ht : 0 ≤ (p.2 : ℝ) then
      ⟨mk P (Sum.inl (col ((bndCircleEquiv P c (Circle.homeomorphSphere p.1)).1,
        ⟨p.2.1, ht, p.2.2.2⟩))),
       ⟨Sum.inl _, Or.inl ⟨_, ⟨(_, _), ⟨(bndCircleEquiv P c (Circle.homeomorphSphere p.1)).2,
         mem_univ _⟩, rfl⟩, rfl⟩, rfl⟩⟩
    else
      ⟨mk P (Sum.inr (c, ⟨(1 + p.2.1) • (Circle.homeomorphSphere p.1 : ℂ),
        mem_closedBall_zero_iff.mpr (by
          have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
            mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.2.1]), hs, mul_one]
          linarith)⟩)),
       ⟨Sum.inr _, Or.inr ⟨(_, _), ⟨rfl, by
        have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
        change 0 < ‖(1 + p.2.1) • (Circle.homeomorphSphere p.1 : ℂ)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.2.1]), hs, mul_one]
        linarith [p.2.2.1]⟩, rfl⟩, rfl⟩⟩
  have hfwd_inj : Function.Injective fwd := fun p₁ p₂ heq ↦ by
    have hmk := congrArg Subtype.val heq
    by_cases h1 : 0 ≤ (p₁.2 : ℝ) <;> by_cases h2 : 0 ≤ (p₂.2 : ℝ)
    · simp only [fwd, h1, h2, ↓reduceDIte] at hmk
      rw [mk_eq_iff] at hmk
      have hcol := hcol_emb.injective (show col _ = col _ from hmk)
      have hu := Circle.homeomorphSphere.injective <|
        (bndCircleEquiv P c).injective <| Subtype.ext (congrArg Prod.fst hcol)
      exact Prod.ext hu (Subtype.ext (congrArg (fun x ↦ (x.2 : ℝ)) hcol))
    · simp only [fwd, h1, h2, ↓reduceDIte] at hmk; rw [mk_eq_iff] at hmk
      obtain ⟨hz, -⟩ := hmk
      have hs : ‖(Circle.homeomorphSphere p₂.1 : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p₂.1).2
      have hnorm := mem_sphere_zero_iff_norm.mp hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p₂.2.2.1]), hs, mul_one] at hnorm
      exfalso; linarith
    · simp only [fwd, h1, h2, ↓reduceDIte] at hmk; rw [mk_eq_iff] at hmk
      obtain ⟨hz, -⟩ := hmk
      have hs : ‖(Circle.homeomorphSphere p₁.1 : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p₁.1).2
      have hnorm := mem_sphere_zero_iff_norm.mp hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p₁.2.2.1]), hs, mul_one] at hnorm
      exfalso; linarith
    · simp only [fwd, h1, h2, ↓reduceDIte] at hmk; rw [mk_eq_iff] at hmk
      have hpair : (c, (⟨(1 + p₁.2.1) • (Circle.homeomorphSphere p₁.1 : ℂ), _⟩ :
          closedBall (0 : ℂ) 1)) =
          (c, ⟨(1 + p₂.2.1) • (Circle.homeomorphSphere p₂.1 : ℂ), _⟩) := hmk
      have hz_eq : (1 + p₁.2.1) • (Circle.homeomorphSphere p₁.1 : ℂ) =
          (1 + p₂.2.1) • (Circle.homeomorphSphere p₂.1 : ℂ) :=
        congrArg Subtype.val (congrArg Prod.snd hpair)
      have hs₁ : ‖(Circle.homeomorphSphere p₁.1 : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p₁.1).2
      have hs₂ : ‖(Circle.homeomorphSphere p₂.1 : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p₂.1).2
      have hn : 1 + p₁.2.1 = 1 + p₂.2.1 := by
        have h := congrArg norm hz_eq
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith [p₁.2.2.1]), abs_of_pos (by linarith [p₂.2.2.1]),
          hs₁, hs₂, mul_one, mul_one] at h
        exact h
      have hpos : (0 : ℝ) < 1 + p₁.2.1 := by linarith [p₁.2.2.1]
      have hw : (Circle.homeomorphSphere p₁.1 : ℂ) = (Circle.homeomorphSphere p₂.1 : ℂ) := by
        have h1' := congrArg ((1 + p₁.2.1)⁻¹ • ·) hz_eq
        rw [← hn, smul_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, one_smul] at h1'
        exact h1'
      exact Prod.ext (Circle.homeomorphSphere.injective (Subtype.ext hw))
        (Subtype.ext (by linarith))
  have hfwd_surj : Function.Surjective fwd := fun y ↦ by
    obtain ⟨a, ha, hy⟩ := y.2
    rcases ha with ⟨pb, ⟨⟨bx, t⟩, ⟨hbx, -⟩, rfl⟩, rfl⟩ | ⟨⟨cb, zb⟩, ⟨rfl, hzb⟩, rfl⟩
    · refine ⟨(Circle.homeomorphSphere.symm ((bndCircleEquiv P c).symm ⟨bx, hbx⟩),
        ⟨t.1, by linarith [t.2.1], t.2.2⟩), Subtype.ext ?_⟩
      simp only [fwd, t.2.1, ↓reduceDIte, ← hy]; congr 3; simp
    · have hzb' : 0 < ‖(zb : ℂ)‖ := hzb
      let w : sphere (0 : ℂ) 1 := ⟨(‖(zb : ℂ)‖⁻¹ : ℝ) • (zb : ℂ),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzb'),
            inv_mul_cancel₀ hzb'.ne'])⟩
      let t : Set.Ioo (-1 : ℝ) 1 := ⟨‖(zb : ℂ)‖ - 1, by
        have hle : ‖(zb : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp zb.2
        constructor <;> linarith⟩
      refine ⟨(Circle.homeomorphSphere.symm w, t), Subtype.ext ?_⟩
      by_cases ht0 : 0 ≤ (t : ℝ)
      · have hnorm1 : ‖(zb : ℂ)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp zb.2)
            (by change 0 ≤ ‖(zb : ℂ)‖ - 1 at ht0; linarith)
        simp only [fwd, ht0, ↓reduceDIte, ← hy]
        have hteq : (⟨t.1, ht0, t.2.2⟩ : Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
          Subtype.ext (by simp [t, hnorm1])
        rw [hteq, hcol_zero, mk_eq_iff]
        refine ⟨mem_sphere_zero_iff_norm.mpr hnorm1, ?_⟩
        rw [Circle.homeomorphSphere.apply_symm_apply]
        exact congrArg (fun q : ↥((ConnectedComponents.mk : _ → _) ⁻¹' {cb}) ↦ q.1.1)
          (congrArg (bndCircleEquiv P cb) (Subtype.ext (by simp [w, hnorm1])))
      · simp only [fwd, ht0, ↓reduceDIte, ← hy]; congr 3; apply Subtype.ext
        have hsp : (Circle.homeomorphSphere (Circle.homeomorphSphere.symm w) : ℂ) = w.1 :=
          congrArg Subtype.val (Circle.homeomorphSphere.apply_symm_apply w)
        change (1 + (‖(zb : ℂ)‖ - 1)) •
          (Circle.homeomorphSphere (Circle.homeomorphSphere.symm w) : ℂ) = (zb : ℂ)
        rw [hsp]
        change (1 + (‖(zb : ℂ)‖ - 1)) • ((‖(zb : ℂ)‖⁻¹ : ℝ) • (zb : ℂ)) = (zb : ℂ)
        rw [show 1 + (‖(zb : ℂ)‖ - 1) = ‖(zb : ℂ)‖ by ring, smul_smul,
          mul_inv_cancel₀ hzb'.ne', one_smul]
  let e := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · let Apos : Set (Circle × Set.Ioo (-1 : ℝ) 1) := {p | 0 ≤ (p.2 : ℝ)}
    let Aneg : Set (Circle × Set.Ioo (-1 : ℝ) 1) := {p | (p.2 : ℝ) ≤ 0}
    have huniv : Apos ∪ Aneg = Set.univ := by
      ext p; simp only [mem_union, mem_univ, iff_true, Apos, Aneg, mem_ofPred_eq]
      exact le_total _ _
    let fpos : Circle × Set.Ioo (-1 : ℝ) 1 → ↥(openCol P col c) := fun p ↦
      ⟨mk P (Sum.inl (col ((bndCircleEquiv P c (Circle.homeomorphSphere p.1)).1,
        ⟨max p.2.1 0, le_max_right _ _, max_lt p.2.2.2 zero_lt_one⟩))),
       ⟨Sum.inl _, Or.inl ⟨_, ⟨(_, _), ⟨(bndCircleEquiv P c (Circle.homeomorphSphere p.1)).2,
         mem_univ _⟩, rfl⟩, rfl⟩, rfl⟩⟩
    let fneg : Circle × Set.Ioo (-1 : ℝ) 1 → ↥(openCol P col c) := fun p ↦
      ⟨mk P (Sum.inr (c, ⟨min (1 + p.2.1) 1 • (Circle.homeomorphSphere p.1 : ℂ),
        mem_closedBall_zero_iff.mpr (by
          have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
            mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (le_min (by linarith [p.2.2.1]) zero_le_one), hs, mul_one]
          exact min_le_right _ _)⟩)),
       ⟨Sum.inr _, Or.inr ⟨(_, _), ⟨rfl, by
        have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
        change 0 < ‖min (1 + p.2.1) 1 • (Circle.homeomorphSphere p.1 : ℂ)‖
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (lt_min (by linarith [p.2.2.1]) zero_lt_one), hs, mul_one]
        exact lt_min (by linarith [p.2.2.1]) zero_lt_one⟩, rfl⟩, rfl⟩⟩
    have hfpos : Continuous fpos :=
      ((isQuotientMap_mk P).continuous.comp (continuous_inl.comp (hcol_emb.continuous.comp
        ((continuous_subtype_val.comp ((bndCircleEquiv P c).continuous.comp
          (Circle.homeomorphSphere.continuous.comp continuous_fst))).prodMk
          (Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_snd).max continuous_const) _))))).subtype_mk _
    have hfneg : Continuous fneg :=
      ((isQuotientMap_mk P).continuous.comp (continuous_inr.comp (continuous_const.prodMk
        (Continuous.subtype_mk (((continuous_const.add
          (continuous_subtype_val.comp continuous_snd)).min continuous_const).smul
          (continuous_subtype_val.comp
            (Circle.homeomorphSphere.continuous.comp continuous_fst))) _)))).subtype_mk _
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    · exact hfpos.continuousOn.congr fun p hp ↦ Subtype.ext (by
        have hpt : 0 ≤ (p.2 : ℝ) := hp
        change (fwd p).1 = (fpos p).1
        simp only [fwd, hpt, ↓reduceDIte, fpos]
        congr 4; exact Subtype.ext (max_eq_left hpt).symm)
    · exact hfneg.continuousOn.congr fun p hp ↦ Subtype.ext (by
        have hpt : (p.2 : ℝ) ≤ 0 := hp
        change (fwd p).1 = (fneg p).1
        by_cases ht0 : 0 ≤ (p.2 : ℝ)
        · have hpeq : (p.2 : ℝ) = 0 := le_antisymm hpt ht0
          simp only [fwd, ht0, ↓reduceDIte, fneg]
          have hteq : (⟨p.2.1, ht0, p.2.2.2⟩ : Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
            Subtype.ext hpeq
          rw [hteq, hcol_zero, mk_eq_iff]
          have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
            mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
          have hmin : min (1 + (p.2 : ℝ)) 1 = 1 := by rw [hpeq]; norm_num
          have hsph : min (1 + (p.2 : ℝ)) 1 • (Circle.homeomorphSphere p.1 : ℂ) ∈
              sphere (0 : ℂ) 1 :=
            mem_sphere_zero_iff_norm.mpr (by rw [hmin, one_smul, hs])
          refine ⟨hsph, ?_⟩
          exact congrArg (fun q : ↥((ConnectedComponents.mk : _ → _) ⁻¹' {c}) ↦ q.1.1)
            (congrArg (bndCircleEquiv P c) (Subtype.ext (by simp [hmin])))
        · simp only [fwd, ht0, ↓reduceDIte, fneg]
          congr 2; exact Prod.ext rfl (Subtype.ext (by
            dsimp only; rw [min_eq_left (by linarith [hpt])])))
  · have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
      CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
    have : DiscreteTopology (BndComp P) :=
      inferInstanceAs (DiscreteTopology (ConnectedComponents _))
    have hpre_open : IsOpen (mk P ⁻¹' openCol P col c) :=
      (isOpen_openCol P hcol_emb hcol_zero hcol_nbd c).preimage (isQuotientMap_mk P).continuous
    let q_res := fun a : ↥(mk P ⁻¹' openCol P col c) ↦ (⟨mk P a.1, a.2⟩ : ↥(openCol P col c))
    have hq_res : IsQuotientMap q_res :=
      isQuotientMap_restrict_of_isOpen (isQuotientMap_mk P) hpre_open
    rw [hq_res.continuous_iff, continuous_iff_continuousAt]
    intro a
    rcases ha_case : a.1 with pa | ⟨ca, za⟩
    · have ha_pre : a.1 ∈ preCol P col c := by
        rw [← preimage_openCol P hcol_zero hcol_nbd c]; exact a.2
      rw [ha_case] at ha_pre
      have hpa_col : pa ∈ col '' (((ConnectedComponents.mk : _ → _) ⁻¹' {c}) ×ˢ Set.univ) := by
        rcases ha_pre with ⟨_, h, heq⟩ | ⟨_, -, heq⟩
        · exact (Sum.inl.inj heq) ▸ h
        · cases heq
      let domInl := ↥(((ConnectedComponents.mk : _ → _) ⁻¹' {c} :
        Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) ×ˢ
          (Set.univ : Set (Set.Ico (0 : ℝ) 1)))
      let φ_inl : domInl → ↥(mk P ⁻¹' openCol P col c) := fun bt ↦
        ⟨Sum.inl (col bt.1), by
          rw [preimage_openCol P hcol_zero hcol_nbd c]
          exact Or.inl ⟨col bt.1, ⟨bt.1, bt.2, rfl⟩, rfl⟩⟩
      have hφ_emb : IsOpenEmbedding φ_inl := by
        have hcomp : IsOpenEmbedding (Subtype.val ∘ φ_inl) :=
          IsOpenEmbedding.inl.comp (hcol_emb.comp
            (((isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe).prod
              isOpen_univ).isOpenEmbedding_subtypeVal)
        have hφ_cont : Continuous φ_inl :=
          (continuous_inl.comp (hcol_emb.continuous.comp continuous_subtype_val)).subtype_mk _
        refine ⟨⟨Topology.IsInducing.of_comp hφ_cont continuous_subtype_val
            hcomp.isEmbedding.isInducing,
            fun x₁ x₂ h ↦ hcomp.injective (congrArg Subtype.val h)⟩, ?_⟩
        rw [isOpen_induced_iff]
        refine ⟨Set.range (Subtype.val ∘ φ_inl), hcomp.isOpen_range, ?_⟩
        ext ⟨x, hx⟩
        simp only [mem_preimage, mem_range, Function.comp_apply, Subtype.ext_iff]
      have h_comp_cont : Continuous (e.symm ∘ q_res ∘ φ_inl) := by
        have h_eq : e.symm ∘ q_res ∘ φ_inl = fun bt : domInl ↦
            (Circle.homeomorphSphere.symm ((bndCircleEquiv P c).symm ⟨bt.1.1, bt.2.1⟩),
              ⟨bt.1.2.1, by linarith [bt.1.2.2.1], bt.1.2.2.2⟩) := by
          ext bt
          · dsimp only [Function.comp_apply]
            have h1 : q_res (φ_inl bt) = fwd (Circle.homeomorphSphere.symm
                ((bndCircleEquiv P c).symm ⟨bt.1.1, bt.2.1⟩),
                ⟨bt.1.2.1, by linarith [bt.1.2.2.1], bt.1.2.2.2⟩) := by
              apply Subtype.ext; simp only [fwd, bt.1.2.2.1, ↓reduceDIte]; dsimp [q_res, φ_inl]
              congr 3; simp
            exact (congrArg (fun y ↦ ((e.symm y).1 : ℂ)) h1).trans
              (congrArg (fun p ↦ (p.1 : ℂ)) (e.symm_apply_apply _))
          · dsimp only [Function.comp_apply]
            have h1 : q_res (φ_inl bt) = fwd (Circle.homeomorphSphere.symm
                ((bndCircleEquiv P c).symm ⟨bt.1.1, bt.2.1⟩),
                ⟨bt.1.2.1, by linarith [bt.1.2.2.1], bt.1.2.2.2⟩) := by
              apply Subtype.ext; simp only [fwd, bt.1.2.2.1, ↓reduceDIte]; dsimp [q_res, φ_inl]
              congr 3; simp
            exact (congrArg (fun y ↦ ((e.symm y).2 : ℝ)) h1).trans
              (congrArg (fun p ↦ (p.2 : ℝ)) (e.symm_apply_apply _))
        rw [h_eq]
        exact (Circle.homeomorphSphere.symm.continuous.comp
          ((bndCircleEquiv P c).symm.continuous.comp
            (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _))).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)) _)
      obtain ⟨⟨bx, t⟩, hbx, rfl⟩ := hpa_col
      have ha_eq : a = φ_inl ⟨(bx, t), hbx.1, mem_univ _⟩ := Subtype.ext ha_case
      rw [ha_eq, ← hφ_emb.continuousAt_iff]
      exact h_comp_cont.continuousAt
    · have ha_pre : a.1 ∈ preCol P col c := by
        rw [← preimage_openCol P hcol_zero hcol_nbd c]; exact a.2
      rw [ha_case] at ha_pre
      have hza : ca = c ∧ 0 < ‖(za : ℂ)‖ := by
        rcases ha_pre with ⟨_, -, heq⟩ | ⟨⟨cb, zb⟩, ⟨rfl, hzb⟩, heq⟩
        · cases heq
        · have heq' := Sum.inr.inj heq
          have h1 : cb = ca := congrArg Prod.fst heq'
          have h2 : zb = za := congrArg Prod.snd heq'
          exact ⟨h1.symm, h2 ▸ hzb⟩
      let domInr := {z : closedBall (0 : ℂ) 1 | 0 < ‖(z : ℂ)‖}
      let φ_inr : domInr → ↥(mk P ⁻¹' openCol P col c) := fun z ↦
        ⟨Sum.inr (c, z.1), by
          rw [preimage_openCol P hcol_zero hcol_nbd c]
          exact Or.inr ⟨(c, z.1), ⟨rfl, z.2⟩, rfl⟩⟩
      have hφ_emb : IsOpenEmbedding φ_inr := by
        have h_c_emb : IsOpenEmbedding (fun z : closedBall (0 : ℂ) 1 ↦ (c, z)) := by
          refine ⟨Topology.IsEmbedding.of_comp (continuous_const.prodMk continuous_id)
            continuous_snd Topology.IsEmbedding.id, ?_⟩
          have him : Set.range (fun z : closedBall (0 : ℂ) 1 ↦ (c, z)) =
              ({c} : Set (BndComp P)) ×ˢ Set.univ := by
            ext ⟨c', z'⟩
            exact ⟨by rintro ⟨z, h⟩; exact ⟨(congrArg Prod.fst h).symm, mem_univ _⟩,
              fun ⟨hc, _⟩ ↦ ⟨z', hc ▸ rfl⟩⟩
          rw [him]; exact (isOpen_discrete _).prod isOpen_univ
        have hcomp : IsOpenEmbedding (Subtype.val ∘ φ_inr) :=
          IsOpenEmbedding.inr.comp (h_c_emb.comp
            ((isOpen_lt continuous_const continuous_norm).preimage
              continuous_subtype_val).isOpenEmbedding_subtypeVal)
        have hφ_cont : Continuous φ_inr :=
          (continuous_inr.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
        refine ⟨⟨Topology.IsInducing.of_comp hφ_cont continuous_subtype_val
            hcomp.isEmbedding.isInducing,
            fun x₁ x₂ h ↦ hcomp.injective (congrArg Subtype.val h)⟩, ?_⟩
        rw [isOpen_induced_iff]
        refine ⟨Set.range (Subtype.val ∘ φ_inr), hcomp.isOpen_range, ?_⟩
        ext ⟨x, hx⟩
        simp only [mem_preimage, mem_range, Function.comp_apply, Subtype.ext_iff]
      have h_comp_cont : Continuous (e.symm ∘ q_res ∘ φ_inr) := by
        have h_eq : e.symm ∘ q_res ∘ φ_inr = fun z : domInr ↦
            let hz0 : 0 < ‖(z.1 : ℂ)‖ := z.2
            let w : sphere (0 : ℂ) 1 := ⟨(‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ),
              mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0),
                  inv_mul_cancel₀ hz0.ne'])⟩
            let t : Set.Ioo (-1 : ℝ) 1 := ⟨‖(z.1 : ℂ)‖ - 1, by
              have hle : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.1.2
              constructor <;> linarith⟩
            (Circle.homeomorphSphere.symm w, t) := by
          have hq : ∀ z : domInr, q_res (φ_inr z) = fwd
              (Circle.homeomorphSphere.symm ⟨(‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ),
                mem_sphere_zero_iff_norm.mpr (by
                  have hz0 : 0 < ‖(z.1 : ℂ)‖ := z.2
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0),
                    inv_mul_cancel₀ hz0.ne'])⟩,
               ⟨‖(z.1 : ℂ)‖ - 1, by
                 have hz0 : 0 < ‖(z.1 : ℂ)‖ := z.2
                 have hle : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.1.2
                 constructor <;> linarith⟩) := fun z ↦ by
            have hz0 : 0 < ‖(z.1 : ℂ)‖ := z.2
            apply Subtype.ext
            by_cases ht0 : 0 ≤ ‖(z.1 : ℂ)‖ - 1
            · have hnorm1 : ‖(z.1 : ℂ)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp z.1.2) (by linarith)
              change mk P (Sum.inr (c, z.1)) = (fwd _).1
              simp only [fwd, ht0, ↓reduceDIte]
              have hteq : (⟨‖(z.1 : ℂ)‖ - 1, ht0, by
                  have hle : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.1.2
                  linarith⟩ : Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
                Subtype.ext (by linarith)
              rw [hteq, hcol_zero, mk_eq_iff]
              refine ⟨mem_sphere_zero_iff_norm.mpr hnorm1, ?_⟩
              rw [Circle.homeomorphSphere.apply_symm_apply]
              exact congrArg (fun q : ↥((ConnectedComponents.mk : _ → _) ⁻¹' {c}) ↦ q.1.1)
                (congrArg (bndCircleEquiv P c) (Subtype.ext (by simp [hnorm1])))
            · change mk P (Sum.inr (c, z.1)) = (fwd _).1
              simp only [fwd, ht0, ↓reduceDIte]; congr 3; apply Subtype.ext
              let w0 : sphere (0 : ℂ) 1 := ⟨(‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ),
                mem_sphere_zero_iff_norm.mpr (by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0),
                    inv_mul_cancel₀ hz0.ne'])⟩
              have hsp : (Circle.homeomorphSphere (Circle.homeomorphSphere.symm w0) : ℂ) = w0.1 :=
                congrArg Subtype.val (Circle.homeomorphSphere.apply_symm_apply w0)
              change (z.1 : ℂ) = (1 + (‖(z.1 : ℂ)‖ - 1)) •
                (Circle.homeomorphSphere (Circle.homeomorphSphere.symm w0) : ℂ)
              rw [hsp]
              change (z.1 : ℂ) = (1 + (‖(z.1 : ℂ)‖ - 1)) • ((‖(z.1 : ℂ)‖⁻¹ : ℝ) • (z.1 : ℂ))
              rw [show 1 + (‖(z.1 : ℂ)‖ - 1) = ‖(z.1 : ℂ)‖ by ring, smul_smul,
                mul_inv_cancel₀ hz0.ne', one_smul]
          ext z
          · exact (congrArg (fun y ↦ ((e.symm y).1 : ℂ)) (hq z)).trans
              (congrArg (fun p ↦ (p.1 : ℂ)) (e.symm_apply_apply _))
          · exact (congrArg (fun y ↦ ((e.symm y).2 : ℝ)) (hq z)).trans
              (congrArg (fun p ↦ (p.2 : ℝ)) (e.symm_apply_apply _))
        rw [h_eq]
        exact (Circle.homeomorphSphere.symm.continuous.comp (Continuous.subtype_mk
          (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
            fun z ↦ ne_of_gt z.2).smul
            (continuous_subtype_val.comp continuous_subtype_val)) _)).prodMk
          (Continuous.subtype_mk ((continuous_norm.comp
            (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const) _)
      have ha_eq : a = φ_inr ⟨za, hza.2⟩ := by
        apply Subtype.ext; dsimp [φ_inr]; rw [ha_case, hza.1]
      rw [ha_eq, ← hφ_emb.continuousAt_iff]
      exact h_comp_cont.continuousAt

/-- Evaluation of `homeomorphOpenCol` on the interior collar half `t ≥ 0`. -/
lemma homeomorphOpenCol_apply_nonneg
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) (u : Circle) (t : Set.Ioo (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) :
    (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c (u, t)).1 =
      mk P (Sum.inl (col ((bndCircleEquiv P c (Circle.homeomorphSphere u)).1,
        ⟨t.1, ht, t.2.2⟩))) := by
  classical
  change (if ht' : 0 ≤ (t : ℝ) then _ else _ : ↥(openCol P col c)).1 = _
  simp only [ht, ↓reduceDIte]

/-- Evaluation of `homeomorphOpenCol` on the capping disk half `t < 0`. -/
lemma homeomorphOpenCol_apply_neg
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) (u : Circle) (t : Set.Ioo (-1 : ℝ) 1) (ht : (t : ℝ) < 0) :
    (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c (u, t)).1 =
      mk P (Sum.inr (c, ⟨(1 + t.1) • (Circle.homeomorphSphere u : ℂ),
        mem_closedBall_zero_iff.mpr (by
          have hs : ‖(Circle.homeomorphSphere u : ℂ)‖ = 1 :=
            mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere u).2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [t.2.1]), hs, mul_one]
          linarith)⟩)) := by
  classical
  change (if ht' : 0 ≤ (t : ℝ) then _ else _ : ↥(openCol P col c)).1 = _
  simp only [not_le.mpr ht, ↓reduceDIte]

private def annulusHomeomorph :
    Circle × Set.Ioo (-1 : ℝ) 1 ≃ₜ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 3} where
  toFun p := ⟨(p.2.1 + 2) • (Circle.homeomorphSphere p.1 : ℂ), by
    have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
    rw [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.2.1]), hs, mul_one]
    constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
  invFun w :=
    let hw1 : 1 < ‖(w : ℂ)‖ := w.2.1
    (Circle.homeomorphSphere.symm ⟨(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
          inv_mul_cancel₀ (by linarith : ‖(w : ℂ)‖ ≠ 0)])⟩,
     ⟨‖(w : ℂ)‖ - 2, by constructor <;> linarith [w.2.2]⟩)
  left_inv p := by
    have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
    have hnorm : ‖(p.2.1 + 2) • (Circle.homeomorphSphere p.1 : ℂ)‖ = p.2.1 + 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.2.1]), hs, mul_one]
    apply Prod.ext
    · apply Circle.homeomorphSphere.injective; apply Subtype.ext
      let z0 : ℂ := (p.2.1 + 2) • (Circle.homeomorphSphere p.1 : ℂ)
      let s0 : sphere (0 : ℂ) 1 := ⟨(‖z0‖⁻¹ : ℝ) • z0, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by rw [hnorm]; linarith [p.2.2.1])),
          inv_mul_cancel₀ (by rw [hnorm]; linarith [p.2.2.1])])⟩
      have hsp : (Circle.homeomorphSphere (Circle.homeomorphSphere.symm s0) : ℂ) = s0.1 :=
        congrArg Subtype.val (Circle.homeomorphSphere.apply_symm_apply s0)
      change (Circle.homeomorphSphere (Circle.homeomorphSphere.symm s0) : ℂ) = _
      rw [hsp]; change (‖z0‖⁻¹ : ℝ) • z0 = _
      dsimp only [z0]; rw [hnorm, smul_smul, inv_mul_cancel₀ (by linarith [p.2.2.1]), one_smul]
    · apply Subtype.ext
      change ‖(p.2.1 + 2) • (Circle.homeomorphSphere p.1 : ℂ)‖ - 2 = p.2.1
      rw [hnorm]; ring
  right_inv w := by
    have hw1 : 1 < ‖(w : ℂ)‖ := w.2.1
    apply Subtype.ext
    let s0 : sphere (0 : ℂ) 1 := ⟨(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
          inv_mul_cancel₀ (by linarith : ‖(w : ℂ)‖ ≠ 0)])⟩
    have hsp : (Circle.homeomorphSphere (Circle.homeomorphSphere.symm s0) : ℂ) = s0.1 :=
      congrArg Subtype.val (Circle.homeomorphSphere.apply_symm_apply s0)
    change (‖(w : ℂ)‖ - 2 + 2) •
      (Circle.homeomorphSphere (Circle.homeomorphSphere.symm s0) : ℂ) = (w : ℂ)
    rw [hsp]
    change (‖(w : ℂ)‖ - 2 + 2) • ((‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)) = (w : ℂ)
    rw [show ‖(w : ℂ)‖ - 2 + 2 = ‖(w : ℂ)‖ by ring, smul_smul,
      mul_inv_cancel₀ (by linarith : ‖(w : ℂ)‖ ≠ 0), one_smul]
  continuous_toFun := Continuous.subtype_mk
    (((continuous_subtype_val.comp continuous_snd).add continuous_const).smul
      (continuous_subtype_val.comp (Circle.homeomorphSphere.continuous.comp continuous_fst)))
    fun p ↦ by
      have hs : ‖(Circle.homeomorphSphere p.1 : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (Circle.homeomorphSphere p.1).2
      change 1 < ‖(p.2.1 + 2) • (Circle.homeomorphSphere p.1 : ℂ)‖ ∧
        ‖(p.2.1 + 2) • (Circle.homeomorphSphere p.1 : ℂ)‖ < 3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.2.1]), hs, mul_one]
      constructor <;> linarith [p.2.2.1, p.2.2.2]
  continuous_invFun :=
    (Circle.homeomorphSphere.symm.continuous.comp (Continuous.subtype_mk
      (((continuous_norm.comp continuous_subtype_val).inv₀
        (fun w ↦ ne_of_gt (by dsimp only [Function.comp_apply]; linarith [w.2.1]))).smul
        continuous_subtype_val) _)).prodMk
      (Continuous.subtype_mk ((continuous_norm.comp continuous_subtype_val).sub continuous_const) _)

private lemma cap_open_cover_eq_univ (hS : _root_.IsTopologicalSurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1) :
    openInt P ∪ (⋃ c : BndComp P, openDisk P c) ∪
      (⋃ c : BndComp P, openCol P col c) = Set.univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨a, rfl⟩ := mk_surjective P y
  rcases a with p | ⟨c, z⟩
  · by_cases hp : p.1 ∈ interior P.carrier
    · exact Or.inl (Or.inl ⟨Sum.inl p, ⟨p, hp, rfl⟩, rfl⟩)
    · have hp_bd : p ∈ TopologicalSpace.manifoldBoundary2 ↥P.carrier := by
        by_contra hnot
        exact hp ((CompactBorderedSubsurface.notMem_manifoldBoundary2_iff_mem_interior
          hS P.isSurfaceWithBoundary p.2).mp hnot)
      let c := ConnectedComponents.mk
        (⟨p, hp_bd⟩ : TopologicalSpace.manifoldBoundary2 ↥P.carrier)
      refine Or.inr (mem_iUnion.mpr ⟨c, Sum.inl p, Or.inl ⟨p,
        ⟨(⟨p, hp_bd⟩, ⟨0, le_rfl, zero_lt_one⟩), ⟨rfl, mem_univ _⟩, hcol_zero _⟩, rfl⟩, rfl⟩)
  · by_cases hz : ‖(z : ℂ)‖ < 1
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨c, Sum.inr (c, z),
        ⟨(c, z), ⟨rfl, mem_ball_zero_iff.mpr hz⟩, rfl⟩, rfl⟩))
    · have hz_pos : 0 < ‖(z : ℂ)‖ := by linarith [not_lt.mp hz]
      exact Or.inr (mem_iUnion.mpr ⟨c, Sum.inr (c, z),
        Or.inr ⟨(c, z), ⟨rfl, hz_pos⟩, rfl⟩, rfl⟩)

/-- `CappedBorderedSurface P` is a closed connected topological $2$-manifold without boundary. -/
theorem isTopologicalSurface (hS : _root_.IsTopologicalSurface S) :
    _root_.IsTopologicalSurface (CappedBorderedSurface P) := by
  have : T2Space S := hS.toT2Space
  have : SecondCountableTopology S := hS.toSecondCountableTopology
  obtain ⟨col, hcol_emb, hcol_zero, hcol_nbd⟩ := P.exists_boundaryCollar
  have : Finite (BndComp P) := P.finite_connectedComponents_boundary
  let ι := Option (BndComp P ⊕ BndComp P)
  let U : ι → Set (CappedBorderedSurface P) := fun i ↦
    match i with
    | none => openInt P
    | some (Sum.inl c) => openDisk P c
    | some (Sum.inr c) => openCol P col c
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ by
    cases i with
    | none => exact isOpen_openInt P hS
    | some x => cases x with
      | inl c => exact isOpen_openDisk P c
      | inr c => exact isOpen_openCol P hcol_emb hcol_zero hcol_nbd c
  have hUcov : (⋃ i, U i) = Set.univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    have hy := cap_open_cover_eq_univ P hS hcol_zero ▸ mem_univ y
    rcases hy with (hy | hy) | hy
    · exact mem_iUnion.mpr ⟨none, hy⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.mp hy; exact mem_iUnion.mpr ⟨some (Sum.inl c), hc⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.mp hy; exact mem_iUnion.mpr ⟨some (Sum.inr c), hc⟩
  have hUsc : ∀ i, SecondCountableTopology ↥(U i) := fun i ↦ by
    cases i with
    | none => exact (homeomorphOpenInt P hS).symm.secondCountableTopology
    | some x => cases x with
      | inl c => exact (homeomorphOpenDisk P c).symm.secondCountableTopology
      | inr c =>
          exact (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c).symm.secondCountableTopology
  have : SecondCountableTopology (CappedBorderedSurface P) :=
    secondCountable_of_finite_open_cover U hUo hUcov hUsc
  refine ⟨fun x ↦ ?_⟩
  have hx_cov := cap_open_cover_eq_univ P hS hcol_zero ▸ mem_univ x
  let cPlane : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  rcases hx_cov with (hx | hx) | hx
  · let e := homeomorphOpenInt P hS
    let x_S : S := (e.symm ⟨x, hx⟩).1
    obtain ⟨φ, hxφ⟩ := hS.exists_openPartialHomeomorph x_S
    let V_S : Set S := φ.source ∩ interior P.carrier
    have hVS_open : IsOpen V_S := φ.open_source.inter isOpen_interior
    have hVS_sub : V_S ⊆ φ.source := inter_subset_left
    let W_int : Set ↥(interior P.carrier) := Subtype.val ⁻¹' V_S
    let U_x : Set (CappedBorderedSurface P) := Subtype.val '' (e '' W_int)
    have hUx_open : IsOpen U_x :=
      (isOpen_openInt P hS).isOpenEmbedding_subtypeVal.isOpenMap _
        (e.isOpenMap _ (hVS_open.preimage continuous_subtype_val))
    let W_R : Set (ℝ × ℝ) := φ '' V_S
    have hWR_open : IsOpen W_R := φ.isOpen_image_of_subset_source hVS_open hVS_sub
    let eVS_Wint : ↥V_S ≃ₜ ↥W_int :=
      { toFun := fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2⟩
        invFun := fun z ↦ ⟨z.1.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let eWint_Ux : ↥W_int ≃ₜ ↥U_x :=
      (e.image W_int).trans
        ((isOpen_openInt P hS).isOpenEmbedding_subtypeVal.isEmbedding.homeomorphImage _)
    let eVS_WR : ↥V_S ≃ₜ ↥W_R :=
      { toFun := fun z ↦ ⟨φ z.1, ⟨z.1, z.2, rfl⟩⟩
        invFun := fun p ↦ ⟨Classical.choose p.2, (Classical.choose_spec p.2).1⟩
        left_inv := fun z ↦ Subtype.ext (by
          have h_ex : ∃ y ∈ V_S, φ y = φ z.1 := ⟨z.1, z.2, rfl⟩
          exact φ.injOn (hVS_sub (Classical.choose_spec h_ex).1) (hVS_sub z.2)
            (Classical.choose_spec h_ex).2)
        right_inv := fun p ↦ Subtype.ext (Classical.choose_spec p.2).2
        continuous_toFun :=
          (φ.continuousOn.comp_continuous continuous_subtype_val fun z ↦ hVS_sub z.2).subtype_mk _
        continuous_invFun := Continuous.subtype_mk
          ((φ.continuousOn_symm.comp_continuous continuous_subtype_val fun p ↦ by
            obtain ⟨y, hy, hy_eq⟩ := p.2; rw [← hy_eq]; exact φ.map_source (hVS_sub hy)).congr
            fun p ↦ by
              have h_left := φ.left_inv (hVS_sub (Classical.choose_spec p.2).1)
              rw [(Classical.choose_spec p.2).2] at h_left
              exact h_left) _ }
    let eUx_WR : ↥U_x ≃ₜ ↥W_R := (eVS_Wint.trans eWint_Ux).symm.trans eVS_WR
    have hx_Ux : x ∈ U_x := ⟨e (e.symm ⟨x, hx⟩), ⟨e.symm ⟨x, hx⟩, ⟨hxφ, (e.symm ⟨x, hx⟩).2⟩, rfl⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    exact ⟨openPartialHomeomorphOfOpen hUx_open hWR_open eUx_WR x, hx_Ux⟩
  · obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
    let W_R : Set (ℝ × ℝ) := cPlane '' ball (0 : ℂ) 1
    have hWR_open : IsOpen W_R := cPlane.isOpenMap _ isOpen_ball
    let eR : ball (0 : ℂ) 1 ≃ₜ ↥W_R := cPlane.isEmbedding.homeomorphImage (ball (0 : ℂ) 1)
    exact ⟨openPartialHomeomorphOfOpen (isOpen_openDisk P c) hWR_open
      ((homeomorphOpenDisk P c).symm.trans eR) x, hxc⟩
  · obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
    let W_C : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 3}
    have hWC_open : IsOpen W_C :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    let W_R : Set (ℝ × ℝ) := cPlane '' W_C
    have hWR_open : IsOpen W_R := cPlane.isOpenMap _ hWC_open
    let eR : ↥W_C ≃ₜ ↥W_R := cPlane.isEmbedding.homeomorphImage W_C
    let eCol := (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c).symm.trans
      (annulusHomeomorph.trans eR)
    exact ⟨openPartialHomeomorphOfOpen (isOpen_openCol P hcol_emb hcol_zero hcol_nbd c)
      hWR_open eCol x, hxc⟩

end BasicTopology

end CappedBorderedSurface

end PaperLib
