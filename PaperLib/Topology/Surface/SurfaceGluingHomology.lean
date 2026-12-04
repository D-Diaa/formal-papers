/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Surface.BorderedSubsurfaceBicollar
public import PaperLib.Topology.Surface.CappedSurfaceHomeomorph
public import PaperLib.Topology.Surface.ClosedSurfacePunctures
public import PaperLib.Topology.Surface.SurfacePatchUnpinch

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.AddCircle
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Circle.AddCircle

/-!
# Surface Gluing Homology, Complementary Pieces, and Planar Caps

This module establishes three core results for compact bordered subsurfaces `P` inside a
topological `2`-manifold without boundary (`IsTopologicalSurface S`):

1. **Planar interior implies spherical cap**: if `interior P.carrier` is planar, then
   `CappedBorderedSurface P` is homeomorphic to `PolygonQuotient sphereWord` and has rational
   Euler characteristic `2`.
2. **Complementary bordered pieces**: for nested compact bordered subsurfaces `P ⊆ interior P'`,
   `P'.carrier \ interior P.carrier` is a compact `2`-manifold with boundary having finitely many
   connected components `diffPiece hS hPP' c`, each a compact bordered subsurface, bounded in number
   by `Nat.card (ConnectedComponents (manifoldBoundary2 ↥P.carrier))`.
3. **Mayer--Vietoris Euler characteristic gluing law**:
   `rationalEulerChar (CappedBorderedSurface P')` equals
   `rationalEulerChar (CappedBorderedSurface P)` plus the sum of `rationalEulerChar` of the capped
   complementary pieces minus `2 * b_P`, implying monotonicity
   `2 - rationalEulerChar (CappedBorderedSurface P) ≤
     2 - rationalEulerChar (CappedBorderedSurface P')`.

All proofs compile under standard Lean axioms.

## Main declarations

- `PaperLib.CappedBorderedSurface.nonempty_homeomorph_sphereWord_of_isPlanarSurface_interior`
- `PaperLib.CappedBorderedSurface.rationalEulerChar_eq_two_of_isPlanarSurface_interior`
- `PaperLib.CompactBorderedSubsurface.isSurfaceWithBoundary_sdiff_interior`
- `PaperLib.CompactBorderedSubsurface.finite_connectedComponents_sdiff_interior`
- `PaperLib.CompactBorderedSubsurface.diffPiece`
- `PaperLib.CompactBorderedSubsurface.diffPiece_carrier_def`
- `PaperLib.CompactBorderedSubsurface.diffPiece_carrier_subset`
- `PaperLib.CompactBorderedSubsurface.diffPiece_interior_subset`
- `PaperLib.CompactBorderedSubsurface.card_diffPieces_le_card_boundary`
- `PaperLib.CompactBorderedSubsurface.cappedEulerChar_gluing`
- `PaperLib.CompactBorderedSubsurface.two_sub_cappedEulerChar_mono`

## References

- Ian Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106 (1963),
  259–269, DOI: `10.1090/s0002-9947-1963-0143186-0`.
- William S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer, 1991,
  DOI: `10.1007/978-1-4939-9063-4`.
- John M. Lee, *Introduction to Topological Manifolds*, 2nd ed., Springer, New York, 2011,
  DOI: `10.1007/978-1-4419-7940-7`.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Limits Metric Module Set Topology
open TopologicalSpace

namespace PaperLib

/-! ### 1. Planar Interior Implies Spherical Cap -/

namespace CappedBorderedSurface

/-- If the interior of a compact bordered subsurface `P` of a topological surface `S` is planar,
then its capped closed surface `CappedBorderedSurface P` is homeomorphic to the `2`-sphere
polygonal quotient `PolygonQuotient sphereWord`. -/
theorem nonempty_homeomorph_sphereWord_of_isPlanarSurface_interior {S : Type} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) (P : CompactBorderedSubsurface S)
    (hpl : IsPlanarSurface ↥(interior P.carrier)) :
    Nonempty (CappedBorderedSurface P ≃ₜ
      Homeomorph.MappingClassGroup.PolygonQuotient Homeomorph.MappingClassGroup.sphereWord) := by
  have : T2Space S := hS.toT2Space
  have : _root_.IsTopologicalSurface (CappedBorderedSurface P) := isTopologicalSurface P hS
  have hcompl : IsPlanarSurface ↥(centers P)ᶜ :=
    (IsPlanarSurface.homeomorph_iff (complCentersHomeomorphInterior P hS)).mpr hpl
  exact nonempty_homeomorph_sphereWord_of_isPlanarSurface_compl_finite (finite_centers P) hcompl

/-- If the interior of a compact bordered subsurface `P` of a topological surface `S` is planar,
then `CappedBorderedSurface P` has rational Euler characteristic `2`. -/
theorem rationalEulerChar_eq_two_of_isPlanarSurface_interior {S : Type} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) (P : CompactBorderedSubsurface S)
    (hpl : IsPlanarSurface ↥(interior P.carrier)) :
    rationalEulerChar (CappedBorderedSurface P) = 2 := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphereWord_of_isPlanarSurface_interior hS P hpl
  obtain ⟨eS⟩ := Homeomorph.MappingClassGroup.polygonQuotient_sphereWord_homeomorph
  rw [Homeomorph.rationalEulerChar_eq (e.trans eS)]
  have hcl := (closedSurface_rationalEulerChar (M := OnePoint ℂ)).2.2.2.1
    isPlanarSurface_onePoint_complex.isOrientableSurface
  rw [hcl.2, TauCeti.surfaceGenus_onePoint_complex]
  norm_num

end CappedBorderedSurface

/-! ### 2. Complementary Bordered Pieces `P' \ interior P` -/

namespace CompactBorderedSubsurface

private lemma preimage_mk_singleton_eq_connectedComponent {X : Type*} [TopologicalSpace X]
    (x : X) :
    (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {ConnectedComponents.mk x} =
      connectedComponent x := by
  ext y
  change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
  rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]

private lemma locallyConnectedSpace_of_isSurfaceWithBoundary {M : Type*} [TopologicalSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M) : LocallyConnectedSpace M :=
  have := hM.locallyPathConnectedSpace; inferInstance

/-- For nested compact bordered subsurfaces `P ⊆ interior P'` of a topological surface `S`
without boundary, `P'.carrier \ interior P.carrier` is a topological `2`-manifold with
boundary. -/
theorem isSurfaceWithBoundary_sdiff_interior {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    TopologicalSpace.IsSurfaceWithBoundary ↥(P'.carrier \ interior P.carrier) := by
  have : T2Space S := hS.toT2Space
  have : SecondCountableTopology S := hS.toSecondCountableTopology
  refine isSurfaceWithBoundary_of_local_agree fun x _ ↦ ?_
  by_cases hx_int : x ∈ interior P'.carrier
  · refine ⟨interior P'.carrier, isOpen_interior, hx_int, (interior P.carrier)ᶜ, ?_,
      isSurfaceWithBoundary_compl_interior hS P⟩
    ext y; exact ⟨fun ⟨⟨_, hy2⟩, hyi⟩ ↦ ⟨hy2, hyi⟩,
      fun ⟨hy2, hyi⟩ ↦ ⟨⟨interior_subset hyi, hy2⟩, hyi⟩⟩
  · refine ⟨(P.carrier)ᶜ, P.isClosed_carrier.isOpen_compl, fun hP ↦ hx_int (hPP' hP),
      P'.carrier, ?_, P'.isSurfaceWithBoundary⟩
    ext y; exact ⟨fun ⟨⟨hyP', _⟩, hyn⟩ ↦ ⟨hyP', hyn⟩,
      fun ⟨hyP', hyn⟩ ↦ ⟨⟨hyP', fun hyi ↦ hyn (interior_subset hyi)⟩, hyn⟩⟩

private lemma diffPieceCarrier_isClopen_sub {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    IsClopen ((ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹' {c}) := by
  have : LocallyConnectedSpace ↥(P'.carrier \ interior P.carrier) :=
    locallyConnectedSpace_of_isSurfaceWithBoundary (isSurfaceWithBoundary_sdiff_interior hS hPP')
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  change IsClopen ((ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹'
    {ConnectedComponents.mk x})
  rw [preimage_mk_singleton_eq_connectedComponent]
  exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

/-- Each connected component `c` of `P'.carrier \ interior P.carrier` defines a compact bordered
subsurface `diffPiece hS hPP' c` of `S`. -/
@[expose] def diffPiece {S : Type*} [TopologicalSpace S] (hS : _root_.IsTopologicalSurface S)
    {P P' : CompactBorderedSubsurface S} (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    CompactBorderedSubsurface S where
  carrier :=
    Subtype.val '' ((ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹' {c})
  nonempty := by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact ⟨x.1, x, rfl, rfl⟩
  isCompact := by
    have : T2Space S := hS.toT2Space
    have : CompactSpace ↥(P'.carrier \ interior P.carrier) :=
      isCompact_iff_compactSpace.mp (P'.isCompact.diff isOpen_interior)
    exact (diffPieceCarrier_isClopen_sub hS hPP' c).isClosed.isCompact.image continuous_subtype_val
  isConnected := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    change IsConnected (Subtype.val ''
      ((ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹'
        {ConnectedComponents.mk x}))
    rw [preimage_mk_singleton_eq_connectedComponent]
    exact isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  isSurfaceWithBoundary := by
    have : T2Space S := hS.toT2Space
    have : SecondCountableTopology S := hS.toSecondCountableTopology
    have hswb := isSurfaceWithBoundary_sdiff_interior hS hPP'
    obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (diffPieceCarrier_isClopen_sub hS hPP' c).isOpen
    refine isSurfaceWithBoundary_of_local_agree fun y hy ↦ ?_
    refine ⟨U, hUo, ?_, P'.carrier \ interior P.carrier, ?_, hswb⟩
    · obtain ⟨u, hu, rfl⟩ := hy
      change u ∈ (Subtype.val : ↥(P'.carrier \ interior P.carrier) → S) ⁻¹' U; rw [hUeq]; exact hu
    · ext z; constructor
      · rintro ⟨⟨u, _, rfl⟩, hzU⟩; exact ⟨u.2, hzU⟩
      · rintro ⟨hzM, hzU⟩
        have hu : (⟨z, hzM⟩ : ↥(P'.carrier \ interior P.carrier)) ∈
            (ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹' {c} := by
          rw [← hUeq]; exact hzU
        exact ⟨⟨⟨z, hzM⟩, hu, rfl⟩, hzU⟩

/-- Definitional unfolding of `(diffPiece hS hPP' c).carrier`. -/
theorem diffPiece_carrier_def {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    (diffPiece hS hPP' c).carrier = Subtype.val ''
      ((ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹' {c}) := rfl

/-- Every piece `diffPiece hS hPP' c` lies inside `P'.carrier \ interior P.carrier`. -/
theorem diffPiece_carrier_subset {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    (diffPiece hS hPP' c).carrier ⊆ P'.carrier \ interior P.carrier := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

/-- The topological interior of `diffPiece hS hPP' c` lies inside
`interior P'.carrier \ P.carrier`. -/
theorem diffPiece_interior_subset {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    interior (diffPiece hS hPP' c).carrier ⊆ interior P'.carrier \ P.carrier := by
  intro x hx
  refine ⟨interior_mono ((diffPiece_carrier_subset hS hPP' c).trans Set.sdiff_subset) hx,
    fun hxP ↦ ?_⟩
  rw [← closure_interior_carrier hS P] at hxP
  obtain ⟨y, hy_int_piece, hy_int_P⟩ :=
    mem_closure_iff_nhds.mp hxP _ (isOpen_interior.mem_nhds hx)
  exact ((diffPiece_carrier_subset hS hPP' c (interior_subset hy_int_piece)).2) hy_int_P

private lemma diffPiece_interior_eq {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    interior (diffPiece hS hPP' c).carrier =
      (diffPiece hS hPP' c).carrier ∩ (interior P'.carrier \ P.carrier) := by
  have : T2Space S := hS.toT2Space
  refine Subset.antisymm (subset_inter interior_subset (diffPiece_interior_subset hS hPP' c)) ?_
  rintro x ⟨hxD, hxP', hxP⟩
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (diffPieceCarrier_isClopen_sub hS hPP' c).isOpen
  refine mem_interior.mpr ⟨U ∩ (interior P'.carrier \ P.carrier), ?_,
    hUo.inter (isOpen_interior.sdiff P.isClosed_carrier), ?_, hxP', hxP⟩
  · rintro z ⟨hzU, hzP', hzP⟩
    have hzM : z ∈ P'.carrier \ interior P.carrier :=
      ⟨interior_subset hzP', fun hzint ↦ hzP (interior_subset hzint)⟩
    have hu : (⟨z, hzM⟩ : ↥(P'.carrier \ interior P.carrier)) ∈
        (ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹' {c} := by
      rw [← hUeq]; exact hzU
    exact ⟨⟨z, hzM⟩, hu, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hxD
    change u ∈ (Subtype.val : ↥(P'.carrier \ interior P.carrier) → S) ⁻¹' U; rw [hUeq]; exact hu

private lemma frontier_subset_sdiff_interior {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    frontier P.carrier ⊆ P'.carrier \ interior P.carrier := by
  have : T2Space S := hS.toT2Space
  intro x hx; rw [P.isClosed_carrier.frontier_eq] at hx
  exact ⟨interior_subset (hPP' hx.1), hx.2⟩

private lemma diffPiece_inter_frontier_nonempty {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (c : ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :
    ((diffPiece hS hPP' c).carrier ∩ frontier P.carrier).Nonempty := by
  have : T2Space S := hS.toT2Space
  by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
  have hcl_sub : IsClosed ((Subtype.val : ↥P'.carrier → S) ⁻¹' (diffPiece hS hPP' c).carrier) :=
    (diffPiece hS hPP' c).isClosed_carrier.preimage continuous_subtype_val
  have hopen_sub : IsOpen ((Subtype.val : ↥P'.carrier → S) ⁻¹' (diffPiece hS hPP' c).carrier) := by
    obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (diffPieceCarrier_isClopen_sub hS hPP' c).isOpen
    have heq : (Subtype.val : ↥P'.carrier → S) ⁻¹' (diffPiece hS hPP' c).carrier =
        (Subtype.val : ↥P'.carrier → S) ⁻¹' (U ∩ (P.carrier)ᶜ) := by
      ext y; simp only [mem_preimage, mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨u, hu, hu_eq⟩
        have hyU : u ∈ (Subtype.val : ↥(P'.carrier \ interior P.carrier) → S) ⁻¹' U := by
          rw [hUeq]; exact hu
        refine ⟨hu_eq ▸ hyU, fun hyP ↦ ?_⟩
        exact hdisj.subset ⟨⟨u, hu, hu_eq⟩,
          P.isClosed_carrier.frontier_eq ▸ ⟨hyP, (hu_eq ▸ u.2).2⟩⟩
      · rintro ⟨hyU, hyP⟩
        have hyM : y.1 ∈ P'.carrier \ interior P.carrier :=
          ⟨y.2, fun hy_int ↦ hyP (interior_subset hy_int)⟩
        have hu : (⟨y.1, hyM⟩ : ↥(P'.carrier \ interior P.carrier)) ∈
            (ConnectedComponents.mk : ↥(P'.carrier \ interior P.carrier) → _) ⁻¹' {c} := by
          rw [← hUeq]; exact hyU
        exact ⟨⟨y.1, hyM⟩, hu, rfl⟩
    rw [heq]; exact (hUo.inter P.isClosed_carrier.isOpen_compl).preimage continuous_subtype_val
  have : ConnectedSpace ↥P'.carrier := isConnected_iff_connectedSpace.mp P'.isConnected
  rcases isClopen_iff.mp ⟨hcl_sub, hopen_sub⟩ with h_empty | h_univ
  · obtain ⟨x, hx⟩ := (diffPiece hS hPP' c).nonempty
    exact (h_empty.subset : _ ⊆ (∅ : Set ↥P'.carrier))
      (show (⟨x, (diffPiece_carrier_subset hS hPP' c hx).1⟩ : ↥P'.carrier) ∈ _ from hx)
  · obtain ⟨p, hp⟩ := P.nonempty
    have hmem : (⟨p, interior_subset (hPP' hp)⟩ : ↥P'.carrier) ∈
        (Subtype.val : ↥P'.carrier → S) ⁻¹' (diffPiece hS hPP' c).carrier := h_univ.symm ▸ trivial
    exact hdisj.subset ⟨hmem, P.isClosed_carrier.frontier_eq ▸
      ⟨hp, (diffPiece_carrier_subset hS hPP' c hmem).2⟩⟩

private noncomputable def bndToDiffPiece {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) →
      ConnectedComponents ↥(P'.carrier \ interior P.carrier) :=
  let f : TopologicalSpace.manifoldBoundary2 ↥P.carrier →
      ConnectedComponents ↥(P'.carrier \ interior P.carrier) := fun b ↦
    ConnectedComponents.mk ⟨b.1.1, frontier_subset_sdiff_interior hS hPP'
      (val_manifoldBoundary2_eq_frontier hS P ▸ ⟨b.1, b.2, rfl⟩)⟩
  Quotient.lift f fun a b hab ↦ by
    let g : TopologicalSpace.manifoldBoundary2 ↥P.carrier → ↥(P'.carrier \ interior P.carrier) :=
      fun x ↦ ⟨x.1.1, frontier_subset_sdiff_interior hS hPP'
        (val_manifoldBoundary2_eq_frontier hS P ▸ ⟨x.1, x.2, rfl⟩)⟩
    have hpre : IsPreconnected (g '' connectedComponent a) :=
      isConnected_connectedComponent.isPreconnected.image g
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).continuousOn
    have hb_in : b ∈ connectedComponent a := connectedComponent_eq_iff_mem.mp hab.symm
    have hsub := hpre.subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩
    exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq_iff_mem.mpr (hsub ⟨b, hb_in, rfl⟩)).symm

private lemma bndToDiffPiece_surjective {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    Function.Surjective (bndToDiffPiece hS hPP') := by
  intro c
  obtain ⟨z, hzD, hzfr⟩ := diffPiece_inter_frontier_nonempty hS hPP' c
  rw [← val_manifoldBoundary2_eq_frontier hS P] at hzfr
  obtain ⟨b, hb, rfl⟩ := hzfr
  refine ⟨ConnectedComponents.mk ⟨b, hb⟩, ?_⟩
  obtain ⟨u, hu, hu_eq⟩ := hzD
  have hsub : (⟨b.1, frontier_subset_sdiff_interior hS hPP'
      (val_manifoldBoundary2_eq_frontier hS P ▸ ⟨b, hb, rfl⟩)⟩ :
      ↥(P'.carrier \ interior P.carrier)) = u := Subtype.ext hu_eq.symm
  change ConnectedComponents.mk ⟨b.1, _⟩ = c; rw [hsub]; exact hu

/-- `P'.carrier \ interior P.carrier` has finitely many connected components whenever
`P.carrier ⊆ interior P'.carrier`. -/
theorem finite_connectedComponents_sdiff_interior {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    Finite (ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :=
  have : Finite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :=
    P.finite_connectedComponents_boundary
  Finite.of_surjective (bndToDiffPiece hS hPP') (bndToDiffPiece_surjective hS hPP')

/-- The number of connected components of `P'.carrier \ interior P.carrier` is bounded above by
the number of boundary circle components of `P`. -/
theorem card_diffPieces_le_card_boundary {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    Nat.card (ConnectedComponents ↥(P'.carrier \ interior P.carrier)) ≤
      Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :=
  have : Finite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :=
    P.finite_connectedComponents_boundary
  Nat.card_le_card_of_surjective (bndToDiffPiece hS hPP') (bndToDiffPiece_surjective hS hPP')

/-! ### 3. Mayer--Vietoris Euler Characteristic Gluing Law -/

private abbrev QMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private abbrev SingH (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of X)

private lemma isZero_qmod_of_finrank_zero {M : ModuleCat.{0} ℚ} (_hfin : Module.Finite ℚ M)
    (hrk : Module.finrank ℚ M = 0) : IsZero M :=
  have : Subsingleton M := Module.finrank_zero_iff.mp hrk
  ModuleCat.isZero_iff_subsingleton.mpr inferInstance

private def circleProdIooHomotopyEquiv (a b : ℝ) (hab : a < b) :
    ContinuousMap.HomotopyEquiv (Circle × Set.Ioo a b) Circle where
  toFun := ContinuousMap.fst
  invFun := ⟨fun u ↦ (u, ⟨(a + b) / 2, by linarith, by linarith⟩),
    continuous_id.prodMk continuous_const⟩
  left_inv := ⟨{
    toFun := fun p ↦ (p.2.1, ⟨(p.1 : ℝ) * p.2.2.1 + (1 - (p.1 : ℝ)) * ((a + b) / 2),
      ⟨by rcases eq_or_lt_of_le p.1.2.1 with h | h <;> nlinarith [p.1.2.2, p.2.2.2.1, hab],
       by rcases eq_or_lt_of_le p.1.2.1 with h | h <;> nlinarith [p.1.2.2, p.2.2.2.2, hab]⟩⟩)
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
    map_zero_left := fun p ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring))
    map_one_left := fun p ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring)) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

private lemma homology_circle_summary (n : ℕ) :
    Module.Finite ℚ (SingH n Circle) ∧ (n = 0 → rationalBetti n Circle = 1) ∧
      (n = 1 → rationalBetti n Circle = 1) ∧ (2 ≤ n → IsZero (SingH n Circle)) := by
  let iso : SingH n Circle ≅ SingH n (TopCat.sphere.{0} 1) :=
    TauCeti.circleHomeomorphTopCatSphereOne.toHomotopyEquiv.singularHomologyIso QMod n
  have : Module.Finite ℚ (SingH n (TopCat.sphere.{0} 1)) :=
    ModuleCat.finite_singularHomology_sphere QMod 1 n
  refine ⟨Module.Finite.equiv iso.symm.toLinearEquiv, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Homeomorph.rationalBetti_eq TauCeti.circleHomeomorphTopCatSphereOne 0, rationalBetti_def,
      ModuleCat.finrank_singularHomology_sphere QMod 1 0]; simp
  · rintro rfl
    rw [Homeomorph.rationalBetti_eq TauCeti.circleHomeomorphTopCatSphereOne 1, rationalBetti_def,
      ModuleCat.finrank_singularHomology_sphere QMod 1 1]; simp
  · intro hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne QMod (n := 1) (q := k + 1)
      (by omega)).of_iso iso

private lemma ncard_centers_eq {S : Type*} [TopologicalSpace S] (P : CompactBorderedSubsurface S) :
    (CappedBorderedSurface.centers P).ncard =
      Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) := by
  rw [CappedBorderedSurface.centers_def]
  have hinj : Function.Injective
      (fun c : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) ↦
        CappedBorderedSurface.mk P (Sum.inr (c, ⟨0, mem_closedBall_self zero_le_one⟩))) := by
    intro c₁ c₂ h; rw [CappedBorderedSurface.mk_eq_iff] at h; exact congrArg Prod.fst h
  have hfin : Finite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :=
    P.finite_connectedComponents_boundary
  have := Fintype.ofFinite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier))
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

private lemma homology_transfer {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (hfin : ∀ n, Module.Finite ℚ (SingH n B))
    (h0 : ∀ n ≥ 3, IsZero (SingH n B)) :
    (∀ n, Module.Finite ℚ (SingH n A)) ∧ (∀ n ≥ 3, IsZero (SingH n A)) ∧
      rationalEulerChar A = rationalEulerChar B := by
  refine ⟨fun n ↦ ?_, fun n hn ↦ (h0 n hn).of_iso (e.toHomotopyEquiv.singularHomologyIso QMod n),
    Homeomorph.rationalEulerChar_eq e⟩
  have := hfin n
  exact Module.Finite.equiv (e.toHomotopyEquiv.singularHomologyIso QMod n).symm.toLinearEquiv

private lemma homology_sigma_transfer {ι A : Type} [Fintype ι] {X : ι → Type}
    [TopologicalSpace A] [∀ i, TopologicalSpace (X i)] (e : A ≃ₜ Sigma X)
    (hfin : ∀ i n, Module.Finite ℚ (SingH n (X i)))
    (h0 : ∀ i, ∀ n ≥ 3, IsZero (SingH n (X i))) :
    (∀ n, Module.Finite ℚ (SingH n A)) ∧ (∀ n ≥ 3, IsZero (SingH n A)) ∧
      rationalEulerChar A = ∑ i : ι, rationalEulerChar (X i) := by
  have hs_fin : ∀ n, Module.Finite ℚ (SingH n (Sigma X)) := fun n ↦
    (rationalBetti_sigma_finite _ n fun i ↦ hfin i n).1
  have hs_0 : ∀ n ≥ 3, IsZero (SingH n (Sigma X)) := fun n hn ↦ by
    refine isZero_qmod_of_finrank_zero (hs_fin n) ?_
    rw [← rationalBetti_def, (rationalBetti_sigma_finite _ n fun i ↦ hfin i n).2]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [rationalBetti_def]; exact ModuleCat.finrank_eq_zero_of_isZero (h0 i n hn)
  obtain ⟨hA_fin, hA_0, hA_chi⟩ := homology_transfer e hs_fin hs_0
  exact ⟨hA_fin, hA_0, hA_chi.trans (rationalEulerChar_sigma_finite _ fun i n _ ↦ hfin i n)⟩

private lemma homology_interior_surface {S : Type} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) (Q : CompactBorderedSubsurface S) :
    (∀ n, Module.Finite ℚ (SingH n ↥(interior Q.carrier))) ∧
    (∀ n ≥ 3, IsZero (SingH n ↥(interior Q.carrier))) ∧
    rationalEulerChar ↥(interior Q.carrier) =
      rationalEulerChar (CappedBorderedSurface Q) -
        (Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥Q.carrier)) : ℤ) := by
  have : T2Space S := hS.toT2Space
  have : _root_.IsTopologicalSurface (CappedBorderedSurface Q) :=
    CappedBorderedSurface.isTopologicalSurface Q hS
  obtain ⟨hfin, h0, hchi⟩ := rationalEulerChar_compl_finite (M := CappedBorderedSurface Q)
    (CappedBorderedSurface.finite_centers Q)
  obtain ⟨hf, hz, hce⟩ :=
    homology_transfer (CappedBorderedSurface.complCentersHomeomorphInterior Q hS).symm hfin h0
  exact ⟨hf, hz, by rw [hce, hchi, ncard_centers_eq Q]⟩

private def subHomeomorphOfSubset {S : Type*} [TopologicalSpace S] {A B : Set S} (hAB : A ⊆ B) :
    ↥((Subtype.val : ↥B → S) ⁻¹' A) ≃ₜ ↥A :=
  ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun z ↦ ⟨⟨z.1, hAB z.2⟩, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

private lemma isCompact_Ioo_Icc {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    IsCompact ({t : Set.Ioo (-1 : ℝ) 1 | a ≤ t.1 ∧ t.1 ≤ b}) := by
  let e : Set.Icc a b ≃ₜ ↥{t : Set.Ioo (-1 : ℝ) 1 | a ≤ t.1 ∧ t.1 ≤ b} :=
    ⟨⟨fun r ↦ ⟨⟨r.1, by linarith [r.2.1], by linarith [r.2.2]⟩, r.2⟩,
      fun t ↦ ⟨t.1.1, t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  rw [isCompact_iff_compactSpace]; exact e.compactSpace

private lemma exists_bicollar_delta {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    (b : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1 → S)
    (hb_cont : Continuous b)
    (hb0 : ∀ x, b (x, ⟨0, by norm_num, by norm_num⟩) = x.1.1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ x (t : Set.Ioo (-1 : ℝ) 1), |t.1| < δ → b (x, t) ∈ interior P'.carrier := by
  have : T2Space S := hS.toT2Space
  have : T2Space ↥P.carrier := P.isSurfaceWithBoundary.t2Space
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp P.isSurfaceWithBoundary.isClosed_manifoldBoundary2.isCompact
  let t₀ : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let U₀ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1) :=
    b ⁻¹' interior P'.carrier
  have hU₀_mem : (Set.univ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) ×ˢ {t₀} ⊆ U₀ := by
    rintro ⟨x, t⟩ ⟨-, htr⟩; obtain rfl : t = t₀ := htr
    change b (x, t₀) ∈ interior P'.carrier; rw [hb0 x]; exact hPP' x.1.2
  obtain ⟨u, v, _, hv_open, hu_sub, hv_sub, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (isOpen_interior.preimage hb_cont)
      hU₀_mem
  obtain ⟨V', hV'_open, hV'_eq⟩ := isOpen_induced_iff.mp hv_open
  have h0V' : (0 : ℝ) ∈ V' := by
    have h := hv_sub rfl
    rw [← hV'_eq] at h
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV'_open 0 h0V'
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun x t ht ↦ huv ⟨hu_sub (mem_univ x), ?_⟩⟩
  rw [← hV'_eq]; exact hball (by
    simpa [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _))

private def reparamIooPos (δ : ℝ) (hδ : 0 < δ) :
    Set.Ioo (-δ) δ ≃ₜ ↥({t : Set.Ioo (-δ) δ | 0 < t.1}) where
  toFun t := ⟨⟨max ((t.1 + δ) / 3) t.1, lt_max_of_lt_left (by linarith [t.2.1, hδ]),
    max_lt (by linarith [t.2.2]) t.2.2⟩,
    show (0 : ℝ) < max ((t.1 + δ) / 3) t.1 from lt_max_of_lt_left (by linarith [t.2.1])⟩
  invFun s :=
    have hs : 0 < s.1.1 := s.2
    ⟨min (3 * s.1.1 - δ) s.1.1, lt_min (by linarith) (by linarith), min_lt_of_right_lt s.1.2.2⟩
  left_inv t := Subtype.ext <| by
    dsimp only
    by_cases ht : t.1 ≤ δ / 2 <;> [rw [max_eq_left (by linarith), min_eq_left (by linarith)];
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]]
    ring
  right_inv s := Subtype.ext <| Subtype.ext <| by
    dsimp only
    by_cases hs : s.1.1 ≤ δ / 2 <;> [rw [min_eq_left (by linarith), max_eq_left (by linarith)];
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]]
    ring
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (((continuous_subtype_val.add continuous_const).div_const 3).max continuous_subtype_val) _) _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const).min (continuous_subtype_val.comp continuous_subtype_val)) _

private def reparamIooNeg (δ : ℝ) (hδ : 0 < δ) :
    Set.Ioo (-δ) δ ≃ₜ ↥({t : Set.Ioo (-δ) δ | t.1 < 0}) where
  toFun t := ⟨⟨min ((t.1 - δ) / 3) t.1, lt_min (by linarith [t.2.1, hδ]) t.2.1,
    lt_trans (min_lt_of_left_lt (by linarith [t.2.2])) hδ⟩,
    show min ((t.1 - δ) / 3) t.1 < 0 from min_lt_of_left_lt (by linarith [t.2.2])⟩
  invFun s :=
    have hs : s.1.1 < 0 := s.2
    ⟨max (3 * s.1.1 + δ) s.1.1, lt_max_of_lt_right s.1.2.1, max_lt (by linarith) (by linarith)⟩
  left_inv t := Subtype.ext <| by
    dsimp only
    by_cases ht : t.1 ≤ -δ / 2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  right_inv s := Subtype.ext <| Subtype.ext <| by
    dsimp only
    by_cases hs : s.1.1 ≤ -δ / 2
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (((continuous_subtype_val.sub continuous_const).div_const 3).min continuous_subtype_val) _) _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).add
      continuous_const).max (continuous_subtype_val.comp continuous_subtype_val)) _

private lemma isOpenEmbedding_inclIoo {δ : ℝ} (hδ1 : δ < 1) :
    IsOpenEmbedding (fun t : Set.Ioo (-δ) δ ↦
      (⟨t.1, by linarith [t.2.1, hδ1], by linarith [t.2.2, hδ1]⟩ : Set.Ioo (-1 : ℝ) 1)) := by
  let f : Set.Ioo (-δ) δ → Set.Ioo (-1 : ℝ) 1 := fun t ↦
    ⟨t.1, by linarith [t.2.1, hδ1], by linarith [t.2.2, hδ1]⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) h)
  have hf_ind : Topology.IsInducing f := Topology.IsInducing.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    Topology.IsEmbedding.subtypeVal.isInducing
  have hf_range : Set.range f = (Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' Set.Ioo (-δ) δ := by
    ext t; exact ⟨by rintro ⟨s, rfl⟩; exact s.2, fun ht ↦ ⟨⟨t.1, ht⟩, Subtype.ext rfl⟩⟩
  refine ⟨⟨hf_ind, hf_inj⟩, ?_⟩; rw [hf_range]; exact isOpen_Ioo.preimage continuous_subtype_val

private def embeddingRangeHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) : X ≃ₜ ↥(Set.range f) :=
  (_root_.Homeomorph.Set.univ X).symm.trans
    ((hf.homeomorphImage Set.univ).trans (_root_.Homeomorph.setCongr Set.image_univ))

private def bicollarUnionHomeomorph {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    {δ : ℝ} (bδ : M × Set.Ioo (-δ) δ → S) (hbδ : IsOpenEmbedding bδ)
    {A : Set S} {J : Set (Set.Ioo (-δ) δ)} (hJ_eq : ∀ x t, bδ (x, t) ∈ A ↔ t ∈ J)
    (α : Set.Ioo (-δ) δ ≃ₜ ↥J) {W : Set S} (hWo : IsOpen W) (hW_sub : W ⊆ A)
    (hAW_cov : A \ Set.range bδ ⊆ W) (hW_fix : ∀ x t, bδ (x, t) ∈ W → ∃ h : t ∈ J, α t = ⟨t, h⟩) :
    ↥(A ∪ Set.range bδ) ≃ₜ ↥A := by
  classical
  let eB : M × Set.Ioo (-δ) δ ≃ₜ ↥(Set.range bδ) := embeddingRangeHomeomorph hbδ.isEmbedding
  have heB_val : ∀ p, (eB p : S) = bδ p := fun _ ↦ rfl
  let fwd : ↥(A ∪ Set.range bδ) → ↥A := fun x ↦
    if hx : x.1 ∈ Set.range bδ then
      let p := eB.symm ⟨x.1, hx⟩
      ⟨bδ (p.1, (α p.2).1), (hJ_eq p.1 (α p.2).1).mpr (α p.2).2⟩
    else ⟨x.1, x.2.resolve_right hx⟩
  let inv : ↥A → ↥(A ∪ Set.range bδ) := fun y ↦
    if hy : y.1 ∈ Set.range bδ then
      let p := eB.symm ⟨y.1, hy⟩
      have hpJ : p.2 ∈ J := (hJ_eq p.1 p.2).mp (by
        have he : bδ p = y.1 :=
          (heB_val p).symm.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨y.1, hy⟩))
        rw [he]; exact y.2)
      ⟨bδ (p.1, α.symm ⟨p.2, hpJ⟩), Or.inr (mem_range_self _)⟩
    else ⟨y.1, Or.inl y.2⟩
  have hleft : ∀ x, inv (fwd x) = x := fun x ↦ Subtype.ext <| by
    by_cases hx : x.1 ∈ Set.range bδ
    · simp only [fwd, hx, ↓reduceDIte]
      have hmem : bδ ((eB.symm ⟨x.1, hx⟩).1, (α (eB.symm ⟨x.1, hx⟩).2).1) ∈ Set.range bδ :=
        mem_range_self _
      simp only [inv, hmem, ↓reduceDIte]
      have hsymm : eB.symm ⟨bδ ((eB.symm ⟨x.1, hx⟩).1, (α (eB.symm ⟨x.1, hx⟩).2).1), hmem⟩ =
          ((eB.symm ⟨x.1, hx⟩).1, (α (eB.symm ⟨x.1, hx⟩).2).1) :=
        eB.symm_apply_eq.mpr (Subtype.ext rfl)
      have hfst := congrArg Prod.fst hsymm
      have hsnd' := congrArg Prod.snd hsymm
      have hmemJ : (eB.symm ⟨bδ ((eB.symm ⟨x.1, hx⟩).1,
          (α (eB.symm ⟨x.1, hx⟩).2).1), hmem⟩).2 ∈ J := by
        rw [hsnd']; exact (α (eB.symm ⟨x.1, hx⟩).2).2
      have hsnd : (⟨(eB.symm ⟨bδ ((eB.symm ⟨x.1, hx⟩).1,
            (α (eB.symm ⟨x.1, hx⟩).2).1), hmem⟩).2, hmemJ⟩ : ↥J) = α (eB.symm ⟨x.1, hx⟩).2 :=
        Subtype.ext hsnd'
      have hpair : ((eB.symm ⟨bδ ((eB.symm ⟨x.1, hx⟩).1,
            (α (eB.symm ⟨x.1, hx⟩).2).1), hmem⟩).1, α.symm ⟨_, hmemJ⟩) = eB.symm ⟨x.1, hx⟩ :=
        Prod.ext hfst (by rw [hsnd, α.symm_apply_apply])
      exact (congrArg bδ hpair).trans (congrArg Subtype.val (eB.apply_symm_apply ⟨x.1, hx⟩))
    · simp only [fwd, hx, ↓reduceDIte, inv]
  have hright : ∀ y, fwd (inv y) = y := fun y ↦ Subtype.ext <| by
    by_cases hy : y.1 ∈ Set.range bδ
    · simp only [inv, hy, ↓reduceDIte]
      have hpJ : (eB.symm ⟨y.1, hy⟩).2 ∈ J := (hJ_eq _ _).mp (by
        have he : bδ (eB.symm ⟨y.1, hy⟩) = y.1 :=
          (heB_val _).symm.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨y.1, hy⟩))
        rw [he]; exact y.2)
      have hmem : bδ ((eB.symm ⟨y.1, hy⟩).1, α.symm ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩) ∈
          Set.range bδ := mem_range_self _
      simp only [fwd, hmem, ↓reduceDIte]
      have hsymm : eB.symm ⟨bδ ((eB.symm ⟨y.1, hy⟩).1,
            α.symm ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩), hmem⟩ =
          ((eB.symm ⟨y.1, hy⟩).1, α.symm ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩) :=
        eB.symm_apply_eq.mpr (Subtype.ext rfl)
      have hfst := congrArg Prod.fst hsymm
      have hsnd' := congrArg Prod.snd hsymm
      have hsnd : α (eB.symm ⟨bδ ((eB.symm ⟨y.1, hy⟩).1,
          α.symm ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩), hmem⟩).2 = ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩ := by
        rw [hsnd', α.apply_symm_apply]
      have hpair : ((eB.symm ⟨bδ ((eB.symm ⟨y.1, hy⟩).1,
            α.symm ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩), hmem⟩).1,
          (α (eB.symm ⟨bδ ((eB.symm ⟨y.1, hy⟩).1,
            α.symm ⟨(eB.symm ⟨y.1, hy⟩).2, hpJ⟩), hmem⟩).2).1) = eB.symm ⟨y.1, hy⟩ :=
        Prod.ext hfst (congrArg Subtype.val hsnd)
      exact (congrArg bδ hpair).trans (congrArg Subtype.val (eB.apply_symm_apply ⟨y.1, hy⟩))
    · simp only [inv, hy, ↓reduceDIte, fwd]
  have hcont_fwd : Continuous fwd := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x.1 ∈ Set.range bδ
    · let U_B : Set ↥(A ∪ Set.range bδ) := Subtype.val ⁻¹' Set.range bδ
      have hp : Continuous (fun u : ↥U_B ↦ eB.symm ⟨u.1.1, u.2⟩) :=
        eB.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      have hg : Continuous (fun u : ↥U_B ↦
          (⟨bδ ((eB.symm ⟨u.1.1, u.2⟩).1, (α (eB.symm ⟨u.1.1, u.2⟩).2).1),
            (hJ_eq _ _).mpr (α _).2⟩ : ↥A)) :=
        (hbδ.continuous.comp ((continuous_fst.comp hp).prodMk
          (continuous_subtype_val.comp (α.continuous.comp (continuous_snd.comp hp))))).subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mpr (hg.congr fun u ↦ Subtype.ext <| by
        have hu : u.1.1 ∈ Set.range bδ := u.2
        dsimp [Set.domRestrict, fwd]; simp [hu])).continuousAt
        ((hbδ.isOpen_range.preimage continuous_subtype_val).mem_nhds hx)
    · let U_W : Set ↥(A ∪ Set.range bδ) := Subtype.val ⁻¹' W
      have hcongr : ContinuousOn fwd U_W := continuousOn_iff_continuous_domRestrict.mpr
        (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (fun u : ↥U_W ↦ hW_sub u.2) : Continuous (fun u : ↥U_W ↦ (⟨u.1.1, _⟩ : ↥A))).congr
          fun u ↦ Subtype.ext <| by
            dsimp [Set.domRestrict, fwd]; split_ifs with huB
            · let p := eB.symm ⟨u.1.1, huB⟩
              have hp_eq : bδ p = u.1.1 :=
                (heB_val p).symm.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨u.1.1, huB⟩))
              obtain ⟨_, hα⟩ := hW_fix p.1 p.2 (hp_eq.symm ▸ u.2)
              change u.1.1 = bδ (p.1, (α p.2).1); rw [hα]; exact hp_eq.symm
            · rfl)
      exact hcongr.continuousAt ((hWo.preimage continuous_subtype_val).mem_nhds
        (hAW_cov ⟨x.2.resolve_right hx, hx⟩))
  have hcont_inv : Continuous inv := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hy : y.1 ∈ Set.range bδ
    · let V_B : Set ↥A := Subtype.val ⁻¹' Set.range bδ
      have hp : Continuous (fun v : ↥V_B ↦ eB.symm ⟨v.1.1, v.2⟩) :=
        eB.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      have hpJ : Continuous (fun v : ↥V_B ↦ (⟨(eB.symm ⟨v.1.1, v.2⟩).2, (hJ_eq _ _).mp
          ((congrArg Subtype.val (eB.apply_symm_apply ⟨v.1.1, v.2⟩) :
            bδ (eB.symm ⟨v.1.1, v.2⟩) = v.1.1) ▸ v.1.2)⟩ : ↥J)) :=
        (continuous_snd.comp hp).subtype_mk _
      have hg : Continuous (fun v : ↥V_B ↦
          (⟨bδ ((eB.symm ⟨v.1.1, v.2⟩).1, α.symm ⟨(eB.symm ⟨v.1.1, v.2⟩).2, _⟩),
            Or.inr (mem_range_self _)⟩ : ↥(A ∪ Set.range bδ))) :=
        (hbδ.continuous.comp ((continuous_fst.comp hp).prodMk
          (α.symm.continuous.comp hpJ))).subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mpr (hg.congr fun v ↦ Subtype.ext <| by
        have hv : v.1.1 ∈ Set.range bδ := v.2
        dsimp [Set.domRestrict, inv]; simp [hv])).continuousAt
        ((hbδ.isOpen_range.preimage continuous_subtype_val).mem_nhds hy)
    · let V_W : Set ↥A := Subtype.val ⁻¹' W
      have hcongr : ContinuousOn inv V_W := continuousOn_iff_continuous_domRestrict.mpr
        (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (fun v : ↥V_W ↦ Or.inl v.1.2) :
            Continuous (fun v : ↥V_W ↦ (⟨v.1.1, _⟩ : ↥(A ∪ Set.range bδ)))).congr
          fun v ↦ Subtype.ext <| by
            dsimp [Set.domRestrict, inv]; split_ifs with hvB
            · let p := eB.symm ⟨v.1.1, hvB⟩
              have hp_eq : bδ p = v.1.1 :=
                (heB_val p).symm.trans (congrArg Subtype.val (eB.apply_symm_apply ⟨v.1.1, hvB⟩))
              obtain ⟨hpJ, hα⟩ := hW_fix p.1 p.2 (hp_eq.symm ▸ v.2)
              change v.1.1 = bδ (p.1, α.symm ⟨p.2, _⟩)
              have hsub : (⟨p.2, (hJ_eq p.1 p.2).mp (hp_eq ▸ v.1.2)⟩ : ↥J) = ⟨p.2, hpJ⟩ := rfl
              rw [hsub, ← hα, α.symm_apply_apply]; exact hp_eq.symm
            · rfl)
      exact hcongr.continuousAt ((hWo.preimage continuous_subtype_val).mem_nhds (hAW_cov ⟨y.2, hy⟩))
  exact ⟨⟨fwd, inv, hleft, hright⟩, hcont_fwd, hcont_inv⟩

private def sigmaHomeomorphCongrRight {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₜ Y i) :
    Sigma X ≃ₜ Sigma Y :=
  ⟨⟨fun p ↦ ⟨p.1, e p.1 p.2⟩, fun p ↦ ⟨p.1, (e p.1).symm p.2⟩,
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩,
    continuous_sigma_iff.mpr fun i ↦ continuous_sigmaMk.comp (e i).continuous,
    continuous_sigma_iff.mpr fun i ↦ continuous_sigmaMk.comp (e i).symm.continuous⟩

private def sigmaProdConstHomeomorph (ι X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    (Sigma fun _ : ι ↦ X) × Y ≃ₜ Sigma fun _ : ι ↦ X × Y where
  toFun p := ⟨p.1.1, (p.1.2, p.2)⟩
  invFun p := (⟨p.1, p.2.1⟩, p.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  continuous_toFun := continuous_iff_continuousAt.mpr fun ⟨⟨d, u⟩, _⟩ ↦ by
    let f : X → Sigma (fun _ : ι ↦ X) := @Sigma.mk ι (fun _ ↦ X) d
    have hf_emb : IsOpenEmbedding f := ⟨IsEmbedding.sigmaMk, isOpen_range_sigmaMk⟩
    let eR : X ≃ₜ Set.range f := embeddingRangeHomeomorph (f := f) hf_emb.isEmbedding
    let Wd : Set ((Sigma fun _ : ι ↦ X) × Y) := Set.range f ×ˢ Set.univ
    have hg : Continuous (fun p : ↥Wd ↦
        (⟨d, (eR.symm ⟨p.1.1, p.2.1⟩, p.1.2)⟩ : Sigma fun _ : ι ↦ X × Y)) :=
      continuous_sigmaMk.comp ((eR.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val))
    exact (continuousOn_iff_continuous_domRestrict.mpr (hg.congr fun p ↦ by
      have hp_eq : f (eR.symm ⟨p.1.1, p.2.1⟩) = p.1.1 :=
        congrArg Subtype.val (eR.apply_symm_apply ⟨p.1.1, p.2.1⟩)
      rcases p with ⟨⟨⟨d', u'⟩, t'⟩, ⟨h1, _⟩⟩; dsimp only [Set.domRestrict, f] at hp_eq ⊢
      have hd : d = d' := congrArg Sigma.fst hp_eq; subst hd
      rw [show eR.symm ⟨⟨d, u'⟩, h1⟩ = u' from eq_of_heq (Sigma.mk.inj hp_eq).2])).continuousAt
      ((hf_emb.isOpen_range.prod isOpen_univ).mem_nhds ⟨⟨u, rfl⟩, mem_univ _⟩)
  continuous_invFun := continuous_sigma_iff.mpr fun d ↦
    ((@continuous_sigmaMk ι (fun _ ↦ X) _ d).comp continuous_fst).prodMk continuous_snd

private def sigmaHomeomorphOfDisjointOpenCover {Y : Type*} [TopologicalSpace Y]
    {ι : Type*} (O : ι → Set Y) (hOo : ∀ i, IsOpen (O i))
    (hO_disj : Pairwise fun i j ↦ Disjoint (O i) (O j)) (hO_cov : (⋃ i, O i) = Set.univ) :
    Sigma (fun i ↦ ↥(O i)) ≃ₜ Y := by
  classical
  have hmem : ∀ y : Y, ∃ i, y ∈ O i := fun y ↦ mem_iUnion.mp (hO_cov.symm ▸ mem_univ y)
  let idx : Y → ι := fun y ↦ (hmem y).choose
  have hidx : ∀ y, y ∈ O (idx y) := fun y ↦ (hmem y).choose_spec
  have hidx_eq : ∀ {i : ι} {y : Y}, y ∈ O i → idx y = i := fun {i y} hy ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hO_disj hne) (hidx y) hy
  let inv : Y → Sigma (fun i ↦ ↥(O i)) := fun y ↦ ⟨idx y, ⟨y, hidx y⟩⟩
  have hsig : ∀ {i j : ι} {u : Y} (hi : u ∈ O i) (hj : u ∈ O j), i = j →
      (⟨i, ⟨u, hi⟩⟩ : Sigma fun k ↦ ↥(O k)) = ⟨j, ⟨u, hj⟩⟩ := fun _ _ h ↦ by subst h; rfl
  refine ⟨⟨fun p ↦ p.2.1, inv, fun ⟨i, y, hy⟩ ↦ hsig _ _ (hidx_eq hy), fun _ ↦ rfl⟩,
    continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val,
    continuous_iff_continuousAt.mpr fun y ↦ ?_⟩
  have hcongr : ContinuousOn inv (O (idx y)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : ↥(O (idx y)) → Sigma (fun i ↦ ↥(O i)) := fun u ↦ ⟨idx y, u⟩
    have hg : Continuous g := @continuous_sigmaMk ι (fun i ↦ ↥(O i)) _ (idx y)
    exact hg.congr fun ⟨u, hu⟩ ↦ hsig hu (hidx u) (hidx_eq hu).symm
  exact hcongr.continuousAt ((hOo (idx y)).mem_nhds (hidx y))

private def sigmaHomeomorphOfFiniteDisjointClosedCover {Y : Type*} [TopologicalSpace Y]
    {ι : Type*} [Finite ι] (F : ι → Set Y) (hFc : ∀ i, IsClosed (F i))
    (hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (hF_cov : (⋃ i, F i) = Set.univ) :
    Sigma (fun i ↦ ↥(F i)) ≃ₜ Y := by
  classical
  have := Fintype.ofFinite ι
  refine sigmaHomeomorphOfDisjointOpenCover F (fun i ↦ ?_) hF_disj hF_cov
  rw [← isClosed_compl_iff]
  have hcomp : (F i)ᶜ = ⋃ j ∈ (Finset.univ.erase i), F j := by
    ext y; simp only [mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hy ↦ let ⟨j, hj⟩ := mem_iUnion.mp (hF_cov.symm ▸ mem_univ y)
      ⟨j, fun hji ↦ hy (hji ▸ hj), hj⟩,
      fun ⟨j, hji, hj⟩ hy ↦ Set.disjoint_left.mp (hF_disj hji) hj hy⟩
  rw [hcomp]; exact isClosed_biUnion_finset fun j _ ↦ hFc j

private def sumHomeomorphOfDisjointClosed {S : Type*} [TopologicalSpace S] {A B : Set S}
    (hAc : IsClosed A) (hBc : IsClosed B) (hdisj : Disjoint A B) :
    ↥A ⊕ ↥B ≃ₜ ↥(A ∪ B) := by
  classical
  let fwd : ↥A ⊕ ↥B → ↥(A ∪ B) :=
    Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun y ↦ ⟨y.1, Or.inr y.2⟩)
  let inv : ↥(A ∪ B) → ↥A ⊕ ↥B := fun z ↦
    if hz : z.1 ∈ A then Sum.inl ⟨z.1, hz⟩ else Sum.inr ⟨z.1, z.2.resolve_left hz⟩
  refine ⟨⟨fwd, inv, ?_, fun z ↦ by by_cases hz : z.1 ∈ A <;> simp [fwd, inv, hz]⟩,
    Continuous.sumElim (continuous_subtype_val.subtype_mk _)
      (continuous_subtype_val.subtype_mk _), ?_⟩
  · rintro (x | y)
    · simp [fwd, inv, x.2]
    · have hyA : y.1 ∉ A := fun hy ↦ Set.disjoint_left.mp hdisj hy y.2; simp [fwd, inv, hyA]
  · rw [← continuousOn_univ, show (Set.univ : Set ↥(A ∪ B)) =
        ((Subtype.val : ↥(A ∪ B) → S) ⁻¹' A) ∪ ((Subtype.val : ↥(A ∪ B) → S) ⁻¹' B) by
          ext z; simp only [mem_union, mem_preimage, mem_univ, true_iff]; exact z.2]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hAc.preimage continuous_subtype_val)
      (hBc.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      have gA : Continuous (fun z : ↥((Subtype.val : ↥(A ∪ B) → S) ⁻¹' A) ↦
          (Sum.inl ⟨z.1.1, z.2⟩ : ↥A ⊕ ↥B)) :=
        continuous_inl.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact gA.congr fun z ↦ by
        have hzA : z.1.1 ∈ A := z.2; dsimp [Set.domRestrict, inv]; simp [hzA]
    · rw [continuousOn_iff_continuous_domRestrict]
      have gB : Continuous (fun z : ↥((Subtype.val : ↥(A ∪ B) → S) ⁻¹' B) ↦
          (Sum.inr ⟨z.1.1, z.2⟩ : ↥A ⊕ ↥B)) :=
        continuous_inr.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact gB.congr fun z ↦ by
        have hzA : z.1.1 ∉ A := fun hA ↦ Set.disjoint_left.mp hdisj hA z.2
        dsimp [Set.domRestrict, inv]; simp [hzA]

private lemma connectedComponents_map_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {a b : X} (hab : (connectedComponentSetoid X).r a b) :
    ConnectedComponents.mk (f a) = ConnectedComponents.mk (f b) := by
  have hsub := (isConnected_connectedComponent.isPreconnected.image f
    hf.continuousOn).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩
  exact ConnectedComponents.coe_eq_coe.mpr
    (connectedComponent_eq_iff_mem.mpr
      (hsub ⟨b, connectedComponent_eq_iff_mem.mp hab.symm, rfl⟩)).symm

private lemma connectedComponents_out_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (x : X) :
    ConnectedComponents.mk (f (ConnectedComponents.mk x).out) = ConnectedComponents.mk (f x) :=
  connectedComponents_map_eq hf (ConnectedComponents.coe_eq_coe.mp (Quotient.out_eq _))

private def connectedComponentsCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := Quotient.lift (fun x ↦ ConnectedComponents.mk (e x))
    fun _ _ hab ↦ connectedComponents_map_eq e.continuous hab
  invFun := Quotient.lift (fun y ↦ ConnectedComponents.mk (e.symm y))
    fun _ _ hab ↦ connectedComponents_map_eq e.symm.continuous hab
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)
  right_inv c := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    exact congrArg ConnectedComponents.mk (e.apply_symm_apply y)

private def connectedComponentsSigma {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] :
    ConnectedComponents (Sigma X) ≃ Σ i, ConnectedComponents (X i) where
  toFun := Quotient.lift (fun p ↦ ⟨p.1, ConnectedComponents.mk p.2⟩) fun a b hab ↦ by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
    have hb_in : (⟨j, y⟩ : Sigma X) ∈ connectedComponent ⟨i, x⟩ :=
      connectedComponent_eq_iff_mem.mp hab.symm
    obtain ⟨y', hy'⟩ := (isConnected_connectedComponent.isPreconnected.subset_isClopen
      ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩
      ⟨⟨i, x⟩, mem_connectedComponent, ⟨x, rfl⟩⟩) hb_in
    have hij : i = j := congrArg Sigma.fst hy'; subst hij
    have hy_eq : y' = y := eq_of_heq (Sigma.mk.inj hy').2; subst hy_eq
    classical
    let proj : Sigma X → ConnectedComponents (X i) := fun p ↦
      if h : p.1 = i then ConnectedComponents.mk (h ▸ p.2) else ConnectedComponents.mk x
    have hproj_cont : Continuous proj := continuous_sigma_iff.mpr fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa [proj] using ConnectedComponents.continuous_coe
      · simpa [proj, hk] using continuous_const
    exact congrArg (Sigma.mk i) ((isConnected_connectedComponent.isPreconnected.image proj
      hproj_cont.continuousOn).subsingleton
      ⟨⟨i, x⟩, mem_connectedComponent, by simp [proj]⟩ ⟨⟨i, y'⟩, hb_in, by simp [proj]⟩)
  invFun p := ConnectedComponents.mk ⟨p.1, Quotient.out p.2⟩
  left_inv c := by
    obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep c
    exact connectedComponents_out_map (continuous_sigmaMk (i := i)) x
  right_inv p := by
    rcases p with ⟨i, c⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrArg (Sigma.mk i) (Quotient.out_eq _)

private def connectedComponentsSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    ConnectedComponents (X ⊕ Y) ≃ ConnectedComponents X ⊕ ConnectedComponents Y where
  toFun := Quotient.lift (Sum.elim (fun x ↦ Sum.inl (ConnectedComponents.mk x))
      (fun y ↦ Sum.inr (ConnectedComponents.mk y))) fun a b hab ↦ by
    have hb_in : b ∈ connectedComponent a := connectedComponent_eq_iff_mem.mp hab.symm
    rcases a with x₁ | y₁
    · obtain ⟨x₂, rfl⟩ := (isConnected_connectedComponent.isPreconnected.subset_isClopen
        ⟨isClosed_range_inl (X := X) (Y := Y), isOpen_range_inl (X := X) (Y := Y)⟩
        ⟨Sum.inl x₁, mem_connectedComponent, ⟨x₁, rfl⟩⟩) hb_in
      let proj : X ⊕ Y → ConnectedComponents X :=
        Sum.elim ConnectedComponents.mk (fun _ ↦ ConnectedComponents.mk x₁)
      have hproj : Continuous proj :=
        Continuous.sumElim ConnectedComponents.continuous_coe continuous_const
      exact congrArg Sum.inl ((isConnected_connectedComponent.isPreconnected.image proj
        hproj.continuousOn).subsingleton
        ⟨Sum.inl x₁, mem_connectedComponent, rfl⟩ ⟨Sum.inl x₂, hb_in, rfl⟩)
    · obtain ⟨y₂, rfl⟩ := (isConnected_connectedComponent.isPreconnected.subset_isClopen
        ⟨isClosed_range_inr (X := X) (Y := Y), isOpen_range_inr (X := X) (Y := Y)⟩
        ⟨Sum.inr y₁, mem_connectedComponent, ⟨y₁, rfl⟩⟩) hb_in
      let proj : X ⊕ Y → ConnectedComponents Y :=
        Sum.elim (fun _ ↦ ConnectedComponents.mk y₁) ConnectedComponents.mk
      have hproj : Continuous proj :=
        Continuous.sumElim continuous_const ConnectedComponents.continuous_coe
      exact congrArg Sum.inr ((isConnected_connectedComponent.isPreconnected.image proj
        hproj.continuousOn).subsingleton
        ⟨Sum.inr y₁, mem_connectedComponent, rfl⟩ ⟨Sum.inr y₂, hb_in, rfl⟩)
  invFun := Sum.elim (fun c ↦ ConnectedComponents.mk (Sum.inl (Quotient.out c)))
    (fun c ↦ ConnectedComponents.mk (Sum.inr (Quotient.out c)))
  left_inv c := by
    obtain ⟨x | y, rfl⟩ := Quotient.exists_rep c
    · exact connectedComponents_out_map (continuous_inl (Y := Y)) x
    · exact connectedComponents_out_map (continuous_inr (X := X)) y
  right_inv s := by
    rcases s with c | c <;> obtain ⟨z, rfl⟩ := Quotient.exists_rep c <;>
      exact congrArg _ (Quotient.out_eq _)

private lemma boundary_card_gluing {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier)
    [Fintype (ConnectedComponents ↥(P'.carrier \ interior P.carrier))] :
    ∑ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2
        ↥(diffPiece hS hPP' c).carrier)) =
      Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P'.carrier)) +
        Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) := by
  have : T2Space S := hS.toT2Space
  let frEquiv (Q : CompactBorderedSubsurface S) :
      TopologicalSpace.manifoldBoundary2 ↥Q.carrier ≃ₜ ↥(frontier Q.carrier) :=
    (embeddingRangeHomeomorph (Topology.IsEmbedding.subtypeVal.comp
      Topology.IsEmbedding.subtypeVal)).trans (_root_.Homeomorph.setCongr (by
        change Set.range (fun b : TopologicalSpace.manifoldBoundary2 ↥Q.carrier ↦ b.1.1) =
          frontier Q.carrier
        rw [← val_manifoldBoundary2_eq_frontier hS Q]
        ext z; simp only [mem_range, mem_image]
        exact ⟨by rintro ⟨b, rfl⟩; exact ⟨b.1, b.2, rfl⟩,
          by rintro ⟨p, hbd, rfl⟩; exact ⟨⟨p, hbd⟩, rfl⟩⟩))
  have hfr_piece : ∀ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      frontier (diffPiece hS hPP' c).carrier =
        (diffPiece hS hPP' c).carrier ∩ (frontier P'.carrier ∪ frontier P.carrier) := fun c ↦ by
    rw [(diffPiece hS hPP' c).isClosed_carrier.frontier_eq, diffPiece_interior_eq hS hPP' c]
    ext x; rw [P'.isClosed_carrier.frontier_eq, P.isClosed_carrier.frontier_eq]
    simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
    refine ⟨fun ⟨hxD, hnot⟩ ↦ ⟨hxD, ?_⟩,
      fun ⟨hxD, hx⟩ ↦ ⟨hxD, fun ⟨_, hxint, hxnP⟩ ↦ hx.elim (fun h ↦ h.2 hxint) (fun h ↦ hxnP h.1)⟩⟩
    have hxM := diffPiece_carrier_subset hS hPP' c hxD
    by_cases hxP' : x ∈ interior P'.carrier
    · exact Or.inr ⟨by_contra fun hxP ↦ hnot ⟨hxD, hxP', hxP⟩, hxM.2⟩
    · exact Or.inl ⟨hxM.1, hxP'⟩
  have hfr_disj_PP' : Disjoint (frontier P'.carrier) (frontier P.carrier) :=
    Set.disjoint_left.mpr fun _ hxP' hxP ↦
      (P'.isClosed_carrier.frontier_eq ▸ hxP').2 (hPP' (P.isClosed_carrier.frontier_eq ▸ hxP).1)
  have hfr_sub_M : frontier P'.carrier ∪ frontier P.carrier ⊆ P'.carrier \ interior P.carrier := by
    rintro x (hxP' | hxP)
    · exact ⟨(P'.isClosed_carrier.frontier_eq ▸ hxP').1,
        fun hxint ↦ (P'.isClosed_carrier.frontier_eq ▸ hxP').2 (hPP' (interior_subset hxint))⟩
    · exact frontier_subset_sdiff_interior hS hPP' hxP
  let F : ConnectedComponents ↥(P'.carrier \ interior P.carrier) →
      Set ↥(frontier P'.carrier ∪ frontier P.carrier) :=
    fun c ↦ Subtype.val ⁻¹' frontier (diffPiece hS hPP' c).carrier
  have hF_disj : Pairwise fun c₁ c₂ ↦ Disjoint (F c₁) (F c₂) := fun c₁ c₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro ⟨x, _⟩ hx1 hx2
    have hx1' : x ∈ frontier (diffPiece hS hPP' c₁).carrier := hx1
    have hx2' : x ∈ frontier (diffPiece hS hPP' c₂).carrier := hx2
    rw [hfr_piece c₁] at hx1'; rw [hfr_piece c₂] at hx2'
    obtain ⟨u₁, hu₁, rfl⟩ := hx1'.1; obtain ⟨u₂, hu₂, hu_eq⟩ := hx2'.1
    exact hne ((hu₁ : ConnectedComponents.mk u₁ = c₁).symm.trans
      ((Subtype.ext hu_eq : u₂ = u₁) ▸ (hu₂ : ConnectedComponents.mk u₂ = c₂)))
  have hF_cov : (⋃ c, F c) = Set.univ := by
    ext ⟨x, hx⟩; simp only [mem_iUnion, mem_univ, iff_true]
    let u : ↥(P'.carrier \ interior P.carrier) := ⟨x, hfr_sub_M hx⟩
    refine ⟨ConnectedComponents.mk u, ?_⟩
    change x ∈ frontier (diffPiece hS hPP' (ConnectedComponents.mk u)).carrier
    rw [hfr_piece]; exact ⟨⟨u, rfl, rfl⟩, hx⟩
  let eAll : Sigma (fun c ↦ TopologicalSpace.manifoldBoundary2
        ↥(diffPiece hS hPP' c).carrier) ≃ₜ
      TopologicalSpace.manifoldBoundary2 ↥P'.carrier ⊕
        TopologicalSpace.manifoldBoundary2 ↥P.carrier :=
    (sigmaHomeomorphCongrRight fun c ↦ (frEquiv (diffPiece hS hPP' c)).trans
      (subHomeomorphOfSubset (fun _ hx ↦ ((hfr_piece c).subset hx).2)).symm).trans
      ((sigmaHomeomorphOfFiniteDisjointClosedCover F
        (fun _ ↦ isClosed_frontier.preimage continuous_subtype_val) hF_disj hF_cov).trans
        ((sumHomeomorphOfDisjointClosed isClosed_frontier isClosed_frontier
          hfr_disj_PP').symm.trans
          (Homeomorph.sumCongr (frEquiv P').symm (frEquiv P).symm)))
  have hcard := Nat.card_congr ((connectedComponentsSigma _).symm.trans
    ((connectedComponentsCongr eAll).trans connectedComponentsSum))
  have : ∀ c, Finite (ConnectedComponents (TopologicalSpace.manifoldBoundary2
      ↥(diffPiece hS hPP' c).carrier)) := fun c ↦
    (diffPiece hS hPP' c).finite_connectedComponents_boundary
  have := P'.finite_connectedComponents_boundary
  have := P.finite_connectedComponents_boundary
  rw [Nat.card_sigma, Nat.card_sum] at hcard; exact hcard

/-- **Mayer--Vietoris Euler characteristic gluing law**: for nested compact bordered subsurfaces
`P ⊆ interior P'` of a topological surface `S` without boundary, the rational Euler characteristic
of `CappedBorderedSurface P'` equals `rationalEulerChar (CappedBorderedSurface P)` plus the sum of
the rational Euler characteristics of the capped complementary pieces `diffPiece hS hPP' c`, minus
`2 * b_P` where `b_P` is the number of boundary components of `P`. -/
theorem cappedEulerChar_gluing {S : Type} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    rationalEulerChar (CappedBorderedSurface P') =
      rationalEulerChar (CappedBorderedSurface P) +
        (∑ᶠ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
          rationalEulerChar (CappedBorderedSurface (diffPiece hS hPP' c))) -
        2 * (Nat.card (ConnectedComponents
          (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) : ℤ) := by
  have : T2Space S := hS.toT2Space
  have hfin_diff := finite_connectedComponents_sdiff_interior hS hPP'
  have := Fintype.ofFinite (ConnectedComponents ↥(P'.carrier \ interior P.carrier))
  have hfin_bnd := P.finite_connectedComponents_boundary
  have := Fintype.ofFinite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier))
  obtain ⟨b, hb_emb, hb0, hb_pos, hb_neg⟩ := P.exists_boundaryBicollar hS
  obtain ⟨δ, hδ_pos, hδ_half, hbδ_int⟩ := exists_bicollar_delta hS hPP' b hb_emb.continuous hb0
  let inclIoo : Set.Ioo (-δ) δ → Set.Ioo (-1 : ℝ) 1 := fun t ↦
    ⟨t.1, by linarith [t.2.1, hδ_half], by linarith [t.2.2, hδ_half]⟩
  let bδ : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-δ) δ → S :=
    fun p ↦ b (p.1, inclIoo p.2)
  have hbδ_emb : IsOpenEmbedding bδ :=
    hb_emb.comp (IsOpenEmbedding.id.prodMap (isOpenEmbedding_inclIoo (by linarith)))
  let B_S : Set S := Set.range bδ
  have hB_S_sub : B_S ⊆ interior P'.carrier := by
    rintro _ ⟨⟨x, t⟩, rfl⟩; exact hbδ_int x (inclIoo t) (abs_lt.mpr ⟨t.2.1, t.2.2⟩)
  let X₀ := ↥(interior P'.carrier)
  let U_S : Set S := interior P.carrier ∪ B_S
  let V_S : Set S := (interior P'.carrier \ P.carrier) ∪ B_S
  let U : Set X₀ := Subtype.val ⁻¹' U_S
  let V : Set X₀ := Subtype.val ⁻¹' V_S
  have hU_open : IsOpen U := (isOpen_interior.union hbδ_emb.isOpen_range).preimage
    continuous_subtype_val
  have hV_open : IsOpen V := ((isOpen_interior.sdiff P.isClosed_carrier).union
    hbδ_emb.isOpen_range).preimage continuous_subtype_val
  have hUV_univ : U ∪ V = Set.univ := by
    ext x; simp only [mem_union, mem_preimage, mem_univ, iff_true, U, V, U_S, V_S]
    by_cases hxP : x.1 ∈ P.carrier
    · by_cases hxint : x.1 ∈ interior P.carrier
      · exact Or.inl (Or.inl hxint)
      · have hxfr : x.1 ∈ frontier P.carrier := P.isClosed_carrier.frontier_eq ▸ ⟨hxP, hxint⟩
        rw [← val_manifoldBoundary2_eq_frontier hS P] at hxfr
        obtain ⟨y, hy, hy_eq⟩ := hxfr
        refine Or.inl (Or.inr ⟨(⟨y, hy⟩, ⟨0, neg_lt_zero.mpr hδ_pos, hδ_pos⟩), ?_⟩)
        change b (⟨y, hy⟩, ⟨0, by norm_num, by norm_num⟩) = x.1; rw [hb0]; exact hy_eq
    · exact Or.inr (Or.inl ⟨x.2, hxP⟩)
  have hUS_inter_VS : U_S ∩ V_S = B_S := by
    ext z; simp only [mem_inter_iff, mem_union, Set.mem_sdiff, U_S, V_S]
    exact ⟨by rintro ⟨hzint | hzB, ⟨_, hznP⟩ | hzB⟩ <;>
      [exact (hznP (interior_subset hzint)).elim; exact hzB; exact hzB; exact hzB],
      fun hzB ↦ ⟨Or.inr hzB, Or.inr hzB⟩⟩
  let hU_eq : ↥U ≃ₜ ↥U_S :=
    subHomeomorphOfSubset (union_subset (interior_subset.trans hPP') hB_S_sub)
  let hV_eq : ↥V ≃ₜ ↥V_S := subHomeomorphOfSubset (union_subset Set.sdiff_subset hB_S_sub)
  let hUV_eq : ↥(U ∩ V) ≃ₜ ↥B_S :=
    (_root_.Homeomorph.setCongr (show U ∩ V = Subtype.val ⁻¹' B_S by
      ext x; exact (congrArg (x.1 ∈ ·) hUS_inter_VS).to_iff)).trans
      (subHomeomorphOfSubset hB_S_sub)
  have hbδ_pos_iff : ∀ x t, bδ (x, t) ∈ interior P.carrier ↔ 0 < t.1 := fun x t ↦ by
    refine ⟨fun hmem ↦ by_contra fun hle ↦ ?_, hb_pos x (inclIoo t)⟩
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · have ht0 : inclIoo t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext heq
      change b (x, inclIoo t) ∈ interior P.carrier at hmem; rw [ht0, hb0] at hmem
      exact ((notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary
        x.1.2).mpr hmem) x.2
    · exact hb_neg x (inclIoo t) hlt (interior_subset hmem)
  let α_pos := reparamIooPos δ hδ_pos
  have hcl_bnd : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) := by
    have : T2Space ↥P.carrier := P.isSurfaceWithBoundary.t2Space
    exact isCompact_iff_compactSpace.mp P.isSurfaceWithBoundary.isClosed_manifoldBoundary2.isCompact
  let K_pos : Set S := b '' ((Set.univ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) ×ˢ
    {t : Set.Ioo (-1 : ℝ) 1 | -δ ≤ t.1 ∧ t.1 ≤ δ / 2})
  have hAW_pos : interior P.carrier \ B_S ⊆ interior P.carrier \ K_pos := by
    rintro z ⟨hzint, hznB⟩; refine ⟨hzint, ?_⟩
    rintro ⟨⟨x, t⟩, ⟨-, ht_le⟩, rfl⟩
    have hpos : 0 < t.1 := by_contra fun hle ↦ by
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
      · have ht0 : t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext heq; rw [ht0, hb0] at hzint
        exact ((notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary
          x.1.2).mpr hzint) x.2
      · exact hb_neg x t hlt (interior_subset hzint)
    exact hznB ⟨(x, ⟨t.1, by linarith [hpos, hδ_pos], by linarith [ht_le.2, hδ_pos]⟩), rfl⟩
  have hW_pos_fix : ∀ x t, bδ (x, t) ∈ interior P.carrier \ K_pos →
      ∃ h : t ∈ {t : Set.Ioo (-δ) δ | 0 < t.1}, α_pos t = ⟨t, h⟩ := by
    rintro x t ⟨hzint, hznK⟩; refine ⟨(hbδ_pos_iff x t).mp hzint, ?_⟩
    have hgt : δ / 2 < t.1 := by_contra fun hle ↦
      hznK ⟨(x, inclIoo t), ⟨mem_univ _, t.2.1.le, not_lt.mp hle⟩, rfl⟩
    dsimp [α_pos, reparamIooPos]
    apply Subtype.ext; apply Subtype.ext; exact max_eq_right (by linarith)
  let eU : ↥U ≃ₜ ↥(interior P.carrier) :=
    hU_eq.trans (bicollarUnionHomeomorph bδ hbδ_emb hbδ_pos_iff α_pos
      (isOpen_interior.sdiff ((isCompact_univ.prod
        (isCompact_Ioo_Icc (by linarith) (by linarith))).image hb_emb.continuous).isClosed)
      Set.sdiff_subset hAW_pos hW_pos_fix)
  have hbδ_neg_iff : ∀ x t, bδ (x, t) ∈ (interior P'.carrier \ P.carrier) ↔ t.1 < 0 :=
    fun x t ↦ by
      refine ⟨fun ⟨_, hznP⟩ ↦ by_contra fun hge ↦ ?_, fun hneg ↦
        ⟨hbδ_int x (inclIoo t) (abs_lt.mpr ⟨t.2.1, t.2.2⟩), hb_neg x (inclIoo t) hneg⟩⟩
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have ht0 : inclIoo t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext heq.symm
        change b (x, inclIoo t) ∉ P.carrier at hznP; rw [ht0, hb0] at hznP; exact hznP x.1.2
      · exact hznP (interior_subset (hb_pos x (inclIoo t) hgt))
  let α_neg := reparamIooNeg δ hδ_pos
  let K_neg : Set S := b '' ((Set.univ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) ×ˢ
    {t : Set.Ioo (-1 : ℝ) 1 | -δ / 2 ≤ t.1 ∧ t.1 ≤ δ})
  have hAW_neg : (interior P'.carrier \ P.carrier) \ B_S ⊆
      (interior P'.carrier \ P.carrier) \ K_neg := by
    rintro z ⟨⟨hzP', hznP⟩, hznB⟩; refine ⟨⟨hzP', hznP⟩, ?_⟩
    rintro ⟨⟨x, t⟩, ⟨-, ht_ge⟩, rfl⟩
    have hneg : t.1 < 0 := by_contra fun hge ↦ by
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have ht0 : t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext heq.symm
        rw [ht0, hb0] at hznP; exact hznP x.1.2
      · exact hznP (interior_subset (hb_pos x t hgt))
    exact hznB ⟨(x, ⟨t.1, by linarith [ht_ge.1, hδ_pos], by linarith [hneg, hδ_pos]⟩), rfl⟩
  have hW_neg_fix : ∀ x t, bδ (x, t) ∈ (interior P'.carrier \ P.carrier) \ K_neg →
      ∃ h : t ∈ {t : Set.Ioo (-δ) δ | t.1 < 0}, α_neg t = ⟨t, h⟩ := by
    rintro x t ⟨hzdiff, hznK⟩; refine ⟨(hbδ_neg_iff x t).mp hzdiff, ?_⟩
    have hlt : t.1 < -δ / 2 := by_contra fun hle ↦
      hznK ⟨(x, inclIoo t), ⟨mem_univ _, not_lt.mp hle, t.2.2.le⟩, rfl⟩
    dsimp [α_neg, reparamIooNeg]
    apply Subtype.ext; apply Subtype.ext; exact min_eq_right (by linarith)
  let O_piece : ConnectedComponents ↥(P'.carrier \ interior P.carrier) →
      Set ↥(interior P'.carrier \ P.carrier) :=
    fun c ↦ Subtype.val ⁻¹' interior (diffPiece hS hPP' c).carrier
  have hO_disj : Pairwise fun c₁ c₂ ↦ Disjoint (O_piece c₁) (O_piece c₂) := fun c₁ c₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro ⟨x, _⟩ hx1 hx2
    obtain ⟨u₁, hu₁, rfl⟩ := interior_subset hx1; obtain ⟨u₂, hu₂, hu_eq⟩ := interior_subset hx2
    exact hne ((hu₁ : ConnectedComponents.mk u₁ = c₁).symm.trans
      ((Subtype.ext hu_eq : u₂ = u₁) ▸ (hu₂ : ConnectedComponents.mk u₂ = c₂)))
  have hO_cov : (⋃ c, O_piece c) = Set.univ := by
    ext ⟨x, hxP', hxnP⟩; simp only [mem_iUnion, mem_univ, iff_true]
    let u : ↥(P'.carrier \ interior P.carrier) :=
      ⟨x, interior_subset hxP', fun hxint ↦ hxnP (interior_subset hxint)⟩
    refine ⟨ConnectedComponents.mk u, ?_⟩
    change x ∈ interior (diffPiece hS hPP' (ConnectedComponents.mk u)).carrier
    rw [diffPiece_interior_eq hS hPP' (ConnectedComponents.mk u)]
    exact ⟨⟨u, rfl, rfl⟩, hxP', hxnP⟩
  let eV : ↥V ≃ₜ Sigma (fun c : ConnectedComponents ↥(P'.carrier \ interior P.carrier) ↦
      ↥(interior (diffPiece hS hPP' c).carrier)) :=
    hV_eq.trans ((bicollarUnionHomeomorph bδ hbδ_emb hbδ_neg_iff α_neg
      ((isOpen_interior.sdiff P.isClosed_carrier).sdiff ((isCompact_univ.prod
        (isCompact_Ioo_Icc (by linarith) (by linarith))).image hb_emb.continuous).isClosed)
      Set.sdiff_subset hAW_neg hW_neg_fix).trans
      ((sigmaHomeomorphOfDisjointOpenCover O_piece
        (fun _ ↦ isOpen_interior.preimage continuous_subtype_val) hO_disj hO_cov).symm.trans
        (sigmaHomeomorphCongrRight fun c ↦
          subHomeomorphOfSubset (diffPiece_interior_subset hS hPP' c))))
  let D_bnd : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) →
      Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    fun d ↦ (ConnectedComponents.mk : TopologicalSpace.manifoldBoundary2 ↥P.carrier → _) ⁻¹' {d}
  have hD_open : ∀ d, IsOpen (D_bnd d) := fun d ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep d
    change IsOpen ((ConnectedComponents.mk : _ → _) ⁻¹' {ConnectedComponents.mk x})
    rw [preimage_mk_singleton_eq_connectedComponent]
    have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
      locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
    exact isOpen_connectedComponent
  let eBnd := (sigmaHomeomorphOfDisjointOpenCover D_bnd hD_open
    (fun d₁ d₂ hne ↦ by
      dsimp only; rw [Set.disjoint_left]; intro _ h1 h2; exact hne (h1.symm.trans h2))
    (by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨ConnectedComponents.mk x, rfl⟩)).symm.trans
    (sigmaHomeomorphCongrRight fun d ↦
      Classical.choice (P.connectedComponent_boundary_homeomorph_circle d))
  let eUV : ↥(U ∩ V) ≃ₜ
      Sigma (fun _ : ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) ↦
        Circle × Set.Ioo (-δ) δ) :=
    hUV_eq.trans ((embeddingRangeHomeomorph hbδ_emb.isEmbedding).symm.trans
      ((eBnd.prodCongr (_root_.Homeomorph.refl _)).trans (sigmaProdConstHomeomorph _ _ _)))
  obtain ⟨hX_fin, hX_0, hX_chi⟩ := homology_interior_surface hS P'
  obtain ⟨hU_int_fin, hU_int_0, hU_int_chi⟩ := homology_interior_surface hS P
  obtain ⟨hU_fin, hU_0, hU_chi⟩ := homology_transfer eU hU_int_fin hU_int_0
  let heC : ContinuousMap.HomotopyEquiv (Circle × Set.Ioo (-δ) δ) Circle :=
    circleProdIooHomotopyEquiv (-δ) δ (by linarith)
  have hC_fin : ∀ n, Module.Finite ℚ (SingH n (Circle × Set.Ioo (-δ) δ)) := fun n ↦ by
    have := (homology_circle_summary n).1
    exact Module.Finite.equiv (heC.singularHomologyIso QMod n).symm.toLinearEquiv
  have hC_0 : ∀ n ≥ 2, IsZero (SingH n (Circle × Set.Ioo (-δ) δ)) := fun n hn ↦
    ((homology_circle_summary n).2.2.2 hn).of_iso (heC.singularHomologyIso QMod n)
  have hC_chi : rationalEulerChar (Circle × Set.Ioo (-δ) δ) = 0 := by
    have hb0 : rationalBetti 0 (Circle × Set.Ioo (-δ) δ) = 1 := by
      rw [rationalBetti_def, (heC.singularHomologyIso QMod 0).toLinearEquiv.finrank_eq,
        ← rationalBetti_def]; exact (homology_circle_summary 0).2.1 rfl
    have hb1 : rationalBetti 1 (Circle × Set.Ioo (-δ) δ) = 1 := by
      rw [rationalBetti_def, (heC.singularHomologyIso QMod 1).toLinearEquiv.finrank_eq,
        ← rationalBetti_def]; exact (homology_circle_summary 1).2.2.1 rfl
    have hb2 : rationalBetti 2 (Circle × Set.Ioo (-δ) δ) = 0 := by
      rw [rationalBetti_def]; exact ModuleCat.finrank_eq_zero_of_isZero (hC_0 2 le_rfl)
    rw [rationalEulerChar_def, hb0, hb1, hb2]; norm_num
  obtain ⟨hUV_fin, hUV_0, hUV_chi⟩ :=
    homology_sigma_transfer eUV (fun _ ↦ hC_fin) (fun _ n hn ↦ hC_0 n (by omega))
  have hpiece_hom := fun c ↦ homology_interior_surface hS (diffPiece hS hPP' c)
  obtain ⟨hV_fin, hV_0, hV_chi⟩ :=
    homology_sigma_transfer eV (fun c ↦ (hpiece_hom c).1) (fun c ↦ (hpiece_hom c).2.1)
  have hV_chi' : rationalEulerChar ↥V =
      (∑ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
        rationalEulerChar (CappedBorderedSurface (diffPiece hS hPP' c))) -
        ((Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P'.carrier)) : ℤ) +
          (Nat.card (ConnectedComponents
            (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) : ℤ)) := by
    rw [hV_chi]; simp_rw [fun c ↦ (hpiece_hom c).2.2, Finset.sum_sub_distrib]
    congr 1; rw [← Nat.cast_sum, ← Nat.cast_add, boundary_card_gluing hS hPP']
  have hmv := rationalEulerChar_mayerVietoris hU_open hV_open hUV_univ hX_fin hU_fin hV_fin hUV_fin
    hX_0 hU_0 hV_0 hUV_0
  rw [hX_chi, hUV_chi, hU_chi, hU_int_chi, hV_chi'] at hmv
  rw [finsum_eq_sum_of_fintype]
  simp only [hC_chi, Finset.sum_const_zero] at hmv
  linarith

/-- **Monotonicity of `2 - χ(P̂)` under nested inclusion**: if `P.carrier ⊆ interior P'.carrier`,
then `2 - rationalEulerChar (CappedBorderedSurface P) ≤
  2 - rationalEulerChar (CappedBorderedSurface P')`. -/
theorem two_sub_cappedEulerChar_mono {S : Type} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) {P P' : CompactBorderedSubsurface S}
    (hPP' : P.carrier ⊆ interior P'.carrier) :
    2 - rationalEulerChar (CappedBorderedSurface P) ≤
      2 - rationalEulerChar (CappedBorderedSurface P') := by
  have : T2Space S := hS.toT2Space
  have hfin_diff : Finite (ConnectedComponents ↥(P'.carrier \ interior P.carrier)) :=
    finite_connectedComponents_sdiff_interior hS hPP'
  have := Fintype.ofFinite (ConnectedComponents ↥(P'.carrier \ interior P.carrier))
  have hglu := cappedEulerChar_gluing hS hPP'
  rw [finsum_eq_sum_of_fintype] at hglu
  have hpiece_le : ∀ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      0 ≤ 2 - rationalEulerChar (CappedBorderedSurface (diffPiece hS hPP' c)) := fun c ↦ by
    have : _root_.IsTopologicalSurface (CappedBorderedSurface (diffPiece hS hPP' c)) :=
      CappedBorderedSurface.isTopologicalSurface (diffPiece hS hPP' c) hS
    exact (closedSurface_rationalEulerChar
      (M := CappedBorderedSurface (diffPiece hS hPP' c))).2.2.1
  have hsum_nonneg : 0 ≤ ∑ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      (2 - rationalEulerChar (CappedBorderedSurface (diffPiece hS hPP' c))) :=
    Finset.sum_nonneg fun c _ ↦ hpiece_le c
  have hsum_eq : ∑ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      (2 - rationalEulerChar (CappedBorderedSurface (diffPiece hS hPP' c))) =
      2 * (Nat.card (ConnectedComponents ↥(P'.carrier \ interior P.carrier)) : ℤ) -
        ∑ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
          rationalEulerChar (CappedBorderedSurface (diffPiece hS hPP' c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]; ring
  have hcard : (Nat.card (ConnectedComponents ↥(P'.carrier \ interior P.carrier)) : ℤ) ≤
      (Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) : ℤ) :=
    Int.ofNat_le.mpr (card_diffPieces_le_card_boundary hS hPP')
  linarith

end CompactBorderedSubsurface

end PaperLib
