/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import PaperLib.Topology.Surface.BorderedExhaustion
public import PaperLib.Topology.Surface.CappedSurfaceHomeomorph
public import PaperLib.Topology.Surface.OrientabilityEnds
public import PaperLib.Topology.Surface.SurfaceGluingHomology

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import PaperLib.Topology.Compactification.Freudenthal
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.Surface.KleinBottle.Basic
import PaperLib.Topology.Surface.PolygonCrosscapHomology
import PaperLib.Topology.SurfaceMappingClass.PolygonModels
import PaperLib.Topology.SurfaceMappingClass.PolygonMoebius
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Torus.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Connected.Ends.Basic

/-!
# Capped Subsurface Invariants, Richards Genus, and Four-Way Orientability

This module defines the capped invariants of compact bordered subsurfaces `P` of a topological
surface `S`, introduces Richards's genus `PaperLib.richardsGenus` and the four-way orientability
classification `PaperLib.orientabilityClass`, characterizes the infinitely non-orientable class via
`PaperLib.nonOrientableEndSet`, proves parity stabilization and finite-genus bounds from
`PaperLib.nonPlanarEndSet`, and establishes full homeomorphism invariance.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.CompactBorderedSubsurface.cappedIsOrientable`,
  `PaperLib.CompactBorderedSubsurface.cappedEulerChar`,
  `PaperLib.CompactBorderedSubsurface.cappedGenus`,
  `PaperLib.CompactBorderedSubsurface.mapHomeomorph`,
  `PaperLib.CompactBorderedSubsurface.cappedIsOrientable_iff_interior`,
  `PaperLib.CompactBorderedSubsurface.cappedGenus_mono`.
- `PaperLib.richardsGenus`, `PaperLib.SurfaceOrientabilityClass`, `PaperLib.orientabilityClass`,
  `PaperLib.cappedEulerChar_mod_two_eq_of_isOrientable_compl`,
  `PaperLib.orientabilityClass_infinitelyNonorientable_iff`,
  `PaperLib.cappedEulerChar_parity_stabilizes`,
  `PaperLib.richardsGenus_lt_top_of_nonPlanarEndSet_empty`,
  `PaperLib.Homeomorph.richardsGenus_eq`, `PaperLib.Homeomorph.orientabilityClass_eq`.

## References

- Ian Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106 (1963),
  259–269, DOI: `10.1090/s0002-9947-1963-0143186-0`.
- Béla von Kerékjártó, *Vorlesungen über Topologie*, Springer, Berlin, 1923.
- William S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer, 1991,
  DOI: `10.1007/978-1-4939-9063-4`.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Limits Metric Module Set Topology
open TopologicalSpace
open scoped unitInterval

namespace PaperLib

/-! ### 1. Capped Subsurface Invariants and Functoriality -/

namespace CompactBorderedSubsurface

/-- Intrinsic orientability of the capped closed surface `CappedBorderedSurface P`. -/
def cappedIsOrientable {S : Type*} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) : Prop :=
  IsOrientableSurface (CappedBorderedSurface P)

/-- Definitional unfolding of `CompactBorderedSubsurface.cappedIsOrientable`. -/
theorem cappedIsOrientable_def {S : Type*} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) :
    P.cappedIsOrientable = IsOrientableSurface (CappedBorderedSurface P) := by rfl

/-- Rational Euler characteristic `rationalEulerChar (CappedBorderedSurface P)` of the capped
closed surface of `P`. -/
def cappedEulerChar {S : Type} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) : ℤ :=
  rationalEulerChar (CappedBorderedSurface P)

/-- Definitional unfolding of `CompactBorderedSubsurface.cappedEulerChar`. -/
theorem cappedEulerChar_def {S : Type} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) :
    P.cappedEulerChar = rationalEulerChar (CappedBorderedSurface P) := by rfl

/-- Effective genus `((2 - P.cappedEulerChar) / 2).toNat` of the capped closed surface of `P`. -/
def cappedGenus {S : Type} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) : ℕ :=
  ((2 - P.cappedEulerChar) / 2).toNat

/-- Definitional unfolding of `CompactBorderedSubsurface.cappedGenus`. -/
theorem cappedGenus_def {S : Type} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) :
    P.cappedGenus = ((2 - P.cappedEulerChar) / 2).toNat := by rfl

/-- Push forward a compact bordered subsurface `P` along a homeomorphism `e : S₁ ≃ₜ S₂`. -/
def mapHomeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (e : S₁ ≃ₜ S₂) (P : CompactBorderedSubsurface S₁) : CompactBorderedSubsurface S₂ where
  carrier := e '' P.carrier
  nonempty := P.nonempty.image e
  isCompact := P.isCompact.image e.continuous
  isConnected := P.isConnected.image e e.continuous.continuousOn
  isSurfaceWithBoundary :=
    ((e.image P.carrier).isSurfaceWithBoundary_iff).mp P.isSurfaceWithBoundary

/-- Definitional unfolding of `(P.mapHomeomorph e).carrier`. -/
theorem mapHomeomorph_carrier_def {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] (e : S₁ ≃ₜ S₂) (P : CompactBorderedSubsurface S₁) :
    (P.mapHomeomorph e).carrier = e '' P.carrier := by rfl

/-- Pushing forward a compact bordered subsurface along a homeomorphism preserves
`cappedIsOrientable`. -/
@[simp] theorem cappedIsOrientable_mapHomeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] (e : S₁ ≃ₜ S₂) (P : CompactBorderedSubsurface S₁) :
    (P.mapHomeomorph e).cappedIsOrientable ↔ P.cappedIsOrientable :=
  (IsOrientableSurface.homeomorph_iff
    (CappedBorderedSurface.homeomorphOfBorderedHomeomorph (e.image P.carrier))).symm

/-- Pushing forward a compact bordered subsurface along a homeomorphism preserves
`cappedEulerChar`. -/
@[simp] theorem cappedEulerChar_mapHomeomorph {S₁ S₂ : Type} [TopologicalSpace S₁]
    [TopologicalSpace S₂] (e : S₁ ≃ₜ S₂) (P : CompactBorderedSubsurface S₁) :
    (P.mapHomeomorph e).cappedEulerChar = P.cappedEulerChar :=
  (Homeomorph.rationalEulerChar_eq
    (CappedBorderedSurface.homeomorphOfBorderedHomeomorph (e.image P.carrier))).symm

/-- Pushing forward a compact bordered subsurface along a homeomorphism preserves `cappedGenus`. -/
@[simp] theorem cappedGenus_mapHomeomorph {S₁ S₂ : Type} [TopologicalSpace S₁]
    [TopologicalSpace S₂] (e : S₁ ≃ₜ S₂) (P : CompactBorderedSubsurface S₁) :
    (P.mapHomeomorph e).cappedGenus = P.cappedGenus := by
  simp [cappedGenus_def]

/-- A compact bordered subsurface `P` has an orientable capped surface if and only if its interior
`interior P.carrier` is intrinsically orientable. -/
theorem cappedIsOrientable_iff_interior {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) (P : CompactBorderedSubsurface S) :
    P.cappedIsOrientable ↔ IsOrientableSurface ↥(interior P.carrier) :=
  (IsOrientableSurface.compl_finite_iff (CappedBorderedSurface.finite_centers P)).symm.trans
    (IsOrientableSurface.homeomorph_iff
      (CappedBorderedSurface.complCentersHomeomorphInterior P hS))

/-- Monotonicity of `cappedGenus` under nested interior inclusion `P.carrier ⊆ interior P'.carrier`.
-/
theorem cappedGenus_mono {S : Type} [TopologicalSpace S] (hS : _root_.IsTopologicalSurface S)
    {P P' : CompactBorderedSubsurface S} (hPP' : P.carrier ⊆ interior P'.carrier) :
    P.cappedGenus ≤ P'.cappedGenus := by
  have hmono := two_sub_cappedEulerChar_mono hS hPP'
  rw [cappedGenus_def, cappedGenus_def, cappedEulerChar_def, cappedEulerChar_def]
  exact Int.toNat_le_toNat (Int.ediv_le_ediv (by norm_num) hmono)

end CompactBorderedSubsurface

/-! ### 2. Richards Genus and Four-Way Orientability Class -/

/-- **Richards's genus** `g(S) ∈ ℕ∞`, defined as the supremum of `P.cappedGenus` over all compact
bordered subsurfaces `P : CompactBorderedSubsurface S`. -/
def richardsGenus (S : Type) [TopologicalSpace S] : ℕ∞ :=
  ⨆ (P : CompactBorderedSubsurface S), (P.cappedGenus : ℕ∞)

/-- Definitional unfolding of `PaperLib.richardsGenus`. -/
theorem richardsGenus_def (S : Type) [TopologicalSpace S] :
    richardsGenus S = ⨆ (P : CompactBorderedSubsurface S), (P.cappedGenus : ℕ∞) := by rfl

/-- The four-way orientability classification of a topological surface: `orientable`,
`oddlyNonorientable`, `evenlyNonorientable`, or `infinitelyNonorientable`. -/
inductive SurfaceOrientabilityClass : Type
  | orientable
  | oddlyNonorientable
  | evenlyNonorientable
  | infinitelyNonorientable
  deriving DecidableEq, Repr

/-- The **four-way orientability class** of a topological space `S`. -/
def orientabilityClass (S : Type) [TopologicalSpace S] : SurfaceOrientabilityClass := by
  classical
  exact
    if IsOrientableSurface S then .orientable
    else if ∃ P₀ : CompactBorderedSubsurface S,
        IsOrientableSurface ↥P₀.carrierᶜ ∧ Odd P₀.cappedEulerChar then .oddlyNonorientable
    else if ∃ P₀ : CompactBorderedSubsurface S,
        IsOrientableSurface ↥P₀.carrierᶜ then .evenlyNonorientable
    else .infinitelyNonorientable

/-- Definitional unfolding of `PaperLib.orientabilityClass`. -/
theorem orientabilityClass_def (S : Type) [TopologicalSpace S]
    [Decidable (IsOrientableSurface S)]
    [Decidable (∃ P₀ : CompactBorderedSubsurface S,
      IsOrientableSurface ↥P₀.carrierᶜ ∧ Odd P₀.cappedEulerChar)]
    [Decidable (∃ P₀ : CompactBorderedSubsurface S, IsOrientableSurface ↥P₀.carrierᶜ)] :
    orientabilityClass S =
      if IsOrientableSurface S then .orientable
      else if ∃ P₀ : CompactBorderedSubsurface S,
          IsOrientableSurface ↥P₀.carrierᶜ ∧ Odd P₀.cappedEulerChar then .oddlyNonorientable
      else if ∃ P₀ : CompactBorderedSubsurface S,
          IsOrientableSurface ↥P₀.carrierᶜ then .evenlyNonorientable
      else .infinitelyNonorientable := by
  classical
  unfold orientabilityClass
  congr!

/-! ### 3. Private Subsurface and End-Space Helpers -/

section Helpers

private lemma isEmbedding_subset {S : Type*} [TopologicalSpace S] {A B : Set S} (hAB : A ⊆ B) :
    Topology.IsEmbedding (fun x : ↥A ↦ (⟨x.1, hAB x.2⟩ : ↥B)) :=
  Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk fun x ↦ hAB x.2)
    continuous_subtype_val Topology.IsEmbedding.subtypeVal

private def complImageHomeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (e : S₁ ≃ₜ S₂) (A : Set S₁) : ↥Aᶜ ≃ₜ ↥(e '' A)ᶜ where
  toFun x := ⟨e x.1, fun ⟨_, hyA, hyx⟩ ↦ x.2 (e.injective hyx ▸ hyA)⟩
  invFun y := ⟨e.symm y.1, fun hyA ↦ y.2 ⟨e.symm y.1, hyA, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private def univSubsurface (S : Type*) [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    [Nonempty S] (hS : _root_.IsTopologicalSurface S) : CompactBorderedSubsurface S where
  carrier := Set.univ
  nonempty := Set.univ_nonempty
  isCompact := isCompact_univ
  isConnected := isConnected_univ
  isSurfaceWithBoundary :=
    ((Homeomorph.Set.univ S).isSurfaceWithBoundary_iff).mpr hS.isSurfaceWithBoundary

private lemma univSubsurface_compl_isOrientable {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] [Nonempty S] (hS : _root_.IsTopologicalSurface S) :
    IsOrientableSurface ↥(univSubsurface S hS).carrierᶜ := by
  rw [isOrientableSurface_iff]; intro j _
  have hmem := (j (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) 0 0)).2
  change _ ∈ (Set.univ : Set S)ᶜ at hmem; simp at hmem

private lemma univSubsurface_cappedEulerChar {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] [Nonempty S] (hS : _root_.IsTopologicalSurface S) :
    (univSubsurface S hS).cappedEulerChar = rationalEulerChar S := by
  let P := univSubsurface S hS
  have hbd : IsEmpty (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    ⟨fun b ↦ (CompactBorderedSubsurface.notMem_manifoldBoundary2_iff_mem_interior hS
      P.isSurfaceWithBoundary b.1.2).mpr (by simp [P, univSubsurface]) b.2⟩
  have hcc : IsEmpty (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :=
    ⟨fun c ↦ (Quotient.exists_rep c).elim fun b _ ↦ hbd.elim b⟩
  have hcenters : CappedBorderedSurface.centers P = ∅ := by
    rw [CappedBorderedSurface.centers_def]; exact Set.range_eq_empty _
  exact Homeomorph.rationalEulerChar_eq
    ((((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp [hcenters]))).trans
      (CappedBorderedSurface.complCentersHomeomorphInterior P hS)).trans
      ((Homeomorph.setCongr (by simp [P, univSubsurface])).trans (Homeomorph.Set.univ S)))

private lemma cappedEulerChar_mod_two_eq_of_subset_interior_of_isOrientable_compl
    {S : Type} [TopologicalSpace S] (hS : _root_.IsTopologicalSurface S)
    {P P' : CompactBorderedSubsurface S} (hPP' : P.carrier ⊆ interior P'.carrier)
    (hP : IsOrientableSurface ↥P.carrierᶜ) :
    P'.cappedEulerChar % 2 = P.cappedEulerChar % 2 := by
  have : T2Space S := hS.toT2Space
  have hfin := CompactBorderedSubsurface.finite_connectedComponents_sdiff_interior hS hPP'
  let _ : Fintype (ConnectedComponents ↥(P'.carrier \ interior P.carrier)) := Fintype.ofFinite _
  have hglu := CompactBorderedSubsurface.cappedEulerChar_gluing hS hPP'
  simp_rw [← CompactBorderedSubsurface.cappedEulerChar_def] at hglu
  have heven : ∀ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      (2 : ℤ) ∣ (CompactBorderedSubsurface.diffPiece hS hPP' c).cappedEulerChar := by
    intro c; let Q := CompactBorderedSubsurface.diffPiece hS hPP' c
    have hor_cap : IsOrientableSurface (CappedBorderedSurface Q) :=
      (CompactBorderedSubsurface.cappedIsOrientable_iff_interior hS Q).mpr
        (hP.of_embedding (isEmbedding_subset fun _ hx ↦
          (CompactBorderedSubsurface.diffPiece_interior_subset hS hPP' c hx).2))
    have : _root_.IsTopologicalSurface (CappedBorderedSurface Q) :=
      CappedBorderedSurface.isTopologicalSurface Q hS
    rcases ((closedSurface_rationalEulerChar (M := CappedBorderedSurface Q)).2.2.2.1 hor_cap).1
      with ⟨k, hk⟩
    dsimp only [Q] at hk; refine ⟨1 - k, ?_⟩
    rw [CompactBorderedSubsurface.cappedEulerChar_def]; linarith [hk]
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ ∑ᶠ c : ConnectedComponents ↥(P'.carrier \ interior P.carrier),
      (CompactBorderedSubsurface.diffPiece hS hPP' c).cappedEulerChar := by
    rw [finsum_eq_sum_of_fintype]; exact Finset.dvd_sum fun c _ ↦ heven c
  rw [hm] at hglu; omega

private lemma exists_stage_compl_component_subset {S : Type*} [TopologicalSpace S]
    (hS : _root_.IsTopologicalSurface S) [ConnectedSpace S] [NoncompactSpace S]
    (K : CanonicalSurfaceExhaustion S) (Ppred : Set S → Prop)
    (hEnd : ∀ e : TauCeti.EndComponents S, ∃ (L : Set S) (hL : IsCompact L),
      Ppred (e.componentSet hL))
    (hMono : ∀ {A B : Set S}, A ⊆ B → Ppred B → Ppred A) :
    ∃ N : ℕ, ∀ c : ConnectedComponents ↥(K.stage N).carrierᶜ,
      Ppred (Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c})) := by
  classical
  have : T2Space S := hS.toT2Space
  have : LocallyConnectedSpace S := IsTopologicalSurface.locallyConnectedSpace S
  have : WeaklyLocallyCompactSpace S := inferInstance
  have : SigmaCompactSpace S := IsTopologicalSurface.sigmaCompactSpace S
  choose L hLc hLP using hEnd
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun e : TauCeti.EndComponents S ↦
      TauCeti.EndComponents.cylinder (hLc e) (e.component (hLc e)))
    (fun e ↦ TauCeti.EndComponents.isOpen_cylinder (hLc e) _)
    (fun e _ ↦ mem_iUnion.mpr ⟨e, rfl⟩)
  obtain ⟨N, hN⟩ := K.exists_subset_interior (F.isCompact_biUnion fun e _ ↦ hLc e)
  refine ⟨N, fun c ↦ ?_⟩; let P₀ := K.stage N
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c; have hx₀ : x₀.1 ∈ P₀.carrierᶜ := x₀.2
  have hcomp_eq :
      Subtype.val '' ((ConnectedComponents.mk : ↥P₀.carrierᶜ → _) ⁻¹' {ConnectedComponents.mk x₀}) =
        connectedComponentIn P₀.carrierᶜ x₀.1 := by
    ext y; constructor
    · rintro ⟨⟨y, hy⟩, hyc, rfl⟩; rw [mem_preimage, mem_singleton_iff] at hyc
      rw [(ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx₀ hy).mp hyc.symm]
      exact mem_connectedComponentIn hy
    · intro hy; have hyc : y ∈ P₀.carrierᶜ := connectedComponentIn_subset P₀.carrierᶜ x₀.1 hy
      refine ⟨⟨y, hyc⟩, ?_, rfl⟩
      rw [mem_preimage, mem_singleton_iff,
        ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hyc hx₀]
      exact (connectedComponentIn_eq hy).symm
  have hnc_comp : ¬ IsCompact (closure (connectedComponentIn P₀.carrierᶜ x₀.1)) := by
    rw [← hcomp_eq]; exact K.not_isCompact_closure_compl N (ConnectedComponents.mk x₀)
  obtain ⟨U, hU⟩ := TauCeti.exists_endSequence_subset_connectedComponentIn
    (TauCeti.not_isCompact_connectedComponent (X := S)) P₀.isCompact hnc_comp
  let eS : TauCeti.EndComponents S := .mk U
  obtain ⟨e, heF, heS_cyl⟩ := mem_iUnion₂.mp (hFcov (mem_univ eS))
  have heS_eq : eS.componentSet (hLc e) = e.componentSet (hLc e) := by
    rw [TauCeti.EndComponents.componentSet_def, TauCeti.EndComponents.componentSet_def,
      TauCeti.EndComponents.mem_cylinder_iff.mp heS_cyl]
  obtain ⟨y, hy0⟩ := U.nonempty 0
  have hyP₀ : y ∈ P₀.carrierᶜ := connectedComponentIn_subset P₀.carrierᶜ x₀.1 (hU hy0)
  have he_eq : eS.component P₀.isCompact = ConnectedComponents.mk ⟨y, hyP₀⟩ := by
    rw [TauCeti.EndComponents.component_mk]
    exact U.component_eq_mk_of_mem P₀.isCompact
      (disjoint_compl_left.mono_left (hU.trans (connectedComponentIn_subset P₀.carrierᶜ x₀.1)))
      hy0
  have heS_P₀ : eS.componentSet P₀.isCompact = connectedComponentIn P₀.carrierᶜ x₀.1 := by
    ext z; rw [TauCeti.EndComponents.mem_componentSet_iff]; constructor
    · rintro ⟨hz, hzc⟩
      rw [he_eq, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz hyP₀] at hzc
      have hz_mem := mem_connectedComponentIn hz
      rw [hzc, ← connectedComponentIn_eq (hU hy0)] at hz_mem; exact hz_mem
    · intro hz; have hzP₀ : z ∈ P₀.carrierᶜ := connectedComponentIn_subset P₀.carrierᶜ x₀.1 hz
      refine ⟨hzP₀, ?_⟩
      rw [he_eq, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzP₀ hyP₀]
      exact (connectedComponentIn_eq hz).symm.trans (connectedComponentIn_eq (hU hy0))
  have hsub : Subtype.val '' ((ConnectedComponents.mk : ↥P₀.carrierᶜ → _) ⁻¹'
      {ConnectedComponents.mk x₀}) ⊆ e.componentSet (hLc e) := by
    rw [hcomp_eq, ← heS_P₀, ← heS_eq]
    exact eS.componentSet_anti (hLc e) P₀.isCompact
      ((subset_biUnion_of_mem heF).trans (hN.trans interior_subset))
  exact hMono hsub (hLP e)

end Helpers

/-! ### 4. Parity Agreement, End-Space Characterizations, and Genus Finiteness -/

/-- **Parity agreement for orientable-complement subsurfaces**: if `S` is a connected topological
surface without boundary and `P₀, P₁ ⊆ S` are compact bordered subsurfaces whose complements
`S \ P₀` and `S \ P₁` are orientable, then `P₀.cappedEulerChar % 2 = P₁.cappedEulerChar % 2`. -/
theorem cappedEulerChar_mod_two_eq_of_isOrientable_compl
    {S : Type} [TopologicalSpace S] [_root_.IsTopologicalSurface S] [ConnectedSpace S]
    {P₀ P₁ : CompactBorderedSubsurface S}
    (h₀ : IsOrientableSurface ↥P₀.carrierᶜ)
    (h₁ : IsOrientableSurface ↥P₁.carrierᶜ) :
    P₀.cappedEulerChar % 2 = P₁.cappedEulerChar % 2 := by
  have hS : _root_.IsTopologicalSurface S := inferInstance
  obtain ⟨P', hP', -⟩ := exists_compactBorderedSubsurface_superset hS
    (P₀.nonempty.mono subset_union_left) (P₀.isCompact.union P₁.isCompact)
  rw [← cappedEulerChar_mod_two_eq_of_subset_interior_of_isOrientable_compl hS
      (subset_union_left.trans hP') h₀,
    ← cappedEulerChar_mod_two_eq_of_subset_interior_of_isOrientable_compl hS
      (subset_union_right.trans hP') h₁]

private lemma exists_stage_isOrientable_compl_of_nonOrientableEndSet_empty
    {S : Type*} [TopologicalSpace S] (hS : _root_.IsTopologicalSurface S) [ConnectedSpace S]
    (hE : nonOrientableEndSet S = ∅) (K : CanonicalSurfaceExhaustion S) :
    ∃ N : ℕ, IsOrientableSurface ↥(K.stage N).carrierᶜ := by
  have : Nonempty S := ⟨(K.stage 0).nonempty.some⟩
  by_cases hcomp : CompactSpace S
  · obtain ⟨N, hN⟩ := K.exists_subset_interior isCompact_univ
    refine ⟨N, ?_⟩; rw [isOrientableSurface_iff]; intro j _
    exact (j (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) 0 0)).2
      (interior_subset (hN (mem_univ _)))
  · have : NoncompactSpace S := not_compactSpace_iff.mp hcomp
    have hEnd : ∀ e : TauCeti.EndComponents S, ∃ (L : Set S) (hL : IsCompact L),
        IsOrientableSurface ↥(e.componentSet hL) := fun e ↦ by
      have he : e ∈ orientableEndSet S := by
        by_contra hne
        have he' : e ∈ nonOrientableEndSet S := by
          rw [mem_nonOrientableEndSet_iff]; exact fun hOr ↦ hne (mem_orientableEndSet_iff.mpr hOr)
        rw [hE] at he'; exact he'
      rw [mem_orientableEndSet_iff, isOrientableEnd_def] at he; exact he
    obtain ⟨N, hN⟩ := exists_stage_compl_component_subset hS K
      (fun A ↦ IsOrientableSurface ↥A) hEnd
      (fun {A B} hAB hB ↦ hB.of_embedding (isEmbedding_subset hAB))
    refine ⟨N, ?_⟩; rw [isOrientableSurface_iff]; intro j hj
    have : ConnectedSpace Homeomorph.MappingClassGroup.OpenMoebius :=
      (TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ)).connectedSpace
        (TauCeti.MappingTorus.continuous_mk _)
    let x₀ : ↥(K.stage N).carrierᶜ := j (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) 0 0)
    let c : ConnectedComponents ↥(K.stage N).carrierᶜ := ConnectedComponents.mk x₀
    let Cset : Set S := Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c})
    have hj_sub : Set.range (fun z ↦ (j z).1) ⊆ Cset := by
      rintro _ ⟨z, rfl⟩
      have hsub_cc : Set.range j ⊆ connectedComponent x₀ :=
        (isConnected_range hj.continuous).isPreconnected.subset_connectedComponent ⟨_, rfl⟩
      refine ⟨j z, ?_, rfl⟩; rw [mem_preimage, mem_singleton_iff, ConnectedComponents.coe_eq_coe]
      exact (connectedComponent_eq (hsub_cc ⟨z, rfl⟩)).symm
    let j' : Homeomorph.MappingClassGroup.OpenMoebius → ↥Cset :=
      fun z ↦ ⟨(j z).1, hj_sub ⟨z, rfl⟩⟩
    have hval_emb : Topology.IsEmbedding (Subtype.val : ↥(K.stage N).carrierᶜ → S) :=
      Topology.IsEmbedding.subtypeVal
    have hcomp_emb : Topology.IsEmbedding ((Subtype.val : ↥Cset → S) ∘ j') := by
      change Topology.IsEmbedding ((Subtype.val : ↥(K.stage N).carrierᶜ → S) ∘ j)
      exact hval_emb.comp hj
    exact (isOrientableSurface_iff _).mp (hN c) j' (Topology.IsEmbedding.of_comp
      ((continuous_subtype_val.comp hj.continuous).subtype_mk _) continuous_subtype_val hcomp_emb)

/-- **End-space characterization of infinite non-orientability**: a connected topological
surface `S` without boundary satisfies `orientabilityClass S = .infinitelyNonorientable` iff
its non-orientable end set `nonOrientableEndSet S` (`E''(S)`) is nonempty. -/
theorem orientabilityClass_infinitelyNonorientable_iff
    {S : Type} [TopologicalSpace S] [_root_.IsTopologicalSurface S] [ConnectedSpace S] :
    orientabilityClass S = .infinitelyNonorientable ↔ (nonOrientableEndSet S).Nonempty := by
  classical
  have hS : _root_.IsTopologicalSurface S := inferInstance; constructor
  · intro hor; by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hex : IsOrientableSurface S ∨
        ∃ P₀ : CompactBorderedSubsurface S, IsOrientableSurface ↥P₀.carrierᶜ := by
      by_cases hne : Nonempty S
      · obtain ⟨K⟩ := exists_canonicalSurfaceExhaustion hS
        obtain ⟨N, hN⟩ := exists_stage_isOrientable_compl_of_nonOrientableEndSet_empty hS h_empty K
        exact Or.inr ⟨K.stage N, hN⟩
      · rw [not_nonempty_iff] at hne
        exact Or.inl (by
          rw [isOrientableSurface_iff]; intro j _
          exact hne.elim (j (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) 0 0)))
    rw [orientabilityClass_def] at hor
    rcases hex with hOr | ⟨P₀, hP₀⟩
    · simp [hOr] at hor
    · by_cases hSOr : IsOrientableSurface S
      · simp [hSOr] at hor
      · by_cases hOdd : ∃ P₁ : CompactBorderedSubsurface S,
            IsOrientableSurface ↥P₁.carrierᶜ ∧ Odd P₁.cappedEulerChar
        · simp [hSOr, hOdd] at hor
        · have hexP : ∃ P₁ : CompactBorderedSubsurface S,
              IsOrientableSurface ↥P₁.carrierᶜ := ⟨P₀, hP₀⟩
          simp [hSOr, hOdd, hexP] at hor
  · rintro ⟨e, he⟩; rw [mem_nonOrientableEndSet_iff, isOrientableEnd_def] at he
    have hnotS : ¬ IsOrientableSurface S := fun hOr ↦
      he ⟨∅, isCompact_empty, hOr.of_embedding Topology.IsEmbedding.subtypeVal⟩
    have hnotP : ∀ P₀ : CompactBorderedSubsurface S, ¬ IsOrientableSurface ↥P₀.carrierᶜ :=
      fun P₀ hOr ↦ he ⟨P₀.carrier, P₀.isCompact, hOr.of_embedding (isEmbedding_subset
        (subset_compl_iff_disjoint_right.mpr (e.disjoint_componentSet P₀.isCompact)))⟩
    rw [orientabilityClass_def]
    have h1 : ¬ ∃ P₀ : CompactBorderedSubsurface S,
        IsOrientableSurface ↥P₀.carrierᶜ ∧ Odd P₀.cappedEulerChar := fun ⟨P₀, h, _⟩ ↦ hnotP P₀ h
    have h2 : ¬ ∃ P₀ : CompactBorderedSubsurface S, IsOrientableSurface ↥P₀.carrierᶜ :=
      fun ⟨P₀, h⟩ ↦ hnotP P₀ h
    simp [hnotS, h1, h2]

/-- **Exhaustion parity stabilization**: if a connected topological surface `S` without boundary has
`nonOrientableEndSet S = ∅`, then along any canonical surface exhaustion `K`, the parity
`(K.stage n).cappedEulerChar % 2` is eventually constant. -/
theorem cappedEulerChar_parity_stabilizes
    {S : Type} [TopologicalSpace S] [_root_.IsTopologicalSurface S] [ConnectedSpace S]
    (hE : nonOrientableEndSet S = ∅) (K : CanonicalSurfaceExhaustion S) :
    ∃ N : ℕ, ∀ n ≥ N, (K.stage n).cappedEulerChar % 2 = (K.stage N).cappedEulerChar % 2 := by
  have hS : _root_.IsTopologicalSurface S := inferInstance
  obtain ⟨N, hN⟩ := exists_stage_isOrientable_compl_of_nonOrientableEndSet_empty hS hE K
  refine ⟨N, fun n hn ↦ ?_⟩; rcases eq_or_lt_of_le hn with rfl | hlt
  · rfl
  · exact cappedEulerChar_mod_two_eq_of_subset_interior_of_isOrientable_compl hS
      (K.stage_lt_interior hlt) hN

/-- **Finite Richards genus from empty non-planar end set**: if a connected topological surface `S`
without boundary satisfies `nonPlanarEndSet S = ∅`, then `richardsGenus S < ⊤`. -/
theorem richardsGenus_lt_top_of_nonPlanarEndSet_empty
    {S : Type} [TopologicalSpace S] [_root_.IsTopologicalSurface S] [ConnectedSpace S]
    (hE : nonPlanarEndSet S = ∅) : richardsGenus S < ⊤ := by
  have hS : _root_.IsTopologicalSurface S := inferInstance
  by_cases hne : Nonempty S
  · by_cases hcomp : CompactSpace S
    · let P₀ := univSubsurface S hS
      have hle : richardsGenus S ≤ (P₀.cappedGenus : ℕ∞) := by
        rw [richardsGenus_def]; refine iSup_le fun P ↦ ?_
        exact Nat.cast_le.mpr (CompactBorderedSubsurface.cappedGenus_mono hS
          (by simp [P₀, univSubsurface]))
      exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)
    · have : NoncompactSpace S := not_compactSpace_iff.mp hcomp
      obtain ⟨K⟩ := exists_canonicalSurfaceExhaustion hS
      have hEnd : ∀ e : TauCeti.EndComponents S, ∃ (L : Set S) (hL : IsCompact L),
          IsPlanarSurface ↥(e.componentSet hL) := fun e ↦ by
        have he : e ∈ planarEndSet S := by
          by_contra hne'
          have he' : e ∈ nonPlanarEndSet S := by
            rw [mem_nonPlanarEndSet_iff]; exact fun hPl ↦ hne' (mem_planarEndSet_iff.mpr hPl)
          rw [hE] at he'; exact he'
        rw [mem_planarEndSet_iff, isPlanarEnd_def] at he; exact he
      obtain ⟨N, hN⟩ := exists_stage_compl_component_subset hS K
        (fun A ↦ IsPlanarSurface ↥A) hEnd
        (fun {A B} hAB hB ↦ hB.of_embedding (isEmbedding_subset hAB))
      let P₀ := K.stage N
      let b₀ : ℕ := Nat.card (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P₀.carrier))
      let B : ℕ := P₀.cappedGenus + b₀
      have hle : richardsGenus S ≤ (B : ℕ∞) := by
        rw [richardsGenus_def]; refine iSup_le fun P ↦ ?_
        obtain ⟨m, hm⟩ := K.exists_subset_interior P.isCompact; let n := max (N + 1) m
        have hP_gen : P.cappedGenus ≤ (K.stage n).cappedGenus :=
          CompactBorderedSubsurface.cappedGenus_mono hS
            (hm.trans (interior_mono (K.stage_le_mono (le_max_right _ _))))
        have hP₀_sub : P₀.carrier ⊆ interior (K.stage n).carrier :=
          K.stage_lt_interior (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _))
        have : T2Space S := hS.toT2Space
        have hfin_diff :=
          CompactBorderedSubsurface.finite_connectedComponents_sdiff_interior hS hP₀_sub
        let _ : Fintype (ConnectedComponents ↥((K.stage n).carrier \ interior P₀.carrier)) :=
          Fintype.ofFinite _
        have hpiece_eq :
            ∀ c : ConnectedComponents ↥((K.stage n).carrier \ interior P₀.carrier),
              (CompactBorderedSubsurface.diffPiece hS hP₀_sub c).cappedEulerChar = 2 := by
          intro c; let Q := CompactBorderedSubsurface.diffPiece hS hP₀_sub c
          have : _root_.IsTopologicalSurface (CappedBorderedSurface Q) :=
            CappedBorderedSurface.isTopologicalSurface Q hS
          have hpc : PathConnectedSpace ↥(CappedBorderedSurface.centers Q)ᶜ :=
            pathConnectedSpace_compl_finite (CappedBorderedSurface.finite_centers Q)
          let eQ := CappedBorderedSurface.complCentersHomeomorphInterior Q hS
          have : ConnectedSpace ↥(interior Q.carrier) := eQ.surjective.connectedSpace eQ.continuous
          obtain ⟨z, hz_int⟩ := (isConnected_iff_connectedSpace.mpr inferInstance :
            IsConnected (interior Q.carrier)).nonempty
          have hQ_sub : interior Q.carrier ⊆ P₀.carrierᶜ := fun _ hx ↦
            (CompactBorderedSubsurface.diffPiece_interior_subset hS hP₀_sub c hx).2
          have hz_compl : z ∈ P₀.carrierᶜ := hQ_sub hz_int
          let c₀ : ConnectedComponents ↥P₀.carrierᶜ := ConnectedComponents.mk ⟨z, hz_compl⟩
          have hsub_c₀ : interior Q.carrier ⊆
              Subtype.val '' ((ConnectedComponents.mk : _ → _) ⁻¹' {c₀}) := by
            let pre : Set ↥P₀.carrierᶜ := Subtype.val ⁻¹' interior Q.carrier
            let epre : ↥(interior Q.carrier) ≃ₜ ↥pre :=
              { toFun := fun u ↦ ⟨⟨u.1, hQ_sub u.2⟩, u.2⟩, invFun := fun v ↦ ⟨v.1.1, v.2⟩
                left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
                continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
                continuous_invFun :=
                  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
            have : ConnectedSpace ↥pre := epre.surjective.connectedSpace epre.continuous
            have hpre_conn : IsConnected pre := isConnected_iff_connectedSpace.mpr inferInstance
            have hpre_sub : pre ⊆ connectedComponent (⟨z, hz_compl⟩ : ↥P₀.carrierᶜ) :=
              hpre_conn.isPreconnected.subset_connectedComponent hz_int
            intro w hw; refine ⟨⟨w, hQ_sub hw⟩, ?_, rfl⟩
            rw [mem_preimage, mem_singleton_iff, ConnectedComponents.coe_eq_coe]
            exact (connectedComponent_eq (hpre_sub hw)).symm
          exact CappedBorderedSurface.rationalEulerChar_eq_two_of_isPlanarSurface_interior hS Q
            ((hN c₀).of_embedding (isEmbedding_subset hsub_c₀))
        have hglu := CompactBorderedSubsurface.cappedEulerChar_gluing hS hP₀_sub
        have hsum_nn : (0 : ℤ) ≤
            ∑ᶠ c : ConnectedComponents ↥((K.stage n).carrier \ interior P₀.carrier),
              (CompactBorderedSubsurface.diffPiece hS hP₀_sub c).cappedEulerChar := by
          rw [finsum_eq_sum_of_fintype]
          exact Finset.sum_nonneg fun c _ ↦ by rw [hpiece_eq c]; norm_num
        change (K.stage n).cappedEulerChar = P₀.cappedEulerChar +
          (∑ᶠ c : ConnectedComponents ↥((K.stage n).carrier \ interior P₀.carrier),
            (CompactBorderedSubsurface.diffPiece hS hP₀_sub c).cappedEulerChar) -
          2 * (b₀ : ℤ) at hglu
        have hle_diff :
            2 - (K.stage n).cappedEulerChar ≤ 2 - P₀.cappedEulerChar + 2 * (b₀ : ℤ) := by linarith
        have : _root_.IsTopologicalSurface (CappedBorderedSurface P₀) :=
          CappedBorderedSurface.isTopologicalSurface P₀ hS
        have hP₀_nn : 0 ≤ 2 - P₀.cappedEulerChar :=
          (closedSurface_rationalEulerChar (M := CappedBorderedSurface P₀)).2.2.1
        have hdiv : (2 - (K.stage n).cappedEulerChar) / 2 ≤
            (2 - P₀.cappedEulerChar) / 2 + (b₀ : ℤ) := by
          have h1 := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2) hle_diff
          have h2 : (2 - P₀.cappedEulerChar + 2 * (b₀ : ℤ)) / 2 =
              (2 - P₀.cappedEulerChar) / 2 + (b₀ : ℤ) := by
            rw [mul_comm, Int.add_mul_ediv_right _ _ (by norm_num)]
          omega
        have hdiv_nn : 0 ≤ (2 - P₀.cappedEulerChar) / 2 := Int.ediv_nonneg hP₀_nn (by norm_num)
        have hgen_le : (K.stage n).cappedGenus ≤ B := by
          dsimp only [B]
          rw [CompactBorderedSubsurface.cappedGenus_def, CompactBorderedSubsurface.cappedGenus_def]
          have htoNat := Int.toNat_le_toNat hdiv
          have hadd : ((2 - P₀.cappedEulerChar) / 2 + (b₀ : ℤ)).toNat =
              ((2 - P₀.cappedEulerChar) / 2).toNat + b₀ := by omega
          exact htoNat.trans_eq hadd
        exact Nat.cast_le.mpr (hP_gen.trans hgen_le)
      exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)
  · rw [not_nonempty_iff] at hne
    have hbot : richardsGenus S = 0 := by
      rw [richardsGenus_def]; exact le_bot_iff.mp (iSup_le fun P ↦ hne.elim P.nonempty.some)
    rw [hbot]; exact ENat.natCast_lt_top 0

/-! ### 5. Homeomorphism Invariance -/

namespace Homeomorph

/-- Homeomorphic spaces have equal Richards genus. -/
theorem richardsGenus_eq {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (e : S₁ ≃ₜ S₂) : richardsGenus S₁ = richardsGenus S₂ := by
  refine le_antisymm ?_ ?_
  · rw [richardsGenus_def]; refine iSup_le fun P ↦ ?_
    rw [← CompactBorderedSubsurface.cappedGenus_mapHomeomorph e P, richardsGenus_def]
    exact le_iSup (fun Q : CompactBorderedSubsurface S₂ ↦ (Q.cappedGenus : ℕ∞))
      (P.mapHomeomorph e)
  · rw [richardsGenus_def]; refine iSup_le fun Q ↦ ?_
    rw [← CompactBorderedSubsurface.cappedGenus_mapHomeomorph e.symm Q, richardsGenus_def]
    exact le_iSup (fun P : CompactBorderedSubsurface S₁ ↦ (P.cappedGenus : ℕ∞))
      (Q.mapHomeomorph e.symm)

/-- Homeomorphic spaces have equal four-way orientability class. -/
theorem orientabilityClass_eq {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (e : S₁ ≃ₜ S₂) : orientabilityClass S₁ = orientabilityClass S₂ := by
  classical
  have hOr : IsOrientableSurface S₁ ↔ IsOrientableSurface S₂ := IsOrientableSurface.homeomorph_iff e
  have hOdd : (∃ P₀ : CompactBorderedSubsurface S₁,
        IsOrientableSurface ↥P₀.carrierᶜ ∧ Odd P₀.cappedEulerChar) ↔
      (∃ P₁ : CompactBorderedSubsurface S₂,
        IsOrientableSurface ↥P₁.carrierᶜ ∧ Odd P₁.cappedEulerChar) :=
    ⟨fun ⟨P₀, hP₀, hodd⟩ ↦ ⟨P₀.mapHomeomorph e,
      (IsOrientableSurface.homeomorph_iff (complImageHomeomorph e P₀.carrier)).mp hP₀,
      by simpa using hodd⟩,
     fun ⟨P₁, hP₁, hodd⟩ ↦ ⟨P₁.mapHomeomorph e.symm,
      (IsOrientableSurface.homeomorph_iff (complImageHomeomorph e.symm P₁.carrier)).mp hP₁,
      by simpa using hodd⟩⟩
  have hEx : (∃ P₀ : CompactBorderedSubsurface S₁, IsOrientableSurface ↥P₀.carrierᶜ) ↔
      (∃ P₁ : CompactBorderedSubsurface S₂, IsOrientableSurface ↥P₁.carrierᶜ) :=
    ⟨fun ⟨P₀, hP₀⟩ ↦ ⟨P₀.mapHomeomorph e,
      (IsOrientableSurface.homeomorph_iff (complImageHomeomorph e P₀.carrier)).mp hP₀⟩,
     fun ⟨P₁, hP₁⟩ ↦ ⟨P₁.mapHomeomorph e.symm,
      (IsOrientableSurface.homeomorph_iff (complImageHomeomorph e.symm P₁.carrier)).mp hP₁⟩⟩
  rw [orientabilityClass_def, orientabilityClass_def]
  by_cases h1 : IsOrientableSurface S₁
  · simp [h1, hOr.mp h1]
  · by_cases h2 : ∃ P₀ : CompactBorderedSubsurface S₁,
        IsOrientableSurface ↥P₀.carrierᶜ ∧ Odd P₀.cappedEulerChar
    · simp [h1, mt hOr.mpr h1, h2, hOdd.mp h2]
    · by_cases h3 : ∃ P₀ : CompactBorderedSubsurface S₁, IsOrientableSurface ↥P₀.carrierᶜ
      · simp [h1, mt hOr.mpr h1, h2, mt hOdd.mpr h2, h3, hEx.mp h3]
      · simp [h1, mt hOr.mpr h1, h2, mt hOdd.mpr h2, h3, mt hEx.mpr h3]

end Homeomorph

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuity

open scoped PaperLib.MappingTorus

private lemma nonempty_homeomorph_realProjectiveSpace_two_crosscapWord_one :
    Nonempty (TauCeti.RealProjectiveSpace 2 ≃ₜ Homeomorph.MappingClassGroup.PolygonQuotient
      (Homeomorph.MappingClassGroup.crosscapWord 1)) := by
  open Homeomorph.MappingClassGroup in
  have h1_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.RealProjectiveSpace 2))) := by
    have : Subsingleton (ℚ ⧸ (ℚ ∙ (2 : ℚ))) := by
      rw [IsSimpleModule.span_singleton_eq_top ℚ (two_ne_zero : (2 : ℚ) ≠ 0)]; infer_instance
    exact ModuleCat.isZero_iff_subsingleton.2
      (TauCeti.RealProjectiveSpace.singularHomologyLinearEquivOfOdd (N := 2) ℚ odd_one
        (by omega)).toEquiv.subsingleton
  have h2_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.RealProjectiveSpace 2))) :=
    TauCeti.RealProjectiveSpace.isZero_singularHomology_of_even (N := 2) ℚ
      (isRegular_iff_ne_zero.2 two_ne_zero).right even_two two_ne_zero
  rcases normalForm_homeomorph_unique (S := TauCeti.RealProjectiveSpace 2) with
    ⟨⟨e⟩, -, -⟩ | ⟨⟨g, ⟨hg, ⟨e⟩⟩, -⟩, -, -⟩ | ⟨⟨k, ⟨hk, ⟨e⟩⟩, -⟩, -, -⟩
  · exfalso; obtain ⟨eS⟩ := polygonQuotient_sphereWord_homeomorph
    have heq : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
      rw [Complex.finrank_real_complex]; rfl
    let eS2 : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
      ((onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq).trans
        (TauCeti.sphereHomeomorphOfFinrankEq (by simp))).trans
        (TauCeti.diskBoundaryHomeomorph.{0} 3).symm
    have h2 := Homeomorph.rationalBetti_eq ((e.trans eS).trans eS2) 2
    rw [rationalBetti_def, rationalBetti_def, ModuleCat.finrank_eq_zero_of_isZero h2_zero,
      ModuleCat.finrank_singularHomology_sphere (ModuleCat.of ℚ ℚ) 2 2] at h2; simp at h2
  · exfalso; have hgen := e.surfaceGenus_eq; rw [TauCeti.surfaceGenus_realProjectiveSpace] at hgen
    have hgen_o : TauCeti.surfaceGenus (PolygonQuotient (orientableWord g)) = g := by
      by_cases hg1 : g = 1
      · subst hg1; obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
        rw [eT.surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
      · have hg2 : 2 ≤ g := by omega
        have : NeZero g := ⟨by omega⟩
        let eH :=
          TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
        rw [eH.surfaceGenus_eq, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2]
    rw [hgen_o] at hgen; omega
  · have h1 := Homeomorph.rationalBetti_eq e 1
    rw [rationalBetti_def, rationalBetti_def, ModuleCat.finrank_eq_zero_of_isZero h1_zero,
      finrank_singularHomology_one_crosscapWord hk] at h1
    have hk1 : k = 1 := by omega
    subst hk1; exact ⟨e⟩

private lemma homology_of_homeomorph_circle_prod_Ioo {X : Type} [TopologicalSpace X]
    {a b : ℝ} (hab : a < b) (e : Circle × Set.Ioo a b ≃ₜ X) :
    (∀ n, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ∧
    (∀ n ≥ 3, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) ∧ rationalEulerChar X = 0 := by
  let QMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let eC : ContinuousMap.HomotopyEquiv (Circle × Set.Ioo a b) Circle :=
    { toFun := ContinuousMap.fst
      invFun := ⟨fun u ↦ (u, ⟨(a + b) / 2, by linarith, by linarith⟩),
        continuous_id.prodMk continuous_const⟩
      left_inv := ⟨{
        toFun := fun p ↦ (p.2.1, ⟨(p.1 : ℝ) * p.2.2.1 + (1 - (p.1 : ℝ)) * ((a + b) / 2),
          ⟨by rcases eq_or_lt_of_le p.1.2.1 with h | h <;> nlinarith [p.1.2.2, p.2.2.2.1, hab],
           by rcases eq_or_lt_of_le p.1.2.1 with h | h <;> nlinarith [p.1.2.2, p.2.2.2.2, hab]⟩⟩)
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
          (Continuous.subtype_mk (by fun_prop) _)
        map_zero_left := fun _ ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring))
        map_one_left := fun _ ↦ Prod.ext rfl (Subtype.ext (by dsimp; ring)) }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  let hEq := (e.symm.toHomotopyEquiv.trans eC).trans
    TauCeti.circleHomeomorphTopCatSphereOne.toHomotopyEquiv
  have hfin : ∀ n, Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of X)) := fun n ↦ by
    have : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj
        (TopCat.of (TopCat.sphere.{0} 1))) := ModuleCat.finite_singularHomology_sphere QMod 1 n
    exact Module.Finite.equiv (hEq.singularHomologyIso QMod n).symm.toLinearEquiv
  have hzero : ∀ n ≥ 3, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of X)) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne QMod (n := 1) (q := k + 1)
      (by omega)).of_iso (hEq.singularHomologyIso QMod (k + 2))
  have hbet : ∀ n, rationalBetti n X = Module.finrank ℚ (((singularHomologyFunctor
      (ModuleCat.{0} ℚ) n).obj QMod).obj (TopCat.of (TopCat.sphere.{0} 1))) := fun n ↦ by
    rw [rationalBetti_def]; exact (hEq.singularHomologyIso QMod n).toLinearEquiv.finrank_eq
  refine ⟨hfin, hzero, ?_⟩
  rw [rationalEulerChar_def, hbet 0, hbet 1, hbet 2,
    ModuleCat.finrank_singularHomology_sphere QMod 1 0,
    ModuleCat.finrank_singularHomology_sphere QMod 1 1,
    ModuleCat.finrank_singularHomology_sphere QMod 1 2]; simp

private noncomputable def homeomorphOfContinuousOpen {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hcont : Continuous f)
    (hbij : Function.Bijective f) (hopen : IsOpenMap f) : X ≃ₜ Y :=
  let e := Equiv.ofBijective f hbij
  { toEquiv := e, continuous_toFun := hcont
    continuous_invFun := by
      rw [continuous_def]; intro U hU
      have himg : e.symm ⁻¹' U = f '' U := by
        ext y; exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
          fun ⟨x, hx, h⟩ ↦ by subst h; change e.symm (e x) ∈ U; rwa [e.symm_apply_apply]⟩
      change IsOpen (e.symm ⁻¹' U); rw [himg]; exact hopen U hU }

private lemma kleinBottle_cyl_homeomorph (a b : ℝ) (hba : b - a ≤ 1) (W : Set TauCeti.KleinBottle)
    (hW : ∀ q, q ∈ W ↔ ∃ (z : Circle) (t : Set.Ioo a b),
      q = TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph z t.1) :
    Nonempty (Circle × Set.Ioo a b ≃ₜ ↥W) := by
  let φ := TauCeti.circleInvHomeomorph
  let f : Circle × Set.Ioo a b → ↥W := fun p ↦
    ⟨TauCeti.MappingTorus.mk φ p.1 p.2.1, (hW _).mpr ⟨p.1, p.2, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨z₁, t₁⟩ ⟨z₂, t₂⟩ heq
    obtain ⟨n, hzn, htn⟩ := (TauCeti.MappingTorus.mk_eq_iff φ).mp (congrArg Subtype.val heq)
    have hlt1 : |(n : ℝ)| < 1 := by
      rw [show (n : ℝ) = t₁.1 - t₂.1 by linarith]
      exact abs_lt.mpr ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
    have hn0 : n = 0 := by
      have : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := abs_lt.mp hlt1
      have h1 : n < 1 := by exact_mod_cast this.2
      have h2 : -1 < n := by exact_mod_cast this.1
      omega
    subst hn0; simp only [zpow_zero, Homeomorph.one_apply, Int.cast_zero, add_zero] at hzn htn
    exact Prod.ext hzn.symm (Subtype.ext htn.symm)
  have hf_open : IsOpenMap f := fun O hO ↦ by
    let O' : Set (Circle × ℝ) := (fun p : Circle × Set.Ioo a b ↦ (p.1, p.2.1)) '' O
    have hmk_open : IsOpen ((fun p : Circle × ℝ ↦ TauCeti.MappingTorus.mk φ p.1 p.2) '' O') :=
      (TauCeti.MappingTorus.isOpenMap_mk φ) O'
        ((IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).isOpenMap O hO)
    have himg : f '' O = Subtype.val ⁻¹'
        ((fun p : Circle × ℝ ↦ TauCeti.MappingTorus.mk φ p.1 p.2) '' O') := by
      ext ⟨q, hq⟩; constructor
      · rintro ⟨p, hp, heq⟩; exact ⟨(p.1, p.2.1), ⟨p, hp, rfl⟩, congrArg Subtype.val heq⟩
      · rintro ⟨⟨z₁, t₁⟩, ⟨⟨z', t'⟩, hpO, heq1⟩, heq2⟩
        have hz' : z' = z₁ := congrArg Prod.fst heq1
        have ht' : t'.1 = t₁ := congrArg Prod.snd heq1
        subst hz'; rw [← ht'] at heq2; exact ⟨⟨z', t'⟩, hpO, Subtype.ext heq2⟩
    rw [himg]; exact hmk_open.preimage continuous_subtype_val
  exact ⟨homeomorphOfContinuousOpen f (((TauCeti.MappingTorus.continuous_mk φ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    ⟨hf_inj, fun ⟨q, hq⟩ ↦ by obtain ⟨z, t, rfl⟩ := (hW q).mp hq; exact ⟨(z, t), rfl⟩⟩ hf_open⟩

private lemma kleinBottle_mem_ne_proj_iff (a : ℝ) (q : TauCeti.KleinBottle) :
    TauCeti.MappingTorus.proj TauCeti.circleInvHomeomorph q ≠ (a : UnitAddCircle) ↔
      ∃ (z : Circle) (t : Set.Ioo a (a + 1)),
        q = TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph z t.1 := by
  let φ := TauCeti.circleInvHomeomorph; constructor
  · intro hq; obtain ⟨⟨z, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective φ q
    rw [TauCeti.MappingTorus.proj_mk] at hq
    have hf_pos : 0 < Int.fract (t - a) := by
      rcases eq_or_lt_of_le (Int.fract_nonneg (t - a)) with h0 | hpos
      · exfalso; apply hq; rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        exact ⟨⌊t - a⌋, by
          have hfl := Int.fract_add_floor (t - a); rw [← h0, zero_add] at hfl
          simp only [zsmul_eq_mul, mul_one]; linarith⟩
      · exact hpos
    refine ⟨(φ ^ (-⌊t - a⌋)) z,
      ⟨Int.fract (t - a) + a, by linarith, by linarith [Int.fract_lt_one (t - a)]⟩, ?_⟩
    have h1 := TauCeti.MappingTorus.mk_vadd φ ⌊t - a⌋ ((φ ^ (-⌊t - a⌋)) z) (Int.fract (t - a) + a)
    have hpow : (φ ^ ⌊t - a⌋) ((φ ^ (-⌊t - a⌋)) z) = z := by
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    have hsum : Int.fract (t - a) + a + (⌊t - a⌋ : ℝ) = t := by
      have := Int.fract_add_floor (t - a); linarith
    rw [hpow, hsum] at h1; dsimp only [φ] at h1 ⊢; exact h1
  · rintro ⟨z, t, rfl⟩; rw [TauCeti.MappingTorus.proj_mk]; intro ha
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (show t.1 ∈ Ico a (a + 1) from
      ⟨t.2.1.le, t.2.2⟩) (show a ∈ Ico a (a + 1) from ⟨le_rfl, by linarith⟩)).mp ha
    linarith [t.2.1]

private lemma isOpen_kleinBottle_cyl (a b : ℝ) :
    IsOpen {q : TauCeti.KleinBottle | ∃ (z : Circle) (t : Set.Ioo a b),
      q = TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph z t.1} := by
  let qK := fun p : Circle × ℝ ↦ TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph p.1 p.2
  have himg : qK '' (Set.univ ×ˢ Set.Ioo a b) =
      {q : TauCeti.KleinBottle | ∃ (z : Circle) (t : Set.Ioo a b),
        q = TauCeti.MappingTorus.mk TauCeti.circleInvHomeomorph z t.1} := by
    ext q; exact ⟨fun ⟨⟨z, t⟩, ⟨_, ht⟩, h⟩ ↦ ⟨z, ⟨t, ht⟩, h.symm⟩,
      fun ⟨z, t, h⟩ ↦ ⟨(z, t.1), ⟨trivial, t.2⟩, h.symm⟩⟩
  rw [← himg]; exact (TauCeti.MappingTorus.isOpenMap_mk _) _ (isOpen_univ.prod isOpen_Ioo)

private lemma rationalEulerChar_kleinBottle : rationalEulerChar TauCeti.KleinBottle = 0 := by
  let φ := TauCeti.circleInvHomeomorph; let π := TauCeti.MappingTorus.proj φ
  let U : Set TauCeti.KleinBottle := {q | π q ≠ ((0 : ℝ) : UnitAddCircle)}
  let V : Set TauCeti.KleinBottle := {q | π q ≠ ((1 / 2 : ℝ) : UnitAddCircle)}
  have hUo : IsOpen U := (isClosed_singleton (x := ((0 : ℝ) : UnitAddCircle))).isOpen_compl.preimage
    (TauCeti.MappingTorus.continuous_proj φ)
  have hVo : IsOpen V :=
    (isClosed_singleton (x := ((1 / 2 : ℝ) : UnitAddCircle))).isOpen_compl.preimage
      (TauCeti.MappingTorus.continuous_proj φ)
  have hUV : U ∪ V = Set.univ := eq_univ_of_forall fun q ↦ by
    by_cases h0 : π q = ((0 : ℝ) : UnitAddCircle)
    · right; intro hhalf
      have h01 : (0 : ℝ) = 1 / 2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show (0 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)
        (show (1 / 2 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)).mp (h0.symm.trans hhalf)
      norm_num at h01
    · exact Or.inl h0
  obtain ⟨eU⟩ := kleinBottle_cyl_homeomorph 0 1 (by norm_num) U fun q ↦ by
    simpa [U, π, zero_add] using kleinBottle_mem_ne_proj_iff 0 q
  obtain ⟨eV⟩ := kleinBottle_cyl_homeomorph (1 / 2) (3 / 2) (by norm_num) V fun q ↦ by
    convert kleinBottle_mem_ne_proj_iff (1 / 2) q using 2; norm_num
  let W₁ : Set TauCeti.KleinBottle :=
    {q | ∃ (z : Circle) (t : Set.Ioo (0 : ℝ) (1 / 2)), q = TauCeti.MappingTorus.mk φ z t.1}
  let W₂ : Set TauCeti.KleinBottle :=
    {q | ∃ (z : Circle) (t : Set.Ioo (1 / 2 : ℝ) 1), q = TauCeti.MappingTorus.mk φ z t.1}
  obtain ⟨eW₁⟩ := kleinBottle_cyl_homeomorph 0 (1 / 2) (by norm_num) W₁ (fun _ ↦ Iff.rfl)
  obtain ⟨eW₂⟩ := kleinBottle_cyl_homeomorph (1 / 2) 1 (by norm_num) W₂ (fun _ ↦ Iff.rfl)
  have hUV_eq : U ∩ V = W₁ ∪ W₂ := by
    ext q; constructor
    · rintro ⟨hqU, hqV⟩
      obtain ⟨z, ⟨t, ht0, ht1⟩, hq⟩ := (kleinBottle_mem_ne_proj_iff 0 q).mp hqU
      rw [zero_add] at ht1
      have ht_ne : t ≠ 1 / 2 := fun ht_eq ↦ hqV (by
        dsimp only [π]; rw [hq, TauCeti.MappingTorus.proj_mk]; dsimp only; rw [ht_eq])
      exact (lt_or_gt_of_ne ht_ne).elim (fun h1 ↦ Or.inl ⟨z, ⟨t, ht0, h1⟩, hq⟩)
        fun h2 ↦ Or.inr ⟨z, ⟨t, h2, ht1⟩, hq⟩
    · rintro (⟨z, t, rfl⟩ | ⟨z, t, rfl⟩)
      · refine ⟨(kleinBottle_mem_ne_proj_iff 0 _).mpr
            ⟨z, ⟨t.1, t.2.1, by linarith [t.2.2]⟩, rfl⟩,
          (kleinBottle_mem_ne_proj_iff (1 / 2) _).mpr
            ⟨φ z, ⟨t.1 + 1, by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩⟩
        have hmv := TauCeti.MappingTorus.mk_vadd φ (-1) (φ z) (t.1 + 1)
        rw [zpow_neg_one, show (φ⁻¹ (φ z)) = z from φ.symm_apply_apply z,
          Int.cast_neg, Int.cast_one, add_neg_cancel_right] at hmv
        dsimp only [φ] at hmv ⊢; exact hmv
      · exact ⟨(kleinBottle_mem_ne_proj_iff 0 _).mpr ⟨z, ⟨t.1, by linarith [t.2.1], by
            linarith [t.2.2]⟩, rfl⟩,
          (kleinBottle_mem_ne_proj_iff (1 / 2) _).mpr ⟨z, ⟨t.1, t.2.1, by linarith [t.2.2]⟩, rfl⟩⟩
  have hdisj : Disjoint W₁ W₂ := Set.disjoint_left.mpr fun _ ⟨_, t₁, h1⟩ ⟨_, t₂, h2⟩ ↦ by
    obtain ⟨n, -, htn⟩ := (TauCeti.MappingTorus.mk_eq_iff φ).mp (h1.symm.trans h2)
    have hlt1 : |(n : ℝ)| < 1 := by
      rw [show (n : ℝ) = t₁.1 - t₂.1 by linarith]
      exact abs_lt.mpr ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
    have hn0 : n = 0 := by
      have : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := abs_lt.mp hlt1
      have h1 : n < 1 := by exact_mod_cast this.2
      have h2 : -1 < n := by exact_mod_cast this.1
      omega
    subst hn0; simp only [Int.cast_zero, add_zero] at htn; linarith [t₁.2.2, t₂.2.1]
  have heUV : (↥W₁ ⊕ ↥W₂) ≃ₜ ↥(U ∩ V) := by
    let fwd : ↥W₁ ⊕ ↥W₂ → ↥(U ∩ V) :=
      Sum.elim (fun x ↦ ⟨x.1, hUV_eq ▸ Or.inl x.2⟩) (fun y ↦ ⟨y.1, hUV_eq ▸ Or.inr y.2⟩)
    have hbij : Function.Bijective fwd := ⟨by
      rintro (x₁ | y₁) (x₂ | y₂) heq
      · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : ↥(U ∩ V) → _) heq))
      · exact absurd ((congrArg Subtype.val heq) ▸ y₂.2) (Set.disjoint_left.mp hdisj x₁.2)
      · exact absurd ((congrArg Subtype.val heq).symm ▸ y₁.2) (Set.disjoint_left.mp hdisj x₂.2)
      · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : ↥(U ∩ V) → _) heq)),
      fun ⟨q, hq⟩ ↦ (hUV_eq ▸ hq).elim (fun h ↦ ⟨Sum.inl ⟨q, h⟩, rfl⟩)
        (fun h ↦ ⟨Sum.inr ⟨q, h⟩, rfl⟩)⟩
    have hW₁ : IsOpen W₁ := isOpen_kleinBottle_cyl 0 (1 / 2)
    have hW₂ : IsOpen W₂ := isOpen_kleinBottle_cyl (1 / 2) 1
    have hopen : IsOpenMap fwd := fun O hO ↦ by
      rw [isOpen_sum_iff] at hO
      have himg : fwd '' O = Subtype.val ⁻¹'
          (Subtype.val '' (Sum.inl ⁻¹' O) ∪ Subtype.val '' (Sum.inr ⁻¹' O)) := by
        ext ⟨q, hq⟩; constructor
        · rintro ⟨x | y, hxO, heq⟩
          · exact Or.inl ⟨x, hxO, congrArg Subtype.val heq⟩
          · exact Or.inr ⟨y, hxO, congrArg Subtype.val heq⟩
        · rintro (⟨x, hxO, rfl⟩ | ⟨y, hyO, rfl⟩)
          · exact ⟨Sum.inl x, hxO, rfl⟩
          · exact ⟨Sum.inr y, hyO, rfl⟩
      rw [himg]; exact ((hW₁.isOpenEmbedding_subtypeVal.isOpenMap _ hO.1).union
        (hW₂.isOpenEmbedding_subtypeVal.isOpenMap _ hO.2)).preimage continuous_subtype_val
    exact homeomorphOfContinuousOpen fwd (Continuous.sumElim (continuous_subtype_val.subtype_mk _)
      (continuous_subtype_val.subtype_mk _)) hbij hopen
  let F : Bool → Type := fun b ↦ match b with
    | true => Circle × Set.Ioo (0 : ℝ) (1 / 2)
    | false => Circle × Set.Ioo (1 / 2 : ℝ) 1
  let _ : ∀ b : Bool, TopologicalSpace (F b) := fun b ↦ by
    cases b
    · exact inferInstanceAs (TopologicalSpace (Circle × Set.Ioo (1 / 2 : ℝ) 1))
    · exact inferInstanceAs (TopologicalSpace (Circle × Set.Ioo (0 : ℝ) (1 / 2)))
  let eB : Sigma F ≃ₜ (Circle × Set.Ioo (0 : ℝ) (1 / 2)) ⊕ (Circle × Set.Ioo (1 / 2 : ℝ) 1) :=
    { toFun := fun ⟨b, x⟩ ↦ match b, x with | true, x => Sum.inl x | false, x => Sum.inr x
      invFun := Sum.elim (fun x ↦ ⟨true, x⟩) (fun x ↦ ⟨false, x⟩)
      left_inv := fun ⟨b, x⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl
      continuous_toFun := continuous_sigma_iff.mpr fun b ↦ by
        cases b; exacts [continuous_inr, continuous_inl]
      continuous_invFun := Continuous.sumElim
        (@continuous_sigmaMk Bool F _ true) (@continuous_sigmaMk Bool F _ false) }
  let eUV_sig : Sigma F ≃ₜ ↥(U ∩ V) := (eB.trans (eW₁.sumCongr eW₂)).trans heUV
  have hK_cl := closedSurface_rationalEulerChar (M := TauCeti.KleinBottle)
  have hU_hom := homology_of_homeomorph_circle_prod_Ioo (by norm_num) eU
  have hV_hom := homology_of_homeomorph_circle_prod_Ioo (by norm_num) eV
  have hsig_hom : ∀ b : Bool, (∀ n, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ)
      n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (F b)))) ∧
      (∀ n ≥ 3, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (F b)))) ∧ rationalEulerChar (F b) = 0 := fun b ↦ by
    cases b
    · exact homology_of_homeomorph_circle_prod_Ioo (by norm_num) (Homeomorph.refl _)
    · exact homology_of_homeomorph_circle_prod_Ioo (by norm_num) (Homeomorph.refl _)
  have hUV_fin : ∀ n, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(U ∩ V))) := fun n ↦ by
    have := (rationalBetti_sigma_finite F n fun b ↦ (hsig_hom b).1 n).1
    exact Module.Finite.equiv
      (eUV_sig.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℚ ℚ) n).toLinearEquiv
  have hUV_0 : ∀ n ≥ 3, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(U ∩ V))) := fun n hn ↦ by
    have hbet0 : rationalBetti n ↥(U ∩ V) = 0 := by
      rw [Homeomorph.rationalBetti_eq eUV_sig.symm n,
        (rationalBetti_sigma_finite F n fun b ↦ (hsig_hom b).1 n).2]
      have hb : ∀ b : Bool, rationalBetti n (F b) = 0 := fun b ↦ by
        rw [rationalBetti_def]; exact ModuleCat.finrank_eq_zero_of_isZero ((hsig_hom b).2.1 n hn)
      simp [hb]
    rw [rationalBetti_def] at hbet0; have := hUV_fin n
    exact ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := ℚ)).mp hbet0)
  have hUV_χ : rationalEulerChar ↥(U ∩ V) = 0 := by
    rw [Homeomorph.rationalEulerChar_eq eUV_sig.symm,
      rationalEulerChar_sigma_finite F fun b n _ ↦ (hsig_hom b).1 n]
    simp [(hsig_hom true).2.2, (hsig_hom false).2.2]
  have hMV := rationalEulerChar_mayerVietoris hUo hVo hUV hK_cl.1 hU_hom.1 hV_hom.1 hUV_fin
    hK_cl.2.1 hU_hom.2.1 hV_hom.2.1 hUV_0
  rw [hU_hom.2.2, hV_hom.2.2, hUV_χ] at hMV; linarith

private lemma nonempty_homeomorph_kleinBottle_crosscapWord_two :
    Nonempty (TauCeti.KleinBottle ≃ₜ Homeomorph.MappingClassGroup.PolygonQuotient
      (Homeomorph.MappingClassGroup.crosscapWord 2)) := by
  open Homeomorph.MappingClassGroup in
  rcases normalForm_homeomorph_unique (S := TauCeti.KleinBottle) with
    ⟨⟨e⟩, -, -⟩ | ⟨⟨g, ⟨hg, ⟨e⟩⟩, -⟩, -, -⟩ | ⟨⟨k, ⟨hk, ⟨e⟩⟩, -⟩, -, -⟩
  · exfalso; obtain ⟨eS⟩ := polygonQuotient_sphereWord_homeomorph
    have hχ := Homeomorph.rationalEulerChar_eq (e.trans eS)
    rw [rationalEulerChar_kleinBottle, ((closedSurface_rationalEulerChar (M := OnePoint ℂ)).2.2.2.1
      isOrientableSurface_onePoint_complex).2, TauCeti.surfaceGenus_onePoint_complex] at hχ
    norm_num at hχ
  · exfalso; by_cases hg1 : g = 1
    · subst hg1; obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
      exact TauCeti.KleinBottle.isEmpty_homeomorph_torus.false (e.trans eT)
    · have hg2 : 2 ≤ g := by omega
      have : NeZero g := ⟨by omega⟩
      let eH := TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
      have hχ := Homeomorph.rationalEulerChar_eq (e.trans eH)
      rw [rationalEulerChar_kleinBottle] at hχ
      have : _root_.IsTopologicalSurface (TauCeti.UpperHalfPlane.HyperbolicSurface hg2) :=
        IsTopologicalSurface.of_chartedSpace ℂ Complex.finrank_real_complex
      have hor : IsOrientableSurface (TauCeti.UpperHalfPlane.HyperbolicSurface hg2) :=
        IsOrientableSurface.of_homologicalOrientation Complex.finrank_real_complex
          (TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg2).some
      have hcl := (closedSurface_rationalEulerChar
        (M := TauCeti.UpperHalfPlane.HyperbolicSurface hg2)).2.2.2.1 hor
      rw [hcl.2, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2] at hχ; omega
  · have hχ := Homeomorph.rationalEulerChar_eq e
    rw [rationalEulerChar_kleinBottle, rationalEulerChar_crosscapWord hk] at hχ
    have hk2 : k = 2 := by omega
    subst hk2; exact ⟨e⟩

private lemma not_isOrientableSurface_kleinBottle : ¬ IsOrientableSurface TauCeti.KleinBottle := by
  obtain ⟨e⟩ := nonempty_homeomorph_kleinBottle_crosscapWord_two
  obtain ⟨j, hj⟩ := Homeomorph.MappingClassGroup.exists_isOpenEmbedding_openMoebius_crosscapWord
    (k := 2) (by decide)
  intro hOr
  exact (isOrientableSurface_iff _).mp ((IsOrientableSurface.homeomorph_iff e).mp hOr) j
    hj.isEmbedding

example : orientabilityClass (OnePoint ℂ) = .orientable ∧ richardsGenus (OnePoint ℂ) = 0 := by
  classical
  have hor : orientabilityClass (OnePoint ℂ) = .orientable := by
    rw [orientabilityClass_def]; simp [isOrientableSurface_onePoint_complex]
  have hgen : richardsGenus (OnePoint ℂ) = 0 := by
    let P₀ := univSubsurface (OnePoint ℂ) inferInstance
    have hP₀_χ : P₀.cappedEulerChar = 2 := by
      rw [univSubsurface_cappedEulerChar,
        ((closedSurface_rationalEulerChar (M := OnePoint ℂ)).2.2.2.1
          isOrientableSurface_onePoint_complex).2, TauCeti.surfaceGenus_onePoint_complex]; norm_num
    have hP₀_g : P₀.cappedGenus = 0 := by
      rw [CompactBorderedSubsurface.cappedGenus_def, hP₀_χ]; norm_num
    have hle : richardsGenus (OnePoint ℂ) ≤ 0 := by
      rw [richardsGenus_def]; refine iSup_le fun P ↦ ?_
      have hmono := CompactBorderedSubsurface.cappedGenus_mono inferInstance
        (show P.carrier ⊆ interior P₀.carrier by simp [P₀, univSubsurface])
      rw [hP₀_g] at hmono; simp [Nat.eq_zero_of_le_zero hmono]
    exact le_antisymm hle bot_le
  exact ⟨hor, hgen⟩

example :
    orientabilityClass (Homeomorph.MappingClassGroup.PolygonQuotient
      (Homeomorph.MappingClassGroup.crosscapWord 1)) = .oddlyNonorientable := by
  classical
  obtain ⟨e⟩ := nonempty_homeomorph_realProjectiveSpace_two_crosscapWord_one
  rw [← Homeomorph.orientabilityClass_eq e]
  have hnot : ¬ IsOrientableSurface (TauCeti.RealProjectiveSpace 2) := by
    obtain ⟨j, hj⟩ := Homeomorph.MappingClassGroup.exists_isOpenEmbedding_openMoebius_crosscapWord
      (k := 1) le_rfl
    intro hor; exact (isOrientableSurface_iff _).mp ((IsOrientableSurface.homeomorph_iff e).mp hor)
      j hj.isEmbedding
  let P₀ := univSubsurface (TauCeti.RealProjectiveSpace 2) inferInstance
  have hP₀_or : IsOrientableSurface ↥P₀.carrierᶜ := univSubsurface_compl_isOrientable inferInstance
  have hP₀_odd : Odd P₀.cappedEulerChar := by
    rw [univSubsurface_cappedEulerChar, Homeomorph.rationalEulerChar_eq e,
      rationalEulerChar_crosscapWord le_rfl]; norm_num
  rw [orientabilityClass_def]
  have hex : ∃ P : CompactBorderedSubsurface (TauCeti.RealProjectiveSpace 2),
      IsOrientableSurface ↥P.carrierᶜ ∧ Odd P.cappedEulerChar := ⟨P₀, hP₀_or, hP₀_odd⟩
  simp [hnot, hex]

example :
    orientabilityClass (Homeomorph.MappingClassGroup.PolygonQuotient
      (Homeomorph.MappingClassGroup.crosscapWord 2)) = .evenlyNonorientable := by
  classical
  obtain ⟨e⟩ := nonempty_homeomorph_kleinBottle_crosscapWord_two
  rw [← Homeomorph.orientabilityClass_eq e]
  let P₀ := univSubsurface TauCeti.KleinBottle inferInstance
  have hP₀_or : IsOrientableSurface ↥P₀.carrierᶜ := univSubsurface_compl_isOrientable inferInstance
  have hP₀_χ : P₀.cappedEulerChar = 0 := by
    rw [univSubsurface_cappedEulerChar, rationalEulerChar_kleinBottle]
  have hnot_odd : ¬ ∃ P : CompactBorderedSubsurface TauCeti.KleinBottle,
      IsOrientableSurface ↥P.carrierᶜ ∧ Odd P.cappedEulerChar := by
    rintro ⟨P, hPor, hodd⟩
    have hmod := cappedEulerChar_mod_two_eq_of_isOrientable_compl hPor hP₀_or
    rw [hP₀_χ] at hmod; rcases hodd with ⟨k, hk⟩; omega
  rw [orientabilityClass_def]
  have hex : ∃ P : CompactBorderedSubsurface TauCeti.KleinBottle,
      IsOrientableSurface ↥P.carrierᶜ := ⟨P₀, hP₀_or⟩
  simp [not_isOrientableSurface_kleinBottle, hnot_odd, hex]

example : ∃ (K : CanonicalSurfaceExhaustion (OnePoint ℂ)),
    nonOrientableEndSet (OnePoint ℂ) = ∅ ∧ nonPlanarEndSet (OnePoint ℂ) = ∅ ∧
    (∃ N : ℕ, ∀ n ≥ N, (K.stage n).cappedEulerChar % 2 = (K.stage N).cappedEulerChar % 2) ∧
    richardsGenus (OnePoint ℂ) < ⊤ := by
  obtain ⟨K⟩ := exists_canonicalSurfaceExhaustion (S := OnePoint ℂ) inferInstance
  have hE2 : nonOrientableEndSet (OnePoint ℂ) = ∅ := by
    ext e
    simp only [mem_nonOrientableEndSet_iff, isOrientableEnd_def, mem_empty_iff_false, iff_false,
      not_not]
    refine ⟨Set.univ, isCompact_univ, ?_⟩; rw [isOrientableSurface_iff]; intro j _
    exact disjoint_right.mp (e.disjoint_componentSet isCompact_univ) (mem_univ _)
      (j (TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) 0 0)).2
  have hE1 : nonPlanarEndSet (OnePoint ℂ) = ∅ := by
    ext e
    simp only [mem_nonPlanarEndSet_iff, isPlanarEnd_def, mem_empty_iff_false, iff_false, not_not]
    exact ⟨Set.univ, isCompact_univ, isPlanarSurface_onePoint_complex.of_embedding
      Topology.IsEmbedding.subtypeVal⟩
  exact ⟨K, hE2, hE1, cappedEulerChar_parity_stabilizes hE2 K,
    richardsGenus_lt_top_of_nonPlanarEndSet_empty hE1⟩

end NonVacuity

end PaperLib
