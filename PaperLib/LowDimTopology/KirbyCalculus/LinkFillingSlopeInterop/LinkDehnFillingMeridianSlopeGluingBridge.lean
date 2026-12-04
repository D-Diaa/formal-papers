/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Link.Surgery

import TauCeti.LowDimTopology.DehnSurgery.Unknot
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Unknot
import TauCeti.Topology.Circle.MatrixAction
import TauCeti.Topology.Homeomorph.SetCongr
import Mathlib.Data.Set.Function
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

/-!
# Link Dehn Fillings, Meridian-Slope Gluing, and Kirby Framing Shifts

This module develops the universal gluing, descent, quotient-continuity, compactness, slope-casting,
and Kirby framing-shift theory connecting multi-component link Dehn fillings
(`TauCeti.LinkDehnFilling`) with rational link surgery slopes
(`TauCeti.IsSolidTorusLinkNeighborhood.surgerySlope`) and simultaneous solid-torus meridian twists.
All results are proved under standard Lean axioms.

## Main definitions

* `LowDimTopology.DehnFillingHyperidealInterop.CompatibleFillingMaps`: boundary-gluing
  compatibility for maps defined on a link exterior and its filling solid tori.
* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFillingContinuousMapEquiv`: universal
  pushout equivalence for continuous maps out of a finite-component link Dehn filling.
* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFillingCastSlope`: slope-family transport
  for a link Dehn filling.
* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFillingHomeomorphOfSolidTorus`,
  `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFillingHomeomorphOfTwist`: multi-component
  solid-torus gluing homeomorphisms, including Kirby meridian-twist invariance.
* `LowDimTopology.DehnFillingHyperidealInterop.kirbySlopeShift`,
  `LowDimTopology.DehnFillingHyperidealInterop.kirbySlopeShiftEquiv`: the `ℤ`-action on
  `OnePoint ℚ` translating finite rational slopes by integers while fixing `∞`.
* `LowDimTopology.DehnFillingHyperidealInterop.twistBoundaryHomologyCongr`,
  `LowDimTopology.DehnFillingHyperidealInterop.twistBoundarySlopeCongr`: canonical boundary
  homology and slope identifications induced by a meridian twist of a solid-torus neighborhood.
* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFillingOfTwistNeighborhood`,
  `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFillingCompTwistSurgerySlope`: transport
  of link Dehn fillings across simultaneous meridian twists of the solid-torus neighborhoods.
* `LowDimTopology.DehnFillingHyperidealInterop.trivialSurgeryDehnFilling`: canonical trivial
  `∞`-surgery Dehn filling recovering the ambient space.

## Main results

* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFilling_desc_boundaryAgree_simp`:
  glued maps agree across every exterior and filling boundary torus.
* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFilling_continuous_iff`: universal quotient
  continuity criterion for maps out of a finite-component link Dehn filling.
* `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFilling_range_inter_iUnion_solidTorus`,
  `LowDimTopology.DehnFillingHyperidealInterop.linkDehnFilling_compactSpace`: boundary-torus
  intersections and compactness of a finite-component link Dehn filling in a compact ambient space.
* `LowDimTopology.DehnFillingHyperidealInterop.surgerySlope_meridian_framingChange`: Kirby
  framing-shift formula and `∞`-meridian invariance for link surgery slopes.
* `LowDimTopology.DehnFillingHyperidealInterop.framingNumber_comp_twist`,
  `LowDimTopology.DehnFillingHyperidealInterop.surgerySlope_compTwist_invariant`: Seifert framing
  transformation and geometric invariance of surgery slopes under solid-torus meridian twists.
* `LowDimTopology.DehnFillingHyperidealInterop.surgerySlope_infty_trivialFilling_iff`:
  characterization of all-`∞` rational surgery slopes as all-meridian trivial fillings.
* `LowDimTopology.DehnFillingHyperidealInterop.unknot_kirbyFramingShift_witness`,
  `LowDimTopology.DehnFillingHyperidealInterop.hopfLink_trivialSurgery_gluing_witness`: concrete
  non-degenerate witnesses on the unknot and two-component Hopf link in `S³`.
-/

public section

noncomputable section

open CategoryTheory Function Limits Metric Set TauCeti Topology
open scoped OnePoint Manifold

namespace LowDimTopology.DehnFillingHyperidealInterop

/-! ### Universal Gluing, Descent, and Quotient Continuity -/

section GluingAndDescent

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

/-- Boundary-gluing compatibility for maps `a` on a link exterior and `b i` on the filling solid
tori of a `LinkDehnFilling`. -/
@[expose]
def CompatibleFillingMaps {Z : Type*} (F : LinkDehnFilling h s Y)
    (a : linkExterior Φ → Z) (b : ι → SolidTorus → Z) : Prop :=
  ∀ i q, a (h.exteriorBoundaryInclusion i (F.gluing i q)) =
    b i (SolidTorus.boundaryInclusion q)

/-- Definitional unfolding of `CompatibleFillingMaps`. -/
theorem compatibleFillingMaps_def {Z : Type*} (F : LinkDehnFilling h s Y)
    (a : linkExterior Φ → Z) (b : ι → SolidTorus → Z) :
    CompatibleFillingMaps F a b =
      ∀ i q, a (h.exteriorBoundaryInclusion i (F.gluing i q)) =
        b i (SolidTorus.boundaryInclusion q) := rfl

/-- Characterization of `CompatibleFillingMaps` by pointwise boundary agreement. -/
@[simp]
theorem compatibleFillingMaps_iff {Z : Type*} (F : LinkDehnFilling h s Y)
    (a : linkExterior Φ → Z) (b : ι → SolidTorus → Z) :
    CompatibleFillingMaps F a b ↔
      ∀ i q, a (h.exteriorBoundaryInclusion i (F.gluing i q)) =
        b i (SolidTorus.boundaryInclusion q) := Iff.rfl

/-- Postcomposition preserves boundary-gluing compatibility. -/
theorem compatibleFillingMaps_comp {Z W : Type*} {F : LinkDehnFilling h s Y}
    {a : linkExterior Φ → Z} {b : ι → SolidTorus → Z}
    (g : Z → W) (hab : CompatibleFillingMaps F a b) :
    CompatibleFillingMaps F (g ∘ a) (fun i ↦ g ∘ b i) := fun i q ↦ congrArg g (hab i q)

/-- Constant maps on the link exterior and filling solid tori are always gluing-compatible. -/
theorem compatibleFillingMaps_const {Z : Type*} (F : LinkDehnFilling h s Y) (z₀ : Z) :
    CompatibleFillingMaps F (fun _ ↦ z₀) (fun _ _ ↦ z₀) := fun _ _ ↦ rfl

/-- Restricting any map on the filled space yields a gluing-compatible family on the pieces. -/
theorem compatibleFillingMaps_of_map {Z : Type*} (F : LinkDehnFilling h s Y) (φ : Y → Z) :
    CompatibleFillingMaps F (φ ∘ F.exteriorEmbedding) (fun i ↦ φ ∘ F.solidTorusEmbedding i) :=
  fun i q ↦ congrArg φ (F.exteriorEmbedding_exteriorBoundaryInclusion i q)

/-- A descended continuous map `F.desc a b hab` agrees on matching exterior and filling boundary
points across every component. -/
theorem linkDehnFilling_desc_boundaryAgree_simp [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y) (a : C(linkExterior Φ, Z)) (b : ι → C(SolidTorus, Z))
    (hab : CompatibleFillingMaps F a (fun i ↦ b i)) (i : ι) (q : Circle × Circle) :
    F.desc a b hab (F.exteriorEmbedding (h.exteriorBoundaryInclusion i (F.gluing i q))) =
      F.desc a b hab (F.solidTorusEmbedding i (SolidTorus.boundaryInclusion q)) :=
  congrArg (F.desc a b hab) (F.exteriorEmbedding_exteriorBoundaryInclusion i q)

/-- Postcomposition commutes with universal descent out of a finite-component link Dehn filling. -/
theorem linkDehnFilling_desc_comp [Finite ι] {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (F : LinkDehnFilling h s Y) (g : C(Z, W))
    (a : C(linkExterior Φ, Z)) (b : ι → C(SolidTorus, Z))
    (hab : CompatibleFillingMaps F a (fun i ↦ b i)) :
    g.comp (F.desc a b hab) =
      F.desc (g.comp a) (fun i ↦ g.comp (b i)) (compatibleFillingMaps_comp g hab) :=
  F.desc_unique _
    (fun x ↦ congrArg g (F.desc_exteriorEmbedding a b hab x))
    (fun i p ↦ congrArg g (F.desc_solidTorusEmbedding a b hab i p))

/-- Descending the canonical piece embeddings recovers the identity map on the filled space. -/
@[simp]
theorem linkDehnFilling_desc_id [Finite ι] (F : LinkDehnFilling h s Y) :
    F.desc ⟨F.exteriorEmbedding, F.isClosedEmbedding_exteriorEmbedding.continuous⟩
      (fun i ↦ ⟨F.solidTorusEmbedding i, (F.isClosedEmbedding_solidTorusEmbedding i).continuous⟩)
      (compatibleFillingMaps_of_map F id) = ContinuousMap.id Y :=
  (F.desc_unique _ (fun _ ↦ rfl) (fun _ _ ↦ rfl)).symm

/-- Universal quotient continuity for a finite-component link Dehn filling. -/
theorem linkDehnFilling_continuous_iff [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y) (φ : Y → Z) :
    Continuous φ ↔
      Continuous (φ ∘ F.exteriorEmbedding) ∧ ∀ i, Continuous (φ ∘ F.solidTorusEmbedding i) := by
  refine ⟨fun hφ ↦ ⟨hφ.comp F.isClosedEmbedding_exteriorEmbedding.continuous,
    fun i ↦ hφ.comp (F.isClosedEmbedding_solidTorusEmbedding i).continuous⟩, fun ⟨hE, hS⟩ ↦ ?_⟩
  let a : C(linkExterior Φ, Z) := ⟨φ ∘ F.exteriorEmbedding, hE⟩
  let b : ι → C(SolidTorus, Z) := fun i ↦ ⟨φ ∘ F.solidTorusEmbedding i, hS i⟩
  let ψ : C(Y, Z) := F.desc a b (compatibleFillingMaps_of_map F φ)
  have hEq : φ = ψ := by
    funext y
    obtain ⟨x, rfl⟩ | hy := F.range_union_iUnion_range.symm ▸ mem_univ y
    · exact (F.desc_exteriorEmbedding a b (compatibleFillingMaps_of_map F φ) x).symm
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      exact (F.desc_solidTorusEmbedding a b (compatibleFillingMaps_of_map F φ) i p).symm
  rw [hEq]; exact ψ.continuous

/-- Universal pushout bijection between continuous maps out of a finite-component link Dehn filling
and boundary-compatible pairs of continuous maps on the pieces. -/
def linkDehnFillingContinuousMapEquiv [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y) :
    C(Y, Z) ≃ { p : C(linkExterior Φ, Z) × (ι → C(SolidTorus, Z)) //
      CompatibleFillingMaps F p.1 (fun i ↦ p.2 i) } where
  toFun φ :=
    ⟨(φ.comp ⟨F.exteriorEmbedding, F.isClosedEmbedding_exteriorEmbedding.continuous⟩,
      fun i ↦ φ.comp ⟨F.solidTorusEmbedding i,
        (F.isClosedEmbedding_solidTorusEmbedding i).continuous⟩),
      compatibleFillingMaps_of_map F φ⟩
  invFun p := F.desc p.1.1 p.1.2 p.2
  left_inv _ := (F.desc_unique _ (fun _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  right_inv _ := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun x ↦ F.desc_exteriorEmbedding _ _ _ x)
    (funext fun i ↦ ContinuousMap.ext fun q ↦ F.desc_solidTorusEmbedding _ _ _ i q)

/-- First component of `linkDehnFillingContinuousMapEquiv` on a continuous map. -/
@[simp]
theorem linkDehnFillingContinuousMapEquiv_apply_fst [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y) (φ : C(Y, Z)) :
    (linkDehnFillingContinuousMapEquiv F φ).1.1 =
      φ.comp ⟨F.exteriorEmbedding, F.isClosedEmbedding_exteriorEmbedding.continuous⟩ := (rfl)

/-- Second component of `linkDehnFillingContinuousMapEquiv` on a continuous map. -/
@[simp]
theorem linkDehnFillingContinuousMapEquiv_apply_snd [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y) (φ : C(Y, Z)) (i : ι) :
    (linkDehnFillingContinuousMapEquiv F φ).1.2 i =
      φ.comp ⟨F.solidTorusEmbedding i, (F.isClosedEmbedding_solidTorusEmbedding i).continuous⟩ :=
  (rfl)

/-- Inverse of `linkDehnFillingContinuousMapEquiv` is universal descent `F.desc`. -/
@[simp]
theorem linkDehnFillingContinuousMapEquiv_symm_apply [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y)
    (p : { p : C(linkExterior Φ, Z) × (ι → C(SolidTorus, Z)) //
      CompatibleFillingMaps F p.1 (fun i ↦ p.2 i) }) :
    (linkDehnFillingContinuousMapEquiv F).symm p = F.desc p.1.1 p.1.2 p.2 := (rfl)

/-- Each filling solid torus meets the embedded link exterior along the corresponding exterior
boundary torus. -/
theorem linkDehnFilling_range_inter_range_eq_exteriorBoundary
    (F : LinkDehnFilling h s Y) (i : ι) :
    range F.exteriorEmbedding ∩ range (F.solidTorusEmbedding i) =
      range (F.exteriorEmbedding ∘ h.exteriorBoundaryInclusion i) := by
  rw [F.range_inter_range i]
  ext y
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨F.gluing i q, F.exteriorEmbedding_exteriorBoundaryInclusion i q⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(F.gluing i).symm q, ?_⟩
    have hEq := (F.exteriorEmbedding_exteriorBoundaryInclusion i ((F.gluing i).symm q)).symm
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hEq

/-- The intersection of the embedded link exterior with the union of all filling solid tori is the
union of the embedded exterior boundary tori. -/
theorem linkDehnFilling_range_inter_iUnion_solidTorus (F : LinkDehnFilling h s Y) :
    range F.exteriorEmbedding ∩ ⋃ i, range (F.solidTorusEmbedding i) =
      ⋃ i, range (F.exteriorEmbedding ∘ h.exteriorBoundaryInclusion i) := by
  rw [inter_iUnion]; exact iUnion_congr (linkDehnFilling_range_inter_range_eq_exteriorBoundary F)

/-- A point of the link exterior maps outside all filling solid tori iff it lies outside all
solid-torus neighborhoods of the link in the ambient space. -/
theorem linkDehnFilling_openExterior_mem_iff (F : LinkDehnFilling h s Y) (x : linkExterior Φ) :
    F.exteriorEmbedding x ∈ (⋃ i, range (F.solidTorusEmbedding i))ᶜ ↔
      (x : X) ∈ (⋃ i, range (Φ i))ᶜ := by
  have hxSdiff : (x : X) ∈ (⋃ i, range (Φ i))ᶜ ↔
      (x : X) ∉ ⋃ i, range (Φ i ∘ SolidTorus.boundaryInclusion) := by
    rw [← linkExterior_sdiff_iUnion_range Φ]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.2, hx⟩⟩
  rw [hxSdiff, mem_compl_iff, mem_iUnion, mem_iUnion]
  refine not_congr (exists_congr fun i ↦ ?_)
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, -, hq⟩ := F.exteriorEmbedding_eq_solidTorusEmbedding_iff.1 hp.symm
    refine ⟨F.gluing i q, ?_⟩
    rw [Function.comp_apply, ← h.coe_exteriorBoundaryInclusion_apply, ← hq]
  · rintro ⟨q, hq⟩
    have hxEq : x = h.exteriorBoundaryInclusion i q :=
      Subtype.ext (hq.symm.trans (h.coe_exteriorBoundaryInclusion_apply i q).symm)
    refine ⟨SolidTorus.boundaryInclusion ((F.gluing i).symm q), ?_⟩
    rw [← F.exteriorEmbedding_exteriorBoundaryInclusion i ((F.gluing i).symm q),
      Homeomorph.apply_symm_apply, ← hxEq]

/-- The exterior embedding restricts to a bijection between the open link exterior and the
complement of the union of all filling solid tori in the filled space. -/
theorem linkDehnFilling_openExterior_bijOn (F : LinkDehnFilling h s Y) :
    BijOn F.exteriorEmbedding { x : linkExterior Φ | (x : X) ∈ (⋃ i, range (Φ i))ᶜ }
      (⋃ i, range (F.solidTorusEmbedding i))ᶜ := by
  refine ⟨fun x hx ↦ (linkDehnFilling_openExterior_mem_iff F x).2 hx,
    F.isClosedEmbedding_exteriorEmbedding.injective.injOn, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := (eq_univ_iff_forall.1 F.range_union_iUnion_range y).resolve_right hy
  exact ⟨x, (linkDehnFilling_openExterior_mem_iff F x).1 hy, rfl⟩

/-- Transporting a link Dehn filling along the identity homeomorphism is the identity. -/
@[simp]
theorem linkDehnFilling_transHomeomorph_refl (F : LinkDehnFilling h s Y) :
    F.transHomeomorph (Homeomorph.refl Y) = F :=
  LinkDehnFilling.ext (F.transHomeomorph_exteriorEmbedding _)
    (funext fun i ↦ F.transHomeomorph_solidTorusEmbedding _ i)

/-- Transporting a link Dehn filling along homeomorphisms is functorial with respect to
composition. -/
theorem linkDehnFilling_transHomeomorph_trans {Y' Y'' : Type*}
    [TopologicalSpace Y'] [TopologicalSpace Y'']
    (F : LinkDehnFilling h s Y) (e₁ : Y ≃ₜ Y') (e₂ : Y' ≃ₜ Y'') :
    (F.transHomeomorph e₁).transHomeomorph e₂ = F.transHomeomorph (e₁.trans e₂) :=
  LinkDehnFilling.ext
    (by simp only [LinkDehnFilling.transHomeomorph_exteriorEmbedding]; rfl)
    (funext fun i ↦ by simp only [LinkDehnFilling.transHomeomorph_solidTorusEmbedding]; rfl)

/-- Universal descent out of a transported link Dehn filling factors through the inverse
homeomorphism. -/
theorem linkDehnFilling_transHomeomorph_desc [Finite ι] {Y' Z : Type*}
    [TopologicalSpace Y'] [TopologicalSpace Z]
    (F : LinkDehnFilling h s Y) (e : Y ≃ₜ Y')
    (a : C(linkExterior Φ, Z)) (b : ι → C(SolidTorus, Z))
    (hab : CompatibleFillingMaps F a (fun i ↦ b i)) :
    (F.transHomeomorph e).desc a b
        (fun i q ↦ by rw [F.transHomeomorph_gluing]; exact hab i q) =
      (F.desc a b hab).comp (e.symm : C(Y', Y)) := by
  refine ((F.transHomeomorph e).desc_unique _ (fun x ↦ ?_) (fun i p ↦ ?_)).symm
  · change (F.desc a b hab) (e.symm ((F.transHomeomorph e).exteriorEmbedding x)) = a x
    rw [F.transHomeomorph_exteriorEmbedding, Function.comp_apply, e.symm_apply_apply]
    exact F.desc_exteriorEmbedding a b hab x
  · change (F.desc a b hab) (e.symm ((F.transHomeomorph e).solidTorusEmbedding i p)) = b i p
    rw [F.transHomeomorph_solidTorusEmbedding, Function.comp_apply, e.symm_apply_apply]
    exact F.desc_solidTorusEmbedding a b hab i p

/-- Any finite-component link Dehn filling in a compact ambient space is compact. -/
theorem linkDehnFilling_compactSpace [CompactSpace X] [Finite ι]
    (F : LinkDehnFilling h s Y) : CompactSpace Y := by
  have : CompactSpace (linkExterior Φ) := isCompact_iff_compactSpace.1 h.isCompact_linkExterior
  have hExt : IsCompact (range F.exteriorEmbedding) :=
    isCompact_range F.isClosedEmbedding_exteriorEmbedding.continuous
  have hSol : IsCompact (⋃ i, range (F.solidTorusEmbedding i)) :=
    isCompact_iUnion fun i ↦ isCompact_range (F.isClosedEmbedding_solidTorusEmbedding i).continuous
  exact isCompact_univ_iff.1 (F.range_union_iUnion_range ▸ hExt.union hSol)

end GluingAndDescent

/-! ### Slope Casting and Multi-Component Solid-Torus Homeomorphism Gluing -/

section SlopeCastingAndGluingHomeomorph

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s s' s'' : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- Transport a `LinkDehnFilling` along an equality `s = s'` of slope families. -/
def linkDehnFillingCastSlope (hs : s = s') (F : LinkDehnFilling h s Y) :
    LinkDehnFilling h s' Y where
  exteriorEmbedding := F.exteriorEmbedding
  isClosedEmbedding_exteriorEmbedding := F.isClosedEmbedding_exteriorEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing := F.gluing
  exteriorEmbedding_exteriorBoundaryInclusion := F.exteriorEmbedding_exteriorBoundaryInclusion
  range_union_iUnion_range := F.range_union_iUnion_range
  range_inter_range_subset := F.range_inter_range_subset
  pairwiseDisjoint_range := F.pairwiseDisjoint_range
  fillingSlope_gluing i := hs ▸ F.fillingSlope_gluing i

/-- Casting the slope family leaves the exterior embedding unchanged. -/
@[simp]
theorem linkDehnFillingCastSlope_exteriorEmbedding (hs : s = s') (F : LinkDehnFilling h s Y) :
    (linkDehnFillingCastSlope hs F).exteriorEmbedding = F.exteriorEmbedding := (rfl)

/-- Casting the slope family leaves the filling solid-torus embeddings unchanged. -/
@[simp]
theorem linkDehnFillingCastSlope_solidTorusEmbedding (hs : s = s') (F : LinkDehnFilling h s Y) :
    (linkDehnFillingCastSlope hs F).solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- Casting the slope family leaves the boundary gluings unchanged. -/
@[simp]
theorem linkDehnFillingCastSlope_gluing (hs : s = s') (F : LinkDehnFilling h s Y) :
    (linkDehnFillingCastSlope hs F).gluing = F.gluing := (rfl)

/-- Casting along `rfl` is the identity on link Dehn fillings. -/
@[simp]
theorem linkDehnFillingCastSlope_rfl (F : LinkDehnFilling h s Y) :
    linkDehnFillingCastSlope rfl F = F := LinkDehnFilling.ext rfl rfl

/-- Sequential slope casts compose via transitivity of equality. -/
@[simp]
theorem linkDehnFillingCastSlope_trans (h₁ : s = s') (h₂ : s' = s'')
    (F : LinkDehnFilling h s Y) :
    linkDehnFillingCastSlope h₂ (linkDehnFillingCastSlope h₁ F) =
      linkDehnFillingCastSlope (h₁.trans h₂) F := LinkDehnFilling.ext rfl rfl

private theorem compatible_of_solidTorus_intertwine
    (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
    (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) :
    ∀ i q, (⟨F'.exteriorEmbedding, F'.isClosedEmbedding_exteriorEmbedding.continuous⟩ :
        C(linkExterior Φ, Y')) (h.exteriorBoundaryInclusion i (F.gluing i q)) =
      (⟨F'.solidTorusEmbedding i ∘ ψ i,
        (F'.isClosedEmbedding_solidTorusEmbedding i).continuous.comp (ψ i).continuous⟩ :
        C(SolidTorus, Y')) (SolidTorus.boundaryInclusion q) := by
  intro i q
  dsimp only [ContinuousMap.coe_mk, Function.comp_apply]
  rw [hψ i q, ← F'.exteriorEmbedding_exteriorBoundaryInclusion, Homeomorph.apply_symm_apply]

/-- Inverting each solid-torus homeomorphism reverses the boundary-gluing intertwining condition. -/
theorem solidTorus_intertwine_symm (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
    (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) :
    ∀ i q, (ψ i).symm (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F.gluing i).symm (F'.gluing i q)) := by
  intro i q
  apply (ψ i).injective
  rw [Homeomorph.apply_symm_apply, hψ, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

section HomeomorphOfSolidTorus

variable [Finite ι] (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
  (ψ : ι → SolidTorus ≃ₜ SolidTorus)
  (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
    SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q)))

/-- **Multi-component solid-torus homeomorphism gluing**: solid-torus self-homeomorphisms
intertwining the boundary gluings of two finite-component link Dehn fillings induce a homeomorphism
`Y ≃ₜ Y'` fixing the link exterior. -/
def linkDehnFillingHomeomorphOfSolidTorus : Y ≃ₜ Y' :=
  let fwd : C(Y, Y') :=
    F.desc ⟨F'.exteriorEmbedding, F'.isClosedEmbedding_exteriorEmbedding.continuous⟩
      (fun i ↦ ⟨F'.solidTorusEmbedding i ∘ ψ i,
        (F'.isClosedEmbedding_solidTorusEmbedding i).continuous.comp (ψ i).continuous⟩)
      (compatible_of_solidTorus_intertwine F F' ψ hψ)
  let bwd : C(Y', Y) :=
    F'.desc ⟨F.exteriorEmbedding, F.isClosedEmbedding_exteriorEmbedding.continuous⟩
      (fun i ↦ ⟨F.solidTorusEmbedding i ∘ (ψ i).symm,
        (F.isClosedEmbedding_solidTorusEmbedding i).continuous.comp (ψ i).symm.continuous⟩)
      (compatible_of_solidTorus_intertwine F' F (fun i ↦ (ψ i).symm)
        (solidTorus_intertwine_symm F F' ψ hψ))
  { toFun := fwd
    invFun := bwd
    left_inv := ContinuousMap.congr_fun <|
      F.hom_ext (φ := bwd.comp fwd) (ψ := ContinuousMap.id Y)
        (fun x ↦ by simp [fwd, bwd]) (fun i p ↦ by simp [fwd, bwd])
    right_inv := ContinuousMap.congr_fun <|
      F'.hom_ext (φ := fwd.comp bwd) (ψ := ContinuousMap.id Y')
        (fun x ↦ by simp [fwd, bwd]) (fun i p ↦ by simp [fwd, bwd])
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- `linkDehnFillingHomeomorphOfSolidTorus` acts as the identity on the link exterior. -/
@[simp]
theorem linkDehnFillingHomeomorphOfSolidTorus_exteriorEmbedding (x : linkExterior Φ) :
    linkDehnFillingHomeomorphOfSolidTorus F F' ψ hψ (F.exteriorEmbedding x) =
      F'.exteriorEmbedding x := F.desc_exteriorEmbedding _ _ _ x

/-- `linkDehnFillingHomeomorphOfSolidTorus` acts as `ψ i` on the `i`-th filling solid torus. -/
@[simp]
theorem linkDehnFillingHomeomorphOfSolidTorus_solidTorusEmbedding (i : ι) (p : SolidTorus) :
    linkDehnFillingHomeomorphOfSolidTorus F F' ψ hψ (F.solidTorusEmbedding i p) =
      F'.solidTorusEmbedding i (ψ i p) := F.desc_solidTorusEmbedding _ _ _ i p

/-- The inverse of `linkDehnFillingHomeomorphOfSolidTorus` swaps the fillings and inverts `ψ`. -/
@[simp]
theorem linkDehnFillingHomeomorphOfSolidTorus_symm :
    (linkDehnFillingHomeomorphOfSolidTorus F F' ψ hψ).symm =
      linkDehnFillingHomeomorphOfSolidTorus F' F (fun i ↦ (ψ i).symm)
        (solidTorus_intertwine_symm F F' ψ hψ) := Homeomorph.ext fun _ ↦ rfl

end HomeomorphOfSolidTorus

section HomeomorphOfTwist

variable [Finite ι] (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y') (k : ι → ℤ)
  (hk : ∀ i q, F'.gluing i (q.1 * q.2 ^ k i, q.2) = F.gluing i q)

/-- **Kirby meridian-twist gluing invariance**: boundary gluings differing componentwise by the
boundary restriction of `SolidTorus.twist (k i)` yield homeomorphic filled spaces. -/
def linkDehnFillingHomeomorphOfTwist : Y ≃ₜ Y' :=
  linkDehnFillingHomeomorphOfSolidTorus F F' (fun i ↦ SolidTorus.twist (k i)) fun i q ↦ by
    rw [SolidTorus.twist_boundaryInclusion, ← hk i q, Homeomorph.symm_apply_apply]

/-- `linkDehnFillingHomeomorphOfTwist` acts as the identity on the link exterior. -/
@[simp]
theorem linkDehnFillingHomeomorphOfTwist_exteriorEmbedding (x : linkExterior Φ) :
    linkDehnFillingHomeomorphOfTwist F F' k hk (F.exteriorEmbedding x) =
      F'.exteriorEmbedding x :=
  linkDehnFillingHomeomorphOfSolidTorus_exteriorEmbedding F F' _ _ x

/-- `linkDehnFillingHomeomorphOfTwist` acts as `SolidTorus.twist (k i)` on the `i`-th solid
torus. -/
@[simp]
theorem linkDehnFillingHomeomorphOfTwist_solidTorusEmbedding (i : ι) (p : SolidTorus) :
    linkDehnFillingHomeomorphOfTwist F F' k hk (F.solidTorusEmbedding i p) =
      F'.solidTorusEmbedding i (SolidTorus.twist (k i) p) :=
  linkDehnFillingHomeomorphOfSolidTorus_solidTorusEmbedding F F' _ _ i p

end HomeomorphOfTwist

end SlopeCastingAndGluingHomeomorph

/-! ### Kirby Integer-Framing Slope Shifts and Framed Boundary-Torus Action -/

section KirbySlopeShifts

/-- Integer translation action on extended rational slopes `OnePoint ℚ`, sending `q ↦ q + n` and
fixing the meridional slope `∞`. -/
def kirbySlopeShift (n : ℤ) (r : OnePoint ℚ) : OnePoint ℚ := r.map (· + (n : ℚ))

/-- Definitional unfolding of `kirbySlopeShift`. -/
theorem kirbySlopeShift_def (n : ℤ) (r : OnePoint ℚ) :
    kirbySlopeShift n r = r.map (· + (n : ℚ)) := (rfl)

/-- `kirbySlopeShift` fixes `∞`. -/
@[simp]
theorem kirbySlopeShift_infty (n : ℤ) : kirbySlopeShift n ∞ = ∞ := (rfl)

/-- `kirbySlopeShift n` translates a finite rational slope `q` to `q + n`. -/
@[simp]
theorem kirbySlopeShift_coe (n : ℤ) (q : ℚ) :
    kirbySlopeShift n (q : OnePoint ℚ) = ((q + n : ℚ) : OnePoint ℚ) := (rfl)

/-- Shifting by `0` is the identity on extended rational slopes. -/
@[simp]
theorem kirbySlopeShift_zero (r : OnePoint ℚ) : kirbySlopeShift 0 r = r := by
  cases r with
  | infty => exact kirbySlopeShift_infty 0
  | coe q => simp [kirbySlopeShift_coe]

/-- Successive Kirby integer slope shifts compose additively. -/
theorem kirbySlopeShift_add (m n : ℤ) (r : OnePoint ℚ) :
    kirbySlopeShift m (kirbySlopeShift n r) = kirbySlopeShift (m + n) r := by
  cases r with
  | infty => simp
  | coe q => simp only [kirbySlopeShift_coe, Int.cast_add]; congr 1; ring

/-- Shifting by `-n` cancels a shift by `n`. -/
@[simp]
theorem kirbySlopeShift_neg_cancel (n : ℤ) (r : OnePoint ℚ) :
    kirbySlopeShift (-n) (kirbySlopeShift n r) = r := by
  rw [kirbySlopeShift_add, neg_add_cancel, kirbySlopeShift_zero]

/-- Shifting by `n` cancels a shift by `-n`. -/
@[simp]
theorem kirbySlopeShift_cancel_neg (n : ℤ) (r : OnePoint ℚ) :
    kirbySlopeShift n (kirbySlopeShift (-n) r) = r := by
  rw [kirbySlopeShift_add, add_neg_cancel, kirbySlopeShift_zero]

/-- A shifted slope is `∞` if and only if the original slope is `∞`. -/
@[simp]
theorem kirbySlopeShift_eq_infty_iff (n : ℤ) (r : OnePoint ℚ) :
    kirbySlopeShift n r = ∞ ↔ r = ∞ := by
  cases r <;> simp

/-- Every integer slope shift is injective on `OnePoint ℚ`. -/
theorem kirbySlopeShift_injective (n : ℤ) : Injective (kirbySlopeShift n) :=
  Function.LeftInverse.injective (kirbySlopeShift_neg_cancel n)

/-- The bijection `OnePoint ℚ ≃ OnePoint ℚ` given by integer Kirby slope translation. -/
def kirbySlopeShiftEquiv (n : ℤ) : OnePoint ℚ ≃ OnePoint ℚ where
  toFun := kirbySlopeShift n
  invFun := kirbySlopeShift (-n)
  left_inv := kirbySlopeShift_neg_cancel n
  right_inv := kirbySlopeShift_cancel_neg n

/-- Evaluating `kirbySlopeShiftEquiv n` gives `kirbySlopeShift n`. -/
@[simp]
theorem kirbySlopeShiftEquiv_apply (n : ℤ) (r : OnePoint ℚ) :
    kirbySlopeShiftEquiv n r = kirbySlopeShift n r := (rfl)

/-- The inverse of `kirbySlopeShiftEquiv n` is `kirbySlopeShiftEquiv (-n)`. -/
@[simp]
theorem kirbySlopeShiftEquiv_symm (n : ℤ) :
    (kirbySlopeShiftEquiv n).symm = kirbySlopeShiftEquiv (-n) := Equiv.ext fun _ ↦ rfl

/-- Shifting the longitude of a framed boundary torus twice composes additively. -/
theorem framedBoundaryTorus_shiftLongitude_add (T : FramedBoundaryTorus) (m n : ℤ) :
    (T.shiftLongitude m).shiftLongitude n = T.shiftLongitude (m + n) := by
  have hbasis : (T.shiftLongitude m).shiftLongitudeBasis n = T.shiftLongitudeBasis (m + n) := by
    refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
    fin_cases i
    · change (T.shiftLongitude m).shiftLongitudeBasis n 0 = T.shiftLongitudeBasis (m + n) 0
      rw [FramedBoundaryTorus.shiftLongitudeBasis_zero]
      exact (FramedBoundaryTorus.shiftLongitudeBasis_zero T m).trans
        (FramedBoundaryTorus.shiftLongitudeBasis_zero T (m + n)).symm
    · change (T.shiftLongitude m).shiftLongitudeBasis n 1 = T.shiftLongitudeBasis (m + n) 1
      rw [FramedBoundaryTorus.shiftLongitudeBasis_one, FramedBoundaryTorus.shiftLongitudeBasis_one,
        show (T.shiftLongitude m).basis 0 = T.basis 0 from
          FramedBoundaryTorus.shiftLongitudeBasis_zero T m,
        FramedBoundaryTorus.shiftLongitudeBasis_one, add_zsmul]
      abel
  cases T with
  | mk torus basis => exact congrArg (FramedBoundaryTorus.mk torus) hbasis

/-- Shifting the longitude of a framed boundary torus preserves its meridian slope. -/
@[simp]
theorem framedBoundaryTorus_shiftLongitude_meridian (T : FramedBoundaryTorus) (n : ℤ) :
    (T.shiftLongitude n).meridian = T.meridian := by
  apply (T.shiftLongitude n).slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    FramedBoundaryTorus.value_meridian, FramedBoundaryTorus.value_shiftLongitude,
    FramedBoundaryTorus.value_meridian, OnePoint.map_infty]

/-- Shifting the longitude by `n` acts on slope values by `kirbySlopeShift (-n)`. -/
theorem framedBoundaryTorus_value_shiftLongitude_eq_kirbySlopeShift
    (T : FramedBoundaryTorus) (n : ℤ) (s : Slope T.H) :
    (T.shiftLongitude n).value s = kirbySlopeShift (-n) (T.value s) := by
  rw [FramedBoundaryTorus.value_shiftLongitude, kirbySlopeShift_def]
  cases T.value s with
  | infty => rfl
  | coe q => rw [OnePoint.map_some, OnePoint.map_some]; congr 1; push_cast; ring

/-- Translating a slope parameter by `n` in the base framing gives the same geometric slope as
reading the parameter in the `n`-shifted framing. -/
theorem framedBoundaryTorus_slopeEquiv_symm_shiftLongitude
    (T : FramedBoundaryTorus) (n : ℤ) (r : OnePoint ℚ) :
    (T.shiftLongitude n).slopeEquiv.symm r = T.slopeEquiv.symm (kirbySlopeShift n r) := by
  apply (T.shiftLongitude n).slopeEquiv.injective
  rw [Equiv.apply_symm_apply, FramedBoundaryTorus.slopeEquiv_apply,
    framedBoundaryTorus_value_shiftLongitude_eq_kirbySlopeShift,
    ← FramedBoundaryTorus.slopeEquiv_apply, Equiv.apply_symm_apply, kirbySlopeShift_neg_cancel]

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

/-- **Kirby framing-change and meridian-invariance law for link surgery slopes**: in the `k`-shifted
framing of the `i`-th solid-torus neighborhood, the `i`-th surgery slope has value shifted by
`-(framingNumber + k)`, equals the meridian iff `r i = ∞`, and has infinite value iff `r i = ∞`. -/
theorem surgerySlope_meridian_framingChange
    (h : IsSolidTorusLinkNeighborhood f Φ) (r : ι → OnePoint ℚ) (i : ι) (k : ℤ) :
    ((h.neighborhood i).framedBoundaryTorus.shiftLongitude k).value
        (h.surgerySlope h₁ h₂ r i) =
      kirbySlopeShift (-((h.neighborhood i).framingNumber h₁ h₂ + k)) (r i) ∧
    (h.surgerySlope h₁ h₂ r i = (h.neighborhood i).framedBoundaryTorus.meridian ↔ r i = ∞) ∧
    (((h.neighborhood i).framedBoundaryTorus.shiftLongitude k).value
        (h.surgerySlope h₁ h₂ r i) = ∞ ↔ r i = ∞) := by
  have hval : ((h.neighborhood i).framedBoundaryTorus.shiftLongitude k).value
        (h.surgerySlope h₁ h₂ r i) =
      kirbySlopeShift (-((h.neighborhood i).framingNumber h₁ h₂ + k)) (r i) := by
    rw [framedBoundaryTorus_value_shiftLongitude_eq_kirbySlopeShift,
      h.value_surgerySlope_framedBoundaryTorus h₁ h₂ r i]
    have hmap : (r i).map (· - ((h.neighborhood i).framingNumber h₁ h₂ : ℚ)) =
        kirbySlopeShift (-((h.neighborhood i).framingNumber h₁ h₂)) (r i) := by
      rw [kirbySlopeShift_def]
      cases r i with
      | infty => rfl
      | coe q => rw [OnePoint.map_some, OnePoint.map_some]; congr 1; push_cast; ring
    rw [hmap, kirbySlopeShift_add]; congr 1; ring
  refine ⟨hval, h.surgerySlope_eq_meridian_iff h₁ h₂ r i, ?_⟩
  rw [hval, kirbySlopeShift_eq_infty_iff]

/-- The rational link surgery slope assignment is injective on slope coefficient families. -/
theorem surgerySlope_injective (h : IsSolidTorusLinkNeighborhood f Φ) :
    Injective (h.surgerySlope h₁ h₂) := by
  intro r r' hrr'
  funext i
  have hval := congrArg ((h.neighborhood i).preferredFramedBoundaryTorus h₁ h₂).value
    (congrFun hrr' i)
  simpa only [IsSolidTorusLinkNeighborhood.value_surgerySlope] using hval

/-- Two coefficient families determine the same link surgery slopes iff they are equal. -/
theorem surgerySlope_eq_surgerySlope_iff
    (h : IsSolidTorusLinkNeighborhood f Φ) (r r' : ι → OnePoint ℚ) :
    h.surgerySlope h₁ h₂ r = h.surgerySlope h₁ h₂ r' ↔ r = r' :=
  (surgerySlope_injective h₁ h₂ h).eq_iff

end KirbySlopeShifts

/-! ### Geometric Solid-Torus Twisting and Seifert Framing Invariance -/

section SolidTorusTwistingExterior

variable {ι : Type*} {X : Type*} {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

private theorem image_twist_openInterior (k : ℤ) :
    SolidTorus.twist k '' { p : SolidTorus | ‖(p.1 : ℂ)‖ < 1 } =
      { p : SolidTorus | ‖(p.1 : ℂ)‖ < 1 } := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [mem_ofPred_eq, SolidTorus.coe_twist_apply_fst, norm_mul, Circle.norm_coe,
      mul_one] using hq
  · intro hp
    refine ⟨SolidTorus.twist (-k) p, ?_, ?_⟩
    · simpa only [mem_ofPred_eq, SolidTorus.coe_twist_apply_fst, norm_mul, Circle.norm_coe,
        mul_one] using hp
    · rw [← SolidTorus.twist_symm, Homeomorph.apply_symm_apply]

private theorem image_comp_twist_openInterior (Ψ : SolidTorus → X) (k : ℤ) :
    (Ψ ∘ SolidTorus.twist k) '' { p : SolidTorus | ‖(p.1 : ℂ)‖ < 1 } =
      Ψ '' { p : SolidTorus | ‖(p.1 : ℂ)‖ < 1 } := by
  rw [image_comp, image_twist_openInterior]

private theorem twist_boundary_transvection_neg (Ψ : SolidTorus → X) (n : ℤ)
    (q : Circle × Circle) :
    (Ψ ∘ SolidTorus.twist n)
        (SolidTorus.boundaryInclusion
          ((Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (-n)).torusHomeomorph
            q)) =
      Ψ (SolidTorus.boundaryInclusion q) := by
  simp only [Function.comp_apply, SolidTorus.twist_boundaryInclusion,
    Matrix.GeneralLinearGroup.torusHomeomorph_apply, Matrix.GeneralLinearGroup.transvection,
    Matrix.transvection]
  congr 2; ext
  · simp [zpow_neg, mul_assoc]
  · simp

/-- Twisting a solid-torus neighborhood of a knot by `k` preserves the knot exterior. -/
@[simp]
theorem knotExterior_compTwist (Ψ : SolidTorus → X) (k : ℤ) :
    knotExterior (Φ := Ψ ∘ SolidTorus.twist k) = knotExterior (Φ := Ψ) := by
  ext x; simp only [mem_knotExterior, image_comp_twist_openInterior]

/-- Simultaneously twisting the solid-torus neighborhoods preserves the link exterior. -/
@[simp]
theorem linkExterior_compTwist (Φ : ι → SolidTorus → X) (k : ι → ℤ) :
    linkExterior (fun i ↦ Φ i ∘ SolidTorus.twist (k i)) = linkExterior Φ := by
  simp only [linkExterior_def, knotExterior_compTwist]

variable [TopologicalSpace X]

/-- Twisting a solid-torus neighborhood of a knot by `k` full meridian twists yields another
solid-torus neighborhood of the same knot. -/
theorem isSolidTorusNeighborhood_compTwist {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    IsSolidTorusNeighborhood g (Ψ ∘ SolidTorus.twist k) where
  isEmbedding := h.isEmbedding.comp (SolidTorus.twist k).isEmbedding
  apply_zero z := by
    have hzero : SolidTorus.twist k (0, z) = (0, z) := by
      apply Prod.ext
      · apply Subtype.ext; simp [SolidTorus.coe_twist_apply_fst]
      · exact SolidTorus.twist_apply_snd k (0, z)
    rw [Function.comp_apply, hzero, h.apply_zero]
  isOpen_image := by rw [image_comp_twist_openInterior]; exact h.isOpen_image

/-- Simultaneously twisting each component of a solid-torus link neighborhood by `k i` full
meridian twists yields a solid-torus link neighborhood of the same link. -/
theorem linkNeighborhood_compTwist (h : IsSolidTorusLinkNeighborhood f Φ) (k : ι → ℤ) :
    IsSolidTorusLinkNeighborhood f (fun i ↦ Φ i ∘ SolidTorus.twist (k i)) where
  neighborhood i := isSolidTorusNeighborhood_compTwist (h.neighborhood i) (k i)
  pairwiseDisjoint_range i j hij := by
    simp only [Function.onFun, range_comp, (SolidTorus.twist _).surjective.range_eq, image_univ]
    exact h.pairwiseDisjoint_range hij

end SolidTorusTwistingExterior

section SolidTorusTwisting

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

private def twistFrontierCongr (Ψ : SolidTorus → X) (k : ℤ) :
    frontier ((Ψ ∘ SolidTorus.twist k) '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ ≃ₜ
      frontier (Ψ '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ :=
  Homeomorph.setCongr (congrArg (fun s ↦ frontier sᶜ) (image_comp_twist_openInterior Ψ k))

/-- Canonical `ℤ`-linear isomorphism on boundary first homology induced by the identity between
the equal exterior frontiers of `Ψ ∘ SolidTorus.twist k` and `Ψ`. -/
def twistBoundaryHomologyCongr {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    (isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.H ≃ₗ[ℤ]
      h.framedBoundaryTorus.H :=
  (HomologicalComplex.homologyMapIso ((singularChains ℤ).mapIso
    (TopCat.isoOfHomeo (twistFrontierCongr Ψ k))) 1).toLinearEquiv

/-- Canonical slope equivalence on boundary tori induced by `twistBoundaryHomologyCongr`. -/
def twistBoundarySlopeCongr {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    Slope (isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.H ≃
      Slope h.framedBoundaryTorus.H :=
  Slope.congr (twistBoundaryHomologyCongr h k)

/-- Definitional unfolding of `twistBoundarySlopeCongr`. -/
theorem twistBoundarySlopeCongr_def {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    twistBoundarySlopeCongr h k = Slope.congr (twistBoundaryHomologyCongr h k) := (rfl)

/-- Evaluating `twistBoundarySlopeCongr` on `Slope.mk` applies `twistBoundaryHomologyCongr`. -/
@[simp]
theorem twistBoundarySlopeCongr_mk {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ)
    (v : (isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.H) (hv : IsPrimitive v) :
    twistBoundarySlopeCongr h k (Slope.mk v hv) =
      Slope.mk (twistBoundaryHomologyCongr h k v)
        ((twistBoundaryHomologyCongr h k).isPrimitive_iff.mpr hv) := Slope.congr_mk _ v hv

private def twistFrontierMap (Ψ : SolidTorus → X) (k : ℤ) :
    C(frontier ((Ψ ∘ SolidTorus.twist k) '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ,
      frontier (Ψ '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ) :=
  ⟨twistFrontierCongr Ψ k, (twistFrontierCongr Ψ k).continuous⟩

private theorem twistBoundaryHomologyCongr_apply {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ)
    (x : (isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.H) :
    twistBoundaryHomologyCongr h k x =
      ContinuousMap.singularHomologyMap ℤ 1 (twistFrontierMap Ψ k) x := rfl

private theorem singularHomologyMap_torusHomeomorph_torusClass (A : GL (Fin 2) ℤ) (p q : ℤ) :
    ContinuousMap.singularHomologyMap ℤ 1
        (A.torusHomeomorph : C(Circle × Circle, Circle × Circle)) (torusClass p q) =
      torusClass (A 0 0 * p + A 0 1 * q) (A 1 0 * p + A 1 1 * q) := by
  rw [ContinuousMap.singularHomologyMap_torusClass, torusClass_def]
  exact congrArg _ (HurewiczOne.loopClass_eq_of_apply_eq _ _ (A.torusHomeomorph_torusCurve p q))

private theorem twistFrontierCongr_comp_exteriorFrontierHomeomorph
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    (twistFrontierMap Ψ k).comp
      ((isSolidTorusNeighborhood_compTwist h k).exteriorFrontierHomeomorph :
        C(Circle × Circle, frontier ((Ψ ∘ SolidTorus.twist k) '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ)) =
      (h.exteriorFrontierHomeomorph :
        C(Circle × Circle, frontier (Ψ '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ)).comp
        ((Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) k).torusHomeomorph :
          C(Circle × Circle, Circle × Circle)) := by
  refine ContinuousMap.ext fun q ↦ Subtype.ext ?_
  have hL := (isSolidTorusNeighborhood_compTwist h k).coe_exteriorFrontierHomeomorph_apply q
  have hR := h.coe_exteriorFrontierHomeomorph_apply
    ((Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) k).torusHomeomorph q)
  refine hL.trans (Eq.trans ?_ hR.symm)
  simp only [Function.comp_apply, SolidTorus.twist_boundaryInclusion,
    Matrix.GeneralLinearGroup.torusHomeomorph_apply, Matrix.GeneralLinearGroup.transvection,
    Matrix.transvection]
  congr 2; ext <;> simp

private theorem twistBoundaryHomologyCongr_torusCurveClass
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k p q : ℤ) :
    twistBoundaryHomologyCongr h k
        (FramedBoundaryTorus.torusCurveClass
          (isSolidTorusNeighborhood_compTwist h k).exteriorFrontierHomeomorph p q) =
      FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph (p + k * q) q := by
  rw [twistBoundaryHomologyCongr_apply, FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    ← ContinuousMap.singularHomologyMap_comp,
    twistFrontierCongr_comp_exteriorFrontierHomeomorph h k,
    ContinuousMap.singularHomologyMap_comp, singularHomologyMap_torusHomeomorph_torusClass]
  simp [Matrix.GeneralLinearGroup.transvection, Matrix.transvection]
  rfl

/-- `twistBoundaryHomologyCongr` preserves the meridian basis class `basis 0`. -/
@[simp]
theorem twistBoundaryHomologyCongr_basis_zero {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    twistBoundaryHomologyCongr h k
        ((isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.basis 0) =
      h.framedBoundaryTorus.basis 0 := by
  rw [FramedBoundaryTorus.ofHomeomorph_basis_zero, FramedBoundaryTorus.ofHomeomorph_basis_zero,
    twistBoundaryHomologyCongr_torusCurveClass, mul_zero, add_zero]

/-- `twistBoundaryHomologyCongr` sends the twisted longitude `basis 1` to
`basis 1 + k • basis 0`. -/
@[simp]
theorem twistBoundaryHomologyCongr_basis_one {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    twistBoundaryHomologyCongr h k
        ((isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.basis 1) =
      h.framedBoundaryTorus.basis 1 + k • h.framedBoundaryTorus.basis 0 := by
  rw [FramedBoundaryTorus.ofHomeomorph_basis_one, FramedBoundaryTorus.ofHomeomorph_basis_one,
    FramedBoundaryTorus.ofHomeomorph_basis_zero, twistBoundaryHomologyCongr_torusCurveClass,
    zero_add, mul_one, FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap, torusClass_eq k 1, map_add,
    map_zsmul, one_zsmul, add_comm]
  rfl

private theorem boundaryHomologyMap_twistBoundaryHomologyCongr
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ)
    (x : (isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.H) :
    h.boundaryHomologyMap (twistBoundaryHomologyCongr h k x) =
      (isSolidTorusNeighborhood_compTwist h k).boundaryHomologyMap x := by
  let x' : ((singularChains ℤ).obj
      (TopCat.of ↥(frontier ((Ψ ∘ SolidTorus.twist k) '' { p | ‖(p.1 : ℂ)‖ < 1 })ᶜ))).homology 1 :=
    x
  rw [IsSolidTorusNeighborhood.boundaryHomologyMap_def,
    IsSolidTorusNeighborhood.boundaryHomologyMap_def]
  have hcomp : (ContinuousMap.inclusion h.frontier_subset_compl_range).comp
      (twistFrontierMap Ψ k) =
      ContinuousMap.inclusion
        (isSolidTorusNeighborhood_compTwist h k).frontier_subset_compl_range :=
    ContinuousMap.ext fun _ ↦ rfl
  exact (ContinuousMap.singularHomologyMap_comp (k := ℤ) (n := 1)
    (ContinuousMap.inclusion h.frontier_subset_compl_range) (twistFrontierMap Ψ k) x').symm.trans
    (congrArg (fun f ↦ ContinuousMap.singularHomologyMap ℤ 1 f x') hcomp)

variable (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

/-- Twisting a solid-torus neighborhood of a knot by `k` adds `k` to its Seifert framing number. -/
theorem framingNumber_comp_twist {g : Circle → X} {Ψ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    (isSolidTorusNeighborhood_compTwist h k).framingNumber h₁ h₂ = h.framingNumber h₁ h₂ + k := by
  rw [IsSolidTorusNeighborhood.framingNumber_eq_iff,
    ← boundaryHomologyMap_twistBoundaryHomologyCongr h k,
    ← boundaryHomologyMap_twistBoundaryHomologyCongr h k,
    twistBoundaryHomologyCongr_basis_one, twistBoundaryHomologyCongr_basis_zero,
    map_add, map_zsmul, h.boundaryHomologyMap_framedBoundaryTorus_basis_one h₁ h₂, add_zsmul]

private theorem twistBoundaryHomologyCongr_preferred_basis_zero
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    twistBoundaryHomologyCongr h k
        (((isSolidTorusNeighborhood_compTwist h k).preferredFramedBoundaryTorus h₁ h₂).basis 0) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 0 := by
  rw [IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_basis_zero,
    IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_basis_zero,
    twistBoundaryHomologyCongr_basis_zero]

private theorem twistBoundaryHomologyCongr_preferred_basis_one
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ) :
    twistBoundaryHomologyCongr h k
        (((isSolidTorusNeighborhood_compTwist h k).preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      (h.preferredFramedBoundaryTorus h₁ h₂).basis 1 := by
  rw [IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_basis_one,
    IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_basis_one,
    map_sub, map_zsmul, twistBoundaryHomologyCongr_basis_one,
    twistBoundaryHomologyCongr_basis_zero, framingNumber_comp_twist h₁ h₂ h k, add_zsmul]
  abel

private theorem preferred_coord_twistBoundaryHomologyCongr
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ)
    (x : (isSolidTorusNeighborhood_compTwist h k).framedBoundaryTorus.H) :
    (h.preferredFramedBoundaryTorus h₁ h₂).coord (twistBoundaryHomologyCongr h k x) =
      ((isSolidTorusNeighborhood_compTwist h k).preferredFramedBoundaryTorus h₁ h₂).coord x := by
  let T' := (isSolidTorusNeighborhood_compTwist h k).preferredFramedBoundaryTorus h₁ h₂
  conv_lhs => rw [← T'.coord.symm_apply_apply x, FramedBoundaryTorus.coord_symm_apply]
  rw [map_add, map_zsmul, map_zsmul, twistBoundaryHomologyCongr_preferred_basis_zero h₁ h₂ h k,
    twistBoundaryHomologyCongr_preferred_basis_one h₁ h₂ h k, map_add, map_zsmul, map_zsmul,
    FramedBoundaryTorus.coord_basis_zero, FramedBoundaryTorus.coord_basis_one]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add] <;> rfl

/-- **Geometric invariance of link surgery slopes under meridian twists**: twisting the solid-torus
neighborhoods by `k : ι → ℤ` preserves every rational surgery slope under `twistBoundarySlopeCongr`.
-/
theorem surgerySlope_compTwist_invariant
    (h : IsSolidTorusLinkNeighborhood f Φ) (k : ι → ℤ) (r : ι → OnePoint ℚ) (i : ι) :
    twistBoundarySlopeCongr (h.neighborhood i) (k i)
        ((linkNeighborhood_compTwist h k).surgerySlope h₁ h₂ r i) =
      h.surgerySlope h₁ h₂ r i := by
  symm
  rw [h.surgerySlope_eq_iff h₁ h₂ r i]
  have hval : ∀ s,
      ((h.neighborhood i).preferredFramedBoundaryTorus h₁ h₂).value
          (twistBoundarySlopeCongr (h.neighborhood i) (k i) s) =
        (((linkNeighborhood_compTwist h k).neighborhood i).preferredFramedBoundaryTorus h₁ h₂).value
          s := by
    intro s
    induction s using Slope.induction_on with
    | h v hv =>
      rw [twistBoundarySlopeCongr_mk, FramedBoundaryTorus.value_mk, FramedBoundaryTorus.value_mk,
        preferred_coord_twistBoundaryHomologyCongr h₁ h₂ (h.neighborhood i) (k i) v]
  rw [hval]
  exact (linkNeighborhood_compTwist h k).value_surgerySlope h₁ h₂ r i

private theorem twistBoundarySlopeCongr_fillingSlope
    {g : Circle → X} {Ψ : SolidTorus → X} (h : IsSolidTorusNeighborhood g Ψ) (k : ℤ)
    (γ : Circle × Circle ≃ₜ Circle × Circle) :
    twistBoundarySlopeCongr h k
        ((isSolidTorusNeighborhood_compTwist h k).fillingSlope
          (γ.trans
            (Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide)
              (-k)).torusHomeomorph))
      = h.fillingSlope γ := by
  rw [IsSolidTorusNeighborhood.fillingSlope_def, IsSolidTorusNeighborhood.fillingSlope_def,
    twistBoundarySlopeCongr_def]
  refine (Slope.congr_mk (twistBoundaryHomologyCongr h k) _ _).trans
    (Slope.mk_eq_mk _ _ (Or.inl ?_))
  refine (twistBoundaryHomologyCongr_apply h k _).trans ?_
  rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap]
  refine (ContinuousMap.singularHomologyMap_comp (k := ℤ) (n := 1)
    (twistFrontierMap Ψ k) _ (torusClass 1 0)).symm.trans ?_
  refine congrArg (fun f ↦ ContinuousMap.singularHomologyMap ℤ 1 f (torusClass 1 0))
    (ContinuousMap.ext fun q ↦ Subtype.ext ?_)
  have hL := (isSolidTorusNeighborhood_compTwist h k).coe_exteriorFrontierHomeomorph_apply
    ((Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (-k)).torusHomeomorph (γ q))
  have hR := h.coe_exteriorFrontierHomeomorph_apply (γ q)
  exact hL.trans ((twist_boundary_transvection_neg Ψ k (γ q)).trans hR.symm)

section TwistTransport

variable {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H} {Y : Type*} [TopologicalSpace Y]

/-- Transport a `LinkDehnFilling` across simultaneous meridian twists `k : ι → ℤ` of the
solid-torus neighborhoods. -/
def linkDehnFillingOfTwistNeighborhood (F : LinkDehnFilling h s Y) (k : ι → ℤ) :
    LinkDehnFilling (linkNeighborhood_compTwist h k)
      (fun i ↦ (twistBoundarySlopeCongr (h.neighborhood i) (k i)).symm (s i)) Y where
  exteriorEmbedding := F.exteriorEmbedding ∘ Homeomorph.setCongr (linkExterior_compTwist Φ k)
  isClosedEmbedding_exteriorEmbedding :=
    F.isClosedEmbedding_exteriorEmbedding.comp (Homeomorph.setCongr _).isClosedEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing i :=
    (F.gluing i).trans
      (Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (-k i)).torusHomeomorph
  exteriorEmbedding_exteriorBoundaryInclusion i q := by
    rw [Function.comp_apply, ← F.exteriorEmbedding_exteriorBoundaryInclusion i q]
    congr 1; ext1
    rw [Homeomorph.setCongr_apply, IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply,
      IsSolidTorusLinkNeighborhood.coe_exteriorBoundaryInclusion_apply, Homeomorph.trans_apply]
    exact twist_boundary_transvection_neg (Φ i) (k i) (F.gluing i q)
  range_union_iUnion_range := by
    rw [range_comp, Homeomorph.range_coe, image_univ]; exact F.range_union_iUnion_range
  range_inter_range_subset i := by
    rw [range_comp, Homeomorph.range_coe, image_univ]; exact F.range_inter_range_subset i
  pairwiseDisjoint_range := F.pairwiseDisjoint_range
  fillingSlope_gluing i := by
    apply (twistBoundarySlopeCongr (h.neighborhood i) (k i)).injective
    rw [Equiv.apply_symm_apply, twistBoundarySlopeCongr_fillingSlope, F.fillingSlope_gluing i]

/-- Pointwise action of the exterior embedding of `linkDehnFillingOfTwistNeighborhood`. -/
@[simp]
theorem linkDehnFillingOfTwistNeighborhood_exteriorEmbedding_apply
    (F : LinkDehnFilling h s Y) (k : ι → ℤ)
    (x : linkExterior (fun i ↦ Φ i ∘ SolidTorus.twist (k i))) :
    (linkDehnFillingOfTwistNeighborhood F k).exteriorEmbedding x =
      F.exteriorEmbedding ⟨x, linkExterior_compTwist Φ k ▸ x.2⟩ := (rfl)

/-- `linkDehnFillingOfTwistNeighborhood` leaves the filling solid-torus embeddings unchanged. -/
@[simp]
theorem linkDehnFillingOfTwistNeighborhood_solidTorusEmbedding
    (F : LinkDehnFilling h s Y) (k : ι → ℤ) :
    (linkDehnFillingOfTwistNeighborhood F k).solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- Any rational surgery link Dehn filling with coefficients `r` transports canonically to the
`k`-twisted solid-torus link neighborhood with the same surgery coefficients `r`. -/
def linkDehnFillingCompTwistSurgerySlope {r : ι → OnePoint ℚ}
    (F : LinkDehnFilling h (h.surgerySlope h₁ h₂ r) Y) (k : ι → ℤ) :
    LinkDehnFilling (linkNeighborhood_compTwist h k)
      ((linkNeighborhood_compTwist h k).surgerySlope h₁ h₂ r) Y :=
  linkDehnFillingCastSlope
    (funext fun i ↦ by
      rw [← surgerySlope_compTwist_invariant h₁ h₂ h k r i, Equiv.symm_apply_apply])
    (linkDehnFillingOfTwistNeighborhood F k)

end TwistTransport

end SolidTorusTwisting

/-! ### Trivial `∞`-Surgery Characterization -/

section TrivialSurgery

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

/-- Canonical trivial `∞`-surgery Dehn filling recovering the ambient space `X`. -/
def trivialSurgeryDehnFilling (h : IsSolidTorusLinkNeighborhood f Φ) :
    LinkDehnFilling h (h.surgerySlope h₁ h₂ fun _ ↦ ∞) X :=
  linkDehnFillingCastSlope
    (funext fun i ↦ ((h.surgerySlope_eq_meridian_iff h₁ h₂ _ i).2 rfl).symm)
    h.meridianDehnFilling

/-- The exterior embedding of `trivialSurgeryDehnFilling` is the subspace inclusion. -/
@[simp]
theorem trivialSurgeryDehnFilling_exteriorEmbedding (h : IsSolidTorusLinkNeighborhood f Φ) :
    (trivialSurgeryDehnFilling h₁ h₂ h).exteriorEmbedding = Subtype.val :=
  h.meridianDehnFilling_exteriorEmbedding

/-- The filling solid-torus embeddings of `trivialSurgeryDehnFilling` are `Φ`. -/
@[simp]
theorem trivialSurgeryDehnFilling_solidTorusEmbedding (h : IsSolidTorusLinkNeighborhood f Φ) :
    (trivialSurgeryDehnFilling h₁ h₂ h).solidTorusEmbedding = Φ :=
  h.meridianDehnFilling_solidTorusEmbedding

/-- Every boundary gluing of `trivialSurgeryDehnFilling` is the identity homeomorphism. -/
@[simp]
theorem trivialSurgeryDehnFilling_gluing (h : IsSolidTorusLinkNeighborhood f Φ) (i : ι) :
    (trivialSurgeryDehnFilling h₁ h₂ h).gluing i = Homeomorph.refl _ :=
  h.meridianDehnFilling_gluing i

/-- **Trivial `∞`-surgery characterization**: the rational surgery slope family `h.surgerySlope`
agrees with the all-meridian slope family if and only if every surgery coefficient is `∞`. -/
theorem surgerySlope_infty_trivialFilling_iff
    (h : IsSolidTorusLinkNeighborhood f Φ) (r : ι → OnePoint ℚ) :
    (∀ i, r i = ∞) ↔
      h.surgerySlope h₁ h₂ r = fun i ↦ (h.neighborhood i).framedBoundaryTorus.meridian := by
  simp only [funext_iff, h.surgerySlope_eq_meridian_iff h₁ h₂ r]

/-- Whenever every surgery coefficient is `∞`, the ambient space `X` realizes the rational link
surgery. -/
theorem nonempty_linkDehnFilling_of_forall_infty
    (h : IsSolidTorusLinkNeighborhood f Φ) {r : ι → OnePoint ℚ} (hr : ∀ i, r i = ∞) :
    Nonempty (LinkDehnFilling h (h.surgerySlope h₁ h₂ r) X) := by
  have hEq : (fun _ : ι ↦ (∞ : OnePoint ℚ)) = r := funext fun i ↦ (hr i).symm
  exact ⟨linkDehnFillingCastSlope (congrArg (h.surgerySlope h₁ h₂) hEq)
    (trivialSurgeryDehnFilling h₁ h₂ h)⟩

/-- Descending the restrictions of a continuous map `φ : C(X, Z)` along `trivialSurgeryDehnFilling`
recovers `φ` itself. -/
theorem trivialSurgeryDehnFilling_desc_eq [Finite ι] {Z : Type*} [TopologicalSpace Z]
    (h : IsSolidTorusLinkNeighborhood f Φ) (φ : C(X, Z)) :
    (trivialSurgeryDehnFilling h₁ h₂ h).desc
      (φ.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (fun i ↦ φ.comp ⟨Φ i, (h.neighborhood i).isClosedEmbedding.continuous⟩)
      (fun i q ↦ by simp) = φ :=
  ((trivialSurgeryDehnFilling h₁ h₂ h).desc_unique _
    (fun x ↦ by simp) (fun i p ↦ by simp)).symm

end TrivialSurgery

/-! ### Concrete Non-Degenerate Witnesses on `S³` -/

section ConcreteWitnesses

/-- **Concrete unknot witness in `S³`**: for every integer `k`, the standard unknot solid-torus
neighborhood in `S³` has framing number `0`, its `k`-twist has framing number `k`, shifting its
framing by `k` sends rational surgery slope `q` to `q - k` while fixing `∞` at the meridian,
`∞`-surgery recovers `S³`, and `0`-surgery recovers `S¹ × S²`. -/
theorem unknot_kirbyFramingShift_witness (k : ℤ) :
    ∃ (Φ : Unit → SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusLinkNeighborhood (fun _ : Unit ↦ ⇑unknot) Φ),
      let h₁ := isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ)
      let h₂ := isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ)
      (h.neighborhood ()).framingNumber h₁ h₂ = 0 ∧
      ((linkNeighborhood_compTwist h (fun _ ↦ k)).neighborhood ()).framingNumber h₁ h₂ = k ∧
      (∀ q : ℚ,
        ((h.neighborhood ()).framedBoundaryTorus.shiftLongitude k).value
          (h.surgerySlope h₁ h₂ (fun _ ↦ (q : OnePoint ℚ)) ()) =
          ((q - k : ℚ) : OnePoint ℚ)) ∧
      (h.surgerySlope h₁ h₂ (fun _ ↦ ∞) () =
        (h.neighborhood ()).framedBoundaryTorus.meridian) ∧
      Nonempty (LinkDehnFilling h (h.surgerySlope h₁ h₂ fun _ ↦ ∞)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      Nonempty (LinkDehnFilling h (h.surgerySlope h₁ h₂ fun _ ↦ ((0 : ℚ) : OnePoint ℚ))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  let h : IsSolidTorusLinkNeighborhood (fun _ : Unit ↦ ⇑unknot) (fun _ ↦ unknotSolidTorus) :=
    { neighborhood := fun _ ↦ isSolidTorusNeighborhood_unknotSolidTorus
      pairwiseDisjoint_range := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  let h₁ := isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
    (ModuleCat.of ℤ ℤ)
  let h₂ := isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
    (ModuleCat.of ℤ ℤ)
  have hfram0 : (h.neighborhood ()).framingNumber h₁ h₂ = 0 := framingNumber_unknotSolidTorus h₁ h₂
  have hframK :
      ((linkNeighborhood_compTwist h (fun _ ↦ k)).neighborhood ()).framingNumber h₁ h₂ = k := by
    change (isSolidTorusNeighborhood_compTwist isSolidTorusNeighborhood_unknotSolidTorus
      k).framingNumber h₁ h₂ = k
    rw [framingNumber_comp_twist h₁ h₂ isSolidTorusNeighborhood_unknotSolidTorus k,
      framingNumber_unknotSolidTorus h₁ h₂, zero_add]
  have hshift : ∀ q : ℚ,
      ((h.neighborhood ()).framedBoundaryTorus.shiftLongitude k).value
        (h.surgerySlope h₁ h₂ (fun _ ↦ (q : OnePoint ℚ)) ()) = ((q - k : ℚ) : OnePoint ℚ) := by
    intro q
    have hfc := (surgerySlope_meridian_framingChange h₁ h₂ h (fun _ ↦ (q : OnePoint ℚ)) () k).1
    rw [hfram0, zero_add, kirbySlopeShift_coe, Int.cast_neg] at hfc
    rw [hfc]; congr 1; ring
  have hmer : h.surgerySlope h₁ h₂ (fun _ ↦ ∞) () =
      (h.neighborhood ()).framedBoundaryTorus.meridian :=
    congrFun ((surgerySlope_infty_trivialFilling_iff h₁ h₂ h _).1 fun _ ↦ rfl) ()
  have hzeroSlope :
      (fun _ : Unit ↦ isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude) =
        h.surgerySlope h₁ h₂ (fun _ ↦ ((0 : ℚ) : OnePoint ℚ)) := by
    funext _; symm; rw [h.surgerySlope_eq_iff h₁ h₂]
    change (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude =
      ((0 : ℚ) : OnePoint ℚ)
    rw [FramedBoundaryTorus.value_shiftLongitude, FramedBoundaryTorus.value_longitude,
      framingNumber_unknotSolidTorus h₁ h₂]
    simp
  exact ⟨fun _ ↦ unknotSolidTorus, h, hfram0, hframK, hshift, hmer,
    ⟨trivialSurgeryDehnFilling h₁ h₂ h⟩,
    ⟨linkDehnFillingCastSlope hzeroSlope (unknotZeroDehnFilling.toLinkDehnFilling h)⟩⟩

private def hopfSwapEquiv : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := WithLp.toLp 2 ![x 2, x 3, x 0, x 1]
  invFun x := WithLp.toLp 2 ![x 2, x 3, x 0, x 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simp only [Fin.sum_univ_four]
    change ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2
    ring

private theorem hopfSwap_complexProd (z w : ℂ) :
    hopfSwapEquiv (complexProdToEuclideanFour (WithLp.toLp 2 (z, w))) =
      complexProdToEuclideanFour (WithLp.toLp 2 (w, z)) := by
  ext i; fin_cases i <;> simp [hopfSwapEquiv, complexProdToEuclideanFour_apply]

private theorem norm_snd_le_half_fst_of_halve (p : SolidTorus) :
    let v := complexProdToEuclideanFour.symm
      ((unknotSolidTorus (SolidTorus.halve p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
    4 * ‖v.snd‖ ^ 2 ≤ ‖v.fst‖ ^ 2 ∧ ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 = 1 := by
  set y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := unknotSolidTorus (SolidTorus.halve p)
  set v := complexProdToEuclideanFour.symm (y : EuclideanSpace ℝ (Fin 4))
  have hvEq : v = WithLp.toLp 2
      ((√(1 + ‖((SolidTorus.halve p).1 : ℂ)‖ ^ 2))⁻¹ • ((SolidTorus.halve p).2 : ℂ),
       (√(1 + ‖((SolidTorus.halve p).1 : ℂ)‖ ^ 2))⁻¹ • ((SolidTorus.halve p).1 : ℂ)) := by
    dsimp only [v, y]; rw [coe_unknotSolidTorus_apply, LinearIsometryEquiv.symm_apply_apply]
  have hnorm1 : ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 = 1 := by
    have hny : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have hnv : ‖v‖ = 1 := by dsimp only [v]; rw [LinearIsometryEquiv.norm_map, hny]
    have hsq : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [show ‖v‖ ^ 2 = 1 by rw [hnv]; norm_num]
  have hp1 : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
  have hhalve : ‖((SolidTorus.halve p).1 : ℂ)‖ ≤ 1 / 2 := by
    rw [SolidTorus.coe_halve_fst, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith
  have hfst : ‖v.fst‖ = |(√(1 + ‖((SolidTorus.halve p).1 : ℂ)‖ ^ 2))⁻¹| := by
    rw [hvEq]; simp [Circle.norm_coe]
  have hsnd : ‖v.snd‖ =
      |(√(1 + ‖((SolidTorus.halve p).1 : ℂ)‖ ^ 2))⁻¹| * ‖((SolidTorus.halve p).1 : ℂ)‖ := by
    rw [hvEq]; simp
  refine ⟨?_, hnorm1⟩
  rw [hfst, hsnd, mul_pow]
  have hsq_le : ‖((SolidTorus.halve p).1 : ℂ)‖ ^ 2 ≤ 1 / 4 := by
    nlinarith [norm_nonneg ((SolidTorus.halve p).1 : ℂ)]
  nlinarith [sq_nonneg |(√(1 + ‖((SolidTorus.halve p).1 : ℂ)‖ ^ 2))⁻¹|]

/-- **Concrete two-component Hopf-link witness in `S³`**: the two-component Hopf link admits a
solid-torus link neighborhood whose `∞`-surgery slopes are the two component meridians, whose
trivial `∞`-filling recovers `S³`, and whose descended continuous maps agree across both boundary
tori. -/
theorem hopfLink_trivialSurgery_gluing_witness.{u} :
    ∃ (L : SmoothLinkEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (Φ : Fin 2 → SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusLinkNeighborhood (fun i ↦ ⇑(L i)) Φ),
      let h₁ := isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ)
      let h₂ := isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ)
      (L 0 = unknot) ∧
      Disjoint (range (L 0)) (range (L 1)) ∧
      (h.surgerySlope h₁ h₂ (fun _ ↦ ∞) =
        fun i ↦ (h.neighborhood i).framedBoundaryTorus.meridian) ∧
      Nonempty (LinkDehnFilling h (h.surgerySlope h₁ h₂ fun _ ↦ ∞)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      (∀ (F : LinkDehnFilling h (h.surgerySlope h₁ h₂ fun _ ↦ ∞)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        {Z : Type u} [TopologicalSpace Z]
        (a : C(linkExterior Φ, Z)) (b : Fin 2 → C(SolidTorus, Z))
        (hab : CompatibleFillingMaps F a (fun i ↦ b i))
        (i : Fin 2) (q : Circle × Circle),
        F.desc a b hab (F.exteriorEmbedding (h.exteriorBoundaryInclusion i (F.gluing i q))) =
          F.desc a b hab (F.solidTorusEmbedding i (SolidTorus.boundaryInclusion q))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let c₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    SmoothCircleEmbedding.greatCircle (hopfSwapEquiv.toLinearIsometry.comp complexToEuclideanFour)
  have hc₁_eq : (hopfSwapEquiv.unitSphereIsometryEquiv :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∘
        ⇑unknot = ⇑c₁ := by
    funext z; apply Subtype.ext
    simp only [c₁, Function.comp_apply, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      unknot_eq_greatCircle, SmoothCircleEmbedding.coe_greatCircle_apply]
    rfl
  let Φ₀ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    unknotSolidTorus ∘ SolidTorus.halve
  let Φ₁ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    hopfSwapEquiv.unitSphereIsometryEquiv ∘ Φ₀
  have hdisjΦ : Disjoint (range Φ₀) (range Φ₁) := by
    rw [Set.disjoint_left]
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    set vp := complexProdToEuclideanFour.symm ((Φ₀ p : sphere _ 1) : EuclideanSpace ℝ (Fin 4))
    set vq := complexProdToEuclideanFour.symm ((Φ₀ q : sphere _ 1) : EuclideanSpace ℝ (Fin 4))
    have hp : 4 * ‖vp.snd‖ ^ 2 ≤ ‖vp.fst‖ ^ 2 ∧ ‖vp.fst‖ ^ 2 + ‖vp.snd‖ ^ 2 = 1 :=
      norm_snd_le_half_fst_of_halve p
    have hq' : 4 * ‖vq.snd‖ ^ 2 ≤ ‖vq.fst‖ ^ 2 ∧ ‖vq.fst‖ ^ 2 + ‖vq.snd‖ ^ 2 = 1 :=
      norm_snd_le_half_fst_of_halve q
    have hvswap : vp = WithLp.toLp 2 (vq.snd, vq.fst) := by
      have hcoord : (Φ₀ p : EuclideanSpace ℝ (Fin 4)) =
          hopfSwapEquiv (Φ₀ q : EuclideanSpace ℝ (Fin 4)) := by
        simpa [Φ₁] using congrArg Subtype.val hq.symm
      dsimp only [vp]
      rw [hcoord, ← LinearIsometryEquiv.apply_symm_apply complexProdToEuclideanFour
        (Φ₀ q : EuclideanSpace ℝ (Fin 4))]
      change complexProdToEuclideanFour.symm
        (hopfSwapEquiv (complexProdToEuclideanFour (WithLp.toLp 2 (vq.fst, vq.snd)))) = _
      rw [hopfSwap_complexProd, LinearIsometryEquiv.symm_apply_apply]
    have hfst : ‖vp.fst‖ = ‖vq.snd‖ := by rw [hvswap]; rfl
    have hsnd : ‖vp.snd‖ = ‖vq.fst‖ := by rw [hvswap]; rfl
    have hfstSq : ‖vp.fst‖ ^ 2 = ‖vq.snd‖ ^ 2 := by rw [hfst]
    have hsndSq : ‖vp.snd‖ ^ 2 = ‖vq.fst‖ ^ 2 := by rw [hsnd]
    linarith [hp.1, hp.2, hq'.1, hq'.2]
  have hnbhd0 : IsSolidTorusNeighborhood (⇑unknot) Φ₀ :=
    isSolidTorusNeighborhood_unknotSolidTorus.comp_halve
  have hnbhd1 : IsSolidTorusNeighborhood (⇑c₁) Φ₁ := by
    rw [← hc₁_eq]
    exact hnbhd0.comp hopfSwapEquiv.unitSphereIsometryEquiv.toHomeomorph.isOpenEmbedding
  have hdisjC : Disjoint (range (⇑unknot)) (range (⇑c₁)) :=
    hdisjΦ.mono (hnbhd0.range_subset_image.trans (image_subset_range _ _))
      (hnbhd1.range_subset_image.trans (image_subset_range _ _))
  let L : SmoothLinkEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    { component := ![unknot, c₁]
      pairwiseDisjoint_range := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hdisjC
        · exact hdisjC.symm
        · exact (hij rfl).elim }
  let Φ : Fin 2 → SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ![Φ₀, Φ₁]
  have hlink : IsSolidTorusLinkNeighborhood (fun i ↦ ⇑(L i)) Φ :=
    { neighborhood := fun i ↦ by
        fin_cases i
        · exact hnbhd0
        · exact hnbhd1
      pairwiseDisjoint_range := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hdisjΦ
        · exact hdisjΦ.symm
        · exact (hij rfl).elim }
  let h₁ := isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
    (ModuleCat.of ℤ ℤ)
  let h₂ := isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
    (ModuleCat.of ℤ ℤ)
  refine ⟨L, Φ, hlink, rfl, hdisjC, ?_, ?_, ?_⟩
  · exact (surgerySlope_infty_trivialFilling_iff h₁ h₂ hlink _).1 fun _ ↦ rfl
  · exact nonempty_linkDehnFilling_of_forall_infty h₁ h₂ hlink fun _ ↦ rfl
  · intro F Z _ a b hab i q
    exact linkDehnFilling_desc_boundaryAgree_simp F a b hab i q

end ConcreteWitnesses

end LowDimTopology.DehnFillingHyperidealInterop
