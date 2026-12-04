/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FiberBundle.AssociatedSection
public import PaperLib.Topology.FiberBundle.GroupCocycle.Mobius
public import PaperLib.Topology.FiberBundle.StructureGroup

import Mathlib.Topology.Instances.RatLemmas

/-!
# Reduction of Structure Group, Coset Orbit Spaces, and Section Criteria

Reducing the structure group of a topological principal `G`-bundle `Q → B` to a subgroup `H ≤ G`
corresponds geometrically to continuous global sections of the homogeneous left-coset bundle
`Q ×_G (G ⧸ H) ≃ₜ Q / H` whenever the quotient projection `G → G ⧸ H` admits continuous local
sections around `1` (including all open subgroups, discrete groups, and locally trivial subgroup
quotients). We establish the coset orbit homeomorphism, the forward reduction-to-section map, the
converse reduced-subbundle construction, and sharp non-triviality and subgroup-reduction witnesses
for Möbius `ℤˣ`- and `ℚˣ`-bundles over `AddCircle (1 : ℝ)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Bundle.PrincipalBundle.IsStructureGroupReduction`: predicate expressing that a fiber
  family `ρ : ∀ b, P b → Q b` is a continuous `H.subtype`-equivariant reduction of structure group.
* `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction`: bundled reduction of a principal
  `G`-bundle `Q → B` to a subgroup `H ≤ G`.
* `PaperLib.Bundle.PrincipalBundle.isStructureGroupReductionEquivExtend`,
  `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction.extendEquiv`,
  `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction.ofExtendEquiv`: bijection between
  `H`-reductions and principal `G`-bundle isomorphisms `P ×_{ι_H} G ≃ Q`.
* `PaperLib.Bundle.PrincipalBundle.cosetQuotientMap`,
  `PaperLib.Bundle.PrincipalBundle.cosetOrbitHomeomorph`: canonical open quotient projection
  `Q → Q ×_G (G ⧸ H)` and orbit-space homeomorphism `Q / H ≃ₜ Q ×_G (G ⧸ H)`.
* `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction.cosetSection`,
  `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction.cosetFrameMap`: global section of
  `Q ×_G (G ⧸ H)` and frame-equivariant map `Q → G ⧸ H` associated to an `H`-reduction.
* `PaperLib.Bundle.PrincipalBundle.HasQuotientLocalSectionAtOne`,
  `PaperLib.Bundle.PrincipalBundle.ReducedFiber`,
  `PaperLib.Bundle.PrincipalBundle.reductionOfCosetSection`: local-section hypothesis on
  `G → G ⧸ H` and converse construction of a reduced principal `H`-subbundle from a global coset
  section.
* `PaperLib.Bundle.PrincipalBundle.trivialBotReduction`,
  `PaperLib.Bundle.PrincipalBundle.intUnitsToRatUnitsHom`,
  `PaperLib.Bundle.PrincipalBundle.MobiusRatPrincipalBundle`,
  `PaperLib.Bundle.PrincipalBundle.mobiusRatRangeReduction`: trivial-bundle reductions to `⊥` and
  the Möbius `ℚˣ`-bundle over `AddCircle (1 : ℝ)` reducing to `{±1} ≤ ℚˣ`.

## Main results

* `PaperLib.Bundle.PrincipalBundle.isOpenQuotientMap_cosetQuotientMap`,
  `PaperLib.Bundle.PrincipalBundle.cosetQuotientMap_eq_iff`: `cosetQuotientMap` is an open
  quotient map whose fibers are the right `H`-orbits in `TotalSpace G Q`.
* `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction.continuous_cosetSection`,
  `PaperLib.Bundle.PrincipalBundle.StructureGroupReduction.preimage_cosetFrameMap_one`:
  continuity of `cosetSection` and identification of `cosetFrameMap ⁻¹' {1}` with the image of
  the reduction morphism.
* `PaperLib.Bundle.PrincipalBundle.hasQuotientLocalSectionAtOne_of_isOpen`,
  `PaperLib.Bundle.PrincipalBundle.hasQuotientLocalSectionAtOne_of_discreteTopology`,
  `PaperLib.Bundle.PrincipalBundle.hasQuotientLocalSectionAtOne_of_trivialization`: sufficient
  criteria for `HasQuotientLocalSectionAtOne`.
* `PaperLib.Bundle.PrincipalBundle.nonempty_structureGroupReduction_iff_exists_coset_section`:
  equivalence between reductions of structure group to `H` and continuous global sections of
  `Q ×_G (G ⧸ H)` under `HasQuotientLocalSectionAtOne H`.
* `PaperLib.Bundle.PrincipalBundle.not_nonempty_mobiusCircle_bot_reduction`,
  `PaperLib.Bundle.PrincipalBundle.not_exists_continuous_section_mobiusRat`: non-reducibility of
  the Möbius `ℤˣ`-bundle to `⊥` and non-triviality of its `ℚˣ`-extension despite reducing to
  `{±1} ≤ ℚˣ`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton Mathematical Series, Princeton
  University Press (1951), DOI: `10.1515/9781400883875`, ISBN `9781400883875`.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry, Vol. I*, Wiley Classics
  Library, John Wiley & Sons (1996; orig. 1963), ISBN `0-471-15733-3`.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics, Springer-Verlag (1994),
  DOI: `10.1007/978-1-4757-2261-1`, ISBN `0-387-94087-1`.

## Tags

principal bundle, reduction of structure group, homogeneous coset bundle, orbit space, Möbius
bundle
-/

public section

noncomputable section

open Bundle Filter MulOpposite Set Topology
open Bundle.PrincipalBundle (ExtendStructureGroup extendMk etaExtension
  etaExtension_op_smul continuous_totalSpace_etaExtension equivExtendOfEquivariant
  equivAt_equivExtendOfEquivariant_extendMk extendEquivUniversal extendEquivUniversal_apply
  extendEquivUniversal_symm_apply extendCompEquiv)
open TauCeti (PrincipalBundle AssociatedBundle)
open TauCeti.PrincipalBundle (Equiv division division_self division_smul_left
  division_smul_right inv_division smul_division)

namespace PaperLib.Bundle.PrincipalBundle

/-! ### Reduction of structure group, coset orbit space, and section criterion -/

section IsStructureGroupReductionPred

variable {B G : Type*} [Group G]

/-- A fiber family `ρ : ∀ b, P b → Q b` from an `H`-bundle `P` into a `G`-bundle `Q` (for a
subgroup `H ≤ G`) is a *reduction of structure group* if its induced total-space map is continuous
and it intertwines the right `H`-action with the right `G`-action via `H.subtype`. -/
def IsStructureGroupReduction (H : Subgroup G) (P Q : B → Type*)
    [TopologicalSpace (TotalSpace H P)] [∀ b, MulAction Hᵐᵒᵖ (P b)]
    [TopologicalSpace (TotalSpace G Q)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    (ρ : ∀ b, P b → Q b) : Prop :=
  (∀ (b : B) (p : P b) (h : H), ρ b (op h • p) = op (h : G) • ρ b p) ∧
    Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ρ x.proj x.2⟩ : TotalSpace G Q)

/-- Definitional unfolding of `IsStructureGroupReduction`. -/
theorem isStructureGroupReduction_def {H : Subgroup G} {P Q : B → Type*}
    [TopologicalSpace (TotalSpace H P)] [∀ b, MulAction Hᵐᵒᵖ (P b)]
    [TopologicalSpace (TotalSpace G Q)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    {ρ : ∀ b, P b → Q b} :
    IsStructureGroupReduction H P Q ρ =
      ((∀ (b : B) (p : P b) (h : H), ρ b (op h • p) = op (h : G) • ρ b p) ∧
        Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ρ x.proj x.2⟩ : TotalSpace G Q)) := (rfl)

/-- Equivalence characterization of `IsStructureGroupReduction`. -/
@[grind =]
theorem isStructureGroupReduction_iff {H : Subgroup G} {P Q : B → Type*}
    [TopologicalSpace (TotalSpace H P)] [∀ b, MulAction Hᵐᵒᵖ (P b)]
    [TopologicalSpace (TotalSpace G Q)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    {ρ : ∀ b, P b → Q b} :
    IsStructureGroupReduction H P Q ρ ↔
      (∀ (b : B) (p : P b) (h : H), ρ b (op h • p) = op (h : G) • ρ b p) ∧
        Continuous fun x : TotalSpace H P ↦ (⟨x.proj, ρ x.proj x.2⟩ : TotalSpace G Q) :=
  Iff.rfl

end IsStructureGroupReductionPred

section StructureGroupReductionDef

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]

/-- Equivalence between `H`-reductions `ρ : ∀ b, P b → Q b` (for a fixed principal `H`-bundle `P`)
and principal `G`-bundle isomorphisms `Equiv G (ExtendStructureGroup (subgroupSubtype H) P) Q`. -/
def isStructureGroupReductionEquivExtend [IsTopologicalGroup G] (H : Subgroup G)
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Q : B → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] :
    {ρ : ∀ b, P b → Q b // IsStructureGroupReduction H P Q ρ} ≃
      Equiv G (ExtendStructureGroup (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P) Q :=
  (_root_.Equiv.subtypeEquivRight fun _ ↦ isStructureGroupReduction_iff).trans
    (extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q).symm

/-- Definitional unfolding of `isStructureGroupReductionEquivExtend`. -/
theorem isStructureGroupReductionEquivExtend_def [IsTopologicalGroup G] (H : Subgroup G)
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Q : B → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] :
    isStructureGroupReductionEquivExtend H P Q =
      (_root_.Equiv.subtypeEquivRight fun _ ↦ isStructureGroupReduction_iff).trans
        (extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q).symm := (rfl)

/-- Evaluation of `isStructureGroupReductionEquivExtend H P Q ρ` on an extension class
`extendMk p g`. -/
@[simp, grind =]
theorem equivAt_isStructureGroupReductionEquivExtend_extendMk [IsTopologicalGroup G]
    (H : Subgroup G)
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Q : B → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (ρ : {ρ : ∀ b, P b → Q b // IsStructureGroupReduction H P Q ρ})
    {b : B} (p : P b) (g : G) :
    (isStructureGroupReductionEquivExtend H P Q ρ).equivAt b
      (extendMk (φ := TauCeti.ContinuousMonoidHom.subgroupSubtype H) p g) = op g • ρ.1 b p := by
  let hρ := isStructureGroupReduction_iff.mp ρ.2
  change ((extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q).symm ⟨ρ.1,
    hρ⟩).equivAt
    b (extendMk (φ := TauCeti.ContinuousMonoidHom.subgroupSubtype H) p g) = op g • ρ.1 b p
  rw [extendEquivUniversal_symm_apply]
  exact equivAt_equivExtendOfEquivariant_extendMk (TauCeti.ContinuousMonoidHom.subgroupSubtype H)
    ρ.1 hρ.1 hρ.2 p g

/-- Inverse evaluation formula for `isStructureGroupReductionEquivExtend`. -/
@[simp, grind =]
theorem isStructureGroupReductionEquivExtend_symm_apply [IsTopologicalGroup G]
    (H : Subgroup G)
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Q : B → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (Φ : Equiv G (ExtendStructureGroup (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P) Q)
    (b : B) (p : P b) :
    ((isStructureGroupReductionEquivExtend H P Q).symm Φ).1 b p =
      Φ.equivAt b (etaExtension (TauCeti.ContinuousMonoidHom.subgroupSubtype H) b p) := by
  change (extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q Φ).1 b p = _
  rw [extendEquivUniversal_apply]

/-- A bundled *reduction of structure group* of a principal `G`-bundle `Q → B` to a subgroup
`H ≤ G`, consisting of a principal `H`-bundle `Fiber → B` together with a continuous
`H.subtype`-equivariant morphism `hom : ∀ b, Fiber b → Q b`. -/
structure StructureGroupReduction (H : Subgroup G) (Q : B → Type*)
    [TopologicalSpace (TotalSpace G Q)]
    [∀ b, MulAction Gᵐᵒᵖ (Q b)] where
  /-- Fiber family of the reduced principal `H`-bundle over `B`. -/
  Fiber : B → Type*
  /-- Total-space topology on `TotalSpace H Fiber`. -/
  [topologicalSpaceTotalSpace : TopologicalSpace (TotalSpace H Fiber)]
  /-- Fiberwise topologies on `Fiber b`. -/
  [topologicalSpaceFiber : ∀ b, TopologicalSpace (Fiber b)]
  /-- `H`-fiber bundle structure on `Fiber`. -/
  [fiberBundle : FiberBundle H Fiber]
  /-- Fiberwise right `H`-action on `Fiber b`. -/
  [mulAction : ∀ b, MulAction Hᵐᵒᵖ (Fiber b)]
  /-- Principal `H`-bundle structure on `Fiber`. -/
  [principalBundle : PrincipalBundle H Fiber]
  /-- Fiberwise reduction map `Fiber b → Q b`. -/
  hom : ∀ b, Fiber b → Q b
  /-- Proof that `hom` is a continuous `H`-equivariant reduction. -/
  isReduction : IsStructureGroupReduction H Fiber Q hom

attribute [instance] StructureGroupReduction.topologicalSpaceTotalSpace
  StructureGroupReduction.topologicalSpaceFiber
  StructureGroupReduction.fiberBundle
  StructureGroupReduction.mulAction
  StructureGroupReduction.principalBundle

namespace StructureGroupReduction

/-- Right `H`-equivariance of the reduction morphism `R.hom`. -/
@[simp, grind =]
theorem hom_op_smul {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    (R : StructureGroupReduction H Q) (b : B) (p : R.Fiber b) (h : H) :
    R.hom b (op h • p) = op (h : G) • R.hom b p :=
  R.isReduction.1 b p h

/-- Continuity on total spaces of the reduction morphism `R.hom`. -/
theorem continuous_totalSpace_hom {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    (R : StructureGroupReduction H Q) :
    Continuous fun x : TotalSpace H R.Fiber ↦ (⟨x.proj, R.hom x.proj x.2⟩ : TotalSpace G Q) :=
  R.isReduction.2

/-- Principal `G`-bundle isomorphism `R.Fiber ×_{ι_H} G ≃ Q` induced by an `H`-reduction `R`. -/
def extendEquiv [IsTopologicalGroup G] {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (R : StructureGroupReduction H Q) :
    Equiv G (ExtendStructureGroup (TauCeti.ContinuousMonoidHom.subgroupSubtype H) R.Fiber) Q :=
  equivExtendOfEquivariant (TauCeti.ContinuousMonoidHom.subgroupSubtype H) R.hom R.hom_op_smul
    R.continuous_totalSpace_hom

/-- Construct a `StructureGroupReduction H Q` from a principal `H`-bundle `P` and a principal
`G`-bundle isomorphism `P ×_{ι_H} G ≃ Q`. -/
def ofExtendEquiv [IsTopologicalGroup G] {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Φ : Equiv G (ExtendStructureGroup (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P) Q) :
    StructureGroupReduction H Q where
  Fiber := P
  hom := (extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q Φ).1
  isReduction :=
    isStructureGroupReduction_iff.mpr
      (extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q Φ).2

/-- Definitional unfolding of `StructureGroupReduction.extendEquiv`. -/
theorem extendEquiv_def [IsTopologicalGroup G] {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (R : StructureGroupReduction H Q) :
    R.extendEquiv =
      equivExtendOfEquivariant (TauCeti.ContinuousMonoidHom.subgroupSubtype H) R.hom R.hom_op_smul
        R.continuous_totalSpace_hom := (rfl)

/-- Evaluation of `R.extendEquiv` on an extension class `extendMk p g`. -/
@[simp, grind =]
theorem equivAt_extendEquiv_extendMk [IsTopologicalGroup G] {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (R : StructureGroupReduction H Q) {b : B} (p : R.Fiber b) (g : G) :
    R.extendEquiv.equivAt b (extendMk (φ := TauCeti.ContinuousMonoidHom.subgroupSubtype H) p g) =
      op g • R.hom b p :=
  equivAt_equivExtendOfEquivariant_extendMk _ R.hom R.hom_op_smul R.continuous_totalSpace_hom p g

/-- The fiber of `StructureGroupReduction.ofExtendEquiv P Φ` is `P`. -/
@[simp]
theorem fiber_ofExtendEquiv [IsTopologicalGroup G] {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Φ : Equiv G (ExtendStructureGroup (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P) Q) :
    (ofExtendEquiv P Φ).Fiber = P := (rfl)

/-- Evaluation of `StructureGroupReduction.ofExtendEquiv P Φ` on total spaces. -/
theorem mk_hom_ofExtendEquiv_cast [IsTopologicalGroup G] {H : Subgroup G} {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
    (P : B → Type*) [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
    (Φ : Equiv G (ExtendStructureGroup (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P) Q)
    (b : B) (p : P b) :
    (ofExtendEquiv P Φ).hom b (cast (congrFun (fiber_ofExtendEquiv P Φ).symm b) p) =
      Φ.equivAt b (etaExtension (TauCeti.ContinuousMonoidHom.subgroupSubtype H) b p) := by
  change (extendEquivUniversal (TauCeti.ContinuousMonoidHom.subgroupSubtype H) P Q Φ).1 b p = _
  rw [extendEquivUniversal_apply]

end StructureGroupReduction

end StructureGroupReductionDef

section CosetOrbit

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)
  (Q : B → Type*) [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Canonical projection `κ : TotalSpace G Q → TotalSpace (G ⧸ H) (Q ×_G (G ⧸ H))` sending
`⟨b, q⟩` to `⟨b, [q, 1_G H]⟩`. -/
def cosetQuotientMap (x : TotalSpace G Q) :
    TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H)) :=
  ⟨x.proj, TauCeti.AssociatedBundle.mk G x.2 ((1 : G) : G ⧸ H)⟩

/-- Definitional unfolding of `cosetQuotientMap`. -/
theorem cosetQuotientMap_def (x : TotalSpace G Q) :
    cosetQuotientMap H Q x =
      ⟨x.proj, TauCeti.AssociatedBundle.mk G x.2 ((1 : G) : G ⧸ H)⟩ := (rfl)

/-- Evaluation of `cosetQuotientMap H Q` on `⟨b, q⟩`. -/
@[simp, grind =]
theorem cosetQuotientMap_apply (b : B) (q : Q b) :
    cosetQuotientMap H Q ⟨b, q⟩ =
      ⟨b, TauCeti.AssociatedBundle.mk G q ((1 : G) : G ⧸ H)⟩ := (rfl)

/-- `cosetQuotientMap H Q` preserves the basepoint projection. -/
@[simp, grind =]
theorem proj_cosetQuotientMap (x : TotalSpace G Q) :
    (cosetQuotientMap H Q x).proj = x.proj := (rfl)

/-- Continuity of `cosetQuotientMap H Q`. -/
theorem continuous_cosetQuotientMap : Continuous (cosetQuotientMap H Q) :=
  Continuous.totalSpaceMk_associatedBundleMk (f := π G Q) (p := fun x : TotalSpace G Q ↦ x.2)
    continuous_id continuous_const

/-- Surjectivity of `cosetQuotientMap H Q`. -/
theorem surjective_cosetQuotientMap : Function.Surjective (cosetQuotientMap H Q) := by
  rintro ⟨b, z⟩
  obtain ⟨q, v, rfl⟩ := TauCeti.AssociatedBundle.exists_mk (G := G) (P := Q) (F := G ⧸ H) z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  refine ⟨⟨b, op g • q⟩, ?_⟩
  rw [cosetQuotientMap_apply, TauCeti.AssociatedBundle.mk_smul]
  have hg : g • ((1 : G) : G ⧸ H) = (g : G ⧸ H) := by
    change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H)
    rw [mul_one]
  rw [hg]

/-- `cosetQuotientMap H Q` is an open map. -/
theorem isOpenMap_cosetQuotientMap : IsOpenMap (cosetQuotientMap H Q) := by
  intro W hW
  let act : TotalSpace G Q × G → TotalSpace G Q := fun p ↦ op p.2 • p.1
  have hact_cont : Continuous act :=
    Continuous.totalSpaceMk_smul (f := fun p : TotalSpace G Q × G ↦ p.1.proj)
      (p := fun p ↦ p.1.2) continuous_fst continuous_snd
  have hW_pre : act '' (act ⁻¹' W) = W := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun x hx ↦ ?_
    exact ⟨(x, 1), by simpa [act] using hx, by simp [act]⟩
  let idQuot : TotalSpace G Q × G → TotalSpace G Q × (G ⧸ H) :=
    Prod.map id (QuotientGroup.mk (s := H))
  have hidQuot_open : IsOpenMap idQuot := IsOpenMap.id.prodMap QuotientGroup.isOpenMap_coe
  let projAssoc : TotalSpace G Q × (G ⧸ H) →
      TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H)) :=
    fun p ↦ ⟨p.1.proj, TauCeti.AssociatedBundle.mk G p.1.2 p.2⟩
  have hproj_open : IsOpenMap projAssoc :=
    TauCeti.AssociatedBundle.isOpenMap_totalSpaceMk_mk G Q (G ⧸ H)
  have hcomp : projAssoc ∘ idQuot = cosetQuotientMap H Q ∘ act := by
    funext ⟨⟨b, q⟩, g⟩
    change (⟨b, TauCeti.AssociatedBundle.mk G q (g : G ⧸ H)⟩ :
      TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H))) =
      ⟨b, TauCeti.AssociatedBundle.mk G (op g • q) ((1 : G) : G ⧸ H)⟩
    rw [TauCeti.AssociatedBundle.mk_smul]
    have hg : g • ((1 : G) : G ⧸ H) = (g : G ⧸ H) := by
      change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H)
      rw [mul_one]
    rw [hg]
  have himg : cosetQuotientMap H Q '' W = (projAssoc ∘ idQuot) '' (act ⁻¹' W) := by
    rw [hcomp, Set.image_comp, hW_pre]
  rw [himg, Set.image_comp]
  exact hproj_open _ (hidQuot_open _ (hW.preimage hact_cont))

/-- `cosetQuotientMap H Q` is a continuous open surjective quotient map. -/
theorem isOpenQuotientMap_cosetQuotientMap : IsOpenQuotientMap (cosetQuotientMap H Q) where
  surjective := surjective_cosetQuotientMap H Q
  continuous := continuous_cosetQuotientMap H Q
  isOpenMap := isOpenMap_cosetQuotientMap H Q

/-- Two points of `TotalSpace G Q` have the same image under `cosetQuotientMap H Q` if and only if
they lie in the same right `H`-orbit (`H.op`-orbit). -/
theorem cosetQuotientMap_eq_iff {x y : TotalSpace G Q} :
    cosetQuotientMap H Q x = cosetQuotientMap H Q y ↔
      MulAction.orbitRel H.op (TotalSpace G Q) x y := by
  rcases x with ⟨b₁, q₁⟩
  rcases y with ⟨b₂, q₂⟩
  constructor
  · intro h
    have hb : b₁ = b₂ := congrArg TotalSpace.proj h
    subst hb
    have hmk : TauCeti.AssociatedBundle.mk G q₁ ((1 : G) : G ⧸ H) =
        TauCeti.AssociatedBundle.mk G q₂ ((1 : G) : G ⧸ H) :=
      TotalSpace.mk_inj.mp h
    rw [TauCeti.AssociatedBundle.mk_eq_mk_iff] at hmk
    have hmem : division G q₁ q₂ ∈ H := by
      have h1 : ((division G q₁ q₂ : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
        calc ((division G q₁ q₂ : G) : G ⧸ H)
          _ = division G q₁ q₂ • ((1 : G) : G ⧸ H) := by
              change ((division G q₁ q₂ : G) : G ⧸ H) = ((division G q₁ q₂ * 1 : G) : G ⧸ H)
              rw [mul_one]
          _ = ((1 : G) : G ⧸ H) := hmk.symm
      rw [QuotientGroup.eq] at h1
      simpa using H.inv_mem h1
    rw [MulAction.orbitRel_apply]
    refine ⟨⟨op (division G q₁ q₂)⁻¹, H.inv_mem hmem⟩, ?_⟩
    change (⟨b₁, op (division G q₁ q₂)⁻¹ • q₂⟩ : TotalSpace G Q) = ⟨b₁, q₁⟩
    rw [inv_division, smul_division]
  · intro h
    rw [MulAction.orbitRel_apply] at h
    rcases h with ⟨⟨k, hk⟩, hky⟩
    induction k using MulOpposite.rec' with
    | h h₀ =>
      have hb : b₁ = b₂ := congrArg TotalSpace.proj hky.symm
      subst hb
      have hq : op h₀ • q₂ = q₁ := TotalSpace.mk_inj.mp hky
      rw [← hq, cosetQuotientMap_apply, cosetQuotientMap_apply, TauCeti.AssociatedBundle.mk_smul]
      have hh₀ : h₀ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
        change ((h₀ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
        rw [mul_one, QuotientGroup.eq]
        simpa using hk
      rw [hh₀]

/-- Canonical homeomorphism `Q / H ≃ₜ Q ×_G (G ⧸ H)` over `B` from the right `H`-orbit quotient of
`TotalSpace G Q` onto the total space of the left-coset bundle. -/
def cosetOrbitHomeomorph :
    MulAction.orbitRel.Quotient H.op (TotalSpace G Q) ≃ₜ
      TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H)) :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦ (cosetQuotientMap_eq_iff H Q).symm).trans
    (Topology.IsQuotientMap.homeomorph
      (f := ⟨cosetQuotientMap H Q, continuous_cosetQuotientMap H Q⟩)
      (isOpenQuotientMap_cosetQuotientMap H Q).isQuotientMap)

/-- Evaluation of `cosetOrbitHomeomorph H Q` on an orbit class `Quotient.mk'' x`. -/
@[simp, grind =]
theorem cosetOrbitHomeomorph_mk (x : TotalSpace G Q) :
    cosetOrbitHomeomorph H Q (Quotient.mk'' x) = cosetQuotientMap H Q x := (rfl)

/-- Inverse evaluation of `cosetOrbitHomeomorph H Q` on `cosetQuotientMap H Q x`. -/
@[simp, grind =]
theorem cosetOrbitHomeomorph_symm_cosetQuotientMap (x : TotalSpace G Q) :
    (cosetOrbitHomeomorph H Q).symm (cosetQuotientMap H Q x) = Quotient.mk'' x := by
  apply (cosetOrbitHomeomorph H Q).injective
  rw [Homeomorph.apply_symm_apply, cosetOrbitHomeomorph_mk]

end CosetOrbit

section ForwardReductionToSection

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G}
  {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

namespace StructureGroupReduction

/-- Continuous global section `s_R(b) = [R.hom b p, 1_G H]` of `Q ×_G (G ⧸ H)` associated with an
`H`-reduction `R` of `Q`. -/
def cosetSection (R : StructureGroupReduction H Q) (b : B) :
    AssociatedBundle G Q (G ⧸ H) b :=
  TauCeti.AssociatedBundle.mk G (R.hom b ((FiberBundle.homeomorphAt H R.Fiber b).symm 1))
    ((1 : G) : G ⧸ H)

/-- In any reduced frame `p : R.Fiber b`, `R.cosetSection b` equals `[R.hom b p, 1_G H]`. -/
theorem cosetSection_eq_mk (R : StructureGroupReduction H Q) {b : B} (p : R.Fiber b) :
    R.cosetSection b = TauCeti.AssociatedBundle.mk G (R.hom b p) ((1 : G) : G ⧸ H) := by
  let p₀ := (FiberBundle.homeomorphAt H R.Fiber b).symm 1
  change TauCeti.AssociatedBundle.mk G (R.hom b p₀) ((1 : G) : G ⧸ H) =
    TauCeti.AssociatedBundle.mk G (R.hom b p) ((1 : G) : G ⧸ H)
  rw [← smul_division (G := H) p₀ p, R.hom_op_smul, TauCeti.AssociatedBundle.mk_smul]
  have hh : ((division H p₀ p : H) : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    change ((((division H p₀ p : H) : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one, QuotientGroup.eq]
    simp [(division H p₀ p).2]
  rw [hh]

/-- Continuity on `B` of the global coset section `R.cosetSection`. -/
theorem continuous_cosetSection (R : StructureGroupReduction H Q) :
    Continuous fun b : B ↦
      (⟨b, R.cosetSection b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H))) := by
  rw [(FiberBundle.isQuotientMap_proj H R.Fiber).continuous_iff]
  refine ((continuous_cosetQuotientMap H Q).comp R.continuous_totalSpace_hom).congr fun x ↦ ?_
  rcases x with ⟨b, p⟩
  exact congrArg (TotalSpace.mk b) (R.cosetSection_eq_mk p).symm

/-- Continuous frame-equivariant map `φ_R : TotalSpace G Q → G ⧸ H` corresponding to
`R.cosetSection`. -/
def cosetFrameMap (R : StructureGroupReduction H Q) : C(TotalSpace G Q, G ⧸ H) :=
  (Bundle.AssociatedBundle.contSectionEquivFrameEquivariant G Q (G ⧸ H)
    ⟨R.cosetSection, R.continuous_cosetSection⟩).1

/-- Definitional unfolding of `StructureGroupReduction.cosetFrameMap`. -/
theorem cosetFrameMap_def (R : StructureGroupReduction H Q) :
    R.cosetFrameMap =
      (Bundle.AssociatedBundle.contSectionEquivFrameEquivariant G Q (G ⧸ H)
        ⟨R.cosetSection, R.continuous_cosetSection⟩).1 := (rfl)

/-- Pointwise evaluation of `R.cosetFrameMap` equals `Bundle.AssociatedBundle.toEquivariant`. -/
@[simp, grind =]
theorem cosetFrameMap_apply (R : StructureGroupReduction H Q) (x : TotalSpace G Q) :
    R.cosetFrameMap x = Bundle.AssociatedBundle.toEquivariant G R.cosetSection x := by
  rw [cosetFrameMap_def, Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_apply]

/-- In any reduced frame `p : R.Fiber b`, `R.cosetFrameMap ⟨b, q⟩` equals the coset of
`division G q (R.hom b p)`. -/
theorem cosetFrameMap_apply_eq_division (R : StructureGroupReduction H Q)
    {b : B} (q : Q b) (p : R.Fiber b) :
    R.cosetFrameMap ⟨b, q⟩ = ((division G q (R.hom b p) : G) : G ⧸ H) := by
  rw [cosetFrameMap_apply,
    Bundle.AssociatedBundle.toEquivariant_of_eq_mk q (R.cosetSection_eq_mk p)]
  change ((division G q (R.hom b p) * 1 : G) : G ⧸ H) = ((division G q (R.hom b p) : G) : G ⧸ H)
  rw [mul_one]

/-- The preimage of the basepoint coset `1_G H` under `R.cosetFrameMap` is precisely the total-space
image of the reduction `R.hom`. -/
theorem preimage_cosetFrameMap_one (R : StructureGroupReduction H Q) :
    ⇑R.cosetFrameMap ⁻¹' {((1 : G) : G ⧸ H)} =
      Set.range fun x : TotalSpace H R.Fiber ↦ (⟨x.proj, R.hom x.proj x.2⟩ : TotalSpace G Q) := by
  ext ⟨b, q⟩
  simp only [mem_preimage, mem_singleton_iff, mem_range]
  let p₀ := (FiberBundle.homeomorphAt H R.Fiber b).symm 1
  rw [R.cosetFrameMap_apply_eq_division q p₀, QuotientGroup.eq, mul_one, inv_division]
  constructor
  · intro hmem
    refine ⟨⟨b, op (⟨division G (R.hom b p₀) q, hmem⟩ : H) • p₀⟩, ?_⟩
    dsimp only
    rw [R.hom_op_smul]
    exact congrArg (TotalSpace.mk b) (smul_division (R.hom b p₀) q)
  · rintro ⟨⟨b', p⟩, hq⟩
    have hb : b' = b := congrArg TotalSpace.proj hq
    subst hb
    have hqp : R.hom b' p = q := TotalSpace.mk_inj.mp hq
    rw [← hqp, ← smul_division (G := H) p₀ p, R.hom_op_smul, division_smul_right, division_self,
      one_mul]
    exact (division H p₀ p).2

end StructureGroupReduction

end ForwardReductionToSection

section ConverseSectionToReduction

/-- Existence of a continuous local section of `QuotientGroup.mk : G → G ⧸ H` on an open
neighborhood of the identity coset `1_G H`. -/
def HasQuotientLocalSectionAtOne {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    Prop :=
  ∃ V : Set (G ⧸ H), IsOpen V ∧ ((1 : G) : G ⧸ H) ∈ V ∧
    ∃ χ : V → G, Continuous χ ∧ ∀ x : V, (χ x : G ⧸ H) = x.1

/-- Definitional unfolding of `HasQuotientLocalSectionAtOne`. -/
theorem hasQuotientLocalSectionAtOne_def {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) :
    HasQuotientLocalSectionAtOne H =
      (∃ V : Set (G ⧸ H), IsOpen V ∧ ((1 : G) : G ⧸ H) ∈ V ∧
        ∃ χ : V → G, Continuous χ ∧ ∀ x : V, (χ x : G ⧸ H) = x.1) := (rfl)

/-- Equivalence characterization of `HasQuotientLocalSectionAtOne`. -/
@[grind =]
theorem hasQuotientLocalSectionAtOne_iff {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} :
    HasQuotientLocalSectionAtOne H ↔
      ∃ V : Set (G ⧸ H), IsOpen V ∧ ((1 : G) : G ⧸ H) ∈ V ∧
        ∃ χ : V → G, Continuous χ ∧ ∀ x : V, (χ x : G ⧸ H) = x.1 := Iff.rfl

/-- Every open subgroup `H ≤ G` of a topological group admits a continuous local section of
`G → G ⧸ H` around `1_G H` (namely the constant section `1` on `{1_G H}`). -/
theorem hasQuotientLocalSectionAtOne_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    HasQuotientLocalSectionAtOne H := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  refine ⟨{((1 : G) : G ⧸ H)}, isOpen_discrete _, rfl, fun _ ↦ 1, continuous_const, ?_⟩
  rintro ⟨x, hx⟩
  exact hx.symm

/-- When `G` carries the discrete topology, every subgroup `H ≤ G` satisfies
`HasQuotientLocalSectionAtOne H`. -/
theorem hasQuotientLocalSectionAtOne_of_discreteTopology {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (H : Subgroup G) :
    HasQuotientLocalSectionAtOne H :=
  hasQuotientLocalSectionAtOne_of_isOpen (isOpen_discrete (H : Set G))

/-- Whenever `QuotientGroup.mk : G → G ⧸ H` admits a local fiber-bundle trivialization `e` around
`1_G H`, it admits a continuous local section around `1_G H`. -/
theorem hasQuotientLocalSectionAtOne_of_trivialization {G F : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace F] {H : Subgroup G}
    (e : Trivialization F (QuotientGroup.mk : G → G ⧸ H))
    (h1 : ((1 : G) : G ⧸ H) ∈ e.baseSet) :
    HasQuotientLocalSectionAtOne H := by
  let f₀ : F := (e 1).2
  refine ⟨e.baseSet, e.open_baseSet, h1,
    fun x ↦ e.toOpenPartialHomeomorph.symm (x.1, f₀), ?_, ?_⟩
  · exact e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x ↦ e.mem_target.mpr x.2
  · intro x
    exact e.proj_symm_apply' x.2

section ReducedBundleConstruction

universe uB uG uQ

variable {B : Type uB} {G : Type uG} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H : Subgroup G}
  {Q : B → Type uQ} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- Fiber of the reduced `H`-subbundle cut out by a global section `s` of `Q ×_G (G ⧸ H)`:
`ReducedFiber s b = {q : Q b // toEquivariant G s ⟨b, q⟩ = 1_G H}`. -/
abbrev ReducedFiber (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b) (b : B) : Type _ :=
  {q : Q b // Bundle.AssociatedBundle.toEquivariant G s ⟨b, q⟩ = ((1 : G) : G ⧸ H)}

/-- Canonical total-space inclusion of `ReducedFiber s` into `TotalSpace G Q`. -/
def reducedTotalInclusion (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b)
    (x : TotalSpace H (ReducedFiber s)) : TotalSpace G Q :=
  ⟨x.proj, x.2.1⟩

/-- Subspace topology on `TotalSpace H (ReducedFiber s)` induced by `reducedTotalInclusion s`. -/
instance instTopologicalSpaceReducedTotal (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b) :
    TopologicalSpace (TotalSpace H (ReducedFiber s)) :=
  TopologicalSpace.induced (reducedTotalInclusion s) inferInstance

/-- Right `H`-action invariance of the basepoint-coset fiber `ReducedFiber s b`. -/
theorem mem_reducedFiber_op_smul {s : ∀ b, AssociatedBundle G Q (G ⧸ H) b}
    {b : B} {q : Q b}
    (hq : Bundle.AssociatedBundle.toEquivariant G s ⟨b, q⟩ = ((1 : G) : G ⧸ H)) (h : H) :
    Bundle.AssociatedBundle.toEquivariant G s ⟨b, op (h : G) • q⟩ = ((1 : G) : G ⧸ H) := by
  rw [Bundle.AssociatedBundle.toEquivariant_smul, hq]
  change (((h : G)⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
  rw [mul_one, QuotientGroup.eq]
  simp [h.2]

/-- Fiberwise right `H`-action on `ReducedFiber s b` inherited from `Q b`. -/
instance instMulActionReducedFiber (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b) (b : B) :
    MulAction Hᵐᵒᵖ (ReducedFiber s b) where
  smul h q := ⟨op ((unop h : H) : G) • q.1, mem_reducedFiber_op_smul q.2 (unop h)⟩
  one_smul q := Subtype.ext (one_smul Gᵐᵒᵖ q.1)
  mul_smul h₁ h₂ q := Subtype.ext (mul_smul (op ((unop h₁ : H) : G)) (op ((unop h₂ : H) : G)) q.1)

/-- For any two points in `ReducedFiber s b`, their `G`-division in `Q b` belongs to `H`. -/
theorem division_mem_of_reducedFiber {s : ∀ b, AssociatedBundle G Q (G ⧸ H) b}
    {b : B} (q₁ q₂ : ReducedFiber s b) : division G q₁.1 q₂.1 ∈ H := by
  have h1 := q₁.2
  have h2 := q₂.2
  rw [← smul_division (G := G) q₁.1 q₂.1, Bundle.AssociatedBundle.toEquivariant_smul, h1] at h2
  have h3 : (((division G q₁.1 q₂.1)⁻¹ : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    calc (((division G q₁.1 q₂.1)⁻¹ : G) : G ⧸ H)
      _ = (division G q₁.1 q₂.1)⁻¹ • ((1 : G) : G ⧸ H) := by
          change (((division G q₁.1 q₂.1)⁻¹ : G) : G ⧸ H) =
            (((division G q₁.1 q₂.1)⁻¹ * 1 : G) : G ⧸ H)
          rw [mul_one]
      _ = ((1 : G) : G ⧸ H) := h2
  rw [QuotientGroup.eq] at h3
  simpa using h3

/-- Every fiber `ReducedFiber s b` is nonempty. -/
theorem nonempty_reducedFiber (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b) (b : B) :
    Nonempty (ReducedFiber s b) := by
  let q₀ : Q b := (FiberBundle.homeomorphAt G Q b).symm 1
  obtain ⟨g₀, hg₀⟩ :=
    QuotientGroup.mk_surjective (Bundle.AssociatedBundle.toEquivariant G s ⟨b, q₀⟩)
  refine ⟨⟨op g₀ • q₀, ?_⟩⟩
  rw [Bundle.AssociatedBundle.toEquivariant_smul, ← hg₀]
  change ((g₀⁻¹ * g₀ : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
  rw [inv_mul_cancel]

/-- Local `H`-trivialization of `ReducedFiber s` over an open set `W ⊆ B` determined by a
continuous local section `σ : ∀ b, ReducedFiber s b`. -/
def reducedTrivOfLocalSection (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b)
    {W : Set B} (hW : IsOpen W) (σ : ∀ b, ReducedFiber s b)
    (hσ : ContinuousOn (fun b ↦ (⟨b, (σ b).1⟩ : TotalSpace G Q)) W) :
    Trivialization H (π H (ReducedFiber s)) where
  toFun p := (p.proj, ⟨division G (σ p.proj).1 p.2.1, division_mem_of_reducedFiber (σ p.proj) p.2⟩)
  invFun x := ⟨x.1, op x.2 • σ x.1⟩
  source := π H (ReducedFiber s) ⁻¹' W
  target := W ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hx := hx.1
  left_inv' p _ := by
    rcases p with ⟨b, q⟩
    refine TotalSpace.mk_inj.mpr (Subtype.ext ?_)
    exact smul_division (G := G) (σ b).1 q.1
  right_inv' x _ := by
    rcases x with ⟨b, h⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    dsimp only
    change division G (σ b).1 (op (h : G) • (σ b).1) = (h : G)
    rw [division_smul_right, division_self, one_mul]
  open_source := by
    have hproj : Continuous (π H (ReducedFiber s)) :=
      (FiberBundle.continuous_proj G Q).comp (continuous_induced_dom (f := reducedTotalInclusion s))
    exact hW.preimage hproj
  open_target := hW.prod isOpen_univ
  continuousOn_toFun := by
    have hinc : Continuous (reducedTotalInclusion s) := continuous_induced_dom
    have hproj : Continuous (π H (ReducedFiber s)) :=
      (FiberBundle.continuous_proj G Q).comp hinc
    refine hproj.continuousOn.prodMk ?_
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ContinuousOn.division (G := G) (P := Q) (f := π H (ReducedFiber s))
      (p := fun p ↦ (σ p.proj).1) (q := fun p ↦ p.2.1)
      (hσ.comp hproj.continuousOn fun _ hp ↦ hp)
      hinc.continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.continuousOn_iff ⟨rfl⟩]
    exact ContinuousOn.totalSpaceMk_smul (G := G) (P := Q) (f := Prod.fst)
      (p := fun x : B × H ↦ (σ x.1).1) (g := fun x : B × H ↦ (x.2 : G))
      (hσ.comp continuousOn_fst fun _ (hx : _ ∈ W ×ˢ univ) ↦ hx.1)
      (continuous_subtype_val.comp continuous_snd).continuousOn
  baseSet := W
  open_baseSet := hW
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem exists_local_reducedSection
    (hloc : HasQuotientLocalSectionAtOne H)
    {s : ∀ b, AssociatedBundle G Q (G ⧸ H) b}
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H))))
    (b₀ : B) :
    ∃ W : Set B, IsOpen W ∧ b₀ ∈ W ∧
      ∃ σ : ∀ b, ReducedFiber s b,
        ContinuousOn (fun b ↦ (⟨b, (σ b).1⟩ : TotalSpace G Q)) W := by
  classical
  have hneQ : ∀ x : B, Nonempty (Q x) := fun x ↦ ⟨(FiberBundle.homeomorphAt G Q x).symm 1⟩
  obtain ⟨V, hV_open, h1V, χ, hχ_cont, hχ_sec⟩ := hloc
  obtain ⟨q₀, hq₀⟩ := nonempty_reducedFiber (H := H) s b₀
  let e := trivializationAt G Q b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt G Q b₀
  let g_star : G := (e ⟨b₀, q₀⟩).2
  let σ₀ : ∀ b, Q b := fun b ↦ e.symm b g_star
  have hσ₀_eq : ∀ {b}, b ∈ e.baseSet →
      (⟨b, σ₀ b⟩ : TotalSpace G Q) = e.toOpenPartialHomeomorph.symm (b, g_star) :=
    fun hb ↦ e.mk_symm hb g_star
  have hσ₀_cont : ContinuousOn (fun b ↦ (⟨b, σ₀ b⟩ : TotalSpace G Q)) e.baseSet := by
    refine (e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk (continuousOn_const (c := g_star)))
      fun b hb ↦ e.mem_target.mpr hb).congr ?_
    intro b hb
    exact hσ₀_eq hb
  have hσ₀_b₀ : σ₀ b₀ = q₀ := e.symm_apply_apply_mk hb₀ q₀
  have hφ_cont : Continuous (Bundle.AssociatedBundle.toEquivariant G s) :=
    Bundle.AssociatedBundle.continuous_toEquivariant hs
  let φ₀ : B → G ⧸ H := fun b ↦ Bundle.AssociatedBundle.toEquivariant G s ⟨b, σ₀ b⟩
  have hφ₀_cont : ContinuousOn φ₀ e.baseSet := hφ_cont.comp_continuousOn hσ₀_cont
  let W : Set B := e.baseSet ∩ φ₀ ⁻¹' V
  have hW_open : IsOpen W := hφ₀_cont.isOpen_inter_preimage e.open_baseSet hV_open
  have hb₀W : b₀ ∈ W := by
    refine ⟨hb₀, ?_⟩
    change Bundle.AssociatedBundle.toEquivariant G s ⟨b₀, σ₀ b₀⟩ ∈ V
    rw [hσ₀_b₀, hq₀]
    exact h1V
  have hmem_W : ∀ {b}, b ∈ W → φ₀ b ∈ V := fun hb ↦ hb.2
  have hmem_corr : ∀ {b} (hb : b ∈ W),
      Bundle.AssociatedBundle.toEquivariant G s ⟨b, op (χ ⟨φ₀ b, hmem_W hb⟩) • σ₀ b⟩ =
        ((1 : G) : G ⧸ H) := by
    intro b hb
    let v : V := ⟨φ₀ b, hmem_W hb⟩
    have hv : (v : G ⧸ H) = φ₀ b := rfl
    rw [Bundle.AssociatedBundle.toEquivariant_smul]
    change (χ v)⁻¹ • φ₀ b = ((1 : G) : G ⧸ H)
    rw [← hv, ← hχ_sec v]
    change (((χ v)⁻¹ * χ v : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [inv_mul_cancel]
  let vMap : B → V := fun b ↦ if hb : b ∈ W then ⟨φ₀ b, hmem_W hb⟩ else ⟨((1 : G) : G ⧸ H), h1V⟩
  let σ : ∀ b, ReducedFiber s b := fun b ↦
    if hb : b ∈ W then ⟨op (χ ⟨φ₀ b, hmem_W hb⟩) • σ₀ b, hmem_corr hb⟩
    else (nonempty_reducedFiber (H := H) s b).some
  refine ⟨W, hW_open, hb₀W, σ, ?_⟩
  have hχW : ContinuousOn (fun b : B ↦ χ (vMap b)) W := by
    have hsub : ContinuousOn vMap W := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      refine (hφ₀_cont.mono inter_subset_left).congr fun b hb ↦ ?_
      have hbW : b ∈ W := hb
      simp [vMap, hbW]
    exact hχ_cont.comp_continuousOn hsub
  refine (ContinuousOn.totalSpaceMk_smul (G := G) (P := Q) (f := id) (p := σ₀)
    (g := fun b ↦ χ (vMap b))
    (hσ₀_cont.mono inter_subset_left) hχW).congr fun b hb ↦ ?_
  have hbW : b ∈ W := hb
  simp [σ, vMap, hbW]

/-- Converse section-to-reduction construction: when `G → G ⧸ H` admits continuous local sections
around `1_G H`, every continuous global section `s` of `Q ×_G (G ⧸ H)` cuts out a canonical
principal `H`-subbundle `ReducedFiber s` reducing the structure group of `Q` to `H`. -/
def reductionOfCosetSection (hloc : HasQuotientLocalSectionAtOne H)
    (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b)
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H)))) :
    StructureGroupReduction.{uB, uG, uQ, uQ} H Q :=
  let locChoice := fun b₀ : B ↦ exists_local_reducedSection hloc hs b₀
  let chartAt : B → Trivialization H (π H (ReducedFiber s)) := fun b₀ ↦
    let hW := (locChoice b₀).choose_spec
    reducedTrivOfLocalSection s hW.1 hW.2.2.choose hW.2.2.choose_spec
  let fb : FiberBundle H (ReducedFiber s) :=
    { totalSpaceMk_isInducing' := fun b ↦ by
        have hQ := FiberBundle.totalSpaceMk_isInducing G Q b
        have hsub : Topology.IsInducing (Subtype.val : ReducedFiber s b → Q b) := ⟨rfl⟩
        have htot : Topology.IsInducing (reducedTotalInclusion s) := ⟨rfl⟩
        exact htot.of_comp_iff.mp (hQ.comp hsub)
      trivializationAtlas' := Set.range chartAt
      trivializationAt' := chartAt
      mem_baseSet_trivializationAt' := fun b₀ ↦ (locChoice b₀).choose_spec.2.1
      trivialization_mem_atlas' := fun b₀ ↦ ⟨b₀, rfl⟩ }
  let pb : @PrincipalBundle H B _ _ _ (ReducedFiber s) _ _ fb _ :=
    @TauCeti.PrincipalBundle.mk H B _ _ _ (ReducedFiber s) _ _ fb _ fun e he ↦ by
      rcases he with ⟨⟨b₀, rfl⟩⟩
      refine ⟨fun b _ q h ↦ Subtype.ext ?_⟩
      change division G _ (op (h : G) • q.1) = division G _ q.1 * (h : G)
      exact division_smul_right _ q.1 (h : G)
  { Fiber := ReducedFiber s
    fiberBundle := fb
    principalBundle := pb
    hom := fun _ q ↦ q.1
    isReduction := ⟨fun _ _ _ ↦ rfl, continuous_induced_dom⟩ }

/-- The reduced fiber family of `reductionOfCosetSection hloc s hs` is `ReducedFiber s`. -/
@[simp]
theorem fiber_reductionOfCosetSection (hloc : HasQuotientLocalSectionAtOne H)
    (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b)
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H)))) :
    (reductionOfCosetSection hloc s hs).Fiber = ReducedFiber s := (rfl)

/-- The reduction morphism of `reductionOfCosetSection hloc s hs` is the subspace inclusion
`ReducedFiber s b ↪ Q b` (taking values in `{q : Q b | toEquivariant G s ⟨b, q⟩ = 1_G H}`). -/
@[simp, grind =]
theorem toEquivariant_hom_reductionOfCosetSection (hloc : HasQuotientLocalSectionAtOne H)
    (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b)
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H))))
    (b : B) (q : (reductionOfCosetSection hloc s hs).Fiber b) :
    Bundle.AssociatedBundle.toEquivariant G s ⟨b, (reductionOfCosetSection hloc s hs).hom b q⟩ =
      ((1 : G) : G ⧸ H) := q.2

/-- Total-space range of `(reductionOfCosetSection hloc s hs).hom`: the subspace of `TotalSpace G Q`
cut out by `toEquivariant G s x = 1_G H`. -/
@[simp]
theorem range_hom_reductionOfCosetSection (hloc : HasQuotientLocalSectionAtOne H)
    (s : ∀ b, AssociatedBundle G Q (G ⧸ H) b)
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H)))) :
    (Set.range fun x : TotalSpace H (reductionOfCosetSection hloc s hs).Fiber ↦
      (⟨x.proj, (reductionOfCosetSection hloc s hs).hom x.proj x.2⟩ : TotalSpace G Q)) =
      {x : TotalSpace G Q | Bundle.AssociatedBundle.toEquivariant G s x = ((1 : G) : G ⧸ H)} := by
  ext ⟨b, q⟩
  exact ⟨fun ⟨⟨b', p⟩, h⟩ ↦ by cases h; exact p.2, fun hq ↦ ⟨⟨b, ⟨q, hq⟩⟩, rfl⟩⟩

/-- Structure-group reduction criterion: when `QuotientGroup.mk : G → G ⧸ H` admits continuous
local sections around `1_G H`, a principal `G`-bundle `Q → B` admits a reduction of structure group
to `H` if and only if the homogeneous coset bundle `Q ×_G (G ⧸ H)` admits a continuous global
section. -/
theorem nonempty_structureGroupReduction_iff_exists_coset_section
    (hloc : HasQuotientLocalSectionAtOne H) :
    Nonempty (StructureGroupReduction.{uB, uG, uQ, uQ} H Q) ↔
      ∃ s : ∀ b, AssociatedBundle G Q (G ⧸ H) b,
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G Q (G ⧸ H))) :=
  ⟨fun ⟨R⟩ ↦ ⟨R.cosetSection, R.continuous_cosetSection⟩,
    fun ⟨s, hs⟩ ↦ ⟨reductionOfCosetSection hloc s hs⟩⟩

end ReducedBundleConstruction

end ConverseSectionToReduction

/-! ### Domain-authentic witnesses: trivial vs. Möbius `ℤˣ` and `ℚˣ` bundles -/

section Witnesses

open TauCeti (MobiusCircleBundle mobiusCircleBundleCore
  not_exists_continuous_section_mobiusCircleBundle twoArcCircleCover isOpen_twoArcCircleCover
  twoArcCircleIndexAt mem_twoArcCircleCover_indexAt twoArcOverlapPos twoArcOverlapPos_def
  twoArcOverlapNeg twoArcOverlapNeg_def twoArcCircleCover_inter_eq_union
  isConnected_twoArcCircleCover mobiusCircleCocycle isContinuousGroupCocycle_mobiusCircleCocycle
  mobiusCircleCocycle_of_mem_pos mobiusCircleCocycle_of_mem_neg
  fiberBundleCoreOfGroupCocycle_localTriv_symm_apply)

/-- Every trivial principal `G`-bundle `B × G → B` admits a canonical reduction of structure group
to the trivial subgroup `⊥ ≤ G` via `B × ⊥ ↪ B × G`. -/
def trivialBotReduction (B G : Type*) [TopologicalSpace B] [Group G] [TopologicalSpace G] :
    StructureGroupReduction (⊥ : Subgroup G) (Bundle.Trivial B G) where
  Fiber := Bundle.Trivial B (⊥ : Subgroup G)
  hom _ h := (h : G)
  isReduction := by
    refine ⟨fun _ _ _ ↦ rfl, ?_⟩
    have h1 := (Bundle.Trivial.homeomorphProd B (⊥ : Subgroup G)).continuous
    have h2 := (Bundle.Trivial.homeomorphProd B G).symm.continuous
    exact (h2.comp (h1.fst.prodMk (continuous_subtype_val.comp h1.snd))).congr fun _ ↦ rfl

/-- The reduced fiber family of `trivialBotReduction B G` is `Bundle.Trivial B (⊥ : Subgroup G)`. -/
@[simp]
theorem fiber_trivialBotReduction (B G : Type*) [TopologicalSpace B] [Group G]
    [TopologicalSpace G] :
    (trivialBotReduction B G).Fiber = Bundle.Trivial B (⊥ : Subgroup G) := (rfl)

/-- Every value of `(trivialBotReduction B G).hom` equals `1 : G`. -/
@[simp, grind =]
theorem hom_trivialBotReduction (B G : Type*) [TopologicalSpace B] [Group G] [TopologicalSpace G]
    (b : B) (p : (trivialBotReduction B G).Fiber b) :
    (trivialBotReduction B G).hom b p = 1 := Subtype.prop p

/-- The Möbius principal `ℤˣ`-bundle `MobiusCircleBundle` over `AddCircle (1 : ℝ)` admits **no**
reduction of structure group to the trivial subgroup `⊥ ≤ ℤˣ`. -/
theorem not_nonempty_mobiusCircle_bot_reduction :
    ¬ Nonempty (StructureGroupReduction (⊥ : Subgroup ℤˣ) MobiusCircleBundle) := by
  rintro ⟨R⟩
  apply not_exists_continuous_section_mobiusCircleBundle
  refine ⟨fun b ↦ R.hom b ((FiberBundle.homeomorphAt (⊥ : Subgroup ℤˣ) R.Fiber b).symm 1), ?_⟩
  rw [(FiberBundle.isQuotientMap_proj (⊥ : Subgroup ℤˣ) R.Fiber).continuous_iff]
  refine R.continuous_totalSpace_hom.congr fun x ↦ ?_
  rcases x with ⟨b, p⟩
  let p₀ := (FiberBundle.homeomorphAt (⊥ : Subgroup ℤˣ) R.Fiber b).symm 1
  have hp : p = p₀ := by
    rw [← smul_division (G := (⊥ : Subgroup ℤˣ)) p₀ p,
      Subsingleton.elim (division (⊥ : Subgroup ℤˣ) p₀ p) 1, op_one, one_smul]
  exact congrArg (TotalSpace.mk b) (congrArg (R.hom b) hp)

/-- Continuous group homomorphism `ι : ℤˣ →ₜ* ℚˣ` induced by casting integers to rationals. -/
def intUnitsToRatUnitsHom : ℤˣ →ₜ* ℚˣ where
  toMonoidHom := Units.map (Int.castRingHom ℚ).toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- Coercion to `ℚ` of `intUnitsToRatUnitsHom u` equals the integer cast `((u : ℤ) : ℚ)`. -/
@[simp, grind =]
theorem val_intUnitsToRatUnitsHom (u : ℤˣ) :
    (intUnitsToRatUnitsHom u : ℚ) = ((u : ℤ) : ℚ) := (rfl)

/-- Principal `ℚˣ`-bundle over `AddCircle (1 : ℝ)` obtained by extending `MobiusCircleBundle`
along `intUnitsToRatUnitsHom : ℤˣ →ₜ* ℚˣ`. -/
abbrev MobiusRatPrincipalBundle : AddCircle (1 : ℝ) → Type :=
  ExtendStructureGroup intUnitsToRatUnitsHom MobiusCircleBundle

/-- Genuine reduction of structure group of `MobiusRatPrincipalBundle` to the subgroup
`{±1} = intUnitsToRatUnitsHom.toMonoidHom.range ≤ ℚˣ`. -/
def mobiusRatRangeReduction :
    StructureGroupReduction intUnitsToRatUnitsHom.toMonoidHom.range MobiusRatPrincipalBundle := by
  have hinj : Function.Injective intUnitsToRatUnitsHom := fun u₁ u₂ h ↦
    Units.ext (Int.cast_injective (congrArg Units.val h))
  have hemb : Topology.IsEmbedding intUnitsToRatUnitsHom :=
    (intUnitsToRatUnitsHom.continuous.isClosedEmbedding hinj).isEmbedding
  let eRange : ℤˣ ≃ₜ* MonoidHom.range (intUnitsToRatUnitsHom : ℤˣ →* ℚˣ) :=
    intUnitsToRatUnitsHom.equivRangeOfIsEmbedding hemb
  let φRange : ℤˣ →ₜ* intUnitsToRatUnitsHom.toMonoidHom.range :=
    ⟨eRange.toMulEquiv.toMonoidHom, eRange.continuous⟩
  have hcomp :
      (TauCeti.ContinuousMonoidHom.subgroupSubtype
        intUnitsToRatUnitsHom.toMonoidHom.range).comp φRange = intUnitsToRatUnitsHom := by
    apply DFunLike.ext
    intro u
    change TauCeti.ContinuousMonoidHom.subgroupSubtype
        intUnitsToRatUnitsHom.toMonoidHom.range (eRange u) =
      intUnitsToRatUnitsHom u
    rw [TauCeti.ContinuousMonoidHom.subgroupSubtype_apply]
    exact congrArg Subtype.val (intUnitsToRatUnitsHom.equivRangeOfIsEmbedding_apply hemb u)
  let eqvComp :
      Equiv ℚˣ
        (ExtendStructureGroup
          ((TauCeti.ContinuousMonoidHom.subgroupSubtype
            intUnitsToRatUnitsHom.toMonoidHom.range).comp φRange)
          MobiusCircleBundle)
        MobiusRatPrincipalBundle :=
    equivExtendOfEquivariant _ (etaExtension intUnitsToRatUnitsHom)
      (fun b p u ↦ by rw [etaExtension_op_smul, hcomp])
      (continuous_totalSpace_etaExtension (φ := intUnitsToRatUnitsHom) (P := MobiusCircleBundle))
  exact StructureGroupReduction.ofExtendEquiv
    (ExtendStructureGroup φRange MobiusCircleBundle)
    ((extendCompEquiv
      (TauCeti.ContinuousMonoidHom.subgroupSubtype intUnitsToRatUnitsHom.toMonoidHom.range)
      φRange MobiusCircleBundle).trans eqvComp)

private theorem isPreconnected_const_ratUnits {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℚˣ} (hf : ContinuousOn f s) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  apply Units.ext
  exact (hs.image (fun z ↦ (f z : ℚ)) (Units.continuous_val.comp_continuousOn hf)).subsingleton
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- Although `MobiusRatPrincipalBundle` admits a genuine reduction to `{±1} ≤ ℚˣ`, it is non-trivial
as a principal `ℚˣ`-bundle (it admits no continuous global section). -/
theorem not_exists_continuous_section_mobiusRat :
    ¬ ∃ σ : ∀ b, MobiusRatPrincipalBundle b,
        Continuous fun b ↦ (⟨b, σ b⟩ : TotalSpace ℚˣ MobiusRatPrincipalBundle) := by
  rintro ⟨σ, hσ⟩
  -- Step 1: Extract continuous local trivialization sections `sLoc i` over the two circle arcs.
  let core := mobiusCircleBundleCore
  have hneCore : ∀ x : AddCircle (1 : ℝ), Nonempty (core.Fiber x) :=
    fun x ↦ ⟨(FiberBundle.homeomorphAt ℤˣ MobiusCircleBundle x).symm 1⟩
  let sLoc : Fin 2 → ∀ x, MobiusCircleBundle x := fun i x ↦ (core.localTriv i).symm x 1
  have hsLoc_cont : ∀ i,
      ContinuousOn (fun x ↦ (⟨x, sLoc i x⟩ : TotalSpace ℤˣ MobiusCircleBundle))
        (twoArcCircleCover i) := fun i ↦ by
    refine ((core.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk (continuousOn_const (c := (1 : ℤˣ)))) fun x hx ↦
        (core.localTriv i).mem_target.mpr (by simpa [core] using hx)).congr fun x hx ↦ ?_
    exact (core.localTriv i).mk_symm (by simpa [core] using hx) 1
  -- Step 2: Compare `σ` with `etaExtension ∘ sLoc i` via the division map `k i : U_i → ℚˣ`.
  let k : Fin 2 → AddCircle (1 : ℝ) → ℚˣ := fun i x ↦
    division ℚˣ (etaExtension intUnitsToRatUnitsHom x (sLoc i x)) (σ x)
  have hk_cont : ∀ i, ContinuousOn (k i) (twoArcCircleCover i) := fun i ↦
    ContinuousOn.division (G := ℚˣ) (P := MobiusRatPrincipalBundle) (f := id)
      (p := fun x ↦ etaExtension intUnitsToRatUnitsHom x (sLoc i x)) (q := σ)
      ((continuous_totalSpace_etaExtension (φ := intUnitsToRatUnitsHom)
        (P := MobiusCircleBundle)).comp_continuousOn (hsLoc_cont i))
      hσ.continuousOn
  -- Step 3: Derive the cocycle transition law on the overlap and constancy of `k 0`, `k 1` on arcs.
  have hsLoc_rel : ∀ x ∈ twoArcCircleCover 0 ∩ twoArcCircleCover 1,
      sLoc 0 x = op (mobiusCircleCocycle 0 1 x) • sLoc 1 x := by
    intro x hx
    have hsymm := fiberBundleCoreOfGroupCocycle_localTriv_symm_apply
      twoArcCircleCover mobiusCircleCocycle isContinuousGroupCocycle_mobiusCircleCocycle.mul_eq ℤˣ
      isOpen_twoArcCircleCover twoArcCircleIndexAt mem_twoArcCircleCover_indexAt
      isContinuousGroupCocycle_mobiusCircleCocycle.continuousOn 1 0 ⟨hx.2, hx.1⟩ 1
    have h1 : (⟨x, sLoc 0 x⟩ : TotalSpace ℤˣ MobiusCircleBundle) =
        (core.localTriv 0).toOpenPartialHomeomorph.symm (x, 1) :=
      (core.localTriv 0).mk_symm (by simpa [core] using hx.1) 1
    have hatlas_one : MemTrivializationAtlas (core.localTriv 1) := ⟨⟨1, rfl⟩⟩
    have heq_one : (core.localTriv 1).IsEquivariant := inferInstance
    have h2 : (core.localTriv 1).toOpenPartialHomeomorph.symm
          (x, mobiusCircleCocycle 0 1 x • (1 : ℤˣ)) =
        ⟨x, op (mobiusCircleCocycle 0 1 x) • sLoc 1 x⟩ := by
      have hb_one : x ∈ (core.localTriv 1).baseSet := by simpa [core] using hx.2
      rw [smul_eq_mul, mul_one, (core.localTriv 1).symm_apply_eq_smul hb_one]
      have h3 := (core.localTriv 1).mk_symm hb_one 1
      rw [← h3]
    exact TotalSpace.mk_injective x (h1.trans (hsymm.trans h2))
  let x₁ : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  let x₂ : AddCircle (1 : ℝ) := ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
  have hx₁Pos : x₁ ∈ twoArcOverlapPos := by
    rw [twoArcOverlapPos_def]
    exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hx₂Neg : x₂ ∈ twoArcOverlapNeg := by
    rw [twoArcOverlapNeg_def]
    exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hx₁Inter : x₁ ∈ twoArcCircleCover 0 ∩ twoArcCircleCover 1 := by
    rw [twoArcCircleCover_inter_eq_union]
    exact Or.inl hx₁Pos
  have hx₂Inter : x₂ ∈ twoArcCircleCover 0 ∩ twoArcCircleCover 1 := by
    rw [twoArcCircleCover_inter_eq_union]
    exact Or.inr hx₂Neg
  have h0 : k 0 x₁ = k 0 x₂ :=
    isPreconnected_const_ratUnits (isConnected_twoArcCircleCover 0).isPreconnected (hk_cont 0)
      hx₁Inter.1 hx₂Inter.1
  have h1 : k 1 x₁ = k 1 x₂ :=
    isPreconnected_const_ratUnits (isConnected_twoArcCircleCover 1).isPreconnected (hk_cont 1)
      hx₁Inter.2 hx₂Inter.2
  -- Step 4: Evaluate the transition law on the `+1` and `-1` overlap components to obtain `1 = -1`.
  have hk_rel : ∀ x ∈ twoArcCircleCover 0 ∩ twoArcCircleCover 1,
      k 0 x = (intUnitsToRatUnitsHom (mobiusCircleCocycle 0 1 x))⁻¹ * k 1 x := by
    intro x hx
    change division ℚˣ (etaExtension intUnitsToRatUnitsHom x (sLoc 0 x)) (σ x) =
      (intUnitsToRatUnitsHom (mobiusCircleCocycle 0 1 x))⁻¹ *
        division ℚˣ (etaExtension intUnitsToRatUnitsHom x (sLoc 1 x)) (σ x)
    rw [hsLoc_rel x hx, etaExtension_op_smul, division_smul_left]
  have hr₁ := hk_rel x₁ hx₁Inter
  have hr₂ := hk_rel x₂ hx₂Inter
  rw [mobiusCircleCocycle_of_mem_pos (by decide) hx₁Pos, map_one, inv_one, one_mul] at hr₁
  have hneg_one : (intUnitsToRatUnitsHom (-1))⁻¹ = (-1 : ℚˣ) := by
    apply Units.ext
    norm_num
  rw [mobiusCircleCocycle_of_mem_neg (by decide) hx₂Neg, hneg_one, ← h0, ← h1, ← hr₁] at hr₂
  have hcontra : (1 : ℚˣ) = -1 := mul_right_cancel ((one_mul (k 0 x₁)).trans hr₂)
  exact absurd (congrArg Units.val hcontra) (by norm_num)

end Witnesses

end PaperLib.Bundle.PrincipalBundle
