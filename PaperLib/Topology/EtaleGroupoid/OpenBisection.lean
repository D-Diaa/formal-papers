module

public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.Topology.CategoryTheory.Etale
public import TauCeti.Topology.CategoryTheory.FullSubcategory
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Constructions
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

/-!
# Étale Groupoids, Open Bisections, Bisection Algebra, and Invariant Restrictions

This module develops foundational reusable infrastructure for étale topological groupoids on
`Quiver.Total C` (`TopologicalGroupoid.IsEtaleGroupoid`), their unit locus
(`TopologicalGroupoid.unitSet`), open
bisections (`TopologicalGroupoid.IsBisection`, `TopologicalGroupoid.IsOpenBisection`) and associated
open partial
homeomorphisms (`TopologicalGroupoid.IsOpenBisection.toOpenPartialHomeomorph`), the inverse-monoid
algebra
of bisections (`invArrows`, `mulArrows`, `powArrows`), and invariant
subsets (`TopologicalGroupoid.IsInvariant`) with étale and locally compact full-subcategory
restrictions.

## Main declarations

* `TopologicalGroupoid.IsEtaleGroupoid`, `TopologicalGroupoid.isEtaleGroupoid_iff`,
  `TopologicalGroupoid.IsEtaleGroupoid.isLocalHomeomorph_target`,
  `TopologicalGroupoid.IsEtaleGroupoid.isOpenMap_source`,
  `TopologicalGroupoid.IsEtaleGroupoid.isOpenMap_target`: étale topological groupoid mixin and basic
  maps.
* `TopologicalGroupoid.unitSet`, `TopologicalGroupoid.mem_unitSet_iff`,
  `TopologicalGroupoid.isOpen_unitSet`,
  `TopologicalGroupoid.isClosed_unitSet`, `TopologicalGroupoid.isClopen_unitSet`: the unit space
  inside `Quiver.Total C`.
* `TopologicalGroupoid.IsBisection`, `TopologicalGroupoid.IsOpenBisection`,
  `TopologicalGroupoid.IsOpenBisection.inter`,
  `TopologicalGroupoid.IsOpenBisection.sdiff_unitSet`,
  `TopologicalGroupoid.exists_isOpenBisection_mem_nhds`,
  `TopologicalGroupoid.exists_isOpenBisection_mem_subset`,
  `TopologicalGroupoid.IsOpenBisection.toOpenPartialHomeomorph`:
  bisections, existence near any arrow, and induced open partial homeomorphisms on objects.
* `invArrows`, `mulArrows`, `powArrows`,
  `TopologicalGroupoid.IsOpenBisection.invArrows`, `TopologicalGroupoid.IsOpenBisection.mulArrows`,
  `TopologicalGroupoid.IsOpenBisection.powArrows`, `TopologicalGroupoid.pow_mem_powArrows`,
  `TopologicalGroupoid.exists_isOpen_powArrows_subset`: inversion, multiplication, powers, and
  endpoint
  iterates on bisections.
* `TopologicalGroupoid.IsInvariant`, `TopologicalGroupoid.IsInvariant.isClosedUnderIsomorphisms`,
  `TopologicalGroupoid.isEtaleGroupoid_fullSubcategory_of_isOpen`,
  `TopologicalGroupoid.isEtaleGroupoid_fullSubcategory_of_isInvariant`,
  `TopologicalGroupoid.locallyCompactSpace_total_fullSubcategory_of_isOpen`,
  `TopologicalGroupoid.locallyCompactSpace_total_fullSubcategory_of_isClosed`: invariant subsets and
  full
  restrictions.
-/

@[expose] public section

open CategoryTheory Filter Set Topology

open TauCeti

namespace TopologicalGroupoid

section EtaleGroupoid

/-- An étale topological groupoid: a topological groupoid whose source map
`Quiver.Total.left : Quiver.Total C → C` is a local homeomorphism. -/
class IsEtaleGroupoid (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Prop extends IsTopologicalGroupoid C where
  /-- The source map `Quiver.Total.left : Quiver.Total C → C` is a local homeomorphism. -/
  isLocalHomeomorph_source : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)

/-- Explicit characterization of `TopologicalGroupoid.IsEtaleGroupoid`. -/
@[simp, grind =]
theorem isEtaleGroupoid_iff (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    IsEtaleGroupoid C ↔
      IsTopologicalGroupoid C ∧ IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C) :=
  ⟨fun h ↦ ⟨h.toIsTopologicalGroupoid, h.isLocalHomeomorph_source⟩, fun ⟨_, hs⟩ ↦ ⟨hs⟩⟩

namespace IsEtaleGroupoid

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]

/-- In an étale groupoid, the target map `Quiver.Total.right : Quiver.Total C → C` is also a
local homeomorphism, since inversion is a homeomorphism exchanging source and target. -/
theorem isLocalHomeomorph_target :
    IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) :=
  (IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target C).mp isLocalHomeomorph_source

/-- In an étale groupoid, the source map is an open map. -/
theorem isOpenMap_source : IsOpenMap (Quiver.Total.left : Quiver.Total C → C) :=
  isLocalHomeomorph_source.isOpenMap

/-- In an étale groupoid, the target map is an open map. -/
theorem isOpenMap_target : IsOpenMap (Quiver.Total.right : Quiver.Total C → C) :=
  (isLocalHomeomorph_target (C := C)).isOpenMap

end IsEtaleGroupoid

/-- The unit groupoid `Discrete X` on any topological space is étale. -/
instance UnitGroupoid.instIsEtaleGroupoid (X : Type*) [TopologicalSpace X] :
    IsEtaleGroupoid (Discrete X) where
  isLocalHomeomorph_source := by
    let e : Quiver.Total (Discrete X) ≃ₜ Discrete X :=
      (UnitGroupoid.arrowHomeomorph X).trans (UnitGroupoid.objectHomeomorph X).symm
    have he : (e : Quiver.Total (Discrete X) → Discrete X) = Quiver.Total.left := by
      ext a
      simp [e]
    exact he ▸ e.isLocalHomeomorph

/-- The one-object groupoid of a discrete topological group is étale. -/
instance OneObjectGroupoid.instIsEtaleGroupoid (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] : IsEtaleGroupoid (SingleObj G) where
  isLocalHomeomorph_source := by
    have : DiscreteTopology (Quiver.Total (SingleObj G)) :=
      (OneObjectGroupoid.arrowHomeomorph G).isEmbedding.discreteTopology
    exact (IsCoveringMap.of_discreteTopology _).isLocalHomeomorph

/-- The action groupoid of a discrete group acting continuously on a space is étale. -/
instance ActionGroupoid.instIsEtaleGroupoid (G X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology G] [IsTopologicalGroup G]
    [ContinuousSMul G X] : IsEtaleGroupoid (ActionCategory G X) where
  isLocalHomeomorph_source := ActionGroupoid.isLocalHomeomorph_source G X

end EtaleGroupoid

section UnitSet

/-- The unit locus `G^{(0)}` of identity arrows inside `Quiver.Total C`. -/
def unitSet (C : Type*) [Category C] : Set (Quiver.Total C) :=
  Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)

/-- Definitional unfolding of `TopologicalGroupoid.unitSet`. -/
theorem unitSet_def (C : Type*) [Category C] :
    unitSet C = Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) :=
  rfl

/-- An arrow belongs to `unitSet C` if and only if it equals the identity arrow at its source. -/
@[simp, grind =]
theorem mem_unitSet_iff {C : Type*} [Category C] {a : Quiver.Total C} :
    a ∈ unitSet C ↔ a = ⟨a.left, a.left, 𝟙 a.left⟩ := by
  refine ⟨?_, fun ha ↦ ⟨a.left, ha.symm⟩⟩
  rintro ⟨x, rfl⟩
  rfl

/-- An endomorphism `⟨x, x, f⟩` belongs to `unitSet C` if and only if `f = 𝟙 x`. -/
theorem mk_mem_unitSet_iff {C : Type*} [Category C] {x : C} {f : x ⟶ x} :
    (⟨x, x, f⟩ : Quiver.Total C) ∈ unitSet C ↔ f = 𝟙 x := by
  simp [Quiver.Total.mk.injEq]

/-- Every identity arrow `⟨x, x, 𝟙 x⟩` belongs to `unitSet C`. -/
theorem unit_mem_unitSet {C : Type*} [Category C] (x : C) :
    (⟨x, x, 𝟙 x⟩ : Quiver.Total C) ∈ unitSet C :=
  ⟨x, rfl⟩

/-- In an étale groupoid, the unit locus `unitSet C` is open in `Quiver.Total C`. -/
theorem isOpen_unitSet {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsOpen (unitSet C) :=
  TauCeti.isOpen_range_unit IsTopologicalGroupoid.continuous_unit
    IsEtaleGroupoid.isLocalHomeomorph_source

/-- In a topological groupoid with Hausdorff arrow space, `unitSet C` is closed. -/
theorem isClosed_unitSet {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] :
    IsClosed (unitSet C) :=
  TauCeti.isClosed_range_unit IsTopologicalGroupoid.continuous_unit
    IsTopologicalGroupoid.continuous_source

/-- In an étale groupoid with Hausdorff arrow space, `unitSet C` is clopen. -/
theorem isClopen_unitSet {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)] :
    IsClopen (unitSet C) :=
  ⟨isClosed_unitSet, isOpen_unitSet⟩

end UnitSet

section Bisection

/-- A subset `B ⊆ Quiver.Total C` is a bisection if both the source map and the target map are
injective on `B`. -/
def IsBisection {C : Type*} [Quiver C] (B : Set (Quiver.Total C)) : Prop :=
  Set.InjOn Quiver.Total.left B ∧ Set.InjOn Quiver.Total.right B

/-- Definitional unfolding of `TopologicalGroupoid.IsBisection`. -/
theorem isBisection_def {C : Type*} [Quiver C] (B : Set (Quiver.Total C)) :
    IsBisection B = (Set.InjOn Quiver.Total.left B ∧ Set.InjOn Quiver.Total.right B) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsBisection`. -/
@[simp, grind =]
theorem isBisection_iff {C : Type*} [Quiver C] {B : Set (Quiver.Total C)} :
    IsBisection B ↔ Set.InjOn Quiver.Total.left B ∧ Set.InjOn Quiver.Total.right B :=
  Iff.rfl

/-- A bisection has injective source restriction. -/
theorem IsBisection.injOn_left {C : Type*} [Quiver C] {B : Set (Quiver.Total C)}
    (hB : IsBisection B) : Set.InjOn Quiver.Total.left B :=
  hB.1

/-- A bisection has injective target restriction. -/
theorem IsBisection.injOn_right {C : Type*} [Quiver C] {B : Set (Quiver.Total C)}
    (hB : IsBisection B) : Set.InjOn Quiver.Total.right B :=
  hB.2

/-- Any subset of a bisection is a bisection. -/
theorem IsBisection.mono {C : Type*} [Quiver C] {A B : Set (Quiver.Total C)}
    (hAB : A ⊆ B) (hB : IsBisection B) : IsBisection A :=
  ⟨hB.1.mono hAB, hB.2.mono hAB⟩

/-- The unit locus `unitSet C` is a bisection. -/
theorem isBisection_unitSet {C : Type*} [Category C] : IsBisection (unitSet C) := by
  refine ⟨fun a ha b hb h ↦ ?_, fun a ha b hb h ↦ ?_⟩ <;>
    obtain ⟨x, rfl⟩ := ha <;> obtain ⟨y, rfl⟩ := hb <;>
    simp only at h <;> subst h <;> rfl

/-- An open bisection is an open subset of `Quiver.Total C` that is a bisection. -/
def IsOpenBisection {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    (B : Set (Quiver.Total C)) : Prop :=
  IsOpen B ∧ IsBisection B

/-- Definitional unfolding of `TopologicalGroupoid.IsOpenBisection`. -/
theorem isOpenBisection_def {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    (B : Set (Quiver.Total C)) : IsOpenBisection B = (IsOpen B ∧ IsBisection B) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsOpenBisection`. -/
@[simp, grind =]
theorem isOpenBisection_iff {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    {B : Set (Quiver.Total C)} : IsOpenBisection B ↔ IsOpen B ∧ IsBisection B :=
  Iff.rfl

/-- An open bisection is open. -/
theorem IsOpenBisection.isOpen {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) : IsOpen B :=
  hB.1

/-- An open bisection is a bisection. -/
theorem IsOpenBisection.isBisection {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) : IsBisection B :=
  hB.2

/-- In an étale groupoid, `unitSet C` is an open bisection. -/
theorem isOpenBisection_unitSet {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsOpenBisection (unitSet C) :=
  ⟨isOpen_unitSet, isBisection_unitSet⟩

/-- The intersection of two open bisections is an open bisection. -/
theorem IsOpenBisection.inter {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    {A B : Set (Quiver.Total C)} (hA : IsOpenBisection A) (hB : IsOpenBisection B) :
    IsOpenBisection (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.mono Set.inter_subset_left⟩

/-- Intersecting an open bisection with an open set produces an open bisection. -/
theorem IsOpenBisection.inter_isOpen {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    {B U : Set (Quiver.Total C)} (hB : IsOpenBisection B) (hU : IsOpen U) :
    IsOpenBisection (B ∩ U) :=
  ⟨hB.1.inter hU, hB.2.mono Set.inter_subset_left⟩

/-- Removing `unitSet C` from an open bisection leaves an open bisection when `Quiver.Total C`
is Hausdorff. -/
theorem IsOpenBisection.sdiff_unitSet {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    [T2Space (Quiver.Total C)] {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    IsOpenBisection (B \ unitSet C) :=
  ⟨hB.1.sdiff isClosed_unitSet, hB.2.mono Set.sdiff_subset⟩

/-- In an étale groupoid, every neighborhood of an arrow contains an open bisection containing
that arrow. -/
theorem exists_isOpenBisection_mem_nhds {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {a : Quiver.Total C} {U : Set (Quiver.Total C)} (hU : U ∈ 𝓝 a) :
    ∃ B : Set (Quiver.Total C), IsOpenBisection B ∧ a ∈ B ∧ B ⊆ U := by
  obtain ⟨S, hS, hinjS⟩ :=
    isLocallyInjective_iff_nhds.mp IsEtaleGroupoid.isLocalHomeomorph_source.isLocallyInjective a
  obtain ⟨T, hT, hinjT⟩ := isLocallyInjective_iff_nhds.mp
    (IsEtaleGroupoid.isLocalHomeomorph_target (C := C)).isLocallyInjective a
  obtain ⟨B, hBU, hBopen, haB⟩ := mem_nhds_iff.mp (Filter.inter_mem hU (Filter.inter_mem hS hT))
  exact ⟨B, ⟨hBopen, hinjS.mono (fun _ hb ↦ (hBU hb).2.1),
    hinjT.mono (fun _ hb ↦ (hBU hb).2.2)⟩, haB, fun _ hb ↦ (hBU hb).1⟩

/-- In an étale groupoid, every open set containing an arrow contains an open bisection containing
that arrow. -/
theorem exists_isOpenBisection_mem_subset {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {a : Quiver.Total C} {U : Set (Quiver.Total C)} (hU : IsOpen U) (ha : a ∈ U) :
    ∃ B : Set (Quiver.Total C), IsOpenBisection B ∧ a ∈ B ∧ B ⊆ U :=
  exists_isOpenBisection_mem_nhds (hU.mem_nhds ha)

/-- Restricting the source map to an open bisection `B` gives an open embedding `B → C`. -/
theorem IsOpenBisection.isOpenEmbedding_domRestrict_left {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    IsOpenEmbedding (B.domRestrict Quiver.Total.left) :=
  .of_continuous_injective_isOpenMap
    (IsTopologicalGroupoid.continuous_source.comp continuous_subtype_val)
    (fun a b h ↦ Subtype.ext (hB.2.1 a.2 b.2 h))
    (IsEtaleGroupoid.isOpenMap_source.comp hB.1.isOpenEmbedding_subtypeVal.isOpenMap)

/-- Restricting the target map to an open bisection `B` gives an open embedding `B → C`. -/
theorem IsOpenBisection.isOpenEmbedding_domRestrict_right {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    IsOpenEmbedding (B.domRestrict Quiver.Total.right) :=
  .of_continuous_injective_isOpenMap
    (IsTopologicalGroupoid.continuous_target.comp continuous_subtype_val)
    (fun a b h ↦ Subtype.ext (hB.2.2 a.2 b.2 h))
    ((IsEtaleGroupoid.isOpenMap_target (C := C)).comp hB.1.isOpenEmbedding_subtypeVal.isOpenMap)

/-- The open partial homeomorphism on objects induced by an open bisection `B` in an étale
groupoid, mapping `a.left ↦ a.right` for `a ∈ B` with source `Quiver.Total.left '' B` and target
`Quiver.Total.right '' B`. -/
noncomputable def IsOpenBisection.toOpenPartialHomeomorph {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) : OpenPartialHomeomorph C C where
  toFun x := by classical exact if h : x ∈ Quiver.Total.left '' B then h.choose.right else x
  invFun y := by classical exact if h : y ∈ Quiver.Total.right '' B then h.choose.left else y
  source := Quiver.Total.left '' B
  target := Quiver.Total.right '' B
  map_source' x hx := by
    classical
    rw [dite_eq_left hx]
    exact ⟨hx.choose, hx.choose_spec.1, rfl⟩
  map_target' y hy := by
    classical
    rw [dite_eq_left hy]
    exact ⟨hy.choose, hy.choose_spec.1, rfl⟩
  left_inv' x hx := by
    classical
    rw [dite_eq_left hx]
    have hy : hx.choose.right ∈ Quiver.Total.right '' B :=
      ⟨hx.choose, hx.choose_spec.1, rfl⟩
    rw [dite_eq_left hy]
    have heq := hB.2.2 hy.choose_spec.1 hx.choose_spec.1 hy.choose_spec.2
    exact (congrArg Quiver.Total.left heq).trans hx.choose_spec.2
  right_inv' y hy := by
    classical
    rw [dite_eq_left hy]
    have hx : hy.choose.left ∈ Quiver.Total.left '' B :=
      ⟨hy.choose, hy.choose_spec.1, rfl⟩
    rw [dite_eq_left hx]
    have heq := hB.2.1 hx.choose_spec.1 hy.choose_spec.1 hx.choose_spec.2
    exact (congrArg Quiver.Total.right heq).trans hy.choose_spec.2
  open_source := by
    simpa only [Set.range_domRestrict] using hB.isOpenEmbedding_domRestrict_left.isOpen_range
  open_target := by
    simpa only [Set.range_domRestrict] using hB.isOpenEmbedding_domRestrict_right.isOpen_range
  continuousOn_toFun := by
    classical
    have hsB := hB.isOpenEmbedding_domRestrict_left
    let eL : B ≃ₜ Set.range (B.domRestrict Quiver.Total.left) := hsB.toIsEmbedding.toHomeomorph
    let toR : (Quiver.Total.left '' B) → Set.range (B.domRestrict Quiver.Total.left) :=
      fun x ↦ ⟨x.1, (Set.range_domRestrict Quiver.Total.left B).symm ▸ x.2⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun x : Quiver.Total.left '' B ↦ (eL.symm (toR x)).1.right := by
      refine IsTopologicalGroupoid.continuous_target.comp ?_
      exact continuous_subtype_val.comp
        (eL.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    refine hcont.congr fun x ↦ ?_
    have hleft : (eL.symm (toR x)).1.left = x.1 :=
      congrArg Subtype.val (eL.apply_symm_apply (toR x))
    simp only [Set.domRestrict_apply, dite_eq_left x.2]
    exact congrArg Quiver.Total.right
      (hB.2.1 (eL.symm (toR x)).2 x.2.choose_spec.1 (hleft.trans x.2.choose_spec.2.symm))
  continuousOn_invFun := by
    classical
    have htB := hB.isOpenEmbedding_domRestrict_right
    let eR : B ≃ₜ Set.range (B.domRestrict Quiver.Total.right) := htB.toIsEmbedding.toHomeomorph
    let toR : (Quiver.Total.right '' B) → Set.range (B.domRestrict Quiver.Total.right) :=
      fun y ↦ ⟨y.1, (Set.range_domRestrict Quiver.Total.right B).symm ▸ y.2⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun y : Quiver.Total.right '' B ↦ (eR.symm (toR y)).1.left := by
      refine IsTopologicalGroupoid.continuous_source.comp ?_
      exact continuous_subtype_val.comp
        (eR.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    refine hcont.congr fun y ↦ ?_
    have hright : (eR.symm (toR y)).1.right = y.1 :=
      congrArg Subtype.val (eR.apply_symm_apply (toR y))
    simp only [Set.domRestrict_apply, dite_eq_left y.2]
    exact congrArg Quiver.Total.left
      (hB.2.2 (eR.symm (toR y)).2 y.2.choose_spec.1 (hright.trans y.2.choose_spec.2.symm))

/-- The source of `hB.toOpenPartialHomeomorph` is the image of `B` under the source map. -/
@[simp, grind =]
theorem IsOpenBisection.toOpenPartialHomeomorph_source {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    hB.toOpenPartialHomeomorph.source = Quiver.Total.left '' B :=
  rfl

/-- The target of `hB.toOpenPartialHomeomorph` is the image of `B` under the target map. -/
@[simp, grind =]
theorem IsOpenBisection.toOpenPartialHomeomorph_target {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    hB.toOpenPartialHomeomorph.target = Quiver.Total.right '' B :=
  rfl

/-- For any arrow `a ∈ B`, `hB.toOpenPartialHomeomorph` sends `a.left` to `a.right`. -/
@[simp]
theorem IsOpenBisection.toOpenPartialHomeomorph_apply {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {a : Quiver.Total C} (ha : a ∈ B) :
    hB.toOpenPartialHomeomorph a.left = a.right := by
  classical
  have hx : a.left ∈ Quiver.Total.left '' B := ⟨a, ha, rfl⟩
  change (if h : a.left ∈ Quiver.Total.left '' B then h.choose.right else a.left) = a.right
  rw [dite_eq_left hx]
  exact congrArg Quiver.Total.right (hB.2.1 hx.choose_spec.1 ha hx.choose_spec.2)

/-- For any arrow `a ∈ B`, `hB.toOpenPartialHomeomorph.symm` sends `a.right` to `a.left`. -/
@[simp]
theorem IsOpenBisection.toOpenPartialHomeomorph_symm_apply {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {a : Quiver.Total C} (ha : a ∈ B) :
    hB.toOpenPartialHomeomorph.symm a.right = a.left := by
  classical
  have hy : a.right ∈ Quiver.Total.right '' B := ⟨a, ha, rfl⟩
  change (if h : a.right ∈ Quiver.Total.right '' B then h.choose.left else a.right) = a.left
  rw [dite_eq_left hy]
  exact congrArg Quiver.Total.left (hB.2.2 hy.choose_spec.1 ha hy.choose_spec.2)

/-- Explicit endpoint evaluation of `IsOpenBisection.toOpenPartialHomeomorph` on `⟨x, y, f⟩ ∈ B`. -/
theorem IsOpenBisection.toOpenPartialHomeomorph_apply_mk {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {x y : C} {f : x ⟶ y}
    (ha : (⟨x, y, f⟩ : Quiver.Total C) ∈ B) :
    hB.toOpenPartialHomeomorph x = y :=
  hB.toOpenPartialHomeomorph_apply ha

/-- Explicit inverse endpoint evaluation of `IsOpenBisection.toOpenPartialHomeomorph` on
`⟨x, y, f⟩ ∈ B`. -/
theorem IsOpenBisection.toOpenPartialHomeomorph_symm_apply_mk {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {x y : C} {f : x ⟶ y}
    (ha : (⟨x, y, f⟩ : Quiver.Total C) ∈ B) :
    hB.toOpenPartialHomeomorph.symm y = x :=
  hB.toOpenPartialHomeomorph_symm_apply ha

/-- The homeomorphism `B ≃ₜ (Quiver.Total.left '' B)` induced by the source map on an open
bisection `B`. -/
noncomputable def IsOpenBisection.sourceHomeomorph {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) : B ≃ₜ (Quiver.Total.left '' B) :=
  hB.isOpenEmbedding_domRestrict_left.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Set.range_domRestrict Quiver.Total.left B))

/-- Forward evaluation of `IsOpenBisection.sourceHomeomorph` extracts the source object. -/
@[simp, grind =] theorem IsOpenBisection.sourceHomeomorph_apply {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) (a : B) :
    (hB.sourceHomeomorph a : C) = a.1.left := rfl

/-- Left endpoint identity for the inverse of `IsOpenBisection.sourceHomeomorph`. -/
@[simp, grind =] theorem IsOpenBisection.sourceHomeomorph_symm_left {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) (x : Quiver.Total.left '' B) :
    (hB.sourceHomeomorph.symm x).1.left = x.1 :=
  congrArg Subtype.val (hB.sourceHomeomorph.apply_symm_apply x)

/-- Inverse evaluation of `IsOpenBisection.sourceHomeomorph` recovers any arrow `a ∈ B` from its
source object. -/
theorem IsOpenBisection.sourceHomeomorph_symm_eq {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {a : Quiver.Total C} (ha : a ∈ B)
    (hx : a.left ∈ Quiver.Total.left '' B) : (hB.sourceHomeomorph.symm ⟨a.left, hx⟩).1 = a :=
  hB.2.1 (hB.sourceHomeomorph.symm ⟨a.left, hx⟩).2 ha (hB.sourceHomeomorph_symm_left ⟨a.left, hx⟩)

/-- The homeomorphism `B ≃ₜ (Quiver.Total.right '' B)` induced by the target map on an open
bisection `B`. -/
noncomputable def IsOpenBisection.targetHomeomorph {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) : B ≃ₜ (Quiver.Total.right '' B) :=
  hB.isOpenEmbedding_domRestrict_right.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Set.range_domRestrict Quiver.Total.right B))

/-- Forward evaluation of `IsOpenBisection.targetHomeomorph` extracts the target object. -/
@[simp, grind =] theorem IsOpenBisection.targetHomeomorph_apply {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) (a : B) :
    (hB.targetHomeomorph a : C) = a.1.right := rfl

/-- Right endpoint identity for the inverse of `IsOpenBisection.targetHomeomorph`. -/
@[simp, grind =] theorem IsOpenBisection.targetHomeomorph_symm_right {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) (y : Quiver.Total.right '' B) :
    (hB.targetHomeomorph.symm y).1.right = y.1 :=
  congrArg Subtype.val (hB.targetHomeomorph.apply_symm_apply y)

/-- Inverse evaluation of `IsOpenBisection.targetHomeomorph` recovers any arrow `a ∈ B` from its
target object. -/
theorem IsOpenBisection.targetHomeomorph_symm_eq {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {a : Quiver.Total C} (ha : a ∈ B)
    (hy : a.right ∈ Quiver.Total.right '' B) : (hB.targetHomeomorph.symm ⟨a.right, hy⟩).1 = a :=
  hB.2.2 (hB.targetHomeomorph.symm ⟨a.right, hy⟩).2 ha
    (hB.targetHomeomorph_symm_right ⟨a.right, hy⟩)

end Bisection

section BisectionAlgebra

/-- Pointwise inversion of a set of total arrows. -/
noncomputable def invArrows {C : Type*} [Category C] [IsGroupoid C] (B : Set (Quiver.Total C)) :
    Set (Quiver.Total C) :=
  (fun a : Quiver.Total C ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)) '' B

/-- Definitional unfolding of `invArrows`. -/
theorem invArrows_def {C : Type*} [Category C] [IsGroupoid C] (B : Set (Quiver.Total C)) :
    invArrows B = (fun a : Quiver.Total C ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)) '' B :=
  rfl

/-- An arrow belongs to `invArrows B` if and only if its inverse belongs to `B`. -/
@[simp, grind =]
theorem mem_invArrows_iff {C : Type*} [Category C] [IsGroupoid C]
    {B : Set (Quiver.Total C)} {c : Quiver.Total C} :
    c ∈ invArrows B ↔ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C) ∈ B := by
  refine ⟨?_, fun hc ↦ ⟨⟨c.right, c.left, inv c.hom⟩, hc, by cases c; simp⟩⟩
  rintro ⟨a, ha, rfl⟩
  simpa using ha

/-- Pointwise inversion is an involution on sets of total arrows. -/
@[simp]
theorem invArrows_invArrows {C : Type*} [Category C] [IsGroupoid C]
    (B : Set (Quiver.Total C)) : invArrows (invArrows B) = B := by
  ext c
  simp [mem_invArrows_iff]

/-- Pointwise inversion fixes `unitSet C`. -/
@[simp]
theorem invArrows_unitSet {C : Type*} [Category C] [IsGroupoid C] :
    invArrows (unitSet C) = unitSet C := by
  ext c
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [mem_invArrows_iff, mem_unitSet_iff] at hc
    obtain ⟨x, y, f⟩ := c
    simp only [Quiver.Total.mk.injEq] at hc
    obtain ⟨_, hxy, hf⟩ := hc
    subst hxy
    have hf' : inv f = 𝟙 x := eq_of_heq hf
    have hfx : f = 𝟙 x := by simpa using congrArg (fun g : x ⟶ x ↦ inv g) hf'
    subst hfx
    exact unit_mem_unitSet x
  · rw [mem_unitSet_iff] at hc
    rw [mem_invArrows_iff, hc]
    simp

/-- The source image of `invArrows B` equals the target image of `B`. -/
theorem left_image_invArrows {C : Type*} [Category C] [IsGroupoid C]
    (B : Set (Quiver.Total C)) : Quiver.Total.left '' invArrows B = Quiver.Total.right '' B := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c.right, c.left, inv c.hom⟩, mem_invArrows_iff.mp hc, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a.right, a.left, inv a.hom⟩, mem_invArrows_iff.mpr (by simpa using ha), rfl⟩

/-- The target image of `invArrows B` equals the source image of `B`. -/
theorem right_image_invArrows {C : Type*} [Category C] [IsGroupoid C]
    (B : Set (Quiver.Total C)) : Quiver.Total.right '' invArrows B = Quiver.Total.left '' B :=
  (left_image_invArrows (invArrows B)).symm.trans (by rw [invArrows_invArrows])

/-- Pointwise inversion is monotone. -/
theorem invArrows_mono {C : Type*} [Category C] [IsGroupoid C]
    {A B : Set (Quiver.Total C)} (hAB : A ⊆ B) : invArrows A ⊆ invArrows B :=
  fun _ hc ↦ mem_invArrows_iff.mpr (hAB (mem_invArrows_iff.mp hc))

/-- Inversion preserves bisections. -/
theorem IsBisection.invArrows {C : Type*} [Category C] [IsGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsBisection B) : IsBisection (invArrows B) := by
  refine ⟨fun c₁ hc₁ c₂ hc₂ h ↦ ?_, fun c₁ hc₁ c₂ hc₂ h ↦ ?_⟩
  · have h1 := hB.2 (mem_invArrows_iff.mp hc₁) (mem_invArrows_iff.mp hc₂) h
    obtain ⟨x₁, y₁, f₁⟩ := c₁
    obtain ⟨x₂, y₂, f₂⟩ := c₂
    simp only [Quiver.Total.mk.injEq] at h1
    obtain ⟨rfl, rfl, hf⟩ := h1
    have hf' : f₁ = f₂ := by
      simpa using congrArg (fun g : y₁ ⟶ x₁ ↦ inv g) (eq_of_heq hf)
    subst hf'
    rfl
  · have h1 := hB.1 (mem_invArrows_iff.mp hc₁) (mem_invArrows_iff.mp hc₂) h
    obtain ⟨x₁, y₁, f₁⟩ := c₁
    obtain ⟨x₂, y₂, f₂⟩ := c₂
    simp only [Quiver.Total.mk.injEq] at h1
    obtain ⟨rfl, rfl, hf⟩ := h1
    have hf' : f₁ = f₂ := by
      simpa using congrArg (fun g : y₁ ⟶ x₁ ↦ inv g) (eq_of_heq hf)
    subst hf'
    rfl

/-- Inversion preserves open bisections in any topological groupoid. -/
theorem IsOpenBisection.invArrows {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    IsOpenBisection (TopologicalGroupoid.invArrows B) :=
  ⟨by
    have hpre :
        TopologicalGroupoid.invArrows B = (IsTopologicalGroupoid.inverseHomeomorph C) ⁻¹' B := by
      ext c
      simp [mem_invArrows_iff]
    rw [hpre]
    exact hB.1.preimage (IsTopologicalGroupoid.inverseHomeomorph C).continuous,
    hB.2.invArrows⟩

/-- Pointwise composition of sets of total arrows (traversing `A` first, then `B`). -/
def mulArrows {C : Type*} [Category C] (A B : Set (Quiver.Total C)) : Set (Quiver.Total C) :=
  {c | ∃ a ∈ A, ∃ b ∈ B, ∃ h : a.right = b.left, a.comp b h = c}

/-- Definitional unfolding of `mulArrows`. -/
theorem mulArrows_def {C : Type*} [Category C] (A B : Set (Quiver.Total C)) :
    mulArrows A B = {c | ∃ a ∈ A, ∃ b ∈ B, ∃ h : a.right = b.left, a.comp b h = c} :=
  rfl

/-- Membership characterization for `mulArrows`. -/
@[simp, grind =]
theorem mem_mulArrows_iff {C : Type*} [Category C] {A B : Set (Quiver.Total C)}
    {c : Quiver.Total C} :
    c ∈ mulArrows A B ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ h : a.right = b.left, a.comp b h = c :=
  Iff.rfl

/-- A composite `a.comp b h` of `a ∈ A` and `b ∈ B` belongs to `mulArrows A B`. -/
theorem comp_mem_mulArrows {C : Type*} [Category C] {A B : Set (Quiver.Total C)}
    {a b : Quiver.Total C} (ha : a ∈ A) (hb : b ∈ B) (h : a.right = b.left) :
    a.comp b h ∈ mulArrows A B :=
  ⟨a, ha, b, hb, h, rfl⟩

/-- `unitSet C` is a right identity for `mulArrows`. -/
@[simp]
theorem mulArrows_unitSet {C : Type*} [Category C] (B : Set (Quiver.Total C)) :
    mulArrows B (unitSet C) = B := by
  ext c
  refine ⟨?_, fun hc ↦ ⟨c, hc, ⟨c.right, c.right, 𝟙 c.right⟩, unit_mem_unitSet c.right, rfl,
    by cases c; simp⟩⟩
  rintro ⟨⟨a₁, a₂, f⟩, ha, b, hb, h, rfl⟩
  obtain ⟨x, rfl⟩ := hb
  dsimp only at h
  subst h
  simpa [Quiver.Total.comp_def] using ha

/-- `unitSet C` is a left identity for `mulArrows`. -/
@[simp]
theorem unitSet_mulArrows {C : Type*} [Category C] (B : Set (Quiver.Total C)) :
    mulArrows (unitSet C) B = B := by
  ext c
  refine ⟨?_, fun hc ↦ ⟨⟨c.left, c.left, 𝟙 c.left⟩, unit_mem_unitSet c.left, c, hc, rfl,
    by cases c; simp⟩⟩
  rintro ⟨a, ha, ⟨b₁, b₂, g⟩, hb, h, rfl⟩
  obtain ⟨x, rfl⟩ := ha
  dsimp only at h
  subst h
  simpa [Quiver.Total.comp_def] using hb

/-- `mulArrows` is monotone in both arguments. -/
theorem mulArrows_mono {C : Type*} [Category C] {A A' B B' : Set (Quiver.Total C)}
    (hA : A ⊆ A') (hB : B ⊆ B') : mulArrows A B ⊆ mulArrows A' B' := by
  rintro c ⟨a, ha, b, hb, h, rfl⟩
  exact ⟨a, hA ha, b, hB hb, h, rfl⟩

/-- Associativity of `mulArrows`. -/
theorem mulArrows_assoc {C : Type*} [Category C] (A B D : Set (Quiver.Total C)) :
    mulArrows (mulArrows A B) D = mulArrows A (mulArrows B D) := by
  ext x
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, hab, rfl⟩, d, hd, hbd, rfl⟩
    have hbd' : b.right = d.left := by simpa using hbd
    refine ⟨a, ha, b.comp d hbd', ⟨b, hb, d, hd, hbd', rfl⟩, by simpa using hab, ?_⟩
    cases a; cases b; cases d
    dsimp only at hab hbd'
    subst hab hbd'
    simp [Quiver.Total.comp_def]
  · rintro ⟨a, ha, bd, ⟨b, hb, d, hd, hbd, rfl⟩, hab, rfl⟩
    have hab' : a.right = b.left := by simpa using hab
    refine ⟨a.comp b hab', ⟨a, ha, b, hb, hab', rfl⟩, d, hd, by simpa using hbd, ?_⟩
    cases a; cases b; cases d
    dsimp only at hab' hbd
    subst hab' hbd
    simp [Quiver.Total.comp_def]

/-- The product of two bisections is a bisection. -/
theorem IsBisection.mulArrows {C : Type*} [Category C] {A B : Set (Quiver.Total C)}
    (hA : IsBisection A) (hB : IsBisection B) : IsBisection (mulArrows A B) := by
  refine ⟨?_, ?_⟩
  · rintro c₁ ⟨a₁, ha₁, b₁, hb₁, h₁, rfl⟩ c₂ ⟨a₂, ha₂, b₂, hb₂, h₂, rfl⟩ heq
    have ha : a₁ = a₂ := hA.1 ha₁ ha₂ (by simpa using heq)
    have hb : b₁ = b₂ := hB.1 hb₁ hb₂ (h₁.symm.trans ((congrArg Quiver.Total.right ha).trans h₂))
    exact Quiver.Total.comp_congr ha hb h₁ h₂
  · rintro c₁ ⟨a₁, ha₁, b₁, hb₁, h₁, rfl⟩ c₂ ⟨a₂, ha₂, b₂, hb₂, h₂, rfl⟩ heq
    have hb : b₁ = b₂ := hB.2 hb₁ hb₂ (by simpa using heq)
    have ha : a₁ = a₂ := hA.2 ha₁ ha₂ (h₁.trans ((congrArg Quiver.Total.left hb).trans h₂.symm))
    exact Quiver.Total.comp_congr ha hb h₁ h₂

/-- In an étale groupoid, the pointwise product of two open arrow sets is open. -/
theorem isOpen_mulArrows {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {A B : Set (Quiver.Total C)}
    (hA : IsOpen A) (hB : IsOpen B) : IsOpen (mulArrows A B) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨a, ha, b, hb, h, rfl⟩
  exact TauCeti.eventually_exists_comp_eq IsEtaleGroupoid.isOpenMap_source h
    (hA.mem_nhds ha) (hB.mem_nhds hb)

/-- In an étale groupoid, the product of two open bisections is an open bisection. -/
theorem IsOpenBisection.mulArrows {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {A B : Set (Quiver.Total C)}
    (hA : IsOpenBisection A) (hB : IsOpenBisection B) :
    IsOpenBisection (mulArrows A B) :=
  ⟨isOpen_mulArrows hA.1 hB.1, hA.2.mulArrows hB.2⟩

/-- Natural-number powers of a set of total arrows: `powArrows B 0 = unitSet C` and
`powArrows B (n + 1) = mulArrows (powArrows B n) B`. -/
def powArrows {C : Type*} [Category C] (B : Set (Quiver.Total C)) : ℕ → Set (Quiver.Total C)
  | 0 => unitSet C
  | n + 1 => mulArrows (powArrows B n) B

@[simp, grind =]
theorem powArrows_zero {C : Type*} [Category C] (B : Set (Quiver.Total C)) :
    powArrows B 0 = unitSet C :=
  rfl

@[simp, grind =]
theorem powArrows_succ {C : Type*} [Category C] (B : Set (Quiver.Total C)) (n : ℕ) :
    powArrows B (n + 1) = mulArrows (powArrows B n) B :=
  rfl

/-- The first power of a set of arrows is the set itself. -/
theorem powArrows_one {C : Type*} [Category C] (B : Set (Quiver.Total C)) :
    powArrows B 1 = B :=
  unitSet_mulArrows B

/-- `powArrows` is monotone in the base set. -/
theorem powArrows_mono {C : Type*} [Category C] {A B : Set (Quiver.Total C)} (hAB : A ⊆ B) :
    ∀ n : ℕ, powArrows A n ⊆ powArrows B n
  | 0 => Set.Subset.rfl
  | n + 1 => mulArrows_mono (powArrows_mono hAB n) hAB

/-- Powers of a bisection are bisections. -/
theorem IsBisection.powArrows {C : Type*} [Category C] {B : Set (Quiver.Total C)}
    (hB : IsBisection B) : ∀ n : ℕ, IsBisection (powArrows B n)
  | 0 => isBisection_unitSet
  | n + 1 => (hB.powArrows n).mulArrows hB

/-- In an étale groupoid, powers of an open bisection are open bisections. -/
theorem IsOpenBisection.powArrows {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {B : Set (Quiver.Total C)}
    (hB : IsOpenBisection B) : ∀ n : ℕ, IsOpenBisection (powArrows B n)
  | 0 => isOpenBisection_unitSet
  | n + 1 => (hB.powArrows n).mulArrows hB

/-- If an isotropy automorphism `f : Aut x` lies in `B`, then `f ^ n` lies in `powArrows B n`. -/
theorem pow_mem_powArrows {C : Type*} [Category C] {B : Set (Quiver.Total C)} {x : C}
    {f : Aut x} (hf : (⟨x, x, f.asIso.hom⟩ : Quiver.Total C) ∈ B) :
    ∀ n : ℕ, (⟨x, x, (f ^ n).asIso.hom⟩ : Quiver.Total C) ∈ powArrows B n
  | 0 => by simp
  | n + 1 => by
    have hmul : (f ^ (n + 1)).asIso.hom = (f ^ n).asIso.hom ≫ f.asIso.hom := by
      rw [pow_succ', Aut.mul_asIso, Iso.trans_hom]
    rw [powArrows_succ, hmul, ← Quiver.Total.mk_comp_mk]
    exact comp_mem_mulArrows (pow_mem_powArrows hf n) hf rfl

/-- If an endomorphism `f : End x` lies in `B`, then `f ^ n` lies in `powArrows B n`. -/
theorem pow_mem_powArrows_end {C : Type*} [Category C] {B : Set (Quiver.Total C)} {x : C}
    {f : End x} (hf : (⟨x, x, f.asHom⟩ : Quiver.Total C) ∈ B) :
    ∀ n : ℕ, (⟨x, x, (f ^ n).asHom⟩ : Quiver.Total C) ∈ powArrows B n
  | 0 => by simp
  | n + 1 => by
    have hmul : (f ^ (n + 1)).asHom = (f ^ n).asHom ≫ f.asHom := by
      rw [pow_succ', End.mul_asHom]
    rw [powArrows_succ, hmul, ← Quiver.Total.mk_comp_mk]
    exact comp_mem_mulArrows (pow_mem_powArrows_end hf n) hf rfl

/-- In a groupoid, if `f : x ⟶ x` lies in `B`, then `f ^ n` lies in `powArrows B n`. -/
theorem pow_mem_powArrows_hom {C : Type*} [Groupoid C] {B : Set (Quiver.Total C)} {x : C}
    {f : x ⟶ x} (hf : (⟨x, x, f⟩ : Quiver.Total C) ∈ B) :
    ∀ n : ℕ, (⟨x, x, f ^ n⟩ : Quiver.Total C) ∈ powArrows B n
  | 0 => by simp
  | n + 1 => by
    rw [powArrows_succ, pow_succ, Groupoid.vertexGroup_mul, ← Quiver.Total.mk_comp_mk]
    exact comp_mem_mulArrows (pow_mem_powArrows_hom hf n) hf rfl

/-- For `n ≥ 1`, any arrow in `powArrows A n` has its source in `Quiver.Total.left '' A`. -/
theorem left_mem_image_of_mem_powArrows {C : Type*} [Category C] {A : Set (Quiver.Total C)} :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {a : Quiver.Total C}, a ∈ powArrows A n →
      a.left ∈ Quiver.Total.left '' A
  | 0, hn, _, _ => absurd hn (by decide)
  | 1, _, a, ha => ⟨a, by simpa using ha, rfl⟩
  | n + 2, _, _, ⟨b, hb, _, _, _, rfl⟩ => by
    simpa using left_mem_image_of_mem_powArrows (by omega) hb

/-- Every arrow in `powArrows B n` maps `a.left` to `a.right` via the `n`-th iterate of
`hB.toOpenPartialHomeomorph`. -/
theorem IsOpenBisection.right_eq_iterate_of_mem_powArrows {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    ∀ {n : ℕ} {a : Quiver.Total C}, a ∈ TopologicalGroupoid.powArrows B n →
      a.right = (hB.toOpenPartialHomeomorph)^[n] a.left
  | 0, a, ha => by
    rw [powArrows_zero, mem_unitSet_iff] at ha
    rw [ha]
    rfl
  | n + 1, _, ⟨b, hb, d, hd, hbd, rfl⟩ => by
    have ih := hB.right_eq_iterate_of_mem_powArrows hb
    rw [Quiver.Total.comp_right, Quiver.Total.comp_left, Function.iterate_succ_apply',
      ← hB.toOpenPartialHomeomorph_apply hd, ← hbd, ih]

/-- Every arrow in `powArrows (invArrows B) n` maps `a.left` to `a.right` via the `n`-th iterate
of `hB.toOpenPartialHomeomorph.symm`. -/
theorem IsOpenBisection.right_eq_iterate_symm_of_mem_powArrows_invArrows {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    ∀ {n : ℕ} {a : Quiver.Total C},
      a ∈ TopologicalGroupoid.powArrows (TopologicalGroupoid.invArrows B) n →
        a.right = (hB.toOpenPartialHomeomorph.symm)^[n] a.left
  | 0, a, ha => by
    rw [powArrows_zero, mem_unitSet_iff] at ha
    rw [ha]
    rfl
  | n + 1, _, ⟨b, hb, d, hd, hbd, rfl⟩ => by
    have ih := hB.right_eq_iterate_symm_of_mem_powArrows_invArrows hb
    have hsymm : hB.toOpenPartialHomeomorph.symm d.left = d.right :=
      hB.toOpenPartialHomeomorph_symm_apply (mem_invArrows_iff.mp hd)
    rw [Quiver.Total.comp_right, Quiver.Total.comp_left, Function.iterate_succ_apply', ← hsymm,
      ← hbd, ih]

/-- If the first `n` iterates of `hB.toOpenPartialHomeomorph` starting at `y` remain in `source`,
then there is an arrow in `powArrows B n` with source `y`. -/
theorem IsOpenBisection.exists_mem_powArrows_of_iterate_mem_source {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {y : C} :
    ∀ n : ℕ, (∀ j < n, hB.toOpenPartialHomeomorph^[j] y ∈ hB.toOpenPartialHomeomorph.source) →
      ∃ a ∈ TopologicalGroupoid.powArrows B n, a.left = y
  | 0, _ => ⟨⟨y, y, 𝟙 y⟩, unit_mem_unitSet y, rfl⟩
  | n + 1, hiter => by
    obtain ⟨b, hb, hby⟩ := hB.exists_mem_powArrows_of_iterate_mem_source n fun j hj ↦
      hiter j (Nat.lt_succ_of_lt hj)
    have hsrc : b.right ∈ Quiver.Total.left '' B := by
      rw [← hB.toOpenPartialHomeomorph_source, hB.right_eq_iterate_of_mem_powArrows hb, hby]
      exact hiter n (Nat.lt_succ_self n)
    obtain ⟨d, hd, hdb⟩ := hsrc
    exact ⟨b.comp d hdb.symm, comp_mem_mulArrows hb hd hdb.symm,
      (Quiver.Total.comp_left b d hdb.symm).trans hby⟩

/-- If the first `n` iterates of `hB.toOpenPartialHomeomorph.symm` starting at `y` remain in
`target`, then there is an arrow in `powArrows (invArrows B) n` with source `y`. -/
theorem IsOpenBisection.exists_mem_powArrows_invArrows_of_iterate_mem_target {C : Type*}
    [Category C] [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsEtaleGroupoid C] {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {y : C} :
    ∀ n : ℕ,
      (∀ j < n, hB.toOpenPartialHomeomorph.symm^[j] y ∈ hB.toOpenPartialHomeomorph.target) →
      ∃ a ∈ TopologicalGroupoid.powArrows (TopologicalGroupoid.invArrows B) n, a.left = y
  | 0, _ => ⟨⟨y, y, 𝟙 y⟩, unit_mem_unitSet y, rfl⟩
  | n + 1, hiter => by
    obtain ⟨b, hb, hby⟩ := hB.exists_mem_powArrows_invArrows_of_iterate_mem_target n fun j hj ↦
      hiter j (Nat.lt_succ_of_lt hj)
    have htgt : b.right ∈ Quiver.Total.right '' B := by
      rw [← hB.toOpenPartialHomeomorph_target,
        hB.right_eq_iterate_symm_of_mem_powArrows_invArrows hb, hby]
      exact hiter n (Nat.lt_succ_self n)
    obtain ⟨d, hd, hdb⟩ := htgt
    refine ⟨b.comp ⟨d.right, d.left, inv d.hom⟩ hdb.symm, comp_mem_mulArrows hb ?_ hdb.symm,
      (Quiver.Total.comp_left b _ hdb.symm).trans hby⟩
    rw [mem_invArrows_iff]
    simpa using hd

/-- Continuity of composition shrinks any open neighborhood `U` of `(f ^ (n + 1)).asIso.hom`
to an open neighborhood `W` of `f.asIso.hom` satisfying `powArrows W (n + 1) ⊆ U`. -/
theorem exists_isOpen_powArrows_subset {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    {x : C} {f : Aut x} :
    ∀ (n : ℕ) {U : Set (Quiver.Total C)}, IsOpen U →
      (⟨x, x, (f ^ (n + 1)).asIso.hom⟩ : Quiver.Total C) ∈ U →
      ∃ W : Set (Quiver.Total C), IsOpen W ∧ (⟨x, x, f.asIso.hom⟩ : Quiver.Total C) ∈ W ∧
        powArrows W (n + 1) ⊆ U
  | 0, U, hU, hfU => ⟨U, hU, by simpa using hfU, by simp⟩
  | n + 1, U, hU, hfU => by
    let p₀ : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} :=
      ⟨(⟨x, x, (f ^ (n + 1)).asIso.hom⟩, ⟨x, x, f.asIso.hom⟩), rfl⟩
    have hcomp_mem : p₀.1.1.comp p₀.1.2 p₀.2 ∈ U := by
      have hmul : (f ^ (n + 2)).asIso.hom = (f ^ (n + 1)).asIso.hom ≫ f.asIso.hom := by
        rw [pow_succ', Aut.mul_asIso, Iso.trans_hom]
      simpa [p₀, ← hmul] using hfU
    have hpre := IsTopologicalGroupoid.continuous_comp.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hcomp_mem)
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp (nhds_induced Subtype.val p₀ ▸ hpre)
    obtain ⟨U₁, hU₁n, W₁, hW₁n, hprod⟩ := mem_nhds_prod_iff.mp hV
    obtain ⟨U₁', hU₁'sub, hU₁'o, hU₁'m⟩ := mem_nhds_iff.mp hU₁n
    obtain ⟨W₁', hW₁'sub, hW₁'o, hW₁'m⟩ := mem_nhds_iff.mp hW₁n
    obtain ⟨W₂, hW₂o, hW₂m, hW₂sub⟩ := exists_isOpen_powArrows_subset n hU₁'o hU₁'m
    refine ⟨W₁' ∩ W₂, hW₁'o.inter hW₂o, ⟨hW₁'m, hW₂m⟩, ?_⟩
    rintro c ⟨a, ha, b, hb, h, rfl⟩
    have haU : a ∈ U₁ := hU₁'sub (hW₂sub (powArrows_mono Set.inter_subset_right (n + 1) ha))
    have hbW : b ∈ W₁ := hW₁'sub hb.1
    exact @hVU ⟨(a, b), h⟩ (hprod (Set.mk_mem_prod haU hbW))

end BisectionAlgebra

section Invariant

/-- A set `U : Set C` of objects is invariant (saturated) if every arrow starting in `U` ends
in `U`. -/
def IsInvariant {C : Type*} [Quiver C] (U : Set C) : Prop :=
  ∀ a : Quiver.Total C, a.left ∈ U → a.right ∈ U

/-- Definitional unfolding of `TopologicalGroupoid.IsInvariant`. -/
theorem isInvariant_def {C : Type*} [Quiver C] (U : Set C) :
    IsInvariant U = (∀ a : Quiver.Total C, a.left ∈ U → a.right ∈ U) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsInvariant`. -/
@[simp, grind =]
theorem isInvariant_iff {C : Type*} [Quiver C] {U : Set C} :
    IsInvariant U ↔ ∀ a : Quiver.Total C, a.left ∈ U → a.right ∈ U :=
  Iff.rfl

/-- The empty set of objects is invariant. -/
theorem isInvariant_empty (C : Type*) [Quiver C] : IsInvariant (∅ : Set C) :=
  fun _ h ↦ h

/-- The universal set of objects is invariant. -/
theorem isInvariant_univ (C : Type*) [Quiver C] : IsInvariant (Set.univ : Set C) :=
  fun _ _ ↦ Set.mem_univ _

/-- In a groupoid, invariance implies bidirectional preservation of membership along every
arrow. -/
theorem IsInvariant.left_mem_iff {C : Type*} [Category C] [IsGroupoid C] {U : Set C}
    (hU : IsInvariant U) (a : Quiver.Total C) : a.left ∈ U ↔ a.right ∈ U :=
  ⟨hU a, fun hr ↦ hU ⟨a.right, a.left, inv a.hom⟩ hr⟩

/-- In a groupoid, the complement of an invariant set is invariant. -/
theorem IsInvariant.compl {C : Type*} [Category C] [IsGroupoid C] {U : Set C}
    (hU : IsInvariant U) : IsInvariant Uᶜ :=
  fun a hl hr ↦ hl ((hU.left_mem_iff a).mpr hr)

/-- The union of two invariant sets is invariant. -/
theorem IsInvariant.union {C : Type*} [Quiver C] {U V : Set C} (hU : IsInvariant U)
    (hV : IsInvariant V) : IsInvariant (U ∪ V) := by
  rintro a (ha | ha)
  · exact Or.inl (hU a ha)
  · exact Or.inr (hV a ha)

/-- The intersection of two invariant sets is invariant. -/
theorem IsInvariant.inter {C : Type*} [Quiver C] {U V : Set C} (hU : IsInvariant U)
    (hV : IsInvariant V) : IsInvariant (U ∩ V) :=
  fun a ⟨hu, hv⟩ ↦ ⟨hU a hu, hV a hv⟩

/-- In a groupoid, the set difference of two invariant sets is invariant. -/
theorem IsInvariant.sdiff {C : Type*} [Category C] [IsGroupoid C] {U V : Set C}
    (hU : IsInvariant U) (hV : IsInvariant V) : IsInvariant (U \ V) :=
  hU.inter hV.compl

/-- An indexed union of invariant sets is invariant. -/
theorem IsInvariant.iUnion {C : Type*} [Quiver C] {ι : Type*} {U : ι → Set C}
    (hU : ∀ i, IsInvariant (U i)) : IsInvariant (⋃ i, U i) := by
  intro a ha
  rw [Set.mem_iUnion] at ha ⊢
  obtain ⟨i, hi⟩ := ha
  exact ⟨i, hU i a hi⟩

/-- A union of a family of invariant sets is invariant. -/
theorem IsInvariant.sUnion {C : Type*} [Quiver C] {S : Set (Set C)}
    (hS : ∀ U ∈ S, IsInvariant U) : IsInvariant (⋃₀ S) := by
  intro a ha
  rw [Set.mem_sUnion] at ha ⊢
  obtain ⟨U, hUS, haU⟩ := ha
  exact ⟨U, hUS, hS U hUS a haU⟩

/-- An indexed intersection of invariant sets is invariant. -/
theorem IsInvariant.iInter {C : Type*} [Quiver C] {ι : Type*} {U : ι → Set C}
    (hU : ∀ i, IsInvariant (U i)) : IsInvariant (⋂ i, U i) := by
  intro a ha
  rw [Set.mem_iInter] at ha ⊢
  exact fun i ↦ hU i a (ha i)

/-- An intersection of a family of invariant sets is invariant. -/
theorem IsInvariant.sInter {C : Type*} [Quiver C] {S : Set (Set C)}
    (hS : ∀ U ∈ S, IsInvariant U) : IsInvariant (⋂₀ S) := by
  intro a ha U hUS
  exact hS U hUS a (ha U hUS)

/-- In an étale groupoid, the interior of an invariant set is invariant. -/
theorem IsInvariant.interior {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {U : Set C}
    (hU : IsInvariant U) : IsInvariant (_root_.interior U) := by
  intro a ha
  have hopen : IsOpen (Quiver.Total.right '' (Quiver.Total.left ⁻¹' _root_.interior U)) :=
    (IsEtaleGroupoid.isOpenMap_target (C := C)) _
      (isOpen_interior.preimage IsTopologicalGroupoid.continuous_source)
  have hsub : Quiver.Total.right '' (Quiver.Total.left ⁻¹' _root_.interior U) ⊆ U := by
    rintro y ⟨b, hb, rfl⟩
    exact hU b (interior_subset hb)
  exact interior_maximal hsub hopen ⟨a, ha, rfl⟩

/-- In an étale groupoid, the closure of an invariant set is invariant. -/
theorem IsInvariant.closure {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {U : Set C}
    (hU : IsInvariant U) : IsInvariant (_root_.closure U) := by
  have hc : IsInvariant (_root_.closure U)ᶜ := by
    rw [← interior_compl]
    exact hU.compl.interior
  simpa using hc.compl

/-- An invariant set of objects determines an object property closed under isomorphisms. -/
theorem IsInvariant.isClosedUnderIsomorphisms {C : Type*} [Category C] {U : Set C}
    (hU : IsInvariant U) : ObjectProperty.IsClosedUnderIsomorphisms (fun x : C ↦ x ∈ U) where
  of_iso e hx := hU ⟨_, _, e.hom⟩ hx

/-- In a groupoid, invariance of `U` is equivalent to `fun x ↦ x ∈ U` being closed under
isomorphisms. -/
theorem isInvariant_iff_isClosedUnderIsomorphisms {C : Type*} [Category C] [IsGroupoid C]
    {U : Set C} :
    IsInvariant U ↔ ObjectProperty.IsClosedUnderIsomorphisms (fun x : C ↦ x ∈ U) :=
  ⟨IsInvariant.isClosedUnderIsomorphisms, fun h a ha ↦ h.of_iso (asIso a.hom) ha⟩

/-- The full subcategory on an open set of objects of an étale groupoid is an étale groupoid. -/
theorem isEtaleGroupoid_fullSubcategory_of_isOpen {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {U : Set C} (hU : IsOpen U) :
    IsEtaleGroupoid (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U)) where
  isLocalHomeomorph_source := isLocalHomeomorph_source_fullSubcategory hU
    IsEtaleGroupoid.isLocalHomeomorph_source IsTopologicalGroupoid.continuous_target

/-- The full subcategory on an isomorphism-invariant object property of an étale groupoid is
an étale groupoid without any openness assumption. -/
instance instIsEtaleGroupoidFullSubcategoryOfIsClosedUnderIsomorphisms {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    IsEtaleGroupoid P.FullSubcategory where
  isLocalHomeomorph_source :=
    isLocalHomeomorph_source_fullSubcategory_of_isClosedUnderIsomorphisms
      IsEtaleGroupoid.isLocalHomeomorph_source

/-- The full subcategory on an invariant set of objects of an étale groupoid is an étale
groupoid without any openness assumption. -/
theorem isEtaleGroupoid_fullSubcategory_of_isInvariant {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {U : Set C} (hU : IsInvariant U) :
    IsEtaleGroupoid (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U)) :=
  let := hU.isClosedUnderIsomorphisms
  inferInstance

/-- The total-arrow space of the full subcategory on an open set of objects is locally compact
when the ambient total-arrow space is locally compact. -/
theorem locallyCompactSpace_total_fullSubcategory_of_isOpen {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsTopologicalGroupoid C] [LocallyCompactSpace (Quiver.Total C)]
    {U : Set C} (hU : IsOpen U) :
    LocallyCompactSpace
      (Quiver.Total (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U))) :=
  (isOpenEmbedding_total_fullSubcategory hU IsTopologicalGroupoid.continuous_source
    IsTopologicalGroupoid.continuous_target).locallyCompactSpace

/-- The total-arrow space of the full subcategory on a closed set of objects is locally compact
when the ambient total-arrow space is locally compact. -/
theorem locallyCompactSpace_total_fullSubcategory_of_isClosed {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsTopologicalGroupoid C] [LocallyCompactSpace (Quiver.Total C)]
    {U : Set C} (hU : IsClosed U) :
    LocallyCompactSpace
      (Quiver.Total (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U))) :=
  (isClosedEmbedding_total_fullSubcategory hU IsTopologicalGroupoid.continuous_source
    IsTopologicalGroupoid.continuous_target).locallyCompactSpace

end Invariant

end TopologicalGroupoid

