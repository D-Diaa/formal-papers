module

public import PaperLib.Analysis.CStarAlgebra.Groupoid.CoefficientMap
public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Topology.ContinuousMap.Cocompact.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension

import PaperLib.Topology.ContinuousMap.Ideals.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Restrictions to Invariant Subgroupoids, Groupoid Homeomorphisms, and Bisection Conjugation

This module develops invariant subgroupoid restrictions, homeomorphic groupoid equivalences, and
bisection conjugation on the diagonal subalgebra for a locally compact Hausdorff étale topological
groupoid $G = \mathrm{Quiver.Total}\ C$:

* **Invariant restrictions**: `CStarAlgebra.InvRestriction C U`
  (`ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U)`), object/arrow inclusion lemmas,
  locally compact difference restriction (`InvRestriction.locallyCompactSpace_total_diff`), and
  abbreviations `CStarAlgebra.OpenInvFullCStar`, `CStarAlgebra.OpenInvReducedCStar`,
  `CStarAlgebra.ClosedInvFullCStar`, `CStarAlgebra.ClosedInvReducedCStar`, and
  `CStarAlgebra.DiffInvReducedCStar`.
* **Topological groupoid homeomorphisms**: `CStarAlgebra.GroupoidHomeomorph`, inducing
  ⋆-isomorphisms `convEquiv` on `GroupoidConvolution`, `fullEquiv` on `GroupoidFullCStar`, and
  `reducedEquiv` on `GroupoidReducedCStar`, compatible with `fullToReduced`, `jMap`,
  `conditionalExpectation`, and `diagReducedHom`.
* **Bisection conjugation of diagonal elements**: for any open-bisection-supported `k ∈ C_c(G)` and
  diagonal element `h ∈ C₀(C, ℂ)`, `k * diag h * star k` remains in the diagonal subalgebra
  (`GroupoidConvolution.exists_diagConvHom_mul_star_of_isOpenBisection`,
  `GroupoidFullCStar.exists_diagFullHom_mul_star_of_isOpenBisection`,
  `GroupoidReducedCStar.exists_diagReducedHom_mul_star_of_isOpenBisection`).

## Main declarations

* `CStarAlgebra.InvRestriction`, `CStarAlgebra.InvRestriction.inclObj`,
  `CStarAlgebra.InvRestriction.inclArrow`, `CStarAlgebra.OpenInvFullCStar`,
  `CStarAlgebra.OpenInvReducedCStar`, `CStarAlgebra.ClosedInvFullCStar`,
  `CStarAlgebra.ClosedInvReducedCStar`, `CStarAlgebra.DiffInvReducedCStar`.
* `CStarAlgebra.GroupoidHomeomorph`, `CStarAlgebra.GroupoidHomeomorph.symm`,
  `CStarAlgebra.GroupoidHomeomorph.convEquiv`, `CStarAlgebra.GroupoidHomeomorph.fullEquiv`,
  `CStarAlgebra.GroupoidHomeomorph.reducedEquiv`.
* `CStarAlgebra.GroupoidConvolution.exists_diagConvHom_mul_star_of_isOpenBisection`,
  `CStarAlgebra.GroupoidFullCStar.exists_diagFullHom_mul_star_of_isOpenBisection`,
  `CStarAlgebra.GroupoidReducedCStar.exists_diagReducedHom_mul_star_of_isOpenBisection`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology
open scoped CompactlySupported ZeroAtInfty ComplexOrder InnerProductSpace

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

/-! ### Invariant full subgroupoids `InvRestriction C U` and topology -/

section InvRestrictionDef

/-- The full subgroupoid `G|_U` of `C` on the subset `U : Set C` of objects. -/
abbrev InvRestriction (C : Type*) [Category C] (U : Set C) : Type _ :=
  ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U)

namespace InvRestriction

/-- Canonical inclusion of objects `InvRestriction C U → C`. -/
def inclObj {C : Type*} [Category C] (U : Set C) : InvRestriction C U → C :=
  ObjectProperty.FullSubcategory.obj

/-- Canonical inclusion of total arrows `Quiver.Total (InvRestriction C U) → Quiver.Total C`. -/
def inclArrow {C : Type*} [Category C] (U : Set C) :
    Quiver.Total (InvRestriction C U) → Quiver.Total C :=
  fun a ↦ ⟨a.left.obj, a.right.obj, a.hom.hom⟩

@[simp, grind =] theorem inclObj_apply {C : Type*} [Category C] (U : Set C)
    (x : InvRestriction C U) : inclObj U x = x.obj := rfl

@[simp, grind =] theorem inclArrow_left {C : Type*} [Category C] (U : Set C)
    (a : Quiver.Total (InvRestriction C U)) : (inclArrow U a).left = a.left.obj := rfl

@[simp, grind =] theorem inclArrow_right {C : Type*} [Category C] (U : Set C)
    (a : Quiver.Total (InvRestriction C U)) : (inclArrow U a).right = a.right.obj := rfl

theorem inclObj_injective {C : Type*} [Category C] (U : Set C) :
    Function.Injective (inclObj U : InvRestriction C U → C) :=
  fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h

theorem inclArrow_injective {C : Type*} [Category C] (U : Set C) :
    Function.Injective (inclArrow U : Quiver.Total (InvRestriction C U) → Quiver.Total C) := by
  rintro ⟨⟨xa, hxa⟩, ⟨ya, hya⟩, fa⟩ ⟨⟨xb, hxb⟩, ⟨yb, hyb⟩, fb⟩ h
  simp only [inclArrow, Quiver.Total.mk.injEq] at h
  obtain ⟨rfl, rfl, hhom⟩ := h
  cases ObjectProperty.hom_ext _ (f := fa) (g := fb) (eq_of_heq hhom)
  rfl

theorem inclArrow_unit {C : Type*} [Category C] (U : Set C) (x : InvRestriction C U) :
    inclArrow U ⟨x, x, 𝟙 x⟩ = ⟨x.obj, x.obj, 𝟙 x.obj⟩ := rfl

theorem inclArrow_inv {C : Type*} [Category C] [IsGroupoid C] (U : Set C)
    (a : Quiver.Total (InvRestriction C U)) :
    inclArrow U ⟨a.right, a.left, inv a.hom⟩ =
      ⟨(inclArrow U a).right, (inclArrow U a).left, inv (inclArrow U a).hom⟩ := by
  let P : ObjectProperty C := fun x ↦ x ∈ U
  change (⟨a.right.obj, a.left.obj, P.ι.map (inv a.hom)⟩ : Quiver.Total C) = _
  rw [P.ι.map_inv]
  rfl

theorem inclArrow_comp {C : Type*} [Category C] (U : Set C)
    {a b : Quiver.Total (InvRestriction C U)} (h : a.right = b.left) :
    inclArrow U (a.comp b h) =
      (inclArrow U a).comp (inclArrow U b) (congrArg ObjectProperty.FullSubcategory.obj h) := by
  rcases a with ⟨xa, ya, fa⟩; rcases b with ⟨yb, zb, fb⟩
  dsimp only at h; subst h
  have hl : (⟨xa, ya, fa⟩ : Quiver.Total (InvRestriction C U)).comp ⟨ya, zb, fb⟩ rfl =
      ⟨xa, zb, fa ≫ eqToHom rfl ≫ fb⟩ := Quiver.Total.comp_def _ _ _
  have hr : (inclArrow U ⟨xa, ya, fa⟩).comp (inclArrow U ⟨ya, zb, fb⟩) rfl =
      ⟨xa.obj, zb.obj, fa.hom ≫ eqToHom rfl ≫ fb.hom⟩ := Quiver.Total.comp_def _ _ _
  rw [hl, hr]
  refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
  dsimp only [inclArrow]
  simp [eqToHom_refl]

theorem range_inclArrow {C : Type*} [Category C] (U : Set C) :
    Set.range (inclArrow U) = {a : Quiver.Total C | a.left ∈ U ∧ a.right ∈ U} :=
  TauCeti.range_total_fullSubcategory

theorem range_inclArrow_eq_preimage_left {C : Type*} [Category C] [IsGroupoid C] {U : Set C}
    (hUi : IsInvariant U) :
    Set.range (inclArrow U) = Quiver.Total.left ⁻¹' U := by
  have := hUi.isClosedUnderIsomorphisms
  exact TauCeti.range_total_fullSubcategory_eq_preimage_left

theorem range_inclArrow_eq_preimage_right {C : Type*} [Category C] [IsGroupoid C] {U : Set C}
    (hUi : IsInvariant U) :
    Set.range (inclArrow U) = Quiver.Total.right ⁻¹' U := by
  have := hUi.isClosedUnderIsomorphisms
  exact TauCeti.range_total_fullSubcategory_eq_preimage_right

theorem isOpenEmbedding_inclObj {C : Type*} [Category C] [TopologicalSpace C] {U : Set C}
    (hUo : IsOpen U) : IsOpenEmbedding (inclObj U : InvRestriction C U → C) :=
  TauCeti.isOpenEmbedding_obj_fullSubcategory hUo

theorem isClosedEmbedding_inclObj {C : Type*} [Category C] [TopologicalSpace C] {U : Set C}
    (hUc : IsClosed U) : IsClosedEmbedding (inclObj U : InvRestriction C U → C) :=
  TauCeti.isClosedEmbedding_obj_fullSubcategory hUc

theorem isOpenEmbedding_inclArrow {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {U : Set C} (hUo : IsOpen U) :
    IsOpenEmbedding (inclArrow U : Quiver.Total (InvRestriction C U) → Quiver.Total C) :=
  TauCeti.isOpenEmbedding_total_fullSubcategory hUo
    IsTopologicalGroupoid.continuous_source IsTopologicalGroupoid.continuous_target

theorem isClosedEmbedding_inclArrow {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {U : Set C} (hUc : IsClosed U) :
    IsClosedEmbedding (inclArrow U : Quiver.Total (InvRestriction C U) → Quiver.Total C) :=
  TauCeti.isClosedEmbedding_total_fullSubcategory hUc
    IsTopologicalGroupoid.continuous_source IsTopologicalGroupoid.continuous_target

theorem locallyCompactSpace_total_diff {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    [LocallyCompactSpace (Quiver.Total C)] {U V : Set C} (hUo : IsOpen U) (hVo : IsOpen V) :
    LocallyCompactSpace (Quiver.Total (InvRestriction C (V \ U))) := by
  let S : Set (Quiver.Total C) := {a | a.left ∈ V ∧ a.right ∈ V}
  let F : Set (Quiver.Total C) := {a | a.left ∈ Uᶜ ∧ a.right ∈ Uᶜ}
  have hS : IsOpen S :=
    (hVo.preimage IsTopologicalGroupoid.continuous_source).inter
      (hVo.preimage IsTopologicalGroupoid.continuous_target)
  have hF : IsClosed F :=
    (hUo.isClosed_compl.preimage IsTopologicalGroupoid.continuous_source).inter
      (hUo.isClosed_compl.preimage IsTopologicalGroupoid.continuous_target)
  have hF_lc : LocallyCompactSpace F := hF.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hSF_open : IsOpen ((Subtype.val : F → Quiver.Total C) ⁻¹' S) :=
    hS.preimage continuous_subtype_val
  have hSF_lc : LocallyCompactSpace ((Subtype.val : F → Quiver.Total C) ⁻¹' S) :=
    hSF_open.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let e : Quiver.Total (InvRestriction C (V \ U)) ≃ₜ
      ((Subtype.val : F → Quiver.Total C) ⁻¹' S) :=
    { toFun := fun a ↦ ⟨⟨inclArrow (V \ U) a,
          a.left.property.2, a.right.property.2⟩, a.left.property.1, a.right.property.1⟩
      invFun := fun b ↦
        ⟨⟨b.1.1.left, b.2.1, b.1.2.1⟩, ⟨b.1.1.right, b.2.2, b.1.2.2⟩,
          ObjectProperty.homMk b.1.1.hom⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ ↦ rfl
      continuous_toFun :=
        (TauCeti.isEmbedding_total_fullSubcategory.continuous.subtype_mk _).subtype_mk _
      continuous_invFun :=
        TauCeti.isEmbedding_total_fullSubcategory.continuous_iff.mpr
          (continuous_subtype_val.comp continuous_subtype_val) }
  have := hSF_lc
  exact e.isOpenEmbedding.locallyCompactSpace

end InvRestriction

/-- Full groupoid C⋆-algebra of the open invariant restriction `G|_U`. -/
abbrev OpenInvFullCStar {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] {U : Set C} (hUo : IsOpen U) : Type _ :=
  @GroupoidFullCStar (InvRestriction C U) _ _ _ _
    (isEtaleGroupoid_fullSubcategory_of_isOpen hUo) _
    (locallyCompactSpace_total_fullSubcategory_of_isOpen hUo)

/-- Reduced groupoid C⋆-algebra of the open invariant restriction `G|_U`. -/
abbrev OpenInvReducedCStar {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] {U : Set C} (hUo : IsOpen U) : Type _ :=
  @GroupoidReducedCStar (InvRestriction C U) _ _ _ _
    (isEtaleGroupoid_fullSubcategory_of_isOpen hUo) _
    (locallyCompactSpace_total_fullSubcategory_of_isOpen hUo)

/-- Full groupoid C⋆-algebra of the closed invariant restriction `G|_{Uᶜ}`. -/
abbrev ClosedInvFullCStar {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    Type _ :=
  @GroupoidFullCStar (InvRestriction C Uᶜ) _ _ _ _
    (isEtaleGroupoid_fullSubcategory_of_isInvariant hUi.compl) _
    (locallyCompactSpace_total_fullSubcategory_of_isClosed hUo.isClosed_compl)

/-- Reduced groupoid C⋆-algebra of the closed invariant restriction `G|_{Uᶜ}`. -/
abbrev ClosedInvReducedCStar {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    Type _ :=
  @GroupoidReducedCStar (InvRestriction C Uᶜ) _ _ _ _
    (isEtaleGroupoid_fullSubcategory_of_isInvariant hUi.compl) _
    (locallyCompactSpace_total_fullSubcategory_of_isClosed hUo.isClosed_compl)

/-- Reduced groupoid C⋆-algebra of the locally closed invariant subquotient `G|_{V \ U}`. -/
abbrev DiffInvReducedCStar {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] {U V : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    (hVo : IsOpen V) (hVi : IsInvariant V) : Type _ :=
  @GroupoidReducedCStar (InvRestriction C (V \ U)) _ _ _ _
    (isEtaleGroupoid_fullSubcategory_of_isInvariant (hVi.sdiff hUi)) _
    (InvRestriction.locallyCompactSpace_total_diff hUo hVo)

end InvRestrictionDef

/-! ### Topological groupoid homeomorphic equivalences -/

section GroupoidHomeomorph

/-- A homeomorphic isomorphism of topological groupoids preserving objects, arrows, units,
inverses, and partial composition. -/
structure GroupoidHomeomorph (C D : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [Category D] [IsGroupoid D] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total D)] where
  /-- Homeomorphism between the object spaces. -/
  objHomeomorph : C ≃ₜ D
  /-- Homeomorphism between the total arrow spaces. -/
  arrowHomeomorph : Quiver.Total C ≃ₜ Quiver.Total D
  /-- Compatibility with source maps. -/
  map_left : ∀ a : Quiver.Total C, (arrowHomeomorph a).left = objHomeomorph a.left
  /-- Compatibility with target maps. -/
  map_right : ∀ a : Quiver.Total C, (arrowHomeomorph a).right = objHomeomorph a.right
  /-- Compatibility with the unit map. -/
  map_unit : ∀ x : C, arrowHomeomorph ⟨x, x, 𝟙 x⟩ = ⟨objHomeomorph x, objHomeomorph x, 𝟙 _⟩
  /-- Compatibility with groupoid inversion. -/
  map_inv : ∀ a : Quiver.Total C,
    arrowHomeomorph ⟨a.right, a.left, inv a.hom⟩ =
      ⟨(arrowHomeomorph a).right, (arrowHomeomorph a).left, inv (arrowHomeomorph a).hom⟩
  /-- Compatibility with partial composition. -/
  map_comp : ∀ {a b : Quiver.Total C} (h : a.right = b.left),
    arrowHomeomorph (a.comp b h) =
      (arrowHomeomorph a).comp (arrowHomeomorph b)
        ((map_right a).trans ((congrArg objHomeomorph h).trans (map_left b).symm))

namespace GroupoidHomeomorph

/-- The inverse topological groupoid homeomorphism `D ≃ C`. -/
def symm {C D : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [Category D] [IsGroupoid D] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total D)] (e : GroupoidHomeomorph C D) :
    GroupoidHomeomorph D C where
  objHomeomorph := e.objHomeomorph.symm
  arrowHomeomorph := e.arrowHomeomorph.symm
  map_left a := by
    apply e.objHomeomorph.injective
    rw [e.objHomeomorph.apply_symm_apply, ← e.map_left, e.arrowHomeomorph.apply_symm_apply]
  map_right a := by
    apply e.objHomeomorph.injective
    rw [e.objHomeomorph.apply_symm_apply, ← e.map_right, e.arrowHomeomorph.apply_symm_apply]
  map_unit y := by
    apply e.arrowHomeomorph.injective
    rw [e.arrowHomeomorph.apply_symm_apply, e.map_unit, e.objHomeomorph.apply_symm_apply]
  map_inv a := by
    apply e.arrowHomeomorph.injective
    rw [e.arrowHomeomorph.apply_symm_apply, e.map_inv]
    have h : ∀ b : Quiver.Total C, b = e.arrowHomeomorph.symm a →
        (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total D) =
          ⟨(e.arrowHomeomorph b).right, (e.arrowHomeomorph b).left,
            inv (e.arrowHomeomorph b).hom⟩ := by
      intro b hb
      have hab : a = e.arrowHomeomorph b := by rw [hb, e.arrowHomeomorph.apply_symm_apply]
      generalize e.arrowHomeomorph b = c at hab ⊢
      subst hab; rfl
    exact h _ rfl
  map_comp {a b} h := by
    apply e.arrowHomeomorph.injective
    rw [e.arrowHomeomorph.apply_symm_apply, e.map_comp]
    refine Quiver.Total.comp_congr
      (e.arrowHomeomorph.apply_symm_apply a).symm
      (e.arrowHomeomorph.apply_symm_apply b).symm h _

theorem symm_objHomeomorph {C D : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [Category D] [IsGroupoid D] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total D)] (e : GroupoidHomeomorph C D) :
    e.symm.objHomeomorph = e.objHomeomorph.symm := rfl

theorem symm_arrowHomeomorph {C D : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [Category D] [IsGroupoid D] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total D)] (e : GroupoidHomeomorph C D) :
    e.symm.arrowHomeomorph = e.arrowHomeomorph.symm := rfl

private theorem symm_map_left_eq {C D : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [Category D] [IsGroupoid D] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total D)] (e : GroupoidHomeomorph C D) (b : Quiver.Total D) :
    (e.arrowHomeomorph.symm b).left = e.objHomeomorph.symm b.left :=
  e.symm.map_left b

private theorem symm_map_right_eq {C D : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [Category D] [IsGroupoid D] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total D)] (e : GroupoidHomeomorph C D) (b : Quiver.Total D) :
    (e.arrowHomeomorph.symm b).right = e.objHomeomorph.symm b.right :=
  e.symm.map_right b

section Algebras

variable {C D : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]
  [Category D] [IsGroupoid D] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total D)] [IsEtaleGroupoid D] [T2Space (Quiver.Total D)]
  [LocallyCompactSpace (Quiver.Total D)]

/-- A topological groupoid homeomorphism induces a ⋆-isomorphism of convolution ⋆-algebras. -/
noncomputable def convEquiv (e : GroupoidHomeomorph C D) :
    GroupoidConvolution C ≃⋆ₐ[ℂ] GroupoidConvolution D where
  toFun f :=
    ⟨⟨⟨fun b ↦ f (e.arrowHomeomorph.symm b),
        f.continuous.comp e.arrowHomeomorph.symm.continuous⟩, by
      refine (f.hasCompactSupport.image e.arrowHomeomorph.continuous).of_isClosed_subset
        isClosed_closure ?_
      have hs : Function.support (fun b ↦ f (e.arrowHomeomorph.symm b)) =
          e.arrowHomeomorph.symm ⁻¹' Function.support (f : Quiver.Total C → ℂ) := rfl
      rw [tsupport, hs, ← e.arrowHomeomorph.symm.preimage_closure]
      intro b hb
      exact ⟨e.arrowHomeomorph.symm b, hb, e.arrowHomeomorph.apply_symm_apply b⟩⟩⟩
  invFun g :=
    ⟨⟨⟨fun a ↦ g (e.arrowHomeomorph a),
        g.continuous.comp e.arrowHomeomorph.continuous⟩, by
      refine (g.hasCompactSupport.image e.arrowHomeomorph.symm.continuous).of_isClosed_subset
        isClosed_closure ?_
      have hs : Function.support (fun a ↦ g (e.arrowHomeomorph a)) =
          e.arrowHomeomorph ⁻¹' Function.support (g : Quiver.Total D → ℂ) := rfl
      rw [tsupport, hs, ← e.arrowHomeomorph.preimage_closure]
      intro a ha
      exact ⟨e.arrowHomeomorph a, ha, e.arrowHomeomorph.symm_apply_apply a⟩⟩⟩
  left_inv f := GroupoidConvolution.ext fun a ↦ by
    change f (e.arrowHomeomorph.symm (e.arrowHomeomorph a)) = f a
    rw [e.arrowHomeomorph.symm_apply_apply]
  right_inv g := GroupoidConvolution.ext fun b ↦ by
    change g (e.arrowHomeomorph (e.arrowHomeomorph.symm b)) = g b
    rw [e.arrowHomeomorph.apply_symm_apply]
  map_smul' _ _ := GroupoidConvolution.ext fun _ ↦ rfl
  map_add' _ _ := GroupoidConvolution.ext fun _ ↦ rfl
  map_mul' f g := GroupoidConvolution.ext fun b ↦ by
    symm
    let a := e.arrowHomeomorph.symm b
    change GroupoidConvolution.convFun (fun d ↦ f (e.arrowHomeomorph.symm d))
        (fun d ↦ g (e.arrowHomeomorph.symm d)) b =
      GroupoidConvolution.convFun f g a
    rw [GroupoidConvolution.convFun_def, GroupoidConvolution.convFun_def]
    let eqv : {α : Quiver.Total C // α.right = a.right} ≃
        {β : Quiver.Total D // β.right = b.right} :=
      { toFun := fun α ↦ ⟨e.arrowHomeomorph α.1, by
          rw [e.map_right, α.2]
          exact (e.map_right a).symm.trans (congrArg Quiver.Total.right
            (e.arrowHomeomorph.apply_symm_apply b))⟩
        invFun := fun β ↦ ⟨e.arrowHomeomorph.symm β.1, by
          rw [e.symm_map_right_eq, β.2, e.symm_map_right_eq]⟩
        left_inv := fun α ↦ Subtype.ext (e.arrowHomeomorph.symm_apply_apply α.1)
        right_inv := fun β ↦ Subtype.ext (e.arrowHomeomorph.apply_symm_apply β.1) }
    rw [← finsum_comp_equiv eqv]
    refine finsum_congr fun α ↦ ?_
    have hcomp_eq : b.right = (⟨(e.arrowHomeomorph α.1).right, (e.arrowHomeomorph α.1).left,
        inv (e.arrowHomeomorph α.1).hom⟩ : Quiver.Total D).left := by
      dsimp only
      rw [e.map_right, α.2, e.symm_map_right_eq, e.objHomeomorph.apply_symm_apply]
    let rhsComp := b.comp ⟨(e.arrowHomeomorph α.1).right,
      (e.arrowHomeomorph α.1).left, inv (e.arrowHomeomorph α.1).hom⟩ hcomp_eq
    change f (e.arrowHomeomorph.symm (e.arrowHomeomorph α.1)) *
        g (e.arrowHomeomorph.symm rhsComp) =
      f α.1 * g (a.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)
    rw [e.arrowHomeomorph.symm_apply_apply]
    congr 2
    apply e.arrowHomeomorph.injective
    rw [e.arrowHomeomorph.apply_symm_apply]
    let invα : Quiver.Total C := ⟨α.1.right, α.1.left, inv α.1.hom⟩
    have hcomp : a.comp invα α.2.symm = e.arrowHomeomorph.symm rhsComp := by
      apply e.arrowHomeomorph.injective
      rw [e.arrowHomeomorph.apply_symm_apply, e.map_comp]
      exact Quiver.Total.comp_congr (e.arrowHomeomorph.apply_symm_apply b)
        (e.map_inv α.1) _ hcomp_eq
    exact ((congrArg e.arrowHomeomorph hcomp).trans
      (e.arrowHomeomorph.apply_symm_apply rhsComp)).symm
  map_star' f := GroupoidConvolution.ext fun b ↦ by
    rw [GroupoidConvolution.star_apply]
    change (star f) (e.arrowHomeomorph.symm b) =
      star (f (e.arrowHomeomorph.symm ⟨b.right, b.left, inv b.hom⟩))
    rw [GroupoidConvolution.star_apply]
    congr 2
    apply e.arrowHomeomorph.injective
    rw [e.arrowHomeomorph.apply_symm_apply, e.map_inv, e.arrowHomeomorph.apply_symm_apply]

@[simp, grind =] theorem convEquiv_apply (e : GroupoidHomeomorph C D)
    (f : GroupoidConvolution C) (b : Quiver.Total D) :
    e.convEquiv f b = f (e.arrowHomeomorph.symm b) := rfl

@[simp] theorem convEquiv_symm (e : GroupoidHomeomorph C D) :
    e.convEquiv.symm = e.symm.convEquiv := by
  ext g a
  rfl

/-- A topological groupoid homeomorphism induces a ⋆-isomorphism of full groupoid C⋆-algebras. -/
noncomputable def fullEquiv (e : GroupoidHomeomorph C D) :
    GroupoidFullCStar C ≃⋆ₐ[ℂ] GroupoidFullCStar D :=
  let φ : GroupoidFullCStar C →⋆ₙₐ[ℂ] GroupoidFullCStar D :=
    GroupoidFullCStar.fullCStarLiftEquiv.symm
      ((GroupoidFullCStar.toFullCStar D).comp e.convEquiv.toNonUnitalStarAlgHom)
  let ψ : GroupoidFullCStar D →⋆ₙₐ[ℂ] GroupoidFullCStar C :=
    GroupoidFullCStar.fullCStarLiftEquiv.symm
      ((GroupoidFullCStar.toFullCStar C).comp e.symm.convEquiv.toNonUnitalStarAlgHom)
  have hψφ : ψ.comp φ = NonUnitalStarAlgHom.id ℂ (GroupoidFullCStar C) :=
    GroupoidFullCStar.hom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
      change ψ (φ (GroupoidFullCStar.toFullCStar C f)) = GroupoidFullCStar.toFullCStar C f
      dsimp only [φ, ψ]
      rw [GroupoidFullCStar.fullCStarLiftEquiv_symm_apply, NonUnitalStarAlgHom.comp_apply,
        StarAlgEquiv.toNonUnitalStarAlgHom_apply,
        GroupoidFullCStar.fullCStarLiftEquiv_symm_apply, NonUnitalStarAlgHom.comp_apply,
        StarAlgEquiv.toNonUnitalStarAlgHom_apply]
      congr 1
      ext a
      rw [convEquiv_apply, convEquiv_apply]
      exact congrArg f (e.arrowHomeomorph.symm_apply_apply a))
  have hφψ : φ.comp ψ = NonUnitalStarAlgHom.id ℂ (GroupoidFullCStar D) :=
    GroupoidFullCStar.hom_ext (NonUnitalStarAlgHom.ext fun g ↦ by
      change φ (ψ (GroupoidFullCStar.toFullCStar D g)) = GroupoidFullCStar.toFullCStar D g
      dsimp only [φ, ψ]
      rw [GroupoidFullCStar.fullCStarLiftEquiv_symm_apply, NonUnitalStarAlgHom.comp_apply,
        StarAlgEquiv.toNonUnitalStarAlgHom_apply,
        GroupoidFullCStar.fullCStarLiftEquiv_symm_apply, NonUnitalStarAlgHom.comp_apply,
        StarAlgEquiv.toNonUnitalStarAlgHom_apply]
      congr 1
      ext b
      rw [convEquiv_apply, convEquiv_apply]
      exact congrArg g (e.arrowHomeomorph.apply_symm_apply b))
  { φ with
    invFun := ψ
    left_inv := fun x ↦ DFunLike.congr_fun hψφ x
    right_inv := fun y ↦ DFunLike.congr_fun hφψ y }

@[simp, grind =] theorem fullEquiv_toFullCStar (e : GroupoidHomeomorph C D)
    (f : GroupoidConvolution C) :
    e.fullEquiv (GroupoidFullCStar.toFullCStar C f) =
      GroupoidFullCStar.toFullCStar D (e.convEquiv f) :=
  GroupoidFullCStar.fullCStarLiftEquiv_symm_apply _ f

private noncomputable def fiberEquiv (e : GroupoidHomeomorph C D) (x : C) :
    GroupoidReducedCStar.SourceFiber C x ≃
      GroupoidReducedCStar.SourceFiber D (e.objHomeomorph x) where
  toFun α := ⟨e.arrowHomeomorph α.1, (e.map_left α.1).trans (congrArg e.objHomeomorph α.2)⟩
  invFun β := ⟨e.arrowHomeomorph.symm β.1,
    (e.symm_map_left_eq β.1).trans
      ((congrArg e.objHomeomorph.symm β.2).trans (e.objHomeomorph.symm_apply_apply x))⟩
  left_inv α := Subtype.ext (e.arrowHomeomorph.symm_apply_apply α.1)
  right_inv β := Subtype.ext (e.arrowHomeomorph.apply_symm_apply β.1)

private noncomputable def fiberL2Equiv (e : GroupoidHomeomorph C D) (x : C) :
    GroupoidReducedCStar.SourceFiberL2 C x ≃ₗᵢ[ℂ]
      GroupoidReducedCStar.SourceFiberL2 D (e.objHomeomorph x) where
  toFun ξ := ⟨fun β ↦ ξ ((fiberEquiv e x).symm β), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    exact memℓp_gen ((lp.memℓp ξ).summable h2 |>.comp_injective
      (fiberEquiv e x).symm.injective)⟩
  invFun η := ⟨fun α ↦ η (fiberEquiv e x α), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    exact memℓp_gen ((lp.memℓp η).summable h2 |>.comp_injective
      (fiberEquiv e x).injective)⟩
  left_inv ξ := by ext α; simp
  right_inv η := by ext β; simp
  map_add' _ _ := by ext β; rfl
  map_smul' _ _ := by ext β; rfl
  norm_map' ξ := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let η : GroupoidReducedCStar.SourceFiberL2 D (e.objHomeomorph x) :=
      ⟨fun β ↦ ξ ((fiberEquiv e x).symm β),
        memℓp_gen ((lp.memℓp ξ).summable h2 |>.comp_injective
          (fiberEquiv e x).symm.injective)⟩
    change ‖η‖ = ‖ξ‖
    rw [lp.norm_eq_tsum_rpow h2 η, lp.norm_eq_tsum_rpow h2 ξ]
    congr 1
    exact Equiv.tsum_eq (fiberEquiv e x).symm (fun α ↦ ‖ξ α‖ ^ (2 : ENNReal).toReal)

private theorem norm_leftRegularRep_convEquiv (e : GroupoidHomeomorph C D) (x : C)
    (f : GroupoidConvolution C) :
    ‖GroupoidReducedCStar.leftRegularRep (e.objHomeomorph x) (e.convEquiv f)‖ =
      ‖GroupoidReducedCStar.leftRegularRep x f‖ := by
  let U := fiberL2Equiv e x
  have hconj : GroupoidReducedCStar.leftRegularRep (e.objHomeomorph x) (e.convEquiv f) =
      U.conjStarAlgEquiv (GroupoidReducedCStar.leftRegularRep x f) := by
    refine GroupoidReducedCStar.clm_ext_basisVec fun β ↦ ?_
    obtain ⟨α, rfl⟩ := (fiberEquiv e x).surjective β
    have hUα : U (GroupoidReducedCStar.basisVec α) =
        GroupoidReducedCStar.basisVec (fiberEquiv e x α) := by
      ext γ
      obtain ⟨δ, rfl⟩ := (fiberEquiv e x).surjective γ
      change GroupoidReducedCStar.basisVec α ((fiberEquiv e x).symm (fiberEquiv e x δ)) =
        GroupoidReducedCStar.basisVec (fiberEquiv e x α) (fiberEquiv e x δ)
      rw [(fiberEquiv e x).symm_apply_apply, GroupoidReducedCStar.basisVec_apply,
        GroupoidReducedCStar.basisVec_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (congrArg (fiberEquiv e x) h1) h2
      · exact absurd ((fiberEquiv e x).injective h2) h1
      · rfl
    have hinter : U (GroupoidReducedCStar.leftRegularRep x f (GroupoidReducedCStar.basisVec α)) =
        GroupoidReducedCStar.leftRegularRep (e.objHomeomorph x) (e.convEquiv f)
          (GroupoidReducedCStar.basisVec (fiberEquiv e x α)) := by
      ext γ
      obtain ⟨δ, rfl⟩ := (fiberEquiv e x).surjective γ
      change GroupoidReducedCStar.leftRegularRep x f (GroupoidReducedCStar.basisVec α)
          ((fiberEquiv e x).symm (fiberEquiv e x δ)) =
        GroupoidReducedCStar.leftRegularRep (e.objHomeomorph x) (e.convEquiv f)
          (GroupoidReducedCStar.basisVec (fiberEquiv e x α)) (fiberEquiv e x δ)
      rw [(fiberEquiv e x).symm_apply_apply, GroupoidReducedCStar.leftRegularRep_basisVec_apply,
        GroupoidReducedCStar.leftRegularRep_basisVec_apply, convEquiv_apply]
      congr 1
      apply e.arrowHomeomorph.injective
      rw [e.arrowHomeomorph.apply_symm_apply]
      change e.arrowHomeomorph ((⟨α.1.right, α.1.left, inv α.1.hom⟩ : Quiver.Total C).comp
          δ.1 (α.2.trans δ.2.symm)) =
        (⟨(fiberEquiv e x α).1.right, (fiberEquiv e x α).1.left,
            inv (fiberEquiv e x α).1.hom⟩ : Quiver.Total D).comp (fiberEquiv e x δ).1 _
      dsimp only [fiberEquiv]
      rw [e.map_comp]
      exact Quiver.Total.comp_congr (e.map_inv α.1) rfl _ _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change GroupoidReducedCStar.leftRegularRep (e.objHomeomorph x) (e.convEquiv f)
        (GroupoidReducedCStar.basisVec (fiberEquiv e x α)) =
      U (GroupoidReducedCStar.leftRegularRep x f
        (U.symm (GroupoidReducedCStar.basisVec (fiberEquiv e x α))))
    rw [← hUα, U.symm_apply_apply, hUα, hinter]
  rw [hconj]
  simpa [dist_zero_right] using
    (StarAlgEquiv.isometry U.conjStarAlgEquiv).dist_eq
      (GroupoidReducedCStar.leftRegularRep x f) 0

private theorem reducedSeminorm_convEquiv (e : GroupoidHomeomorph C D)
    (f : GroupoidConvolution C) :
    GroupoidReducedCStar.reducedSeminorm D (e.convEquiv f) =
      GroupoidReducedCStar.reducedSeminorm C f := by
  rw [GroupoidReducedCStar.reducedSeminorm_apply, GroupoidReducedCStar.reducedSeminorm_apply]
  exact (Equiv.iSup_congr e.objHomeomorph fun x ↦ norm_leftRegularRep_convEquiv e x f).symm

/-- A topological groupoid homeomorphism induces a ⋆-isomorphism of reduced groupoid C⋆-algebras.
-/
noncomputable def reducedEquiv (e : GroupoidHomeomorph C D) :
    GroupoidReducedCStar C ≃⋆ₐ[ℂ] GroupoidReducedCStar D :=
  let φ : GroupoidReducedCStar C →⋆ₙₐ[ℂ] GroupoidReducedCStar D :=
    (GroupoidReducedCStar.reducedSeminorm C).liftNonUnital
      ((GroupoidReducedCStar.toReducedCStar D).comp e.convEquiv.toNonUnitalStarAlgHom)
      fun f ↦ by
        change ‖GroupoidReducedCStar.toReducedCStar D (e.convEquiv f)‖ ≤
          GroupoidReducedCStar.reducedSeminorm C f
        rw [GroupoidReducedCStar.norm_toReducedCStar, reducedSeminorm_convEquiv]
  let ψ : GroupoidReducedCStar D →⋆ₙₐ[ℂ] GroupoidReducedCStar C :=
    (GroupoidReducedCStar.reducedSeminorm D).liftNonUnital
      ((GroupoidReducedCStar.toReducedCStar C).comp e.symm.convEquiv.toNonUnitalStarAlgHom)
      fun g ↦ by
        change ‖GroupoidReducedCStar.toReducedCStar C (e.symm.convEquiv g)‖ ≤
          GroupoidReducedCStar.reducedSeminorm D g
        rw [GroupoidReducedCStar.norm_toReducedCStar, reducedSeminorm_convEquiv]
  have hφ : ∀ f : GroupoidConvolution C,
      φ (GroupoidReducedCStar.toReducedCStar C f) =
        GroupoidReducedCStar.toReducedCStar D (e.convEquiv f) := fun f ↦ by
    change (GroupoidReducedCStar.reducedSeminorm C).liftNonUnital _ _
      (GroupoidReducedCStar.toReducedCStar C f) = _
    rw [GroupoidReducedCStar.toReducedCStar_def (C := C), CStarSeminorm.liftNonUnital_toCompletion]
    rfl
  have hψ : ∀ g : GroupoidConvolution D,
      ψ (GroupoidReducedCStar.toReducedCStar D g) =
        GroupoidReducedCStar.toReducedCStar C (e.symm.convEquiv g) := fun g ↦ by
    change (GroupoidReducedCStar.reducedSeminorm D).liftNonUnital _ _
      (GroupoidReducedCStar.toReducedCStar D g) = _
    rw [GroupoidReducedCStar.toReducedCStar_def (C := D), CStarSeminorm.liftNonUnital_toCompletion]
    rfl
  have hψφ : ψ.comp φ = NonUnitalStarAlgHom.id ℂ (GroupoidReducedCStar C) :=
    GroupoidReducedCStar.hom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
      change ψ (φ (GroupoidReducedCStar.toReducedCStar C f)) =
        GroupoidReducedCStar.toReducedCStar C f
      rw [hφ f, hψ (e.convEquiv f)]
      congr 1
      ext a
      rw [convEquiv_apply, convEquiv_apply, symm_arrowHomeomorph, Homeomorph.symm_symm,
        e.arrowHomeomorph.symm_apply_apply a])
  have hφψ : φ.comp ψ = NonUnitalStarAlgHom.id ℂ (GroupoidReducedCStar D) :=
    GroupoidReducedCStar.hom_ext (NonUnitalStarAlgHom.ext fun g ↦ by
      change φ (ψ (GroupoidReducedCStar.toReducedCStar D g)) =
        GroupoidReducedCStar.toReducedCStar D g
      rw [hψ g, hφ (e.symm.convEquiv g)]
      congr 1
      ext b
      rw [convEquiv_apply, convEquiv_apply, symm_arrowHomeomorph, Homeomorph.symm_symm,
        e.arrowHomeomorph.apply_symm_apply b])
  { φ with
    invFun := ψ
    left_inv := fun x ↦ DFunLike.congr_fun hψφ x
    right_inv := fun y ↦ DFunLike.congr_fun hφψ y }

@[simp, grind =] theorem reducedEquiv_toReducedCStar (e : GroupoidHomeomorph C D)
    (f : GroupoidConvolution C) :
    e.reducedEquiv (GroupoidReducedCStar.toReducedCStar C f) =
      GroupoidReducedCStar.toReducedCStar D (e.convEquiv f) := by
  change (GroupoidReducedCStar.reducedSeminorm C).liftNonUnital _ _
    (GroupoidReducedCStar.toReducedCStar C f) = _
  rw [GroupoidReducedCStar.toReducedCStar_def (C := C), CStarSeminorm.liftNonUnital_toCompletion]
  rfl

theorem fullToReduced_fullEquiv (e : GroupoidHomeomorph C D) (a : GroupoidFullCStar C) :
    GroupoidReducedCStar.fullToReduced D (e.fullEquiv a) =
      e.reducedEquiv (GroupoidReducedCStar.fullToReduced C a) := by
  have h : (GroupoidReducedCStar.fullToReduced D).comp e.fullEquiv.toNonUnitalStarAlgHom =
      e.reducedEquiv.toNonUnitalStarAlgHom.comp (GroupoidReducedCStar.fullToReduced C) :=
    GroupoidFullCStar.hom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
      change GroupoidReducedCStar.fullToReduced D
          (e.fullEquiv (GroupoidFullCStar.toFullCStar C f)) =
        e.reducedEquiv (GroupoidReducedCStar.fullToReduced C (GroupoidFullCStar.toFullCStar C f))
      rw [fullEquiv_toFullCStar, GroupoidReducedCStar.fullToReduced_toFullCStar,
        GroupoidReducedCStar.fullToReduced_toFullCStar, reducedEquiv_toReducedCStar])
  exact DFunLike.congr_fun h a

theorem jMap_reducedEquiv (e : GroupoidHomeomorph C D) (a : GroupoidReducedCStar C)
    (b : Quiver.Total D) :
    GroupoidReducedCStar.jMap D (e.reducedEquiv a) b =
      GroupoidReducedCStar.jMap C a (e.arrowHomeomorph.symm b) := by
  have hc1 : Continuous fun x : GroupoidReducedCStar C ↦
      GroupoidReducedCStar.jMap D (e.reducedEquiv x) b := by
    have hev : Continuous fun g : C₀(Quiver.Total D, ℂ) ↦ g b :=
      Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ by
        rw [dist_eq_norm] at hg' ⊢
        exact ((g' - g).toBCF.norm_coe_le_norm b).trans_lt hg'⟩
    exact hev.comp ((GroupoidReducedCStar.jMap D).continuous.comp
      (StarAlgEquiv.isometry e.reducedEquiv).continuous)
  have hc2 : Continuous fun x : GroupoidReducedCStar C ↦
      GroupoidReducedCStar.jMap C x (e.arrowHomeomorph.symm b) := by
    have hev : Continuous fun g : C₀(Quiver.Total C, ℂ) ↦ g (e.arrowHomeomorph.symm b) :=
      Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ by
        rw [dist_eq_norm] at hg' ⊢
        exact ((g' - g).toBCF.norm_coe_le_norm _).trans_lt hg'⟩
    exact hev.comp (GroupoidReducedCStar.jMap C).continuous
  exact (GroupoidReducedCStar.denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq hc1 hc2) fun f ↦ by
      rw [reducedEquiv_toReducedCStar, GroupoidReducedCStar.jMap_toReducedCStar,
        GroupoidReducedCStar.jMap_toReducedCStar, GroupoidConvolution.toZeroAtInfty_apply,
        GroupoidConvolution.toZeroAtInfty_apply, convEquiv_apply]

theorem conditionalExpectation_reducedEquiv (e : GroupoidHomeomorph C D)
    (a : GroupoidReducedCStar C) (y : D) :
    GroupoidReducedCStar.conditionalExpectation D (e.reducedEquiv a) y =
      GroupoidReducedCStar.conditionalExpectation C a (e.objHomeomorph.symm y) := by
  rw [GroupoidReducedCStar.conditionalExpectation_eq_jMap_unit,
    GroupoidReducedCStar.conditionalExpectation_eq_jMap_unit, jMap_reducedEquiv,
    ← symm_arrowHomeomorph, e.symm.map_unit y, symm_objHomeomorph]

theorem reducedEquiv_diagReducedHom (e : GroupoidHomeomorph C D) (h : C₀(C, ℂ)) :
    e.reducedEquiv (GroupoidReducedCStar.diagReducedHom C h) =
      GroupoidReducedCStar.diagReducedHom D
        (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
          (e.objHomeomorph.symm.isProperMap.toCocompactMap) h) := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  have hc1 : Continuous fun x : C₀(C, ℂ) ↦
      e.reducedEquiv (GroupoidReducedCStar.diagReducedHom C x) :=
    (StarAlgEquiv.isometry e.reducedEquiv).continuous.comp
      (GroupoidFullCStar.continuous_extendDiagHom _)
  have hc2 : Continuous fun x : C₀(C, ℂ) ↦
      GroupoidReducedCStar.diagReducedHom D
        (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
          (e.objHomeomorph.symm.isProperMap.toCocompactMap) x) :=
    (GroupoidFullCStar.continuous_extendDiagHom _).comp
      (ZeroAtInftyContinuousMap.compCLM ℂ ℂ _).continuous
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq hc1 hc2) fun g ↦ ?_
  let gD : C_c(D, ℂ) :=
    ⟨⟨fun y ↦ g (e.objHomeomorph.symm y), g.continuous.comp e.objHomeomorph.symm.continuous⟩, by
      refine (g.hasCompactSupport.image e.objHomeomorph.continuous).of_isClosed_subset
        isClosed_closure ?_
      have hs : Function.support (fun y ↦ g (e.objHomeomorph.symm y)) =
          e.objHomeomorph.symm ⁻¹' Function.support (g : C → ℂ) := rfl
      rw [tsupport, hs, ← e.objHomeomorph.symm.preimage_closure]
      intro y hy
      exact ⟨e.objHomeomorph.symm y, hy, e.objHomeomorph.apply_symm_apply y⟩⟩
  have hcomp : ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
      (e.objHomeomorph.symm.isProperMap.toCocompactMap) g.toZeroAtInfty = gD.toZeroAtInfty := by
    ext y; rfl
  change e.reducedEquiv (GroupoidReducedCStar.diagReducedHom C g.toZeroAtInfty) =
    GroupoidReducedCStar.diagReducedHom D _
  rw [hcomp, GroupoidReducedCStar.diagReducedHom_toZeroAtInfty,
    GroupoidReducedCStar.diagReducedHom_toZeroAtInfty, reducedEquiv_toReducedCStar]
  congr 1
  refine GroupoidConvolution.ext fun b ↦ ?_
  classical
  rw [convEquiv_apply]
  by_cases h2 : b ∈ unitSet D
  · rw [unitSet_def] at h2
    obtain ⟨y, rfl⟩ := h2
    rw [← symm_arrowHomeomorph, e.symm.map_unit y, symm_objHomeomorph,
      GroupoidConvolution.diagConvHom_apply_unit, GroupoidConvolution.diagConvHom_apply_unit]
    rfl
  · rw [GroupoidConvolution.diagConvHom_apply_of_notMem_unitSet _ h2,
      GroupoidConvolution.diagConvHom_apply_of_notMem_unitSet]
    intro h1
    apply h2
    rw [unitSet_def] at h1 ⊢
    obtain ⟨x, hx⟩ := h1
    refine ⟨e.objHomeomorph x, ?_⟩
    have heqb := congrArg e.arrowHomeomorph hx
    rw [e.arrowHomeomorph.apply_symm_apply, e.map_unit] at heqb
    exact heqb

end Algebras

end GroupoidHomeomorph

end GroupoidHomeomorph

/-! ### Bisection conjugation of diagonal elements -/

section BisectionConjugation

open GroupoidConvolution GroupoidFullCStar GroupoidReducedCStar

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

private noncomputable def bisectionConjCc {B : Set (Quiver.Total C)} (hB : IsOpenBisection B)
    {k : GroupoidConvolution C} (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) (h : C₀(C, ℂ)) :
    C_c(C, ℂ) :=
  have := t2Space_of_isTopologicalGroupoid (C := C)
  let V := Quiver.Total.right '' B
  let hV : IsOpen V := IsEtaleGroupoid.isOpenMap_target B hB.1
  let e := hB.targetHomeomorph
  let φ : V → ℂ := fun y ↦ k (e.symm y).1 * star (k (e.symm y).1) * h (e.symm y).1.left
  let K : Set C := Quiver.Total.right '' tsupport (k : Quiver.Total C → ℂ)
  have hK : IsCompact K := k.hasCompactSupport.image IsTopologicalGroupoid.continuous_target
  have hφ_supp : ∀ y : V, y.1 ∉ K → φ y = 0 := fun y hyK ↦ by
    by_contra hne
    have hk0 : k (e.symm y).1 ≠ 0 := fun h0 ↦ hne (by simp [φ, h0])
    exact hyK ⟨_, subset_tsupport _ hk0, hB.targetHomeomorph_symm_right y⟩
  have hg_cont :
      Continuous fun y : C ↦ by classical exact if hy : y ∈ V then φ ⟨y, hy⟩ else 0 := by
    classical
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyV : y ∈ V
    · have hcontOn : ContinuousOn (fun y : C ↦ if hy : y ∈ V then φ ⟨y, hy⟩ else 0) V := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun z : V ↦ k (e.symm z).1 :=
          k.continuous.comp (continuous_subtype_val.comp e.symm.continuous)
        have h2 : Continuous fun z : V ↦ h (e.symm z).1.left :=
          (map_continuous h).comp (IsTopologicalGroupoid.continuous_source.comp
            (continuous_subtype_val.comp e.symm.continuous))
        refine ((h1.mul (continuous_star.comp h1)).mul h2).congr fun z ↦ ?_
        change φ z = if hz : z.1 ∈ V then φ ⟨z.1, hz⟩ else 0
        rw [dite_eq_left z.2]
      exact hcontOn.continuousAt (hV.mem_nhds hyV)
    · refine (continuousAt_const : ContinuousAt (fun _ : C ↦ (0 : ℂ)) y).congr
        (Filter.EventuallyEq.symm <| ?_)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hyK ↦ hyV (Set.image_mono hk hyK))]
        with z hz
      split_ifs with hzV
      · exact hφ_supp ⟨z, hzV⟩ hz
      · rfl
  ⟨⟨_, hg_cont⟩, hK.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ by
    classical
    by_contra hyK
    apply hy
    change (if hyV : y ∈ V then φ ⟨y, hyV⟩ else 0) = 0
    split_ifs with hyV
    · exact hφ_supp ⟨y, hyV⟩ hyK
    · rfl) hK.isClosed)⟩

omit [LocallyCompactSpace (Quiver.Total C)] in
private theorem bisectionConjCc_apply_right {B : Set (Quiver.Total C)} (hB : IsOpenBisection B)
    {k : GroupoidConvolution C} (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) (h : C₀(C, ℂ))
    {γ : Quiver.Total C} (hγ : γ ∈ B) :
    bisectionConjCc hB hk h γ.right = k γ * star (k γ) * h γ.left := by
  classical
  have hyV : γ.right ∈ Quiver.Total.right '' B := ⟨γ, hγ, rfl⟩
  change (if hy : γ.right ∈ Quiver.Total.right '' B then
    k (hB.targetHomeomorph.symm ⟨γ.right, hy⟩).1 *
      star (k (hB.targetHomeomorph.symm ⟨γ.right, hy⟩).1) *
      h (hB.targetHomeomorph.symm ⟨γ.right, hy⟩).1.left else 0) =
    k γ * star (k γ) * h γ.left
  rw [dite_eq_left hyV, hB.targetHomeomorph_symm_eq hγ hyV]

private noncomputable def bisectionConjCLM {B : Set (Quiver.Total C)} (hB : IsOpenBisection B)
    {k : GroupoidConvolution C} (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) :
    C₀(C, ℂ) →L[ℂ] C₀(C, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (bisectionConjCc hB hk h).toZeroAtInfty
      map_add' := fun h₁ h₂ ↦ by
        ext y
        classical
        change (if hy : y ∈ Quiver.Total.right '' B then
          k _ * star (k _) * (h₁ _ + h₂ _) else 0) =
          (if hy : y ∈ Quiver.Total.right '' B then k _ * star (k _) * h₁ _ else 0) +
          (if hy : y ∈ Quiver.Total.right '' B then k _ * star (k _) * h₂ _ else 0)
        split_ifs <;> ring
      map_smul' := fun c h ↦ by
        ext y
        classical
        change (if hy : y ∈ Quiver.Total.right '' B then
          k _ * star (k _) * (c * h _) else 0) =
          c * (if hy : y ∈ Quiver.Total.right '' B then k _ * star (k _) * h _ else 0)
        split_ifs <;> ring }
    (‖k.toZeroAtInfty‖ ^ 2)
    fun h ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (by positivity)]
      intro y
      classical
      change ‖if hy : y ∈ Quiver.Total.right '' B then
        k (hB.targetHomeomorph.symm ⟨y, hy⟩).1 *
          star (k (hB.targetHomeomorph.symm ⟨y, hy⟩).1) *
          h (hB.targetHomeomorph.symm ⟨y, hy⟩).1.left else 0‖ ≤ ‖k.toZeroAtInfty‖ ^ 2 * ‖h‖
      split_ifs with hy
      · let a := (hB.targetHomeomorph.symm ⟨y, hy⟩).1
        have hka : ‖k a‖ ≤ ‖k.toZeroAtInfty‖ := norm_apply_le_norm_toZeroAtInfty k a
        have hha : ‖h a.left‖ ≤ ‖h‖ := h.toBCF.norm_coe_le_norm a.left
        calc ‖k a * star (k a) * h a.left‖
            = ‖k a‖ * ‖k a‖ * ‖h a.left‖ := by rw [norm_mul, norm_mul, norm_star]
          _ = ‖k a‖ ^ 2 * ‖h a.left‖ := by rw [sq]
          _ ≤ ‖k.toZeroAtInfty‖ ^ 2 * ‖h‖ := by
              gcongr
      · rw [norm_zero]; positivity

private theorem mul_diagConvHom_mul_star_eq_bisectionConjCc {B : Set (Quiver.Total C)}
    (hB : IsOpenBisection B) {k : GroupoidConvolution C}
    (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) (h : C_c(C, ℂ)) :
    k * diagConvHom C h * star k = diagConvHom C (bisectionConjCc hB hk h.toZeroAtInfty) := by
  let V := Quiver.Total.right '' B
  let e := hB.targetHomeomorph
  refine ext fun γ ↦ ?_
  rw [GroupoidConvolution.mul_apply]
  classical
  rw [diagConvHom_def]
  split_ifs with hγu
  · rw [unitSet_def] at hγu
    obtain ⟨y, rfl⟩ := hγu
    have hterm : ∀ α : {α : Quiver.Total C // α.right = y},
        (k * diagConvHom C h) α.1 *
          (star k) (({ left := y, right := y, hom := 𝟙 y } : Quiver.Total C).comp
            ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm) =
        if hyV : y ∈ V then
          if α.1 = (e.symm ⟨y, hyV⟩).1 then
            bisectionConjCc hB hk h.toZeroAtInfty y else 0
        else 0 := by
      intro α
      rw [mul_diagConvHom_apply, star_apply]
      have hcomp :
          ({ left := α.1.left, right := α.1.right, hom := α.1.hom } : Quiver.Total C) =
          ⟨(({ left := y, right := y, hom := 𝟙 y } : Quiver.Total C).comp
            ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).right,
            (({ left := y, right := y, hom := 𝟙 y } : Quiver.Total C).comp
              ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).left,
            inv (({ left := y, right := y, hom := 𝟙 y } : Quiver.Total C).comp
              ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).hom⟩ := by
        rcases α with ⟨⟨xa, ya, fa⟩, ha⟩; dsimp only at ha; subst ha
        rw [Quiver.Total.comp_def]
        simp [eqToHom_refl]
      rw [← hcomp]
      by_cases hyV : y ∈ V
      · rw [dite_eq_left hyV]
        split_ifs with hα
        · rw [hα]
          change k (e.symm ⟨y, hyV⟩).1 * h (e.symm ⟨y, hyV⟩).1.left *
              star (k (e.symm ⟨y, hyV⟩).1) =
            if hy : y ∈ V then
              k (e.symm ⟨y, hy⟩).1 * star (k (e.symm ⟨y, hy⟩).1) *
                h.toZeroAtInfty (e.symm ⟨y, hy⟩).1.left
            else 0
          rw [dite_eq_left hyV]
          change k (e.symm ⟨y, hyV⟩).1 * h (e.symm ⟨y, hyV⟩).1.left *
              star (k (e.symm ⟨y, hyV⟩).1) =
            k (e.symm ⟨y, hyV⟩).1 * star (k (e.symm ⟨y, hyV⟩).1) * h (e.symm ⟨y, hyV⟩).1.left
          ring
        · by_cases hkα : k α.1 = 0
          · simp [hkα]
          · exact absurd (hB.2.2 (hk (subset_tsupport _ hkα)) (e.symm ⟨y, hyV⟩).2
              (α.2.trans (hB.targetHomeomorph_symm_right ⟨y, hyV⟩).symm)) hα
      · rw [dite_eq_right hyV]
        have hkα : k α.1 = 0 := Function.notMem_support.mp fun hs ↦
          hyV ⟨α.1, hk (subset_tsupport _ hs), α.2⟩
        simp [hkα]
    simp_rw [hterm]
    by_cases hyV : y ∈ V
    · simp_rw [dite_eq_left hyV]
      rw [finsum_eq_single _
        (⟨(e.symm ⟨y, hyV⟩).1, hB.targetHomeomorph_symm_right ⟨y, hyV⟩⟩ :
          {α : Quiver.Total C // α.right = y}) fun α hα ↦
            ite_eq_right (fun heq ↦ hα (Subtype.ext heq))]
      rw [ite_eq_left rfl]
    · simp_rw [dite_eq_right hyV]
      rw [finsum_zero]
      change 0 = if hy : y ∈ V then _ else 0
      rw [dite_eq_right hyV]
  · refine finsum_eq_zero_of_forall_eq_zero fun α ↦ ?_
    rw [mul_diagConvHom_apply, star_apply]
    by_cases hk1 : k α.1 = 0
    · simp [hk1]
    · have hcomp_not : (⟨(γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).right,
          (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).left,
          inv (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).hom⟩ : Quiver.Total C) ∉ B := by
        intro hmem
        have hleft : α.1.left = (⟨(γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).right,
            (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).left,
            inv (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).hom⟩ :
              Quiver.Total C).left := by
          dsimp only
          rw [Quiver.Total.comp_right]
        have heq := hB.2.1 (hk (subset_tsupport _ hk1)) hmem hleft
        rcases α with ⟨⟨xa, ya, fa⟩, hα⟩; rcases γ with ⟨xg, yg, fg⟩
        dsimp only at hα; subst hα
        rw [Quiver.Total.comp_def] at heq
        dsimp only [eqToHom_refl, Category.id_comp] at heq
        simp only [Quiver.Total.mk.injEq] at heq
        obtain ⟨-, hxy, hhom⟩ := heq
        subst hxy
        have hhom' : fa = fa ≫ inv fg := by
          simpa [IsIso.inv_comp, IsIso.inv_inv] using eq_of_heq hhom
        have hcancel : inv fg = 𝟙 ya := by
          calc inv fg = inv fa ≫ (fa ≫ inv fg) := by simp
            _ = inv fa ≫ fa := by rw [← hhom']
            _ = 𝟙 ya := by simp
        have hfg : fg = 𝟙 ya := by
          simpa [hcancel] using (IsIso.inv_inv (f := fg)).symm
        subst hfg
        exact hγu (unit_mem_unitSet ya)
      have hk2 : k ⟨(γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).right,
          (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).left,
          inv (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm).hom⟩ = 0 :=
        Function.notMem_support.mp fun hs ↦ hcomp_not (hk (subset_tsupport _ hs))
      simp [hk2]

/-- Conjugating a diagonal element `diagConvHom C h` by a convolution element `k` supported on
an open bisection `B` yields a diagonal element `diagConvHom C g` with
`g (γ.right) = (k γ * star (k γ)) * h (γ.left)` for `γ ∈ B`. -/
theorem GroupoidConvolution.exists_diagConvHom_mul_star_of_isOpenBisection
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {k : GroupoidConvolution C}
    (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) (h : C_c(C, ℂ)) :
    ∃ g : C_c(C, ℂ),
      k * diagConvHom C h * star k = diagConvHom C g ∧
        ∀ γ ∈ B, g γ.right = k γ * star (k γ) * h γ.left :=
  ⟨bisectionConjCc hB hk h.toZeroAtInfty,
    mul_diagConvHom_mul_star_eq_bisectionConjCc hB hk h,
    fun _ hγ ↦ bisectionConjCc_apply_right hB hk h.toZeroAtInfty hγ⟩

/-- In `GroupoidFullCStar C`, conjugating `diagFullHom C h` by an open-bisection element
`toFullCStar C k` produces `diagFullHom C g` with
`g γ.right = k γ * star (k γ) * h γ.left`. -/
theorem GroupoidFullCStar.exists_diagFullHom_mul_star_of_isOpenBisection
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {k : GroupoidConvolution C}
    (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) (h : C₀(C, ℂ)) :
    ∃ g : C₀(C, ℂ),
      toFullCStar C k * diagFullHom C h * toFullCStar C (star k) = diagFullHom C g ∧
        ∀ γ ∈ B, g γ.right = k γ * star (k γ) * h γ.left := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  let Φ := bisectionConjCLM hB hk
  refine ⟨Φ h, ?_, fun _ hγ ↦ bisectionConjCc_apply_right hB hk h hγ⟩
  have hc1 : Continuous fun f : C₀(C, ℂ) ↦
      toFullCStar C k * diagFullHom C f * toFullCStar C (star k) :=
    (continuous_const.mul continuous_diagFullHom).mul continuous_const
  have hc2 : Continuous fun f : C₀(C, ℂ) ↦ diagFullHom C (Φ f) :=
    continuous_diagFullHom.comp Φ.continuous
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq hc1 hc2) fun h₀ ↦ ?_
  change toFullCStar C k * diagFullHom C h₀.toZeroAtInfty * toFullCStar C (star k) =
    diagFullHom C (bisectionConjCc hB hk h₀.toZeroAtInfty).toZeroAtInfty
  rw [diagFullHom_toZeroAtInfty, diagFullHom_toZeroAtInfty, ← map_mul, ← map_mul,
    mul_diagConvHom_mul_star_eq_bisectionConjCc hB hk h₀]

/-- In `GroupoidReducedCStar C`, conjugating `diagReducedHom C h` by an open-bisection element
`toReducedCStar C k` produces `diagReducedHom C g` with
`g γ.right = k γ * star (k γ) * h γ.left`. -/
theorem GroupoidReducedCStar.exists_diagReducedHom_mul_star_of_isOpenBisection
    {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) {k : GroupoidConvolution C}
    (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B) (h : C₀(C, ℂ)) :
    ∃ g : C₀(C, ℂ),
      toReducedCStar C k * diagReducedHom C h * toReducedCStar C (star k) = diagReducedHom C g ∧
        ∀ γ ∈ B, g γ.right = k γ * star (k γ) * h γ.left := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  let Φ := bisectionConjCLM hB hk
  refine ⟨Φ h, ?_, fun _ hγ ↦ bisectionConjCc_apply_right hB hk h hγ⟩
  have hdiag : Continuous (diagReducedHom C) := by
    rw [diagReducedHom_def]
    exact GroupoidFullCStar.continuous_extendDiagHom (toReducedCStar C)
  have hc1 : Continuous fun f : C₀(C, ℂ) ↦
      toReducedCStar C k * diagReducedHom C f * toReducedCStar C (star k) :=
    (continuous_const.mul hdiag).mul continuous_const
  have hc2 : Continuous fun f : C₀(C, ℂ) ↦ diagReducedHom C (Φ f) :=
    hdiag.comp Φ.continuous
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq hc1 hc2) fun h₀ ↦ ?_
  change toReducedCStar C k * diagReducedHom C h₀.toZeroAtInfty * toReducedCStar C (star k) =
    diagReducedHom C (bisectionConjCc hB hk h₀.toZeroAtInfty).toZeroAtInfty
  rw [diagReducedHom_toZeroAtInfty, diagReducedHom_toZeroAtInfty, ← map_mul, ← map_mul,
    mul_diagConvHom_mul_star_eq_bisectionConjCc hB hk h₀]

end BisectionConjugation

end CStarAlgebra
