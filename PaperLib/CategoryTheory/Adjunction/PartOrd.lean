/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Adjunction.Preorder
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Order.Category.PartOrd

/-!
# Poset Reflections, Thin Skeletal Categories, and Two-Cycle Separation

Composing the arrow-reachability preorder reflection `Cat.toPreord` with antisymmetrization
`preordToPartOrd` defines the universal poset reflection `Cat.toPartOrd : Cat.{v, u} ⥤ PartOrd.{u}`.
All results are proved under standard Lean axioms.

This module establishes:
1. **Reflectivity of `PartOrd` in `Cat`**: `Cat.toPartOrdAdj` exhibits `PartOrd.{u}` as a full
   reflective subcategory of `Cat.{u, u}` (`instReflectivePartOrdToCat`) whose essential image
   consists precisely of small categories that are both thin and skeletal
   (`partOrdToCat_skeletal`, `partOrdToCat_essImage_iff_isThin_and_skeletal`,
   `isIso_toPartOrdAdj_unit_app_iff_isThin_and_skeletal`).
2. **Comparison of isomorphism classes and poset reflection**: for any category `C`, the canonical
   quotient map `HomPreorder.isomorphismClassesToAntisymmetrization C` from
   `Quotient (isIsomorphicSetoid C)` to `Antisymmetrization (HomPreorder C) (· ≤ ·)` is surjective;
   when `[Quiver.IsThin C]`, it upgrades to a bijection
   `HomPreorder.isomorphismClassesEquivAntisymmetrization C`, yielding categorical and order
   equivalences `Skeleton C ≌ Antisymmetrization (HomPreorder C) (· ≤ ·)` and
   `HomPreorder (Skeleton C) ≃o Antisymmetrization (HomPreorder C) (· ≤ ·)`.
3. **Sharp separation on the directed two-cycle quiver**: on `Paths TwoCycleQuiver`, the two
   vertices are mutually reachable yet non-isomorphic (`TwoCycleQuiver.isEmpty_iso_false_true`),
   showing that `HomPreorder.isomorphismClassesToAntisymmetrization` is not injective without
   thinness, alongside `[Nontrivial]` positive and separation witnesses on `Fin 2` and
   `Codiscrete Bool`.

## Main definitions

- `PaperLib.CategoryTheory.Cat.toPartOrd`, `PaperLib.CategoryTheory.Cat.toPartOrdAdj`,
  `PaperLib.CategoryTheory.instReflectivePartOrdToCat`
- `PaperLib.CategoryTheory.HomPreorder.isomorphismClassesToAntisymmetrization`,
  `PaperLib.CategoryTheory.HomPreorder.isomorphismClassesEquivAntisymmetrization`,
  `PaperLib.CategoryTheory.HomPreorder.thinSkeletonOrderIsoAntisymmetrization`,
  `PaperLib.CategoryTheory.HomPreorder.skeletonEquivalenceAntisymmetrization`,
  `PaperLib.CategoryTheory.HomPreorder.skeletonHomPreorderOrderIsoAntisymmetrization`
- `PaperLib.CategoryTheory.TwoCycleQuiver`, `PaperLib.CategoryTheory.TwoCycleQuiver.pathLenOne`,
  `PaperLib.CategoryTheory.TwoCycleQuiver.pathLenThree`

## Main results

- `PaperLib.CategoryTheory.partOrdToCat_skeletal`,
  `PaperLib.CategoryTheory.partOrdToCat_essImage_iff_isThin_and_skeletal`,
  `PaperLib.CategoryTheory.isIso_toPartOrdAdj_unit_app_iff_isThin_and_skeletal`
- `PaperLib.CategoryTheory.HomPreorder.isomorphismClassesToAntisymmetrization_surjective`,
  `PaperLib.CategoryTheory.HomPreorder.isIsomorphic_iff_antisymmRel_of_isThin`,
  `PaperLib.CategoryTheory.HomPreorder.isomorphismClassesToAntisymmetrization_bijective`
- `PaperLib.CategoryTheory.TwoCycleQuiver.isEmpty_self_hom`,
  `PaperLib.CategoryTheory.TwoCycleQuiver.pathLenOne_ne_pathLenThree`,
  `PaperLib.CategoryTheory.TwoCycleQuiver.not_isThin_paths`,
  `PaperLib.CategoryTheory.TwoCycleQuiver.antisymmetrization_false_eq_true`,
  `PaperLib.CategoryTheory.TwoCycleQuiver.isEmpty_iso_false_true`,
  `PaperLib.CategoryTheory.TwoCycleQuiver.not_injective_isomorphismClassesToAntisymmetrization`
- `PaperLib.CategoryTheory.partOrdToCat_essImage_fin_two`,
  `PaperLib.CategoryTheory.preordToCat_essImage_and_not_partOrdToCat_essImage_codiscrete_bool`

## References

* [S. Mac Lane, *Categories for the Working Mathematician*][maclane1971] (1971), Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, doi:10.1007/978-1-4612-9839-7.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics and its Applications 50, Cambridge University Press,
  doi:10.1017/cbo9780511525858, ISBN 0-521-44178-1.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, doi:10.1017/cbo9780511809088.

## Tags

poset, partial order, thin category, skeletal category, reflective subcategory, adjunction
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

/-! ### 1. Poset Reflection Functor and Adjunction -/

namespace Cat

/-- The poset reflection functor `Cat.{v, u} ⥤ PartOrd.{u}`, defined by composing `Cat.toPreord`
with `preordToPartOrd` (antisymmetrization). -/
@[expose]
def toPartOrd : _root_.CategoryTheory.Cat.{v, u} ⥤ PartOrd.{u} :=
  Cat.toPreord.{v, u} ⋙ preordToPartOrd.{u}

/-- Definitional formula for `Cat.toPartOrd`. -/
theorem toPartOrd_def : Cat.toPartOrd.{v, u} = Cat.toPreord.{v, u} ⋙ preordToPartOrd.{u} := rfl

/-- Object action of `Cat.toPartOrd`. -/
@[simp, grind =]
theorem toPartOrd_obj (C : _root_.CategoryTheory.Cat.{v, u}) :
    Cat.toPartOrd.{v, u}.obj C = PartOrd.of (Antisymmetrization (HomPreorder C) (· ≤ ·)) := rfl

/-- Morphism action of `Cat.toPartOrd`. -/
@[simp, grind =]
theorem toPartOrd_map {C D : _root_.CategoryTheory.Cat.{v, u}} (F : C ⟶ D) :
    Cat.toPartOrd.{v, u}.map F =
      PartOrd.ofHom (Functor.mapHomPreorder F.toFunctor).antisymmetrization := rfl

/-- On small categories, `Cat.toPartOrd` is left adjoint to the composite embedding
`forget₂ PartOrd Preord ⋙ preordToCat`. -/
@[expose]
def toPartOrdAdj : Cat.toPartOrd.{u, u} ⊣ forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u} :=
  Cat.toPreordAdj.{u}.comp preordToPartOrdForgetAdjunction.{u}

/-- Definitional formula for `Cat.toPartOrdAdj`. -/
theorem toPartOrdAdj_def :
    Cat.toPartOrdAdj.{u} = Cat.toPreordAdj.{u}.comp preordToPartOrdForgetAdjunction.{u} := rfl

end Cat

/-- The forgetful functor `forget₂ PartOrd Preord` is full. -/
scoped instance instFullForgetToPreord : (forget₂ PartOrd.{u} Preord.{u}).Full where
  map_surjective f := ⟨PartOrd.ofHom f.hom, rfl⟩

/-- The forgetful functor `forget₂ PartOrd Preord` is faithful. -/
scoped instance instFaithfulForgetToPreord : (forget₂ PartOrd.{u} Preord.{u}).Faithful where
  map_injective h := PartOrd.Hom.ext (congrArg Preord.Hom.hom h)

/-- The composite embedding `forget₂ PartOrd Preord ⋙ preordToCat` is full. -/
scoped instance instFullPartOrdToCat : (forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}).Full :=
  inferInstance

/-- The composite embedding `forget₂ PartOrd Preord ⋙ preordToCat` is faithful. -/
scoped instance instFaithfulPartOrdToCat :
    (forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}).Faithful :=
  inferInstance

/-- The composite embedding `forget₂ PartOrd Preord ⋙ preordToCat` exhibits `PartOrd.{u}` as a full
reflective subcategory of `Cat.{u, u}` with reflector `Cat.toPartOrd`. -/
noncomputable scoped instance instReflectivePartOrdToCat :
    Reflective (forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}) where
  L := Cat.toPartOrd.{u, u}
  adj := Cat.toPartOrdAdj.{u}

namespace Cat

/-- The counit `Cat.toPartOrdAdj.counit` is a natural isomorphism on `PartOrd.{u}`. -/
noncomputable instance instIsIsoToPartOrdAdjCounit : IsIso Cat.toPartOrdAdj.{u}.counit :=
  NatIso.isIso_of_isIso_app _

end Cat

/-! ### 2. Characterization of Essential Image as Thin Skeletal Categories -/

section PosetEssentialImage

private theorem skeletal_of_catIso {C D : _root_.CategoryTheory.Cat.{u, u}} (e : C ≅ D)
    (hD : Skeletal D) :
    Skeletal C := by
  intro X Y ⟨f⟩
  have hXY : e.hom.toFunctor.obj X = e.hom.toFunctor.obj Y :=
    hD ⟨e.hom.toFunctor.mapIso f⟩
  have h1 : e.inv.toFunctor.obj (e.hom.toFunctor.obj X) = X :=
    _root_.CategoryTheory.Functor.congr_obj congr($(e.hom_inv_id).toFunctor) X
  have h2 : e.inv.toFunctor.obj (e.hom.toFunctor.obj Y) = Y :=
    _root_.CategoryTheory.Functor.congr_obj congr($(e.hom_inv_id).toFunctor) Y
  exact h1.symm.trans ((congrArg e.inv.toFunctor.obj hXY).trans h2)

/-- Every partially ordered set `P`, viewed as a small category via
`forget₂ PartOrd Preord ⋙ preordToCat`, is skeletal. -/
theorem partOrdToCat_skeletal (P : PartOrd.{u}) :
    Skeletal ((forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}).obj P) :=
  fun _ _ ⟨e⟩ ↦ @Iso.to_eq P.carrier P.str _ _ e

/-- A small category `C` belongs to the essential image of the poset embedding
`forget₂ PartOrd Preord ⋙ preordToCat : PartOrd.{u} ⥤ Cat.{u, u}` if and only if `C` is both thin
and skeletal. -/
theorem partOrdToCat_essImage_iff_isThin_and_skeletal (C : Type u) [Category.{u} C] :
    (forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}).essImage
        (_root_.CategoryTheory.Cat.of C) ↔
      Quiver.IsThin C ∧ Skeletal C := by
  refine ⟨fun ⟨P, ⟨e⟩⟩ ↦ ?_, fun ⟨hThin, hSkel⟩ ↦ ?_⟩
  · have hP : Quiver.IsThin ((forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}).obj P) :=
      fun X Y ↦ Preorder.subsingleton_hom (α := P.carrier) X Y
    exact ⟨(Equivalence.isThin_iff (_root_.CategoryTheory.Cat.equivOfIso e)).mp hP,
      skeletal_of_catIso e.symm (partOrdToCat_skeletal P)⟩
  · let instPO : PartialOrder (HomPreorder C) :=
      { HomPreorder.instPreorder C with
        le_antisymm := fun x y hxy hyx ↦
          let ⟨f⟩ := HomPreorder.le_iff.mp hxy
          let ⟨g⟩ := HomPreorder.le_iff.mp hyx
          HomPreorder.ext (hSkel ⟨@iso_of_both_ways C _ hThin x.as y.as f g⟩) }
    let P₀ : PartOrd.{u} := @PartOrd.of (HomPreorder C) instPO
    refine ⟨P₀, ⟨?_⟩⟩
    refine _root_.CategoryTheory.Cat.isoOfEquiv
      (C := (forget₂ PartOrd.{u} Preord.{u} ⋙ preordToCat.{u}).obj P₀)
      (D := _root_.CategoryTheory.Cat.of C)
      { functor :=
          { obj x := x.as
            map u := Classical.choice (HomPreorder.le_iff.mp (leOfHom u))
            map_id _ := @Subsingleton.elim _ (hThin _ _) _ _
            map_comp _ _ := @Subsingleton.elim _ (hThin _ _) _ _ }
        inverse := toHomPreorder C
        unitIso := Iso.refl _
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
          (fun _ ↦ @Subsingleton.elim _ (hThin _ _) _ _) }
      (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For a small category `C`, the unit component `Cat.toPartOrdAdj.unit.app (Cat.of C)` is an
isomorphism in `Cat` if and only if `C` is both thin and skeletal. -/
theorem isIso_toPartOrdAdj_unit_app_iff_isThin_and_skeletal (C : Type u) [Category.{u} C] :
    IsIso (Cat.toPartOrdAdj.{u}.unit.app (_root_.CategoryTheory.Cat.of C)) ↔
      Quiver.IsThin C ∧ Skeletal C :=
  Cat.toPartOrdAdj.{u}.isIso_unit_app_iff_mem_essImage.trans
    (partOrdToCat_essImage_iff_isThin_and_skeletal C)

end PosetEssentialImage

/-! ### 3. Comparison of Isomorphism Classes, Skeletons, and Poset Reflections -/

namespace HomPreorder

/-- Canonical quotient map `Π_C` from isomorphism classes `Quotient (isIsomorphicSetoid C)` to the
poset reflection `Antisymmetrization (HomPreorder C) (· ≤ ·)`, sending `⟦X⟧` to
`toAntisymmetrization (· ≤ ·) (HomPreorder.of X)`. -/
@[expose]
def isomorphismClassesToAntisymmetrization (C : Type u) [Category.{v} C] :
    _root_.Quotient (isIsomorphicSetoid C) → Antisymmetrization (HomPreorder C) (· ≤ ·) :=
  _root_.Quotient.lift (s := isIsomorphicSetoid C)
    (fun X ↦ toAntisymmetrization (· ≤ ·) (of X))
    (fun _ _ ⟨e⟩ ↦ (toAntisymmetrization_eq _ _ _).mpr
      ⟨HomPreorder.le_iff.mpr ⟨e.hom⟩, HomPreorder.le_iff.mpr ⟨e.inv⟩⟩)

/-- Definitional formula for `HomPreorder.isomorphismClassesToAntisymmetrization`. -/
theorem isomorphismClassesToAntisymmetrization_def (C : Type u) [Category.{v} C] :
    isomorphismClassesToAntisymmetrization C =
      _root_.Quotient.lift (s := isIsomorphicSetoid C)
        (fun X ↦ toAntisymmetrization (· ≤ ·) (of X))
        (fun _ _ ⟨e⟩ ↦ (toAntisymmetrization_eq _ _ _).mpr
          ⟨HomPreorder.le_iff.mpr ⟨e.hom⟩, HomPreorder.le_iff.mpr ⟨e.inv⟩⟩) := rfl

/-- Evaluation of `HomPreorder.isomorphismClassesToAntisymmetrization C` on an iso class. -/
@[simp, grind =]
theorem isomorphismClassesToAntisymmetrization_mk {C : Type u} [Category.{v} C] (X : C) :
    isomorphismClassesToAntisymmetrization C (_root_.Quotient.mk (isIsomorphicSetoid C) X) =
      toAntisymmetrization (· ≤ ·) (of X) := rfl

/-- For every category `C`, `HomPreorder.isomorphismClassesToAntisymmetrization C` is surjective. -/
theorem isomorphismClassesToAntisymmetrization_surjective (C : Type u) [Category.{v} C] :
    Function.Surjective (isomorphismClassesToAntisymmetrization C) := by
  intro z
  induction z using Antisymmetrization.ind with
  | _ x => exact ⟨_root_.Quotient.mk (isIsomorphicSetoid C) x.as, rfl⟩

/-- In a thin category `C`, two objects are isomorphic if and only if they are mutually reachable in
`HomPreorder C`. -/
theorem isIsomorphic_iff_antisymmRel_of_isThin {C : Type u} [Category.{v} C] [Quiver.IsThin C]
    {X Y : C} :
    IsIsomorphic X Y ↔ AntisymmRel (· ≤ ·) (of X) (of Y) := by
  rw [antisymmRel_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨⟨e.hom⟩, ⟨e.inv⟩⟩, fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ⟨iso_of_both_ways f g⟩⟩

/-- When `C` is thin, `HomPreorder.isomorphismClassesToAntisymmetrization C` upgrades to an explicit
bijection `Quotient (isIsomorphicSetoid C) ≃ Antisymmetrization (HomPreorder C) (· ≤ ·)`. -/
@[expose]
def isomorphismClassesEquivAntisymmetrization (C : Type u) [Category.{v} C] [Quiver.IsThin C] :
    _root_.Quotient (isIsomorphicSetoid C) ≃ Antisymmetrization (HomPreorder C) (· ≤ ·) where
  toFun := isomorphismClassesToAntisymmetrization C
  invFun := _root_.Quotient.lift (s := AntisymmRel.setoid (HomPreorder C) (· ≤ ·))
    (fun x ↦ _root_.Quotient.mk (isIsomorphicSetoid C) x.as) fun _ _ h ↦
      let ⟨⟨f⟩, ⟨g⟩⟩ := antisymmRel_iff.mp h
      _root_.Quotient.sound ⟨iso_of_both_ways f g⟩
  left_inv q := _root_.Quotient.inductionOn' q fun _ ↦ rfl
  right_inv z := _root_.Quotient.inductionOn' z fun x ↦ by cases x; rfl

/-- Definitional formula for the forward map of `isomorphismClassesEquivAntisymmetrization`. -/
theorem isomorphismClassesEquivAntisymmetrization_def (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    (isomorphismClassesEquivAntisymmetrization C :
      _root_.Quotient (isIsomorphicSetoid C) → Antisymmetrization (HomPreorder C) (· ≤ ·)) =
      isomorphismClassesToAntisymmetrization C := rfl

/-- Forward application of `HomPreorder.isomorphismClassesEquivAntisymmetrization C`. -/
@[simp, grind =]
theorem isomorphismClassesEquivAntisymmetrization_apply {C : Type u} [Category.{v} C]
    [Quiver.IsThin C] (q : _root_.Quotient (isIsomorphicSetoid C)) :
    isomorphismClassesEquivAntisymmetrization C q = isomorphismClassesToAntisymmetrization C q :=
  rfl

/-- Evaluation of `(isomorphismClassesEquivAntisymmetrization C).symm` on an equivalence class. -/
@[simp, grind =]
theorem isomorphismClassesEquivAntisymmetrization_symm_mk {C : Type u} [Category.{v} C]
    [Quiver.IsThin C] (x : HomPreorder C) :
    (isomorphismClassesEquivAntisymmetrization C).symm (toAntisymmetrization (· ≤ ·) x) =
      _root_.Quotient.mk (isIsomorphicSetoid C) x.as := rfl

/-- When `C` is thin, `HomPreorder.isomorphismClassesToAntisymmetrization C` is bijective. -/
theorem isomorphismClassesToAntisymmetrization_bijective (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    Function.Bijective (isomorphismClassesToAntisymmetrization C) :=
  (isomorphismClassesEquivAntisymmetrization C).bijective

/-- Order-isomorphism `ThinSkeleton C ≃o Antisymmetrization (HomPreorder C) (· ≤ ·)` for a thin
category `C`. -/
@[expose]
def thinSkeletonOrderIsoAntisymmetrization (C : Type u) [Category.{v} C] [Quiver.IsThin C] :
    ThinSkeleton C ≃o Antisymmetrization (HomPreorder C) (· ≤ ·) where
  toEquiv := isomorphismClassesEquivAntisymmetrization C
  map_rel_iff' {a b} := _root_.Quotient.inductionOn₂' a b fun _ _ ↦ HomPreorder.le_iff

/-- Definitional formula for `(thinSkeletonOrderIsoAntisymmetrization C).toEquiv`. -/
theorem thinSkeletonOrderIsoAntisymmetrization_def (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    (thinSkeletonOrderIsoAntisymmetrization C).toEquiv =
      isomorphismClassesEquivAntisymmetrization C := rfl

/-- Evaluation of `thinSkeletonOrderIsoAntisymmetrization C` on `ThinSkeleton.mk X`. -/
@[simp, grind =]
theorem thinSkeletonOrderIsoAntisymmetrization_mk {C : Type u} [Category.{v} C]
    [Quiver.IsThin C] (X : C) :
    thinSkeletonOrderIsoAntisymmetrization C (ThinSkeleton.mk X) =
      toAntisymmetrization (· ≤ ·) (of X) := rfl

/-- When `C` is thin, the categorical skeleton `Skeleton C` is equivalent as a category to the poset
reflection `Antisymmetrization (HomPreorder C) (· ≤ ·)`. -/
@[expose]
noncomputable def skeletonEquivalenceAntisymmetrization (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    Skeleton C ≌ Antisymmetrization (HomPreorder C) (· ≤ ·) :=
  (skeletonEquivalence C).trans <|
    (ThinSkeleton.equivalence C).symm.trans
      (thinSkeletonOrderIsoAntisymmetrization C).equivalence

/-- Definitional formula for `HomPreorder.skeletonEquivalenceAntisymmetrization`. -/
theorem skeletonEquivalenceAntisymmetrization_def (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    skeletonEquivalenceAntisymmetrization C =
      ((skeletonEquivalence C).trans <|
        (ThinSkeleton.equivalence C).symm.trans
          (thinSkeletonOrderIsoAntisymmetrization C).equivalence) := rfl

/-- When `C` is thin, the arrow-reachability preorder `HomPreorder (Skeleton C)` of its categorical
skeleton is order-isomorphic to `Antisymmetrization (HomPreorder C) (· ≤ ·)`. -/
@[expose]
noncomputable def skeletonHomPreorderOrderIsoAntisymmetrization (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    HomPreorder (Skeleton C) ≃o Antisymmetrization (HomPreorder C) (· ≤ ·) where
  toFun x := (skeletonEquivalenceAntisymmetrization C).functor.obj x.as
  invFun z := of ((skeletonEquivalenceAntisymmetrization C).inverse.obj z)
  left_inv x := by
    ext
    exact skeleton_skeletal C ⟨((skeletonEquivalenceAntisymmetrization C).unitIso.app x.as).symm⟩
  right_inv z := ((skeletonEquivalenceAntisymmetrization C).counitIso.app z).to_eq
  map_rel_iff' {x y} := by
    rw [HomPreorder.le_iff]
    refine ⟨fun h ↦ ?_,
      fun ⟨f⟩ ↦ leOfHom ((skeletonEquivalenceAntisymmetrization C).functor.map f)⟩
    exact ⟨(skeletonEquivalenceAntisymmetrization C).unit.app x.as ≫
      (skeletonEquivalenceAntisymmetrization C).inverse.map (homOfLE h) ≫
      (skeletonEquivalenceAntisymmetrization C).unitInv.app y.as⟩

/-- Definitional formula for `HomPreorder.skeletonHomPreorderOrderIsoAntisymmetrization`. -/
theorem skeletonHomPreorderOrderIsoAntisymmetrization_def (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] (x : HomPreorder (Skeleton C)) :
    skeletonHomPreorderOrderIsoAntisymmetrization C x =
      (skeletonEquivalenceAntisymmetrization C).functor.obj x.as := rfl

/-- Forward application of `skeletonHomPreorderOrderIsoAntisymmetrization C`. -/
@[simp, grind =]
theorem skeletonHomPreorderOrderIsoAntisymmetrization_apply {C : Type u} [Category.{v} C]
    [Quiver.IsThin C] (x : HomPreorder (Skeleton C)) :
    skeletonHomPreorderOrderIsoAntisymmetrization C x =
      (skeletonEquivalenceAntisymmetrization C).functor.obj x.as := rfl

/-- Inverse application of `skeletonHomPreorderOrderIsoAntisymmetrization C`. -/
@[simp, grind =]
theorem skeletonHomPreorderOrderIsoAntisymmetrization_symm_apply {C : Type u} [Category.{v} C]
    [Quiver.IsThin C] (z : Antisymmetrization (HomPreorder C) (· ≤ ·)) :
    (skeletonHomPreorderOrderIsoAntisymmetrization C).symm z =
      of ((skeletonEquivalenceAntisymmetrization C).inverse.obj z) := rfl

end HomPreorder

/-! ### 4. Directed Two-Cycle Quiver and Non-Vacuity / Separation Witnesses -/

/-- The directed two-cycle quiver on `Bool`, having one generating arrow `false ⟶ true`, one
generating arrow `true ⟶ false`, and no self-loops. -/
@[ext]
structure TwoCycleQuiver : Type where
  /-- Wrap a Boolean vertex as a vertex of `TwoCycleQuiver`. -/
  of ::
  /-- Extract the underlying Boolean vertex. -/
  as : Bool

namespace TwoCycleQuiver

/-- Coercion from `Bool` to `TwoCycleQuiver`. -/
scoped instance instCoeBool : Coe Bool TwoCycleQuiver :=
  ⟨of⟩

/-- `TwoCycleQuiver` is inhabited by `false`. -/
instance instInhabited : Inhabited TwoCycleQuiver :=
  ⟨(false : TwoCycleQuiver)⟩

/-- `TwoCycleQuiver` has two distinct vertices `false` and `true`. -/
instance instNontrivial : Nontrivial TwoCycleQuiver :=
  ⟨⟨(false : TwoCycleQuiver), (true : TwoCycleQuiver), fun h ↦ Bool.false_ne_true (congrArg as h)⟩⟩

/-- Generating arrows of `TwoCycleQuiver`: one arrow `false ⟶ true` and one arrow `true ⟶ false`,
with empty self-loop types. -/
inductive Hom : TwoCycleQuiver → TwoCycleQuiver → Type
  /-- The unique generating arrow `false ⟶ true` in `TwoCycleQuiver`. -/
  | toTrue : Hom (false : TwoCycleQuiver) (true : TwoCycleQuiver)
  /-- The unique generating arrow `true ⟶ false` in `TwoCycleQuiver`. -/
  | toFalse : Hom (true : TwoCycleQuiver) (false : TwoCycleQuiver)

/-- Quiver structure on `TwoCycleQuiver`. -/
instance instQuiver : Quiver TwoCycleQuiver where
  Hom := Hom

/-- Coercion from `Bool` to the free path category `Paths TwoCycleQuiver`. -/
scoped instance instCoeBoolPaths : Coe Bool (Paths TwoCycleQuiver) :=
  ⟨fun b ↦ (Paths.of TwoCycleQuiver).obj (of b)⟩

/-- `TwoCycleQuiver` has no self-loops on either vertex. -/
theorem isEmpty_self_hom (v : TwoCycleQuiver) : IsEmpty (v ⟶ v) := by
  rcases v with ⟨false | true⟩ <;> exact ⟨fun f ↦ by nomatch f⟩

/-- The free path category `Paths TwoCycleQuiver` is nontrivial. -/
instance instNontrivialPaths : Nontrivial (Paths TwoCycleQuiver) :=
  ⟨⟨(false : Paths TwoCycleQuiver), (true : Paths TwoCycleQuiver),
    fun h ↦ Bool.false_ne_true (congrArg as h)⟩⟩

/-- The generating path `false ⟶ true` of length `1` in `Paths TwoCycleQuiver`. -/
@[expose]
def pathLenOne : ((false : Paths TwoCycleQuiver) ⟶ (true : Paths TwoCycleQuiver)) :=
  (Paths.of TwoCycleQuiver).map Hom.toTrue

/-- Definitional formula for `TwoCycleQuiver.pathLenOne`. -/
theorem pathLenOne_def : pathLenOne = (Paths.of TwoCycleQuiver).map Hom.toTrue := rfl

/-- The composite path `false ⟶ true ⟶ false ⟶ true` of length `3` in `Paths TwoCycleQuiver`. -/
@[expose]
def pathLenThree : ((false : Paths TwoCycleQuiver) ⟶ (true : Paths TwoCycleQuiver)) :=
  (Paths.of TwoCycleQuiver).map Hom.toTrue ≫
    (Paths.of TwoCycleQuiver).map Hom.toFalse ≫
    (Paths.of TwoCycleQuiver).map Hom.toTrue

/-- Definitional formula for `TwoCycleQuiver.pathLenThree`. -/
theorem pathLenThree_def :
    pathLenThree =
      (Paths.of TwoCycleQuiver).map Hom.toTrue ≫
        (Paths.of TwoCycleQuiver).map Hom.toFalse ≫
        (Paths.of TwoCycleQuiver).map Hom.toTrue := rfl

/-- The parallel paths `pathLenOne` and `pathLenThree` in `Paths TwoCycleQuiver` are distinct
because their path lengths are `1` and `3`. -/
theorem pathLenOne_ne_pathLenThree : pathLenOne ≠ pathLenThree := by
  intro h
  have hlen :
      Quiver.Path.length (a := (false : TwoCycleQuiver)) (b := (true : TwoCycleQuiver))
          pathLenOne =
        Quiver.Path.length (a := (false : TwoCycleQuiver)) (b := (true : TwoCycleQuiver))
          pathLenThree :=
    congrArg (Quiver.Path.length (a := (false : TwoCycleQuiver)) (b := (true : TwoCycleQuiver))) h
  nomatch hlen

/-- The free path category `Paths TwoCycleQuiver` is not thin. -/
theorem not_isThin_paths : ¬ Quiver.IsThin (Paths TwoCycleQuiver) := by
  intro h
  exact pathLenOne_ne_pathLenThree
    (@Subsingleton.elim _ (h (false : Paths TwoCycleQuiver) (true : Paths TwoCycleQuiver)) _ _)

/-- In the poset reflection `Antisymmetrization (HomPreorder (Paths TwoCycleQuiver)) (· ≤ ·)`, the
classes of `false` and `true` coincide because generating arrows exist in both directions. -/
theorem antisymmetrization_false_eq_true :
    (toAntisymmetrization (· ≤ ·)
        (HomPreorder.of (false : Paths TwoCycleQuiver)) :
      Antisymmetrization (HomPreorder (Paths TwoCycleQuiver)) (· ≤ ·)) =
      toAntisymmetrization (· ≤ ·) (HomPreorder.of (true : Paths TwoCycleQuiver)) :=
  (toAntisymmetrization_eq _ _ _).mpr
    ⟨HomPreorder.le_iff.mpr ⟨(Paths.of TwoCycleQuiver).map Hom.toTrue⟩,
     HomPreorder.le_iff.mpr ⟨(Paths.of TwoCycleQuiver).map Hom.toFalse⟩⟩

/-- Despite being mutually reachable, the vertices `false` and `true` are not isomorphic in
`Paths TwoCycleQuiver`: any inverse pair `p.comp q = Quiver.Path.nil` would force `p.length = 0`,
whereas `false ≠ true`. -/
theorem isEmpty_iso_false_true :
    IsEmpty ((false : Paths TwoCycleQuiver) ≅ (true : Paths TwoCycleQuiver)) := by
  refine ⟨fun e ↦ ?_⟩
  let p : Quiver.Path (false : TwoCycleQuiver) (true : TwoCycleQuiver) := e.hom
  let q : Quiver.Path (true : TwoCycleQuiver) (false : TwoCycleQuiver) := e.inv
  have hpq : p.comp q = Quiver.Path.nil := e.hom_inv_id
  have hcomp :
      (p.comp q).length =
        (Quiver.Path.nil : Quiver.Path (false : TwoCycleQuiver) (false : TwoCycleQuiver)).length :=
    congrArg Quiver.Path.length hpq
  rw [Quiver.Path.length_comp, Quiver.Path.length_nil] at hcomp
  have hlen0 : p.length = 0 := Nat.eq_zero_of_add_eq_zero_right hcomp
  have heq : (false : TwoCycleQuiver) = (true : TwoCycleQuiver) :=
    Quiver.Path.eq_of_length_zero p hlen0
  exact Bool.false_ne_true (congrArg as heq)

/-- Sharpness witness for `HomPreorder.isomorphismClassesToAntisymmetrization_bijective`: without
thinness, `HomPreorder.isomorphismClassesToAntisymmetrization (Paths TwoCycleQuiver)` is not
injective. -/
theorem not_injective_isomorphismClassesToAntisymmetrization :
    ¬ Function.Injective
      (HomPreorder.isomorphismClassesToAntisymmetrization (Paths TwoCycleQuiver)) := by
  intro hinj
  have heq :
      _root_.Quotient.mk (isIsomorphicSetoid (Paths TwoCycleQuiver))
        (false : Paths TwoCycleQuiver) =
      _root_.Quotient.mk (isIsomorphicSetoid (Paths TwoCycleQuiver))
        (true : Paths TwoCycleQuiver) :=
    hinj antisymmetrization_false_eq_true
  obtain ⟨e⟩ := _root_.Quotient.exact heq
  exact isEmpty_iso_false_true.false e

end TwoCycleQuiver

section PositiveWitnesses

/-- Positive `[Nontrivial]` witness: the two-element linear order `Fin 2` (`0 ≤ 1`), viewed as a
small category, is both thin and skeletal. -/
theorem isThin_and_skeletal_fin_two : Quiver.IsThin (Fin 2) ∧ Skeletal (Fin 2) :=
  ⟨fun _ _ ↦ Preorder.subsingleton_hom _ _, fun _ _ ⟨e⟩ ↦ e.to_eq⟩

/-- Consequently, `Cat.of (Fin 2)` belongs to the essential image of the poset embedding
`forget₂ PartOrd Preord ⋙ preordToCat`. -/
theorem partOrdToCat_essImage_fin_two :
    (forget₂ PartOrd.{0} Preord.{0} ⋙ preordToCat.{0}).essImage
      (_root_.CategoryTheory.Cat.of (Fin 2)) :=
  (partOrdToCat_essImage_iff_isThin_and_skeletal (Fin 2)).mpr isThin_and_skeletal_fin_two

/-- Separation `[Nontrivial]` witness: `Codiscrete Bool` is thin, yet not skeletal because `false`
and `true` are distinct isomorphic objects. -/
theorem isThin_and_not_skeletal_codiscrete_bool :
    Quiver.IsThin (Codiscrete Bool) ∧ ¬ Skeletal (Codiscrete Bool) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have heq : (⟨false⟩ : Codiscrete Bool) = ⟨true⟩ := h ⟨Codiscrete.iso ⟨false⟩ ⟨true⟩⟩
  exact Bool.false_ne_true (congrArg Codiscrete.as heq)

/-- Consequently, `Cat.of (Codiscrete Bool)` belongs to the essential image of `preordToCat`
(`Preord`), but not to the essential image of `forget₂ PartOrd Preord ⋙ preordToCat` (`PartOrd`). -/
theorem preordToCat_essImage_and_not_partOrdToCat_essImage_codiscrete_bool :
    preordToCat.{0}.essImage (_root_.CategoryTheory.Cat.of (Codiscrete Bool)) ∧
      ¬ (forget₂ PartOrd.{0} Preord.{0} ⋙ preordToCat.{0}).essImage
          (_root_.CategoryTheory.Cat.of (Codiscrete Bool)) := by
  rw [preordToCat_essImage_iff_isThin, partOrdToCat_essImage_iff_isThin_and_skeletal]
  exact ⟨isThin_and_not_skeletal_codiscrete_bool.1,
    fun h ↦ isThin_and_not_skeletal_codiscrete_bool.2 h.2⟩

end PositiveWitnesses

end PaperLib.CategoryTheory
