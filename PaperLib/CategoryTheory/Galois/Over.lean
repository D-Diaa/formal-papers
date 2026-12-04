/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Galois.Correspondence
public import PaperLib.CategoryTheory.Galois.ExactFunctor
public import Mathlib.CategoryTheory.Comma.Over.Pullback

import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import TauCeti.CategoryTheory.Comma.Over.StrictInitial

/-!
# Slice Pre-Galois and Galois Categories, Pointed Slice Fiber Functors, and Base Change

This module develops localization and slice Grothendieck Galois categories `CategoryTheory.Over X`
for a pre-Galois or Galois category `C`, all proved under standard Lean axioms inside
`PaperLib.CategoryTheory.Galois.Over`:

1. **Pointed slice fiber functors and base-change natural isomorphisms**:
   `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctor`, sending `Y : CategoryTheory.Over X`
   to the finite preimage `{y : F.obj Y.left // F.map Y.hom y = x}`, together with
   `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctorStarIso`
   (`Over.star X ⋙ sliceFiberFunctor F X x ≅ F` when `F` preserves binary products) and
   `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctorPullbackIso`
   (`Over.pullback f ⋙ sliceFiberFunctor F X x ≅ sliceFiberFunctor F Y (F.map f x)` when `F`
   preserves pullbacks).
2. **Slice pre-Galois structure and connectedness criterion for slice Galois categories**:
   the scoped `PreGaloisCategory (CategoryTheory.Over X)` structure, unconditional preservation of
   terminal objects, pullbacks, finite coproducts, epimorphisms, and finite-group quotients by
   `sliceFiberFunctor F X x`, isomorphism reflection and fiber-functor structure when `X` is
   connected, `PaperLib.CategoryTheory.Galois.Over.isConnected_iff_isConnected_left`, and
   `PaperLib.CategoryTheory.Galois.Over.galoisCategory_iff_isConnected`.
3. **Slice fundamental groups, categorical equivalence, and exactness of base change**:
   `IsFundamentalGroup` on `openStabilizer F G X x`,
   `PaperLib.CategoryTheory.Galois.Over.openStabilizerContinuousMulEquivAutSlice`,
   `PaperLib.CategoryTheory.Galois.Over.equivContActionOpenStabilizer`, exactness of `Over.star X`
   and `Over.pullback f`, and identification of
   `piOne (Over.star X) (sliceFiberFunctorStarIso F X x)` with the open stabilizer inclusion.
4. **Finite $S_3$ slice witnesses**:
   `PaperLib.CategoryTheory.Galois.Over.galoisCategory_over_stdPermThreeAction` with `[Nontrivial]`
   slice fundamental group of order `2`, and
   `PaperLib.CategoryTheory.Galois.Over.not_galoisCategory_over_trivTwoPermThreeAction`.

## Main definitions

- `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctor`,
  `PaperLib.CategoryTheory.Galois.Over.sliceFiberStarEquiv`,
  `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctorStarIso`,
  `PaperLib.CategoryTheory.Galois.Over.sliceFiberPullbackEquiv`,
  `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctorPullbackIso`: pointed slice fiber functor
  and base-change natural isomorphisms along `Over.star` and `Over.pullback`.
- `PaperLib.CategoryTheory.Galois.Over.openStabilizerContinuousMulEquivAutSlice`,
  `PaperLib.CategoryTheory.Galois.Over.equivContActionOpenStabilizer`: topological group
  isomorphism `openStabilizer F G X x ≃ₜ* Aut (sliceFiberFunctor F X x)` and slice Galois
  equivalence `Over X ≌ ContAction FintypeCat.{w} (openStabilizer F G X x)`.

## Main results

- `PaperLib.CategoryTheory.Galois.Over.instPreGaloisCategory`,
  `PaperLib.CategoryTheory.Galois.Over.instFiberFunctorSliceFiberFunctor`,
  `PaperLib.CategoryTheory.Galois.Over.instGaloisCategory`,
  `PaperLib.CategoryTheory.Galois.Over.isConnected_iff_isConnected_left`,
  `PaperLib.CategoryTheory.Galois.Over.galoisCategory_iff_isConnected`: slice pre-Galois
  axioms, slice fiber functor preservation and reflection, and connectedness characterization.
- `PaperLib.CategoryTheory.Galois.Over.instIsFundamentalGroupSliceFiberFunctor`,
  `PaperLib.CategoryTheory.Galois.Over.instIsExactFunctorStar`,
  `PaperLib.CategoryTheory.Galois.Over.instIsExactFunctorPullback`,
  `PaperLib.CategoryTheory.Galois.Over.piOne_overStar_toAut_eq_val`,
  `PaperLib.CategoryTheory.Galois.Over.range_piOne_overStar_eq_openStabilizer`, and
  `piOne_overStar_comp_openStabilizerContinuousMulEquivAutSlice` (in
  `PaperLib.CategoryTheory.Galois.Over`): open stabilizer as slice fundamental group, exactness of
  base change, and fundamental group image.
- `PaperLib.CategoryTheory.Galois.Over.galoisCategory_over_stdPermThreeAction`,
  `PaperLib.CategoryTheory.Galois.Over.card_aut_sliceFiberFunctor_stdPermThreeAction`,
  `PaperLib.CategoryTheory.Galois.Over.instNontrivialAutSliceFiberFunctorStdPermThreeAction`,
  `PaperLib.CategoryTheory.Galois.Over.not_galoisCategory_over_trivTwoPermThreeAction`: positive
  and negative $S_3$ slice witnesses.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)* (1971), Lecture Notes in
  Mathematics 224, Exposé V, §4–§7, doi:10.1007/bfb0058656.
* [H. W. Lenstra Jr., *Galois theory for schemes*][lenstraGSchemes], 2008, §3–§5.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics 50, Ch. 1 & Ch. 3, ISBN 0-521-44178-1.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. II, §6 & Ch. IV, §1, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.

## Tags

Galois category, slice category, fiber functor, fundamental group, base change
-/

public section

universe u₁ u₂ w

open CategoryTheory Limits CategoryTheory.Functor PreGaloisCategory FintypeCatDiscrete

namespace PaperLib.CategoryTheory.Galois.Over

/-! ### 1. Pointed Slice Fiber Functors and Base-Change Natural Isomorphisms -/

section SliceFiberFunctor

variable {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{w})

/-- Pointed slice fiber functor `Over X ⥤ FintypeCat.{w}` sending `Y : Over X` to the finite
preimage `{y : F.obj Y.left // F.map Y.hom y = x}`. -/
@[expose]
def sliceFiberFunctor (X : C) (x : F.obj X) : CategoryTheory.Over X ⥤ FintypeCat.{w} where
  obj Y := FintypeCat.of {y : F.obj Y.left // F.map Y.hom y = x}
  map u := FintypeCat.homMk fun ⟨y, hy⟩ ↦
    ⟨F.map u.left y, by
      rw [← FintypeCat.comp_apply, ← F.map_comp, CategoryTheory.Over.w u, hy]⟩
  map_id Y := FintypeCat.hom_ext _ _ fun ⟨y, _⟩ ↦ Subtype.ext <| by
    change F.map (CategoryTheory.Over.Hom.left (𝟙 Y)) y = y
    rw [CategoryTheory.Over.id_left, F.map_id, FintypeCat.id_apply]
  map_comp f g := FintypeCat.hom_ext _ _ fun ⟨y, _⟩ ↦ Subtype.ext <| by
    change F.map (f ≫ g).left y = F.map g.left (F.map f.left y)
    rw [CategoryTheory.Over.comp_left, F.map_comp, FintypeCat.comp_apply]

/-- Defining equation for `PaperLib.CategoryTheory.Galois.Over.sliceFiberFunctor F X x`. -/
theorem sliceFiberFunctor_def (X : C) (x : F.obj X) :
    sliceFiberFunctor F X x =
      { obj := fun Y ↦ FintypeCat.of {y : F.obj Y.left // F.map Y.hom y = x}
        map := fun u ↦ FintypeCat.homMk fun ⟨y, hy⟩ ↦
          ⟨F.map u.left y, by
            rw [← FintypeCat.comp_apply, ← F.map_comp, CategoryTheory.Over.w u, hy]⟩
        map_id := fun Y ↦ FintypeCat.hom_ext _ _ fun ⟨y, _⟩ ↦ Subtype.ext <| by
          change F.map (CategoryTheory.Over.Hom.left (𝟙 Y)) y = y
          rw [CategoryTheory.Over.id_left, F.map_id, FintypeCat.id_apply]
        map_comp := fun f g ↦ FintypeCat.hom_ext _ _ fun ⟨y, _⟩ ↦ Subtype.ext <| by
          change F.map (f ≫ g).left y = F.map g.left (F.map f.left y)
          rw [CategoryTheory.Over.comp_left, F.map_comp, FintypeCat.comp_apply] } := rfl

/-- The underlying type of `(sliceFiberFunctor F X x).obj Y` is the preimage
`{y : F.obj Y.left // F.map Y.hom y = x}`. -/
theorem sliceFiberFunctor_obj_coe (X : C) (x : F.obj X) (Y : CategoryTheory.Over X) :
    ((sliceFiberFunctor F X x).obj Y : Type w) =
      {y : F.obj Y.left // F.map Y.hom y = x} := rfl

/-- Underlying value of `(sliceFiberFunctor F X x).map u y` is `F.map u.left y.val`. -/
@[simp, grind =]
theorem sliceFiberFunctor_map_apply_coe (X : C) (x : F.obj X)
    {Y₁ Y₂ : CategoryTheory.Over X} (u : Y₁ ⟶ Y₂)
    (y : (sliceFiberFunctor F X x).obj Y₁) :
    (((sliceFiberFunctor F X x).map u y).val : F.obj Y₂.left) = F.map u.left y.val := rfl

end SliceFiberFunctor

section BaseChangeIso

variable {C : Type u₁} [Category.{u₂} C]

/-- Equivalence `((sliceFiberFunctor F X x).obj ((Over.star X).obj Z)) ≃ F.obj Z` projecting onto
the second factor via `(Over.forgetAdjStar X).counit.app Z` when `F` preserves binary products. -/
noncomputable def sliceFiberStarEquiv [HasBinaryProducts C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (X : C) (x : F.obj X) (Z : C) :
    ((sliceFiberFunctor F X x).obj ((CategoryTheory.Over.star X).obj Z)) ≃ F.obj Z :=
  let u : (CategoryTheory.Over.star X).obj Z ≅ CategoryTheory.Over.mk (prod.fst : X ⨯ Z ⟶ X) :=
    CategoryTheory.Over.isoMk (eqToIso (CategoryTheory.Over.star_obj_left X Z))
      ((Category.id_comp prod.fst).trans (CategoryTheory.Over.star_obj_hom X Z).symm)
  let e₀ := FintypeCat.equivEquivIso.symm ((sliceFiberFunctor F X x).mapIso u)
  let e : F.obj (X ⨯ Z) ≃ F.obj X × F.obj Z :=
    (PreservesLimitPair.iso (F ⋙ FintypeCat.incl) X Z ≪≫
      Types.binaryProductIso (F.obj X) (F.obj Z)).toEquiv
  have he_fst (w : F.obj (X ⨯ Z)) : (e w).1 = F.map prod.fst w := by
    change (((PreservesLimitPair.iso (F ⋙ FintypeCat.incl) X Z).hom ≫
      (Types.binaryProductIso (F.obj X) (F.obj Z)).hom ≫ ↾Prod.fst) w) = _
    rw [Types.binaryProductIso_hom_comp_fst, PreservesLimitPair.iso_hom]
    exact ConcreteCategory.congr_hom (prodComparison_fst (F ⋙ FintypeCat.incl) X Z) w
  have he_snd (w : F.obj (X ⨯ Z)) : (e w).2 = F.map prod.snd w := by
    change (((PreservesLimitPair.iso (F ⋙ FintypeCat.incl) X Z).hom ≫
      (Types.binaryProductIso (F.obj X) (F.obj Z)).hom ≫ ↾Prod.snd) w) = _
    rw [Types.binaryProductIso_hom_comp_snd, PreservesLimitPair.iso_hom]
    exact ConcreteCategory.congr_hom (prodComparison_snd (F ⋙ FintypeCat.incl) X Z) w
  e₀.trans
    { toFun := fun w ↦ F.map prod.snd w.val
      invFun := fun z ↦
        ⟨e.symm (x, z), by
          change F.map prod.fst (e.symm (x, z)) = x
          rw [← he_fst, e.apply_symm_apply]⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| e.injective <| Prod.ext
        (by rw [e.apply_symm_apply, he_fst]; exact hw.symm)
        (by rw [e.apply_symm_apply, he_snd])
      right_inv := fun z ↦ by
        change F.map prod.snd (e.symm (x, z)) = z
        rw [← he_snd, e.apply_symm_apply] }

/-- Explicit formula for `sliceFiberStarEquiv F X x Z` via the counit of
`CategoryTheory.Over.forgetAdjStar X`. -/
@[simp, grind =]
theorem sliceFiberStarEquiv_apply [HasBinaryProducts C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (X : C) (x : F.obj X) (Z : C)
    (w : (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.star X).obj Z)) :
    sliceFiberStarEquiv F X x Z w =
      F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) w.val := by
  change F.map prod.snd (F.map (eqToHom (CategoryTheory.Over.star_obj_left X Z)) w.val) =
    F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) w.val
  rw [← FintypeCat.comp_apply, ← F.map_comp]
  exact ConcreteCategory.congr_hom
    (congrArg F.map (by
      rw [CategoryTheory.Over.forgetAdjStar_counit_app]
      exact Category.id_comp prod.snd)) w.val

/-- Canonical natural isomorphism `Over.star X ⋙ sliceFiberFunctor F X x ≅ F` acting by
`F.map ((Over.forgetAdjStar X).counit.app Z)` on each slice fiber when `F` preserves binary
products. -/
noncomputable def sliceFiberFunctorStarIso [HasBinaryProducts C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (X : C) (x : F.obj X) :
    CategoryTheory.Over.star X ⋙ sliceFiberFunctor F X x ≅ F :=
  NatIso.ofComponents
    (fun Z ↦ FintypeCat.equivEquivIso (sliceFiberStarEquiv F X x Z))
    (fun {_ _} g ↦ FintypeCat.hom_ext _ _ fun w ↦ by
      change sliceFiberStarEquiv F X x _
          ((sliceFiberFunctor F X x).map ((CategoryTheory.Over.star X).map g) w) =
        F.map g (sliceFiberStarEquiv F X x _ w)
      rw [sliceFiberStarEquiv_apply, sliceFiberStarEquiv_apply, sliceFiberFunctor_map_apply_coe,
        ← FintypeCat.comp_apply, ← F.map_comp, ← FintypeCat.comp_apply, ← F.map_comp]
      exact ConcreteCategory.congr_hom
        (congrArg F.map ((CategoryTheory.Over.forgetAdjStar X).counit.naturality g)) w.val)

/-- The forward component of `sliceFiberFunctorStarIso F X x` at `Z` is
`sliceFiberStarEquiv F X x Z`. -/
@[simp]
theorem sliceFiberFunctorStarIso_hom_app [HasBinaryProducts C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (X : C) (x : F.obj X) (Z : C) :
    (sliceFiberFunctorStarIso F X x).hom.app Z =
      FintypeCat.homMk (sliceFiberStarEquiv F X x Z) := by
  rfl

/-- Evaluating `(sliceFiberFunctorStarIso F X x).hom.app Z` at `w` applies the counit map. -/
@[grind =]
theorem sliceFiberFunctorStarIso_hom_app_apply [HasBinaryProducts C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (X : C) (x : F.obj X) (Z : C)
    (w : (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.star X).obj Z)) :
    (sliceFiberFunctorStarIso F X x).hom.app Z w =
      F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) w.val :=
  sliceFiberStarEquiv_apply F X x Z w

/-- Applying the counit of `Over.forgetAdjStar X` to `(sliceFiberFunctorStarIso F X x).inv.app Z z`
recovers `z`. -/
theorem sliceFiberFunctorStarIso_inv_app_apply_counit [HasBinaryProducts C]
    (F : C ⥤ FintypeCat.{w}) [PreservesLimitsOfShape (Discrete WalkingPair) F] (X : C)
    (x : F.obj X) (Z : C) (z : F.obj Z) :
    F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z)
      (((sliceFiberFunctorStarIso F X x).inv.app Z z :
        (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.star X).obj Z)).val) = z := by
  rw [← sliceFiberFunctorStarIso_hom_app_apply]
  exact FintypeCat.inv_hom_id_apply ((sliceFiberFunctorStarIso F X x).app Z) z

/-- Equivalence `((sliceFiberFunctor F X x).obj ((Over.pullback f).obj A)) ≃
(sliceFiberFunctor F Y (F.map f x)).obj A` projecting onto `pullback.fst A.hom f` when `F`
preserves pullbacks. -/
noncomputable def sliceFiberPullbackEquiv [HasPullbacks C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape WalkingCospan F] {X Y : C} (f : X ⟶ Y) (x : F.obj X)
    (A : CategoryTheory.Over Y) :
    ((sliceFiberFunctor F X x).obj ((CategoryTheory.Over.pullback f).obj A)) ≃
      (sliceFiberFunctor F Y (F.map f x)).obj A :=
  let u : (CategoryTheory.Over.pullback f).obj A ≅ CategoryTheory.Over.mk (pullback.snd A.hom f) :=
    CategoryTheory.Over.isoMk (eqToIso (CategoryTheory.Over.pullback_obj_left f A)) (by
      change eqToHom (CategoryTheory.Over.pullback_obj_left f A) ≫ pullback.snd A.hom f =
        ((CategoryTheory.Over.pullback f).obj A).hom
      simp)
  let e₀ := FintypeCat.equivEquivIso.symm ((sliceFiberFunctor F X x).mapIso u)
  let e : F.obj (pullback A.hom f) ≃
      {p : F.obj A.left × F.obj X // F.map A.hom p.1 = F.map f p.2} :=
    (PreservesPullback.iso (F ⋙ FintypeCat.incl) A.hom f ≪≫
      Types.pullbackIsoPullback (F.map A.hom).hom (F.map f).hom).toEquiv
  have he_fst (w : F.obj (pullback A.hom f)) : (e w).1.1 = F.map (pullback.fst A.hom f) w := by
    change (Types.pullbackIsoPullback (F.map A.hom).hom (F.map f).hom).hom
      ((PreservesPullback.iso (F ⋙ FintypeCat.incl) A.hom f).hom w) |>.1.1 = _
    rw [Types.pullbackIsoPullback_hom_fst]
    exact ConcreteCategory.congr_hom (PreservesPullback.iso_hom_fst (F ⋙ FintypeCat.incl) A.hom f) w
  have he_snd (w : F.obj (pullback A.hom f)) : (e w).1.2 = F.map (pullback.snd A.hom f) w := by
    change (Types.pullbackIsoPullback (F.map A.hom).hom (F.map f).hom).hom
      ((PreservesPullback.iso (F ⋙ FintypeCat.incl) A.hom f).hom w) |>.1.2 = _
    rw [Types.pullbackIsoPullback_hom_snd]
    exact ConcreteCategory.congr_hom (PreservesPullback.iso_hom_snd (F ⋙ FintypeCat.incl) A.hom f) w
  e₀.trans
    { toFun := fun w ↦
        ⟨F.map (pullback.fst A.hom f) w.val, by
          have hw' : F.map (pullback.snd A.hom f) w.val = x := w.property
          rw [← FintypeCat.comp_apply, ← F.map_comp, pullback.condition, F.map_comp,
            FintypeCat.comp_apply, hw']⟩
      invFun := fun a ↦
        ⟨e.symm ⟨(a.val, x), a.property⟩, by
          change F.map (pullback.snd A.hom f) (e.symm ⟨(a.val, x), a.property⟩) = x
          rw [← he_snd, e.apply_symm_apply]⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| e.injective <| Subtype.ext <| Prod.ext
        (by rw [e.apply_symm_apply, he_fst])
        (by rw [e.apply_symm_apply, he_snd]; exact hw.symm)
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| by
        change F.map (pullback.fst A.hom f) (e.symm ⟨(a, x), ha⟩) = a
        rw [← he_fst, e.apply_symm_apply] }

/-- Explicit formula for `sliceFiberPullbackEquiv F f x A` via the counit of
`CategoryTheory.Over.mapPullbackAdj f`. -/
@[simp, grind =]
theorem sliceFiberPullbackEquiv_apply_coe [HasPullbacks C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape WalkingCospan F] {X Y : C} (f : X ⟶ Y) (x : F.obj X)
    (A : CategoryTheory.Over Y)
    (w : (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.pullback f).obj A)) :
    ((sliceFiberPullbackEquiv F f x A w).val : F.obj A.left) =
      F.map (((CategoryTheory.Over.mapPullbackAdj f).counit.app A).left) w.val := by
  change F.map (pullback.fst A.hom f)
      (F.map (eqToHom (CategoryTheory.Over.pullback_obj_left f A)) w.val) =
    F.map (((CategoryTheory.Over.mapPullbackAdj f).counit.app A).left) w.val
  rw [← FintypeCat.comp_apply, ← F.map_comp]
  exact ConcreteCategory.congr_hom (congrArg F.map (by simp)) w.val

/-- Canonical natural isomorphism
`Over.pullback f ⋙ sliceFiberFunctor F X x ≅ sliceFiberFunctor F Y (F.map f x)` along `f : X ⟶ Y`
when `F` preserves pullbacks. -/
noncomputable def sliceFiberFunctorPullbackIso [HasPullbacks C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape WalkingCospan F] {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    CategoryTheory.Over.pullback f ⋙ sliceFiberFunctor F X x ≅
      sliceFiberFunctor F Y (F.map f x) :=
  NatIso.ofComponents
    (fun A ↦ FintypeCat.equivEquivIso (sliceFiberPullbackEquiv F f x A))
    (fun {_ _} u ↦ FintypeCat.hom_ext _ _ fun w ↦ Subtype.ext <| by
      change (sliceFiberPullbackEquiv F f x _
          ((sliceFiberFunctor F X x).map ((CategoryTheory.Over.pullback f).map u) w)).val =
        F.map u.left (sliceFiberPullbackEquiv F f x _ w).val
      rw [sliceFiberPullbackEquiv_apply_coe, sliceFiberPullbackEquiv_apply_coe,
        sliceFiberFunctor_map_apply_coe, ← FintypeCat.comp_apply, ← F.map_comp,
        ← FintypeCat.comp_apply, ← F.map_comp]
      exact ConcreteCategory.congr_hom
        (congrArg F.map (congrArg CategoryTheory.Over.Hom.left
          ((CategoryTheory.Over.mapPullbackAdj f).counit.naturality u)))
        w.val)

/-- The forward component of `sliceFiberFunctorPullbackIso F f x` at `A` is
`sliceFiberPullbackEquiv F f x A`. -/
@[simp]
theorem sliceFiberFunctorPullbackIso_hom_app [HasPullbacks C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape WalkingCospan F] {X Y : C} (f : X ⟶ Y) (x : F.obj X)
    (A : CategoryTheory.Over Y) :
    (sliceFiberFunctorPullbackIso F f x).hom.app A =
      FintypeCat.homMk (sliceFiberPullbackEquiv F f x A) := by
  rfl

/-- Evaluating `(sliceFiberFunctorPullbackIso F f x).hom.app A` at `w` applies the counit map. -/
@[grind =]
theorem sliceFiberFunctorPullbackIso_hom_app_apply_coe [HasPullbacks C] (F : C ⥤ FintypeCat.{w})
    [PreservesLimitsOfShape WalkingCospan F] {X Y : C} (f : X ⟶ Y) (x : F.obj X)
    (A : CategoryTheory.Over Y)
    (w : (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.pullback f).obj A)) :
    (((sliceFiberFunctorPullbackIso F f x).hom.app A w).val : F.obj A.left) =
      F.map (((CategoryTheory.Over.mapPullbackAdj f).counit.app A).left) w.val :=
  sliceFiberPullbackEquiv_apply_coe F f x A w

end BaseChangeIso

/-! ### 2. Slice Pre-Galois Structure and Connectedness Criterion for Slice Galois Categories -/

section PreGalois

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- For any pre-Galois category `C` and `X : C`, `CategoryTheory.Over X` is a pre-Galois
category. -/
scoped instance instPreGaloisCategory (X : C) : PreGaloisCategory (CategoryTheory.Over X) where
  hasQuotientsByFiniteGroups _ := inferInstance
  monoInducesIsoOnDirectSummand {_ Y₂} i _ := by
    have : Mono i.left := CategoryTheory.Over.mono_left_of_mono i
    obtain ⟨Z, u, ⟨hc⟩⟩ := PreGaloisCategory.monoInducesIsoOnDirectSummand i.left
    let j : CategoryTheory.Over.mk (u ≫ Y₂.hom) ⟶ Y₂ := CategoryTheory.Over.homMk u rfl
    have hc' : IsColimit ((CategoryTheory.Over.forget X).mapCocone (BinaryCofan.mk i j)) :=
      (isColimitMapCoconeBinaryCofanEquiv (CategoryTheory.Over.forget X) i j).symm hc
    exact ⟨CategoryTheory.Over.mk (u ≫ Y₂.hom), j,
      ⟨isColimitOfReflects (CategoryTheory.Over.forget X) hc'⟩⟩

end PreGalois

section QuotientsByFiniteGroupsHelpers

variable {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{w}) (X : C)

private lemma colimitTypeRel_map_hom_eq {Γ : Type u₂} [Group Γ]
    (K : SingleObj Γ ⥤ CategoryTheory.Over X)
    {p₁ p₂ : Σ j, (K ⋙ CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl).obj j}
    (hrel : Relation.EqvGen
      (K ⋙ CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl).ColimitTypeRel p₁ p₂) :
    F.map (K.obj p₁.1).hom p₁.2 = F.map (K.obj p₂.1).hom p₂.2 := by
  induction hrel with
  | rel _ _ h =>
    obtain ⟨γ, hγ⟩ := h
    have hγ' : _ = F.map (K.map γ).left _ := hγ
    exact (by
      rw [hγ', ← FintypeCat.comp_apply, ← F.map_comp, CategoryTheory.Over.w (K.map γ)] :
      F.map _ _ = F.map _ _).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma colimitTypeRel_lift_slice (x : F.obj X) {Γ : Type u₂} [Group Γ]
    (K : SingleObj Γ ⥤ CategoryTheory.Over X)
    {p₁ p₂ : Σ j, (K ⋙ CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl).obj j}
    (hrel : Relation.EqvGen
      (K ⋙ CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl).ColimitTypeRel p₁ p₂)
    (hp₁ : F.map (K.obj p₁.1).hom p₁.2 = x)
    (hp₂ : F.map (K.obj p₂.1).hom p₂.2 = x) :
    (K ⋙ sliceFiberFunctor F X x ⋙ FintypeCat.incl).ιColimitType p₁.1
        (⟨p₁.2, hp₁⟩ : (K ⋙ sliceFiberFunctor F X x ⋙ FintypeCat.incl).obj p₁.1) =
      (K ⋙ sliceFiberFunctor F X x ⋙ FintypeCat.incl).ιColimitType p₂.1
        (⟨p₂.2, hp₂⟩ : (K ⋙ sliceFiberFunctor F X x ⋙ FintypeCat.incl).obj p₂.1) := by
  let G_S := K ⋙ sliceFiberFunctor F X x ⋙ FintypeCat.incl
  induction hrel with
  | rel a b hab =>
    obtain ⟨γ, hγ⟩ := hab
    have hmap : G_S.map γ (⟨a.2, hp₁⟩ : G_S.obj a.1) = (⟨b.2, hp₂⟩ : G_S.obj b.1) :=
      Subtype.ext hγ.symm
    exact (G_S.ιColimitType_map γ (⟨a.2, hp₁⟩ : G_S.obj a.1)).symm.trans
      (congrArg (G_S.ιColimitType b.1) hmap)
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih hp₂ hp₁).symm
  | trans a b _ h₁ _ ih₁ ih₂ =>
    have hb : F.map (K.obj b.1).hom b.2 = x :=
      (colimitTypeRel_map_hom_eq F X K h₁).symm.trans hp₁
    exact (ih₁ hp₁ hb).trans (ih₂ hb hp₂)

end QuotientsByFiniteGroupsHelpers

section SlicePreservation

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) (x : F.obj X)

/-- `sliceFiberFunctor F X x` preserves terminal objects for any `X : C` and `x : F.obj X`. -/
noncomputable instance instPreservesTerminalSliceFiberFunctor :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (sliceFiberFunctor F X x) := by
  have hUnique :
      Unique ((sliceFiberFunctor F X x ⋙ FintypeCat.incl).obj (CategoryTheory.Over.mk (𝟙 X))) :=
    { default := ⟨x, by simp⟩
      uniq := fun ⟨y, hy⟩ ↦ Subtype.ext (by simpa using hy) }
  have hTermFin : IsTerminal ((sliceFiberFunctor F X x).obj (CategoryTheory.Over.mk (𝟙 X))) :=
    IsTerminal.isTerminalOfObj FintypeCat.incl _ ((Types.isTerminalEquivUnique _).symm hUnique)
  have : PreservesLimit (Functor.empty.{0} (CategoryTheory.Over X)) (sliceFiberFunctor F X x) :=
    preservesLimit_of_preserves_limit_cone CategoryTheory.Over.mkIdTerminal
      ((isLimitMapConeEmptyConeEquiv (sliceFiberFunctor F X x)
        (CategoryTheory.Over.mk (𝟙 X))).symm hTermFin)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal (sliceFiberFunctor F X x)

/-- `sliceFiberFunctor F X x` preserves epimorphisms for any `X : C` and `x : F.obj X`. -/
instance instPreservesEpimorphismsSliceFiberFunctor :
    (sliceFiberFunctor F X x).PreservesEpimorphisms where
  preserves {_ _} e _ := by
    have : Epi e.left := (CategoryTheory.Over.forget X).map_epi e
    refine ConcreteCategory.epi_of_surjective _ fun ⟨y₂, hy₂⟩ ↦ ?_
    obtain ⟨y₁, rfl⟩ := surjective_on_fiber_of_epi F e.left y₂
    exact ⟨⟨y₁, by
      rw [← CategoryTheory.Over.w e, F.map_comp, FintypeCat.comp_apply, hy₂]⟩, Subtype.ext rfl⟩

/-- `sliceFiberFunctor F X x` preserves pullbacks for any `X : C` and `x : F.obj X`. -/
noncomputable instance instPreservesPullbacksSliceFiberFunctor :
    PreservesLimitsOfShape WalkingCospan (sliceFiberFunctor F X x) where
  preservesLimit {K} := by
    let f := K.map WalkingCospan.Hom.inl
    let g := K.map WalkingCospan.Hom.inr
    -- Step 1: check pullback preservation on the canonical cospan `cospan f g`.
    have : PreservesLimit (cospan f g) (sliceFiberFunctor F X x) := by
      let c₀ : PullbackCone f g := pullback.cone f g
      let hc₀ : IsLimit c₀ := pullback.isLimit f g
      refine preservesLimit_of_preserves_limit_cone hc₀ (isLimitOfReflects FintypeCat.incl ?_)
      let hcPull :
          IsLimit (PullbackCone.map c₀ (CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl)) :=
        (PullbackCone.isLimitMapConeEquiv c₀
          (CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl))
            (isLimitOfPreserves (CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl) hc₀)
      have hbijF := (PullbackCone.isLimitEquivBijective _).toFun hcPull
      let cSlice := PullbackCone.map c₀ (sliceFiberFunctor F X x ⋙ FintypeCat.incl)
      -- Step 2: lift bijectivity from `F`-fibers to preimages over `x`.
      have hbijSlice : Function.Bijective cSlice.toPullbackObj := by
        refine ⟨fun ⟨p₁, _⟩ ⟨p₂, _⟩ h ↦ ?_, fun ⟨⟨⟨y₁, hy₁⟩, ⟨y₂, _⟩⟩, hy⟩ ↦ ?_⟩
        · have h1 : F.map c₀.fst.left p₁ = F.map c₀.fst.left p₂ :=
            Subtype.ext_iff.mp (congrArg Prod.fst (Subtype.ext_iff.mp h))
          have h2 : F.map c₀.snd.left p₁ = F.map c₀.snd.left p₂ :=
            Subtype.ext_iff.mp (congrArg Prod.snd (Subtype.ext_iff.mp h))
          exact Subtype.ext (hbijF.injective (Subtype.ext (Prod.ext h1 h2)))
        · obtain ⟨p, hp⟩ := hbijF.surjective ⟨⟨y₁, y₂⟩, Subtype.ext_iff.mp hy⟩
          have hp1 : F.map c₀.fst.left p = y₁ := congrArg Prod.fst (Subtype.ext_iff.mp hp)
          have hp2 : F.map c₀.snd.left p = y₂ := congrArg Prod.snd (Subtype.ext_iff.mp hp)
          have hp_over : F.map c₀.pt.hom p = x := by
            rw [← CategoryTheory.Over.w c₀.fst, F.map_comp, FintypeCat.comp_apply, hp1, hy₁]
          exact ⟨⟨p, hp_over⟩, Subtype.ext (Prod.ext (Subtype.ext hp1) (Subtype.ext hp2))⟩
      exact (PullbackCone.isLimitMapConeEquiv c₀ (sliceFiberFunctor F X x ⋙ FintypeCat.incl)).symm
        ((PullbackCone.isLimitEquivBijective cSlice).invFun hbijSlice)
    exact preservesLimit_of_iso_diagram (sliceFiberFunctor F X x) (diagramIsoCospan K).symm

/-- `sliceFiberFunctor F X x` preserves finite coproducts for any `X : C` and `x : F.obj X`. -/
noncomputable instance instPreservesFiniteCoproductsSliceFiberFunctor :
    PreservesFiniteCoproducts (sliceFiberFunctor F X x) where
  preserves n :=
    { preservesColimit := fun {K} ↦ by
        let fObj : Fin n → CategoryTheory.Over X := fun i ↦ K.obj ⟨i⟩
        -- Step 1: check colimit preservation on the discrete cofan `Discrete.functor fObj`.
        have : PreservesColimit (Discrete.functor fObj) (sliceFiberFunctor F X x) := by
          let c₀ : Cofan fObj := Cofan.mk (∐ fObj) (Sigma.ι fObj)
          let hc₀ : IsColimit c₀ := coproductIsCoproduct fObj
          refine preservesColimit_of_preserves_colimit_cocone hc₀
            (isColimitOfReflects FintypeCat.incl ?_)
          let cF : Cofan (fun i ↦ (F ⋙ FintypeCat.incl).obj (fObj i).left) :=
            Cofan.mk ((F ⋙ FintypeCat.incl).obj (∐ fObj).left)
              fun i ↦ (F ⋙ FintypeCat.incl).map (c₀.inj i).left
          let hcF : IsColimit cF :=
            isColimitMapCoconeCofanMkEquiv
              (CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl) fObj (Sigma.ι fObj)
              (isColimitOfPreserves
                (CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl) hc₀)
          have hbijF := (Cofan.nonempty_isColimit_iff_bijective_fromSigma cF).mp ⟨hcF⟩
          let cSlice : Cofan (fun i ↦ ((sliceFiberFunctor F X x).obj (fObj i) : Type w)) :=
            Cofan.mk ((sliceFiberFunctor F X x).obj (∐ fObj))
              fun i ↦ (sliceFiberFunctor F X x ⋙ FintypeCat.incl).map (c₀.inj i)
          -- Step 2: deduce bijectivity from `Sigma` on preimages over `x`.
          have hbijSlice : Function.Bijective cSlice.cofanTypes.fromSigma := by
            refine ⟨fun ⟨i₁, y₁, _⟩ ⟨i₂, y₂, _⟩ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
            · have heq : (⟨i₁, y₁⟩ : Σ i, F.obj (fObj i).left) = ⟨i₂, y₂⟩ :=
                hbijF.injective (Subtype.ext_iff.mp h)
              rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hy_eq⟩
              cases eq_of_heq hy_eq
              rfl
            · obtain ⟨⟨i, y⟩, hy : F.map (c₀.inj i).left y = z⟩ := hbijF.surjective z
              refine ⟨⟨i, y, ?_⟩, Subtype.ext hy⟩
              rw [← CategoryTheory.Over.w (c₀.inj i), F.map_comp, FintypeCat.comp_apply, hy]
              exact hz
          exact (isColimitMapCoconeCofanMkEquiv (sliceFiberFunctor F X x ⋙ FintypeCat.incl)
            fObj (Sigma.ι fObj)).symm
            (((Cofan.nonempty_isColimit_iff_bijective_fromSigma cSlice).mpr hbijSlice).some)
        let isoDiag : Discrete.functor fObj ≅ K := Discrete.natIso fun ⟨_⟩ ↦ Iso.refl _
        exact preservesColimit_of_iso_diagram (sliceFiberFunctor F X x) isoDiag }

/-- `sliceFiberFunctor F X x` preserves quotients by finite groups for any `X` and `x`. -/
noncomputable instance instPreservesQuotientsByFiniteGroupsSliceFiberFunctor
    (Γ : Type u₂) [Group Γ] [Finite Γ] :
    PreservesColimitsOfShape (SingleObj Γ) (sliceFiberFunctor F X x) where
  preservesColimit {K} := by
    let c₀ := colimit.cocone K
    let hc₀ := colimit.isColimit K
    refine preservesColimit_of_preserves_colimit_cocone hc₀ (isColimitOfReflects FintypeCat.incl ?_)
    -- Step 1: extract colimit bijectivity for the underlying `F`-diagram `G_F`.
    let G_F := K ⋙ CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl
    let hcF : IsColimit ((CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl).mapCocone c₀) :=
      isColimitOfPreserves (CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl) hc₀
    have hcFTypes : (G_F.coconeTypesEquiv.symm
        ((CategoryTheory.Over.forget X ⋙ F ⋙ FintypeCat.incl).mapCocone c₀)).IsColimit :=
      (Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨hcF⟩
    -- Step 2: verify bijectivity of the slice colimit map via `colimitTypeRel_lift_slice`.
    let G_S := K ⋙ sliceFiberFunctor F X x ⋙ FintypeCat.incl
    let cS := (sliceFiberFunctor F X x ⋙ FintypeCat.incl).mapCocone c₀
    have hcSTypes : (G_S.coconeTypesEquiv.symm cS).IsColimit := by
      refine ⟨⟨fun q₁ q₂ hq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩⟩
      · obtain ⟨⟨⟩, ⟨y₁, hy₁⟩, rfl⟩ := G_S.ιColimitType_jointly_surjective q₁
        obtain ⟨⟨⟩, ⟨y₂, hy₂⟩, rfl⟩ := G_S.ιColimitType_jointly_surjective q₂
        have heqv : Relation.EqvGen G_F.ColimitTypeRel
            ⟨SingleObj.star Γ, y₁⟩ ⟨SingleObj.star Γ, y₂⟩ :=
          (G_F.ιColimitType_eq_iff y₁ y₂).mp (hcFTypes.bijective.injective (Subtype.ext_iff.mp hq))
        exact colimitTypeRel_lift_slice F X x K heqv hy₁ hy₂
      · obtain ⟨⟨⟩, y, hy : F.map (c₀.ι.app (SingleObj.star Γ)).left y = z⟩ :=
          Types.jointly_surjective G_F hcF z
        refine ⟨G_S.ιColimitType (SingleObj.star Γ) ⟨y, ?_⟩, Subtype.ext hy⟩
        rw [← CategoryTheory.Over.w (c₀.ι.app (SingleObj.star Γ)), F.map_comp,
          FintypeCat.comp_apply, hy]
        exact hz
    exact ((Types.isColimit_iff_coconeTypesIsColimit cS).mpr hcSTypes).some

end SlicePreservation

section ConnectedSliceFiberFunctor

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) [PreGaloisCategory.IsConnected X]
  (x : F.obj X)

private def sliceFiberConjugateEquiv {F : C ⥤ FintypeCat.{w}} {X : C} {x x' : F.obj X}
    (σ : Aut F) (hσ : σ • x = x') (Y : CategoryTheory.Over X) :
    {y : F.obj Y.left // F.map Y.hom y = x'} ≃ (sliceFiberFunctor F X x).obj Y where
  toFun := fun ⟨y, hy⟩ ↦ ⟨σ⁻¹ • y, by rw [← mulAction_naturality, hy, ← hσ, inv_smul_smul]⟩
  invFun := fun ⟨y, hy⟩ ↦ ⟨σ • y, by rw [← mulAction_naturality, hy, hσ]⟩
  left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (smul_inv_smul σ y)
  right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (inv_smul_smul σ y)

/-- When `X` is connected, `sliceFiberFunctor F X x` reflects isomorphisms. -/
instance instReflectsIsomorphismsSliceFiberFunctor :
    (sliceFiberFunctor F X x).ReflectsIsomorphisms where
  reflects {Y₁ Y₂} u _ := by
    have hbij_x : Function.Bijective ((sliceFiberFunctor F X x).map u) :=
      ConcreteCategory.bijective_of_isIso ((sliceFiberFunctor F X x).map u)
    -- Step 1: conjugate the bijection over `x` to every fiber `x' : F.obj X` via `Aut F`.
    have hbij_all (x' : F.obj X) :
        ∃ f : {y : F.obj Y₁.left // F.map Y₁.hom y = x'} ≃
          {y : F.obj Y₂.left // F.map Y₂.hom y = x'},
        ∀ y, (f y).val = F.map u.left y.val := by
      obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut F) x x'
      let e₁ := sliceFiberConjugateEquiv (F := F) σ hσ Y₁
      let e₂ := (sliceFiberConjugateEquiv (F := F) σ hσ Y₂).symm
      refine ⟨e₁.trans ((Equiv.ofBijective _ hbij_x).trans e₂), fun ⟨y, _⟩ ↦ ?_⟩
      change σ • F.map u.left (σ⁻¹ • y) = F.map u.left y
      rw [← mulAction_naturality, smul_inv_smul]
    -- Step 2: assemble fiberwise bijections into bijectivity of `F.map u.left`.
    have hbij_left : Function.Bijective (F.map u.left) := by
      refine ⟨fun y₁ y₂ hy ↦ ?_, fun y₂ ↦ ?_⟩
      · have hx' : F.map Y₁.hom y₁ = F.map Y₁.hom y₂ := by
          rw [← CategoryTheory.Over.w u, F.map_comp, FintypeCat.comp_apply, hy,
            ← FintypeCat.comp_apply, ← F.map_comp, CategoryTheory.Over.w u]
        obtain ⟨eqv, heqv⟩ := hbij_all (F.map Y₁.hom y₁)
        have hfeq : eqv ⟨y₁, rfl⟩ = eqv ⟨y₂, hx'.symm⟩ :=
          Subtype.ext ((heqv ⟨y₁, rfl⟩).trans (hy.trans (heqv ⟨y₂, hx'.symm⟩).symm))
        exact congrArg Subtype.val (eqv.injective hfeq)
      · obtain ⟨eqv, heqv⟩ := hbij_all (F.map Y₂.hom y₂)
        obtain ⟨⟨y₁, hy₁⟩, hfy⟩ := eqv.surjective ⟨y₂, rfl⟩
        exact ⟨y₁, (heqv ⟨y₁, hy₁⟩).symm.trans (congrArg Subtype.val hfy)⟩
    have : IsIso ((CategoryTheory.Over.forget X).map u) :=
      (FiberFunctor.isIso_iff_bijective F u.left).mpr hbij_left
    exact isIso_of_reflects_iso u (CategoryTheory.Over.forget X)

/-- When `X` is connected, `sliceFiberFunctor F X x` is a fiber functor on
`CategoryTheory.Over X`. -/
noncomputable instance instFiberFunctorSliceFiberFunctor :
    FiberFunctor (sliceFiberFunctor F X x) where
  preservesQuotientsByFiniteGroups _ := inferInstance

end ConnectedSliceFiberFunctor

section GaloisCharacterization

open CategoryTheory.GaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- For any connected object `X` of a Galois category `C`, `CategoryTheory.Over X` is a Galois
category. -/
scoped instance instGaloisCategory (X : C) [PreGaloisCategory.IsConnected X] :
    GaloisCategory (CategoryTheory.Over X) where
  hasFiberFunctor := by
    let F := CategoryTheory.GaloisCategory.getFiberFunctor C
    obtain ⟨x⟩ := nonempty_fiber_of_isConnected F X
    exact ⟨sliceFiberFunctor F X x, inferInstance⟩

private lemma isInitial_over_iff_isInitial_left {X : C} (Z : CategoryTheory.Over X) :
    Nonempty (IsInitial Z) ↔ Nonempty (IsInitial Z.left) := by
  refine ⟨fun ⟨hZ⟩ ↦ ?_, fun ⟨hZ⟩ ↦
    ⟨IsInitial.ofUniqueHom (fun B ↦ CategoryTheory.Over.homMk (hZ.to B.left) (hZ.hom_ext _ _))
      (fun _ φ ↦ CategoryTheory.Over.OverMorphism.ext (hZ.hom_ext φ.left _))⟩⟩
  have hInitOver : IsInitial (CategoryTheory.Over.mk (initial.to X) : CategoryTheory.Over X) :=
    IsInitial.ofUniqueHom
      (fun B ↦ CategoryTheory.Over.homMk (initial.to B.left) (initialIsInitial.hom_ext _ _))
      (fun _ φ ↦ CategoryTheory.Over.OverMorphism.ext (initialIsInitial.hom_ext φ.left _))
  exact ⟨initialIsInitial.ofIso
    ((CategoryTheory.Over.forget X).mapIso (hZ.uniqueUpToIso hInitOver)).symm⟩

/-- An object `A : CategoryTheory.Over X` in a slice category over a Galois category `C` is
connected in `CategoryTheory.Over X` if and only if its underlying object `A.left` is connected
in `C`. -/
@[scoped grind =]
theorem isConnected_iff_isConnected_left {X : C} (A : CategoryTheory.Over X) :
    PreGaloisCategory.IsConnected A ↔ PreGaloisCategory.IsConnected A.left := by
  have hnotInit : (IsInitial A → False) ↔ (IsInitial A.left → False) :=
    ⟨fun h hL ↦ h ((isInitial_over_iff_isInitial_left A).mpr ⟨hL⟩).some,
      fun h hA ↦ h ((isInitial_over_iff_isInitial_left A).mp ⟨hA⟩).some⟩
  refine ⟨fun hA ↦ ⟨hnotInit.mp hA.notInitial, fun Y i _ hni ↦ ?_⟩,
    fun hL ↦ ⟨hnotInit.mpr hL.notInitial, fun B j _ hni ↦ ?_⟩⟩
  · let j : CategoryTheory.Over.mk (i ≫ A.hom) ⟶ A := CategoryTheory.Over.homMk i rfl
    have : Mono j := CategoryTheory.Over.mono_homMk rfl
    have hni_j : IsInitial (CategoryTheory.Over.mk (i ≫ A.hom)) → False := fun hI ↦
      hni ((isInitial_over_iff_isInitial_left (CategoryTheory.Over.mk (i ≫ A.hom))).mp ⟨hI⟩).some
    have : IsIso j := hA.noTrivialComponent _ j hni_j
    exact inferInstanceAs (IsIso j.left)
  · have : Mono j.left := CategoryTheory.Over.mono_left_of_mono j
    have hni_left : IsInitial B.left → False := fun hI ↦
      hni ((isInitial_over_iff_isInitial_left B).mpr ⟨hI⟩).some
    have : IsIso ((CategoryTheory.Over.forget X).map j) :=
      hL.noTrivialComponent B.left j.left hni_left
    exact isIso_of_reflects_iso j (CategoryTheory.Over.forget X)

/-- If `A : CategoryTheory.Over X` is connected in `CategoryTheory.Over X`, then `A.left` is
connected in `C`. -/
scoped instance instIsConnectedLeft {X : C} (A : CategoryTheory.Over X)
    [PreGaloisCategory.IsConnected A] : PreGaloisCategory.IsConnected A.left :=
  (isConnected_iff_isConnected_left A).mp inferInstance

/-- If `A.left` is connected in `C`, then `A : CategoryTheory.Over X` is connected in
`CategoryTheory.Over X`. -/
theorem isConnected_of_isConnected_left {X : C} (A : CategoryTheory.Over X)
    [PreGaloisCategory.IsConnected A.left] : PreGaloisCategory.IsConnected A :=
  (isConnected_iff_isConnected_left A).mpr inferInstance

/-- For an object `X` of a Galois category `C`, the slice category `CategoryTheory.Over X` is a
Galois category if and only if `X` is connected in `C`. -/
theorem galoisCategory_iff_isConnected (X : C) :
    GaloisCategory (CategoryTheory.Over X) ↔ PreGaloisCategory.IsConnected X := by
  refine ⟨fun hGal ↦ ?_, fun _ ↦ inferInstance⟩
  have : GaloisCategory (CategoryTheory.Over X) := hGal
  obtain ⟨H, hHF⟩ := hGal.hasFiberFunctor
  -- Step 1: rule out `IsInitial X` using `Over.isTerminalOfIsInitial` on `Over.mk (𝟙 X)`.
  have hnotInit : IsInitial X → False := fun hInit ↦ by
    have hInitId : IsInitial (CategoryTheory.Over.mk (𝟙 X)) :=
      IsInitial.ofUniqueHom
        (fun B ↦ (CategoryTheory.Over.isTerminalOfIsInitial hInit B).from
          (CategoryTheory.Over.mk (𝟙 X)))
        (fun B φ ↦ (CategoryTheory.Over.isTerminalOfIsInitial hInit B).hom_ext φ _)
    have hEmpty : IsEmpty (H.obj (CategoryTheory.Over.mk (𝟙 X))) :=
      (initial_iff_fiber_empty H (CategoryTheory.Over.mk (𝟙 X))).mp ⟨hInitId⟩
    let hU : Unique (H.obj (CategoryTheory.Over.mk (𝟙 X))) :=
      Types.isTerminalEquivUnique _
        (IsTerminal.isTerminalObj (H ⋙ FintypeCat.incl)
          (CategoryTheory.Over.mk (𝟙 X)) CategoryTheory.Over.mkIdTerminal)
    exact hEmpty.false hU.default
  -- Step 2: show any non-initial monomorphism `i : U ⟶ X` has initial direct-summand complement.
  refine ⟨hnotInit, fun U i _ hniU ↦ ?_⟩
  obtain ⟨V, v, ⟨hc⟩⟩ := PreGaloisCategory.monoInducesIsoOnDirectSummand i
  let jU : CategoryTheory.Over.mk i ⟶ CategoryTheory.Over.mk (𝟙 X) :=
    CategoryTheory.Over.homMk i (Category.comp_id i)
  let jV : CategoryTheory.Over.mk v ⟶ CategoryTheory.Over.mk (𝟙 X) :=
    CategoryTheory.Over.homMk v (Category.comp_id v)
  have hcOver : IsColimit (BinaryCofan.mk jU jV) :=
    isColimitOfReflects (CategoryTheory.Over.forget X)
      ((isColimitMapCoconeBinaryCofanEquiv (CategoryTheory.Over.forget X) jU jV).symm hc)
  let isoCoprod : CategoryTheory.Over.mk i ⨿ CategoryTheory.Over.mk v ≅
      CategoryTheory.Over.mk (𝟙 X) :=
    colimit.isoColimitCocone ⟨BinaryCofan.mk jU jV, hcOver⟩
  have hdegSum :
      degree (CategoryTheory.Over.mk i) + degree (CategoryTheory.Over.mk v) = 1 := by
    rw [← degree_coprod, degree_congr isoCoprod,
      (degree_eq_one_iff_isTerminal _).mpr ⟨CategoryTheory.Over.mkIdTerminal⟩]
  have hniOverU : IsInitial (CategoryTheory.Over.mk i) → False := fun hIU ↦
    hniU ((isInitial_over_iff_isInitial_left (CategoryTheory.Over.mk i)).mp ⟨hIU⟩).some
  have hposU : 0 < degree (CategoryTheory.Over.mk i) :=
    (degree_pos_iff (CategoryTheory.Over.mk i)).mpr hniOverU
  have hzeroV : degree (CategoryTheory.Over.mk v) = 0 := by omega
  obtain ⟨hIV⟩ := (degree_eq_zero_iff (CategoryTheory.Over.mk v)).mp hzeroV
  obtain ⟨hIV_left⟩ := (isInitial_over_iff_isInitial_left (CategoryTheory.Over.mk v)).mp ⟨hIV⟩
  let r : X ⟶ U := BinaryCofan.IsColimit.desc hc (𝟙 U) (hIV_left.to U)
  have hinl : i ≫ r = 𝟙 U := BinaryCofan.IsColimit.inl_desc hc (𝟙 U) (hIV_left.to U)
  refine ⟨⟨r, hinl, BinaryCofan.IsColimit.hom_ext hc ?_ (hIV_left.hom_ext _ _)⟩⟩
  change i ≫ r ≫ i = i ≫ 𝟙 X
  rw [← Category.assoc, hinl, Category.id_comp, Category.comp_id]

end GaloisCharacterization

/-! ### 3. Slice Fundamental Groups, Categorical Equivalence, and Base-Change Exactness -/

section OpenStabilizerAction

variable {C : Type u₁} [Category.{u₂} C]
  (F : C ⥤ FintypeCat.{w}) (G : Type*) [Group G] [TopologicalSpace G]
  [∀ Z, MulAction G (F.obj Z)] [∀ Z, ContinuousSMul G (F.obj Z)] [IsNaturalSMul F G]

/-- Natural multiplicative action of `openStabilizer F G X x` on each slice fiber
`(sliceFiberFunctor F X x).obj A` (`g • y = ⟨g.val • y.val, ...⟩`). -/
instance instMulActionOpenStabilizerSliceFiber (X : C) (x : F.obj X) (A : CategoryTheory.Over X) :
    MulAction (openStabilizer F G X x) ((sliceFiberFunctor F X x).obj A) where
  smul g y :=
    ⟨(g : G) • y.val, by
      rw [IsNaturalSMul.naturality (F := F) (g : G) A.hom y.val, y.property, g.property]⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g₁ g₂ y := Subtype.ext (mul_smul (g₁ : G) (g₂ : G) y.val)

/-- Coercion of the action of `openStabilizer F G X x` on `(sliceFiberFunctor F X x).obj A`. -/
@[simp, grind =]
theorem openStabilizer_smul_sliceFiber_coe (X : C) (x : F.obj X) (A : CategoryTheory.Over X)
    (g : openStabilizer F G X x) (y : (sliceFiberFunctor F X x).obj A) :
    (((g • y : (sliceFiberFunctor F X x).obj A)).val : F.obj A.left) = (g : G) • y.val := rfl

/-- `openStabilizer F G X x` acts naturally on `sliceFiberFunctor F X x`. -/
instance instIsNaturalSMulOpenStabilizerSliceFiber (X : C) (x : F.obj X) :
    IsNaturalSMul (sliceFiberFunctor F X x) (openStabilizer F G X x) where
  naturality g {_ _} u y :=
    Subtype.ext (IsNaturalSMul.naturality (F := F) (g : G) u.left y.val)

/-- Topological group structure on `openStabilizer F G X x`. -/
instance instIsTopologicalGroupOpenStabilizer [IsTopologicalGroup G] (X : C) (x : F.obj X) :
    IsTopologicalGroup (openStabilizer F G X x) :=
  Topology.IsInducing.subtypeVal.isTopologicalGroup (openStabilizer F G X x).toSubgroup.subtype

/-- The action of `openStabilizer F G X x` on each finite discrete slice fiber is continuous. -/
instance instContinuousSMulOpenStabilizerSliceFiber (X : C) (x : F.obj X)
    (A : CategoryTheory.Over X) :
    ContinuousSMul (openStabilizer F G X x) ((sliceFiberFunctor F X x).obj A) where
  continuous_smul := by
    let inclMap : (sliceFiberFunctor F X x).obj A → F.obj A.left := Subtype.val
    have hInd : Topology.IsInducing inclMap :=
      { eq_induced := by
          ext s
          exact ⟨fun _ ↦ ⟨inclMap '' s, isOpen_discrete _, Subtype.val_injective.preimage_image s⟩,
            fun _ ↦ isOpen_discrete s⟩ }
    rw [hInd.continuous_iff]
    have hcomp : inclMap ∘ (fun p : openStabilizer F G X x × (sliceFiberFunctor F X x).obj A ↦
        p.1 • p.2) = (fun q : G × F.obj A.left ↦ q.1 • q.2) ∘
          Prod.map Subtype.val inclMap := funext fun ⟨_, _⟩ ↦ rfl
    rw [hcomp]
    exact continuous_smul.comp (continuous_subtype_val.prodMap continuous_of_discreteTopology)

/-- Every open stabilizer `openStabilizer F G X x` in a compact topological group `G` is compact. -/
instance instCompactSpaceOpenStabilizer [IsTopologicalGroup G] [CompactSpace G]
    (X : C) (x : F.obj X) : CompactSpace (openStabilizer F G X x) :=
  isCompact_iff_compactSpace.mp <|
    (Subgroup.isClosed_of_isOpen (openStabilizer F G X x).toSubgroup
      (openStabilizer F G X x).isOpen).isCompact

end OpenStabilizerAction

section SliceFundamentalGroup

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  (G : Type*) [Group G] [∀ Z, MulAction G (F.obj Z)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
  (X : C) [PreGaloisCategory.IsConnected X] (x : F.obj X)

/-- For any connected object `X` in a Galois category `C` and `x : F.obj X`, the open point
stabilizer `openStabilizer F G X x` is a fundamental group of `sliceFiberFunctor F X x`. -/
instance instIsFundamentalGroupSliceFiberFunctor :
    IsFundamentalGroup (sliceFiberFunctor F X x) (openStabilizer F G X x) where
  transitive_of_isGalois A hA :=
    { exists_smul_eq := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ by
        have : PreGaloisCategory.IsConnected A := hA.toIsConnected
        have : PreGaloisCategory.IsConnected A.left := inferInstance
        obtain ⟨g, hg : g • y₁ = y₂⟩ := MulAction.exists_smul_eq G y₁ y₂
        have hg_stab : g ∈ openStabilizer F G X x := by
          rw [mem_openStabilizer_iff]
          calc g • x
              = g • F.map A.hom y₁ := by rw [hy₁]
            _ = F.map A.hom (g • y₁) := (IsNaturalSMul.naturality (F := F) g A.hom y₁).symm
            _ = F.map A.hom y₂ := by rw [hg]
            _ = x := hy₂
        exact ⟨⟨g, hg_stab⟩, Subtype.ext hg⟩ }
  continuous_smul _ := inferInstance
  non_trivial' u hu := Subtype.ext <| IsFundamentalGroup.non_trivial (F := F) (u : G) fun Z z ↦ by
    let w : (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.star X).obj Z) :=
      (sliceFiberFunctorStarIso F X x).inv.app Z z
    have hwu : u • w = w := hu ((CategoryTheory.Over.star X).obj Z) w
    have hw_counit : F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) w.val = z :=
      sliceFiberFunctorStarIso_inv_app_apply_counit F X x Z z
    calc (u : G) • z
        = (u : G) • F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) w.val := by
            rw [hw_counit]
      _ = F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) ((u : G) • w.val) :=
          (IsNaturalSMul.naturality (F := F) (u : G) _ w.val).symm
      _ = F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) w.val := by
          rw [← openStabilizer_smul_sliceFiber_coe F G X x _ u w, hwu]
      _ = z := hw_counit

/-- Topological group isomorphism `openStabilizer F G X x ≃ₜ* Aut (sliceFiberFunctor F X x)`. -/
noncomputable def openStabilizerContinuousMulEquivAutSlice :
    openStabilizer F G X x ≃ₜ* Aut (sliceFiberFunctor F X x) :=
  toAutContinuousMulEquiv (sliceFiberFunctor F X x) (openStabilizer F G X x)

/-- Defining equation for `openStabilizerContinuousMulEquivAutSlice F G X x`. -/
theorem openStabilizerContinuousMulEquivAutSlice_def :
    openStabilizerContinuousMulEquivAutSlice F G X x =
      toAutContinuousMulEquiv (sliceFiberFunctor F X x) (openStabilizer F G X x) := by
  rfl

/-- Evaluating `openStabilizerContinuousMulEquivAutSlice F G X x` at `g` gives `toAut _ _ g`. -/
@[simp, grind =]
theorem openStabilizerContinuousMulEquivAutSlice_apply (g : openStabilizer F G X x) :
    openStabilizerContinuousMulEquivAutSlice F G X x g =
      toAut (sliceFiberFunctor F X x) (openStabilizer F G X x) g := by
  change toAutContinuousMulEquiv (sliceFiberFunctor F X x) (openStabilizer F G X x) g = _
  rw [toAutContinuousMulEquiv_apply]

end SliceFundamentalGroup

section SliceEquivalenceAndBaseChange

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Canonical categorical equivalence `Over X ≌ ContAction FintypeCat.{w} (openStabilizer F G X x)`
for a connected object `X : C` and basepoint `x : F.obj X`. -/
noncomputable def equivContActionOpenStabilizer
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (G : Type*) [Group G] [∀ Z, MulAction G (F.obj Z)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
    (X : C) [PreGaloisCategory.IsConnected X] (x : F.obj X) :
    CategoryTheory.Over X ≌ ContAction FintypeCat.{w} (openStabilizer F G X x) :=
  (functorToContActionOfIsFundamentalGroup
    (sliceFiberFunctor F X x) (openStabilizer F G X x)).asEquivalence

/-- The forward functor of `equivContActionOpenStabilizer F G X x` is
`functorToContActionOfIsFundamentalGroup (sliceFiberFunctor F X x) (openStabilizer F G X x)`. -/
theorem equivContActionOpenStabilizer_functor
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (G : Type*) [Group G] [∀ Z, MulAction G (F.obj Z)]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]
    (X : C) [PreGaloisCategory.IsConnected X] (x : F.obj X) :
    (equivContActionOpenStabilizer F G X x).functor =
      functorToContActionOfIsFundamentalGroup
        (sliceFiberFunctor F X x) (openStabilizer F G X x) := by
  rfl

/-- Base change `Over.star X : C ⥤ Over X` along a connected object `X : C` is an exact functor of
Galois categories. -/
instance instIsExactFunctorStar (X : C) [PreGaloisCategory.IsConnected X] :
    IsExactFunctor (CategoryTheory.Over.star X) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨x⟩ := nonempty_fiber_of_isConnected F X
  have : FiberFunctor (CategoryTheory.Over.star X ⋙ sliceFiberFunctor F X x) :=
    FiberFunctor.of_iso (sliceFiberFunctorStarIso F X x).symm
  exact isExactFunctor_of_fiberFunctor_comp (sliceFiberFunctor F X x)

/-- Base change `Over.pullback f : Over Y ⥤ Over X` along any morphism `f : X ⟶ Y` between
connected objects in a Galois category `C` is an exact functor of Galois categories. -/
instance instIsExactFunctorPullback {X Y : C} [PreGaloisCategory.IsConnected X]
    [PreGaloisCategory.IsConnected Y] (f : X ⟶ Y) :
    IsExactFunctor (CategoryTheory.Over.pullback f) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨x⟩ := nonempty_fiber_of_isConnected F X
  have : FiberFunctor (CategoryTheory.Over.pullback f ⋙ sliceFiberFunctor F X x) :=
    FiberFunctor.of_iso (sliceFiberFunctorPullbackIso F f x).symm
  exact isExactFunctor_of_fiberFunctor_comp (sliceFiberFunctor F X x)

end SliceEquivalenceAndBaseChange

section PiOneOverStar

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- Along `sliceFiberFunctorStarIso F X x : Over.star X ⋙ sliceFiberFunctor F X x ≅ F`, the induced
fundamental group homomorphism `piOne (Over.star X) (sliceFiberFunctorStarIso F X x)` carries
`toAut (sliceFiberFunctor F X x) (openStabilizer F (Aut F) X x) σ` to `σ.val : Aut F`. -/
@[simp, grind =]
theorem piOne_overStar_toAut_eq_val (X : C) (x : F.obj X) (σ : openStabilizer F (Aut F) X x) :
    piOne (CategoryTheory.Over.star X) (sliceFiberFunctorStarIso F X x)
      (toAut (sliceFiberFunctor F X x) (openStabilizer F (Aut F) X x) σ) = (σ : Aut F) := by
  ext Z z
  rw [piOne_hom_app_apply]
  let w : (sliceFiberFunctor F X x).obj ((CategoryTheory.Over.star X).obj Z) :=
    (sliceFiberFunctorStarIso F X x).inv.app Z z
  change (sliceFiberFunctorStarIso F X x).hom.app Z
    ((toAut (sliceFiberFunctor F X x) (openStabilizer F (Aut F) X x) σ).asIso.hom.app
      ((CategoryTheory.Over.star X).obj Z) w) = (σ : Aut F).asIso.hom.app Z z
  rw [toAut_hom_app_apply, sliceFiberFunctorStarIso_hom_app_apply,
    openStabilizer_smul_sliceFiber_coe]
  change F.map ((CategoryTheory.Over.forgetAdjStar X).counit.app Z) ((σ : Aut F) • w.val) =
    (σ : Aut F) • z
  rw [← mulAction_naturality, sliceFiberFunctorStarIso_inv_app_apply_counit]

/-- Composition of `piOne (Over.star X) (sliceFiberFunctorStarIso F X x)` with
`openStabilizerContinuousMulEquivAutSlice F (Aut F) X x` coincides as a `ContinuousMonoidHom` with
the canonical open subgroup inclusion `openStabilizer F (Aut F) X x →ₜ* Aut F`. -/
@[simp]
theorem piOne_overStar_comp_openStabilizerContinuousMulEquivAutSlice
    (X : C) [PreGaloisCategory.IsConnected X] (x : F.obj X) :
    (piOne (CategoryTheory.Over.star X) (sliceFiberFunctorStarIso F X x)).comp
      (openStabilizerContinuousMulEquivAutSlice F (Aut F) X x :
        openStabilizer F (Aut F) X x →ₜ* Aut (sliceFiberFunctor F X x)) =
      ⟨(openStabilizer F (Aut F) X x).toSubgroup.subtype, continuous_subtype_val⟩ := by
  refine ContinuousMonoidHom.ext fun σ ↦ ?_
  change piOne (CategoryTheory.Over.star X) (sliceFiberFunctorStarIso F X x)
    (openStabilizerContinuousMulEquivAutSlice F (Aut F) X x σ) = (σ : Aut F)
  rw [openStabilizerContinuousMulEquivAutSlice_apply, piOne_overStar_toAut_eq_val]

/-- For a connected object `X : C`, `piOne (Over.star X) (sliceFiberFunctorStarIso F X x)` has
range equal to `(openStabilizer F (Aut F) X x).toSubgroup`. -/
theorem range_piOne_overStar_eq_openStabilizer (X : C) [PreGaloisCategory.IsConnected X]
    (x : F.obj X) :
    (piOne (CategoryTheory.Over.star X) (sliceFiberFunctorStarIso F X x)).toMonoidHom.range =
      (openStabilizer F (Aut F) X x).toSubgroup := by
  ext τ
  rw [MonoidHom.mem_range]
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun hτ ↦
    ⟨toAut (sliceFiberFunctor F X x) (openStabilizer F (Aut F) X x) ⟨τ, hτ⟩,
      piOne_overStar_toAut_eq_val F X x ⟨τ, hτ⟩⟩⟩
  obtain ⟨σ, rfl⟩ := (openStabilizerContinuousMulEquivAutSlice F (Aut F) X x).surjective η
  have hη' : piOne (CategoryTheory.Over.star X) (sliceFiberFunctorStarIso F X x)
      (openStabilizerContinuousMulEquivAutSlice F (Aut F) X x σ) = τ := hη
  rw [openStabilizerContinuousMulEquivAutSlice_apply, piOne_overStar_toAut_eq_val] at hη'
  exact hη' ▸ σ.property

end PiOneOverStar

/-! ### 4. Domain-Authentic `[Nontrivial]` $S_3$ Slice Witnesses -/

section PermThreeSliceWitnesses

open CategoryTheory.GaloisCategory

/-- In `Action FintypeCat.{0} (Equiv.Perm (Fin 3))`, the slice category `Over stdPermThreeAction`
over the connected degree-`3` object `stdPermThreeAction` is a Galois category. -/
theorem galoisCategory_over_stdPermThreeAction :
    GaloisCategory (CategoryTheory.Over stdPermThreeAction) := inferInstance

private lemma card_aut_forget_permThree :
    Nat.card (Aut (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))) = 6 := by
  let F₀ := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  have hker := galoisKernel_regPermThreeAction_toSubgroup_eq_bot
  have hq := card_quotientGaloisKernel_regPermThreeAction
  have hmul := Subgroup.card_mul_index (galoisKernel F₀ (Aut F₀) regPermThreeAction).toSubgroup
  rw [Subgroup.index_eq_card, hq, hker, Nat.card_unique, one_mul] at hmul
  exact hmul.symm

/-- `Aut (sliceFiberFunctor ... stdPermThreeAction (0 : Fin 3))` has order `2`. -/
theorem card_aut_sliceFiberFunctor_stdPermThreeAction :
    Nat.card (Aut (sliceFiberFunctor
      (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))
      stdPermThreeAction (0 : Fin 3))) = 2 := by
  let F₀ := Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))
  let pt₀ : F₀.obj stdPermThreeAction := (0 : Fin 3)
  let U := openStabilizer F₀ (Aut F₀) stdPermThreeAction pt₀
  rw [← Nat.card_congr
    (openStabilizerContinuousMulEquivAutSlice F₀ (Aut F₀) stdPermThreeAction pt₀).toEquiv]
  have hidx : U.toSubgroup.index = 3 := by
    rw [index_openStabilizer_eq_degree, degree_stdPermThreeAction]
  have hmul : Nat.card U.toSubgroup * 3 = 6 :=
    calc Nat.card U.toSubgroup * 3
        = Nat.card U.toSubgroup * U.toSubgroup.index := by rw [hidx]
      _ = Nat.card (Aut F₀) := Subgroup.card_mul_index U.toSubgroup
      _ = 6 := card_aut_forget_permThree
  change Nat.card U.toSubgroup = 2
  omega

/-- `Aut (sliceFiberFunctor ... stdPermThreeAction (0 : Fin 3))` is `[Nontrivial]`. -/
scoped instance instNontrivialAutSliceFiberFunctorStdPermThreeAction :
    Nontrivial (Aut (sliceFiberFunctor
      (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3)))
      stdPermThreeAction (0 : Fin 3))) := by
  let S := Aut (sliceFiberFunctor
    (Action.forget FintypeCat.{0} (Equiv.Perm (Fin 3))) stdPermThreeAction (0 : Fin 3))
  have hpos : 0 < Nat.card S := by rw [card_aut_sliceFiberFunctor_stdPermThreeAction]; decide
  have : Finite S := Nat.finite_of_card_ne_zero hpos.ne'
  exact Finite.one_lt_card_iff_nontrivial.mp
    (by rw [card_aut_sliceFiberFunctor_stdPermThreeAction]; decide)

/-- `Over trivTwoPermThreeAction` over the disconnected `2`-element trivial $S_3$-object is **not**
a Galois category. -/
theorem not_galoisCategory_over_trivTwoPermThreeAction :
    ¬ GaloisCategory (CategoryTheory.Over trivTwoPermThreeAction) := by
  rw [galoisCategory_iff_isConnected]
  exact not_isConnected_trivTwoPermThreeAction

end PermThreeSliceWitnesses

end PaperLib.CategoryTheory.Galois.Over

end
