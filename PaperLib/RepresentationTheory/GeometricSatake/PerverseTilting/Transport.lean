/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricSatake.PerverseTilting.Equivalence

/-!
# Shifted-Equivalence Transport of Ringel Tilting Subcategories

This module develops functorial transport of positive shift-orthogonality, degree-`1` Ringel
tilting, all-degree Ringel tilting, and perverse Ringel tilting full subcategories along
additive `ℤ`-shifted fully faithful functors and intertwined equivalences:

1. **Shifted Hom isomorphism and Ringel tilting invariance**:
   * inducing additive isomorphisms `PaperLib.CategoryTheory.shiftedHomAddEquivOfFullyFaithful`
     on shifted morphism groups `(X ⟶ Y⟦n⟧)` along any additive fully faithful functor commuting
     with `ℤ`-shifts, and
   * proving invariance of positive shift-orthogonality
     (`PaperLib.CategoryTheory.isPosShiftOrthogonal_map_iff`), degree-`1` Ringel tilting
     (`PaperLib.CategoryTheory.degOneRingelTilting_map_iff`), and all-degree Ringel tilting
     (`PaperLib.CategoryTheory.ringelTilting_map_iff`).
2. **Full-subcategory equivalences**:
   * reassociating intersection and pullback full subcategories via
     `PaperLib.CategoryTheory.ObjectProperty.infEquivInverseImage`, and
   * restricting an intertwined heart equivalence `e_heart : P.FullSubcategory ≌ Q.FullSubcategory`
     to equivalences of degree-`1`, all-degree, and perverse Ringel tilting full subcategories
     (`PaperLib.CategoryTheory.degOneRingelTiltingSubcategoryEquivalence`,
     `PaperLib.CategoryTheory.ringelTiltingSubcategoryEquivalence`,
     `PaperLib.CategoryTheory.perverseRingelTiltingSubcategoryEquivalence`).

## Main definitions

* `PaperLib.CategoryTheory.shiftedHomAddEquivOfFullyFaithful`: additive isomorphism on shifted
  morphism groups induced by a `ℤ`-shift-commuting additive fully faithful functor.
* `PaperLib.CategoryTheory.ObjectProperty.infEquivInverseImage`: canonical equivalence between the
  full subcategory of an intersection `P ⊓ R` and the pullback of `R` along `P.ι`.
* `PaperLib.CategoryTheory.degOneRingelTiltingSubcategoryEquivalence`,
  `PaperLib.CategoryTheory.ringelTiltingSubcategoryEquivalence`,
  `PaperLib.CategoryTheory.perverseRingelTiltingSubcategoryEquivalence`: Ringel tilting full
  subcategory equivalences along additive `ℤ`-shifted equivalences.

## Main results

* `PaperLib.CategoryTheory.shiftedHomAddEquivOfFullyFaithful_apply`,
  `PaperLib.CategoryTheory.shiftedHomAddEquivOfFullyFaithful_symm_apply`: evaluation formulas for
  `shiftedHomAddEquivOfFullyFaithful`.
* `PaperLib.CategoryTheory.isPosShiftOrthogonal_map_iff`,
  `PaperLib.CategoryTheory.degOneRingelTilting_map_iff`,
  `PaperLib.CategoryTheory.ringelTilting_map_iff`: invariance of positive shift-orthogonality and
  degree-`1` / all-degree Ringel tilting under `ℤ`-shift-commuting additive fully faithful functors.
* `PaperLib.CategoryTheory.degOneRingelTiltingSubcategoryEquivalence_functor_obj_obj`,
  `PaperLib.CategoryTheory.ringelTiltingSubcategoryEquivalence_functor_obj_obj`,
  `PaperLib.CategoryTheory.perverseRingelTiltingSubcategoryEquivalence_functor_obj_obj`:
  underlying-object formulas for the restricted tilting equivalences.

## References

* P. N. Achar, *Perverse Sheaves and Applications to Representation Theory* (2021), Mathematical
  Surveys and Monographs 258, American Mathematical Society, doi:10.1090/surv/258.
* M. Kashiwara and P. Schapira, *Categories and Sheaves* (2006), Grundlehren der mathematischen
  Wissenschaften 332, Springer-Verlag, doi:10.1007/3-540-27950-4.

## Tags

Ringel tilting, shifted equivalence, full subcategory, t-structure, heart
-/

public section

open CategoryTheory Limits Pretriangulated

namespace PaperLib.CategoryTheory

section ShiftedTiltingTransport

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]

/-- An additive fully faithful functor `F : C ⥤ D` commuting with `ℤ`-shifts induces an additive
isomorphism `(X ⟶ Y⟦n⟧) ≃+ (F.obj X ⟶ (F.obj Y)⟦n⟧)` on shifted morphism groups in every shift
degree `n : ℤ`. -/
@[expose] noncomputable def shiftedHomAddEquivOfFullyFaithful (F : C ⥤ D) [F.Additive]
    [F.CommShift ℤ] (hF : F.FullyFaithful) (X Y : C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) ≃+ (F.obj X ⟶ (F.obj Y)⟦n⟧) where
  toFun f := F.map f ≫ (F.commShiftIso n).hom.app Y
  invFun g := hF.preimage (g ≫ (F.commShiftIso n).inv.app Y)
  left_inv f := hF.map_injective (by simp)
  right_inv g := by simp
  map_add' _ _ := by simp [Preadditive.add_comp]

/-- Evaluation formula for `shiftedHomAddEquivOfFullyFaithful`. -/
@[simp, grind =]
theorem shiftedHomAddEquivOfFullyFaithful_apply (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (X Y : C) (n : ℤ) (f : X ⟶ Y⟦n⟧) :
    shiftedHomAddEquivOfFullyFaithful F hF X Y n f = F.map f ≫ (F.commShiftIso n).hom.app Y :=
  rfl

/-- Inverse evaluation formula for `shiftedHomAddEquivOfFullyFaithful`. -/
@[simp, grind =]
theorem shiftedHomAddEquivOfFullyFaithful_symm_apply (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (X Y : C) (n : ℤ) (g : F.obj X ⟶ (F.obj Y)⟦n⟧) :
    (shiftedHomAddEquivOfFullyFaithful F hF X Y n).symm g =
      hF.preimage (g ≫ (F.commShiftIso n).inv.app Y) :=
  rfl

/-- Positive shift-orthogonality is preserved and reflected by any additive fully faithful functor
commuting with `ℤ`-shifts. -/
theorem isPosShiftOrthogonal_map_iff (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (X Y : C) :
    IsPosShiftOrthogonal (F.obj X) (F.obj Y) ↔ IsPosShiftOrthogonal X Y := by
  rw [isPosShiftOrthogonal_iff, isPosShiftOrthogonal_iff]
  refine forall₂_congr fun n _ ↦ ?_
  let e := shiftedHomAddEquivOfFullyFaithful F hF X Y n
  exact ⟨fun h f ↦ e.injective ((h (e f)).trans (map_zero e).symm),
    fun h g ↦ by rw [← e.apply_symm_apply g, h (e.symm g), map_zero]⟩

/-- **Degree-`1` Ringel tilting invariance** along an additive fully faithful functor commuting with
`ℤ`-shifts. -/
theorem degOneRingelTilting_map_iff {W : Type*} (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (Delta Nabla : W → C) (X : C) :
    degOneRingelTilting (ObjectProperty.ofObj (fun μ ↦ F.obj (Delta μ)))
        (ObjectProperty.ofObj (fun μ ↦ F.obj (Nabla μ))) (F.obj X) ↔
      degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla) X := by
  rw [prop_degOneRingelTilting_iff, prop_degOneRingelTilting_iff,
    prop_degOneStandardCriterion_iff, prop_degOneStandardCriterion_iff,
    prop_degOneCostandardCriterion_iff, prop_degOneCostandardCriterion_iff]
  refine and_congr ?_ ?_
  · constructor
    · rintro h _ ⟨μ⟩ f
      let e := shiftedHomAddEquivOfFullyFaithful F hF X (Nabla μ) 1
      exact e.injective ((h (ObjectProperty.ofObj_apply _ μ) (e f)).trans (map_zero e).symm)
    · rintro h _ ⟨μ⟩ g
      let e := shiftedHomAddEquivOfFullyFaithful F hF X (Nabla μ) 1
      rw [← e.apply_symm_apply g, h (ObjectProperty.ofObj_apply Nabla μ) (e.symm g), map_zero]
  · constructor
    · rintro h _ ⟨μ⟩ f
      let e := shiftedHomAddEquivOfFullyFaithful F hF (Delta μ) X 1
      exact e.injective ((h (ObjectProperty.ofObj_apply _ μ) (e f)).trans (map_zero e).symm)
    · rintro h _ ⟨μ⟩ g
      let e := shiftedHomAddEquivOfFullyFaithful F hF (Delta μ) X 1
      rw [← e.apply_symm_apply g, h (ObjectProperty.ofObj_apply Delta μ) (e.symm g), map_zero]

/-- **All-degree Ringel tilting invariance** along an additive fully faithful functor commuting with
`ℤ`-shifts. -/
theorem ringelTilting_map_iff {W : Type*} (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (Delta Nabla : W → C) (X : C) :
    ringelTilting (ObjectProperty.ofObj (fun μ ↦ F.obj (Delta μ)))
        (ObjectProperty.ofObj (fun μ ↦ F.obj (Nabla μ))) (F.obj X) ↔
      ringelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla) X := by
  rw [prop_ringelTilting_iff, prop_ringelTilting_iff,
    prop_costandardAcyclic_iff, prop_costandardAcyclic_iff,
    prop_standardAcyclic_iff, prop_standardAcyclic_iff]
  refine and_congr ?_ ?_
  · constructor
    · rintro h _ ⟨μ⟩
      exact (isPosShiftOrthogonal_map_iff F hF X (Nabla μ)).mp
        (h (ObjectProperty.ofObj_apply _ μ))
    · rintro h _ ⟨μ⟩
      exact (isPosShiftOrthogonal_map_iff F hF X (Nabla μ)).mpr
        (h (ObjectProperty.ofObj_apply Nabla μ))
  · constructor
    · rintro h _ ⟨μ⟩
      exact (isPosShiftOrthogonal_map_iff F hF (Delta μ) X).mp
        (h (ObjectProperty.ofObj_apply _ μ))
    · rintro h _ ⟨μ⟩
      exact (isPosShiftOrthogonal_map_iff F hF (Delta μ) X).mpr
        (h (ObjectProperty.ofObj_apply Delta μ))

/-- Canonical equivalence `(P ⊓ R).FullSubcategory ≌ (R.inverseImage P.ι).FullSubcategory`
reassociating intersection membership with pullback along `P.ι`. -/
@[expose] def ObjectProperty.infEquivInverseImage {E : Type*} [Category* E]
    (P R : ObjectProperty E) :
    (P ⊓ R).FullSubcategory ≌ (R.inverseImage P.ι).FullSubcategory where
  functor :=
    { obj := fun X ↦ ⟨⟨X.obj, X.property.1⟩, X.property.2⟩
      map := fun f ↦ ObjectProperty.homMk (ObjectProperty.homMk f.hom) }
  inverse :=
    { obj := fun X ↦ ⟨X.obj.obj, ⟨X.obj.property, X.property⟩⟩
      map := fun f ↦ ObjectProperty.homMk f.hom.hom }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- **Equivalence of degree-`1` Ringel tilting full subcategories**: when an equivalence
`e_heart : P.FullSubcategory ≌ Q.FullSubcategory` between full subcategories is intertwined via
`comm : P.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι` with an ambient additive `ℤ`-shifted
equivalence `e_der : C ≌ D`, `e_heart` restricts to an equivalence between the degree-`1` Ringel
tilting full subcategories in `P` and `Q`. -/
noncomputable def degOneRingelTiltingSubcategoryEquivalence
    {W : Type*} {P : ObjectProperty C} {Q : ObjectProperty D}
    (e_heart : P.FullSubcategory ≌ Q.FullSubcategory)
    (e_der : C ≌ D) [e_der.functor.Additive] [e_der.functor.CommShift ℤ]
    (comm : P.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι)
    (Delta Nabla : W → C) :
    (P ⊓ degOneRingelTilting (ObjectProperty.ofObj Delta)
      (ObjectProperty.ofObj Nabla)).FullSubcategory ≌
    (Q ⊓ degOneRingelTilting (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Delta μ)))
      (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Nabla μ)))).FullSubcategory :=
  let RC := degOneRingelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla)
  let RD := degOneRingelTilting (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Delta μ)))
    (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Nabla μ)))
  have hClosed : (RD.inverseImage Q.ι).IsClosedUnderIsomorphisms :=
    { of_iso := fun iso hY ↦ RD.prop_of_iso (Q.ι.mapIso iso) hY }
  have hInv : (RD.inverseImage Q.ι).inverseImage e_heart.functor = RC.inverseImage P.ι := by
    ext X
    have hiso : e_der.functor.obj X.obj ≅ Q.ι.obj (e_heart.functor.obj X) := comm.app X
    exact (RD.prop_iff_of_iso hiso).symm.trans
      (degOneRingelTilting_map_iff e_der.functor e_der.fullyFaithfulFunctor Delta Nabla X.obj)
  (ObjectProperty.infEquivInverseImage P RC).trans
    ((e_heart.congrFullSubcategory hInv).trans (ObjectProperty.infEquivInverseImage Q RD).symm)

/-- Underlying-object formula for the forward functor of
`degOneRingelTiltingSubcategoryEquivalence`. -/
@[simp, grind =]
theorem degOneRingelTiltingSubcategoryEquivalence_functor_obj_obj
    {W : Type*} {P : ObjectProperty C} {Q : ObjectProperty D}
    (e_heart : P.FullSubcategory ≌ Q.FullSubcategory)
    (e_der : C ≌ D) [e_der.functor.Additive] [e_der.functor.CommShift ℤ]
    (comm : P.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι)
    (Delta Nabla : W → C)
    (X : (P ⊓ degOneRingelTilting (ObjectProperty.ofObj Delta)
      (ObjectProperty.ofObj Nabla)).FullSubcategory) :
    ((degOneRingelTiltingSubcategoryEquivalence e_heart e_der comm Delta Nabla).functor.obj X).obj =
      (e_heart.functor.obj ⟨X.obj, X.property.1⟩).obj := by
  rfl

/-- **Equivalence of all-degree Ringel tilting full subcategories** along an intertwined additive
`ℤ`-shifted equivalence `e_der : C ≌ D`. -/
noncomputable def ringelTiltingSubcategoryEquivalence
    {W : Type*} {P : ObjectProperty C} {Q : ObjectProperty D}
    (e_heart : P.FullSubcategory ≌ Q.FullSubcategory)
    (e_der : C ≌ D) [e_der.functor.Additive] [e_der.functor.CommShift ℤ]
    (comm : P.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι)
    (Delta Nabla : W → C) :
    (P ⊓ ringelTilting (ObjectProperty.ofObj Delta)
      (ObjectProperty.ofObj Nabla)).FullSubcategory ≌
    (Q ⊓ ringelTilting (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Delta μ)))
      (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Nabla μ)))).FullSubcategory :=
  let RC := ringelTilting (ObjectProperty.ofObj Delta) (ObjectProperty.ofObj Nabla)
  let RD := ringelTilting (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Delta μ)))
    (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Nabla μ)))
  have hClosed : (RD.inverseImage Q.ι).IsClosedUnderIsomorphisms :=
    { of_iso := fun iso hY ↦ RD.prop_of_iso (Q.ι.mapIso iso) hY }
  have hInv : (RD.inverseImage Q.ι).inverseImage e_heart.functor = RC.inverseImage P.ι := by
    ext X
    have hiso : e_der.functor.obj X.obj ≅ Q.ι.obj (e_heart.functor.obj X) := comm.app X
    exact (RD.prop_iff_of_iso hiso).symm.trans
      (ringelTilting_map_iff e_der.functor e_der.fullyFaithfulFunctor Delta Nabla X.obj)
  (ObjectProperty.infEquivInverseImage P RC).trans
    ((e_heart.congrFullSubcategory hInv).trans (ObjectProperty.infEquivInverseImage Q RD).symm)

/-- Underlying-object formula for the forward functor of
`ringelTiltingSubcategoryEquivalence`. -/
@[simp, grind =]
theorem ringelTiltingSubcategoryEquivalence_functor_obj_obj
    {W : Type*} {P : ObjectProperty C} {Q : ObjectProperty D}
    (e_heart : P.FullSubcategory ≌ Q.FullSubcategory)
    (e_der : C ≌ D) [e_der.functor.Additive] [e_der.functor.CommShift ℤ]
    (comm : P.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι)
    (Delta Nabla : W → C)
    (X : (P ⊓ ringelTilting (ObjectProperty.ofObj Delta)
      (ObjectProperty.ofObj Nabla)).FullSubcategory) :
    ((ringelTiltingSubcategoryEquivalence e_heart e_der comm Delta Nabla).functor.obj X).obj =
      (e_heart.functor.obj ⟨X.obj, X.property.1⟩).obj := by
  rfl

/-- **Perverse Ringel tilting transport** from
`(perverseRingelTilting t Delta Nabla).FullSubcategory` onto the tilting full subcategory of a
target heart `Q.FullSubcategory`. -/
noncomputable def perverseRingelTiltingSubcategoryEquivalence
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : Triangulated.TStructure C) {W : Type*} {Q : ObjectProperty D}
    (e_heart : t.heart.FullSubcategory ≌ Q.FullSubcategory)
    (e_der : C ≌ D) [e_der.functor.Additive] [e_der.functor.CommShift ℤ]
    (comm : t.heart.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι)
    (Delta Nabla : W → C) :
    (perverseRingelTilting t Delta Nabla).FullSubcategory ≌
      (Q ⊓ degOneRingelTilting (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Delta μ)))
        (ObjectProperty.ofObj (fun μ ↦ e_der.functor.obj (Nabla μ)))).FullSubcategory :=
  degOneRingelTiltingSubcategoryEquivalence e_heart e_der comm Delta Nabla

/-- Underlying-object formula for the forward functor of
`perverseRingelTiltingSubcategoryEquivalence`. -/
@[simp, grind =]
theorem perverseRingelTiltingSubcategoryEquivalence_functor_obj_obj
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : Triangulated.TStructure C) {W : Type*} {Q : ObjectProperty D}
    (e_heart : t.heart.FullSubcategory ≌ Q.FullSubcategory)
    (e_der : C ≌ D) [e_der.functor.Additive] [e_der.functor.CommShift ℤ]
    (comm : t.heart.ι ⋙ e_der.functor ≅ e_heart.functor ⋙ Q.ι)
    (Delta Nabla : W → C)
    (X : (perverseRingelTilting t Delta Nabla).FullSubcategory) :
    ((perverseRingelTiltingSubcategoryEquivalence t e_heart e_der comm Delta Nabla).functor.obj
      X).obj = (e_heart.functor.obj ⟨X.obj, X.property.1⟩).obj := by
  rfl

end ShiftedTiltingTransport

end PaperLib.CategoryTheory
