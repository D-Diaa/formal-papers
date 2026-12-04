module

public import Mathlib.CategoryTheory.Limits.Indization.IndObject
public import TauCeti.CategoryTheory.Pro.Basic

import Mathlib.CategoryTheory.Limits.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# The Covariant Presheaf Inclusion and Universal Hom Formulas for Pro-Categories

Building on `TauCeti.Pro` (`TauCeti.CategoryTheory.Pro.Basic`), which realizes the pro-category
`Pro C` as `(Ind Cᵒᵖ)ᵒᵖ` with constant embedding `Pro.const : C ⥤ Pro C` and cofiltered limit
functor `Pro.lim : (I ⥤ C) ⥤ Pro C`, this module develops the presheaf-inclusion characterization
and universal Hom bijections for pro-objects, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.IsProObject`: predicate characterizing covariant functors `C ⥤ Type v`
  whose composition with `(opOpEquivalence C).functor` is an ind-object of `Cᵒᵖ`.
* `PaperLib.CategoryTheory.Pro.inclusion`: full and faithful canonical embedding
  `Pro C ⥤ (C ⥤ Type v)ᵒᵖ` induced by `Ind.inclusion Cᵒᵖ`.
* `PaperLib.CategoryTheory.Pro.inclusion.fullyFaithful`: full-faithfulness witness for
  `PaperLib.CategoryTheory.Pro.inclusion C`.
* `PaperLib.CategoryTheory.Pro.constCompInclusion`: natural isomorphism
  `Pro.const ⋙ PaperLib.CategoryTheory.Pro.inclusion C ≅ coyoneda.rightOp`.
* `PaperLib.CategoryTheory.Pro.homConstEquiv`: universal Hom bijection identifying
  `Pro.mk F ⟶ Pro.const.obj Y` with `colimit (F.op ⋙ yoneda.obj Y)`.
* `PaperLib.CategoryTheory.Pro.homLimEquiv`: universal Hom bijection identifying `X ⟶ Pro.mk G`
  with `limit (G ⋙ ((PaperLib.CategoryTheory.Pro.inclusion C).obj X).unop)`.
* `PaperLib.CategoryTheory.Pro.constInclusionId`: canonical element of
  `((PaperLib.CategoryTheory.Pro.inclusion C).obj (Pro.const.obj Y)).unop.obj Y`
  corresponding to `𝟙 Y` under `PaperLib.CategoryTheory.Pro.constCompInclusion`.

## Main results

* `PaperLib.CategoryTheory.isProObject_iff_preservesFiniteLimits`: characterization of pro-objects
  over a small finitely complete category as finite-limit-preserving functors `C ⥤ Type u`.
* `PaperLib.CategoryTheory.Pro.isProObject_inclusion` and
  `PaperLib.CategoryTheory.isProObject_coyoneda`: every object in the image of
  `PaperLib.CategoryTheory.Pro.inclusion C` and every co-representable functor
  `coyoneda.obj (op X)` gives a pro-object functor.
* `PaperLib.CategoryTheory.Pro.preservesColimits_const` and
  `PaperLib.CategoryTheory.Pro.preservesFiniteLimits_const`: exactness of `Pro.const`.
* `PaperLib.CategoryTheory.Pro.homConstEquiv_π_comp_map`,
  `PaperLib.CategoryTheory.Pro.homConstEquiv_symm_ι_apply`,
  `PaperLib.CategoryTheory.Pro.homConstEquiv_comp_const_map`,
  `PaperLib.CategoryTheory.Pro.homConstEquiv_lim_map_comp`, and
  `PaperLib.CategoryTheory.Pro.homLimEquiv_π_apply`: evaluation and naturality identities for
  the universal Hom bijections.
* `PaperLib.CategoryTheory.Pro.not_isIso_const_map_ulift_fin_one_two`: universe-polymorphic
  separation witness showing `Pro.const` reflects non-isomorphisms on finite sets.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1: Théorie des topos (Exposés I à IV)*][SGA4_I], Lecture Notes in
  Mathematics 269, Springer-Verlag, Berlin, 1972, Exposé I, §8, doi:10.1007/bfb0081551.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006], Grundlehren der
  mathematischen Wissenschaften 332, Springer-Verlag, Berlin, 2006, Chapter 6,
  doi:10.1007/3-540-27950-4.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][Borceux_1],
  Encyclopedia of Mathematics and its Applications 50, Cambridge University Press, 1994,
  ISBN 0-521-44178-1, doi:10.1017/cbo9780511525858.
* [D. C. Isaksen, *Calculating limits and colimits in pro-categories*][Isaksen_2002],
  Fundamenta Mathematicae 175 (2002), no. 2, 175–194, doi:10.4064/fm175-2-7.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

namespace PaperLib.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Predicate characterizing covariant functors `C ⥤ Type v` that represent pro-objects of `C`,
defined via `IsIndObject` on `Cᵒᵖ`. -/
@[expose]
def IsProObject (F : C ⥤ Type v) : Prop :=
  IsIndObject ((opOpEquivalence C).functor ⋙ F)

/-- Definitional unfolding of `IsProObject`. -/
theorem isProObject_def (F : C ⥤ Type v) :
    IsProObject F = IsIndObject ((opOpEquivalence C).functor ⋙ F) :=
  rfl

/-- For a small finitely complete category `C`, a functor `F : C ⥤ Type u` is a pro-object if
and only if `F` preserves finite limits. -/
theorem isProObject_iff_preservesFiniteLimits {C : Type u} [SmallCategory C]
    [HasFiniteLimits C] (F : C ⥤ Type u) :
    IsProObject F ↔ PreservesFiniteLimits F := by
  rw [IsProObject, isIndObject_iff_preservesFiniteLimits]
  refine ⟨fun _ ↦ ?_, fun _ ↦ comp_preservesFiniteLimits (opOpEquivalence C).functor F⟩
  have : PreservesFiniteLimits
      ((opOpEquivalence C).inverse ⋙ (opOpEquivalence C).functor ⋙ F) :=
    comp_preservesFiniteLimits (opOpEquivalence C).inverse ((opOpEquivalence C).functor ⋙ F)
  exact preservesFiniteLimits_of_natIso
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (opOpEquivalence C).counitIso F)

end PaperLib.CategoryTheory

namespace PaperLib.CategoryTheory.Pro

open TauCeti

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The canonical embedding `Pro C ⥤ (C ⥤ Type v)ᵒᵖ` induced by `Ind.inclusion Cᵒᵖ` and
whiskering with `opOpEquivalence C`. -/
@[expose]
noncomputable def inclusion : Pro C ⥤ (C ⥤ Type v)ᵒᵖ :=
  (Ind.inclusion Cᵒᵖ).op ⋙
    ((opOpEquivalence C).congrLeft (E := Type v)).functor.op

/-- Unfolding lemma for `PaperLib.CategoryTheory.Pro.inclusion C`. -/
theorem inclusion_def (C : Type u) [Category.{v} C] :
    inclusion C =
      (Ind.inclusion Cᵒᵖ).op ⋙ ((opOpEquivalence C).congrLeft (E := Type v)).functor.op :=
  rfl

/-- Object evaluation of `PaperLib.CategoryTheory.Pro.inclusion`. -/
theorem inclusion_obj_unop_obj (X : Pro C) (Y : C) :
    ((inclusion C).obj X).unop.obj Y =
      ((Ind.inclusion Cᵒᵖ).obj X.unop).obj (Opposite.op (Opposite.op Y)) :=
  rfl

/-- Morphism evaluation of `PaperLib.CategoryTheory.Pro.inclusion`. -/
theorem inclusion_map_unop_app {X Y : Pro C} (f : X ⟶ Y) (Z : C) :
    ((inclusion C).map f).unop.app Z =
      ((Ind.inclusion Cᵒᵖ).map f.unop).app (Opposite.op (Opposite.op Z)) :=
  rfl

/-- `PaperLib.CategoryTheory.Pro.inclusion C` is full. -/
noncomputable instance instFullInclusion (C : Type u) [Category.{v} C] :
    (inclusion C).Full :=
  inferInstanceAs <|
    ((Ind.inclusion Cᵒᵖ).op ⋙
      ((opOpEquivalence C).congrLeft (E := Type v)).functor.op).Full

/-- `PaperLib.CategoryTheory.Pro.inclusion C` is faithful. -/
instance instFaithfulInclusion (C : Type u) [Category.{v} C] :
    (inclusion C).Faithful :=
  inferInstanceAs <|
    ((Ind.inclusion Cᵒᵖ).op ⋙
      ((opOpEquivalence C).congrLeft (E := Type v)).functor.op).Faithful

/-- The canonical inclusion `Pro C ⥤ (C ⥤ Type v)ᵒᵖ` is fully faithful. -/
@[expose]
noncomputable def inclusion.fullyFaithful : (inclusion C).FullyFaithful :=
  .ofFullyFaithful _

/-- The composition `C ⥤ Pro C ⥤ (C ⥤ Type v)ᵒᵖ` is naturally isomorphic to the co-Yoneda
embedding `coyoneda.rightOp`. -/
@[expose]
noncomputable def constCompInclusion :
    (Pro.const (C := C)) ⋙ inclusion C ≅ coyoneda.rightOp :=
  NatIso.ofComponents
    (fun Y ↦ Iso.op <|
      NatIso.ofComponents (fun _ ↦ Equiv.toIso Quiver.Hom.opEquiv) (fun _ ↦ rfl) ≪≫
        ((opOpEquivalence C).congrLeft (E := Type v)).functor.mapIso
          ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).app (Opposite.op Y)).symm)
    (fun {X Y} f ↦ by
      apply Quiver.Hom.unop_inj
      ext Z h
      have nat := congrArg (fun α : _ ⟶ _ ↦ (α.app (Opposite.op (Opposite.op Z))) h.op)
        ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.naturality f.op)
      exact nat.symm)

/-- Every object in the image of `PaperLib.CategoryTheory.Pro.inclusion C` has an underlying
pro-object functor. -/
theorem isProObject_inclusion (X : Pro C) :
    IsProObject ((inclusion C).obj X).unop := by
  refine (IsIndObject.iff_of_iso
    ((Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (opOpEquivalence C).unitIso.symm
        ((Ind.inclusion Cᵒᵖ).obj X.unop)).hom).mpr ?_
  exact Ind.isIndObject_inclusion_obj X.unop

/-- `Pro.const : C ⥤ Pro C` preserves all small colimits. -/
theorem preservesColimits_const (C : Type u) [Category.{v} C] :
    PreservesColimits (Pro.const (C := C)) :=
  preservesColimitsOfSize_rightOp (Ind.yoneda (C := Cᵒᵖ))

/-- `Pro.const : C ⥤ Pro C` preserves finite limits. -/
theorem preservesFiniteLimits_const (C : Type u) [Category.{v} C] :
    PreservesFiniteLimits (Pro.const (C := C)) :=
  preservesFiniteLimits_rightOp (Ind.yoneda (C := Cᵒᵖ))

private noncomputable def proHomUnopEquiv {X Y : Pro C} : (X ⟶ Y) ≃ (Y.unop ⟶ X.unop) where
  toFun f := f.unop
  invFun g := g.op
  left_inv _ := rfl
  right_inv _ := rfl

private def proHomConstNatIso {I : Type v} [SmallCategory I] (F : I ⥤ C) (Y : C) :
    (F.op ⋙ _root_.CategoryTheory.yoneda) ⋙ (evaluation Cᵒᵖᵒᵖ (Type v)).obj
        (Opposite.op (Opposite.op Y)) ≅
      F.op ⋙ _root_.CategoryTheory.yoneda.obj Y :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Quiver.Hom.opEquiv.symm) (fun _ ↦ rfl)

/-- Universal Hom equivalence for cofiltered presentations in `Pro C` mapping into `Pro.const`:
morphisms `Pro.mk F ⟶ Pro.const.obj Y` correspond bijectively to elements of
`colimit (F.op ⋙ CategoryTheory.yoneda.obj Y)`. -/
noncomputable def homConstEquiv {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) (Y : C) :
    (Pro.mk F ⟶ Pro.const.obj Y) ≃ colimit (F.op ⋙ _root_.CategoryTheory.yoneda.obj Y) :=
  proHomUnopEquiv.trans <|
    (Ind.inclusion.fullyFaithful (C := Cᵒᵖ)).homEquiv.trans <|
      (Iso.homCongr (Ind.yonedaCompInclusion.app (Opposite.op Y))
        (Ind.limCompInclusion.app F.op)).trans <|
        yonedaEquiv.trans <|
          (colimitObjIsoColimitCompEvaluation
            (F.op ⋙ _root_.CategoryTheory.yoneda) (Opposite.op (Opposite.op Y))).toEquiv.trans
            (HasColimit.isoOfNatIso (proHomConstNatIso F Y)).toEquiv

private noncomputable def mkToConstUnop {I : Type v} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ C} {Y : C} (φ : Pro.mk F ⟶ Pro.const.obj Y) :
    (Ind.yoneda (C := Cᵒᵖ)).obj (Opposite.op Y) ⟶
      colimit (F.op ⋙ Ind.yoneda (C := Cᵒᵖ)) :=
  φ.unop

private noncomputable def indLimCompInclusionHom {I : Type v} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Cᵒᵖ) :
    (Ind.inclusion Cᵒᵖ).obj (colimit (F ⋙ Ind.yoneda (C := Cᵒᵖ))) ⟶
      colimit (F ⋙ _root_.CategoryTheory.yoneda) :=
  (Ind.limCompInclusion.app F).hom

private noncomputable def indLimCompInclusionInv {I : Type v} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Cᵒᵖ) :
    colimit (F ⋙ _root_.CategoryTheory.yoneda) ⟶
      (Ind.inclusion Cᵒᵖ).obj (colimit (F ⋙ Ind.yoneda (C := Cᵒᵖ))) :=
  (Ind.limCompInclusion.app F).inv

private theorem homConstEquiv_apply {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) (Y : C) (φ : Pro.mk F ⟶ Pro.const.obj Y) :
    homConstEquiv F Y φ =
      (HasColimit.isoOfNatIso (proHomConstNatIso F Y)).hom
        ((colimitObjIsoColimitCompEvaluation
          (F.op ⋙ _root_.CategoryTheory.yoneda) (Opposite.op (Opposite.op Y))).hom
          (yonedaEquiv
            ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op Y) ≫
              (Ind.inclusion Cᵒᵖ).map (mkToConstUnop φ) ≫
              indLimCompInclusionHom F.op))) :=
  rfl

private theorem indLimCompInclusion_ι {I : Type v} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Cᵒᵖ) (i : I) :
    (Ind.inclusion Cᵒᵖ).map (colimit.ι (F ⋙ Ind.yoneda (C := Cᵒᵖ)) i) ≫
        indLimCompInclusionHom F =
      (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (F.obj i) ≫
        colimit.ι (F ⋙ _root_.CategoryTheory.yoneda) i := by
  dsimp [indLimCompInclusionHom, Ind.limCompInclusion, Ind.lim]
  simp only [Category.id_comp, Category.comp_id, ← Category.assoc]
  erw [ι_preservesColimitIso_hom (Ind.inclusion Cᵒᵖ) (F ⋙ Ind.yoneda (C := Cᵒᵖ)) i]
  erw [ι_colimMap]
  rw [Category.assoc]
  erw [ι_colimMap]
  simp

/-- Evaluating `PaperLib.CategoryTheory.Pro.homConstEquiv` on `Pro.π F i ≫ Pro.const.map g`
recovers the canonical colimit inclusion `colimit.ι _ (op i) g`. -/
@[simp]
theorem homConstEquiv_π_comp_map {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) (Y : C) (i : I) (g : F.obj i ⟶ Y) :
    homConstEquiv F Y (Pro.π F i ≫ Pro.const.map g) =
      colimit.ι (F.op ⋙ _root_.CategoryTheory.yoneda.obj Y) (Opposite.op i) g := by
  rw [homConstEquiv_apply]
  have hpi : mkToConstUnop (Pro.π F i ≫ Pro.const.map g) =
      (Ind.yoneda (C := Cᵒᵖ)).map g.op ≫
        colimit.ι (F.op ⋙ Ind.yoneda (C := Cᵒᵖ)) (Opposite.op i) := by
    rw [mkToConstUnop, Pro.π_def, Pro.const_map]
    rfl
  rw [hpi, Functor.map_comp]
  have h1 : (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op Y) ≫
      (Ind.inclusion Cᵒᵖ).map ((Ind.yoneda (C := Cᵒᵖ)).map g.op) =
      _root_.CategoryTheory.yoneda.map g.op ≫
        (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op (F.obj i)) :=
    ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.naturality g.op).symm
  have h2 : (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op (F.obj i)) ≫
      (Ind.inclusion Cᵒᵖ).map (colimit.ι (F.op ⋙ Ind.yoneda (C := Cᵒᵖ)) (Opposite.op i)) ≫
        indLimCompInclusionHom F.op =
      colimit.ι (F.op ⋙ _root_.CategoryTheory.yoneda) (Opposite.op i) := by
    rw [indLimCompInclusion_ι F.op (Opposite.op i), ← Category.assoc]
    erw [Iso.inv_hom_id_app]
    exact Category.id_comp _
  rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc, h2]
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  have hc1 := ConcreteCategory.congr_hom
    (colimitObjIsoColimitCompEvaluation_ι_app_hom
      (F.op ⋙ _root_.CategoryTheory.yoneda) (Opposite.op i) (Opposite.op (Opposite.op Y))) g.op
  have hc2 := ConcreteCategory.congr_hom
    (HasColimit.ι_isoOfNatIso_hom (proHomConstNatIso F Y) (Opposite.op i)) g.op
  simp only [comp_apply] at hc1 hc2
  rw [hc1, hc2]
  rfl

/-- Evaluating the inverse of `PaperLib.CategoryTheory.Pro.homConstEquiv` on a colimit inclusion
`colimit.ι (F.op ⋙ CategoryTheory.yoneda.obj Y) i g` yields
`Pro.π F i.unop ≫ Pro.const.map g`. -/
theorem homConstEquiv_symm_ι_apply {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) (Y : C) (i : Iᵒᵖ) (g : F.obj i.unop ⟶ Y) :
    (homConstEquiv F Y).symm
        (colimit.ι (F.op ⋙ _root_.CategoryTheory.yoneda.obj Y) i g) =
      Pro.π F i.unop ≫ Pro.const.map g := by
  rw [Equiv.symm_apply_eq]
  simp

/-- Naturality of `PaperLib.CategoryTheory.Pro.homConstEquiv` with respect to postcomposition in
`Y : C`. -/
theorem homConstEquiv_comp_const_map {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) {Y Z : C} (φ : Pro.mk F ⟶ Pro.const.obj Y) (h : Y ⟶ Z) :
    homConstEquiv F Z (φ ≫ Pro.const.map h) =
      colim.map (whiskerLeft F.op (_root_.CategoryTheory.yoneda.map h))
        (homConstEquiv F Y φ) := by
  obtain ⟨x, rfl⟩ := (homConstEquiv F Y).symm.surjective φ
  obtain ⟨i, g, rfl⟩ := Types.jointly_surjective'.{v, v} x
  rw [homConstEquiv_symm_ι_apply, Category.assoc, ← Functor.map_comp,
    homConstEquiv_π_comp_map, homConstEquiv_π_comp_map]
  simp only [← comp_apply, colimit.ι_map]
  rfl

/-- Naturality of `PaperLib.CategoryTheory.Pro.homConstEquiv` with respect to natural
transformations `F' ⟶ F`. -/
@[simp]
theorem homConstEquiv_lim_map_comp {I : Type v} [SmallCategory I] [IsCofiltered I]
    {F' F : I ⥤ C} (α : F' ⟶ F) (Y : C) (φ : Pro.mk F ⟶ Pro.const.obj Y) :
    homConstEquiv F' Y (Pro.lim.map α ≫ φ) =
      colim.map (whiskerRight (NatTrans.op α) (_root_.CategoryTheory.yoneda.obj Y))
        (homConstEquiv F Y φ) := by
  obtain ⟨x, rfl⟩ := (homConstEquiv F Y).symm.surjective φ
  obtain ⟨i, g, rfl⟩ := Types.jointly_surjective'.{v, v} x
  rw [homConstEquiv_symm_ι_apply, ← Category.assoc, Pro.lim_map_π, Category.assoc,
    ← Functor.map_comp, homConstEquiv_π_comp_map, homConstEquiv_π_comp_map]
  simp only [← comp_apply, colimit.ι_map]
  rfl

private noncomputable def proHomLimNatIso {J : Type v} [SmallCategory J]
    (X : Pro C) (G : J ⥤ C) :
    (opOpEquivalence J).inverse ⋙ G.op.op ⋙ (Ind.inclusion Cᵒᵖ).obj X.unop ≅
      G ⋙ ((inclusion C).obj X).unop :=
  NatIso.ofComponents (fun _ ↦ ⟨TypeCat.ofHom id, TypeCat.ofHom id, rfl, rfl⟩) (fun _ ↦ rfl)

/-- Universal Hom equivalence for morphisms into a presented pro-object in `Pro C` via
`colimitYonedaHomEquiv`: `Hom(X, Pro.mk G) ≃ limit (G ⋙ ((inclusion C).obj X).unop)`. -/
noncomputable def homLimEquiv {J : Type v} [SmallCategory J] [IsCofiltered J]
    (X : Pro C) (G : J ⥤ C) :
    (X ⟶ Pro.mk G) ≃ limit (G ⋙ ((inclusion C).obj X).unop) :=
  proHomUnopEquiv.trans <|
    (Ind.inclusion.fullyFaithful (C := Cᵒᵖ)).homEquiv.trans <|
      (Iso.homCongr (Ind.limCompInclusion.app G.op) (Iso.refl _)).trans <|
        (colimitYonedaHomEquiv G.op ((Ind.inclusion Cᵒᵖ).obj X.unop)).trans <|
          (Functor.Initial.limitIso (opOpEquivalence J).inverse
            (G.op.op ⋙ (Ind.inclusion Cᵒᵖ).obj X.unop)).symm.toEquiv.trans
            (HasLimit.isoOfNatIso (proHomLimNatIso X G)).toEquiv

private noncomputable def toMkUnop {J : Type v} [SmallCategory J] [IsCofiltered J]
    {X : Pro C} {G : J ⥤ C} (f : X ⟶ Pro.mk G) :
    colimit (G.op ⋙ Ind.yoneda (C := Cᵒᵖ)) ⟶ X.unop :=
  f.unop

private theorem homLimEquiv_apply {J : Type v} [SmallCategory J] [IsCofiltered J]
    (X : Pro C) (G : J ⥤ C) (f : X ⟶ Pro.mk G) :
    homLimEquiv X G f =
      (HasLimit.isoOfNatIso (proHomLimNatIso X G)).hom
        ((Functor.Initial.limitIso (opOpEquivalence J).inverse
          (G.op.op ⋙ (Ind.inclusion Cᵒᵖ).obj X.unop)).inv
          (colimitYonedaHomEquiv G.op ((Ind.inclusion Cᵒᵖ).obj X.unop)
            (indLimCompInclusionInv G.op ≫
              (Ind.inclusion Cᵒᵖ).map (toMkUnop f)))) :=
  rfl

/-- The canonical element of `((inclusion C).obj (Pro.const.obj Y)).unop.obj Y` corresponding to
`𝟙 Y` under `PaperLib.CategoryTheory.Pro.constCompInclusion`. -/
@[expose]
noncomputable def constInclusionId (Y : C) :
    ((inclusion C).obj (Pro.const.obj Y)).unop.obj Y :=
  ((constCompInclusion (C := C)).hom.app Y).unop.app Y (𝟙 Y)

private theorem constInclusionId_eq (Y : C) :
    constInclusionId Y =
      ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op Y)).app
        (Opposite.op (Opposite.op Y)) (𝟙 (Opposite.op Y)) := by
  rfl

/-- Evaluating the `j`-th limit projection of `PaperLib.CategoryTheory.Pro.homLimEquiv X G f`
recovers the action of `PaperLib.CategoryTheory.Pro.inclusion` on `f ≫ Pro.π G j` applied to
`constInclusionId (G.obj j)`. -/
@[simp]
theorem homLimEquiv_π_apply {J : Type v} [SmallCategory J] [IsCofiltered J]
    (X : Pro C) (G : J ⥤ C) (f : X ⟶ Pro.mk G) (j : J) :
    limit.π (G ⋙ ((inclusion C).obj X).unop) j (homLimEquiv X G f) =
      ((inclusion C).map (f ≫ Pro.π G j)).unop.app (G.obj j)
        (constInclusionId (G.obj j)) := by
  rw [homLimEquiv_apply, HasLimit.isoOfNatIso_hom_π_apply, constInclusionId_eq]
  have hpi : (f ≫ Pro.π G j).unop =
      colimit.ι (G.op ⋙ Ind.yoneda (C := Cᵒᵖ)) (Opposite.op j) ≫ toMkUnop f := by
    rw [toMkUnop, Pro.π_def]
    rfl
  rw [inclusion_map_unop_app, hpi]
  change limit.π ((opOpEquivalence J).inverse ⋙ G.op.op ⋙ (Ind.inclusion Cᵒᵖ).obj X.unop)
      j ((Functor.Initial.limitIso (opOpEquivalence J).inverse
        (G.op.op ⋙ (Ind.inclusion Cᵒᵖ).obj X.unop)).inv
        (colimitYonedaHomEquiv G.op ((Ind.inclusion Cᵒᵖ).obj X.unop)
          (indLimCompInclusionInv G.op ≫
            (Ind.inclusion Cᵒᵖ).map (toMkUnop f)))) =
    ((Ind.inclusion Cᵒᵖ).map
      (colimit.ι (G.op ⋙ Ind.yoneda (C := Cᵒᵖ)) (Opposite.op j) ≫
        toMkUnop f)).app
        (Opposite.op (Opposite.op (G.obj j)))
        (((Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op (G.obj j))).app
          (Opposite.op (Opposite.op (G.obj j))) (𝟙 (Opposite.op (G.obj j))))
  rw [← comp_apply, Functor.Initial.limitIso_inv, limit.pre_π]
  have h := colimitYonedaHomEquiv_π_apply G.op ((Ind.inclusion Cᵒᵖ).obj X.unop)
    (indLimCompInclusionInv G.op ≫ (Ind.inclusion Cᵒᵖ).map (toMkUnop f))
    (Opposite.op (Opposite.op j))
  erw [h]
  rw [Functor.map_comp]
  simp only [NatTrans.comp_app, comp_apply]
  let x₀ := ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (Opposite.op (G.obj j))).app
    (Opposite.op (Opposite.op (G.obj j))) (𝟙 (Opposite.op (G.obj j)))
  have hi := congrArg (fun α : _ ⟶ _ ↦ (α.app (Opposite.op (Opposite.op (G.obj j)))) x₀)
    (indLimCompInclusion_ι G.op (Opposite.op j))
  simp only [NatTrans.comp_app, comp_apply] at hi
  have hxx : ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (Opposite.op (G.obj j))).app
      (Opposite.op (Opposite.op (G.obj j))) x₀ = 𝟙 (Opposite.op (G.obj j)) := by
    rw [← comp_apply, ← NatTrans.comp_app]
    erw [Iso.inv_hom_id_app]
    rfl
  erw [hxx] at hi
  have hi'' := congrArg ((indLimCompInclusionInv G.op).app
    (Opposite.op (Opposite.op (G.obj j)))) hi
  have hinv : (indLimCompInclusionInv G.op).app (Opposite.op (Opposite.op (G.obj j)))
      ((indLimCompInclusionHom G.op).app (Opposite.op (Opposite.op (G.obj j)))
        (((Ind.inclusion Cᵒᵖ).map
          (colimit.ι (G.op ⋙ Ind.yoneda (C := Cᵒᵖ)) (Opposite.op j))).app
            (Opposite.op (Opposite.op (G.obj j))) x₀)) =
      ((Ind.inclusion Cᵒᵖ).map
        (colimit.ι (G.op ⋙ Ind.yoneda (C := Cᵒᵖ)) (Opposite.op j))).app
          (Opposite.op (Opposite.op (G.obj j))) x₀ := by
    have hcomp : indLimCompInclusionHom G.op ≫ indLimCompInclusionInv G.op = 𝟙 _ :=
      (Ind.limCompInclusion.app G.op).hom_inv_id
    rw [← comp_apply, ← NatTrans.comp_app, hcomp]
    rfl
  rw [hinv] at hi''
  erw [hi'']
  rfl

/-- Universe-polymorphic negative witness: `Pro.const` reflects non-isomorphisms in `Type u`,
witnessed by the non-surjective inclusion `ULift.{u} (Fin 1) → ULift.{u} (Fin 2)`. -/
theorem not_isIso_const_map_ulift_fin_one_two :
    ¬ IsIso ((Pro.const (C := Type u)).map
      (TypeCat.ofHom (fun (_ : ULift.{u} (Fin 1)) ↦ ULift.up.{u} (0 : Fin 2)))) := by
  intro h
  have h' : IsIso (TypeCat.ofHom (fun (_ : ULift.{u} (Fin 1)) ↦ ULift.up.{u} (0 : Fin 2))) :=
    isIso_of_fully_faithful (Pro.const (C := Type u)) _
  have hsurj :
      Function.Surjective
        (TypeCat.ofHom (fun (_ : ULift.{u} (Fin 1)) ↦ ULift.up.{u} (0 : Fin 2))) :=
    (isIso_iff_bijective _).mp h' |>.2
  obtain ⟨_, hx⟩ := hsurj (ULift.up.{u} (1 : Fin 2))
  have hx' : (0 : Fin 2) = 1 := congrArg ULift.down hx
  exact absurd hx' (by decide)

end PaperLib.CategoryTheory.Pro

namespace PaperLib.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Every co-representable functor `coyoneda.obj (op X)` is a pro-object. -/
theorem isProObject_coyoneda (X : C) :
    IsProObject (coyoneda.obj (Opposite.op X)) :=
  (IsIndObject.iff_of_iso
    (isoWhiskerLeft (opOpEquivalence C).functor
      ((PaperLib.CategoryTheory.Pro.constCompInclusion (C := C)).app X).unop).hom).mpr
    (PaperLib.CategoryTheory.Pro.isProObject_inclusion (TauCeti.Pro.const.obj X))

end PaperLib.CategoryTheory
