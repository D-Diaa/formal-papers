module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import TauCeti.AlgebraicTopology.DoldKan.Monoidal

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.ZMod.QuotientRing

/-!
# Additive functoriality of the Dold–Kan correspondence

Let `F : C ⥤ D` be an additive functor between idempotent complete additive categories (or between
abelian categories `A` and `B`). Because the Dold–Kan idempotent `PInfty : K[X] ⟶ K[X]` is a
universal integer-linear combination of compositions of face and degeneracy operators, applying
`F.mapHomologicalComplex _` to `PInfty` intertwines canonically with `PInfty` on
`((SimplicialObject.whiskering C D).obj F).obj X` with no exactness hypothesis on `F`.

Restricting and projecting along the normalized-chain retract (`inclusionN`, `PInftyToN` in the
pseudoabelian setting of `TauCeti.AlgebraicTopology.DoldKan.Monoidal`, and
`inclusionOfMooreComplexMap`, `PInftyToNormalizedMooreComplex` in the abelian setting) produces
natural isomorphisms `N ⋙ F.mapHomologicalComplex _ ≅ (SimplicialObject.whiskering _ _).obj F ⋙ N`
and their mates `Γ ⋙ (SimplicialObject.whiskering _ _).obj F ≅ F.mapHomologicalComplex _ ⋙ Γ`
along the Dold–Kan equivalence, resolving the functoriality `TODO` in
`Mathlib.AlgebraicTopology.DoldKan.Equivalence`. We also exhibit the non-exact additive functor
`Hom(ℤ/2ℤ, -)` on `AddCommGrpCat.{0}` as an active `[Nontrivial]` witness.

## Main declarations

* `AlgebraicTopology.DoldKan.map_QInfty_f`: degreewise commutation of `QInfty` with an additive
  functor.
* `AlgebraicTopology.DoldKan.map_PInfty_comp_alternatingFaceMapComplexIso_hom`,
  `AlgebraicTopology.DoldKan.alternatingFaceMapComplexIso_inv_comp_map_PInfty`,
  `AlgebraicTopology.DoldKan.map_QInfty_comp_alternatingFaceMapComplexIso_hom`,
  `AlgebraicTopology.DoldKan.alternatingFaceMapComplexIso_inv_comp_map_QInfty`: intertwining of
  `PInfty` and `QInfty` with `alternatingFaceMapComplexCompMapHomologicalComplexIso`.
* `CategoryTheory.Idempotents.DoldKan.NCompMapHomologicalComplexIso`,
  `CategoryTheory.Idempotents.DoldKan.ΓCompWhiskeringIso`: additive functoriality isomorphisms for
  pseudoabelian `N` and `Γ`, with retract compatibility, identity/composition coherence, and mate
  unit/counit characterizations.
* `CategoryTheory.Abelian.DoldKan.NCompMapHomologicalComplexIso`,
  `CategoryTheory.Abelian.DoldKan.ΓCompWhiskeringIso`,
  `CategoryTheory.Abelian.DoldKan.retractComparisonN`: additive functoriality isomorphisms for the
  abelian normalized Moore complex `N` and `Γ` without exactness assumptions.
* `CategoryTheory.Abelian.DoldKan.zmodTwoHomFunctor`,
  `CategoryTheory.Abelian.DoldKan.not_preservesFiniteColimits_zmodTwoHomFunctor`,
  `CategoryTheory.Abelian.DoldKan.not_isZero_N_mapHomologicalComplex_zmodTwoHomFunctor_X_zero`,
  `CategoryTheory.Abelian.DoldKan.not_isZero_whiskering_zmodTwoHomFunctor_N_X_zero`: concrete
  non-exact additive functor witness on `AddCommGrpCat.{0}`.
-/

public section

noncomputable section

open CategoryTheory Category Limits Idempotents Opposite AlgebraicTopology

open scoped Simplicial DoldKan

namespace CategoryTheory

section EquivMate

variable {C₁ D₁ C₂ D₂ : Type*} [Category* C₁] [Category* D₁] [Category* C₂] [Category* D₂]

private def equivMateIso (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) (G : C₁ ⥤ C₂) (H : D₁ ⥤ D₂)
    (α : e₁.functor ⋙ H ≅ G ⋙ e₂.functor) : e₁.inverse ⋙ G ≅ H ⋙ e₂.inverse :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e₂.unitIso ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e₁.inverse (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft e₁.inverse (Functor.isoWhiskerRight α.symm e₂.inverse) ≪≫
    Functor.isoWhiskerLeft e₁.inverse (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁.counitIso _ ≪≫
    Functor.leftUnitor _

private lemma equivMateIso_hom_app (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}
    (α : e₁.functor ⋙ H ≅ G ⋙ e₂.functor) (K : D₁) :
    (equivMateIso e₁ e₂ G H α).hom.app K =
      e₂.unitIso.hom.app (G.obj (e₁.inverse.obj K)) ≫
        e₂.inverse.map (α.inv.app (e₁.inverse.obj K)) ≫
        e₂.inverse.map (H.map (e₁.counitIso.hom.app K)) := by
  simp only [Functor.comp_obj, equivMateIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, comp_id, id_comp]

private lemma equivMateIso_inv_app (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}
    (α : e₁.functor ⋙ H ≅ G ⋙ e₂.functor) (K : D₁) :
    (equivMateIso e₁ e₂ G H α).inv.app K =
      e₂.inverse.map (H.map (e₁.counitIso.inv.app K)) ≫
        e₂.inverse.map (α.hom.app (e₁.inverse.obj K)) ≫
        e₂.unitIso.inv.app (G.obj (e₁.inverse.obj K)) := by
  simp only [Functor.comp_obj, equivMateIso, Iso.trans_inv, Functor.isoWhiskerRight_inv,
    Iso.symm_inv, assoc, Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.id_obj,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.rightUnitor_hom_app, comp_id, id_comp]

private lemma equivMateIso_hom_eq_mateEquiv (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) {G : C₁ ⥤ C₂}
    {H : D₁ ⥤ D₂} (α : e₁.functor ⋙ H ≅ G ⋙ e₂.functor) :
    (equivMateIso e₁ e₂ G H α).hom = mateEquiv e₁.toAdjunction e₂.toAdjunction α.inv := by
  ext K : 2
  simp only [Functor.comp_obj, equivMateIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, comp_id, id_comp, mateEquiv, Equivalence.toAdjunction_unit,
    Equivalence.toAdjunction_counit, Equiv.coe_fn_mk]

private lemma equivMateIso_counit (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}
    (α : e₁.functor ⋙ H ≅ G ⋙ e₂.functor) (K : D₁) :
    e₂.functor.map ((equivMateIso e₁ e₂ G H α).hom.app K) ≫ e₂.counitIso.hom.app (H.obj K) =
      α.inv.app (e₁.inverse.obj K) ≫ H.map (e₁.counitIso.hom.app K) := by
  have h := mateEquiv_counit e₁.toAdjunction e₂.toAdjunction α.inv K
  rw [← equivMateIso_hom_eq_mateEquiv] at h; exact h

private lemma unit_equivMateIso (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}
    (α : e₁.functor ⋙ H ≅ G ⋙ e₂.functor) (X : C₁) :
    G.map (e₁.unitIso.hom.app X) ≫ (equivMateIso e₁ e₂ G H α).hom.app (e₁.functor.obj X) =
      e₂.unitIso.hom.app (G.obj X) ≫ e₂.inverse.map (α.inv.app X) := by
  have h := unit_mateEquiv e₁.toAdjunction e₂.toAdjunction α.inv X
  rw [← equivMateIso_hom_eq_mateEquiv] at h; exact h

end EquivMate

end CategoryTheory

/-! ### Commutation of `PInfty` and `QInfty` with additive functors (`lem:dk-additive-pinfty`) -/

namespace AlgebraicTopology.DoldKan

section Preadditive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- An additive functor `F : C ⥤ D` commutes degreewise with `QInfty = 𝟙 - PInfty`. -/
@[simp, grind =] theorem map_QInfty_f (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) (n : ℕ) :
    (QInfty : K[((SimplicialObject.whiskering C D).obj F).obj X] ⟶ _).f n =
      F.map ((QInfty : K[X] ⟶ _).f n) := by simp only [QInfty_f, map_Q]

/-- Intertwining of `(F.mapHomologicalComplex _).map PInfty` with the forward component of
`alternatingFaceMapComplexCompMapHomologicalComplexIso F` for an additive functor `F`. -/
@[reassoc (attr := simp)]
theorem map_PInfty_comp_alternatingFaceMapComplexIso_hom (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (PInfty : K[X] ⟶ K[X]) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫ PInfty := by ext n; simp

/-- Intertwining of `(F.mapHomologicalComplex _).map PInfty` with the inverse component of
`alternatingFaceMapComplexCompMapHomologicalComplexIso F` for an additive functor `F`. -/
@[reassoc (attr := simp)]
theorem alternatingFaceMapComplexIso_inv_comp_map_PInfty (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (PInfty : K[X] ⟶ K[X]) =
      PInfty ≫ (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X := by ext n; simp

/-- Intertwining of `(F.mapHomologicalComplex _).map QInfty` with the forward component of
`alternatingFaceMapComplexCompMapHomologicalComplexIso F` for an additive functor `F`. -/
@[reassoc (attr := simp)]
theorem map_QInfty_comp_alternatingFaceMapComplexIso_hom (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (QInfty : K[X] ⟶ K[X]) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫ QInfty := by ext n; simp

/-- Intertwining of `(F.mapHomologicalComplex _).map QInfty` with the inverse component of
`alternatingFaceMapComplexCompMapHomologicalComplexIso F` for an additive functor `F`. -/
@[reassoc (attr := simp)]
theorem alternatingFaceMapComplexIso_inv_comp_map_QInfty (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (QInfty : K[X] ⟶ K[X]) =
      QInfty ≫ (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X := by ext n; simp

/-- Natural-transformation form of the commutation of `natTransPInfty` with an additive functor. -/
@[reassoc (attr := simp)]
theorem whiskerRight_natTransPInfty_comp_alternatingFaceMapComplexIso_hom (F : C ⥤ D) [F.Additive] :
    Functor.whiskerRight (natTransPInfty C) (F.mapHomologicalComplex (ComplexShape.down ℕ)) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom ≫
        Functor.whiskerLeft ((SimplicialObject.whiskering C D).obj F) (natTransPInfty D) := by
  ext X : 2; simp

end Preadditive

section RetractEngine

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

section TwoCategories

variable {NC : SimplicialObject C ⥤ ChainComplex C ℕ}
  {ND : SimplicialObject D ⥤ ChainComplex D ℕ}
  (iC : NC ⟶ alternatingFaceMapComplex C) (rC : alternatingFaceMapComplex C ⟶ NC)
  (iD : ND ⟶ alternatingFaceMapComplex D) (rD : alternatingFaceMapComplex D ⟶ ND)
  (hirC : ∀ X, iC.app X ≫ rC.app X = 𝟙 (NC.obj X)) (hriC : ∀ X, rC.app X ≫ iC.app X = PInfty)
  (hirD : ∀ Y, iD.app Y ≫ rD.app Y = 𝟙 (ND.obj Y)) (hriD : ∀ Y, rD.app Y ≫ iD.app Y = PInfty)

private def pInftyRetractCompIso (F : C ⥤ D) [F.Additive] :
    NC ⋙ F.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      (SimplicialObject.whiskering C D).obj F ⋙ ND where
  hom :=
    { app X := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (iC.app X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
        rD.app (((SimplicialObject.whiskering C D).obj F).obj X)
      naturality X Y f := by
        dsimp only [Functor.comp_map]
        rw [← Functor.map_comp_assoc, iC.naturality, Functor.map_comp_assoc]
        have hnat := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.naturality f
        dsimp only [Functor.comp_map] at hnat
        rw [reassoc_of% hnat, rD.naturality, assoc, assoc] }
  inv :=
    { app X := iD.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (rC.app X)
      naturality X Y f := by
        dsimp only [Functor.comp_map]
        rw [iD.naturality_assoc]
        have hnat := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.naturality f
        dsimp only [Functor.comp_map] at hnat
        rw [reassoc_of% hnat, ← Functor.map_comp, rC.naturality, Functor.map_comp, assoc, assoc] }
  hom_inv_id := by
    ext X : 2
    have hiP : iC.app X ≫ PInfty = iC.app X := by rw [← hriC X, ← assoc, hirC X, id_comp]
    simp only [NatTrans.comp_app, assoc, NatTrans.id_app, Functor.comp_obj]
    rw [reassoc_of% (hriD _), ← alternatingFaceMapComplexIso_inv_comp_map_PInfty_assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, ← Functor.map_comp, reassoc_of% hiP, hirC X,
      CategoryTheory.Functor.map_id]
  inv_hom_id := by
    ext X : 2
    have hiP : iD.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫ PInfty =
        iD.app (((SimplicialObject.whiskering C D).obj F).obj X) := by
      rw [← hriD _, ← assoc, hirD _, id_comp]
    simp only [NatTrans.comp_app, assoc, NatTrans.id_app, Functor.comp_obj]
    rw [← Functor.map_comp_assoc, hriC X, map_PInfty_comp_alternatingFaceMapComplexIso_hom_assoc,
      Iso.inv_hom_id_app_assoc, reassoc_of% hiP, hirD _]

private lemma pInftyRetractCompIso_hom_comp_incl (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) :
    (pInftyRetractCompIso iC rC iD rD hirC hriC hirD hriD F).hom.app X ≫
        iD.app (((SimplicialObject.whiskering C D).obj F).obj X) =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (iC.app X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X := by
  have hiP : iC.app X ≫ PInfty = iC.app X := by rw [← hriC X, ← assoc, hirC X, id_comp]
  dsimp only [pInftyRetractCompIso]
  rw [assoc, assoc, hriD _, ← map_PInfty_comp_alternatingFaceMapComplexIso_hom,
    ← Functor.map_comp_assoc, hiP]

private lemma pInftyRetractCompIso_proj_comp_hom (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (rC.app X) ≫
        (pInftyRetractCompIso iC rC iD rD hirC hriC hirD hriD F).hom.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
        rD.app (((SimplicialObject.whiskering C D).obj F).obj X) := by
  have hPr : PInfty ≫ rD.app (((SimplicialObject.whiskering C D).obj F).obj X) =
      rD.app (((SimplicialObject.whiskering C D).obj F).obj X) := by
    rw [← hriD _, assoc, hirD _, comp_id]
  dsimp only [pInftyRetractCompIso]
  rw [← Functor.map_comp_assoc, hriC X, map_PInfty_comp_alternatingFaceMapComplexIso_hom_assoc, hPr]

private lemma pInftyRetractCompIso_inv_comp_incl (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) :
    (pInftyRetractCompIso iC rC iD rD hirC hriC hirD hriD F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (iC.app X) =
      iD.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X := by
  have hiP : iD.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫ PInfty =
      iD.app (((SimplicialObject.whiskering C D).obj F).obj X) := by
    rw [← hriD _, ← assoc, hirD _, id_comp]
  dsimp only [pInftyRetractCompIso]
  rw [assoc, assoc, ← Functor.map_comp, hriC X, alternatingFaceMapComplexIso_inv_comp_map_PInfty,
    reassoc_of% hiP]

private lemma pInftyRetractCompIso_proj_comp_inv (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) :
    rD.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        (pInftyRetractCompIso iC rC iD rD hirC hriC hirD hriD F).inv.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (rC.app X) := by
  have hPr : PInfty ≫ rC.app X = rC.app X := by rw [← hriC X, assoc, hirC X, comp_id]
  dsimp only [pInftyRetractCompIso]
  rw [reassoc_of% (hriD _), ← alternatingFaceMapComplexIso_inv_comp_map_PInfty_assoc,
    ← Functor.map_comp, hPr]

end TwoCategories

private lemma pInftyRetractCompIso_id {NC : SimplicialObject C ⥤ ChainComplex C ℕ}
    (iC : NC ⟶ alternatingFaceMapComplex C) (rC : alternatingFaceMapComplex C ⟶ NC)
    (hirC : ∀ X, iC.app X ≫ rC.app X = 𝟙 (NC.obj X))
    (hriC : ∀ X, rC.app X ≫ iC.app X = PInfty) :
    pInftyRetractCompIso iC rC iC rC hirC hriC hirC hriC (𝟭 C) =
      Functor.isoWhiskerLeft NC (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)) ≪≫
        NC.rightUnitor ≪≫ NC.leftUnitor.symm ≪≫
        (Functor.isoWhiskerRight Functor.whiskeringRightObjIdIso NC).symm := by
  apply Iso.ext; ext X : 2
  dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_inv,
    Functor.whiskeringRightObjIdIso, Iso.refl_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    NatTrans.id_app, Functor.whiskeringRight_obj_obj, Functor.comp_id, Functor.id_obj]
  rw [NC.map_id X, id_comp, id_comp, comp_id]
  have h : (pInftyRetractCompIso iC rC iC rC hirC hriC hirC hriC (𝟭 C)).hom.app X ≫
      iC.app (((SimplicialObject.whiskering C C).obj (𝟭 C)).obj X) =
      (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).hom.app (NC.obj X) ≫
        iC.app X := by
    rw [pInftyRetractCompIso_hom_comp_incl]
    have hnat :=
      (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).hom.naturality (iC.app X)
    dsimp only [Functor.id_obj, Functor.id_map] at hnat; rw [← hnat]; congr 1
  have h' := h =≫ rC.app X
  dsimp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_id,
    Functor.id_obj] at h' ⊢
  simpa only [assoc, hirC X, comp_id] using h'

section ThreeCategories

variable {NC : SimplicialObject C ⥤ ChainComplex C ℕ}
  {ND : SimplicialObject D ⥤ ChainComplex D ℕ}
  {NE : SimplicialObject E ⥤ ChainComplex E ℕ}
  (iC : NC ⟶ alternatingFaceMapComplex C) (rC : alternatingFaceMapComplex C ⟶ NC)
  (iD : ND ⟶ alternatingFaceMapComplex D) (rD : alternatingFaceMapComplex D ⟶ ND)
  (iE : NE ⟶ alternatingFaceMapComplex E) (rE : alternatingFaceMapComplex E ⟶ NE)
  (hirC : ∀ X, iC.app X ≫ rC.app X = 𝟙 (NC.obj X)) (hriC : ∀ X, rC.app X ≫ iC.app X = PInfty)
  (hirD : ∀ Y, iD.app Y ≫ rD.app Y = 𝟙 (ND.obj Y)) (hriD : ∀ Y, rD.app Y ≫ iD.app Y = PInfty)
  (hirE : ∀ Z, iE.app Z ≫ rE.app Z = 𝟙 (NE.obj Z)) (hriE : ∀ Z, rE.app Z ≫ iE.app Z = PInfty)

private lemma pInftyRetractCompIso_comp (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] :
    pInftyRetractCompIso iC rC iE rE hirC hriC hirE hriE (F ⋙ G) =
      Functor.isoWhiskerLeft NC
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (pInftyRetractCompIso iC rC iD rD hirC hriC hirD hriD F)
          (G.mapHomologicalComplex (ComplexShape.down ℕ)) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft ((SimplicialObject.whiskering C D).obj F)
          (pInftyRetractCompIso iD rD iE rE hirD hriD hirE hriE G) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.whiskeringRightObjCompIso F G) NE := by
  apply Iso.ext; ext X : 2
  dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.associator_hom_app, Functor.whiskeringRightObjCompIso,
    Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatTrans.id_app, Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.assoc]
  rw [NE.map_id _, id_comp, id_comp, id_comp, comp_id]
  have h : (pInftyRetractCompIso iC rC iE rE hirC hriC hirE hriE (F ⋙ G)).hom.app X ≫
      iE.app (((SimplicialObject.whiskering C E).obj (F ⋙ G)).obj X) =
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).inv.app
          (NC.obj X) ≫ (G.mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((pInftyRetractCompIso iC rC iD rD hirC hriC hirD hriD F).hom.app X) ≫
        (pInftyRetractCompIso iD rD iE rE hirD hriD hirE hriE G).hom.app
          (((SimplicialObject.whiskering C D).obj F).obj X)) ≫
        iE.app (((SimplicialObject.whiskering D E).obj G).obj
          (((SimplicialObject.whiskering C D).obj F).obj X)) := by
    rw [pInftyRetractCompIso_hom_comp_incl, assoc, assoc, pInftyRetractCompIso_hom_comp_incl,
      ← Functor.map_comp_assoc, pInftyRetractCompIso_hom_comp_incl, Functor.map_comp_assoc]
    have hnat :=
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).inv.naturality
        (iC.app X)
    dsimp only [Functor.comp_map] at hnat; rw [← reassoc_of% hnat]; ext n; simp
  have h' := h =≫ rE.app (((SimplicialObject.whiskering C E).obj (F ⋙ G)).obj X)
  dsimp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.assoc,
    Functor.id_obj] at h' ⊢
  simpa only [assoc, hirE _, comp_id] using h'

end ThreeCategories

end RetractEngine

end AlgebraicTopology.DoldKan

/-! ### Pseudoabelian additive functoriality (`thm:dk-additive-functoriality`) -/

namespace CategoryTheory.Idempotents.DoldKan

open AlgebraicTopology.DoldKan

section SingleFunctor

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [IsIdempotentComplete C] [HasFiniteCoproducts C]
  [Preadditive D] [IsIdempotentComplete D] [HasFiniteCoproducts D]

/-- For any additive functor `F : C ⥤ D` between idempotent complete additive categories, the
normalized chain complex functor `N` commutes up to canonical natural isomorphism with `F`, with
no exactness assumption on `F`. -/
def NCompMapHomologicalComplexIso (F : C ⥤ D) [F.Additive] :
    N ⋙ F.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      (SimplicialObject.whiskering C D).obj F ⋙ N :=
  pInftyRetractCompIso inclusionN PInftyToN inclusionN PInftyToN
    inclusionN_app_comp_PInftyToN_app PInftyToN_app_comp_inclusionN_app
    inclusionN_app_comp_PInftyToN_app PInftyToN_app_comp_inclusionN_app F

/-- Component formula for `(Idempotents.DoldKan.NCompMapHomologicalComplexIso F).hom` at `X`. -/
@[grind =]
lemma NCompMapHomologicalComplexIso_hom_app (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) :
    (NCompMapHomologicalComplexIso F).hom.app X =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (inclusionN.app X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
        PInftyToN.app (((SimplicialObject.whiskering C D).obj F).obj X) := by rfl

/-- Component formula for `(Idempotents.DoldKan.NCompMapHomologicalComplexIso F).inv` at `X`. -/
@[grind =]
lemma NCompMapHomologicalComplexIso_inv_app (F : C ⥤ D) [F.Additive] (X : SimplicialObject C) :
    (NCompMapHomologicalComplexIso F).inv.app X =
      inclusionN.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (PInftyToN.app X) := by rfl

/-- Forward compatibility of `NCompMapHomologicalComplexIso F` with the normalized inclusion
`inclusionN`. -/
@[reassoc]
theorem NCompMapHomologicalComplexIso_hom_app_comp_inclusionN_app (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (NCompMapHomologicalComplexIso F).hom.app X ≫
        inclusionN.app (((SimplicialObject.whiskering C D).obj F).obj X) =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (inclusionN.app X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X :=
  pInftyRetractCompIso_hom_comp_incl _ _ _ _ _ _ _ _ F X

/-- Forward compatibility of `NCompMapHomologicalComplexIso F` with the normalized projection
`PInftyToN`. -/
@[reassoc]
theorem map_PInftyToN_app_comp_NCompMapHomologicalComplexIso_hom_app (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (PInftyToN.app X) ≫
        (NCompMapHomologicalComplexIso F).hom.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
        PInftyToN.app (((SimplicialObject.whiskering C D).obj F).obj X) :=
  pInftyRetractCompIso_proj_comp_hom _ _ _ _ _ _ _ _ F X

/-- Inverse compatibility of `NCompMapHomologicalComplexIso F` with the normalized inclusion
`inclusionN`. -/
@[reassoc]
theorem NCompMapHomologicalComplexIso_inv_app_comp_map_inclusionN_app (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    (NCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (inclusionN.app X) =
      inclusionN.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X :=
  pInftyRetractCompIso_inv_comp_incl _ _ _ _ _ _ _ _ F X

/-- Inverse compatibility of `NCompMapHomologicalComplexIso F` with the normalized projection
`PInftyToN`. -/
@[reassoc] theorem PInftyToN_app_comp_NCompMapHomologicalComplexIso_inv_app (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    PInftyToN.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        (NCompMapHomologicalComplexIso F).inv.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (PInftyToN.app X) :=
  pInftyRetractCompIso_proj_comp_inv _ _ _ _ _ _ _ _ F X

/-- Natural-transformation forward compatibility of `NCompMapHomologicalComplexIso F` with
`inclusionN`. -/
@[reassoc (attr := simp)]
theorem NCompMapHomologicalComplexIso_hom_comp_whiskerLeft_inclusionN (F : C ⥤ D) [F.Additive] :
    (NCompMapHomologicalComplexIso F).hom ≫
        Functor.whiskerLeft ((SimplicialObject.whiskering C D).obj F) inclusionN =
      Functor.whiskerRight inclusionN (F.mapHomologicalComplex (ComplexShape.down ℕ)) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom := by
  ext X : 2; exact NCompMapHomologicalComplexIso_hom_app_comp_inclusionN_app F X

/-- Natural-transformation forward compatibility of `NCompMapHomologicalComplexIso F` with
`PInftyToN`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_PInftyToN_comp_NCompMapHomologicalComplexIso_hom (F : C ⥤ D) [F.Additive] :
    Functor.whiskerRight PInftyToN (F.mapHomologicalComplex (ComplexShape.down ℕ)) ≫
        (NCompMapHomologicalComplexIso F).hom =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom ≫
        Functor.whiskerLeft ((SimplicialObject.whiskering C D).obj F) PInftyToN := by
  ext X : 2; exact map_PInftyToN_app_comp_NCompMapHomologicalComplexIso_hom_app F X

/-- Natural-transformation inverse compatibility of `NCompMapHomologicalComplexIso F` with
`inclusionN`. -/
@[reassoc (attr := simp)]
theorem NCompMapHomologicalComplexIso_inv_comp_whiskerRight_inclusionN (F : C ⥤ D) [F.Additive] :
    (NCompMapHomologicalComplexIso F).inv ≫
        Functor.whiskerRight inclusionN (F.mapHomologicalComplex (ComplexShape.down ℕ)) =
      Functor.whiskerLeft ((SimplicialObject.whiskering C D).obj F) inclusionN ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv := by
  ext X : 2; exact NCompMapHomologicalComplexIso_inv_app_comp_map_inclusionN_app F X

/-- Natural-transformation inverse compatibility of `NCompMapHomologicalComplexIso F` with
`PInftyToN`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_PInftyToN_comp_NCompMapHomologicalComplexIso_inv (F : C ⥤ D) [F.Additive] :
    Functor.whiskerLeft ((SimplicialObject.whiskering C D).obj F) PInftyToN ≫
        (NCompMapHomologicalComplexIso F).inv =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv ≫
        Functor.whiskerRight PInftyToN (F.mapHomologicalComplex (ComplexShape.down ℕ)) := by
  ext X : 2; exact PInftyToN_app_comp_NCompMapHomologicalComplexIso_inv_app F X

/-- Identity coherence for `NCompMapHomologicalComplexIso`. -/
theorem NCompMapHomologicalComplexIso_id :
    NCompMapHomologicalComplexIso (𝟭 C) =
      Functor.isoWhiskerLeft N (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)) ≪≫
        N.rightUnitor ≪≫ N.leftUnitor.symm ≪≫
        (Functor.isoWhiskerRight Functor.whiskeringRightObjIdIso N).symm :=
  pInftyRetractCompIso_id inclusionN PInftyToN
    inclusionN_app_comp_PInftyToN_app PInftyToN_app_comp_inclusionN_app

/-- For any additive functor `F : C ⥤ D` between idempotent complete additive categories, the
inverse Dold–Kan functor `Γ` commutes up to canonical natural isomorphism with `F`, defined as
the mate of `(NCompMapHomologicalComplexIso F).symm` along `Idempotents.DoldKan.equivalence`. -/
def ΓCompWhiskeringIso (F : C ⥤ D) [F.Additive] :
    Γ ⋙ (SimplicialObject.whiskering C D).obj F ≅
      F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ Γ :=
  equivMateIso (equivalence (C := C)) (equivalence (C := D))
    ((SimplicialObject.whiskering C D).obj F) (F.mapHomologicalComplex (ComplexShape.down ℕ))
    (NCompMapHomologicalComplexIso F)

/-- Component formula for `(ΓCompWhiskeringIso F).hom` at a chain complex `K`. -/
lemma ΓCompWhiskeringIso_hom_app (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ) :
    (ΓCompWhiskeringIso F).hom.app K =
      equivalence.unitIso.hom.app (((SimplicialObject.whiskering C D).obj F).obj (Γ.obj K)) ≫
        Γ.map ((NCompMapHomologicalComplexIso F).inv.app (Γ.obj K)) ≫
        Γ.map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (equivalence.counitIso.hom.app K)) :=
  equivMateIso_hom_app equivalence equivalence (NCompMapHomologicalComplexIso F) K

/-- Component formula for `(ΓCompWhiskeringIso F).inv` at a chain complex `K`. -/
lemma ΓCompWhiskeringIso_inv_app (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ) :
    (ΓCompWhiskeringIso F).inv.app K =
      Γ.map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (equivalence.counitIso.inv.app K)) ≫
        Γ.map ((NCompMapHomologicalComplexIso F).hom.app (Γ.obj K)) ≫
        equivalence.unitIso.inv.app (((SimplicialObject.whiskering C D).obj F).obj (Γ.obj K)) :=
  equivMateIso_inv_app equivalence equivalence (NCompMapHomologicalComplexIso F) K

/-- `(ΓCompWhiskeringIso F).hom` is the categorical mate of `(NCompMapHomologicalComplexIso
F).inv` along `Idempotents.DoldKan.equivalence`. -/
theorem ΓCompWhiskeringIso_hom_eq_mateEquiv (F : C ⥤ D) [F.Additive] :
    (ΓCompWhiskeringIso F).hom =
      mateEquiv (equivalence (C := C)).toAdjunction (equivalence (C := D)).toAdjunction
        (NCompMapHomologicalComplexIso F).inv :=
  equivMateIso_hom_eq_mateEquiv equivalence equivalence (NCompMapHomologicalComplexIso F)

/-- Counit characterization of `(ΓCompWhiskeringIso F).hom` along
`Idempotents.DoldKan.equivalence`. -/
@[reassoc] theorem N_map_ΓCompWhiskeringIso_hom_app_comp_counit (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    N.map ((ΓCompWhiskeringIso F).hom.app K) ≫
        equivalence.counitIso.hom.app ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) =
      (NCompMapHomologicalComplexIso F).inv.app (Γ.obj K) ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (equivalence.counitIso.hom.app K) :=
  equivMateIso_counit equivalence equivalence (NCompMapHomologicalComplexIso F) K

/-- Unit characterization of `(ΓCompWhiskeringIso F).hom` along
`Idempotents.DoldKan.equivalence`. -/
@[reassoc] theorem map_unit_comp_ΓCompWhiskeringIso_hom_app (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    ((SimplicialObject.whiskering C D).obj F).map (equivalence.unitIso.hom.app X) ≫
        (ΓCompWhiskeringIso F).hom.app (N.obj X) =
      equivalence.unitIso.hom.app (((SimplicialObject.whiskering C D).obj F).obj X) ≫
        Γ.map ((NCompMapHomologicalComplexIso F).inv.app X) :=
  unit_equivMateIso equivalence equivalence (NCompMapHomologicalComplexIso F) X

/-- Whiskered unit characterization of `(ΓCompWhiskeringIso F).hom` along
`Idempotents.DoldKan.equivalence`. -/
@[simp, reassoc]
theorem whiskerRight_unit_comp_ΓCompWhiskeringIso_hom_app (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject C) :
    Functor.whiskerRight (equivalence.unitIso.hom.app X) F ≫
        (ΓCompWhiskeringIso F).hom.app (N.obj X) =
      equivalence.unitIso.hom.app (X ⋙ F) ≫ Γ.map ((NCompMapHomologicalComplexIso F).inv.app X) :=
  map_unit_comp_ΓCompWhiskeringIso_hom_app F X

end SingleFunctor

section CompFunctors

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [IsIdempotentComplete C] [HasFiniteCoproducts C]
  [Preadditive D] [IsIdempotentComplete D] [HasFiniteCoproducts D]
  [Preadditive E] [IsIdempotentComplete E] [HasFiniteCoproducts E]

/-- Composition coherence for `NCompMapHomologicalComplexIso`. -/
theorem NCompMapHomologicalComplexIso_comp (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] :
    NCompMapHomologicalComplexIso (F ⋙ G) =
      Functor.isoWhiskerLeft N
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (NCompMapHomologicalComplexIso F)
          (G.mapHomologicalComplex (ComplexShape.down ℕ)) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft ((SimplicialObject.whiskering C D).obj F)
          (NCompMapHomologicalComplexIso G) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.whiskeringRightObjCompIso F G) N :=
  pInftyRetractCompIso_comp inclusionN PInftyToN inclusionN PInftyToN inclusionN PInftyToN
    inclusionN_app_comp_PInftyToN_app PInftyToN_app_comp_inclusionN_app
    inclusionN_app_comp_PInftyToN_app PInftyToN_app_comp_inclusionN_app
    inclusionN_app_comp_PInftyToN_app PInftyToN_app_comp_inclusionN_app F G

end CompFunctors

end CategoryTheory.Idempotents.DoldKan

/-! ### Abelian additive functoriality (`thm:dk-additive-functoriality`) -/

namespace CategoryTheory.Abelian.DoldKan

open AlgebraicTopology.DoldKan

section MooreRetractHelpers

private def mooreIncl (A : Type*) [Category* A] [Abelian A] :
    (N : SimplicialObject A ⥤ _) ⟶ alternatingFaceMapComplex A := inclusionOfMooreComplex A

private def mooreProj (A : Type*) [Category* A] [Abelian A] :
    alternatingFaceMapComplex A ⟶ (N : SimplicialObject A ⥤ _) where
  app X := PInftyToNormalizedMooreComplex X
  naturality _ _ f := PInftyToNormalizedMooreComplex_naturality f

variable {A : Type*} [Category* A] [Abelian A]

private lemma mooreIncl_comp_mooreProj (X : SimplicialObject A) :
    (mooreIncl A).app X ≫ (mooreProj A).app X = 𝟙 (N.obj X) :=
  (splitMonoInclusionOfMooreComplexMap X).id

@[reassoc] private lemma mooreProj_comp_mooreIncl (X : SimplicialObject A) :
    (mooreProj A).app X ≫ (mooreIncl A).app X = PInfty :=
  PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X

private lemma PInfty_comp_mooreProj (X : SimplicialObject A) :
    PInfty ≫ (mooreProj A).app X = (mooreProj A).app X :=
  PInfty_comp_PInftyToNormalizedMooreComplex X

@[reassoc] private lemma mooreIncl_comp_PInfty (X : SimplicialObject A) :
    (mooreIncl A).app X ≫ PInfty = (mooreIncl A).app X := inclusionOfMooreComplexMap_comp_PInfty X

end MooreRetractHelpers

section SingleAbelianFunctor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- The abelian Dold–Kan equivalence is obtained from the pseudoabelian equivalence by changing
the functor along `Abelian.DoldKan.comparisonN.symm`. -/
theorem equivalence_eq_changeFunctor_comparisonN :
    (equivalence : SimplicialObject A ≌ ChainComplex A ℕ) =
      (Idempotents.DoldKan.equivalence (C := A)).changeFunctor comparisonN.symm := by rfl

/-- Canonical retract comparison isomorphism `Abelian.DoldKan.N ≅ Idempotents.DoldKan.N` built
from the normalized Moore retract and `(Idempotents.DoldKan.inclusionN,
Idempotents.DoldKan.PInftyToN)`. -/
def retractComparisonN : (N : SimplicialObject A ⥤ _) ≅ Idempotents.DoldKan.N where
  hom := mooreIncl A ≫ Idempotents.DoldKan.PInftyToN
  inv := Idempotents.DoldKan.inclusionN ≫ mooreProj A
  hom_inv_id := by
    ext X : 2
    simp only [NatTrans.comp_app, assoc,
      Idempotents.DoldKan.PInftyToN_app_comp_inclusionN_app_assoc, mooreIncl_comp_PInfty_assoc,
      mooreIncl_comp_mooreProj, NatTrans.id_app]
  inv_hom_id := by
    ext X : 2
    simp only [NatTrans.comp_app, assoc, mooreProj_comp_mooreIncl_assoc,
      Idempotents.DoldKan.inclusionN_app_comp_PInfty_assoc,
      Idempotents.DoldKan.inclusionN_app_comp_PInftyToN_app, NatTrans.id_app]

/-- Component formula for `Abelian.DoldKan.retractComparisonN.hom` at `X`. -/
@[grind =] lemma retractComparisonN_hom_app (X : SimplicialObject A) :
    retractComparisonN.hom.app X =
      inclusionOfMooreComplexMap X ≫ Idempotents.DoldKan.PInftyToN.app X := by rfl

/-- Component formula for `Abelian.DoldKan.retractComparisonN.inv` at `X`. -/
@[grind =] lemma retractComparisonN_inv_app (X : SimplicialObject A) :
    retractComparisonN.inv.app X =
      Idempotents.DoldKan.inclusionN.app X ≫ PInftyToNormalizedMooreComplex X := by rfl

/-- For any additive functor `F : A ⥤ B` between abelian categories (with no exactness
hypothesis!), the normalized Moore complex functor `Abelian.DoldKan.N = normalizedMooreComplex`
commutes up to canonical natural isomorphism with `F`. -/
def NCompMapHomologicalComplexIso (F : A ⥤ B) [F.Additive] :
    N ⋙ F.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      (SimplicialObject.whiskering A B).obj F ⋙ N :=
  pInftyRetractCompIso (mooreIncl A) (mooreProj A) (mooreIncl B) (mooreProj B)
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl F

/-- Component formula for `(Abelian.DoldKan.NCompMapHomologicalComplexIso F).hom` at `X`. -/
@[grind =]
lemma NCompMapHomologicalComplexIso_hom_app (F : A ⥤ B) [F.Additive] (X : SimplicialObject A) :
    (NCompMapHomologicalComplexIso F).hom.app X =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (inclusionOfMooreComplexMap X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
        PInftyToNormalizedMooreComplex (((SimplicialObject.whiskering A B).obj F).obj X) := by rfl

/-- Component formula for `(Abelian.DoldKan.NCompMapHomologicalComplexIso F).inv` at `X`. -/
@[grind =]
lemma NCompMapHomologicalComplexIso_inv_app (F : A ⥤ B) [F.Additive] (X : SimplicialObject A) :
    (NCompMapHomologicalComplexIso F).inv.app X =
      inclusionOfMooreComplexMap (((SimplicialObject.whiskering A B).obj F).obj X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (PInftyToNormalizedMooreComplex X) := by rfl

/-- `Abelian.DoldKan.NCompMapHomologicalComplexIso F` is conjugate to
`Idempotents.DoldKan.NCompMapHomologicalComplexIso F` via `retractComparisonN`. -/
theorem NCompMapHomologicalComplexIso_eq_retractComparisonN (F : A ⥤ B) [F.Additive] :
    NCompMapHomologicalComplexIso F =
      Functor.isoWhiskerRight retractComparisonN (F.mapHomologicalComplex (ComplexShape.down ℕ)) ≪≫
        Idempotents.DoldKan.NCompMapHomologicalComplexIso F ≪≫
        Functor.isoWhiskerLeft ((SimplicialObject.whiskering A B).obj F)
          retractComparisonN.symm := by
  apply Iso.ext; ext X : 2
  change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map ((mooreIncl A).app X) ≫
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
      (mooreProj B).app (((SimplicialObject.whiskering A B).obj F).obj X) =
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((mooreIncl A).app X ≫ Idempotents.DoldKan.PInftyToN.app X) ≫
      (Idempotents.DoldKan.NCompMapHomologicalComplexIso F).hom.app X ≫
      Idempotents.DoldKan.inclusionN.app (((SimplicialObject.whiskering A B).obj F).obj X) ≫
      (mooreProj B).app (((SimplicialObject.whiskering A B).obj F).obj X)
  rw [Functor.map_comp_assoc,
    Idempotents.DoldKan.map_PInftyToN_app_comp_NCompMapHomologicalComplexIso_hom_app_assoc,
    Idempotents.DoldKan.PInftyToN_app_comp_inclusionN_app_assoc, PInfty_comp_mooreProj]

/-- Forward compatibility of `Abelian.DoldKan.NCompMapHomologicalComplexIso F` with the
normalized Moore inclusion `inclusionOfMooreComplexMap`. -/
@[reassoc] theorem NCompMapHomologicalComplexIso_hom_app_comp_inclusionOfMooreComplexMap
    (F : A ⥤ B) [F.Additive] (X : SimplicialObject A) :
    (NCompMapHomologicalComplexIso F).hom.app X ≫
        inclusionOfMooreComplexMap (((SimplicialObject.whiskering A B).obj F).obj X) =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (inclusionOfMooreComplexMap X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X :=
  pInftyRetractCompIso_hom_comp_incl _ _ _ _ _ _ _ _ F X

/-- Forward compatibility of `Abelian.DoldKan.NCompMapHomologicalComplexIso F` with the
normalized Moore projection `PInftyToNormalizedMooreComplex`. -/
@[reassoc] theorem map_PInftyToNormalizedMooreComplex_comp_NCompMapHomologicalComplexIso_hom
    (F : A ⥤ B) [F.Additive] (X : SimplicialObject A) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (PInftyToNormalizedMooreComplex X) ≫
        (NCompMapHomologicalComplexIso F).hom.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
        PInftyToNormalizedMooreComplex (((SimplicialObject.whiskering A B).obj F).obj X) :=
  pInftyRetractCompIso_proj_comp_hom (mooreIncl A) (mooreProj A) (mooreIncl B) (mooreProj B)
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl mooreIncl_comp_mooreProj
    mooreProj_comp_mooreIncl F X

/-- Inverse compatibility of `Abelian.DoldKan.NCompMapHomologicalComplexIso F` with the
normalized Moore inclusion `inclusionOfMooreComplexMap`. -/
@[reassoc] theorem NCompMapHomologicalComplexIso_inv_app_comp_map_inclusionOfMooreComplexMap
    (F : A ⥤ B) [F.Additive] (X : SimplicialObject A) :
    (NCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (inclusionOfMooreComplexMap X) =
      inclusionOfMooreComplexMap (((SimplicialObject.whiskering A B).obj F).obj X) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X :=
  pInftyRetractCompIso_inv_comp_incl (mooreIncl A) (mooreProj A) (mooreIncl B) (mooreProj B)
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl mooreIncl_comp_mooreProj
    mooreProj_comp_mooreIncl F X

/-- Inverse compatibility of `Abelian.DoldKan.NCompMapHomologicalComplexIso F` with the
normalized Moore projection `PInftyToNormalizedMooreComplex`. -/
@[reassoc] theorem PInftyToNormalizedMooreComplex_comp_NCompMapHomologicalComplexIso_inv_app
    (F : A ⥤ B) [F.Additive] (X : SimplicialObject A) :
    PInftyToNormalizedMooreComplex (((SimplicialObject.whiskering A B).obj F).obj X) ≫
        (NCompMapHomologicalComplexIso F).inv.app X =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app X ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (PInftyToNormalizedMooreComplex X) :=
  pInftyRetractCompIso_proj_comp_inv (mooreIncl A) (mooreProj A) (mooreIncl B) (mooreProj B)
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl mooreIncl_comp_mooreProj
    mooreProj_comp_mooreIncl F X

/-- Natural-transformation forward compatibility of
`Abelian.DoldKan.NCompMapHomologicalComplexIso F` with `inclusionOfMooreComplex`. -/
@[reassoc (attr := simp)]
theorem NCompMapHomologicalComplexIso_hom_comp_whiskerLeft_inclusionOfMooreComplex
    (F : A ⥤ B) [F.Additive] :
    (NCompMapHomologicalComplexIso F).hom ≫
        Functor.whiskerLeft ((SimplicialObject.whiskering A B).obj F) (inclusionOfMooreComplex B) =
      Functor.whiskerRight (inclusionOfMooreComplex A)
          (F.mapHomologicalComplex (ComplexShape.down ℕ)) ≫
        (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom := by
  ext X : 2; exact NCompMapHomologicalComplexIso_hom_app_comp_inclusionOfMooreComplexMap F X

/-- Identity coherence for `Abelian.DoldKan.NCompMapHomologicalComplexIso`. -/
theorem NCompMapHomologicalComplexIso_id :
    NCompMapHomologicalComplexIso (𝟭 A) =
      Functor.isoWhiskerLeft N (Functor.mapHomologicalComplexIdIso A (ComplexShape.down ℕ)) ≪≫
        N.rightUnitor ≪≫ N.leftUnitor.symm ≪≫
        (Functor.isoWhiskerRight Functor.whiskeringRightObjIdIso N).symm :=
  pInftyRetractCompIso_id (mooreIncl A) (mooreProj A)
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl

/-- For any additive functor `F : A ⥤ B` between abelian categories, `Abelian.DoldKan.Γ` commutes
up to canonical natural isomorphism with `F`, defined as the mate of
`(Abelian.DoldKan.NCompMapHomologicalComplexIso F).symm` along `Abelian.DoldKan.equivalence`
(which is obtained from `Idempotents.DoldKan.equivalence` via `comparisonN.symm`). -/
def ΓCompWhiskeringIso (F : A ⥤ B) [F.Additive] :
    Γ ⋙ (SimplicialObject.whiskering A B).obj F ≅
      F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙ Γ :=
  equivMateIso (equivalence (A := A)) (equivalence (A := B))
    ((SimplicialObject.whiskering A B).obj F) (F.mapHomologicalComplex (ComplexShape.down ℕ))
    (NCompMapHomologicalComplexIso F)

/-- Component formula for `(Abelian.DoldKan.ΓCompWhiskeringIso F).hom` at a chain complex `K`. -/
lemma ΓCompWhiskeringIso_hom_app (F : A ⥤ B) [F.Additive] (K : ChainComplex A ℕ) :
    (ΓCompWhiskeringIso F).hom.app K =
      equivalence.unitIso.hom.app (((SimplicialObject.whiskering A B).obj F).obj (Γ.obj K)) ≫
        Γ.map ((NCompMapHomologicalComplexIso F).inv.app (Γ.obj K)) ≫
        Γ.map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (equivalence.counitIso.hom.app K)) :=
  equivMateIso_hom_app equivalence equivalence (NCompMapHomologicalComplexIso F) K

/-- Component formula for `(Abelian.DoldKan.ΓCompWhiskeringIso F).inv` at a chain complex `K`. -/
lemma ΓCompWhiskeringIso_inv_app (F : A ⥤ B) [F.Additive] (K : ChainComplex A ℕ) :
    (ΓCompWhiskeringIso F).inv.app K =
      Γ.map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (equivalence.counitIso.inv.app K)) ≫
        Γ.map ((NCompMapHomologicalComplexIso F).hom.app (Γ.obj K)) ≫
        equivalence.unitIso.inv.app (((SimplicialObject.whiskering A B).obj F).obj (Γ.obj K)) :=
  equivMateIso_inv_app equivalence equivalence (NCompMapHomologicalComplexIso F) K

/-- `(Abelian.DoldKan.ΓCompWhiskeringIso F).hom` is the categorical mate of
`(Abelian.DoldKan.NCompMapHomologicalComplexIso F).inv` along `Abelian.DoldKan.equivalence`. -/
theorem ΓCompWhiskeringIso_hom_eq_mateEquiv (F : A ⥤ B) [F.Additive] :
    (ΓCompWhiskeringIso F).hom =
      mateEquiv (equivalence (A := A)).toAdjunction (equivalence (A := B)).toAdjunction
        (NCompMapHomologicalComplexIso F).inv :=
  equivMateIso_hom_eq_mateEquiv equivalence equivalence (NCompMapHomologicalComplexIso F)

/-- Counit characterization of `(Abelian.DoldKan.ΓCompWhiskeringIso F).hom` along
`Abelian.DoldKan.equivalence`. -/
@[reassoc] theorem N_map_ΓCompWhiskeringIso_hom_app_comp_counit (F : A ⥤ B) [F.Additive]
    (K : ChainComplex A ℕ) :
    N.map ((ΓCompWhiskeringIso F).hom.app K) ≫
        equivalence.counitIso.hom.app ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) =
      (NCompMapHomologicalComplexIso F).inv.app (Γ.obj K) ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (equivalence.counitIso.hom.app K) :=
  equivMateIso_counit equivalence equivalence (NCompMapHomologicalComplexIso F) K

/-- Unit characterization of `(Abelian.DoldKan.ΓCompWhiskeringIso F).hom` along
`Abelian.DoldKan.equivalence`. -/
@[reassoc] theorem map_unit_comp_ΓCompWhiskeringIso_hom_app (F : A ⥤ B) [F.Additive]
    (X : SimplicialObject A) :
    ((SimplicialObject.whiskering A B).obj F).map (equivalence.unitIso.hom.app X) ≫
        (ΓCompWhiskeringIso F).hom.app (N.obj X) =
      equivalence.unitIso.hom.app (((SimplicialObject.whiskering A B).obj F).obj X) ≫
        Γ.map ((NCompMapHomologicalComplexIso F).inv.app X) :=
  unit_equivMateIso equivalence equivalence (NCompMapHomologicalComplexIso F) X

/-- Whiskered unit characterization of `(Abelian.DoldKan.ΓCompWhiskeringIso F).hom` along
`Abelian.DoldKan.equivalence`. -/
@[simp, reassoc]
theorem whiskerRight_unit_comp_ΓCompWhiskeringIso_hom_app (F : A ⥤ B) [F.Additive]
    (X : SimplicialObject A) :
    Functor.whiskerRight (equivalence.unitIso.hom.app X) F ≫
        (ΓCompWhiskeringIso F).hom.app (N.obj X) =
      equivalence.unitIso.hom.app (X ⋙ F) ≫ Γ.map ((NCompMapHomologicalComplexIso F).inv.app X) :=
  map_unit_comp_ΓCompWhiskeringIso_hom_app F X

end SingleAbelianFunctor

section CompAbelianFunctors

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E]

/-- Composition coherence for `Abelian.DoldKan.NCompMapHomologicalComplexIso`. -/
theorem NCompMapHomologicalComplexIso_comp (F : A ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive] :
    NCompMapHomologicalComplexIso (F ⋙ G) =
      Functor.isoWhiskerLeft N
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (NCompMapHomologicalComplexIso F)
          (G.mapHomologicalComplex (ComplexShape.down ℕ)) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft ((SimplicialObject.whiskering A B).obj F)
          (NCompMapHomologicalComplexIso G) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.whiskeringRightObjCompIso F G) N :=
  pInftyRetractCompIso_comp (mooreIncl A) (mooreProj A) (mooreIncl B) (mooreProj B)
    (mooreIncl E) (mooreProj E) mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl
    mooreIncl_comp_mooreProj mooreProj_comp_mooreIncl mooreIncl_comp_mooreProj
    mooreProj_comp_mooreIncl F G

end CompAbelianFunctors

/-! ### Non-exact `[Nontrivial]` additive functor witness (`prop:dk-nonexact-additive-witness`) -/

section NonExactWitness

/-- The covariant hom-functor `Hom(ℤ/2ℤ, -) : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}`, which is
additive and left exact but fails to preserve finite colimits (is not right exact). -/
def zmodTwoHomFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (Opposite.op (AddCommGrpCat.of (ZMod 2)))

/-- Explicit `preadditiveCoyoneda` formula for `zmodTwoHomFunctor`. -/
lemma zmodTwoHomFunctor_def :
    zmodTwoHomFunctor = preadditiveCoyoneda.obj (Opposite.op (AddCommGrpCat.of (ZMod 2))) := by rfl

/-- `zmodTwoHomFunctor` is an additive functor. -/
instance instAdditiveZmodTwoHomFunctor : zmodTwoHomFunctor.Additive := by
  rw [zmodTwoHomFunctor_def]; infer_instance

private lemma hom_zmod_two_int_apply_eq_zero
    (f : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ) (x : ZMod 2) : f.hom x = 0 := by
  have hx : (2 : ℕ) • x = 0 := by
    have h20 : (2 : ZMod 2) = 0 := rfl; rw [nsmul_eq_mul, Nat.cast_ofNat, h20, zero_mul]
  have h2 : (2 : ℤ) * f.hom x = 0 := by
    have hf := congrArg f.hom hx; rwa [map_nsmul, map_zero, nsmul_eq_mul, Nat.cast_ofNat] at hf
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

/-- Every group homomorphism `ℤ/2ℤ →+ ℤ` vanishes, so `zmodTwoHomFunctor.obj (AddCommGrpCat.of
ℤ)` is a zero object in `AddCommGrpCat.{0}`. -/
theorem isZero_zmodTwoHomFunctor_obj_int :
    Limits.IsZero (zmodTwoHomFunctor.obj (AddCommGrpCat.of ℤ)) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]; refine ⟨fun f g ↦ AddCommGrpCat.ext fun x ↦ ?_⟩
  rw [hom_zmod_two_int_apply_eq_zero f x, hom_zmod_two_int_apply_eq_zero g x]

/-- The endomorphism group `Hom(ℤ/2ℤ, ℤ/2ℤ)` contains the non-zero identity morphism, so
`zmodTwoHomFunctor.obj (AddCommGrpCat.of (ZMod 2))` is not a zero object. -/
theorem not_isZero_zmodTwoHomFunctor_obj_zmod_two :
    ¬ Limits.IsZero (zmodTwoHomFunctor.obj (AddCommGrpCat.of (ZMod 2))) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]; intro hsub
  have hid : (𝟙 (AddCommGrpCat.of (ZMod 2)) :
      zmodTwoHomFunctor.obj (AddCommGrpCat.of (ZMod 2))) = 0 :=
    @Subsingleton.elim _ hsub _ _
  have h1 := congrArg
    (fun φ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) ↦ φ.hom 1) hid
  exact one_ne_zero h1

/-- `zmodTwoHomFunctor.obj (AddCommGrpCat.of (ZMod 2))` is a `[Nontrivial]` carrier. -/
instance instNontrivialZmodTwoHomFunctorObjZModTwo :
    Nontrivial (zmodTwoHomFunctor.obj (AddCommGrpCat.of (ZMod 2))) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton, ← AddCommGrpCat.isZero_iff_subsingleton] at h
  exact not_isZero_zmodTwoHomFunctor_obj_zmod_two h

private lemma mul_two_comp_intCast_zmod_two :
    ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) ≫ AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)) = 0 := by
  apply AddCommGrpCat.ext; intro n
  simp only [Linear.smul_comp, id_comp, AddCommGrpCat.hom_nsmul, ConcreteCategory.hom_ofHom,
    AddMonoidHom.smul_apply, Int.coe_castAddHom, nsmul_eq_mul, Nat.cast_ofNat,
    AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  have h20 : (2 : ZMod 2) = 0 := rfl; rw [h20, zero_mul]

private def isColimitCokernelMulTwoInt :
    Limits.IsColimit (Limits.CokernelCofork.ofπ
      (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))) mul_two_comp_intCast_zmod_two) :=
  Limits.Cofork.IsColimit.mk _ (fun s ↦ AddCommGrpCat.ofHom <| ZMod.lift 2 ⟨s.π.hom, by
      have hcond := congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ s.pt ↦ φ.hom 1) s.condition
      simp only [two_nsmul, Preadditive.add_comp, id_comp, AddCommGrpCat.hom_add,
        AddMonoidHom.add_apply, zero_comp, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at hcond
      rw [Nat.cast_ofNat, show (2 : ℤ) = 1 + 1 from rfl, map_add]; exact hcond⟩)
    (fun s ↦ AddCommGrpCat.ext fun n ↦ ZMod.lift_coe 2 _ n)
    (fun s m hm ↦ AddCommGrpCat.ext fun (x : ZMod 2) ↦ by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      simpa using congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ s.pt ↦ φ.hom n) hm)

/-- The additive functor `zmodTwoHomFunctor = Hom(ℤ/2ℤ, -)` does not preserve finite colimits
(specifically, it fails to preserve the cokernel of multiplication by `2` on `ℤ`). -/
theorem not_preservesFiniteColimits_zmodTwoHomFunctor :
    ¬ Limits.PreservesFiniteColimits zmodTwoHomFunctor := by
  intro hpres; have hc : Limits.IsColimit (zmodTwoHomFunctor.mapCocone _) :=
    Limits.isColimitOfPreserves zmodTwoHomFunctor isColimitCokernelMulTwoInt
  have hid : 𝟙 (zmodTwoHomFunctor.obj (AddCommGrpCat.of (ZMod 2))) = 0 := by
    refine hc.hom_ext fun j ↦ by cases j <;> exact isZero_zmodTwoHomFunctor_obj_int.eq_of_src _ _
  exact not_isZero_zmodTwoHomFunctor_obj_zmod_two ((Limits.IsZero.iff_id_eq_zero _).mpr hid)

/-- Active non-degenerate witness on the left-hand side of `NCompMapHomologicalComplexIso` for
the constant simplicial abelian group `X` on `ℤ/2ℤ` and the non-exact functor
`zmodTwoHomFunctor`. -/
theorem not_isZero_N_mapHomologicalComplex_zmodTwoHomFunctor_X_zero :
    ¬ Limits.IsZero
      (((N ⋙ zmodTwoHomFunctor.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((SimplicialObject.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2)))).X 0) := by
  let X := (SimplicialObject.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2))
  let e₀ : (N.obj X).X 0 ≅ AddCommGrpCat.of (ZMod 2) :=
    { hom := (inclusionOfMooreComplexMap X).f 0
      inv := (PInftyToNormalizedMooreComplex X).f 0
      hom_inv_id := by
        have hid := congrArg (fun φ ↦ φ.f 0) (splitMonoInclusionOfMooreComplexMap X).id
        exact (HomologicalComplex.comp_f _ _ 0).symm.trans hid
      inv_hom_id := by
        have hid := congrArg (fun φ ↦ φ.f 0)
          (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X)
        exact (HomologicalComplex.comp_f _ _ 0).symm.trans (hid.trans PInfty_f_0) }
  intro hz; exact not_isZero_zmodTwoHomFunctor_obj_zmod_two
    (hz.of_iso (zmodTwoHomFunctor.mapIso e₀).symm)

/-- Active non-degenerate witness on the right-hand side of `NCompMapHomologicalComplexIso` for
the constant simplicial abelian group `X` on `ℤ/2ℤ` and the non-exact functor
`zmodTwoHomFunctor`. -/
theorem not_isZero_whiskering_zmodTwoHomFunctor_N_X_zero :
    ¬ Limits.IsZero
      ((((SimplicialObject.whiskering AddCommGrpCat.{0} AddCommGrpCat.{0}).obj zmodTwoHomFunctor ⋙
        N).obj
        ((SimplicialObject.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2)))).X 0) := by
  let X := (SimplicialObject.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2))
  let e := (HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.down ℕ) 0).mapIso
    ((NCompMapHomologicalComplexIso zmodTwoHomFunctor).app X)
  intro hz; exact not_isZero_N_mapHomologicalComplex_zmodTwoHomFunctor_X_zero (hz.of_iso e)

end NonExactWitness

end CategoryTheory.Abelian.DoldKan
