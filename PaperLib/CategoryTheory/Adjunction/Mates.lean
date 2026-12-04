module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Conjugate Commutation Mates and Adjoint Transport Across Equivalences

When four adjunctions form a square of categories, passing to composite adjunctions along the two
routes of the square identifies left-adjoint commutation natural isomorphisms bijectively with
right-adjoint commutation natural isomorphisms. Specializing one pair of sides to adjoint
equivalences yields a two-sided conjugate dictionary for transporting adjoints and commutation data
across equivalences of categories.

## Main declarations

- `CategoryTheory.Adjunction.conjugateCommIsoEquiv`,
  `CategoryTheory.Adjunction.nonempty_commIso_iff`,
  `CategoryTheory.Adjunction.conjugateCommIsoEquiv_refl`,
  `CategoryTheory.Adjunction.conjugateCommIsoEquiv_hom_app`,
  `CategoryTheory.Adjunction.conjugateCommIsoEquiv_inv_app`,
  `CategoryTheory.Adjunction.conjugateCommIsoEquiv_symm_hom_app`,
  `CategoryTheory.Adjunction.conjugateCommIsoEquiv_symm_inv_app`:
  canonical bijection `(F₁ ⋙ L₂ ≅ L₁ ⋙ F₂) ≃ (G₂ ⋙ R₁ ≅ R₂ ⋙ G₁)` between left and right
  commutation natural isomorphisms across a square of adjunctions, identity preservation on
  endoadjunctions, and explicit unit–counit component formulas in all four directions.
- `CategoryTheory.Iso.symmEquiv`,
  `CategoryTheory.Adjunction.commEquivalenceIsoEquiv`,
  `CategoryTheory.Adjunction.nonempty_commEquivalenceIso_iff`,
  `CategoryTheory.Adjunction.ofRightCompEquivalence`,
  `CategoryTheory.Adjunction.leftAdjointCompEquivalenceIso`,
  `CategoryTheory.Adjunction.ofLeftCompEquivalence`,
  `CategoryTheory.Adjunction.rightAdjointCompEquivalenceIso`:
  canonical bijection `(L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂) ≃ (R₁ ⋙ eC.functor ≅ eD.functor ⋙ R₂)`
  intertwining adjoints across equivalences of categories, together with symmetric left- and
  right-adjoint transport and uniqueness natural isomorphisms.
- `CategoryTheory.prodSwapAssocIso`,
  `CategoryTheory.Types.conjugateCommIsoEquiv_prodSwapAssocIso_hom_app`,
  `CategoryTheory.Types.conjugateCommIsoEquiv_prodSwapAssocIso_nat_ne_refl`:
  outer-factor swap natural isomorphism on binary Cartesian products in `Type u`, explicit
  argument-swapping evaluation of its conjugate mate across
  `CategoryTheory.Types.tensorProductAdjunction`, and separation from the identity natural
  isomorphism on `ℕ`.
-/

@[expose] public section

namespace CategoryTheory

open Category CategoryTheory.Functor Opposite MonoidalCategory

/-! ### 1. Conjugate commutation mates across composite adjunctions -/

section ConjugateCommutationMates

namespace Adjunction

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : D₁ ⥤ D₂} {R₂ : D₂ ⥤ D₁}
  {F₁ : C₁ ⥤ D₁} {G₁ : D₁ ⥤ C₁} {F₂ : C₂ ⥤ D₂} {G₂ : D₂ ⥤ C₂}

/-- Canonical bijection between left-adjoint commutation natural isomorphisms
`F₁ ⋙ L₂ ≅ L₁ ⋙ F₂` and right-adjoint commutation natural isomorphisms `G₂ ⋙ R₁ ≅ R₂ ⋙ G₁`
across a square of adjunctions `L₁ ⊣ R₁`, `L₂ ⊣ R₂`, `F₁ ⊣ G₁`, and `F₂ ⊣ G₂`, defined via
`CategoryTheory.conjugateIsoEquiv` on the composite adjunctions `adj₁.comp adjF₂` and
`adjF₁.comp adj₂`. -/
def conjugateCommIsoEquiv
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂) :
    (F₁ ⋙ L₂ ≅ L₁ ⋙ F₂) ≃ (G₂ ⋙ R₁ ≅ R₂ ⋙ G₁) :=
  conjugateIsoEquiv (adj₁.comp adjF₂) (adjF₁.comp adj₂)

/-- Definitional characterization of `CategoryTheory.Adjunction.conjugateCommIsoEquiv` as
`CategoryTheory.conjugateIsoEquiv` across `(adj₁.comp adjF₂)` and `(adjF₁.comp adj₂)`. -/
lemma conjugateCommIsoEquiv_def
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂) :
    conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂ =
      conjugateIsoEquiv (adj₁.comp adjF₂) (adjF₁.comp adj₂) :=
  rfl

/-- Forward evaluation of `CategoryTheory.Adjunction.conjugateCommIsoEquiv` via
`CategoryTheory.conjugateIsoEquiv` on the composite adjunctions. -/
@[grind =]
lemma conjugateCommIsoEquiv_apply
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂)
    (α : F₁ ⋙ L₂ ≅ L₁ ⋙ F₂) :
    conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂ α =
      conjugateIsoEquiv (adj₁.comp adjF₂) (adjF₁.comp adj₂) α :=
  rfl

/-- Inverse evaluation of `CategoryTheory.Adjunction.conjugateCommIsoEquiv` via
`(CategoryTheory.conjugateIsoEquiv ...).symm` on the composite adjunctions. -/
@[grind =]
lemma conjugateCommIsoEquiv_symm_apply
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂)
    (β : G₂ ⋙ R₁ ≅ R₂ ⋙ G₁) :
    (conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂).symm β =
      (conjugateIsoEquiv (adj₁.comp adjF₂) (adjF₁.comp adj₂)).symm β :=
  rfl

/-- Existence of a left-adjoint commutation natural isomorphism `F₁ ⋙ L₂ ≅ L₁ ⋙ F₂` is equivalent
to existence of a right-adjoint commutation natural isomorphism `G₂ ⋙ R₁ ≅ R₂ ⋙ G₁`. -/
theorem nonempty_commIso_iff
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂) :
    Nonempty (F₁ ⋙ L₂ ≅ L₁ ⋙ F₂) ↔ Nonempty (G₂ ⋙ R₁ ≅ R₂ ⋙ G₁) :=
  (conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂).nonempty_congr

/-- For any endoadjunction `adj : L ⊣ R` on a category `C`,
`CategoryTheory.Adjunction.conjugateCommIsoEquiv` carries `Iso.refl (L ⋙ L)` to
`Iso.refl (R ⋙ R)`. -/
@[simp, grind =]
theorem conjugateCommIsoEquiv_refl {C : Type*} [Category* C] {L R : C ⥤ C} (adj : L ⊣ R) :
    conjugateCommIsoEquiv adj adj adj adj (Iso.refl (L ⋙ L)) = Iso.refl (R ⋙ R) := by
  ext X
  simp only [conjugateCommIsoEquiv_apply, conjugateIsoEquiv_apply_hom, Iso.refl_hom,
    conjugateEquiv_id]

/-- Explicit unit–counit component formula for the forward morphism of
`CategoryTheory.Adjunction.conjugateCommIsoEquiv` at `X : D₂`. -/
@[reassoc]
theorem conjugateCommIsoEquiv_hom_app
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂)
    (α : F₁ ⋙ L₂ ≅ L₁ ⋙ F₂) (X : D₂) :
    (conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂ α).hom.app X =
      adjF₁.unit.app (R₁.obj (G₂.obj X)) ≫
        G₁.map (adj₂.unit.app (F₁.obj (R₁.obj (G₂.obj X)))) ≫
        G₁.map (R₂.map (α.hom.app (R₁.obj (G₂.obj X)))) ≫
        G₁.map (R₂.map (F₂.map (adj₁.counit.app (G₂.obj X)) ≫ adjF₂.counit.app X)) := by
  rw [conjugateCommIsoEquiv_apply, conjugateIsoEquiv_apply_hom, conjugateEquiv_apply_app,
    comp_unit_app, comp_counit_app]
  simp only [comp_obj, Functor.comp_map, assoc]

/-- Explicit unit–counit component formula for the inverse morphism of
`CategoryTheory.Adjunction.conjugateCommIsoEquiv` at `X : D₂`. -/
@[reassoc]
theorem conjugateCommIsoEquiv_inv_app
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂)
    (α : F₁ ⋙ L₂ ≅ L₁ ⋙ F₂) (X : D₂) :
    (conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂ α).inv.app X =
      adj₁.unit.app (G₁.obj (R₂.obj X)) ≫
        R₁.map (adjF₂.unit.app (L₁.obj (G₁.obj (R₂.obj X)))) ≫
        R₁.map (G₂.map (α.inv.app (G₁.obj (R₂.obj X)))) ≫
        R₁.map (G₂.map (L₂.map (adjF₁.counit.app (R₂.obj X)) ≫ adj₂.counit.app X)) := by
  rw [conjugateCommIsoEquiv_apply, conjugateIsoEquiv_apply_inv, conjugateEquiv_apply_app,
    comp_unit_app, comp_counit_app]
  simp only [comp_obj, Functor.comp_map, assoc]

/-- Explicit unit–counit component formula for the forward morphism of
`(CategoryTheory.Adjunction.conjugateCommIsoEquiv ...).symm` at `Y : C₁`. -/
@[reassoc]
theorem conjugateCommIsoEquiv_symm_hom_app
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂)
    (β : G₂ ⋙ R₁ ≅ R₂ ⋙ G₁) (Y : C₁) :
    ((conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂).symm β).hom.app Y =
      L₂.map (F₁.map (adj₁.unit.app Y ≫ R₁.map (adjF₂.unit.app (L₁.obj Y)))) ≫
        L₂.map (F₁.map (β.hom.app (F₂.obj (L₁.obj Y)))) ≫
        L₂.map (adjF₁.counit.app (R₂.obj (F₂.obj (L₁.obj Y)))) ≫
        adj₂.counit.app (F₂.obj (L₁.obj Y)) := by
  rw [conjugateCommIsoEquiv_symm_apply, conjugateIsoEquiv_symm_apply_hom,
    conjugateEquiv_symm_apply_app, comp_unit_app, comp_counit_app]
  simp only [comp_obj, Functor.comp_map]

/-- Explicit unit–counit component formula for the inverse morphism of
`(CategoryTheory.Adjunction.conjugateCommIsoEquiv ...).symm` at `Y : C₁`. -/
@[reassoc]
theorem conjugateCommIsoEquiv_symm_inv_app
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjF₁ : F₁ ⊣ G₁) (adjF₂ : F₂ ⊣ G₂)
    (β : G₂ ⋙ R₁ ≅ R₂ ⋙ G₁) (Y : C₁) :
    ((conjugateCommIsoEquiv adj₁ adj₂ adjF₁ adjF₂).symm β).inv.app Y =
      F₂.map (L₁.map (adjF₁.unit.app Y ≫ G₁.map (adj₂.unit.app (F₁.obj Y)))) ≫
        F₂.map (L₁.map (β.inv.app (L₂.obj (F₁.obj Y)))) ≫
        F₂.map (adj₁.counit.app (G₂.obj (L₂.obj (F₁.obj Y)))) ≫
        adjF₂.counit.app (L₂.obj (F₁.obj Y)) := by
  rw [conjugateCommIsoEquiv_symm_apply, conjugateIsoEquiv_symm_apply_inv,
    conjugateEquiv_symm_apply_app, comp_unit_app, comp_counit_app]
  simp only [comp_obj, Functor.comp_map]

end Adjunction

end ConjugateCommutationMates

/-! ### 2. Equivalence-intertwining conjugate bijection and adjoint transport -/

section EquivalenceIntertwiningAndTransport

/-- Involution equivalence `(X ≅ Y) ≃ (Y ≅ X)` given by `Iso.symm`. -/
@[simps]
def Iso.symmEquiv {C : Type*} [Category* C] (X Y : C) : (X ≅ Y) ≃ (Y ≅ X) where
  toFun := Iso.symm
  invFun := Iso.symm
  left_inv _ := rfl
  right_inv _ := rfl

namespace Adjunction

section IntertwiningBijection

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}

/-- Canonical bijection between natural isomorphisms intertwining left adjoints
`L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂` and natural isomorphisms intertwining right adjoints
`R₁ ⋙ eC.functor ≅ eD.functor ⋙ R₂` across equivalences of categories `eC : C₁ ≌ C₂` and
`eD : D₁ ≌ D₂`. -/
def commEquivalenceIsoEquiv
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (eC : C₁ ≌ C₂) (eD : D₁ ≌ D₂) :
    (L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂) ≃ (R₁ ⋙ eC.functor ≅ eD.functor ⋙ R₂) :=
  (conjugateCommIsoEquiv eC.toAdjunction eD.toAdjunction adj₁ adj₂).trans <|
    (Iso.symmEquiv _ _).trans <|
      (eD.symm.congrLeft.trans eC.congrRight).fullyFaithfulFunctor.isoEquiv.trans <|
        Iso.isoCongr
          ((associator eD.functor (eD.inverse ⋙ R₁) eC.functor).symm ≪≫
            isoWhiskerRight
              ((associator eD.functor eD.inverse R₁).symm ≪≫
                isoWhiskerRight eD.unitIso.symm R₁ ≪≫ leftUnitor R₁)
              eC.functor)
          (associator eD.functor R₂ (eC.inverse ⋙ eC.functor) ≪≫
            isoWhiskerLeft eD.functor
              ((associator R₂ eC.inverse eC.functor).symm ≪≫
                isoWhiskerLeft R₂ eC.counitIso ≪≫ rightUnitor R₂))

/-- Explicit characterization of `CategoryTheory.Adjunction.commEquivalenceIsoEquiv` in terms of
`CategoryTheory.Adjunction.conjugateCommIsoEquiv` and whiskering along `eC` and `eD`. -/
lemma commEquivalenceIsoEquiv_def
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (eC : C₁ ≌ C₂) (eD : D₁ ≌ D₂) :
    commEquivalenceIsoEquiv adj₁ adj₂ eC eD =
      (conjugateCommIsoEquiv eC.toAdjunction eD.toAdjunction adj₁ adj₂).trans
        ((Iso.symmEquiv _ _).trans
          ((eD.symm.congrLeft.trans eC.congrRight).fullyFaithfulFunctor.isoEquiv.trans
            (Iso.isoCongr
              ((associator eD.functor (eD.inverse ⋙ R₁) eC.functor).symm ≪≫
                isoWhiskerRight
                  ((associator eD.functor eD.inverse R₁).symm ≪≫
                    isoWhiskerRight eD.unitIso.symm R₁ ≪≫ leftUnitor R₁)
                  eC.functor)
              (associator eD.functor R₂ (eC.inverse ⋙ eC.functor) ≪≫
                isoWhiskerLeft eD.functor
                  ((associator R₂ eC.inverse eC.functor).symm ≪≫
                    isoWhiskerLeft R₂ eC.counitIso ≪≫ rightUnitor R₂))))) :=
  rfl

/-- Explicit forward evaluation of `CategoryTheory.Adjunction.commEquivalenceIsoEquiv` on
`α : L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂`. -/
lemma commEquivalenceIsoEquiv_apply
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (eC : C₁ ≌ C₂) (eD : D₁ ≌ D₂)
    (α : L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂) :
    commEquivalenceIsoEquiv adj₁ adj₂ eC eD α =
      Iso.isoCongr
        ((associator eD.functor (eD.inverse ⋙ R₁) eC.functor).symm ≪≫
          isoWhiskerRight
            ((associator eD.functor eD.inverse R₁).symm ≪≫
              isoWhiskerRight eD.unitIso.symm R₁ ≪≫ leftUnitor R₁)
            eC.functor)
        (associator eD.functor R₂ (eC.inverse ⋙ eC.functor) ≪≫
          isoWhiskerLeft eD.functor
            ((associator R₂ eC.inverse eC.functor).symm ≪≫
              isoWhiskerLeft R₂ eC.counitIso ≪≫ rightUnitor R₂))
        ((eD.symm.congrLeft.trans eC.congrRight).functor.mapIso
          (conjugateCommIsoEquiv eC.toAdjunction eD.toAdjunction adj₁ adj₂ α).symm) :=
  rfl

/-- Existence of a natural isomorphism `L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂` intertwining the left
adjoints across `(eC, eD)` is equivalent to existence of a natural isomorphism
`R₁ ⋙ eC.functor ≅ eD.functor ⋙ R₂` intertwining the right adjoints. -/
theorem nonempty_commEquivalenceIso_iff
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (eC : C₁ ≌ C₂) (eD : D₁ ≌ D₂) :
    Nonempty (L₁ ⋙ eD.functor ≅ eC.functor ⋙ L₂) ↔
      Nonempty (R₁ ⋙ eC.functor ≅ eD.functor ⋙ R₂) :=
  (commEquivalenceIsoEquiv adj₁ adj₂ eC eD).nonempty_congr

end IntertwiningBijection

section LeftAdjointTransport

variable {C₁ D₁ R : Type*} [Category* C₁] [Category* D₁] [Category* R]
  {ι : C₁ ⥤ R} {π : R ⥤ C₁}

/-- Given an adjunction `adj₀ : ι ⊣ π` (`C₁ ⇄ R`), an equivalence `E : R ≌ D₁`, and a functor
`G : D₁ ⥤ C₁` equipped with a natural isomorphism `hG : E.functor ⋙ G ≅ π`, the composite
`ι ⋙ E.functor` is canonically left adjoint to `G`. -/
def ofRightCompEquivalence
    (adj₀ : ι ⊣ π) (E : R ≌ D₁) (G : D₁ ⥤ C₁) (hG : E.functor ⋙ G ≅ π) :
    ι ⋙ E.functor ⊣ G :=
  (adj₀.comp E.toAdjunction).ofNatIsoRight
    (isoWhiskerLeft E.inverse hG.symm ≪≫
      (associator E.inverse E.functor G).symm ≪≫
      isoWhiskerRight E.counitIso G ≪≫
      leftUnitor G)

/-- Explicit formula for `CategoryTheory.Adjunction.ofRightCompEquivalence` as right natural
isomorphism transport of `adj₀.comp E.toAdjunction`. -/
lemma ofRightCompEquivalence_def
    (adj₀ : ι ⊣ π) (E : R ≌ D₁) (G : D₁ ⥤ C₁) (hG : E.functor ⋙ G ≅ π) :
    ofRightCompEquivalence adj₀ E G hG =
      (adj₀.comp E.toAdjunction).ofNatIsoRight
        (isoWhiskerLeft E.inverse hG.symm ≪≫
          (associator E.inverse E.functor G).symm ≪≫
          isoWhiskerRight E.counitIso G ≪≫
          leftUnitor G) :=
  rfl

/-- Given `adj₀ : ι ⊣ π`, an equivalence `E : R ≌ D₁`, an adjunction `adj : F ⊣ G`, and
`hG : E.functor ⋙ G ≅ π`, uniqueness of left adjoints yields a canonical natural isomorphism
`ι ⋙ E.functor ≅ F`. -/
def leftAdjointCompEquivalenceIso
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} (adj₀ : ι ⊣ π) (E : R ≌ D₁) (adj : F ⊣ G)
    (hG : E.functor ⋙ G ≅ π) :
    ι ⋙ E.functor ≅ F :=
  leftAdjointUniq (ofRightCompEquivalence adj₀ E G hG) adj

/-- Definitional characterization of
`CategoryTheory.Adjunction.leftAdjointCompEquivalenceIso` via `Adjunction.leftAdjointUniq`. -/
lemma leftAdjointCompEquivalenceIso_def
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} (adj₀ : ι ⊣ π) (E : R ≌ D₁) (adj : F ⊣ G)
    (hG : E.functor ⋙ G ≅ π) :
    leftAdjointCompEquivalenceIso adj₀ E adj hG =
      leftAdjointUniq (ofRightCompEquivalence adj₀ E G hG) adj :=
  rfl

end LeftAdjointTransport

section RightAdjointTransport

variable {C₁ D₁ R : Type*} [Category* C₁] [Category* D₁] [Category* R]
  {ι : R ⥤ D₁} {π : D₁ ⥤ R}

/-- Dual right-adjoint transport: given `adj₀ : ι ⊣ π` (`R ⇄ D₁`), an equivalence `E : C₁ ≌ R`,
and a functor `F : C₁ ⥤ D₁` equipped with a natural isomorphism `hF : E.functor ⋙ ι ≅ F`, the
composite `π ⋙ E.inverse` is canonically right adjoint to `F`. -/
def ofLeftCompEquivalence
    (adj₀ : ι ⊣ π) (E : C₁ ≌ R) (F : C₁ ⥤ D₁) (hF : E.functor ⋙ ι ≅ F) :
    F ⊣ π ⋙ E.inverse :=
  (E.toAdjunction.comp adj₀).ofNatIsoLeft hF

/-- Explicit formula for `CategoryTheory.Adjunction.ofLeftCompEquivalence` as left natural
isomorphism transport of `E.toAdjunction.comp adj₀`. -/
lemma ofLeftCompEquivalence_def
    (adj₀ : ι ⊣ π) (E : C₁ ≌ R) (F : C₁ ⥤ D₁) (hF : E.functor ⋙ ι ≅ F) :
    ofLeftCompEquivalence adj₀ E F hF = (E.toAdjunction.comp adj₀).ofNatIsoLeft hF :=
  rfl

/-- Dual right-adjoint uniqueness across an equivalence: given `adj₀ : ι ⊣ π`, `E : C₁ ≌ R`,
`adj : F ⊣ G`, and `hF : E.functor ⋙ ι ≅ F`, uniqueness of right adjoints yields a canonical
natural isomorphism `π ⋙ E.inverse ≅ G`. -/
def rightAdjointCompEquivalenceIso
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} (adj₀ : ι ⊣ π) (E : C₁ ≌ R) (adj : F ⊣ G)
    (hF : E.functor ⋙ ι ≅ F) :
    π ⋙ E.inverse ≅ G :=
  rightAdjointUniq (ofLeftCompEquivalence adj₀ E F hF) adj

/-- Definitional characterization of
`CategoryTheory.Adjunction.rightAdjointCompEquivalenceIso` via `Adjunction.rightAdjointUniq`. -/
lemma rightAdjointCompEquivalenceIso_def
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} (adj₀ : ι ⊣ π) (E : C₁ ≌ R) (adj : F ⊣ G)
    (hF : E.functor ⋙ ι ≅ F) :
    rightAdjointCompEquivalenceIso adj₀ E adj hF =
      rightAdjointUniq (ofLeftCompEquivalence adj₀ E F hF) adj :=
  rfl

end RightAdjointTransport

end Adjunction

end EquivalenceIntertwiningAndTransport

/-! ### 3. Cartesian currying symmetry mate on types -/

section CartesianCurryingMate

universe u

/-- Outer-factor swap natural isomorphism
`tensorLeft B ⋙ tensorLeft A ≅ tensorLeft A ⋙ tensorLeft B` on `Type u`, sending
`(a, (b, z)) : A × (B × Z)` to `(b, (a, z)) : B × (A × Z)`. -/
def prodSwapAssocIso (A B : Type u) :
    tensorLeft B ⋙ tensorLeft A ≅ tensorLeft A ⋙ tensorLeft B :=
  NatIso.ofComponents
    (fun Z ↦ Iso.mk (↾fun p : A × (B × Z) ↦ (p.2.1, (p.1, p.2.2)))
      (↾fun q : B × (A × Z) ↦ (q.2.1, (q.1, q.2.2))))
    (fun _ ↦ by ext ⟨_, _, _⟩; rfl)

/-- Forward component of `CategoryTheory.prodSwapAssocIso` at `Z : Type u`. -/
@[simp, grind =]
lemma prodSwapAssocIso_hom_app (A B Z : Type u) :
    dsimp% (prodSwapAssocIso A B).hom.app Z =
      (↾fun p : A × (B × Z) ↦ (p.2.1, (p.1, p.2.2))) :=
  rfl

/-- Inverse component of `CategoryTheory.prodSwapAssocIso` at `Z : Type u`. -/
@[simp, grind =]
lemma prodSwapAssocIso_inv_app (A B Z : Type u) :
    dsimp% (prodSwapAssocIso A B).inv.app Z =
      (↾fun q : B × (A × Z) ↦ (q.2.1, (q.1, q.2.2))) :=
  rfl

/-- Pointwise evaluation of the forward component of `CategoryTheory.prodSwapAssocIso`. -/
@[grind =]
lemma prodSwapAssocIso_hom_app_apply (A B Z : Type u) (p : A × (B × Z)) :
    (prodSwapAssocIso A B).hom.app Z p = (p.2.1, (p.1, p.2.2)) :=
  rfl

/-- Pointwise evaluation of the inverse component of `CategoryTheory.prodSwapAssocIso`. -/
@[grind =]
lemma prodSwapAssocIso_inv_app_apply (A B Z : Type u) (q : B × (A × Z)) :
    (prodSwapAssocIso A B).inv.app Z q = (q.2.1, (q.1, q.2.2)) :=
  rfl

/-- Transporting `CategoryTheory.prodSwapAssocIso` across
`CategoryTheory.Types.tensorProductAdjunction` via
`CategoryTheory.Adjunction.conjugateCommIsoEquiv` evaluates on every curried map
`h : A ⟶ (B ⟶ Z)` by swapping the two arguments `a : A` and `b : B`. -/
@[simp, grind =]
theorem Types.conjugateCommIsoEquiv_prodSwapAssocIso_hom_app
    (A B Z : Type u) (h : (coyoneda.obj (op B) ⋙ coyoneda.obj (op A)).obj Z) (a : A) (b : B) :
    dsimp% ((((Adjunction.conjugateCommIsoEquiv
          (Types.tensorProductAdjunction A) (Types.tensorProductAdjunction A)
          (Types.tensorProductAdjunction B) (Types.tensorProductAdjunction B)
          (prodSwapAssocIso A B)).hom.app Z).hom h).hom b).hom a =
      (h.hom a).hom b :=
  rfl

/-- On `ℕ`, the conjugate mate of `CategoryTheory.prodSwapAssocIso ℕ ℕ` across
`CategoryTheory.Types.tensorProductAdjunction ℕ` is distinct from the identity natural isomorphism
on `coyoneda.obj (op ℕ) ⋙ coyoneda.obj (op ℕ)`. -/
theorem Types.conjugateCommIsoEquiv_prodSwapAssocIso_nat_ne_refl :
    Adjunction.conjugateCommIsoEquiv
        (Types.tensorProductAdjunction ℕ) (Types.tensorProductAdjunction ℕ)
        (Types.tensorProductAdjunction ℕ) (Types.tensorProductAdjunction ℕ)
        (prodSwapAssocIso ℕ ℕ) ≠
      Iso.refl (coyoneda.obj (op ℕ) ⋙ coyoneda.obj (op ℕ)) := by
  intro heq
  let h : (coyoneda.obj (op ℕ) ⋙ coyoneda.obj (op ℕ)).obj ℕ :=
    ↾fun a : ℕ ↦ ↾fun b : ℕ ↦ 2 * a + b
  have heval := congrArg
    (fun α : coyoneda.obj (op ℕ) ⋙ coyoneda.obj (op ℕ) ≅
        coyoneda.obj (op ℕ) ⋙ coyoneda.obj (op ℕ) ↦
      ((((α.hom.app ℕ).hom h).hom 0).hom 1)) heq
  have hval : (2 : ℕ) = 1 := heval
  omega

end CartesianCurryingMate

end CategoryTheory
