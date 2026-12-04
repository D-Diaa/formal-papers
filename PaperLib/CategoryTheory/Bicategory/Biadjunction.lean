module

public import PaperLib.CategoryTheory.HigherDimensional.InternalEquivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Biadjunctions Between Pseudofunctors

This module formalizes biadjunctions `L ⊣ᵖ R` between pseudofunctors `L : B ⥤ᵖ C` and
`R : C ⥤ᵖ B` of bicategories via unit and counit strong transformations satisfying the triangle
identities up to invertible modifications, together with the induced equivalence of hom-categories
`(L.obj b ⟶ c) ≌ (b ⟶ R.obj c)`, lifting of ordinary categorical adjunctions on locally discrete
bicategories, and concrete `[Nontrivial]` witnesses:

1. **Biadjunctions (`CategoryTheory.Pseudofunctor.Biadjunction`)**:
   unit `unit : Pseudofunctor.id B ⟶ L.comp R`, counit `counit : R.comp L ⟶ Pseudofunctor.id C`,
   and invertible triangle modifications `leftTriangle` and `rightTriangle` in `B ⥤ᵖ C` and
   `C ⥤ᵖ B`, together with componentwise 2-isomorphisms `leftTriangleApp` and
   `rightTriangleApp`.
2. **Hom-category equivalence (`Biadjunction.homEquivFunctor`, `Biadjunction.homEquivInverse`,
   `Biadjunction.homEquivalence`)**:
   the canonical adjoint equivalence `(L.obj b ⟶ c) ≌ (b ⟶ R.obj c)` induced by `unit` and
   `counit`, together with naturality and transpose identities.
3. **Locally discrete adjunction lift and witnesses (`Adjunction.toBiadjunction`,
   `LocallyDiscrete.idBiadjunction`)**:
   lifting any categorical adjunction `L ⊣ R` to `Biadjunction L.toPseudofunctor R.toPseudofunctor`,
   and a concrete witness on `LocallyDiscrete (Fin 2)`.

## Main declarations

* `CategoryTheory.Pseudofunctor.compIdInv`, `CategoryTheory.Pseudofunctor.compAssocInv`:
  canonical inverse strong transformations to the right unitor and associator of pseudofunctor
  composition.
* `CategoryTheory.Pseudofunctor.Biadjunction`: biadjunction data and triangle isomorphisms between
  pseudofunctors `L : B ⥤ᵖ C` and `R : C ⥤ᵖ B`.
* `CategoryTheory.Pseudofunctor.Biadjunction.leftTriangleApp`,
  `CategoryTheory.Pseudofunctor.Biadjunction.rightTriangleApp`: componentwise triangle
  2-isomorphisms `L.map (η.app b) ≫ ε.app (L.obj b) ≅ 𝟙 (L.obj b)` and
  `η.app (R.obj c) ≫ R.map (ε.app c) ≅ 𝟙 (R.obj c)`.
* `CategoryTheory.Pseudofunctor.Biadjunction.homEquivFunctor`,
  `CategoryTheory.Pseudofunctor.Biadjunction.homEquivInverse`,
  `CategoryTheory.Pseudofunctor.Biadjunction.homEquivalence`: induced equivalence of
  hom-categories `(L.obj b ⟶ c) ≌ (b ⟶ R.obj c)`.
* `CategoryTheory.Adjunction.toBiadjunction`,
  `CategoryTheory.LocallyDiscrete.idBiadjunction`: lifting ordinary adjunctions to biadjunctions
  on locally discrete bicategories and a concrete `[Nontrivial]` witness.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Pseudofunctor

section CoherenceInv

/-- Canonical inverse strong transformation `R ⟶ R.comp (Pseudofunctor.id B)` to the right
unitor of pseudofunctor composition. -/
def compIdInv {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (R : C ⥤ᵖ B) : R ⟶ R.comp (Pseudofunctor.id B) where
  app X := 𝟙 (R.obj X)
  naturality f := ρ_ (R.map f) ≪≫ (λ_ (R.map f)).symm
  naturality_naturality {a b f g} θ := by
    change R.map₂ θ ▷ 𝟙 (R.obj b) ≫ (ρ_ (R.map g) ≪≫ (λ_ (R.map g)).symm).hom =
      (ρ_ (R.map f) ≪≫ (λ_ (R.map f)).symm).hom ≫ 𝟙 (R.obj a) ◁ R.map₂ θ
    simp
  naturality_id a := by
    change (ρ_ (R.map (𝟙 a)) ≪≫ (λ_ (R.map (𝟙 a))).symm).hom ≫
        𝟙 (R.obj a) ◁ ((R.mapId a).hom ≫ 𝟙 (𝟙 (R.obj a))) =
      (R.mapId a).hom ▷ 𝟙 (R.obj a) ≫
        (λ_ (𝟙 (R.obj a))).hom ≫ (ρ_ (𝟙 (R.obj a))).inv
    simp
  naturality_comp {a b c} f g := by
    change (ρ_ (R.map (f ≫ g)) ≪≫ (λ_ (R.map (f ≫ g))).symm).hom ≫
        𝟙 (R.obj a) ◁ ((R.mapComp f g).hom ≫ 𝟙 (R.map f ≫ R.map g)) =
      (R.mapComp f g).hom ▷ 𝟙 (R.obj c) ≫
        (α_ (R.map f) (R.map g) (𝟙 (R.obj c))).hom ≫
        R.map f ◁ (ρ_ (R.map g) ≪≫ (λ_ (R.map g)).symm).hom ≫
        (α_ (R.map f) (𝟙 (R.obj b)) (R.map g)).inv ≫
        (ρ_ (R.map f) ≪≫ (λ_ (R.map f)).symm).hom ▷ R.map g ≫
        (α_ (𝟙 (R.obj a)) (R.map f) (R.map g)).hom
    simp

/-- Canonical inverse strong transformation `F.comp (G.comp H) ⟶ (F.comp G).comp H` to the
associator of pseudofunctor composition. -/
def compAssocInv {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {D : Type u₃} [Bicategory.{w₃, v₃} D] {E : Type u₄} [Bicategory.{w₄, v₄} E]
    (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    F.comp (G.comp H) ⟶ (F.comp G).comp H where
  app X := 𝟙 (H.obj (G.obj (F.obj X)))
  naturality f :=
    ρ_ (H.map (G.map (F.map f))) ≪≫ (λ_ (H.map (G.map (F.map f)))).symm
  naturality_naturality {a b f g} θ := by
    change H.map₂ (G.map₂ (F.map₂ θ)) ▷ 𝟙 _ ≫
        (ρ_ (H.map (G.map (F.map g))) ≪≫ (λ_ (H.map (G.map (F.map g)))).symm).hom =
      (ρ_ (H.map (G.map (F.map f))) ≪≫ (λ_ (H.map (G.map (F.map f)))).symm).hom ≫
        𝟙 _ ◁ H.map₂ (G.map₂ (F.map₂ θ))
    simp
  naturality_id a := by
    change (ρ_ (H.map (G.map (F.map (𝟙 a)))) ≪≫
          (λ_ (H.map (G.map (F.map (𝟙 a))))).symm).hom ≫
        𝟙 _ ◁ (H.map₂ (G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom) ≫
          (H.mapId (G.obj (F.obj a))).hom) =
      (H.map₂ (G.map₂ (F.mapId a).hom) ≫
        (H.map₂ (G.mapId (F.obj a)).hom ≫ (H.mapId (G.obj (F.obj a))).hom)) ▷ 𝟙 _ ≫
        (λ_ (𝟙 _)).hom ≫ (ρ_ (𝟙 _)).inv
    simp
  naturality_comp {a b c} f g := by
    change (ρ_ (H.map (G.map (F.map (f ≫ g)))) ≪≫
          (λ_ (H.map (G.map (F.map (f ≫ g))))).symm).hom ≫
        𝟙 _ ◁ (H.map₂ (G.map₂ (F.mapComp f g).hom ≫ (G.mapComp (F.map f) (F.map g)).hom) ≫
          (H.mapComp (G.map (F.map f)) (G.map (F.map g))).hom) =
      (H.map₂ (G.map₂ (F.mapComp f g).hom) ≫
        (H.map₂ (G.mapComp (F.map f) (F.map g)).hom ≫
          (H.mapComp (G.map (F.map f)) (G.map (F.map g))).hom)) ▷ 𝟙 _ ≫
        (α_ (H.map (G.map (F.map f))) (H.map (G.map (F.map g))) (𝟙 _)).hom ≫
        H.map (G.map (F.map f)) ◁
          (ρ_ (H.map (G.map (F.map g))) ≪≫ (λ_ (H.map (G.map (F.map g)))).symm).hom ≫
        (α_ (H.map (G.map (F.map f))) (𝟙 _) (H.map (G.map (F.map g)))).inv ≫
        (ρ_ (H.map (G.map (F.map f))) ≪≫ (λ_ (H.map (G.map (F.map f)))).symm).hom ▷
          H.map (G.map (F.map g)) ≫
        (α_ (𝟙 _) (H.map (G.map (F.map f))) (H.map (G.map (F.map g)))).hom
    simp

end CoherenceInv

section BiadjunctionDef

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A biadjunction `L ⊣ᵖ R` between pseudofunctors `L : B ⥤ᵖ C` and `R : C ⥤ᵖ B` consists of
unit and counit strong transformations `unit : Pseudofunctor.id B ⟶ L.comp R` and
`counit : R.comp L ⟶ Pseudofunctor.id C` satisfying the two triangle identities up to invertible
modifications. -/
structure Biadjunction (L : B ⥤ᵖ C) (R : C ⥤ᵖ B) where
  /-- The unit strong transformation `1_B ⟶ R ∘ L`. -/
  unit : Pseudofunctor.id B ⟶ L.comp R
  /-- The counit strong transformation `L ∘ R ⟶ 1_C`. -/
  counit : R.comp L ⟶ Pseudofunctor.id C
  /-- Left triangle invertible modification `(ε L) ∘ (L η) ≅ 1_L`. -/
  leftTriangle :
    whiskerRight unit L ≫ compAssocHom L R L ≫ L.whiskerLeft counit ≫ compIdHom L ≅ idCompHom L
  /-- Right triangle invertible modification `(R ε) ∘ (η R) ≅ 1_R`. -/
  rightTriangle :
    compIdInv R ≫ R.whiskerLeft unit ≫ compAssocInv R L R ≫
      whiskerRight counit R ≫ idCompHom R ≅ 𝟙 R

namespace Biadjunction

variable {L : B ⥤ᵖ C} {R : C ⥤ᵖ B} (adj : Biadjunction L R)

/-- Component `b ⟶ R.obj (L.obj b)` of the unit strong transformation at `b : B`. -/
abbrev unitApp (b : B) : b ⟶ R.obj (L.obj b) := adj.unit.app b

/-- Component `L.obj (R.obj c) ⟶ c` of the counit strong transformation at `c : C`. -/
abbrev counitApp (c : C) : L.obj (R.obj c) ⟶ c := adj.counit.app c

/-- Naturality 2-isomorphism `f ≫ η_{b₂} ≅ η_{b₁} ≫ R(L(f))` of the unit at `f : b₁ ⟶ b₂`. -/
abbrev unitNat {b₁ b₂ : B} (f : b₁ ⟶ b₂) :
    f ≫ adj.unitApp b₂ ≅ adj.unitApp b₁ ≫ R.map (L.map f) :=
  adj.unit.naturality f

/-- Naturality 2-isomorphism `L(R(g)) ≫ ε_{c₂} ≅ ε_{c₁} ≫ g` of the counit at `g : c₁ ⟶ c₂`. -/
abbrev counitNat {c₁ c₂ : C} (g : c₁ ⟶ c₂) :
    L.map (R.map g) ≫ adj.counitApp c₂ ≅ adj.counitApp c₁ ≫ g :=
  adj.counit.naturality g

/-- Componentwise left triangle 2-isomorphism
`L.map (η.app b) ≫ ε.app (L.obj b) ≅ 𝟙 (L.obj b)`. -/
def leftTriangleApp (b : B) :
    L.map (adj.unitApp b) ≫ adj.counitApp (L.obj b) ≅ 𝟙 (L.obj b) :=
  let hhom : L.map (adj.unitApp b) ≫ 𝟙 (L.obj (R.obj (L.obj b))) ≫
      adj.counitApp (L.obj b) ≫ 𝟙 (L.obj b) ⟶ 𝟙 (L.obj b) :=
    (StrongTrans.isoApp adj.leftTriangle b).hom
  let hinv : 𝟙 (L.obj b) ⟶ L.map (adj.unitApp b) ≫ 𝟙 (L.obj (R.obj (L.obj b))) ≫
      adj.counitApp (L.obj b) ≫ 𝟙 (L.obj b) :=
    (StrongTrans.isoApp adj.leftTriangle b).inv
  have hhi : hhom ≫ hinv =
      𝟙 (L.map (adj.unitApp b) ≫ 𝟙 (L.obj (R.obj (L.obj b))) ≫
        adj.counitApp (L.obj b) ≫ 𝟙 (L.obj b)) :=
    (StrongTrans.isoApp adj.leftTriangle b).hom_inv_id
  have hih : hinv ≫ hhom = 𝟙 (𝟙 (L.obj b)) :=
    (StrongTrans.isoApp adj.leftTriangle b).inv_hom_id
  { hom :=
      (L.map (adj.unitApp b) ◁
        ((λ_ (adj.counitApp (L.obj b))).inv ≫
          (𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).inv))) ≫ hhom
    inv :=
      hinv ≫
        (L.map (adj.unitApp b) ◁
          ((𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).hom) ≫
            (λ_ (adj.counitApp (L.obj b))).hom))
    hom_inv_id := by
      calc
        _ = (L.map (adj.unitApp b) ◁
              ((λ_ (adj.counitApp (L.obj b))).inv ≫
                (𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).inv))) ≫
            (hhom ≫ hinv) ≫
            (L.map (adj.unitApp b) ◁
              ((𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).hom) ≫
                (λ_ (adj.counitApp (L.obj b))).hom)) := by simp only [Category.assoc]
        _ = (L.map (adj.unitApp b) ◁
              ((λ_ (adj.counitApp (L.obj b))).inv ≫
                (𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).inv))) ≫
            𝟙 (L.map (adj.unitApp b) ≫ 𝟙 (L.obj (R.obj (L.obj b))) ≫
              adj.counitApp (L.obj b) ≫ 𝟙 (L.obj b)) ≫
            (L.map (adj.unitApp b) ◁
              ((𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).hom) ≫
                (λ_ (adj.counitApp (L.obj b))).hom)) := by rw [hhi]
        _ = 𝟙 _ := by bicategory
    inv_hom_id := by
      calc
        _ = hinv ≫
              ((L.map (adj.unitApp b) ◁
                ((𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).hom) ≫
                  (λ_ (adj.counitApp (L.obj b))).hom)) ≫
                (L.map (adj.unitApp b) ◁
                  ((λ_ (adj.counitApp (L.obj b))).inv ≫
                    (𝟙 (L.obj (R.obj (L.obj b))) ◁ (ρ_ (adj.counitApp (L.obj b))).inv)))) ≫
              hhom := by simp only [Category.assoc]
        _ = hinv ≫
              𝟙 (L.map (adj.unitApp b) ≫ 𝟙 (L.obj (R.obj (L.obj b))) ≫
                adj.counitApp (L.obj b) ≫ 𝟙 (L.obj b)) ≫ hhom := by
              congr 1; congr 1; bicategory
        _ = hinv ≫ hhom := by rw [Category.id_comp]
        _ = 𝟙 _ := hih }

/-- Componentwise right triangle 2-isomorphism
`η.app (R.obj c) ≫ R.map (ε.app c) ≅ 𝟙 (R.obj c)`. -/
def rightTriangleApp (c : C) :
    adj.unitApp (R.obj c) ≫ R.map (adj.counitApp c) ≅ 𝟙 (R.obj c) :=
  let hhom : 𝟙 (R.obj c) ≫ adj.unitApp (R.obj c) ≫
      𝟙 (R.obj (L.obj (R.obj c))) ≫ R.map (adj.counitApp c) ≫ 𝟙 (R.obj c) ⟶ 𝟙 (R.obj c) :=
    (StrongTrans.isoApp adj.rightTriangle c).hom
  let hinv : 𝟙 (R.obj c) ⟶ 𝟙 (R.obj c) ≫ adj.unitApp (R.obj c) ≫
      𝟙 (R.obj (L.obj (R.obj c))) ≫ R.map (adj.counitApp c) ≫ 𝟙 (R.obj c) :=
    (StrongTrans.isoApp adj.rightTriangle c).inv
  have hhi : hhom ≫ hinv =
      𝟙 (𝟙 (R.obj c) ≫ adj.unitApp (R.obj c) ≫
        𝟙 (R.obj (L.obj (R.obj c))) ≫ R.map (adj.counitApp c) ≫ 𝟙 (R.obj c)) :=
    (StrongTrans.isoApp adj.rightTriangle c).hom_inv_id
  have hih : hinv ≫ hhom = 𝟙 (𝟙 (R.obj c)) :=
    (StrongTrans.isoApp adj.rightTriangle c).inv_hom_id
  { hom :=
      (λ_ (adj.unitApp (R.obj c))).inv ▷ R.map (adj.counitApp c) ≫
        (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).hom ≫
        (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
          ((λ_ (R.map (adj.counitApp c))).inv ≫
            (𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).inv)))) ≫ hhom
    inv :=
      hinv ≫
        (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
          ((𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).hom) ≫
            (λ_ (R.map (adj.counitApp c))).hom))) ≫
        (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).inv ≫
        (λ_ (adj.unitApp (R.obj c))).hom ▷ R.map (adj.counitApp c)
    hom_inv_id := by
      calc
        _ = (λ_ (adj.unitApp (R.obj c))).inv ▷ R.map (adj.counitApp c) ≫
              (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).hom ≫
              (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
                ((λ_ (R.map (adj.counitApp c))).inv ≫
                  (𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).inv)))) ≫
              (hhom ≫ hinv) ≫
              (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
                ((𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).hom) ≫
                  (λ_ (R.map (adj.counitApp c))).hom))) ≫
              (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).inv ≫
              (λ_ (adj.unitApp (R.obj c))).hom ▷ R.map (adj.counitApp c) := by
            simp only [Category.assoc]
        _ = (λ_ (adj.unitApp (R.obj c))).inv ▷ R.map (adj.counitApp c) ≫
              (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).hom ≫
              (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
                ((λ_ (R.map (adj.counitApp c))).inv ≫
                  (𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).inv)))) ≫
              𝟙 (𝟙 (R.obj c) ≫ adj.unitApp (R.obj c) ≫
                𝟙 (R.obj (L.obj (R.obj c))) ≫ R.map (adj.counitApp c) ≫ 𝟙 (R.obj c)) ≫
              (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
                ((𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).hom) ≫
                  (λ_ (R.map (adj.counitApp c))).hom))) ≫
              (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).inv ≫
              (λ_ (adj.unitApp (R.obj c))).hom ▷ R.map (adj.counitApp c) := by rw [hhi]
        _ = 𝟙 _ := by bicategory
    inv_hom_id := by
      calc
        _ = hinv ≫
              ((𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
                ((𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).hom) ≫
                  (λ_ (R.map (adj.counitApp c))).hom))) ≫
                ((α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).inv ≫
                  ((λ_ (adj.unitApp (R.obj c))).hom ▷ R.map (adj.counitApp c) ≫
                    (λ_ (adj.unitApp (R.obj c))).inv ▷ R.map (adj.counitApp c)) ≫
                  (α_ (𝟙 (R.obj c)) (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).hom) ≫
                (𝟙 (R.obj c) ◁ (adj.unitApp (R.obj c) ◁
                  ((λ_ (R.map (adj.counitApp c))).inv ≫
                    (𝟙 (R.obj (L.obj (R.obj c))) ◁ (ρ_ (R.map (adj.counitApp c))).inv))))) ≫
              hhom := by simp only [Category.assoc]
        _ = hinv ≫
              𝟙 (𝟙 (R.obj c) ≫ adj.unitApp (R.obj c) ≫
                𝟙 (R.obj (L.obj (R.obj c))) ≫ R.map (adj.counitApp c) ≫ 𝟙 (R.obj c)) ≫
              hhom := by
              congr 1; congr 1; bicategory
        _ = hinv ≫ hhom := by rw [Category.id_comp]
        _ = 𝟙 _ := hih }

/-- Forward transpose functor `(L.obj b ⟶ c) ⥤ (b ⟶ R.obj c)` sending `f` to `η_b ≫ R(f)`. -/
def homEquivFunctor (b : B) (c : C) : (L.obj b ⟶ c) ⥤ (b ⟶ R.obj c) where
  obj f := adj.unitApp b ≫ R.map f
  map α := adj.unitApp b ◁ R.map₂ α
  map_id f := by
    have hid : R.map₂ (𝟙 f) = 𝟙 (R.map f) := (R.mapFunctor (L.obj b) c).map_id f
    rw [hid, whiskerLeft_id]
  map_comp α β := by
    have hcomp : R.map₂ (α ≫ β) = R.map₂ α ≫ R.map₂ β :=
      (R.mapFunctor (L.obj b) c).map_comp α β
    rw [hcomp, whiskerLeft_comp]

/-- Action of `Biadjunction.homEquivFunctor` on 1-morphisms. -/
@[simp]
theorem homEquivFunctor_obj (b : B) (c : C) (f : L.obj b ⟶ c) :
    (adj.homEquivFunctor b c).obj f = adj.unit.app b ≫ R.map f := rfl

/-- Action of `Biadjunction.homEquivFunctor` on 2-morphisms. -/
@[simp]
theorem homEquivFunctor_map (b : B) (c : C) {f g : L.obj b ⟶ c} (α : f ⟶ g) :
    (adj.homEquivFunctor b c).map α = adj.unit.app b ◁ R.map₂ α := rfl

/-- Backward transpose functor `(b ⟶ R.obj c) ⥤ (L.obj b ⟶ c)` sending `g` to `L(g) ≫ ε_c`. -/
def homEquivInverse (b : B) (c : C) : (b ⟶ R.obj c) ⥤ (L.obj b ⟶ c) where
  obj g := L.map g ≫ adj.counitApp c
  map β := L.map₂ β ▷ adj.counitApp c
  map_id g := by
    have hid : L.map₂ (𝟙 g) = 𝟙 (L.map g) := (L.mapFunctor b (R.obj c)).map_id g
    rw [hid, id_whiskerRight]
  map_comp β γ := by
    have hcomp : L.map₂ (β ≫ γ) = L.map₂ β ≫ L.map₂ γ :=
      (L.mapFunctor b (R.obj c)).map_comp β γ
    rw [hcomp, comp_whiskerRight]

/-- Action of `Biadjunction.homEquivInverse` on 1-morphisms. -/
@[simp]
theorem homEquivInverse_obj (b : B) (c : C) (g : b ⟶ R.obj c) :
    (adj.homEquivInverse b c).obj g = L.map g ≫ adj.counit.app c := rfl

/-- Action of `Biadjunction.homEquivInverse` on 2-morphisms. -/
@[simp]
theorem homEquivInverse_map (b : B) (c : C) {g h : b ⟶ R.obj c} (β : g ⟶ h) :
    (adj.homEquivInverse b c).map β = L.map₂ β ▷ adj.counit.app c := rfl

private lemma counit_naturality_inv_aux {b : B} {c : C} {f g : L.obj b ⟶ c} (α : f ⟶ g) :
    adj.counitApp (L.obj b) ◁ α ≫ (adj.counitNat g).inv =
      (adj.counitNat f).inv ≫ L.map₂ (R.map₂ α) ▷ adj.counitApp c := by
  have hnat : L.map₂ (R.map₂ α) ▷ adj.counitApp c ≫ (adj.counitNat g).hom =
      (adj.counitNat f).hom ≫ adj.counitApp (L.obj b) ◁ α :=
    adj.counit.naturality_naturality α
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact hnat.symm

private lemma mapComp_counit_inv_aux {b : B} {c : C} {f g : L.obj b ⟶ c} (α : f ⟶ g) :
    L.map (adj.unitApp b) ◁ L.map₂ (R.map₂ α) ≫
      (L.mapComp (adj.unitApp b) (R.map g)).inv =
      (L.mapComp (adj.unitApp b) (R.map f)).inv ≫
        L.map₂ (adj.unitApp b ◁ R.map₂ α) := by
  have hcomp := L.toOplax.mapComp_naturality_right (adj.unitApp b) (R.map₂ α)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact hcomp.symm

/-- Unit natural isomorphism `𝟭 (L.obj b ⟶ c) ≅ homEquivFunctor b c ⋙ homEquivInverse b c`. -/
def homEquivUnitIso (b : B) (c : C) :
    𝟭 (L.obj b ⟶ c) ≅ adj.homEquivFunctor b c ⋙ adj.homEquivInverse b c :=
  NatIso.ofComponents
    (fun f ↦
      (λ_ f).symm ≪≫
        whiskerRightIso (adj.leftTriangleApp b).symm f ≪≫
        α_ (L.map (adj.unitApp b)) (adj.counitApp (L.obj b)) f ≪≫
        whiskerLeftIso (L.map (adj.unitApp b)) (adj.counitNat f).symm ≪≫
        (α_ (L.map (adj.unitApp b)) (L.map (R.map f)) (adj.counitApp c)).symm ≪≫
        whiskerRightIso (L.mapComp (adj.unitApp b) (R.map f)).symm (adj.counitApp c))
    (fun {f g} α ↦ by
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        homEquivFunctor, homEquivInverse]
      simp only [Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
      calc
        _ = (λ_ f).inv ≫ (adj.leftTriangleApp b).inv ▷ f ≫
              (α_ _ _ _).hom ≫
              L.map (adj.unitApp b) ◁ (adj.counitApp (L.obj b) ◁ α ≫
                (adj.counitNat g).inv) ≫
              (α_ _ _ _).inv ≫
              (L.mapComp (adj.unitApp b) (R.map g)).inv ▷ adj.counitApp c := by
            rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
              associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
        _ = (λ_ f).inv ≫ (adj.leftTriangleApp b).inv ▷ f ≫
              (α_ _ _ _).hom ≫
              L.map (adj.unitApp b) ◁ ((adj.counitNat f).inv ≫
                L.map₂ (R.map₂ α) ▷ adj.counitApp c) ≫
              (α_ _ _ _).inv ≫
              (L.mapComp (adj.unitApp b) (R.map g)).inv ▷ adj.counitApp c := by
            rw [counit_naturality_inv_aux]
        _ = (λ_ f).inv ≫ (adj.leftTriangleApp b).inv ▷ f ≫
              (α_ _ _ _).hom ≫ L.map (adj.unitApp b) ◁ (adj.counitNat f).inv ≫
              (α_ _ _ _).inv ≫
              (L.map (adj.unitApp b) ◁ L.map₂ (R.map₂ α) ≫
                (L.mapComp (adj.unitApp b) (R.map g)).inv) ▷ adj.counitApp c := by
            simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight,
              associator_inv_naturality_middle_assoc]
        _ = (λ_ f).inv ≫ (adj.leftTriangleApp b).inv ▷ f ≫
              (α_ _ _ _).hom ≫ L.map (adj.unitApp b) ◁ (adj.counitNat f).inv ≫
              (α_ _ _ _).inv ≫
              ((L.mapComp (adj.unitApp b) (R.map f)).inv ≫
                L.map₂ (adj.unitApp b ◁ R.map₂ α)) ▷ adj.counitApp c := by
            rw [mapComp_counit_inv_aux]
        _ = _ := by
            simp only [Category.assoc, comp_whiskerRight])

private lemma mapComp_unit_aux {b : B} {c : C} {g h : b ⟶ R.obj c} (β : g ⟶ h) :
    adj.unitApp b ◁ R.map₂ (L.map₂ β ▷ adj.counitApp c) ≫
      adj.unitApp b ◁ (R.mapComp (L.map h) (adj.counitApp c)).hom ≫
      (α_ (adj.unitApp b) (R.map (L.map h)) (R.map (adj.counitApp c))).inv ≫
      (adj.unitNat h).inv ▷ R.map (adj.counitApp c) =
    adj.unitApp b ◁ (R.mapComp (L.map g) (adj.counitApp c)).hom ≫
      (α_ (adj.unitApp b) (R.map (L.map g)) (R.map (adj.counitApp c))).inv ≫
      ((adj.unitNat g).inv ≫ β ▷ adj.unitApp (R.obj c)) ▷
        R.map (adj.counitApp c) := by
  have hcomp :
      R.map₂ (L.map₂ β ▷ adj.counitApp c) ≫ (R.mapComp (L.map h) (adj.counitApp c)).hom =
        (R.mapComp (L.map g) (adj.counitApp c)).hom ≫
          R.map₂ (L.map₂ β) ▷ R.map (adj.counitApp c) :=
    R.toOplax.mapComp_naturality_left (L.map₂ β) (adj.counitApp c)
  have hnat : β ▷ adj.unitApp (R.obj c) ≫ (adj.unitNat h).hom =
      (adj.unitNat g).hom ≫ adj.unitApp b ◁ R.map₂ (L.map₂ β) :=
    adj.unit.naturality_naturality β
  have hnat_inv : adj.unitApp b ◁ R.map₂ (L.map₂ β) ≫ (adj.unitNat h).inv =
      (adj.unitNat g).inv ≫ β ▷ adj.unitApp (R.obj c) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hnat.symm
  calc
    _ = (adj.unitApp b ◁ R.map₂ (L.map₂ β ▷ adj.counitApp c) ≫
          adj.unitApp b ◁ (R.mapComp (L.map h) (adj.counitApp c)).hom) ≫
        (α_ (adj.unitApp b) (R.map (L.map h)) (R.map (adj.counitApp c))).inv ≫
        (adj.unitNat h).inv ▷ R.map (adj.counitApp c) := by
        simp only [Category.assoc]
    _ = adj.unitApp b ◁ ((R.mapComp (L.map g) (adj.counitApp c)).hom ≫
          R.map₂ (L.map₂ β) ▷ R.map (adj.counitApp c)) ≫
        (α_ (adj.unitApp b) (R.map (L.map h)) (R.map (adj.counitApp c))).inv ≫
        (adj.unitNat h).inv ▷ R.map (adj.counitApp c) := by
        rw [← whiskerLeft_comp, hcomp]
    _ = adj.unitApp b ◁ (R.mapComp (L.map g) (adj.counitApp c)).hom ≫
        (α_ (adj.unitApp b) (R.map (L.map g)) (R.map (adj.counitApp c))).inv ≫
        (adj.unitApp b ◁ R.map₂ (L.map₂ β) ≫
          (adj.unitNat h).inv) ▷ R.map (adj.counitApp c) := by
        simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
          comp_whiskerRight]
    _ = adj.unitApp b ◁ (R.mapComp (L.map g) (adj.counitApp c)).hom ≫
        (α_ (adj.unitApp b) (R.map (L.map g)) (R.map (adj.counitApp c))).inv ≫
        ((adj.unitNat g).inv ≫ β ▷ adj.unitApp (R.obj c)) ▷
          R.map (adj.counitApp c) := by
        rw [hnat_inv]

/-- Counit natural isomorphism `homEquivInverse b c ⋙ homEquivFunctor b c ≅ 𝟭 (b ⟶ R.obj c)`. -/
def homEquivCounitIso (b : B) (c : C) :
    adj.homEquivInverse b c ⋙ adj.homEquivFunctor b c ≅ 𝟭 (b ⟶ R.obj c) :=
  NatIso.ofComponents
    (fun g ↦
      whiskerLeftIso (adj.unitApp b) (R.mapComp (L.map g) (adj.counitApp c)) ≪≫
        (α_ (adj.unitApp b) (R.map (L.map g)) (R.map (adj.counitApp c))).symm ≪≫
        whiskerRightIso (adj.unitNat g).symm (R.map (adj.counitApp c)) ≪≫
        α_ g (adj.unitApp (R.obj c)) (R.map (adj.counitApp c)) ≪≫
        whiskerLeftIso g (adj.rightTriangleApp c) ≪≫
        ρ_ g)
    (fun {g h} β ↦ by
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
        homEquivInverse, homEquivFunctor]
      simp only [Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
      calc
        _ = (adj.unitApp b ◁ R.map₂ (L.map₂ β ▷ adj.counitApp c) ≫
              adj.unitApp b ◁ (R.mapComp (L.map h) (adj.counitApp c)).hom ≫
              (α_ (adj.unitApp b) (R.map (L.map h)) (R.map (adj.counitApp c))).inv ≫
              (adj.unitNat h).inv ▷ R.map (adj.counitApp c)) ≫
            (α_ h (adj.unitApp (R.obj c)) (R.map (adj.counitApp c))).hom ≫
            h ◁ (adj.rightTriangleApp c).hom ≫ (ρ_ h).hom := by
            simp only [Category.assoc]
        _ = _ := by
            rw [mapComp_unit_aux]
            simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
            rw [← whisker_exchange_assoc, rightUnitor_naturality])

/-- Every biadjunction `L ⊣ᵖ R` induces an adjoint equivalence of hom-categories
`(L.obj b ⟶ c) ≌ (b ⟶ R.obj c)` for all `b : B` and `c : C`. -/
def homEquivalence (b : B) (c : C) : (L.obj b ⟶ c) ≌ (b ⟶ R.obj c) :=
  Equivalence.mk (adj.homEquivFunctor b c) (adj.homEquivInverse b c)
    (adj.homEquivUnitIso b c) (adj.homEquivCounitIso b c)

/-- The forward functor of `Biadjunction.homEquivalence` is `Biadjunction.homEquivFunctor`. -/
@[simp]
theorem homEquivalence_functor (b : B) (c : C) :
    (adj.homEquivalence b c).functor = adj.homEquivFunctor b c := rfl

/-- The inverse functor of `Biadjunction.homEquivalence` is `Biadjunction.homEquivInverse`. -/
@[simp]
theorem homEquivalence_inverse (b : B) (c : C) :
    (adj.homEquivalence b c).inverse = adj.homEquivInverse b c := rfl

end Biadjunction

end BiadjunctionDef

end Pseudofunctor

section LocallyDiscreteWitness

/-- Lift an ordinary categorical adjunction `L ⊣ R` between categories `C` and `D` to a
biadjunction `L.toPseudofunctor ⊣ᵖ R.toPseudofunctor` between locally discrete bicategories. -/
noncomputable def Adjunction.toBiadjunction {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    Pseudofunctor.Biadjunction L.toPseudofunctor R.toPseudofunctor where
  unit :=
    { app := fun X ↦ ⟨adj.unit.app X.as⟩
      naturality := fun {X Y} f ↦ eqToIso (by
        apply Discrete.ext
        change f.as ≫ adj.unit.app Y.as = adj.unit.app X.as ≫ R.map (L.map f.as)
        exact adj.unit.naturality f.as) }
  counit :=
    { app := fun Y ↦ ⟨adj.counit.app Y.as⟩
      naturality := fun {X Y} f ↦ eqToIso (by
        apply Discrete.ext
        change L.map (R.map f.as) ≫ adj.counit.app Y.as = adj.counit.app X.as ≫ f.as
        exact adj.counit.naturality f.as) }
  leftTriangle :=
    Pseudofunctor.StrongTrans.isoMk (fun X ↦ eqToIso (by
      apply Discrete.ext
      change L.map (adj.unit.app X.as) ≫ 𝟙 _ ≫ adj.counit.app (L.obj X.as) ≫ 𝟙 _ =
        𝟙 (L.obj X.as)
      simp))
  rightTriangle :=
    Pseudofunctor.StrongTrans.isoMk (fun Y ↦ eqToIso (by
      apply Discrete.ext
      change 𝟙 (R.obj Y.as) ≫ adj.unit.app (R.obj Y.as) ≫
          𝟙 (R.obj (L.obj (R.obj Y.as))) ≫ R.map (adj.counit.app Y.as) ≫ 𝟙 (R.obj Y.as) =
        𝟙 (R.obj Y.as)
      simp))

/-- Concrete `[Nontrivial]` witness: the identity biadjunction on
`LocallyDiscrete (Discrete (Fin 2))`. -/
noncomputable def LocallyDiscrete.idBiadjunction :
    Pseudofunctor.Biadjunction
      (𝟭 (Discrete (Fin 2))).toPseudofunctor (𝟭 (Discrete (Fin 2))).toPseudofunctor :=
  Adjunction.id.toBiadjunction

end LocallyDiscreteWitness

end CategoryTheory
