module

public import PaperLib.CategoryTheory.Bicategory.ColaxAdjunction
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp

import PaperLib.CategoryTheory.Bicategory.Homotopy
import PaperLib.CategoryTheory.HigherDimensional.InternalEquivalence
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.Functor.Oplax
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Oplax
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Modification.Oplax
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.FinCases
import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Whiskering Coherence and Transport for Colax Adjunctions

This module establishes whiskering, evaluation, postcomposition, precomposition, and identity
coherence connecting colax natural transformations (`Oplax.OplaxTrans`), colax adjunctions
(`CategoryTheory.Pseudofunctor.ColaxAdjunction`), functor bicategories (`PseudofunctorColaxCat`),
pointwise evaluation (`TauCeti.CategoryTheory.Pseudofunctor.eval`), and precomposition
(`CategoryTheory.Pseudofunctor.precomp`).

## Main declarations

* `CategoryTheory.FunctorBicatColaxInterop.precompOplaxTrans_id_unitCoh`,
  `CategoryTheory.FunctorBicatColaxInterop.postcompOplaxTransIdIso`,
  `CategoryTheory.FunctorBicatColaxInterop.postcompOplaxTransCompIso`,
  `CategoryTheory.FunctorBicatColaxInterop.precompOplaxTrans_postcompOplaxTrans_assoc`,
  `CategoryTheory.FunctorBicatColaxInterop.postcompOplaxTrans_eval_whisker_simp`:
  unit, composition, middle-four associativity, and pointwise evaluation coherence for
  `precompOplaxTrans` and `postcompOplaxTrans`.
* `CategoryTheory.FunctorBicatColaxInterop.postcompColaxPseudofunctor`,
  `CategoryTheory.FunctorBicatColaxInterop.colaxAdjunctionPostcompUnit`,
  `CategoryTheory.FunctorBicatColaxInterop.colaxAdjunctionPostcompCounit`,
  `CategoryTheory.FunctorBicatColaxInterop.colaxAdjunctionPostcomp`,
  `CategoryTheory.FunctorBicatColaxInterop.colaxAdjunction_pointwiseAdjunction_atObj`:
  postcomposition transport of colax adjunctions `F ⊣_c U` to
  `postcompColaxPseudofunctor I F ⊣_c postcompColaxPseudofunctor I U` and objectwise agreement of
  the induced hom-category adjunctions.
* `CategoryTheory.FunctorBicatColaxInterop.precompColaxPseudofunctor`,
  `CategoryTheory.FunctorBicatColaxInterop.colaxAdjunction_precomp_transport`,
  `CategoryTheory.FunctorBicatColaxInterop.postcompOplaxTrans_precomp_eval_app`,
  `CategoryTheory.FunctorBicatColaxInterop.postcompOplaxTrans_precomp_eval_naturality`,
  `CategoryTheory.FunctorBicatColaxInterop.identityColaxAdjunction`,
  `CategoryTheory.FunctorBicatColaxInterop.identityColaxAdjunction_bicat_witness`:
  precomposition on `PseudofunctorColaxCat`, precomposition transport of postcomposed colax
  adjunctions, intertwining of `postcompOplaxTrans` with `precomp` and `eval`, the identity colax
  adjunction, and a concrete non-vacuity witness on nontrivial bicategories.
-/

public section

namespace CategoryTheory.FunctorBicatColaxInterop

open CategoryTheory Bicategory CategoryTheory.Pseudofunctor
open TauCeti.CategoryTheory.Pseudofunctor

universe w₀ w₁ w₂ w₃ w₄ v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

/-! ### 1. Whiskering Coherence for Colax Natural Transformations and Evaluation -/

section WhiskeringCoherence

open scoped CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B₀ : Type u₀} [Bicategory.{w₀, v₀} B₀]
  {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]
  {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Naturality `2`-cell formula for `precompOplaxTrans K α`. -/
@[simp]
theorem precompOplaxTrans_naturality (K : B ⥤ᵒᵖᴸ C) {F G : C ⥤ᵒᵖᴸ D}
    (α : Oplax.OplaxTrans F G) {X Y : B} (f : X ⟶ Y) :
    (precompOplaxTrans K α).naturality f = α.naturality (K.map f) := rfl

/-- Componentwise unit coherence for precomposition of colax natural transformations along the
identity pseudofunctor `(Pseudofunctor.id C).toOplax`. -/
theorem precompOplaxTrans_id_unitCoh {F G : C ⥤ᵒᵖᴸ D} (α : Oplax.OplaxTrans F G) (X : C) :
    (precompOplaxTrans (Pseudofunctor.id C).toOplax α).app X = α.app X := rfl

/-- Naturality `2`-cell unit coherence for `precompOplaxTrans (Pseudofunctor.id C).toOplax α`. -/
theorem precompOplaxTrans_id_naturality {F G : C ⥤ᵒᵖᴸ D} (α : Oplax.OplaxTrans F G)
    {X Y : C} (f : X ⟶ Y) :
    (precompOplaxTrans (Pseudofunctor.id C).toOplax α).naturality f = α.naturality f := rfl

/-- Componentwise associativity for precomposition of colax natural transformations along a
composite oplax functor `K₁.comp K₂`. -/
theorem precompOplaxTrans_comp_app (K₁ : B₀ ⥤ᵒᵖᴸ B) (K₂ : B ⥤ᵒᵖᴸ C) {F G : C ⥤ᵒᵖᴸ D}
    (α : Oplax.OplaxTrans F G) (X : B₀) :
    (precompOplaxTrans (K₁.comp K₂) α).app X =
      (precompOplaxTrans K₁ (precompOplaxTrans K₂ α)).app X := rfl

/-- Naturality `2`-cell associativity for `precompOplaxTrans (K₁.comp K₂) α`. -/
theorem precompOplaxTrans_comp_naturality (K₁ : B₀ ⥤ᵒᵖᴸ B) (K₂ : B ⥤ᵒᵖᴸ C) {F G : C ⥤ᵒᵖᴸ D}
    (α : Oplax.OplaxTrans F G) {X Y : B₀} (f : X ⟶ Y) :
    (precompOplaxTrans (K₁.comp K₂) α).naturality f =
      (precompOplaxTrans K₁ (precompOplaxTrans K₂ α)).naturality f := rfl

/-- Naturality `2`-cell formula for `postcompOplaxTrans H α`. -/
@[simp]
theorem postcompOplaxTrans_naturality {F G : B ⥤ᵒᵖᴸ C} (H : C ⥤ᵖ D)
    (α : Oplax.OplaxTrans F G) {X Y : B} (f : X ⟶ Y) :
    (postcompOplaxTrans H α).naturality f =
      (H.mapComp (F.map f) (α.app Y)).inv ≫ H.map₂ (α.naturality f) ≫
        (H.mapComp (α.app X) (G.map f)).hom := rfl

/-- Componentwise unit coherence for `postcompOplaxTrans (Pseudofunctor.id C) α`. -/
theorem postcompOplaxTrans_id_app {F G : B ⥤ᵒᵖᴸ C} (α : Oplax.OplaxTrans F G) (X : B) :
    (postcompOplaxTrans (Pseudofunctor.id C) α).app X = α.app X := rfl

/-- Naturality `2`-cell unit coherence for `postcompOplaxTrans (Pseudofunctor.id C) α`. -/
theorem postcompOplaxTrans_id_naturality {F G : B ⥤ᵒᵖᴸ C} (α : Oplax.OplaxTrans F G)
    {X Y : B} (f : X ⟶ Y) :
    (postcompOplaxTrans (Pseudofunctor.id C) α).naturality f = α.naturality f := by
  change 𝟙 _ ≫ α.naturality f ≫ 𝟙 _ = α.naturality f; simp

private lemma unitorCoh_id {K : Type u₀} [Bicategory.{w₀, v₀} K] {X : K} {u : X ⟶ X}
    (η : u ⟶ 𝟙 X) :
    ((ρ_ u).hom ≫ (λ_ u).inv) ≫ 𝟙 X ◁ η = η ▷ 𝟙 X ≫ (λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv := by
  have h1 := rightUnitor_trans_leftUnitor_symm_naturality η
  simp only [Iso.trans_hom, Iso.symm_hom] at h1
  have h2 : (ρ_ (𝟙 X)).hom ≫ (λ_ (𝟙 X)).inv = (λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv := by
    simp [unitors_equal]
  rw [← h2]; exact h1.symm

private lemma unitorCoh_comp {K : Type u₀} [Bicategory.{w₀, v₀} K] {X Y Z : K} {u : X ⟶ Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (η : u ⟶ f ≫ g) :
    ((ρ_ u).hom ≫ (λ_ u).inv) ≫ 𝟙 X ◁ η =
      η ▷ 𝟙 Z ≫ (α_ f g (𝟙 Z)).hom ≫ f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫
        (α_ f (𝟙 Y) g).inv ≫ ((ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ (𝟙 X) f g).hom := by
  have h1 := rightUnitor_trans_leftUnitor_symm_naturality η
  have h2 := rightUnitor_trans_leftUnitor_symm_naturality_comp f g (𝟙 (f ≫ g)) (𝟙 (f ≫ g)) rfl rfl
  simp only [whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp,
    Iso.trans_hom, Iso.symm_hom] at h1 h2
  rw [← h1, h2]

/-- Canonical colax natural transformation comparing `F.comp (Pseudofunctor.id C).toOplax` with
`F`. -/
@[expose] def compIdOplaxHom (F : B ⥤ᵒᵖᴸ C) :
    F.comp (Pseudofunctor.id C).toOplax ⟶ F where
  app X := 𝟙 (F.obj X)
  naturality f := (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv
  naturality_naturality θ := rightUnitor_trans_leftUnitor_symm_naturality (F.map₂ θ)
  naturality_id X := by
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ F.mapId X =
      (F.mapId X ≫ 𝟙 _) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [Category.comp_id]; exact unitorCoh_id (F.mapId X)
  naturality_comp f g := by
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ F.mapComp f g = (F.mapComp f g ≫ 𝟙 _) ▷ 𝟙 _ ≫ _
    rw [Category.comp_id]; exact unitorCoh_comp (F.mapComp f g)

@[simp] theorem compIdOplaxHom_app (F : B ⥤ᵒᵖᴸ C) (X : B) :
    (compIdOplaxHom F).app X = 𝟙 (F.obj X) := rfl

@[simp] theorem compIdOplaxHom_naturality (F : B ⥤ᵒᵖᴸ C) {X Y : B} (f : X ⟶ Y) :
    (compIdOplaxHom F).naturality f = (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv := rfl

/-- Invertible modification witnessing unit coherence of `postcompOplaxTrans (Pseudofunctor.id C)`
against `compIdOplaxHom`. -/
@[expose] def postcompOplaxTransIdIso {F G : B ⥤ᵒᵖᴸ C} (α : F ⟶ G) :
    (postcompOplaxTrans (Pseudofunctor.id C) α :
        F.comp (Pseudofunctor.id C).toOplax ⟶ G.comp (Pseudofunctor.id C).toOplax) ≫
        compIdOplaxHom G ≅ compIdOplaxHom F ≫ α :=
  Oplax.OplaxTrans.isoMk
    (fun X ↦ show ((postcompOplaxTrans (Pseudofunctor.id C) α :
          F.comp (Pseudofunctor.id C).toOplax ⟶ G.comp (Pseudofunctor.id C).toOplax) ≫
          compIdOplaxHom G).app X ≅ (compIdOplaxHom F ≫ α).app X from
        ρ_ (α.app X) ≪≫ (λ_ (α.app X)).symm)
    (fun {X Y} f ↦ by
      simp only [Oplax.OplaxTrans.categoryStruct_comp_naturality,
        postcompOplaxTrans_id_naturality, postcompOplaxTrans_id_app]
      exact rightUnitor_trans_leftUnitor_symm_naturality_whisker
        (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f))

@[simp] theorem postcompOplaxTransIdIso_hom_as_app {F G : B ⥤ᵒᵖᴸ C} (α : F ⟶ G) (X : B) :
    (postcompOplaxTransIdIso α).hom.as.app X = (ρ_ (α.app X)).hom ≫ (λ_ (α.app X)).inv := rfl

@[simp] theorem postcompOplaxTransIdIso_inv_as_app {F G : B ⥤ᵒᵖᴸ C} (α : F ⟶ G) (X : B) :
    (postcompOplaxTransIdIso α).inv.as.app X = (λ_ (α.app X)).hom ≫ (ρ_ (α.app X)).inv := rfl

/-- Componentwise composition agreement for `postcompOplaxTrans (H₁.comp H₂) α`. -/
theorem postcompOplaxTrans_comp_app {F G : B ⥤ᵒᵖᴸ C} (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E)
    (α : Oplax.OplaxTrans F G) (X : B) :
    (postcompOplaxTrans (H₁.comp H₂) α).app X =
      (postcompOplaxTrans H₂ (postcompOplaxTrans H₁ α)).app X := rfl

/-- Naturality `2`-cell composition agreement for `postcompOplaxTrans (H₁.comp H₂) α`. -/
theorem postcompOplaxTrans_comp_naturality {F G : B ⥤ᵒᵖᴸ C} (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E)
    (α : Oplax.OplaxTrans F G) {X Y : B} (f : X ⟶ Y) :
    (postcompOplaxTrans (H₁.comp H₂) α).naturality f =
      (postcompOplaxTrans H₂ (postcompOplaxTrans H₁ α)).naturality f := by
  change ((H₂.mapComp _ _).inv ≫ H₂.map₂ (H₁.mapComp _ _).inv) ≫ H₂.map₂ (H₁.map₂ _) ≫
      (H₂.map₂ (H₁.mapComp _ _).hom ≫ (H₂.mapComp _ _).hom) =
    (H₂.mapComp _ _).inv ≫ H₂.map₂ ((H₁.mapComp _ _).inv ≫ H₁.map₂ _ ≫ (H₁.mapComp _ _).hom) ≫
      (H₂.mapComp _ _).hom
  simp only [H₂.map₂_comp, Category.assoc]

/-- Canonical colax natural transformation comparing `F.comp (H₁.comp H₂).toOplax` with
`(F.comp H₁.toOplax).comp H₂.toOplax`. -/
@[expose] def compAssocOplaxHom (F : B ⥤ᵒᵖᴸ C) (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E) :
    F.comp (H₁.comp H₂).toOplax ⟶ (F.comp H₁.toOplax).comp H₂.toOplax where
  app X := 𝟙 (H₂.obj (H₁.obj (F.obj X)))
  naturality f := (ρ_ (H₂.map (H₁.map (F.map f)))).hom ≫ (λ_ (H₂.map (H₁.map (F.map f)))).inv
  naturality_naturality θ :=
    rightUnitor_trans_leftUnitor_symm_naturality (H₂.map₂ (H₁.map₂ (F.map₂ θ)))
  naturality_id X := by
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁
        (H₂.map₂ (H₁.map₂ (F.mapId X) ≫ (H₁.mapId (F.obj X)).hom) ≫
          (H₂.mapId (H₁.obj (F.obj X))).hom) =
      (H₂.map₂ (H₁.map₂ (F.mapId X)) ≫ H₂.map₂ (H₁.mapId (F.obj X)).hom ≫
          (H₂.mapId (H₁.obj (F.obj X))).hom) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [H₂.map₂_comp, Category.assoc (H₂.map₂ (H₁.map₂ (F.mapId X)))]
    exact unitorCoh_id _
  naturality_comp f g := by
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁
        (H₂.map₂ (H₁.map₂ (F.mapComp f g) ≫ (H₁.mapComp (F.map f) (F.map g)).hom) ≫
          (H₂.mapComp (H₁.map (F.map f)) (H₁.map (F.map g))).hom) =
      (H₂.map₂ (H₁.map₂ (F.mapComp f g)) ≫ H₂.map₂ (H₁.mapComp (F.map f) (F.map g)).hom ≫
          (H₂.mapComp (H₁.map (F.map f)) (H₁.map (F.map g))).hom) ▷ 𝟙 _ ≫ _
    rw [H₂.map₂_comp, Category.assoc (H₂.map₂ (H₁.map₂ (F.mapComp f g)))]
    exact unitorCoh_comp _

@[simp] theorem compAssocOplaxHom_app (F : B ⥤ᵒᵖᴸ C) (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E) (X : B) :
    (compAssocOplaxHom F H₁ H₂).app X = 𝟙 (H₂.obj (H₁.obj (F.obj X))) := rfl

@[simp] theorem compAssocOplaxHom_naturality (F : B ⥤ᵒᵖᴸ C) (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E)
    {X Y : B} (f : X ⟶ Y) :
    (compAssocOplaxHom F H₁ H₂).naturality f =
      (ρ_ (H₂.map (H₁.map (F.map f)))).hom ≫ (λ_ (H₂.map (H₁.map (F.map f)))).inv := rfl

/-- Invertible modification witnessing composition coherence of `postcompOplaxTrans` along
`H₁.comp H₂`. -/
@[expose] def postcompOplaxTransCompIso {F G : B ⥤ᵒᵖᴸ C} (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E)
    (α : F ⟶ G) :
    (postcompOplaxTrans (H₁.comp H₂) α :
        F.comp (H₁.comp H₂).toOplax ⟶ G.comp (H₁.comp H₂).toOplax) ≫
        compAssocOplaxHom G H₁ H₂ ≅
      compAssocOplaxHom F H₁ H₂ ≫
        (postcompOplaxTrans H₂ (postcompOplaxTrans H₁ α) :
          (F.comp H₁.toOplax).comp H₂.toOplax ⟶ (G.comp H₁.toOplax).comp H₂.toOplax) :=
  Oplax.OplaxTrans.isoMk
    (fun X ↦ show ((postcompOplaxTrans (H₁.comp H₂) α :
          F.comp (H₁.comp H₂).toOplax ⟶ G.comp (H₁.comp H₂).toOplax) ≫
          compAssocOplaxHom G H₁ H₂).app X ≅
        (compAssocOplaxHom F H₁ H₂ ≫
          (postcompOplaxTrans H₂ (postcompOplaxTrans H₁ α) :
            (F.comp H₁.toOplax).comp H₂.toOplax ⟶ (G.comp H₁.toOplax).comp H₂.toOplax)).app X
        from ρ_ (H₂.map (H₁.map (α.app X))) ≪≫ (λ_ (H₂.map (H₁.map (α.app X)))).symm)
    (fun {X Y} f ↦ by
      simp only [Oplax.OplaxTrans.categoryStruct_comp_naturality,
        postcompOplaxTrans_comp_naturality, postcompOplaxTrans_comp_app]
      exact rightUnitor_trans_leftUnitor_symm_naturality_whisker
        (H₂.map (H₁.map (F.map f))) (H₂.map (H₁.map (G.map f)))
        (H₂.map (H₁.map (α.app X))) (H₂.map (H₁.map (α.app Y)))
        ((postcompOplaxTrans H₂ (postcompOplaxTrans H₁ α)).naturality f))

@[simp]
theorem postcompOplaxTransCompIso_hom_as_app {F G : B ⥤ᵒᵖᴸ C} (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E)
    (α : F ⟶ G) (X : B) :
    (postcompOplaxTransCompIso H₁ H₂ α).hom.as.app X =
      (ρ_ (H₂.map (H₁.map (α.app X)))).hom ≫ (λ_ (H₂.map (H₁.map (α.app X)))).inv := rfl

@[simp]
theorem postcompOplaxTransCompIso_inv_as_app {F G : B ⥤ᵒᵖᴸ C} (H₁ : C ⥤ᵖ D) (H₂ : D ⥤ᵖ E)
    (α : F ⟶ G) (X : B) :
    (postcompOplaxTransCompIso H₁ H₂ α).inv.as.app X =
      (λ_ (H₂.map (H₁.map (α.app X)))).hom ≫ (ρ_ (H₂.map (H₁.map (α.app X)))).inv := rfl

/-- Middle-four associativity between `precompOplaxTrans` and `postcompOplaxTrans` on object
components. -/
theorem precompOplaxTrans_postcompOplaxTrans_assoc (K : B₀ ⥤ᵒᵖᴸ B)
    {F G : B ⥤ᵒᵖᴸ C} (H : C ⥤ᵖ D) (α : Oplax.OplaxTrans F G) (X : B₀) :
    (precompOplaxTrans K (postcompOplaxTrans H α)).app X =
      (postcompOplaxTrans H (precompOplaxTrans K α)).app X := rfl

/-- Middle-four associativity between `precompOplaxTrans` and `postcompOplaxTrans` on naturality
`2`-cells. -/
theorem precompOplaxTrans_postcompOplaxTrans_naturality (K : B₀ ⥤ᵒᵖᴸ B)
    {F G : B ⥤ᵒᵖᴸ C} (H : C ⥤ᵖ D) (α : Oplax.OplaxTrans F G) {X Y : B₀} (f : X ⟶ Y) :
    (precompOplaxTrans K (postcompOplaxTrans H α)).naturality f =
      (postcompOplaxTrans H (precompOplaxTrans K α)).naturality f := rfl

/-- Evaluating a postcomposed colax transformation along `eval C x` extracts objectwise components.
-/
theorem postcompOplaxTrans_eval_app {I : Type u₀} [Bicategory.{w₀, v₀} I]
    (x : B) {F G : I ⥤ᵒᵖᴸ (B ⥤ᵖ C)} (α : Oplax.OplaxTrans F G) (i : I) :
    (postcompOplaxTrans (eval C x) α).app i = (α.app i).app x := rfl

/-- Simplifying naturality `2`-cells of `postcompOplaxTrans (eval C x) α` directly to evaluation at
`x` of the modification component `(α.naturality f).as.app x`. -/
theorem postcompOplaxTrans_eval_whisker_simp {I : Type u₀} [Bicategory.{w₀, v₀} I]
    (x : B) {F G : I ⥤ᵒᵖᴸ (B ⥤ᵖ C)} (α : Oplax.OplaxTrans F G) {i j : I} (f : i ⟶ j) :
    (postcompOplaxTrans (eval C x) α).naturality f = (α.naturality f).as.app x := by
  rw [postcompOplaxTrans_naturality, eval_mapComp, eval_map₂]
  exact (Category.id_comp _).trans (Category.comp_id _)

end WhiskeringCoherence

/-! ### 2. Postcomposition Pseudofunctor and Pointwise Hom-Category Adjunctions -/

section PostcompColax

open scoped CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Postcomposing with a pseudofunctor `H : C ⥤ᵖ D` yields a pseudofunctor
`PseudofunctorColaxCat I C ⥤ᵖ PseudofunctorColaxCat I D` on the bicategories of pseudofunctors and
colax natural transformations. -/
@[expose] def postcompColaxPseudofunctor (I : Type u₀) [Bicategory.{w₀, v₀} I] (H : C ⥤ᵖ D) :
    PseudofunctorColaxCat I C ⥤ᵖ PseudofunctorColaxCat I D where
  obj F := ⟨F.as.comp H⟩
  map α := postcompOplaxTrans H α
  map₂ {F G α β} m :=
    { as :=
        { app := fun i ↦ H.map₂ (m.as.app i)
          naturality := fun {i j} f ↦ by
            have hR : H.map (F.as.map f) ◁ H.map₂ (m.as.app j) ≫
                (H.mapComp (F.as.map f) (β.app j)).inv =
                (H.mapComp (F.as.map f) (α.app j)).inv ≫ H.map₂ (F.as.map f ◁ m.as.app j) := by
              rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
              exact (H.toOplax.mapComp_naturality_right (F.as.map f) (m.as.app j)).symm
            have hL : (H.mapComp (α.app i) (G.as.map f)).hom ≫
                H.map₂ (m.as.app i) ▷ H.map (G.as.map f) =
                H.map₂ (m.as.app i ▷ G.as.map f) ≫ (H.mapComp (β.app i) (G.as.map f)).hom :=
              (H.toOplax.mapComp_naturality_left (m.as.app i) (G.as.map f)).symm
            have hnat : F.as.map f ◁ m.as.app j ≫ β.naturality f =
                α.naturality f ≫ m.as.app i ▷ G.as.map f := m.as.naturality f
            change H.map (F.as.map f) ◁ H.map₂ (m.as.app j) ≫
                ((H.mapComp (F.as.map f) (β.app j)).inv ≫ H.map₂ (β.naturality f) ≫
                  (H.mapComp (β.app i) (G.as.map f)).hom) =
              ((H.mapComp (F.as.map f) (α.app j)).inv ≫ H.map₂ (α.naturality f) ≫
                  (H.mapComp (α.app i) (G.as.map f)).hom) ≫
                H.map₂ (m.as.app i) ▷ H.map (G.as.map f)
            rw [← Category.assoc, hR, Category.assoc, ← H.map₂_comp_assoc, hnat,
              H.map₂_comp_assoc, ← hL]
            simp only [Category.assoc] } }
  map₂_id α := Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_id (α.app i)
  map₂_comp m n := Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_comp (m.as.app i) (n.as.app i)
  mapId F := Oplax.OplaxTrans.isoMk (fun i ↦ H.mapId (F.as.obj i)) (fun {i j} f ↦ by
    change H.map (F.as.map f) ◁ (H.mapId (F.as.obj j)).hom ≫
        ((ρ_ (H.map (F.as.map f))).hom ≫ (λ_ (H.map (F.as.map f))).inv) =
      ((H.mapComp (F.as.map f) (𝟙 _)).inv ≫
          H.map₂ ((ρ_ (F.as.map f)).hom ≫ (λ_ (F.as.map f)).inv) ≫
          (H.mapComp (𝟙 _) (F.as.map f)).hom) ≫
        (H.mapId (F.as.obj i)).hom ▷ H.map (F.as.map f)
    simp [PrelaxFunctor.map₂_comp, H.map₂_right_unitor, map₂_leftUnitor_inv])
  mapComp {F G K} α β := Oplax.OplaxTrans.isoMk (fun i ↦ H.mapComp (α.app i) (β.app i))
    (fun {i j} f ↦ by
      change H.map (F.as.map f) ◁ (H.mapComp (α.app j) (β.app j)).hom ≫
          ((α_ _ _ _).inv ≫
            ((H.mapComp (F.as.map f) (α.app j)).inv ≫ H.map₂ (α.naturality f) ≫
              (H.mapComp (α.app i) (G.as.map f)).hom) ▷ H.map (β.app j) ≫
            (α_ _ _ _).hom ≫
            H.map (α.app i) ◁ ((H.mapComp (G.as.map f) (β.app j)).inv ≫
              H.map₂ (β.naturality f) ≫ (H.mapComp (β.app i) (K.as.map f)).hom) ≫
            (α_ _ _ _).inv) =
        ((H.mapComp (F.as.map f) (α.app j ≫ β.app j)).inv ≫
            H.map₂ ((α_ (F.as.map f) (α.app j) (β.app j)).inv ≫
              α.naturality f ▷ β.app j ≫ (α_ (α.app i) (G.as.map f) (β.app j)).hom ≫
              α.app i ◁ β.naturality f ≫ (α_ (α.app i) (β.app i) (K.as.map f)).inv) ≫
            (H.mapComp (α.app i ≫ β.app i) (K.as.map f)).hom) ≫
          (H.mapComp (α.app i) (β.app i)).hom ▷ H.map (K.as.map f)
      have h1 : (H.mapComp (F.as.map f) (α.app j ≫ β.app j)).inv ≫
            H.map₂ (α_ (F.as.map f) (α.app j) (β.app j)).inv =
          H.map (F.as.map f) ◁ (H.mapComp (α.app j) (β.app j)).hom ≫
            (α_ (H.map (F.as.map f)) (H.map (α.app j)) (H.map (β.app j))).inv ≫
            (H.mapComp (F.as.map f) (α.app j)).inv ▷ H.map (β.app j) ≫
            (H.mapComp (F.as.map f ≫ α.app j) (β.app j)).inv := by
        rw [map₂_associator_inv, Iso.inv_hom_id_assoc]
      have h2 : (H.mapComp (F.as.map f ≫ α.app j) (β.app j)).inv ≫
            H.map₂ (α.naturality f ▷ β.app j) =
          H.map₂ (α.naturality f) ▷ H.map (β.app j) ≫
            (H.mapComp (α.app i ≫ G.as.map f) (β.app j)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact H.toOplax.mapComp_naturality_left (α.naturality f) (β.app j)
      have h3 : (H.mapComp (α.app i ≫ G.as.map f) (β.app j)).inv ≫
            H.map₂ (α_ (α.app i) (G.as.map f) (β.app j)).hom =
          (H.mapComp (α.app i) (G.as.map f)).hom ▷ H.map (β.app j) ≫
            (α_ (H.map (α.app i)) (H.map (G.as.map f)) (H.map (β.app j))).hom ≫
            H.map (α.app i) ◁ (H.mapComp (G.as.map f) (β.app j)).inv ≫
            (H.mapComp (α.app i) (G.as.map f ≫ β.app j)).inv := by
        rw [H.map₂_associator, Iso.inv_hom_id_assoc]
      have h4 : (H.mapComp (α.app i) (G.as.map f ≫ β.app j)).inv ≫
            H.map₂ (α.app i ◁ β.naturality f) =
          H.map (α.app i) ◁ H.map₂ (β.naturality f) ≫
            (H.mapComp (α.app i) (β.app i ≫ K.as.map f)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact H.toOplax.mapComp_naturality_right (α.app i) (β.naturality f)
      have h5 : (H.mapComp (α.app i) (β.app i ≫ K.as.map f)).inv ≫
            H.map₂ (α_ (α.app i) (β.app i) (K.as.map f)).inv ≫
            (H.mapComp (α.app i ≫ β.app i) (K.as.map f)).hom ≫
            (H.mapComp (α.app i) (β.app i)).hom ▷ H.map (K.as.map f) =
          H.map (α.app i) ◁ (H.mapComp (β.app i) (K.as.map f)).hom ≫
            (α_ (H.map (α.app i)) (H.map (β.app i)) (H.map (K.as.map f))).inv := by
        rw [map₂_associator_inv]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight,
          Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
      symm; simp only [PrelaxFunctor.map₂_comp, Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
      simp only [comp_whiskerRight, Category.assoc]
      rw [reassoc_of% h4, h5]; simp only [whiskerLeft_comp, Category.assoc])
  map₂_whisker_left α _ _ m :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_whisker_left (α.app i) (m.as.app i)
  map₂_whisker_right m γ :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_whisker_right (m.as.app i) (γ.app i)
  map₂_associator α β γ :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_associator (α.app i) (β.app i) (γ.app i)
  map₂_left_unitor α :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_left_unitor (α.app i)
  map₂_right_unitor α :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ H.map₂_right_unitor (α.app i)

section PostcompSimp
variable (I : Type u₀) [Bicategory.{w₀, v₀} I] (H : C ⥤ᵖ D)

@[simp] theorem postcompColaxPseudofunctor_obj (F : PseudofunctorColaxCat I C) :
    (postcompColaxPseudofunctor I H).obj F = ⟨F.as.comp H⟩ := rfl

@[simp] theorem postcompColaxPseudofunctor_map {F G : PseudofunctorColaxCat I C} (α : F ⟶ G) :
    (postcompColaxPseudofunctor I H).map α = postcompOplaxTrans H α := rfl

@[simp] theorem postcompColaxPseudofunctor_map₂_as_app {F G : PseudofunctorColaxCat I C}
    {α β : F ⟶ G} (m : α ⟶ β) (i : I) :
    ((postcompColaxPseudofunctor I H).map₂ m).as.app i = H.map₂ (m.as.app i) := rfl

@[simp] theorem postcompColaxPseudofunctor_mapId_hom_as_app (F : PseudofunctorColaxCat I C)
    (i : I) :
    ((postcompColaxPseudofunctor I H).mapId F).hom.as.app i = (H.mapId (F.as.obj i)).hom := rfl

@[simp] theorem postcompColaxPseudofunctor_mapComp_hom_as_app {F G K : PseudofunctorColaxCat I C}
    (α : F ⟶ G) (β : G ⟶ K) (i : I) :
    ((postcompColaxPseudofunctor I H).mapComp α β).hom.as.app i =
      (H.mapComp (α.app i) (β.app i)).hom := rfl

end PostcompSimp

/-- Whiskering a colax transformation `η : G.toOplax ⟶ H.toOplax` along a pseudofunctor
`X : I ⥤ᵖ C` respects the composite identity comparison `X.mapId i`. -/
theorem oplaxTrans_whisker_mapId {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {C : Type u₁} [Bicategory.{w₁, v₁} C] {C' : Type u₂} [Bicategory.{w₂, v₂} C']
    {G H : C ⥤ᵖ C'} (η : Oplax.OplaxTrans G.toOplax H.toOplax) (X : I ⥤ᵖ C) (i : I) :
    η.naturality (X.map (𝟙 i)) ≫
        η.app (X.obj i) ◁ (H.map₂ (X.mapId i).hom ≫ (H.mapId (X.obj i)).hom) =
      (G.map₂ (X.mapId i).hom ≫ (G.mapId (X.obj i)).hom) ▷ η.app (X.obj i) ≫
        (λ_ (η.app (X.obj i))).hom ≫ (ρ_ (η.app (X.obj i))).inv := by
  rw [whiskerLeft_comp, ← Category.assoc]
  have hnat : G.map₂ (X.mapId i).hom ▷ η.app (X.obj i) ≫ η.naturality (𝟙 (X.obj i)) =
      η.naturality (X.map (𝟙 i)) ≫ η.app (X.obj i) ◁ H.map₂ (X.mapId i).hom :=
    η.naturality_naturality (X.mapId i).hom
  rw [← hnat, Category.assoc]
  have hid := η.naturality_id (X.obj i)
  rw [G.toOplax_mapId, H.toOplax_mapId] at hid
  rw [hid, ← Category.assoc, ← comp_whiskerRight]

/-- Whiskering a colax transformation `η : G.toOplax ⟶ H.toOplax` along a pseudofunctor
`X : I ⥤ᵖ C` respects the composite composition comparison `X.mapComp f g`. -/
theorem oplaxTrans_whisker_mapComp {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {C : Type u₁} [Bicategory.{w₁, v₁} C] {C' : Type u₂} [Bicategory.{w₂, v₂} C']
    {G H : C ⥤ᵖ C'} (η : Oplax.OplaxTrans G.toOplax H.toOplax)
    (X : I ⥤ᵖ C) {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    η.naturality (X.map (f ≫ g)) ≫
        η.app (X.obj i) ◁
          (H.map₂ (X.mapComp f g).hom ≫ (H.mapComp (X.map f) (X.map g)).hom) =
      (G.map₂ (X.mapComp f g).hom ≫ (G.mapComp (X.map f) (X.map g)).hom) ▷ η.app (X.obj k) ≫
        (α_ (G.toOplax.map (X.map f)) (G.toOplax.map (X.map g)) (η.app (X.obj k))).hom ≫
        G.toOplax.map (X.map f) ◁ η.naturality (X.map g) ≫
        (α_ (G.toOplax.map (X.map f)) (η.app (X.obj j)) (H.toOplax.map (X.map g))).inv ≫
        η.naturality (X.map f) ▷ H.toOplax.map (X.map g) ≫
        (α_ (η.app (X.obj i)) (H.toOplax.map (X.map f)) (H.toOplax.map (X.map g))).hom := by
  rw [whiskerLeft_comp, ← Category.assoc]
  have hnat : G.map₂ (X.mapComp f g).hom ▷ η.app (X.obj k) ≫ η.naturality (X.map f ≫ X.map g) =
      η.naturality (X.map (f ≫ g)) ≫ η.app (X.obj i) ◁ H.map₂ (X.mapComp f g).hom :=
    η.naturality_naturality (X.mapComp f g).hom
  rw [← hnat, Category.assoc]
  have hcomp := η.naturality_comp (X.map f) (X.map g)
  rw [G.toOplax_mapComp, H.toOplax_mapComp] at hcomp
  rw [hcomp, ← Category.assoc, ← comp_whiskerRight]

/-- Naturality square coherence for whiskering a colax transformation `η : G.toOplax ⟶ H.toOplax`
along a `2`-cell `θ : u₁ ≫ u₂ ⟶ v₁ ≫ v₂` between pseudofunctors `G, H : C ⥤ᵖ C'`. -/
theorem oplaxTrans_whisker_naturality_square {C : Type u₁} [Bicategory.{w₁, v₁} C]
    {C' : Type u₂} [Bicategory.{w₂, v₂} C'] {G H : C ⥤ᵖ C'}
    (η : Oplax.OplaxTrans G.toOplax H.toOplax)
    {c₁ c₂ d₁ d₂ : C} {u₁ : c₁ ⟶ d₁} {u₂ : d₁ ⟶ d₂} {v₁ : c₁ ⟶ c₂} {v₂ : c₂ ⟶ d₂}
    (θ : u₁ ≫ u₂ ⟶ v₁ ≫ v₂) :
    G.toOplax.map u₁ ◁ η.naturality u₂ ≫
        (α_ (G.toOplax.map u₁) (η.app d₁) (H.toOplax.map u₂)).inv ≫
        η.naturality u₁ ▷ H.toOplax.map u₂ ≫
        (α_ (η.app c₁) (H.toOplax.map u₁) (H.toOplax.map u₂)).hom ≫
        η.app c₁ ◁ ((H.mapComp u₁ u₂).inv ≫ H.toOplax.map₂ θ ≫ (H.mapComp v₁ v₂).hom) ≫
        (α_ (η.app c₁) (H.toOplax.map v₁) (H.toOplax.map v₂)).inv =
      (α_ (G.toOplax.map u₁) (G.toOplax.map u₂) (η.app d₂)).inv ≫
        ((G.mapComp u₁ u₂).inv ≫ G.toOplax.map₂ θ ≫ (G.mapComp v₁ v₂).hom) ▷ η.app d₂ ≫
        (α_ (G.toOplax.map v₁) (G.toOplax.map v₂) (η.app d₂)).hom ≫
        G.toOplax.map v₁ ◁ η.naturality v₂ ≫
        (α_ (G.toOplax.map v₁) (η.app c₂) (H.toOplax.map v₂)).inv ≫
        η.naturality v₁ ▷ H.toOplax.map v₂ := by
  rw [← cancel_mono (α_ (η.app c₁) (H.toOplax.map v₁) (H.toOplax.map v₂)).hom,
    ← cancel_epi (α_ (G.toOplax.map u₁) (G.toOplax.map u₂) (η.app d₂)).hom,
    ← cancel_epi ((G.mapComp u₁ u₂).hom ▷ η.app d₂)]
  have hu := η.naturality_comp u₁ u₂
  have hv := η.naturality_comp v₁ v₂
  rw [G.toOplax_mapComp, H.toOplax_mapComp] at hu hv
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  have hL : (G.mapComp u₁ u₂).hom ▷ η.app d₂ ≫
        (α_ (G.toOplax.map u₁) (G.toOplax.map u₂) (η.app d₂)).hom ≫
        G.toOplax.map u₁ ◁ η.naturality u₂ ≫
        (α_ (G.toOplax.map u₁) (η.app d₁) (H.toOplax.map u₂)).inv ≫
        η.naturality u₁ ▷ H.toOplax.map u₂ ≫
        (α_ (η.app c₁) (H.toOplax.map u₁) (H.toOplax.map u₂)).hom ≫
        η.app c₁ ◁ ((H.mapComp u₁ u₂).inv ≫ H.toOplax.map₂ θ ≫ (H.mapComp v₁ v₂).hom) =
      G.toOplax.map₂ θ ▷ η.app d₂ ≫ η.naturality (v₁ ≫ v₂) ≫
        η.app c₁ ◁ (H.mapComp v₁ v₂).hom := by
    rw [← reassoc_of% hu, ← whiskerLeft_comp, Iso.hom_inv_id_assoc, whiskerLeft_comp,
      ← Category.assoc, ← η.naturality_naturality θ, Category.assoc]
  rw [hL, hv]; simp only [comp_whiskerRight_assoc]

/-- Conjugating a `2`-cell `θ : u₁ ≫ u₂ ⟶ v₁ ≫ v₂` by `F.mapComp` and applying `G` coincides
with conjugating `((F.comp G).toOplax.map₂ θ)` by `(F.comp G).mapComp`. -/
theorem pseudofunctor_comp_mapComp_conj {B₁ : Type u₀} [Bicategory.{w₀, v₀} B₁]
    {B₂ : Type u₁} [Bicategory.{w₁, v₁} B₂] {B₃ : Type u₂} [Bicategory.{w₂, v₂} B₃]
    (F : B₁ ⥤ᵖ B₂) (G : B₂ ⥤ᵖ B₃)
    {a b c d : B₁} {u₁ : a ⟶ c} {u₂ : c ⟶ d} {v₁ : a ⟶ b} {v₂ : b ⟶ d}
    (θ : u₁ ≫ u₂ ⟶ v₁ ≫ v₂) :
    (G.mapComp (F.map u₁) (F.map u₂)).inv ≫
        G.map₂ ((F.mapComp u₁ u₂).inv ≫ F.map₂ θ ≫ (F.mapComp v₁ v₂).hom) ≫
        (G.mapComp (F.map v₁) (F.map v₂)).hom =
      ((F.comp G).mapComp u₁ u₂).inv ≫ (F.comp G).toOplax.map₂ θ ≫
        ((F.comp G).mapComp v₁ v₂).hom := by
  erw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp, Iso.trans_inv, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom]
  simp only [G.map₂_comp, Category.assoc]; erw [Category.assoc]; rfl

private lemma postcompColax_comp_mapId {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {C₁ : Type u₁} [Bicategory.{w₁, v₁} C₁] {C₂ : Type u₂} [Bicategory.{w₂, v₂} C₂]
    {C₃ : Type u₃} [Bicategory.{w₃, v₃} C₃]
    (G₁ : C₁ ⥤ᵖ C₂) (G₂ : C₂ ⥤ᵖ C₃) (X : PseudofunctorColaxCat I C₁) (i : I) :
    ((fun K : PseudofunctorColaxCat I C₃ ↦ K.as.toOplax)
        (((postcompColaxPseudofunctor I G₁).comp
          (postcompColaxPseudofunctor I G₂)).toOplax.obj X)).mapId i =
      (G₁.comp G₂).map₂ (X.as.mapId i).hom ≫ ((G₁.comp G₂).mapId (X.as.obj i)).hom := by
  change G₂.map₂ (G₁.map₂ (X.as.mapId i).hom ≫ (G₁.mapId (X.as.obj i)).hom) ≫
      (G₂.mapId (G₁.obj (X.as.obj i))).hom = _
  simp only [Pseudofunctor.comp_mapId, G₂.map₂_comp, Category.assoc]; rfl

private lemma postcompColax_comp_mapComp {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {C₁ : Type u₁} [Bicategory.{w₁, v₁} C₁] {C₂ : Type u₂} [Bicategory.{w₂, v₂} C₂]
    {C₃ : Type u₃} [Bicategory.{w₃, v₃} C₃]
    (G₁ : C₁ ⥤ᵖ C₂) (G₂ : C₂ ⥤ᵖ C₃) (X : PseudofunctorColaxCat I C₁)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    ((fun K : PseudofunctorColaxCat I C₃ ↦ K.as.toOplax)
        (((postcompColaxPseudofunctor I G₁).comp
          (postcompColaxPseudofunctor I G₂)).toOplax.obj X)).mapComp f g =
      (G₁.comp G₂).map₂ (X.as.mapComp f g).hom ≫
        ((G₁.comp G₂).mapComp (X.as.map f) (X.as.map g)).hom := by
  change G₂.map₂ (G₁.map₂ (X.as.mapComp f g).hom ≫ (G₁.mapComp (X.as.map f) (X.as.map g)).hom) ≫
      (G₂.mapComp (G₁.map (X.as.map f)) (G₁.map (X.as.map g))).hom = _
  rw [G₂.map₂_comp, Category.assoc]; erw [Pseudofunctor.comp_mapComp]; rfl

/-- Unit colax transformation component for `colaxAdjunctionPostcomp`. -/
@[expose] def colaxAdjunctionPostcompUnit (I : Type u₀) [Bicategory.{w₀, v₀} I]
    {F : C ⥤ᵖ D} {U : D ⥤ᵖ C} (adj : ColaxAdjunction F U) :
    Oplax.OplaxTrans (Pseudofunctor.id (PseudofunctorColaxCat I C)).toOplax
      ((postcompColaxPseudofunctor I F).comp (postcompColaxPseudofunctor I U)).toOplax where
  app X :=
    { app := fun i ↦ adj.unit.app (X.as.obj i)
      naturality := fun f ↦ adj.unit.naturality (X.as.map f)
      naturality_naturality := fun θ ↦ adj.unit.naturality_naturality (X.as.map₂ θ)
      naturality_id := fun i ↦ by
        exact (congrArg (fun ξ ↦ adj.unit.naturality (X.as.map (𝟙 i)) ≫
            adj.unit.app (X.as.obj i) ◁ ξ) (postcompColax_comp_mapId F U X i)).trans
          ((oplaxTrans_whisker_mapId adj.unit X.as i).trans
            (congrArg (fun ξ ↦ ξ ▷ adj.unit.app (X.as.obj i) ≫
              (λ_ (adj.unit.app (X.as.obj i))).hom ≫ (ρ_ (adj.unit.app (X.as.obj i))).inv)
              (Category.comp_id (X.as.mapId i).hom)))
      naturality_comp := fun {i j k} f g ↦ by
        exact (congrArg (fun ξ ↦ adj.unit.naturality (X.as.map (f ≫ g)) ≫
            adj.unit.app (X.as.obj i) ◁ ξ) (postcompColax_comp_mapComp F U X f g)).trans
          ((oplaxTrans_whisker_mapComp adj.unit X.as f g).trans
            (congrArg (fun ξ ↦ ξ ▷ adj.unit.app (X.as.obj k) ≫ _)
              (Category.comp_id (X.as.mapComp f g).hom))) }
  naturality {X₁ X₂} α :=
    { as :=
        { app := fun i ↦ adj.unit.naturality (α.app i)
          naturality := fun {i j} f ↦ by
            have hwR : (((postcompColaxPseudofunctor I F).comp
                  (postcompColaxPseudofunctor I U)).toOplax.map α).naturality f =
                ((F.comp U).mapComp (X₁.as.map f) (α.app j)).inv ≫
                  (F.comp U).toOplax.map₂ (α.naturality f) ≫
                  ((F.comp U).mapComp (α.app i) (X₂.as.map f)).hom :=
              pseudofunctor_comp_mapComp_conj F U (α.naturality f)
            have hid2 : ((Pseudofunctor.id C).mapComp (X₁.as.map f) (α.app j)).inv ≫
                  (Pseudofunctor.id C).toOplax.map₂ (α.naturality f) ≫
                  ((Pseudofunctor.id C).mapComp (α.app i) (X₂.as.map f)).hom =
                ((Pseudofunctor.id (PseudofunctorColaxCat I C)).toOplax.map α).naturality f := by
              change 𝟙 _ ≫ α.naturality f ≫ 𝟙 _ = α.naturality f; simp
            have h := (congrArg (fun ξ ↦ _ ◁ adj.unit.naturality (α.app j) ≫
                  (α_ _ _ _).inv ≫ adj.unit.naturality (X₁.as.map f) ▷ _ ≫
                  (α_ _ _ _).hom ≫ adj.unit.app (X₁.as.obj i) ◁ ξ ≫ (α_ _ _ _).inv) hwR).trans
                ((oplaxTrans_whisker_naturality_square adj.unit (α.naturality f)).trans
                  (congrArg (fun ξ ↦ (α_ _ _ _).inv ≫ ξ ▷ adj.unit.app (X₂.as.obj j) ≫
                    (α_ _ _ _).hom ≫ _ ◁ adj.unit.naturality (X₂.as.map f) ≫
                    (α_ _ _ _).inv ≫ adj.unit.naturality (α.app i) ▷ _) hid2))
            erw [Oplax.OplaxTrans.categoryStruct_comp_naturality,
              Oplax.OplaxTrans.categoryStruct_comp_naturality,
              Category.assoc, Category.assoc, Category.assoc, Category.assoc]
            exact h } }
  naturality_naturality m :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.unit.naturality_naturality (m.as.app i)
  naturality_id X := Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.unit.naturality_id (X.as.obj i)
  naturality_comp α β :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.unit.naturality_comp (α.app i) (β.app i)

/-- Counit colax transformation component for `colaxAdjunctionPostcomp`. -/
@[expose] def colaxAdjunctionPostcompCounit (I : Type u₀) [Bicategory.{w₀, v₀} I]
    {F : C ⥤ᵖ D} {U : D ⥤ᵖ C} (adj : ColaxAdjunction F U) :
    Oplax.OplaxTrans
      ((postcompColaxPseudofunctor I U).comp (postcompColaxPseudofunctor I F)).toOplax
      (Pseudofunctor.id (PseudofunctorColaxCat I D)).toOplax where
  app Y :=
    { app := fun i ↦ adj.counit.app (Y.as.obj i)
      naturality := fun g ↦ adj.counit.naturality (Y.as.map g)
      naturality_naturality := fun θ ↦ adj.counit.naturality_naturality (Y.as.map₂ θ)
      naturality_id := fun i ↦ by
        exact (congrArg (fun ξ ↦ adj.counit.naturality (Y.as.map (𝟙 i)) ≫
            adj.counit.app (Y.as.obj i) ◁ ξ) (Category.comp_id (Y.as.mapId i).hom).symm).trans
          ((oplaxTrans_whisker_mapId adj.counit Y.as i).trans
            (congrArg (fun ξ ↦ ξ ▷ adj.counit.app (Y.as.obj i) ≫
              (λ_ (adj.counit.app (Y.as.obj i))).hom ≫ (ρ_ (adj.counit.app (Y.as.obj i))).inv)
              (postcompColax_comp_mapId U F Y i).symm))
      naturality_comp := fun {i j k} f g ↦ by
        exact (congrArg (fun ξ ↦ adj.counit.naturality (Y.as.map (f ≫ g)) ≫
            adj.counit.app (Y.as.obj i) ◁ ξ) (Category.comp_id (Y.as.mapComp f g).hom).symm).trans
          ((oplaxTrans_whisker_mapComp adj.counit Y.as f g).trans
            (congrArg (fun ξ ↦ ξ ▷ adj.counit.app (Y.as.obj k) ≫ _)
              (postcompColax_comp_mapComp U F Y f g).symm)) }
  naturality {Y₁ Y₂} β :=
    { as :=
        { app := fun i ↦ adj.counit.naturality (β.app i)
          naturality := fun {i j} g ↦ by
            have hwL : (((postcompColaxPseudofunctor I U).comp
                  (postcompColaxPseudofunctor I F)).toOplax.map β).naturality g =
                ((U.comp F).mapComp (Y₁.as.map g) (β.app j)).inv ≫
                  (U.comp F).toOplax.map₂ (β.naturality g) ≫
                  ((U.comp F).mapComp (β.app i) (Y₂.as.map g)).hom :=
              pseudofunctor_comp_mapComp_conj U F (β.naturality g)
            have hid2 : ((Pseudofunctor.id D).mapComp (Y₁.as.map g) (β.app j)).inv ≫
                  (Pseudofunctor.id D).toOplax.map₂ (β.naturality g) ≫
                  ((Pseudofunctor.id D).mapComp (β.app i) (Y₂.as.map g)).hom =
                ((Pseudofunctor.id (PseudofunctorColaxCat I D)).toOplax.map β).naturality g := by
              change 𝟙 _ ≫ β.naturality g ≫ 𝟙 _ = β.naturality g; simp
            have h := (congrArg (fun ξ ↦ _ ◁ adj.counit.naturality (β.app j) ≫
                  (α_ _ _ _).inv ≫ adj.counit.naturality (Y₁.as.map g) ▷ _ ≫
                  (α_ _ _ _).hom ≫ adj.counit.app (Y₁.as.obj i) ◁ ξ ≫ (α_ _ _ _).inv)
                  hid2.symm).trans
                ((oplaxTrans_whisker_naturality_square adj.counit (β.naturality g)).trans
                  (congrArg (fun ξ ↦ (α_ _ _ _).inv ≫ ξ ▷ adj.counit.app (Y₂.as.obj j) ≫
                    (α_ _ _ _).hom ≫ _ ◁ adj.counit.naturality (Y₂.as.map g) ≫
                    (α_ _ _ _).inv ≫ adj.counit.naturality (β.app i) ▷ _) hwL.symm))
            erw [Oplax.OplaxTrans.categoryStruct_comp_naturality,
              Oplax.OplaxTrans.categoryStruct_comp_naturality,
              Category.assoc, Category.assoc, Category.assoc, Category.assoc]
            exact h } }
  naturality_naturality m :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.counit.naturality_naturality (m.as.app i)
  naturality_id Y := Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.counit.naturality_id (Y.as.obj i)
  naturality_comp α β :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.counit.naturality_comp (α.app i) (β.app i)

private lemma colax_psi_reassoc {𝒞 : Type u₀} [Category.{v₀} 𝒞]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : 𝒞}
    {lhs : x₀ ⟶ x₆} {r : x₆ ⟶ x₈} {i : x₇ ≅ x₈}
    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {a₃ : x₂ ⟶ x₃} {a₄ : x₃ ⟶ x₄} {a₅ : x₄ ⟶ x₅}
    {q : x₅ ⟶ x₇}
    (h : lhs ≫ r = a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ q ≫ i.hom) :
    lhs ≫ (r ≫ i.inv) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ q := by
  calc lhs ≫ (r ≫ i.inv) = (lhs ≫ r) ≫ i.inv := (Category.assoc _ _ _).symm
    _ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ q ≫ i.hom) ≫ i.inv := congrArg (· ≫ i.inv) h
    _ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ q := by simp [Category.assoc]

private lemma colax_phi_reassoc {𝒞 : Type u₀} [Category.{v₀} 𝒞]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : 𝒞}
    {r : x₀ ≅ x₁} {l : x₁ ⟶ x₆} {q : x₆ ⟶ x₇} {e : x₇ ≅ x₈}
    {b₀ : x₀ ⟶ x₂} {a₁ : x₂ ⟶ x₃} {a₂ : x₃ ⟶ x₄} {a₃ : x₄ ⟶ x₅} {a₄ : x₅ ⟶ x₈}
    (h : r.inv ≫ b₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ a₄ = l ≫ q ≫ e.hom) :
    b₀ ≫ (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ e.inv) = (r.hom ≫ l) ≫ q := by
  calc b₀ ≫ (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ e.inv)
      = r.hom ≫ (r.inv ≫ b₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ e.inv := by simp [Category.assoc]
    _ = r.hom ≫ (l ≫ q ≫ e.hom) ≫ e.inv := congrArg (fun ξ ↦ r.hom ≫ ξ ≫ e.inv) h
    _ = (r.hom ≫ l) ≫ q := by simp [Category.assoc]

/-- Postcomposing a colax adjunction `F ⊣_c U` with pseudofunctor postcomposition along `I`
yields a colax adjunction
`postcompColaxPseudofunctor I F ⊣_c postcompColaxPseudofunctor I U`. -/
@[expose] def colaxAdjunctionPostcomp (I : Type u₀) [Bicategory.{w₀, v₀} I]
    {F : C ⥤ᵖ D} {U : D ⥤ᵖ C} (adj : ColaxAdjunction F U) :
    ColaxAdjunction (postcompColaxPseudofunctor I F) (postcompColaxPseudofunctor I U) where
  unit := colaxAdjunctionPostcompUnit I adj
  counit := colaxAdjunctionPostcompCounit I adj
  psi X :=
    { as :=
        { app := fun i ↦ adj.psi (X.as.obj i)
          naturality := fun f ↦ by
            exact colax_psi_reassoc (i := λ_ (F.map (X.as.map f)))
              (adj.psi_naturality (X.as.map f)) } }
  psi_naturality α := Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.psi_naturality (α.app i)
  phi Y :=
    { as :=
        { app := fun i ↦ adj.phi (Y.as.obj i)
          naturality := fun g ↦ by
            exact colax_phi_reassoc (r := ρ_ (U.map (Y.as.map g)))
              (e := α_ (adj.unit.app (U.obj (Y.as.obj _))) (U.map (adj.counit.app (Y.as.obj _)))
                (U.map (Y.as.map g)))
              (adj.phi_naturality (Y.as.map g)) } }
  phi_naturality β := Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.phi_naturality (β.app i)
  swallowtail_unit X := Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.swallowtail_unit (X.as.obj i)
  swallowtail_counit Y :=
    Oplax.OplaxTrans.homCategory.ext fun i ↦ adj.swallowtail_counit (Y.as.obj i)

section ColaxPostcompSimp
variable (I : Type u₀) [Bicategory.{w₀, v₀} I] {F : C ⥤ᵖ D} {U : D ⥤ᵖ C} (adj : ColaxAdjunction F U)

@[simp] theorem colaxAdjunctionPostcomp_unit_app_app (X : PseudofunctorColaxCat I C) (i : I) :
    ((colaxAdjunctionPostcomp I adj).unit.app X).app i = adj.unit.app (X.as.obj i) := rfl

@[simp] theorem colaxAdjunctionPostcomp_unit_app_naturality (X : PseudofunctorColaxCat I C)
    {i j : I} (f : i ⟶ j) :
    ((colaxAdjunctionPostcomp I adj).unit.app X).naturality f =
      adj.unit.naturality (X.as.map f) := rfl

@[simp] theorem colaxAdjunctionPostcomp_counit_app_app (Y : PseudofunctorColaxCat I D) (i : I) :
    ((colaxAdjunctionPostcomp I adj).counit.app Y).app i = adj.counit.app (Y.as.obj i) := rfl

@[simp] theorem colaxAdjunctionPostcomp_counit_app_naturality (Y : PseudofunctorColaxCat I D)
    {i j : I} (g : i ⟶ j) :
    ((colaxAdjunctionPostcomp I adj).counit.app Y).naturality g =
      adj.counit.naturality (Y.as.map g) := rfl

@[simp] theorem colaxAdjunctionPostcomp_psi_as_app (X : PseudofunctorColaxCat I C) (i : I) :
    ((colaxAdjunctionPostcomp I adj).psi X).as.app i = adj.psi (X.as.obj i) := rfl

@[simp] theorem colaxAdjunctionPostcomp_phi_as_app (Y : PseudofunctorColaxCat I D) (i : I) :
    ((colaxAdjunctionPostcomp I adj).phi Y).as.app i = adj.phi (Y.as.obj i) := rfl

/-- Componentwise evaluation of the induced hom-category adjunction unit of
`colaxAdjunctionPostcomp I adj`. -/
theorem colaxAdjunctionPostcomp_homUnit_app_as_app (X : PseudofunctorColaxCat I C)
    (Y : PseudofunctorColaxCat I D) (g : X ⟶ (postcompColaxPseudofunctor I U).obj Y) (i : I) :
    (((colaxAdjunctionPostcomp I adj).homUnit X Y).app g).as.app i =
      (adj.homUnit (X.as.obj i) (Y.as.obj i)).app (g.app i) := rfl

/-- Componentwise evaluation of the induced hom-category adjunction counit of
`colaxAdjunctionPostcomp I adj`. -/
theorem colaxAdjunctionPostcomp_homCounit_app_as_app (X : PseudofunctorColaxCat I C)
    (Y : PseudofunctorColaxCat I D) (h : (postcompColaxPseudofunctor I F).obj X ⟶ Y) (i : I) :
    (((colaxAdjunctionPostcomp I adj).homCounit X Y).app h).as.app i =
      (adj.homCounit (X.as.obj i) (Y.as.obj i)).app (h.app i) := rfl

/-- At every object `i : I`, the hom-category adjunction
`(colaxAdjunctionPostcomp I adj).homAdjunction X Y` agrees componentwise with
`adj.homAdjunction (X.as.obj i) (Y.as.obj i)` on left/right adjoint functors, unit, counit, and
both directions of `homEquiv`. -/
theorem colaxAdjunction_pointwiseAdjunction_atObj (X : PseudofunctorColaxCat I C)
    (Y : PseudofunctorColaxCat I D) (i : I) :
    ((∀ g : X ⟶ (postcompColaxPseudofunctor I U).obj Y,
        (((colaxAdjunctionPostcomp I adj).homLeftFunctor X Y).obj g).app i =
          (adj.homLeftFunctor (X.as.obj i) (Y.as.obj i)).obj (g.app i)) ∧
      (∀ {g₁ g₂ : X ⟶ (postcompColaxPseudofunctor I U).obj Y} (α : g₁ ⟶ g₂),
        (((colaxAdjunctionPostcomp I adj).homLeftFunctor X Y).map α).as.app i =
          (adj.homLeftFunctor (X.as.obj i) (Y.as.obj i)).map (α.as.app i))) ∧
    ((∀ h : (postcompColaxPseudofunctor I F).obj X ⟶ Y,
        (((colaxAdjunctionPostcomp I adj).homRightFunctor X Y).obj h).app i =
          (adj.homRightFunctor (X.as.obj i) (Y.as.obj i)).obj (h.app i)) ∧
      (∀ {h₁ h₂ : (postcompColaxPseudofunctor I F).obj X ⟶ Y} (β : h₁ ⟶ h₂),
        (((colaxAdjunctionPostcomp I adj).homRightFunctor X Y).map β).as.app i =
          (adj.homRightFunctor (X.as.obj i) (Y.as.obj i)).map (β.as.app i))) ∧
    (∀ g : X ⟶ (postcompColaxPseudofunctor I U).obj Y,
      (((colaxAdjunctionPostcomp I adj).homAdjunction X Y).unit.app g).as.app i =
        ((adj.homAdjunction (X.as.obj i) (Y.as.obj i)).unit.app (g.app i))) ∧
    (∀ h : (postcompColaxPseudofunctor I F).obj X ⟶ Y,
      (((colaxAdjunctionPostcomp I adj).homAdjunction X Y).counit.app h).as.app i =
        ((adj.homAdjunction (X.as.obj i) (Y.as.obj i)).counit.app (h.app i))) ∧
    (∀ (g : X ⟶ (postcompColaxPseudofunctor I U).obj Y)
        (h : (postcompColaxPseudofunctor I F).obj X ⟶ Y)
        (m : ((colaxAdjunctionPostcomp I adj).homLeftFunctor X Y).obj g ⟶ h),
      (((colaxAdjunctionPostcomp I adj).homAdjunction X Y).homEquiv g h m).as.app i =
        (adj.homAdjunction (X.as.obj i) (Y.as.obj i)).homEquiv
          (g.app i) (h.app i) (m.as.app i)) ∧
    (∀ (g : X ⟶ (postcompColaxPseudofunctor I U).obj Y)
        (h : (postcompColaxPseudofunctor I F).obj X ⟶ Y)
        (n : g ⟶ ((colaxAdjunctionPostcomp I adj).homRightFunctor X Y).obj h),
      ((((colaxAdjunctionPostcomp I adj).homAdjunction X Y).homEquiv g h).symm n).as.app i =
        ((adj.homAdjunction (X.as.obj i) (Y.as.obj i)).homEquiv
          (g.app i) (h.app i)).symm (n.as.app i)) :=
  ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end ColaxPostcompSimp

end PostcompColax

/-! ### 3. Precomposition Transport, Equivalence Lifting, and Non-Vacuity Witness -/

section PrecompColaxAndWitness

open scoped CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Precomposing with a pseudofunctor `P : B ⥤ᵖ B'` yields a pseudofunctor
`PseudofunctorColaxCat B' C ⥤ᵖ PseudofunctorColaxCat B C` on the bicategories of pseudofunctors
and colax natural transformations. -/
@[expose] def precompColaxPseudofunctor (C : Type u₃) [Bicategory.{w₃, v₃} C]
    {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    (P : B ⥤ᵖ B') :
    PseudofunctorColaxCat B' C ⥤ᵖ PseudofunctorColaxCat B C where
  obj F := ⟨P.comp F.as⟩
  map α := precompOplaxTrans P.toOplax α
  map₂ m := { as := { app := fun i ↦ m.as.app (P.obj i),
                      naturality := fun f ↦ m.as.naturality (P.map f) } }
  map₂_id _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ rfl
  map₂_comp _ _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ rfl
  mapId _ := Oplax.OplaxTrans.isoMk (fun _ ↦ Iso.refl _) (fun _ ↦ by
    change _ ◁ 𝟙 _ ≫ ((ρ_ _).hom ≫ (λ_ _).inv) = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ▷ _; simp)
  mapComp _ _ := Oplax.OplaxTrans.isoMk (fun _ ↦ Iso.refl _) (fun _ ↦ by
    change _ ◁ 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ▷ _; bicategory)
  map₂_whisker_left _ _ _ _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ by
    change _ ◁ _ = 𝟙 _ ≫ _ ◁ _ ≫ 𝟙 _; simp
  map₂_whisker_right _ _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ by
    change _ ▷ _ = 𝟙 _ ≫ _ ▷ _ ≫ 𝟙 _; simp
  map₂_associator _ _ _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ by
    change (α_ _ _ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _; simp
  map₂_left_unitor _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ by
    change (λ_ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom; simp
  map₂_right_unitor _ := Oplax.OplaxTrans.homCategory.ext fun _ ↦ by
    change (ρ_ _).hom = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom; simp

section PrecompColaxSimp
variable (C : Type u₃) [Bicategory.{w₃, v₃} C]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (P : B ⥤ᵖ B')

@[simp] theorem precompColaxPseudofunctor_obj (F : PseudofunctorColaxCat B' C) :
    (precompColaxPseudofunctor C P).obj F = ⟨P.comp F.as⟩ := rfl

@[simp] theorem precompColaxPseudofunctor_map {F G : PseudofunctorColaxCat B' C} (α : F ⟶ G) :
    (precompColaxPseudofunctor C P).map α = precompOplaxTrans P.toOplax α := rfl

@[simp] theorem precompColaxPseudofunctor_map₂_as_app {F G : PseudofunctorColaxCat B' C}
    {α β : F ⟶ G} (m : α ⟶ β) (i : B) :
    ((precompColaxPseudofunctor C P).map₂ m).as.app i = m.as.app (P.obj i) := rfl

@[simp] theorem precompColaxPseudofunctor_mapId_hom_as_app (F : PseudofunctorColaxCat B' C)
    (i : B) :
    ((precompColaxPseudofunctor C P).mapId F).hom.as.app i = 𝟙 (𝟙 (F.as.obj (P.obj i))) := rfl

@[simp] theorem precompColaxPseudofunctor_mapComp_hom_as_app {F G K : PseudofunctorColaxCat B' C}
    (α : F ⟶ G) (β : G ⟶ K) (i : B) :
    ((precompColaxPseudofunctor C P).mapComp α β).hom.as.app i =
      𝟙 (α.app (P.obj i) ≫ β.app (P.obj i)) := rfl

end PrecompColaxSimp

/-- Precomposition transport of colax adjunctions: for any pseudofunctor `P : I ⥤ᵖ J` and any
colax adjunction `adj : ColaxAdjunction F U`, transporting `colaxAdjunctionPostcomp J adj` along
`precompColaxPseudofunctor` matches `colaxAdjunctionPostcomp I adj` on unit, counit, naturality
`2`-cells, triangulators `psi`/`phi`, and pointwise hom-category adjunctions at every `i : I`. -/
theorem colaxAdjunction_precomp_transport {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {J : Type u₁} [Bicategory.{w₁, v₁} J]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (P : I ⥤ᵖ J) {F : C ⥤ᵖ D} {U : D ⥤ᵖ C} (adj : ColaxAdjunction F U)
    (X : PseudofunctorColaxCat J C) (Y : PseudofunctorColaxCat J D) (i : I) :
    (((colaxAdjunctionPostcomp I adj).unit.app ((precompColaxPseudofunctor C P).obj X)).app i =
        (precompOplaxTrans P.toOplax ((colaxAdjunctionPostcomp J adj).unit.app X)).app i) ∧
    (∀ {j : I} (f : i ⟶ j),
      ((colaxAdjunctionPostcomp I adj).unit.app
          ((precompColaxPseudofunctor C P).obj X)).naturality f =
        (precompOplaxTrans P.toOplax ((colaxAdjunctionPostcomp J adj).unit.app X)).naturality f) ∧
    (((colaxAdjunctionPostcomp I adj).counit.app ((precompColaxPseudofunctor D P).obj Y)).app i =
        (precompOplaxTrans P.toOplax ((colaxAdjunctionPostcomp J adj).counit.app Y)).app i) ∧
    (∀ {j : I} (g : i ⟶ j),
      ((colaxAdjunctionPostcomp I adj).counit.app
          ((precompColaxPseudofunctor D P).obj Y)).naturality g =
        (precompOplaxTrans P.toOplax
          ((colaxAdjunctionPostcomp J adj).counit.app Y)).naturality g) ∧
    (((colaxAdjunctionPostcomp I adj).psi ((precompColaxPseudofunctor C P).obj X)).as.app i =
        ((colaxAdjunctionPostcomp J adj).psi X).as.app (P.obj i)) ∧
    (((colaxAdjunctionPostcomp I adj).phi ((precompColaxPseudofunctor D P).obj Y)).as.app i =
        ((colaxAdjunctionPostcomp J adj).phi Y).as.app (P.obj i)) ∧
    (∀ (g : (precompColaxPseudofunctor C P).obj X ⟶
          (postcompColaxPseudofunctor I U).obj ((precompColaxPseudofunctor D P).obj Y)),
      (((colaxAdjunctionPostcomp I adj).homAdjunction
          ((precompColaxPseudofunctor C P).obj X)
          ((precompColaxPseudofunctor D P).obj Y)).unit.app g).as.app i =
        (adj.homAdjunction (X.as.obj (P.obj i)) (Y.as.obj (P.obj i))).unit.app (g.app i)) ∧
    (∀ (h : (postcompColaxPseudofunctor I F).obj ((precompColaxPseudofunctor C P).obj X) ⟶
          (precompColaxPseudofunctor D P).obj Y),
      (((colaxAdjunctionPostcomp I adj).homAdjunction
          ((precompColaxPseudofunctor C P).obj X)
          ((precompColaxPseudofunctor D P).obj Y)).counit.app h).as.app i =
        (adj.homAdjunction (X.as.obj (P.obj i)) (Y.as.obj (P.obj i))).counit.app (h.app i)) :=
  ⟨rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The identity colax adjunction `Pseudofunctor.id B ⊣_c Pseudofunctor.id B` on any
bicategory `B`. -/
@[expose] def identityColaxAdjunction (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    ColaxAdjunction (Pseudofunctor.id B) (Pseudofunctor.id B) where
  unit :=
    { app := fun a ↦ 𝟙 a
      naturality := fun f ↦ (ρ_ f).hom ≫ (λ_ f).inv
      naturality_naturality := fun η ↦ rightUnitor_trans_leftUnitor_symm_naturality η
      naturality_id := fun _ ↦ rightUnitor_trans_leftUnitor_symm_naturality_id _ _
        (Category.comp_id _) rfl
      naturality_comp := fun f g ↦ rightUnitor_trans_leftUnitor_symm_naturality_comp f g _ _
        (Category.comp_id _) rfl }
  counit :=
    { app := fun b ↦ 𝟙 b
      naturality := fun g ↦ (ρ_ g).hom ≫ (λ_ g).inv
      naturality_naturality := fun η ↦ rightUnitor_trans_leftUnitor_symm_naturality η
      naturality_id := fun _ ↦ rightUnitor_trans_leftUnitor_symm_naturality_id _ _
        rfl (Category.comp_id _)
      naturality_comp := fun f g ↦ rightUnitor_trans_leftUnitor_symm_naturality_comp f g _ _
        rfl (Category.comp_id _) }
  psi a := (λ_ (𝟙 a)).hom
  psi_naturality {a₁ a₂} f := by
    have hp : f ◁ (λ_ (𝟙 a₂)).hom ≫ (ρ_ f).hom =
        (α_ f (𝟙 a₂) (𝟙 a₂)).inv ≫ (𝟙 (f ≫ 𝟙 a₂) ≫ ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 (𝟙 a₁ ≫ f)) ▷
          𝟙 a₂ ≫ (α_ (𝟙 a₁) f (𝟙 a₂)).hom ≫ 𝟙 a₁ ◁ ((ρ_ f).hom ≫ (λ_ f).inv) ≫
          (α_ (𝟙 a₁) (𝟙 a₁) f).inv ≫ (λ_ (𝟙 a₁)).hom ▷ f ≫ (λ_ f).hom := by bicategory
    exact hp
  phi b := (λ_ (𝟙 b)).inv
  phi_naturality {b₁ b₂} g := by
    have hq : (ρ_ g).inv ≫ g ◁ (λ_ (𝟙 b₂)).inv ≫ (α_ g (𝟙 b₂) (𝟙 b₂)).inv ≫
          ((ρ_ g).hom ≫ (λ_ g).inv) ▷ 𝟙 b₂ ≫ (α_ (𝟙 b₁) g (𝟙 b₂)).hom ≫
          𝟙 b₁ ◁ (𝟙 (g ≫ 𝟙 b₂) ≫ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ 𝟙 (𝟙 b₁ ≫ g)) =
        (λ_ g).inv ≫ (λ_ (𝟙 b₁)).inv ▷ g ≫ (α_ (𝟙 b₁) (𝟙 b₁) g).hom := by bicategory
    exact hq
  swallowtail_unit a := by
    have hs : (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ (λ_ (𝟙 a)).inv ≫ (α_ (𝟙 a) (𝟙 a) (𝟙 a)).inv ≫
          ((ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ▷ 𝟙 a ≫ (α_ (𝟙 a) (𝟙 a) (𝟙 a)).hom ≫
          𝟙 a ◁ (𝟙 (𝟙 a ≫ 𝟙 a) ≫ (λ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a)) ≫ (ρ_ (𝟙 a)).hom = 𝟙 (𝟙 a) := by
      bicategory
    exact hs
  swallowtail_counit b := by
    have ht : (λ_ (𝟙 b)).inv ≫ (𝟙 (𝟙 b) ≫ (λ_ (𝟙 b)).inv ≫ 𝟙 (𝟙 b ≫ 𝟙 b)) ▷ 𝟙 b ≫
          (α_ (𝟙 b) (𝟙 b) (𝟙 b)).hom ≫ 𝟙 b ◁ ((ρ_ (𝟙 b)).hom ≫ (λ_ (𝟙 b)).inv) ≫
          (α_ (𝟙 b) (𝟙 b) (𝟙 b)).inv ≫ (λ_ (𝟙 b)).hom ▷ 𝟙 b ≫ (λ_ (𝟙 b)).hom = 𝟙 (𝟙 b) := by
      bicategory
    exact ht

@[simp] theorem identityColaxAdjunction_unit_app (B : Type u₁) [Bicategory.{w₁, v₁} B] (a : B) :
    (identityColaxAdjunction B).unit.app a = 𝟙 a := rfl

@[simp] theorem identityColaxAdjunction_counit_app (B : Type u₁) [Bicategory.{w₁, v₁} B] (b : B) :
    (identityColaxAdjunction B).counit.app b = 𝟙 b := rfl

@[simp] theorem identityColaxAdjunction_psi (B : Type u₁) [Bicategory.{w₁, v₁} B] (a : B) :
    (identityColaxAdjunction B).psi a = (λ_ (𝟙 a)).hom := rfl

@[simp] theorem identityColaxAdjunction_phi (B : Type u₁) [Bicategory.{w₁, v₁} B] (b : B) :
    (identityColaxAdjunction B).phi b = (λ_ (𝟙 b)).inv := rfl

/-- Evaluating a colax transformation postcomposed with `precomp C P` along `eval C x` extracts
the component at `P.obj x`, coinciding with `postcompOplaxTrans (eval C (P.obj x))`. -/
theorem postcompOplaxTrans_precomp_eval_app {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    (C : Type u₃) [Bicategory.{w₃, v₃} C] (P : B ⥤ᵖ B') (x : B)
    {F G : I ⥤ᵒᵖᴸ (B' ⥤ᵖ C)} (α : Oplax.OplaxTrans F G) (i : I) :
    (postcompOplaxTrans (eval C x) (postcompOplaxTrans (precomp C P) α)).app i =
      (postcompOplaxTrans (eval C (P.obj x)) α).app i :=
  rfl

/-- Naturality `2`-cell intertwining between `postcompOplaxTrans (precomp C P)` and `eval C x`:
evaluating `(postcompOplaxTrans (precomp C P) α).naturality f` at `x` reduces directly to
`(α.naturality f).as.app (P.obj x)`, matching `postcompOplaxTrans (eval C (P.obj x)) α`. -/
theorem postcompOplaxTrans_precomp_eval_naturality {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    (C : Type u₃) [Bicategory.{w₃, v₃} C] (P : B ⥤ᵖ B') (x : B)
    {F G : I ⥤ᵒᵖᴸ (B' ⥤ᵖ C)} (α : Oplax.OplaxTrans F G) {i j : I} (f : i ⟶ j) :
    (postcompOplaxTrans (eval C x) (postcompOplaxTrans (precomp C P) α)).naturality f =
      (postcompOplaxTrans (eval C (P.obj x)) α).naturality f := by
  rw [postcompOplaxTrans_eval_whisker_simp, postcompOplaxTrans_eval_whisker_simp,
    postcompOplaxTrans_naturality]
  simp only [StrongTrans.homCategory_comp_as_app, whiskerLeftComp_inv_as_app,
    whiskerLeftComp_hom_as_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Evaluating a `colaxAdjunctionPostcomp` unit naturality `2`-cell along `eval` agrees with
evaluating `adj.unit.naturality` pointwise. -/
theorem colaxAdjunctionPostcomp_eval_unit_naturality {I : Type u₀} [Bicategory.{w₀, v₀} I]
    {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {D : Type u₃} [Bicategory.{w₃, v₃} D]
    {F : (B ⥤ᵖ C) ⥤ᵖ D} {U : D ⥤ᵖ (B ⥤ᵖ C)} (adj : ColaxAdjunction F U)
    (X : PseudofunctorColaxCat I (B ⥤ᵖ C)) (x : B) {i j : I} (f : i ⟶ j) :
    (postcompOplaxTrans (eval C x) ((colaxAdjunctionPostcomp I adj).unit.app X)).naturality f =
      (adj.unit.naturality (X.as.map f)).as.app x := by
  rw [postcompOplaxTrans_eval_whisker_simp, colaxAdjunctionPostcomp_unit_app_naturality]

private def fin2SwapEquivColax : Discrete (Fin 2) ≌ Discrete (Fin 2) where
  functor := Discrete.functor (fun i ↦ Discrete.mk (1 - i))
  inverse := Discrete.functor (fun i ↦ Discrete.mk (1 - i))
  unitIso := NatIso.ofComponents (fun i ↦ eqToIso (by rcases i with ⟨i⟩; fin_cases i <;> rfl))
  counitIso := NatIso.ofComponents (fun i ↦ eqToIso (by rcases i with ⟨i⟩; fin_cases i <;> rfl))

/-- Concrete non-vacuity witness on nontrivial bicategories exercising `identityColaxAdjunction`,
`colaxAdjunctionPostcomp`, `colaxAdjunction_pointwiseAdjunction_atObj`,
`colaxAdjunction_precomp_transport`, `postcompOplaxTrans_precomp_eval_naturality`, and
`postcompOplaxTrans_eval_whisker_simp`. -/
theorem identityColaxAdjunction_bicat_witness :
    ∃ (Γ : Type) (_ : Category.{0, 0} Γ) (B : Type) (_ : Bicategory.{0, 0} B) (_ : Nontrivial B)
      (e : Γ ≌ Γ) (X : PseudofunctorColaxCat (LocallyDiscrete Γ) B) (x : LocallyDiscrete Γ),
      Nontrivial (X.as.obj x ⟶ X.as.obj x) ∧
      e.functor.obj x.as ≠ x.as ∧
      (identityColaxAdjunction B).unit.app (X.as.obj x) = 𝟙 (X.as.obj x) ∧
      (identityColaxAdjunction B).psi (X.as.obj x) = (λ_ (𝟙 (X.as.obj x))).hom ∧
      ((colaxAdjunctionPostcomp (LocallyDiscrete Γ) (identityColaxAdjunction B)).unit.app X).app x =
        (identityColaxAdjunction B).unit.app (X.as.obj x) ∧
      ((colaxAdjunctionPostcomp (LocallyDiscrete Γ) (identityColaxAdjunction B)).unit.app
          ((precompColaxPseudofunctor B e.functor.toPseudofunctor).obj X)).app x =
        (precompOplaxTrans e.functor.toPseudofunctor.toOplax
          ((colaxAdjunctionPostcomp (LocallyDiscrete Γ)
            (identityColaxAdjunction B)).unit.app X)).app x ∧
      ((colaxAdjunctionPostcomp (LocallyDiscrete Γ) (identityColaxAdjunction B)).psi
          ((precompColaxPseudofunctor B e.functor.toPseudofunctor).obj X)).as.app x =
        ((colaxAdjunctionPostcomp (LocallyDiscrete Γ) (identityColaxAdjunction B)).psi
          X).as.app (e.functor.toPseudofunctor.obj x) ∧
      (∀ g : X ⟶ (postcompColaxPseudofunctor (LocallyDiscrete Γ) (Pseudofunctor.id B)).obj X,
        (((colaxAdjunctionPostcomp (LocallyDiscrete Γ)
            (identityColaxAdjunction B)).homAdjunction X X).unit.app g).as.app x =
          ((identityColaxAdjunction B).homAdjunction (X.as.obj x) (X.as.obj x)).unit.app
            (g.app x)) := by
  let Γ := Discrete (Fin 2)
  let B := LocallyDiscrete (SingleObj (Multiplicative ℕ) × Discrete (Fin 2))
  let F : LocallyDiscrete Γ ⥤ᵖ B :=
    (Discrete.functor (fun i : Fin 2 ↦
      (SingleObj.star (Multiplicative ℕ), Discrete.mk i))).toPseudofunctor
  let X : PseudofunctorColaxCat (LocallyDiscrete Γ) B := ⟨F⟩
  let x : LocallyDiscrete Γ := LocallyDiscrete.mk (Discrete.mk (0 : Fin 2))
  have hHom : Nontrivial (X.as.obj x ⟶ X.as.obj x) :=
    ⟨⟨Quiver.Hom.toLoc (Multiplicative.ofAdd (0 : ℕ), 𝟙 (Discrete.mk (0 : Fin 2))),
      Quiver.Hom.toLoc (Multiplicative.ofAdd (1 : ℕ), 𝟙 (Discrete.mk (0 : Fin 2))), by
      intro h; have h01 : (0 : ℕ) = 1 := congrArg (fun f ↦ Multiplicative.toAdd f.as.1) h; omega⟩⟩
  have hSwap : fin2SwapEquivColax.functor.obj x.as ≠ x.as := by
    intro h; have h10 : (1 : Fin 2) = 0 := congrArg Discrete.as h; omega
  have hTrans := colaxAdjunction_precomp_transport fin2SwapEquivColax.functor.toPseudofunctor
    (identityColaxAdjunction B) X X x
  have hPt := colaxAdjunction_pointwiseAdjunction_atObj (LocallyDiscrete Γ)
    (identityColaxAdjunction B) X X x
  exact ⟨Γ, inferInstance, B, inferInstance, inferInstance, fin2SwapEquivColax, X, x, hHom, hSwap,
    rfl, rfl, rfl, hTrans.1, hTrans.2.2.2.2.1, hPt.2.2.1⟩

end PrecompColaxAndWitness

end CategoryTheory.FunctorBicatColaxInterop
