/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Ehresmann Projective Sketches and Model Categories

This module formalizes Ehresmann's projective sketches $\mathcal{S} = (\mathcal{E}, I, J, D, c)$
(`PaperLib.CategoryTheory.Limits.ProjectiveSketch`), the model object property
(`PaperLib.CategoryTheory.Limits.ProjectiveSketch.IsModel`), the full subcategory of models
$\mathbf{Mod}(\mathcal{S}, \mathcal{C})$ (`PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model`)
realized as `CategoryTheory.ObjectProperty.FullSubcategory`, functorial preservation,
equivalence invariance, and limit-reflection of models under postcomposition
(`PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcompose`,
`PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcomposeEquiv`), the cone-free sketch
equivalence (`PaperLib.CategoryTheory.Limits.ProjectiveSketch.emptyModelEquiv`), and a concrete
binary-product sketch with positive and negative `[Nontrivial]` model constructions
(`PaperLib.CategoryTheory.Limits.ProjectiveSketch.binaryProductSketch`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Limits.ProjectiveSketch`: Ehresmann projective sketch with an
  underlying category `E` and an indexed family of distinguished cones.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.IsModel`: limit-preserving
  `CategoryTheory.ObjectProperty` on `S.E ⥤ C`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.instIsClosedUnderIsomorphismsIsModel`:
  isomorphism closure of `ProjectiveSketch.IsModel`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model`: full subcategory
  `(S.IsModel (C := C)).FullSubcategory` of sketch models in `C`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.isLimitOfIndex`: chosen `IsLimit`
  witness for the image of the `i`-th distinguished cone under a model `M : S.Model C`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcompose`: functor
  `S.Model C ⥤ S.Model D` induced by a limit-preserving functor `G : C ⥤ D`, together with
  unitor (`postcomposeIdIso`), associator (`postcomposeCompIso`), and natural-isomorphism
  (`postcomposeIsoOfNatIso`) compatibility isomorphisms.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcomposeEquiv`: equivalence
  `S.Model C ≌ S.Model D` induced by an equivalence `e : C ≌ D`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.empty`: cone-free projective sketch on `E`
  together with `emptyModelInverse` and `emptyModelEquiv : (empty E).Model C ≌ (E ⥤ C)`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.binaryProductSketch`: concrete binary-product
  sketch over `WidePushoutShape Bool` with `binaryProductCone`, `binaryProductFunctor`, and
  `binaryProductModel`.

## Main results

- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.isModel_iff`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.IsModel.nonempty_isLimit`: characterization
  of `ProjectiveSketch.IsModel` and limit-cone witness extraction.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.isModel_of_isEmpty`: every functor is a model
  whenever the cone index type `S.ι` is empty.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.isModel_congr`: invariance of
  `ProjectiveSketch.IsModel` under natural isomorphism.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.IsModel.comp_of_preservesLimit`: preservation
  of models under postcomposition with limit-preserving functors.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.IsModel.of_comp_of_reflectsLimit`: reflection
  of models under postcomposition with limit-reflecting functors.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcompose_obj_obj`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcompose_map_hom`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcomposeEquiv_functor_obj_obj`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.Model.postcomposeEquiv_inverse_obj_obj`:
  object and morphism actions of postcomposition functors and equivalences.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.isModel_empty`: every functor `E ⥤ C` is a
  model of `empty E`.
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.isLimitBinaryProductFunctor`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.binaryProductModel`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.exists_isModel`: positive `Type`-valued model
  constructions for `binaryProductSketch` (via `isModel_binaryProductSketch_binaryProductFunctor`).
- `PaperLib.CategoryTheory.Limits.ProjectiveSketch.not_isModel_binaryProductSketch_const`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.not_isModel_binaryProductSketch_const_bool`,
  `PaperLib.CategoryTheory.Limits.ProjectiveSketch.exists_not_isModel`: negative non-model
  results for constant nontrivial functors on `binaryProductSketch`.

## References

* [J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*][Adamek_Rosicky_1994]
  (1994), London Mathematical Society Lecture Note Series 189, Ch. 1, doi:10.1017/cbo9780511600579,
  ISBN 0-521-42261-2, MR1294136.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*][borceux-vol2]
  (1994), Encyclopedia of Mathematics 51, Ch. 5.
* [P. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002), Oxford
  University Press, Part D.

## Tags

category theory, limits, projective sketch, Ehresmann sketch, model category
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace PaperLib.CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ w₁

/-- A projective sketch in the sense of Ehresmann consists of a category `E` together with an
indexed family of distinguished cones `(cone i)_{i : ι}` over diagrams `diagram i : J i ⥤ E`.
When `v₁ = u₁` and `v₂ = u₂`, both `E` and every index category `J i` are small categories; we
allow general universe levels for flexibility across arbitrary categories. -/
structure ProjectiveSketch where
  /-- The underlying category of the projective sketch. -/
  E : Type u₁
  /-- The category structure on `E`. -/
  [cat : Category.{v₁} E]
  /-- The indexing type for the family of distinguished cones. -/
  ι : Type w₁
  /-- The index category for the `i`-th distinguished cone. -/
  J : ι → Type u₂
  /-- The category structure on each index category `J i`. -/
  [catJ : ∀ i, Category.{v₂} (J i)]
  /-- The diagram in `E` for the `i`-th distinguished cone. -/
  diagram : (i : ι) → J i ⥤ E
  /-- The `i`-th distinguished cone in `E`. -/
  cone : (i : ι) → Cone (diagram i)

namespace ProjectiveSketch

attribute [instance] ProjectiveSketch.cat ProjectiveSketch.catJ

section ModelPredicate

variable (S : ProjectiveSketch.{v₁, v₂, u₁, u₂, w₁})
variable {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
variable {B : Type u₅} [Category.{v₅} B]

/-- The object property on `S.E ⥤ C` satisfied by functors `F` that send every distinguished cone
`S.cone i` of the projective sketch `S` to a limit cone in `C`. -/
def IsModel : ObjectProperty (S.E ⥤ C) :=
  fun F ↦ ∀ i : S.ι, Nonempty (IsLimit (F.mapCone (S.cone i)))

/-- Unfolding characterization of `ProjectiveSketch.IsModel`. -/
theorem isModel_iff (F : S.E ⥤ C) :
    S.IsModel F ↔ ∀ i : S.ι, Nonempty (IsLimit (F.mapCone (S.cone i))) :=
  Iff.rfl

variable {S} in
/-- Extracting the limit-cone nonemptiness witness at index `i` from `S.IsModel F`. -/
theorem IsModel.nonempty_isLimit {F : S.E ⥤ C} (hF : S.IsModel F) (i : S.ι) :
    Nonempty (IsLimit (F.mapCone (S.cone i))) :=
  hF i

/-- Every functor `F : S.E ⥤ C` is a model of a projective sketch with an empty cone index type
`S.ι`. -/
@[simp]
theorem isModel_of_isEmpty [IsEmpty S.ι] (F : S.E ⥤ C) : S.IsModel F :=
  fun i ↦ isEmptyElim i

variable {S} in
/-- Naturally isomorphic functors `F ≅ G` satisfy `S.IsModel` simultaneously. -/
theorem isModel_congr {F G : S.E ⥤ C} (α : F ≅ G) :
    S.IsModel F ↔ S.IsModel G :=
  forall_congr' fun _ ↦
    ⟨fun ⟨h⟩ ↦ ⟨IsLimit.mapConeEquiv α h⟩, fun ⟨h⟩ ↦ ⟨IsLimit.mapConeEquiv α.symm h⟩⟩

/-- The model predicate `S.IsModel` on `S.E ⥤ C` is closed under natural isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsModel :
    ObjectProperty.IsClosedUnderIsomorphisms (S.IsModel (C := C)) where
  of_iso α hF := (isModel_congr α).mp hF

variable {S} in
/-- Postcomposing a model `F : S.E ⥤ C` of `S` with a functor `G : C ⥤ D` that preserves the
limits of `S.diagram i ⋙ F` yields a model `F ⋙ G` of `S` in `D`. -/
theorem IsModel.comp_of_preservesLimit {F : S.E ⥤ C} (hF : S.IsModel F) (G : C ⥤ D)
    [∀ i : S.ι, PreservesLimit (S.diagram i ⋙ F) G] :
    S.IsModel (F ⋙ G) := by
  intro i
  obtain ⟨hl⟩ := hF i
  exact ⟨(isLimitOfPreserves G hl).ofIsoLimit (Functor.mapConeMapCone (S.cone i))⟩

variable {S} in
/-- If `G : C ⥤ D` reflects the limits of `S.diagram i ⋙ F` and `F ⋙ G` is a model of `S` in `D`,
then `F` is a model of `S` in `C`. -/
theorem IsModel.of_comp_of_reflectsLimit {F : S.E ⥤ C} (G : C ⥤ D)
    [∀ i : S.ι, ReflectsLimit (S.diagram i ⋙ F) G] (hFG : S.IsModel (F ⋙ G)) :
    S.IsModel F := by
  intro i
  obtain ⟨hl⟩ := hFG i
  exact ⟨isLimitOfReflects G (hl.ofIsoLimit (Functor.mapConeMapCone (S.cone i)).symm)⟩

/-- The category of models of a projective sketch `S` in `C`, realized directly as the full
subcategory `(S.IsModel (C := C)).FullSubcategory` of `S.E ⥤ C`, inheriting object and morphism
extensionality and the fully faithful forgetful inclusion `(S.IsModel (C := C)).ι`. -/
abbrev Model (S : ProjectiveSketch.{v₁, v₂, u₁, u₂, w₁}) (C : Type u₃) [Category.{v₃} C] :
    Type (max u₁ u₃ v₁ v₃) :=
  (S.IsModel (C := C)).FullSubcategory

namespace Model

/-- Choice of `CategoryTheory.Limits.IsLimit` witness for the image of the `i`-th distinguished
cone under a bundled model `M : S.Model C`. -/
noncomputable def isLimitOfIndex {S : ProjectiveSketch.{v₁, v₂, u₁, u₂, w₁}}
    (M : S.Model C) (i : S.ι) : IsLimit (M.obj.mapCone (S.cone i)) :=
  Classical.choice (M.property i)

/-- Postcomposition functor `S.Model C ⥤ S.Model D` induced by a functor `G : C ⥤ D` that
preserves limits of every cone shape `S.J i` of the sketch `S`. -/
@[expose, implicit_reducible, simps!]
def postcompose (G : C ⥤ D) [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G] :
    S.Model C ⥤ S.Model D :=
  (S.IsModel (C := D)).lift
    ((S.IsModel (C := C)).ι ⋙ (Functor.whiskeringRight S.E C D).obj G)
    (fun M ↦ M.property.comp_of_preservesLimit G)

/-- Object-level action of `postcompose S G` as functor postcomposition `M.obj ⋙ G`. -/
theorem postcompose_obj_obj (G : C ⥤ D) [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G]
    (M : S.Model C) :
    ((postcompose S G).obj M).obj = M.obj ⋙ G :=
  rfl

/-- Morphism-level action of `postcompose S G` as right whiskering
`Functor.whiskerRight f.hom G`. -/
theorem postcompose_map_hom (G : C ⥤ D) [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G]
    {M₁ M₂ : S.Model C} (f : M₁ ⟶ M₂) :
    ((postcompose S G).map f).hom = Functor.whiskerRight f.hom G :=
  rfl

variable (C) in
/-- Postcomposing models of `S` with the identity functor `𝟭 C` is naturally isomorphic to the
identity functor on `S.Model C`. -/
@[expose, simps!]
def postcomposeIdIso : postcompose S (𝟭 C) ≅ 𝟭 (S.Model C) :=
  NatIso.ofComponents (fun M ↦ (S.IsModel (C := C)).isoMk (Functor.rightUnitor M.obj))
    (fun {M₁ M₂} f ↦ (S.IsModel (C := C)).hom_ext (NatTrans.ext (funext fun X ↦ by
      simp only [ObjectProperty.FullSubcategory.comp_hom, postcompose_map_hom_app,
        NatTrans.comp_app, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        Functor.rightUnitor_hom_app, Functor.id_map]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Postcomposing models of `S` with a composite `G₁ ⋙ G₂` of limit-preserving functors is
naturally isomorphic to `postcompose S G₁ ⋙ postcompose S G₂`. -/
@[expose, simps!]
def postcomposeCompIso (G₁ : C ⥤ D) (G₂ : D ⥤ B)
    [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G₁]
    [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G₂]
    [∀ i : S.ι, PreservesLimitsOfShape (S.J i) (G₁ ⋙ G₂)] :
    postcompose S (G₁ ⋙ G₂) ≅ postcompose S G₁ ⋙ postcompose S G₂ :=
  NatIso.ofComponents
    (fun M ↦ (S.IsModel (C := B)).isoMk (Functor.associator M.obj G₁ G₂).symm)
    (fun {M₁ M₂} f ↦ (S.IsModel (C := B)).hom_ext (NatTrans.ext (funext fun X ↦ by
      simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom,
        postcompose_map_hom_app, NatTrans.comp_app, Functor.comp_map, ObjectProperty.isoMk_hom,
        ObjectProperty.homMk_hom, Iso.symm_hom, Functor.associator_inv_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)))

/-- A natural isomorphism `α : G₁ ≅ G₂` between limit-preserving functors induces a natural
isomorphism `postcompose S G₁ ≅ postcompose S G₂`. -/
@[expose, simps!]
def postcomposeIsoOfNatIso {G₁ G₂ : C ⥤ D} (α : G₁ ≅ G₂)
    [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G₁]
    [∀ i : S.ι, PreservesLimitsOfShape (S.J i) G₂] :
    postcompose S G₁ ≅ postcompose S G₂ :=
  NatIso.ofComponents (fun M ↦ (S.IsModel (C := D)).isoMk (Functor.isoWhiskerLeft M.obj α))
    (fun {M₁ M₂} f ↦ (S.IsModel (C := D)).hom_ext (NatTrans.ext (funext fun X ↦ by
      simp only [ObjectProperty.FullSubcategory.comp_hom, postcompose_map_hom_app,
        NatTrans.comp_app, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
      exact α.hom.naturality (f.hom.app X))))

/-- An equivalence of target categories `e : C ≌ D` induces an equivalence of model categories
`S.Model C ≌ S.Model D`. -/
noncomputable def postcomposeEquiv (e : C ≌ D) : S.Model C ≌ S.Model D :=
  let : ∀ i : S.ι, PreservesLimitsOfShape (S.J i) e.functor := fun _ ↦ inferInstance
  let : ∀ i : S.ι, PreservesLimitsOfShape (S.J i) e.inverse := fun _ ↦ inferInstance
  let : ∀ i : S.ι, PreservesLimitsOfShape (S.J i) (e.functor ⋙ e.inverse) :=
    fun _ ↦ inferInstance
  let : ∀ i : S.ι, PreservesLimitsOfShape (S.J i) (e.inverse ⋙ e.functor) :=
    fun _ ↦ inferInstance
  { functor := postcompose S e.functor
    inverse := postcompose S e.inverse
    unitIso := (postcomposeIdIso S C).symm ≪≫
      postcomposeIsoOfNatIso S e.unitIso ≪≫ postcomposeCompIso S e.functor e.inverse
    counitIso := (postcomposeCompIso S e.inverse e.functor).symm ≪≫
      postcomposeIsoOfNatIso S e.counitIso ≪≫ postcomposeIdIso S D
    functor_unitIso_comp M := by
      apply (S.IsModel (C := D)).hom_ext
      ext X
      simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app,
        ObjectProperty.FullSubcategory.comp_hom, Iso.trans_hom, Iso.symm_hom,
        postcomposeIdIso_inv_app_hom_app, postcomposeIsoOfNatIso_hom_app_hom_app,
        postcomposeCompIso_hom_app_hom_app, postcompose_map_hom_app,
        postcomposeCompIso_inv_app_hom_app, postcomposeIdIso_hom_app_hom_app,
        postcompose_obj_obj, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
        Category.id_comp, Category.comp_id]
      exact e.functor_unitIso_comp (M.obj.obj X) }

/-- Object-level action of `(postcomposeEquiv S e).functor` as postcomposition with
`e.functor`. -/
@[simp]
theorem postcomposeEquiv_functor_obj_obj (e : C ≌ D) (M : S.Model C) :
    ((postcomposeEquiv S e).functor.obj M).obj = M.obj ⋙ e.functor := by
  unfold postcomposeEquiv
  rfl

/-- Object-level action of `(postcomposeEquiv S e).inverse` as postcomposition with
`e.inverse`. -/
@[simp]
theorem postcomposeEquiv_inverse_obj_obj (e : C ≌ D) (M : S.Model D) :
    ((postcomposeEquiv S e).inverse.obj M).obj = M.obj ⋙ e.inverse := by
  unfold postcomposeEquiv
  rfl

end Model

end ModelPredicate

section ConeFreeAndBinaryProduct

universe u₆

/-- The cone-free projective sketch associated to a category `E`, having an empty indexing type
`PEmpty` of distinguished cones. -/
@[expose, simps]
def empty (E : Type u₁) [Category.{v₁} E] : ProjectiveSketch.{v₁, 0, u₁, 0, 0} where
  E := E
  ι := PEmpty
  J i := i.elim
  catJ i := i.elim
  diagram i := i.elim
  cone i := i.elim

/-- Every functor `F : E ⥤ C` is a model of the cone-free projective sketch `empty E`. -/
theorem isModel_empty (E : Type u₁) [Category.{v₁} E] {C : Type u₂} [Category.{v₂} C]
    (F : E ⥤ C) : (empty E).IsModel F :=
  fun i ↦ i.elim

/-- The inverse functor `(E ⥤ C) ⥤ (empty E).Model C` equipping every functor with the vacuous
limit-preservation proof for the empty family of cones. -/
@[expose, simps!]
def emptyModelInverse (E : Type u₁) [Category.{v₁} E] (C : Type u₂) [Category.{v₂} C] :
    (E ⥤ C) ⥤ (empty E).Model C :=
  ((empty E).IsModel (C := C)).lift (𝟭 (E ⥤ C)) (isModel_empty E)

/-- For the projective sketch `empty E` with an empty family of distinguished cones, the category
of models `(empty E).Model C` is canonically equivalent to the functor category `E ⥤ C` via the
forgetful inclusion `ObjectProperty.ι`. -/
@[expose, simps]
def emptyModelEquiv (E : Type u₁) [Category.{v₁} E] (C : Type u₂) [Category.{v₂} C] :
    (empty E).Model C ≌ (E ⥤ C) where
  functor := ((empty E).IsModel (C := C)).ι
  inverse := emptyModelInverse E C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp M := NatTrans.ext (funext fun X ↦ Category.id_comp (𝟙 (M.obj.obj X)))

/-- The distinguished binary-product cone in `WidePushoutShape Bool` with apex `none` and
projection legs `WidePushoutShape.Hom.init b : none ⟶ some b` over the discrete two-object
diagram `Discrete.functor some`. -/
@[expose, simps]
def binaryProductCone :
    Cone (Discrete.functor (C := WidePushoutShape Bool) some) where
  pt := (none : WidePushoutShape Bool)
  π :=
    { app := fun ⟨b⟩ ↦ WidePushoutShape.Hom.init b
      naturality := fun ⟨b₁⟩ ⟨b₂⟩ f ↦ by
        rcases Discrete.eq_of_hom f with rfl
        simp only [Discrete.functor_obj_eq_as, Discrete.functor_map_id, Category.id_comp,
          Category.comp_id] }

/-- A concrete projective sketch on `WidePushoutShape Bool` with a single distinguished cone
(`ι = PUnit`) over the discrete two-object category `Discrete Bool` specifying that the apex
`none` is the binary product of `some false` and `some true`. -/
@[expose, simps]
def binaryProductSketch : ProjectiveSketch.{0, 0, 0, 0, 0} where
  E := WidePushoutShape Bool
  ι := PUnit.{1}
  J _ := Discrete Bool
  diagram _ := Discrete.functor (C := WidePushoutShape Bool) some
  cone _ := binaryProductCone

/-- The concrete functor `WidePushoutShape Bool ⥤ Type` sending the apex `none` to `Bool × Bool`,
both factors `some false` and `some true` to `Bool`, and the two span legs to `Prod.fst` and
`Prod.snd`. -/
@[expose, simps!]
def binaryProductFunctor : WidePushoutShape Bool ⥤ Type :=
  WidePushoutShape.wideSpan (Bool × Bool) (Function.const Bool Bool)
    (fun b ↦ Bool.casesOn b (↾Prod.fst) (↾Prod.snd))

/-- The image of `binaryProductCone` under `binaryProductFunctor` is a limit binary-product cone
in `Type`. -/
def isLimitBinaryProductFunctor :
    IsLimit (binaryProductFunctor.mapCone binaryProductCone) where
  lift s := ↾fun x ↦ (s.π.app ⟨false⟩ x, s.π.app ⟨true⟩ x)
  fac s := fun ⟨b⟩ ↦ by
    ext x
    cases b <;> rfl
  uniq s m hm := by
    ext x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (hm ⟨false⟩) x
    · exact ConcreteCategory.congr_hom (hm ⟨true⟩) x

/-- Positive construction showing that `binaryProductFunctor` is a model of `binaryProductSketch`
in `Type`. -/
theorem isModel_binaryProductSketch_binaryProductFunctor :
    binaryProductSketch.IsModel binaryProductFunctor :=
  fun u ↦ by
    cases u
    exact ⟨isLimitBinaryProductFunctor⟩

/-- Bundled model of `binaryProductSketch` in `Type` given by `binaryProductFunctor`. -/
@[expose, simps]
def binaryProductModel : binaryProductSketch.Model Type where
  obj := binaryProductFunctor
  property := isModel_binaryProductSketch_binaryProductFunctor

/-- The constant functor at any nontrivial type `α : Type u₆` is not a model of
`binaryProductSketch`, because any two distinct elements `a ≠ b` give a cone over
`Discrete.functor some` that cannot factor through the diagonal `(id, id)`. -/
theorem not_isModel_binaryProductSketch_const (α : Type u₆) [Nontrivial α] :
    ¬ binaryProductSketch.IsModel ((Functor.const (WidePushoutShape Bool)).obj α) := by
  intro h
  obtain ⟨hl⟩ := h PUnit.unit
  change IsLimit (((Functor.const (WidePushoutShape Bool)).obj α).mapCone binaryProductCone) at hl
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let s : Cone (Discrete.functor (C := WidePushoutShape Bool) some ⋙
      (Functor.const (WidePushoutShape Bool)).obj α) :=
    { pt := PUnit.{u₆ + 1}
      π :=
        { app := fun ⟨c⟩ ↦ ↾fun _ ↦ Bool.casesOn c a b
          naturality := fun ⟨c₁⟩ ⟨c₂⟩ f ↦ by
            rcases Discrete.eq_of_hom f with rfl
            simp only [Functor.comp_obj, Functor.const_obj_obj, Discrete.functor_map_id,
              Category.comp_id, Category.id_comp] } }
  have ha := ConcreteCategory.congr_hom (hl.fac s ⟨false⟩) PUnit.unit
  have hb := ConcreteCategory.congr_hom (hl.fac s ⟨true⟩) PUnit.unit
  have heq : a = b := by
    calc
      a = s.π.app ⟨false⟩ PUnit.unit := rfl
      _ = (hl.lift s ≫ ((Functor.const (WidePushoutShape Bool)).obj α).map
          (binaryProductCone.π.app ⟨false⟩)) PUnit.unit := ha.symm
      _ = hl.lift s PUnit.unit := rfl
      _ = (hl.lift s ≫ ((Functor.const (WidePushoutShape Bool)).obj α).map
          (binaryProductCone.π.app ⟨true⟩)) PUnit.unit := rfl
      _ = s.π.app ⟨true⟩ PUnit.unit := hb
      _ = b := rfl
  exact hab heq

/-- Negative non-model result for `binaryProductSketch`: the constant functor at `Bool` is not a
model of `binaryProductSketch`. -/
theorem not_isModel_binaryProductSketch_const_bool :
    ¬ binaryProductSketch.IsModel ((Functor.const (WidePushoutShape Bool)).obj Bool) :=
  not_isModel_binaryProductSketch_const Bool

/-- Existence of a `Type`-valued model of `binaryProductSketch` taking nontrivial values at every
object. -/
theorem exists_isModel :
    ∃ F : binaryProductSketch.E ⥤ Type,
      (∀ X, Nontrivial (F.obj X)) ∧ binaryProductSketch.IsModel F :=
  ⟨binaryProductFunctor,
    fun X ↦ by
      cases X with
      | none => exact inferInstanceAs (Nontrivial (Bool × Bool))
      | some _ => exact inferInstanceAs (Nontrivial Bool),
    isModel_binaryProductSketch_binaryProductFunctor⟩

/-- Existence of a `Type`-valued functor taking nontrivial values at every object that fails to be
a model of `binaryProductSketch`. -/
theorem exists_not_isModel :
    ∃ F : binaryProductSketch.E ⥤ Type,
      (∀ X, Nontrivial (F.obj X)) ∧ ¬ binaryProductSketch.IsModel F :=
  ⟨(Functor.const (WidePushoutShape Bool)).obj Bool,
    fun _ ↦ inferInstanceAs (Nontrivial Bool),
    not_isModel_binaryProductSketch_const_bool⟩

end ConeFreeAndBinaryProduct

end ProjectiveSketch

end PaperLib.CategoryTheory.Limits
