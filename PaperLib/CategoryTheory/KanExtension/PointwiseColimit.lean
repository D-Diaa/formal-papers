/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Accessible.BinaryRelation
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Subfunctor.Basic

import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Pointwise Colimit Presentation and Subfunctor Saturation for Left Kan Extensions

Develops the pointwise colimit API for left Kan extensions, subfunctor and subobject saturation
criteria for `Type u`-valued left Kan extensions, colimit restriction along dense and finitely
presentable subcategories for filtered-colimit-preserving functors, and concrete positive and
negative witnesses in `Type u` and `BinaryRel.{u}`. All declarations are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.Functor.lanCoconeIn`, `CategoryTheory.Functor.lanMap`,
  `CategoryTheory.Functor.lanCocone`, `CategoryTheory.Functor.isColimitLanCocone`,
  `CategoryTheory.Functor.lanDesc`: pointwise colimit cocone injections, functorial action on
  natural transformations, and universal mediating morphism out of `(L.leftKanExtension F).obj Y`.
* `CategoryTheory.Functor.isPointwiseLeftKanExtensionRestrictOfIsDense`,
  `CategoryTheory.Functor.natTransExtendOfIsDense`: natural transformation extension and pointwise
  left Kan extension recovery along a dense functor with filtered, essentially small comma
  categories.
* `CategoryTheory.Functor.lanRestrictComparison`,
  `CategoryTheory.Functor.lanRestrictFinitelyPresentableIso`,
  `CategoryTheory.Functor.lanObjIsoColimitFinitelyPresentable`: restriction comparison and
  pointwise colimit isomorphism for left Kan extensions along finitely presentable objects.

## Main results

* `CategoryTheory.Functor.hasPointwiseLeftKanExtensionAt_of_essentiallySmall`,
  `CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_essentiallySmall`,
  `CategoryTheory.Functor.hasLeftKanExtension_of_essentiallySmall`: existence of pointwise left Kan
  extensions out of essentially `w`-small categories into `{w, w}`-cocomplete targets.
* `CategoryTheory.Functor.exists_lanCoconeIn_eq`,
  `CategoryTheory.Functor.lanCoconeIn_eq_iff_of_isFiltered`,
  `CategoryTheory.Functor.subfunctor_eq_top_of_leftKanExtension`,
  `CategoryTheory.Functor.eq_top_of_closed_under_leftKanExtension`,
  `CategoryTheory.Functor.subfunctor_eq_top_of_leftKanExtension_finitelyPresentable`: joint
  surjectivity, filtered equality criterion, and full-subfunctor saturation in `Type u`.
* `CategoryTheory.Functor.isIso_lanRestrictComparison_of_isDense`,
  `CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_finitelyPresentable`,
  `CategoryTheory.Functor.lan_eq_lan_restrict_finitelyPresentable`,
  `CategoryTheory.Functor.lan_comp_lan_restrict_iso_of_preservesFilteredColimits`: existence and
  restriction invariance of left Kan extensions for filtered-colimit-preserving functors on
  finitely accessible categories.
* `CategoryTheory.Functor.not_lan_comp_pi₁_iso`: failure of `BinaryRel.pi₁` to commute with left
  Kan extensions despite being a left adjoint.

## References

* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994]
  (1994), Cambridge University Press, Ch. 1, doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2,
  MR1294136.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 2, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 6, ISBN
  048680903X.
-/

public section

namespace CategoryTheory.Functor

open Category Limits
open PaperLib.CategoryTheory (BinaryRel)

universe w v₀ v₁ v₂ v₃ u u₀ u₁ u₂ u₃

/-! ### 1. Pointwise Colimit Presentation and Cocone API -/

section PointwiseColimitAPI

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H]

/-- If `C` is essentially `w`-small, `D` is locally `w`-small, and `H` has `{w, w}`-colimits,
then any `F : C ⥤ H` has a pointwise left Kan extension along `L : C ⥤ D` at `Y : D`. -/
theorem hasPointwiseLeftKanExtensionAt_of_essentiallySmall
    [EssentiallySmall.{w} C] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H) (Y : D) :
    L.HasPointwiseLeftKanExtensionAt F Y := by
  have : HasColimitsOfShape (CostructuredArrow L Y) H :=
    hasColimitsOfShape_of_equivalence (equivSmallModel.{w} (CostructuredArrow L Y)).symm
  dsimp [HasPointwiseLeftKanExtensionAt]
  infer_instance

/-- If `C` is essentially `w`-small, `D` is locally `w`-small, and `H` has `{w, w}`-colimits,
then any `F : C ⥤ H` has a pointwise left Kan extension along `L : C ⥤ D`. -/
theorem hasPointwiseLeftKanExtension_of_essentiallySmall
    [EssentiallySmall.{w} C] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H) :
    L.HasPointwiseLeftKanExtension F :=
  fun Y ↦ hasPointwiseLeftKanExtensionAt_of_essentiallySmall L F Y

/-- If `C` is essentially `w`-small, `D` is locally `w`-small, and `H` has `{w, w}`-colimits,
then any `F : C ⥤ H` has a left Kan extension along `L : C ⥤ D`. -/
theorem hasLeftKanExtension_of_essentiallySmall
    [EssentiallySmall.{w} C] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H) :
    L.HasLeftKanExtension F := by
  have := hasPointwiseLeftKanExtension_of_essentiallySmall.{w} L F
  infer_instance

/-- Canonical cocone injection `F.obj X ⟶ (L.leftKanExtension F).obj Y` associated to a morphism
`f : L.obj X ⟶ Y` in `D`. -/
@[expose] noncomputable def lanCoconeIn (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F]
    (Y : D) (X : C) (f : L.obj X ⟶ Y) : F.obj X ⟶ (L.leftKanExtension F).obj Y :=
  (L.leftKanExtensionUnit F).app X ≫ (L.leftKanExtension F).map f

/-- Definitional unfolding of `lanCoconeIn`. -/
theorem lanCoconeIn_def (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F]
    (Y : D) (X : C) (f : L.obj X ⟶ Y) :
    lanCoconeIn L F Y X f = (L.leftKanExtensionUnit F).app X ≫ (L.leftKanExtension F).map f :=
  rfl

@[simp]
theorem lanCoconeIn_id (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F] (X : C) :
    lanCoconeIn L F (L.obj X) X (𝟙 (L.obj X)) = (L.leftKanExtensionUnit F).app X := by
  simp [lanCoconeIn]

@[reassoc (attr := simp)]
theorem lanCoconeIn_w (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F]
    (Y : D) {X' X : C} (g : X' ⟶ X) (f : L.obj X ⟶ Y) :
    F.map g ≫ lanCoconeIn L F Y X f = lanCoconeIn L F Y X' (L.map g ≫ f) := by
  simp [lanCoconeIn, NatTrans.naturality_assoc]

@[reassoc (attr := simp)]
theorem lanCoconeIn_naturality (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F]
    {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) (X : C) (f : L.obj X ⟶ Y₁) :
    lanCoconeIn L F Y₁ X f ≫ (L.leftKanExtension F).map g = lanCoconeIn L F Y₂ X (f ≫ g) := by
  simp [lanCoconeIn]

@[simp]
theorem lanCoconeIn_apply (L : C ⥤ D) (F : C ⥤ Type u) [HasLeftKanExtension L F]
    (Y : D) (X : C) (f : L.obj X ⟶ Y) (w : F.obj X) :
    lanCoconeIn L F Y X f w = (L.leftKanExtension F).map f ((L.leftKanExtensionUnit F).app X w) :=
  rfl

/-- Functorial action of `L.leftKanExtension` on a natural transformation `φ : F₁ ⟶ F₂`. -/
@[expose] noncomputable def lanMap (L : C ⥤ D) {F₁ F₂ : C ⥤ H}
    [HasLeftKanExtension L F₁] [HasLeftKanExtension L F₂] (φ : F₁ ⟶ F₂) :
    L.leftKanExtension F₁ ⟶ L.leftKanExtension F₂ :=
  descOfIsLeftKanExtension (L.leftKanExtension F₁) (L.leftKanExtensionUnit F₁)
    (L.leftKanExtension F₂) (φ ≫ L.leftKanExtensionUnit F₂)

/-- Definitional unfolding of `lanMap`. -/
theorem lanMap_def (L : C ⥤ D) {F₁ F₂ : C ⥤ H}
    [HasLeftKanExtension L F₁] [HasLeftKanExtension L F₂] (φ : F₁ ⟶ F₂) :
    lanMap L φ = descOfIsLeftKanExtension (L.leftKanExtension F₁) (L.leftKanExtensionUnit F₁)
      (L.leftKanExtension F₂) (φ ≫ L.leftKanExtensionUnit F₂) :=
  rfl

@[simp]
theorem lanMap_id (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F] :
    lanMap L (𝟙 F) = 𝟙 (L.leftKanExtension F) := by
  apply leftKanExtension_hom_ext
  simp [lanMap]

@[simp]
theorem lanMap_comp (L : C ⥤ D) {F₁ F₂ F₃ : C ⥤ H}
    [HasLeftKanExtension L F₁] [HasLeftKanExtension L F₂] [HasLeftKanExtension L F₃]
    (φ : F₁ ⟶ F₂) (ψ : F₂ ⟶ F₃) :
    lanMap L (φ ≫ ψ) = lanMap L φ ≫ lanMap L ψ := by
  apply leftKanExtension_hom_ext
  simp [lanMap]

/-- Agreement of `lanMap` with `L.lan.map` when all functors `C ⥤ H` have left Kan extensions. -/
theorem lanMap_eq_lan_map (L : C ⥤ D) [∀ G : C ⥤ H, HasLeftKanExtension L G]
    {F₁ F₂ : C ⥤ H} (φ : F₁ ⟶ F₂) :
    lanMap L φ = L.lan.map φ :=
  rfl

@[reassoc (attr := simp)]
theorem lanMap_comp_lanCoconeIn (L : C ⥤ D) {F₁ F₂ : C ⥤ H}
    [HasLeftKanExtension L F₁] [HasLeftKanExtension L F₂] (φ : F₁ ⟶ F₂)
    (Y : D) (X : C) (f : L.obj X ⟶ Y) :
    lanCoconeIn L F₁ Y X f ≫ (lanMap L φ).app Y = φ.app X ≫ lanCoconeIn L F₂ Y X f := by
  simp [lanCoconeIn, lanMap, NatTrans.naturality]

@[simp, reassoc]
theorem lan_map_comp_lanCoconeIn (L : C ⥤ D) [∀ G : C ⥤ H, HasLeftKanExtension L G]
    {F₁ F₂ : C ⥤ H} (φ : F₁ ⟶ F₂) (Y : D) (X : C) (f : L.obj X ⟶ Y) :
    lanCoconeIn L F₁ Y X f ≫ (L.lan.map φ).app Y = φ.app X ≫ lanCoconeIn L F₂ Y X f :=
  lanMap_comp_lanCoconeIn L φ Y X f

/-- The pointwise cocone over `CostructuredArrow.proj L Y ⋙ F` with vertex
`(L.leftKanExtension F).obj Y`. -/
@[expose] noncomputable def lanCocone (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F]
    (Y : D) : Cocone (CostructuredArrow.proj L Y ⋙ F) :=
  (LeftExtension.mk _ (L.leftKanExtensionUnit F)).coconeAt Y

/-- Definitional unfolding of `lanCocone`. -/
theorem lanCocone_def (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F] (Y : D) :
    lanCocone L F Y = (LeftExtension.mk _ (L.leftKanExtensionUnit F)).coconeAt Y :=
  rfl

@[simp]
theorem lanCocone_pt (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F] (Y : D) :
    (lanCocone L F Y).pt = (L.leftKanExtension F).obj Y :=
  rfl

@[simp]
theorem lanCocone_ι_app (L : C ⥤ D) (F : C ⥤ H) [HasLeftKanExtension L F]
    (Y : D) (g : CostructuredArrow L Y) :
    (lanCocone L F Y).ι.app g = lanCoconeIn L F Y g.left g.hom :=
  rfl

/-- Witness that `lanCocone L F Y` is a colimit cocone whenever `F` admits a pointwise left Kan
extension along `L`. -/
@[expose] noncomputable def isColimitLanCocone (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) :
    IsColimit (lanCocone L F Y) :=
  isPointwiseLeftKanExtensionLeftKanExtensionUnit L F Y

/-- Definitional unfolding of `isColimitLanCocone`. -/
theorem isColimitLanCocone_def (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) :
    isColimitLanCocone L F Y = isPointwiseLeftKanExtensionLeftKanExtensionUnit L F Y :=
  rfl

/-- Universal mediating morphism out of `(L.leftKanExtension F).obj Y` induced by a compatible
family of morphisms `s X f : F.obj X ⟶ Z` indexed by `f : L.obj X ⟶ Y`. -/
@[expose] noncomputable def lanDesc (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) {Z : H}
    (s : ∀ (X : C), (L.obj X ⟶ Y) → (F.obj X ⟶ Z))
    (hs : ∀ {X' X : C} (g : X' ⟶ X) (f : L.obj X ⟶ Y),
      F.map g ≫ s X f = s X' (L.map g ≫ f)) :
    (L.leftKanExtension F).obj Y ⟶ Z :=
  (isColimitLanCocone L F Y).desc
    { pt := Z
      ι :=
        { app := fun g ↦ s g.left g.hom
          naturality := fun g₁ g₂ φ ↦ by
            dsimp
            rw [← CostructuredArrow.w φ, comp_id]
            exact hs φ.left g₂.hom } }

/-- Definitional unfolding of `lanDesc`. -/
theorem lanDesc_def (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) {Z : H}
    (s : ∀ (X : C), (L.obj X ⟶ Y) → (F.obj X ⟶ Z))
    (hs : ∀ {X' X : C} (g : X' ⟶ X) (f : L.obj X ⟶ Y),
      F.map g ≫ s X f = s X' (L.map g ≫ f)) :
    lanDesc L F Y s hs = (isColimitLanCocone L F Y).desc
      { pt := Z
        ι :=
          { app := fun g ↦ s g.left g.hom
            naturality := fun g₁ g₂ φ ↦ by
              dsimp
              rw [← CostructuredArrow.w φ, comp_id]
              exact hs φ.left g₂.hom } } :=
  rfl

@[reassoc (attr := simp)]
theorem lanCoconeIn_comp_lanDesc (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) {Z : H}
    (s : ∀ (X : C), (L.obj X ⟶ Y) → (F.obj X ⟶ Z))
    (hs : ∀ {X' X : C} (g : X' ⟶ X) (f : L.obj X ⟶ Y),
      F.map g ≫ s X f = s X' (L.map g ≫ f))
    (X : C) (f : L.obj X ⟶ Y) :
    lanCoconeIn L F Y X f ≫ lanDesc L F Y s hs = s X f :=
  (isColimitLanCocone L F Y).fac _ (CostructuredArrow.mk f)

/-- Uniqueness of the mediating morphism out of `(L.leftKanExtension F).obj Y`. -/
theorem lanDesc_uniq (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) {Z : H}
    (s : ∀ (X : C), (L.obj X ⟶ Y) → (F.obj X ⟶ Z))
    (hs : ∀ {X' X : C} (g : X' ⟶ X) (f : L.obj X ⟶ Y),
      F.map g ≫ s X f = s X' (L.map g ≫ f))
    (m : (L.leftKanExtension F).obj Y ⟶ Z)
    (hm : ∀ (X : C) (f : L.obj X ⟶ Y), lanCoconeIn L F Y X f ≫ m = s X f) :
    m = lanDesc L F Y s hs := by
  apply (isColimitLanCocone L F Y).hom_ext
  intro g
  rw [lanCocone_ι_app]
  dsimp
  rw [hm, lanCoconeIn_comp_lanDesc]

/-- Joint epimorphicity of the canonical cocone injections `lanCoconeIn L F Y X f`. -/
theorem lan_hom_ext (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F] (Y : D) {Z : H}
    {m₁ m₂ : (L.leftKanExtension F).obj Y ⟶ Z}
    (hm : ∀ (X : C) (f : L.obj X ⟶ Y), lanCoconeIn L F Y X f ≫ m₁ = lanCoconeIn L F Y X f ≫ m₂) :
    m₁ = m₂ := by
  apply (isColimitLanCocone L F Y).hom_ext
  intro g
  rw [lanCocone_ι_app]
  exact hm g.left g.hom

@[reassoc (attr := simp)]
theorem lanCoconeIn_comp_leftKanExtensionObjIsoColimit_hom (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (Y : D) (X : C) (f : L.obj X ⟶ Y) :
    lanCoconeIn L F Y X f ≫ (L.leftKanExtensionObjIsoColimit F Y).hom =
      colimit.ι (CostructuredArrow.proj L Y ⋙ F) (CostructuredArrow.mk f) := by
  simpa [lanCoconeIn] using L.ι_leftKanExtensionObjIsoColimit_hom F Y (CostructuredArrow.mk f)

@[reassoc]
theorem ι_leftKanExtensionObjIsoColimit_inv_eq_lanCoconeIn (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (Y : D) (X : C) (f : L.obj X ⟶ Y) :
    colimit.ι (CostructuredArrow.proj L Y ⋙ F) (CostructuredArrow.mk f) ≫
      (L.leftKanExtensionObjIsoColimit F Y).inv = lanCoconeIn L F Y X f := by
  simp [lanCoconeIn]

end PointwiseColimitAPI

/-! ### 2. Element Characterization and Subfunctor Saturation in `Type u` -/

section SubfunctorSaturation

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Joint surjectivity of `lanCoconeIn` for `Type u`-valued pointwise left Kan extensions. -/
theorem exists_lanCoconeIn_eq (L : C ⥤ D) (F : C ⥤ Type u)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (Y : D) (z : (L.leftKanExtension F).obj Y) :
    ∃ (X : C) (f : L.obj X ⟶ Y) (w : F.obj X), lanCoconeIn L F Y X f w = z := by
  obtain ⟨g, w, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitLanCocone L F Y) z
  exact ⟨g.left, g.hom, w, rfl⟩

/-- Every element of `(L.leftKanExtension F).obj Y` is of the form
`(L.leftKanExtension F).map f ((L.leftKanExtensionUnit F).app X w)` for some `X : C`,
`f : L.obj X ⟶ Y`, and `w : F.obj X`. -/
theorem exists_leftKanExtension_map_unit_eq (L : C ⥤ D) (F : C ⥤ Type u)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (Y : D) (z : (L.leftKanExtension F).obj Y) :
    ∃ (X : C) (f : L.obj X ⟶ Y) (w : F.obj X),
      (L.leftKanExtension F).map f ((L.leftKanExtensionUnit F).app X w) = z :=
  exists_lanCoconeIn_eq L F Y z

/-- Equality criterion for elements in `(L.leftKanExtension F).obj Y` when
`CostructuredArrow L Y` is filtered. -/
theorem lanCoconeIn_eq_iff_of_isFiltered (L : C ⥤ D) (F : C ⥤ Type u)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (Y : D) [IsFiltered (CostructuredArrow L Y)]
    (g₁ g₂ : CostructuredArrow L Y) (w₁ : F.obj g₁.left) (w₂ : F.obj g₂.left) :
    lanCoconeIn L F Y g₁.left g₁.hom w₁ = lanCoconeIn L F Y g₂.left g₂.hom w₂ ↔
      ∃ (g₃ : CostructuredArrow L Y) (φ₁ : g₁ ⟶ g₃) (φ₂ : g₂ ⟶ g₃),
        F.map φ₁.left w₁ = F.map φ₂.left w₂ :=
  Types.FilteredColimit.isColimit_eq_iff _ (isColimitLanCocone L F Y)

/-- A subfunctor `S : Subfunctor (L.leftKanExtension F)` of a `Type u`-valued pointwise left Kan
extension that contains the image of every unit component `(L.leftKanExtensionUnit F).app X`
equals `⊤`. -/
theorem subfunctor_eq_top_of_leftKanExtension (L : C ⥤ D) (F : C ⥤ Type u)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (S : Subfunctor (L.leftKanExtension F))
    (hS : ∀ (X : C) (y : F.obj X), (L.leftKanExtensionUnit F).app X y ∈ S.obj (L.obj X)) :
    S = ⊤ := by
  ext Y z
  simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
  obtain ⟨X, f, w, rfl⟩ := exists_leftKanExtension_map_unit_eq L F Y z
  exact S.map f (hS X w)

/-- A family of subsets `S Y ⊆ (L.leftKanExtension F).obj Y` closed under the action of
`(L.leftKanExtension F).map g` for all morphisms `g` in `D` and containing the image of every unit
component `(L.leftKanExtensionUnit F).app X` is fiberwise universal. -/
theorem eq_top_of_closed_under_leftKanExtension (L : C ⥤ D) (F : C ⥤ Type u)
    [HasLeftKanExtension L F] [HasPointwiseLeftKanExtension L F]
    (S : ∀ Y : D, Set ((L.leftKanExtension F).obj Y))
    (hmap : ∀ {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) {z : (L.leftKanExtension F).obj Y₁},
      z ∈ S Y₁ → (L.leftKanExtension F).map g z ∈ S Y₂)
    (hunit : ∀ (X : C) (y : F.obj X), (L.leftKanExtensionUnit F).app X y ∈ S (L.obj X)) :
    ∀ Y : D, S Y = Set.univ := by
  let S' : Subfunctor (L.leftKanExtension F) :=
    { obj := S
      map := fun g _ hz ↦ hmap g hz }
  have htop : S' = ⊤ := subfunctor_eq_top_of_leftKanExtension L F S' hunit
  intro Y
  exact congrArg (fun T : Subfunctor (L.leftKanExtension F) ↦ T.obj Y) htop

/-- Element representation for `Type u`-valued left Kan extensions out of the full subcategory of
finitely presentable objects of a finitely accessible category. -/
theorem exists_leftKanExtension_map_unit_eq_finitelyPresentable
    {A : Type u₁} [Category.{v₁} A] [IsFinitelyAccessibleCategory.{u} A]
    [LocallySmall.{u} D]
    (L : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory ⥤ D)
    (F : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory ⥤ Type u)
    (Y : D)
    (z : (have := hasLeftKanExtension_of_essentiallySmall.{u} L F
      (L.leftKanExtension F).obj Y)) :
    have := hasLeftKanExtension_of_essentiallySmall.{u} L F
    ∃ (X : A) (hX : IsFinitelyPresentable.{u} X) (f : L.obj ⟨X, hX⟩ ⟶ Y)
      (w : F.obj ⟨X, hX⟩),
      (L.leftKanExtension F).map f ((L.leftKanExtensionUnit F).app ⟨X, hX⟩ w) = z := by
  have := hasPointwiseLeftKanExtension_of_essentiallySmall.{u} L F
  have := hasLeftKanExtension_of_essentiallySmall.{u} L F
  obtain ⟨⟨X, hX⟩, f, w, rfl⟩ := exists_leftKanExtension_map_unit_eq L F Y z
  exact ⟨X, hX, f, w, rfl⟩

/-- Subfunctor saturation criterion for `Type u`-valued left Kan extensions out of the full
subcategory of finitely presentable objects of a finitely accessible category. -/
theorem subfunctor_eq_top_of_leftKanExtension_finitelyPresentable
    {A : Type u₁} [Category.{v₁} A] [IsFinitelyAccessibleCategory.{u} A]
    [LocallySmall.{u} D]
    (L : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory ⥤ D)
    (F : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory ⥤ Type u)
    (S : have := hasLeftKanExtension_of_essentiallySmall.{u} L F
      Subfunctor (L.leftKanExtension F))
    (hS : have := hasLeftKanExtension_of_essentiallySmall.{u} L F
      ∀ (X : A) (hX : IsFinitelyPresentable.{u} X) (y : F.obj ⟨X, hX⟩),
      (L.leftKanExtensionUnit F).app ⟨X, hX⟩ y ∈ S.obj (L.obj ⟨X, hX⟩)) :
    S = ⊤ := by
  have := hasPointwiseLeftKanExtension_of_essentiallySmall.{u} L F
  have := hasLeftKanExtension_of_essentiallySmall.{u} L F
  exact subfunctor_eq_top_of_leftKanExtension L F S fun ⟨X, hX⟩ y ↦ hS X hX y

end SubfunctorSaturation

/-! ### 3. Restriction Along Dense and Finitely Presentable Subcategories -/

section DenseAndFinitelyPresentableRestriction

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] {H : Type u₃} [Category.{v₃} H]

/-- Any functor `G : C ⥤ H` preserving `{w, w}`-filtered colimits is a pointwise left Kan
extension of its restriction `ι ⋙ G` along a dense functor `ι : C₀ ⥤ C` whose costructured arrow
categories are filtered and essentially `w`-small. -/
@[expose] noncomputable def isPointwiseLeftKanExtensionRestrictOfIsDense
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (G : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} G] :
    (LeftExtension.mk G (𝟙 (ι ⋙ G))).IsPointwiseLeftKanExtension := fun X ↦ by
  let e := equivSmallModel.{w} (CostructuredArrow ι X)
  have : IsFiltered (SmallModel.{w} (CostructuredArrow ι X)) := IsFiltered.of_equivalence e
  have := preservesColimitsOfShape_of_equiv e.symm G
  let c₀ := (LeftExtension.mk (𝟭 C) ι.rightUnitor.inv).coconeAt X
  have hc₀ : IsColimit c₀ := ι.denseAt X
  refine IsColimit.ofIsoColimit (isColimitOfPreserves G hc₀) (Cocone.ext (Iso.refl _) fun j ↦ ?_)
  simp [c₀]

/-- Any functor `G : C ⥤ H` preserving `{w, w}`-filtered colimits is a left Kan extension of its
restriction `ι ⋙ G` along a dense functor `ι : C₀ ⥤ C` whose costructured arrow categories are
filtered and essentially `w`-small. -/
theorem isLeftKanExtension_restrict_of_isDense
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (G : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} G] :
    G.IsLeftKanExtension (𝟙 (ι ⋙ G)) :=
  (isPointwiseLeftKanExtensionRestrictOfIsDense.{w} ι G).isLeftKanExtension

/-- Extension of a natural transformation `β : ι ⋙ F ⟶ ι ⋙ M` along a dense functor `ι : C₀ ⥤ C`
when `F` preserves `{w, w}`-filtered colimits. -/
@[expose] noncomputable def natTransExtendOfIsDense
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (F M : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F]
    (β : ι ⋙ F ⟶ ι ⋙ M) : F ⟶ M :=
  have := isLeftKanExtension_restrict_of_isDense.{w} ι F
  descOfIsLeftKanExtension F (𝟙 (ι ⋙ F)) M β

/-- Definitional unfolding of `natTransExtendOfIsDense`. -/
theorem natTransExtendOfIsDense_def
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (F M : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F]
    (β : ι ⋙ F ⟶ ι ⋙ M) :
    natTransExtendOfIsDense.{w} ι F M β =
      (have := isLeftKanExtension_restrict_of_isDense.{w} ι F
      descOfIsLeftKanExtension F (𝟙 (ι ⋙ F)) M β) :=
  rfl

@[simp]
theorem whiskerLeft_natTransExtendOfIsDense
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (F M : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F]
    (β : ι ⋙ F ⟶ ι ⋙ M) :
    whiskerLeft ι (natTransExtendOfIsDense.{w} ι F M β) = β := by
  have := isLeftKanExtension_restrict_of_isDense.{w} ι F
  simpa [natTransExtendOfIsDense] using descOfIsLeftKanExtension_fac F (𝟙 (ι ⋙ F)) M β

/-- Uniqueness of natural transformation extension along `ι`. -/
theorem natTransExtendOfIsDense_uniq
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (F M : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F]
    (β : ι ⋙ F ⟶ ι ⋙ M) (α : F ⟶ M) (h : whiskerLeft ι α = β) :
    α = natTransExtendOfIsDense.{w} ι F M β := by
  have := isLeftKanExtension_restrict_of_isDense.{w} ι F
  apply hom_ext_of_isLeftKanExtension F (𝟙 (ι ⋙ F))
  rw [h, whiskerLeft_natTransExtendOfIsDense.{w} ι F M β]

/-- Canonical comparison natural transformation from `(ι ⋙ L).leftKanExtension (ι ⋙ F)` to
`L.leftKanExtension F`. -/
@[expose] noncomputable def lanRestrictComparison
    (ι : C₀ ⥤ C) (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasLeftKanExtension (ι ⋙ L) (ι ⋙ F)] :
    (ι ⋙ L).leftKanExtension (ι ⋙ F) ⟶ L.leftKanExtension F :=
  descOfIsLeftKanExtension ((ι ⋙ L).leftKanExtension (ι ⋙ F))
    ((ι ⋙ L).leftKanExtensionUnit (ι ⋙ F))
    (L.leftKanExtension F)
    (whiskerLeft ι (L.leftKanExtensionUnit F))

/-- Definitional unfolding of `lanRestrictComparison`. -/
theorem lanRestrictComparison_def
    (ι : C₀ ⥤ C) (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasLeftKanExtension (ι ⋙ L) (ι ⋙ F)] :
    lanRestrictComparison ι L F =
      descOfIsLeftKanExtension ((ι ⋙ L).leftKanExtension (ι ⋙ F))
        ((ι ⋙ L).leftKanExtensionUnit (ι ⋙ F))
        (L.leftKanExtension F)
        (whiskerLeft ι (L.leftKanExtensionUnit F)) :=
  rfl

@[reassoc (attr := simp)]
theorem lanCoconeIn_comp_lanRestrictComparison_app
    (ι : C₀ ⥤ C) (L : C ⥤ D) (F : C ⥤ H)
    [HasLeftKanExtension L F] [HasLeftKanExtension (ι ⋙ L) (ι ⋙ F)]
    (Y : D) (X₀ : C₀) (f₀ : L.obj (ι.obj X₀) ⟶ Y) :
    lanCoconeIn (ι ⋙ L) (ι ⋙ F) Y X₀ f₀ ≫ (lanRestrictComparison ι L F).app Y =
      lanCoconeIn L F Y (ι.obj X₀) f₀ := by
  dsimp [lanCoconeIn, lanRestrictComparison]
  have hfac := congr_app (descOfIsLeftKanExtension_fac ((ι ⋙ L).leftKanExtension (ι ⋙ F))
    ((ι ⋙ L).leftKanExtensionUnit (ι ⋙ F)) (L.leftKanExtension F)
    (whiskerLeft ι (L.leftKanExtensionUnit F))) X₀
  have hnat := (descOfIsLeftKanExtension ((ι ⋙ L).leftKanExtension (ι ⋙ F))
    ((ι ⋙ L).leftKanExtensionUnit (ι ⋙ F)) (L.leftKanExtension F)
    (whiskerLeft ι (L.leftKanExtensionUnit F))).naturality f₀
  simp only [Functor.comp_obj, Functor.whiskerLeft_app, NatTrans.comp_app] at hfac hnat
  rw [assoc, hnat, ← Category.assoc, hfac]

/-- If `ι : C₀ ⥤ C` is dense with filtered, essentially `w`-small costructured arrow categories
and `F` preserves `{w, w}`-filtered colimits, then `lanRestrictComparison ι L F` is an
isomorphism. -/
theorem isIso_lanRestrictComparison_of_isDense
    (ι : C₀ ⥤ C) [ι.IsDense]
    [∀ X : C, IsFiltered (CostructuredArrow ι X)]
    [∀ X : C, EssentiallySmall.{w} (CostructuredArrow ι X)]
    (L : C ⥤ D) (F : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F] [HasLeftKanExtension (ι ⋙ L) (ι ⋙ F)] :
    IsIso (lanRestrictComparison ι L F) := by
  let E := (ι ⋙ L).leftKanExtension (ι ⋙ F)
  let η₀ : ι ⋙ F ⟶ ι ⋙ (L ⋙ E) := (ι ⋙ L).leftKanExtensionUnit (ι ⋙ F)
  let η : F ⟶ L ⋙ E := natTransExtendOfIsDense.{w} ι F (L ⋙ E) η₀
  let inv : L.leftKanExtension F ⟶ E :=
    descOfIsLeftKanExtension (L.leftKanExtension F) (L.leftKanExtensionUnit F) E η
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply leftKanExtension_hom_ext
    ext X₀
    have h1 := congr_app (descOfIsLeftKanExtension_fac ((ι ⋙ L).leftKanExtension (ι ⋙ F))
      ((ι ⋙ L).leftKanExtensionUnit (ι ⋙ F)) (L.leftKanExtension F)
      (whiskerLeft ι (L.leftKanExtensionUnit F))) X₀
    have h2 := congr_app (descOfIsLeftKanExtension_fac (L.leftKanExtension F)
      (L.leftKanExtensionUnit F) E η) (ι.obj X₀)
    have h3 := congr_app (whiskerLeft_natTransExtendOfIsDense.{w} ι F (L ⋙ E) η₀) X₀
    simp only [Functor.comp_obj, Functor.whiskerLeft_app, NatTrans.comp_app] at h1 h2 h3
    dsimp [inv, lanRestrictComparison]
    rw [← Category.assoc, h1, h2, comp_id]
    exact h3
  · apply leftKanExtension_hom_ext
    have h2 : η ≫ whiskerLeft L (lanRestrictComparison ι L F) = L.leftKanExtensionUnit F := by
      have := isLeftKanExtension_restrict_of_isDense.{w} ι F
      apply hom_ext_of_isLeftKanExtension F (𝟙 (ι ⋙ F))
      ext X₀
      have hη := congr_app (whiskerLeft_natTransExtendOfIsDense.{w} ι F (L ⋙ E) η₀) X₀
      have hfac := congr_app (descOfIsLeftKanExtension_fac ((ι ⋙ L).leftKanExtension (ι ⋙ F))
        ((ι ⋙ L).leftKanExtensionUnit (ι ⋙ F)) (L.leftKanExtension F)
        (whiskerLeft ι (L.leftKanExtensionUnit F))) X₀
      simp only [Functor.comp_obj, Functor.whiskerLeft_app, NatTrans.comp_app,
        Category.id_comp] at hη hfac ⊢
      rw [hη]
      exact hfac
    ext X
    have hfac := congr_app (descOfIsLeftKanExtension_fac (L.leftKanExtension F)
      (L.leftKanExtensionUnit F) E η) X
    simp only [Functor.comp_obj, Functor.whiskerLeft_app, NatTrans.comp_app] at hfac
    dsimp [inv]
    rw [← Category.assoc, hfac, comp_id]
    exact congr_app h2 X

/-- When `C` is `w`-finitely accessible, `D` is locally `w`-small, `H` has `{w, w}`-colimits, and
`F : C ⥤ H` preserves `{w, w}`-filtered colimits, `F` admits a pointwise left Kan extension along
any `L : C ⥤ D`. -/
theorem hasPointwiseLeftKanExtension_of_finitelyPresentable
    [IsFinitelyAccessibleCategory.{w} C] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F] :
    L.HasPointwiseLeftKanExtension F := by
  let ι := (ObjectProperty.isFinitelyPresentable.{w} C).ι
  have : (ι ⋙ L).HasPointwiseLeftKanExtension (ι ⋙ F) :=
    hasPointwiseLeftKanExtension_of_essentiallySmall.{w} (ι ⋙ L) (ι ⋙ F)
  have : (ι ⋙ L).HasLeftKanExtension (ι ⋙ F) :=
    hasLeftKanExtension_of_essentiallySmall.{w} (ι ⋙ L) (ι ⋙ F)
  let E := (ι ⋙ L).leftKanExtension (ι ⋙ F)
  let η₀ := (ι ⋙ L).leftKanExtensionUnit (ι ⋙ F)
  let η : F ⟶ L ⋙ E := natTransExtendOfIsDense.{w} ι F (L ⋙ E) η₀
  have hE : (LeftExtension.mk E η).IsPointwiseLeftKanExtension := fun Y ↦ by
    let hEY : IsColimit ((LeftExtension.mk E η₀).coconeAt Y) :=
      isPointwiseLeftKanExtensionLeftKanExtensionUnit (ι ⋙ L) (ι ⋙ F) Y
    refine
      { desc := fun s ↦ hEY.desc (s.whisker (CostructuredArrow.pre ι L Y))
        fac := fun s g ↦ by
          let e := equivSmallModel.{w} (CostructuredArrow ι g.left)
          have : IsFiltered (SmallModel.{w} (CostructuredArrow ι g.left)) :=
            IsFiltered.of_equivalence e
          have : PreservesColimitsOfShape (CostructuredArrow ι g.left) F :=
            preservesColimitsOfShape_of_equiv e.symm F
          have hFcX :
              IsColimit
                (F.mapCocone ((LeftExtension.mk (𝟭 C) ι.rightUnitor.inv).coconeAt g.left)) :=
            isColimitOfPreserves F (ι.denseAt g.left)
          apply hFcX.hom_ext
          intro j
          have hιj :
              (LeftExtension.coconeAt (StructuredArrow.mk ι.rightUnitor.inv) g.left).ι.app j =
                j.hom := by
            simp
          have hη := congr_app (whiskerLeft_natTransExtendOfIsDense.{w} ι F (L ⋙ E) η₀) j.left
          have hnat := η.naturality j.hom
          have hfac := hEY.fac (s.whisker (CostructuredArrow.pre ι L Y))
            (CostructuredArrow.mk (L.map j.hom ≫ g.hom))
          dsimp only [Functor.LeftExtension.mk] at hfac ⊢
          simp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app, hιj,
            Functor.comp_obj, Functor.whiskerLeft_app, Functor.comp_map,
            LeftExtension.coconeAt_pt, LeftExtension.coconeAt_ι_app,
            StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self,
            CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self,
            Cocone.whisker_ι] at hη hnat hfac ⊢
          rw [← assoc, ← assoc, hnat, assoc, hη]
          rw [E.map_comp] at hfac
          simp only [assoc] at hfac ⊢
          rw [hfac]
          let X₁ := (CostructuredArrow.pre ι L Y).obj
            (CostructuredArrow.mk (L.map j.hom ≫ g.hom))
          let φ : X₁ ⟶ g :=
            CostructuredArrow.homMk (eqToHom (by simp [X₁]) ≫ j.hom) (by simp [X₁])
          simpa [X₁, φ] using (s.w φ).symm
        uniq := fun s m hm ↦ by
          apply hEY.uniq (s.whisker (CostructuredArrow.pre ι L Y))
          intro g₀
          have h := hm ((CostructuredArrow.pre ι L Y).obj g₀)
          dsimp only [Functor.LeftExtension.mk] at h ⊢
          simp only [LeftExtension.coconeAt_pt, Functor.comp_obj, Functor.const_obj_obj,
            LeftExtension.coconeAt_ι_app, StructuredArrow.mk_right,
            StructuredArrow.mk_hom_eq_self, Cocone.whisker_ι,
            Functor.whiskerLeft_app] at h ⊢
          rw [← h]
          congr 2
          exact (congr_app (whiskerLeft_natTransExtendOfIsDense.{w} ι F (L ⋙ E) η₀) g₀.left).symm }
  exact hE.hasPointwiseLeftKanExtension

/-- When `C` is `w`-finitely accessible, `D` is locally `w`-small, `H` has `{w, w}`-colimits, and
`F : C ⥤ H` preserves `{w, w}`-filtered colimits, `F` admits a left Kan extension along any
`L : C ⥤ D`. -/
theorem hasLeftKanExtension_of_finitelyPresentable
    [IsFinitelyAccessibleCategory.{w} C] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F] :
    L.HasLeftKanExtension F := by
  have := hasPointwiseLeftKanExtension_of_finitelyPresentable.{w} L F
  infer_instance

/-- Restriction theorem for left Kan extensions along the inclusion of finitely presentable
objects: the comparison morphism `lanRestrictComparison ι L F` is an isomorphism. -/
theorem lan_eq_lan_restrict_finitelyPresentable
    [IsFinitelyAccessibleCategory.{w} C]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F]
    [HasLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)] :
    IsIso (lanRestrictComparison (ObjectProperty.isFinitelyPresentable.{w} C).ι L F) :=
  isIso_lanRestrictComparison_of_isDense.{w}
    (ObjectProperty.isFinitelyPresentable.{w} C).ι L F

/-- Canonical natural isomorphism between `L.leftKanExtension F` and its restriction to the
finitely presentable objects of `C`. -/
@[expose] noncomputable def lanRestrictFinitelyPresentableIso
    [IsFinitelyAccessibleCategory.{w} C]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F]
    [HasLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)] :
    L.leftKanExtension F ≅
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L).leftKanExtension
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F) :=
  have := lan_eq_lan_restrict_finitelyPresentable.{w} L F
  (asIso (lanRestrictComparison (ObjectProperty.isFinitelyPresentable.{w} C).ι L F)).symm

/-- Definitional unfolding of `lanRestrictFinitelyPresentableIso`. -/
theorem lanRestrictFinitelyPresentableIso_def
    [IsFinitelyAccessibleCategory.{w} C]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F]
    [HasLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)] :
    lanRestrictFinitelyPresentableIso.{w} L F =
      (have := lan_eq_lan_restrict_finitelyPresentable.{w} L F
      (asIso (lanRestrictComparison (ObjectProperty.isFinitelyPresentable.{w} C).ι L F)).symm) :=
  rfl

/-- Pointwise colimit formula restricting `(L.leftKanExtension F).obj Y` to the costructured arrow
category over finitely presentable objects of `C`. -/
@[expose] noncomputable def lanObjIsoColimitFinitelyPresentable
    [IsFinitelyAccessibleCategory.{w} C]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F]
    [HasPointwiseLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)] (Y : D) :
    (L.leftKanExtension F).obj Y ≅
      colimit (CostructuredArrow.proj
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L) Y ⋙
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)) :=
  (lanRestrictFinitelyPresentableIso.{w} L F).app Y ≪≫
    ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L).leftKanExtensionObjIsoColimit
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F) Y

/-- Definitional unfolding of `lanObjIsoColimitFinitelyPresentable`. -/
theorem lanObjIsoColimitFinitelyPresentable_def
    [IsFinitelyAccessibleCategory.{w} C]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F]
    [HasPointwiseLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)] (Y : D) :
    lanObjIsoColimitFinitelyPresentable.{w} L F Y =
      ((lanRestrictFinitelyPresentableIso.{w} L F).app Y ≪≫
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L).leftKanExtensionObjIsoColimit
          ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F) Y) :=
  rfl

@[reassoc (attr := simp)]
theorem lanCoconeIn_comp_lanObjIsoColimitFinitelyPresentable_hom
    [IsFinitelyAccessibleCategory.{w} C]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} F]
    [HasLeftKanExtension L F]
    [HasPointwiseLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)] (Y : D)
    (X : C) (hX : IsFinitelyPresentable.{w} X) (f : L.obj X ⟶ Y) :
    lanCoconeIn L F Y X f ≫ (lanObjIsoColimitFinitelyPresentable L F Y).hom =
      colimit.ι (CostructuredArrow.proj
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L) Y ⋙
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F))
        (CostructuredArrow.mk (Y := (⟨X, hX⟩ :
          (ObjectProperty.isFinitelyPresentable.{w} C).FullSubcategory)) f) := by
  have := lan_eq_lan_restrict_finitelyPresentable.{w} L F
  let ι := (ObjectProperty.isFinitelyPresentable.{w} C).ι
  let X₀ : (ObjectProperty.isFinitelyPresentable.{w} C).FullSubcategory := ⟨X, hX⟩
  have h1 : lanCoconeIn L F Y (ι.obj X₀) f ≫
      (asIso (lanRestrictComparison ι L F)).inv.app Y =
      lanCoconeIn (ι ⋙ L) (ι ⋙ F) Y X₀ f := by
    rw [← lanCoconeIn_comp_lanRestrictComparison_app ι L F Y X₀ f, assoc]
    have happ := NatTrans.congr_app (asIso (lanRestrictComparison ι L F)).hom_inv_id Y
    dsimp at happ ⊢
    rw [happ, comp_id]
  dsimp [lanObjIsoColimitFinitelyPresentable, lanRestrictFinitelyPresentableIso]
  rw [← assoc]
  change (lanCoconeIn L F Y (ι.obj X₀) f ≫
    (asIso (lanRestrictComparison ι L F)).inv.app Y) ≫ _ = _
  rw [h1]
  exact lanCoconeIn_comp_leftKanExtensionObjIsoColimit_hom (ι ⋙ L) (ι ⋙ F) Y X₀ f

/-- Existence of the pointwise colimit isomorphism restricting `(L.leftKanExtension F).obj Y` to
finitely presentable objects when `D` is locally `w`-small and `H` has `{w, w}`-colimits. -/
theorem exists_lanObjIsoColimit_finitelyPresentable
    [IsFinitelyAccessibleCategory.{w} C] [LocallySmall.{w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H) [PreservesFilteredColimitsOfSize.{w, w} F] (Y : D) :
    have := hasLeftKanExtension_of_finitelyPresentable.{w} L F
    have := hasPointwiseLeftKanExtensionAt_of_essentiallySmall.{w}
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
      ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F) Y
    Nonempty ((L.leftKanExtension F).obj Y ≅
      colimit (CostructuredArrow.proj
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L) Y ⋙
        ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F))) := by
  have := hasLeftKanExtension_of_finitelyPresentable.{w} L F
  have := hasPointwiseLeftKanExtension_of_essentiallySmall.{w}
    ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ L)
    ((ObjectProperty.isFinitelyPresentable.{w} C).ι ⋙ F)
  exact ⟨lanObjIsoColimitFinitelyPresentable.{w} L F Y⟩

private lemma hasLeftKanExtension_of_natIso
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {L₁ L₂ : A ⥤ B} (eL : L₁ ≅ L₂) {F₁ F₂ : A ⥤ E} (eF : F₁ ≅ F₂)
    [HasLeftKanExtension L₂ F₂] :
    HasLeftKanExtension L₁ F₁ := by
  let α : F₁ ⟶ L₁ ⋙ L₂.leftKanExtension F₂ :=
    eF.hom ≫ L₂.leftKanExtensionUnit F₂ ≫ whiskerRight eL.inv (L₂.leftKanExtension F₂)
  have : (L₂.leftKanExtension F₂).IsLeftKanExtension α :=
    { nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
        (fun s : LeftExtension L₁ F₁ ↦ StructuredArrow.homMk
          (descOfIsLeftKanExtension (L₂.leftKanExtension F₂)
            (L₂.leftKanExtensionUnit F₂) s.right (eF.inv ≫ s.hom ≫ whiskerRight eL.hom s.right))
          (by
            ext X
            have hfac := congr_app (descOfIsLeftKanExtension_fac (L₂.leftKanExtension F₂)
              (L₂.leftKanExtensionUnit F₂) s.right
              (eF.inv ≫ s.hom ≫ whiskerRight eL.hom s.right)) X
            have hnat := (descOfIsLeftKanExtension (L₂.leftKanExtension F₂)
              (L₂.leftKanExtensionUnit F₂) s.right
              (eF.inv ≫ s.hom ≫ whiskerRight eL.hom s.right)).naturality (eL.inv.app X)
            simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
              Functor.whiskerLeft_app, LeftExtension.mk, StructuredArrow.mk_right,
              StructuredArrow.mk_hom_eq_self, whiskeringLeft_obj_map, α] at hfac hnat ⊢
            rw [assoc, assoc, hnat, ← assoc, assoc (eF.hom.app X),
              ← assoc ((L₂.leftKanExtensionUnit F₂).app X), hfac]
            simp))
        (fun (s : LeftExtension L₁ F₁) m ↦ by
          rw [StructuredArrow.hom_eq_iff]
          simp only [StructuredArrow.homMk_right]
          apply hom_ext_of_isLeftKanExtension (L₂.leftKanExtension F₂)
            (L₂.leftKanExtensionUnit F₂)
          ext X
          have hX := congr_app (StructuredArrow.w m) X
          have hfac := congr_app (descOfIsLeftKanExtension_fac (L₂.leftKanExtension F₂)
            (L₂.leftKanExtensionUnit F₂) s.right
            (eF.inv ≫ s.hom ≫ whiskerRight eL.hom s.right)) X
          simp only [Functor.comp_obj, NatTrans.comp_app, LeftExtension.mk,
            StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self, Functor.whiskerRight_app,
            Functor.whiskerLeft_app, whiskeringLeft_obj_map, α] at hX hfac ⊢
          rw [hfac]
          have hm_nat := (StructuredArrow.Hom.right m).naturality (eL.inv.app X)
          dsimp at hm_nat
          calc (L₂.leftKanExtensionUnit F₂).app X ≫ (StructuredArrow.Hom.right m).app (L₂.obj X)
              = eF.inv.app X ≫ (((eF.hom.app X ≫ (L₂.leftKanExtensionUnit F₂).app X ≫
                  (L₂.leftKanExtension F₂).map (eL.inv.app X)) ≫
                  (StructuredArrow.Hom.right m).app (L₁.obj X)) ≫
                  (StructuredArrow.right s).map (eL.hom.app X)) := by
                simp [assoc, hm_nat, ← Functor.map_comp]
            _ = eF.inv.app X ≫ (StructuredArrow.hom s).app X ≫
                  (StructuredArrow.right s).map (eL.hom.app X) := by
                rw [hX])⟩ }
  exact HasLeftKanExtension.mk (L₂.leftKanExtension F₂) α

/-- When both `L : C ⥤ D` and `F : C ⥤ H` preserve `{w, w}`-filtered colimits on a `w`-finitely
accessible category `C` (with `D` locally `w`-small and `D, H` `{w, w}`-cocomplete), extending
their restrictions along `ι : C_fp ⥤ C` recovers `(ι ⋙ L).leftKanExtension (ι ⋙ F)`. -/
theorem lan_comp_lan_restrict_iso_of_preservesFilteredColimits
    [IsFinitelyAccessibleCategory.{w} C] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} D] [HasColimitsOfSize.{w, w} H]
    (L : C ⥤ D) (F : C ⥤ H)
    [PreservesFilteredColimitsOfSize.{w, w} L]
    [PreservesFilteredColimitsOfSize.{w, w} F] :
    let ι := (ObjectProperty.isFinitelyPresentable.{w} C).ι
    have := hasLeftKanExtension_of_essentiallySmall.{w} ι (ι ⋙ L)
    have := hasLeftKanExtension_of_essentiallySmall.{w} ι (ι ⋙ F)
    have := hasLeftKanExtension_of_essentiallySmall.{w} (ι ⋙ L) (ι ⋙ F)
    have : (ι.leftKanExtension (ι ⋙ L)).HasLeftKanExtension (ι.leftKanExtension (ι ⋙ F)) := by
      have : L.IsLeftKanExtension (𝟙 (ι ⋙ L)) := isLeftKanExtension_restrict_of_isDense.{w} ι L
      have : F.IsLeftKanExtension (𝟙 (ι ⋙ F)) := isLeftKanExtension_restrict_of_isDense.{w} ι F
      let eL : ι.leftKanExtension (ι ⋙ L) ≅ L :=
        leftKanExtensionUnique (ι.leftKanExtension (ι ⋙ L)) (ι.leftKanExtensionUnit (ι ⋙ L))
          L (𝟙 (ι ⋙ L))
      let eF : ι.leftKanExtension (ι ⋙ F) ≅ F :=
        leftKanExtensionUnique (ι.leftKanExtension (ι ⋙ F)) (ι.leftKanExtensionUnit (ι ⋙ F))
          F (𝟙 (ι ⋙ F))
      have := hasLeftKanExtension_of_finitelyPresentable.{w} L F
      exact hasLeftKanExtension_of_natIso eL eF
    Nonempty ((ι.leftKanExtension (ι ⋙ L)).leftKanExtension (ι.leftKanExtension (ι ⋙ F)) ≅
      (ι ⋙ L).leftKanExtension (ι ⋙ F)) := by
  intro ι
  have := hasLeftKanExtension_of_essentiallySmall.{w} ι (ι ⋙ L)
  have := hasLeftKanExtension_of_essentiallySmall.{w} ι (ι ⋙ F)
  have := hasLeftKanExtension_of_essentiallySmall.{w} (ι ⋙ L) (ι ⋙ F)
  have : L.IsLeftKanExtension (𝟙 (ι ⋙ L)) := isLeftKanExtension_restrict_of_isDense.{w} ι L
  have : F.IsLeftKanExtension (𝟙 (ι ⋙ F)) := isLeftKanExtension_restrict_of_isDense.{w} ι F
  let eL : ι.leftKanExtension (ι ⋙ L) ≅ L :=
    leftKanExtensionUnique (ι.leftKanExtension (ι ⋙ L)) (ι.leftKanExtensionUnit (ι ⋙ L))
      L (𝟙 (ι ⋙ L))
  let eF : ι.leftKanExtension (ι ⋙ F) ≅ F :=
    leftKanExtensionUnique (ι.leftKanExtension (ι ⋙ F)) (ι.leftKanExtensionUnit (ι ⋙ F))
      F (𝟙 (ι ⋙ F))
  have := hasLeftKanExtension_of_finitelyPresentable.{w} L F
  have := hasLeftKanExtension_of_natIso eL eF
  let e₁ : (ι.leftKanExtension (ι ⋙ L)).leftKanExtension (ι.leftKanExtension (ι ⋙ F)) ≅
      L.leftKanExtension F :=
    { hom := descOfIsLeftKanExtension _ ((ι.leftKanExtension (ι ⋙ L)).leftKanExtensionUnit _)
        (L.leftKanExtension F)
        (eF.hom ≫ L.leftKanExtensionUnit F ≫ whiskerRight eL.inv (L.leftKanExtension F))
      inv := descOfIsLeftKanExtension (L.leftKanExtension F) (L.leftKanExtensionUnit F) _
        (eF.inv ≫ (ι.leftKanExtension (ι ⋙ L)).leftKanExtensionUnit _ ≫
          whiskerRight eL.hom _)
      hom_inv_id := by
        apply leftKanExtension_hom_ext
        ext X
        simp
      inv_hom_id := by
        apply leftKanExtension_hom_ext
        ext X
        simp }
  have := lan_eq_lan_restrict_finitelyPresentable.{w} L F
  exact ⟨e₁ ≪≫ (asIso (lanRestrictComparison ι L F)).symm⟩

end DenseAndFinitelyPresentableRestriction

/-! ### 4. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- Positive unit witness on `Discrete PUnit`: for `L = 𝟭 (Discrete PUnit.{u + 1})` and the
constant functor `F` at `PUnit.{u + 1}`, the left Kan extension at `⟨PUnit.unit⟩` is equivalent
to `PUnit.{u + 1}` and its unit component is an isomorphism. -/
theorem lan_unit_punit_eq_punit :
    let J := Discrete PUnit.{u + 1}
    let F : J ⥤ Type u := (Functor.const J).obj PUnit.{u + 1}
    IsIso (((𝟭 J).leftKanExtensionUnit F).app ⟨PUnit.unit⟩) ∧
      Nonempty (((𝟭 J).leftKanExtension F).obj ⟨PUnit.unit⟩ ≃ PUnit.{u + 1}) := by
  intro J F
  have hiso : IsIso (((𝟭 J).leftKanExtensionUnit F).app ⟨PUnit.unit⟩) :=
    (isPointwiseLeftKanExtensionLeftKanExtensionUnit (𝟭 J) F ⟨PUnit.unit⟩).isIso_hom_app
  refine ⟨hiso, ⟨?_⟩⟩
  exact (asIso (((𝟭 J).leftKanExtensionUnit F).app ⟨PUnit.unit⟩)).toEquiv.symm

/-- Positive witness in `BinaryRel.{u}`: for the constant functors `L = F` at
`BinaryRel.eqRel PUnit.{u + 1}`, evaluating `L.leftKanExtension F` at
`BinaryRel.eqRel PUnit.{u + 1}` yields an object isomorphic to `BinaryRel.eqRel PUnit.{u + 1}`
with nonempty `fst`. -/
theorem lan_binaryRel_eqRel_witness :
    let J := Discrete PUnit.{u + 1}
    let L : J ⥤ BinaryRel.{u} := (Functor.const J).obj (BinaryRel.eqRel PUnit.{u + 1})
    let F : J ⥤ BinaryRel.{u} := (Functor.const J).obj (BinaryRel.eqRel PUnit.{u + 1})
    Nonempty ((L.leftKanExtension F).obj (BinaryRel.eqRel PUnit.{u + 1}) ≅
      BinaryRel.eqRel PUnit.{u + 1}) ∧
      Nonempty ((L.leftKanExtension F).obj (BinaryRel.eqRel PUnit.{u + 1})).fst := by
  intro J L F
  have : L.Full :=
    { map_surjective := by
        rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ φ
        refine ⟨𝟙 _, BinaryRel.hom_ext ?_ ?_⟩ <;> ext ⟨⟩ <;> rfl }
  have : L.Faithful :=
    { map_injective := by
        rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f g _
        exact Subsingleton.elim f g }
  have : IsIso ((L.leftKanExtensionUnit F).app ⟨PUnit.unit⟩) :=
    (isPointwiseLeftKanExtensionLeftKanExtensionUnit L F (L.obj ⟨PUnit.unit⟩)).isIso_hom_app
  let e : (L.leftKanExtension F).obj (BinaryRel.eqRel PUnit.{u + 1}) ≅
      BinaryRel.eqRel PUnit.{u + 1} :=
    (asIso ((L.leftKanExtensionUnit F).app ⟨PUnit.unit⟩)).symm
  exact ⟨⟨e⟩, ⟨e.inv.fst PUnit.unit⟩⟩

/-- Negative witness in `BinaryRel.{u}`: for `L = F` constant at `BinaryRel.eqRel PUnit.{u + 1}`,
evaluating `L.leftKanExtension F` at `BinaryRel.of PUnit.{u + 1} PEmpty.{u + 1} ∅` yields an
object with empty `fst`, whereas `(L ⋙ BinaryRel.pi₁).leftKanExtension (F ⋙ BinaryRel.pi₁)` at
`PUnit.{u + 1}` is nonempty. -/
theorem lan_binaryRel_empty_witness :
    let J := Discrete PUnit.{u + 1}
    let L : J ⥤ BinaryRel.{u} := (Functor.const J).obj (BinaryRel.eqRel PUnit.{u + 1})
    let F : J ⥤ BinaryRel.{u} := (Functor.const J).obj (BinaryRel.eqRel PUnit.{u + 1})
    let Y₀ : BinaryRel.{u} := BinaryRel.of PUnit.{u + 1} PEmpty.{u + 1} ∅
    IsEmpty ((L.leftKanExtension F).obj Y₀).fst ∧
      Nonempty (((L ⋙ BinaryRel.pi₁).leftKanExtension (F ⋙ BinaryRel.pi₁)).obj PUnit.{u + 1}) := by
  intro J L F Y₀
  refine ⟨?_, ?_⟩
  · have hc : IsColimit (BinaryRel.pi₁.mapCocone (lanCocone L F Y₀)) :=
      isColimitOfPreserves BinaryRel.pi₁ (isColimitLanCocone L F Y₀)
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨g, -⟩ := Types.jointly_surjective_of_isColimit hc x
    exact PEmpty.elim (g.hom.snd PUnit.unit)
  · exact ⟨((L ⋙ BinaryRel.pi₁).leftKanExtensionUnit (F ⋙ BinaryRel.pi₁)).app
      ⟨PUnit.unit⟩ PUnit.unit⟩

/-- Consequently, `BinaryRel.pi₁` does not commute with left Kan extensions in general, even
though `BinaryRel.pi₁` is a left adjoint and preserves all small colimits. -/
theorem not_lan_comp_pi₁_iso :
    let J := Discrete PUnit.{u + 1}
    let L : J ⥤ BinaryRel.{u} := (Functor.const J).obj (BinaryRel.eqRel PUnit.{u + 1})
    let F : J ⥤ BinaryRel.{u} := (Functor.const J).obj (BinaryRel.eqRel PUnit.{u + 1})
    ¬ Nonempty (L.leftKanExtension F ⋙ BinaryRel.pi₁ ≅
      BinaryRel.pi₁ ⋙ (L ⋙ BinaryRel.pi₁).leftKanExtension (F ⋙ BinaryRel.pi₁)) := by
  intro J L F ⟨e⟩
  obtain ⟨hEmpty, ⟨y⟩⟩ := lan_binaryRel_empty_witness.{u}
  exact hEmpty.false (e.inv.app (BinaryRel.of PUnit.{u + 1} PEmpty.{u + 1} ∅) y)

end ConcreteWitnesses

end CategoryTheory.Functor
