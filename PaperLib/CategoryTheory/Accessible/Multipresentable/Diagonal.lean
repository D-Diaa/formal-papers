/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.MorphismProperty.Functorial
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Widesubcategory

import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Diagonally Universal Morphisms, Relatively Full and Faithful Functors, and Orthogonality Lemmas

This module develops the theory of diagonally universal morphisms with respect to an arbitrary
functor `U : C ⥤ D` (`PaperLib.CategoryTheory.MorphismProperty.isDiagonallyUniversal`), the notion
of relatively full and faithful functors
(`PaperLib.CategoryTheory.Functor.IsRelativelyFullFaithful`), and general categorical lemmas for
unique diagonal lifting and orthogonal factorization classes.

## Main declarations (in `namespace PaperLib.CategoryTheory`)
- `Functor.arrowRange`, `Functor.arrowRange_def`,
  `Functor.mem_arrowRange_iff`, `Functor.map_mem_arrowRange`:
  the strict arrow range `(⊤ : MorphismProperty C).strictMap U` of a functor `U : C ⥤ D`.
- `MorphismProperty.isDiagonallyUniversal`,
  `MorphismProperty.isDiagonallyUniversal_def`,
  `MorphismProperty.mem_isDiagonallyUniversal_iff`,
  `MorphismProperty.isDiagonallyUniversal_eq_ullp`:
  the class of morphisms in `D` left orthogonal to every morphism `U.map u`, identified with
  `(Functor.arrowRange U).ullp`.
- `MorphismProperty.ullp_isStableUnderColimitsOfShape`,
  `MorphismProperty.urlp_isStableUnderLimitsOfShape`,
  `MorphismProperty.isClosedUnderColimitsOfShape_ullp_arrowObj`,
  `MorphismProperty.isClosedUnderLimitsOfShape_urlp_arrowObj`,
  `MorphismProperty.IsOrthogonalFactorization.isStableUnderColimitsOfShape_left`,
  `MorphismProperty.IsOrthogonalFactorization.isStableUnderLimitsOfShape_right`:
  closure of unique left lifting classes under colimits of arbitrary shape (both via
  `MorphismProperty.IsStableUnderColimitsOfShape` and in `Arrow D`) and dual closure of unique
  right lifting classes under limits of arbitrary shape.
- `MorphismProperty.isomorphisms_le_isDiagonallyUniversal`,
  `MorphismProperty.isDiagonallyUniversal_isMultiplicative`,
  `MorphismProperty.isDiagonallyUniversal_hasOfPrecompProperty`,
  `MorphismProperty.isDiagonallyUniversal_isStableUnderRetracts`,
  `MorphismProperty.isDiagonallyUniversal_isStableUnderCobaseChange`,
  `MorphismProperty.isDiagonallyUniversal_isStableUnderColimitsOfShape`,
  `MorphismProperty.isClosedUnderColimitsOfShape_isDiagonallyUniversal_arrowObj`:
  full closure properties of diagonally universal morphisms (isomorphisms, composition, right
  cancellation, retracts, pushouts, and colimits in `Arrow D`).
- `Functor.IsRelativelyFullFaithful`,
  `Functor.IsRelativelyFullFaithful.of_fullyFaithful`,
  `Functor.IsRelativelyFullFaithful.comp_eq_of_map_eq`,
  `Functor.IsRelativelyFullFaithful.reflectsIsomorphisms`,
  `MorphismProperty.isDiagonallyUniversal_map_iff_isIso_map`,
  `MorphismProperty.isDiagonallyUniversal_map_iff_isIso`,
  `MorphismProperty.isIso_of_isDiagonallyUniversal_map`:
  relatively full and faithful functors, automatic triangle commutativity and conservativity,
  and the characterization of diagonally universal morphisms of the form `U.map u`.
- `HasUniqueLiftingProperty.isSplitMono_of_comp_eq`,
  `HasUniqueLiftingProperty.isSplitEpi_of_comp_eq`,
  `MorphismProperty.isSplitMono_of_mem_left_of_fac_right`,
  `MorphismProperty.isSplitEpi_of_mem_right_of_fac_left`,
  `HasUniqueLiftingProperty.coequalizer_pi`,
  `HasUniqueLiftingProperty.equalizer_ι`,
  `MorphismProperty.coequalizer_pi_mem_ullp`,
  `MorphismProperty.equalizer_ι_mem_urlp`,
  `HasUniqueLiftingProperty.eq_of_equalizes_of_coequalizes`,
  `MorphismProperty.eq_of_equalizes_of_coequalizes`,
  `MorphismProperty.IsOrthogonalFactorization.isSplitMono_of_comp_eq`,
  `MorphismProperty.IsOrthogonalFactorization.isSplitEpi_of_comp_eq`,
  `MorphismProperty.IsOrthogonalFactorization.coequalizer_pi_mem_left`,
  `MorphismProperty.IsOrthogonalFactorization.equalizer_ι_mem_right`,
  `MorphismProperty.IsOrthogonalFactorization.eq_of_equalizes_of_coequalizes`:
  split mono/epi constraints on cross-factorizations, Diers's coequalizer/equalizer lifting
  lemmas, and equality of parallel morphisms simultaneously equalized on the left and coequalized
  on the right.
- `MorphismProperty.isDiagonallyUniversal_wideSubcategoryInclusion_monomorphisms_type`,
  `MorphismProperty.exists_nontrivial_isDiagonallyUniversal`,
  `MorphismProperty.exists_nontrivial_isRelativelyFullFaithful`:
  concrete nontrivial witnesses in `Type u`.
-/

public section

universe w w' v v' v'' u u' u''

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

/-! ### Part 1: Colimit and Limit Stability of Unique Lifting Classes -/

section UniqueLiftingLimits

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]

/-- Unique left lifting against a fixed morphism `p : X ⟶ Y` is closed under colimits of
arbitrary shape `J`: if `f : F₁ ⟶ F₂` is a natural transformation whose components all satisfy
`HasUniqueLiftingProperty (f.app j) p`, then the induced morphism between colimit cocones of `F₁`
and `F₂` satisfies `HasUniqueLiftingProperty φ p`. -/
theorem HasUniqueLiftingProperty.of_isColimit {F₁ F₂ : J ⥤ C}
    {c₁ : Cocone F₁} {c₂ : Cocone F₂} (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)
    (f : F₁ ⟶ F₂) {φ : c₁.pt ⟶ c₂.pt} (hφ : ∀ j, c₁.ι.app j ≫ φ = f.app j ≫ c₂.ι.app j)
    {X Y : C} (p : X ⟶ Y) [∀ j, HasUniqueLiftingProperty (f.app j) p] :
    HasUniqueLiftingProperty φ p where
  toHasLiftingProperty := ⟨fun {u v} sq ↦ by
    have hsq (j : J) : CommSq (c₁.ι.app j ≫ u) (f.app j) p (c₂.ι.app j ≫ v) :=
      ⟨by rw [assoc, sq.w, ← assoc, hφ j, assoc]⟩
    let d : Cocone F₂ :=
      { pt := X
        ι :=
          { app := fun j ↦ (hsq j).lift
            naturality := fun j₁ j₂ α ↦ by
              dsimp
              rw [comp_id]
              have sqNat : CommSq (c₁.ι.app j₁ ≫ u) (f.app j₁) p (c₂.ι.app j₁ ≫ v) := hsq j₁
              refine _root_.CategoryTheory.HasUniqueLiftingProperty.lift_eq_of_fac sqNat
                (F₂.map α ≫ (hsq j₂).lift) (hsq j₁).lift ?_ ?_
                (hsq j₁).fac_left (hsq j₁).fac_right
              · rw [← assoc, ← f.naturality α, assoc, (hsq j₂).fac_left, c₁.w_assoc]
              · rw [assoc, (hsq j₂).fac_right, c₂.w_assoc] } }
    refine ⟨⟨{
      l := hc₂.desc d
      fac_left := hc₁.hom_ext fun j ↦ by
        rw [← assoc, hφ j, assoc, hc₂.fac d j]
        exact (hsq j).fac_left
      fac_right := hc₂.hom_ext fun j ↦ by
        rw [← assoc, hc₂.fac d j]
        exact (hsq j).fac_right }⟩⟩⟩
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| hc₂.hom_ext fun j ↦ by
    have hsq : CommSq (c₁.ι.app j ≫ u) (f.app j) p (c₂.ι.app j ≫ v) :=
      ⟨by rw [assoc, sq.w, ← assoc, hφ j, assoc]⟩
    exact _root_.CategoryTheory.HasUniqueLiftingProperty.lift_eq_of_fac hsq
      (c₂.ι.app j ≫ l₁.l) (c₂.ι.app j ≫ l₂.l)
      (by rw [← assoc, ← hφ j, assoc, l₁.fac_left]) (by rw [assoc, l₁.fac_right])
      (by rw [← assoc, ← hφ j, assoc, l₂.fac_left]) (by rw [assoc, l₂.fac_right])⟩

/-- Dual to `HasUniqueLiftingProperty.of_isColimit`: unique right lifting against a fixed morphism
`i : A ⟶ B` is closed under limits of arbitrary shape `J`. -/
theorem HasUniqueLiftingProperty.of_isLimit {F₁ F₂ : J ⥤ C}
    {c₁ : Cone F₁} {c₂ : Cone F₂} (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂)
    (f : F₁ ⟶ F₂) {φ : c₁.pt ⟶ c₂.pt} (hφ : ∀ j, φ ≫ c₂.π.app j = c₁.π.app j ≫ f.app j)
    {A B : C} (i : A ⟶ B) [∀ j, HasUniqueLiftingProperty i (f.app j)] :
    HasUniqueLiftingProperty i φ where
  toHasLiftingProperty := ⟨fun {u v} sq ↦ by
    have hsq (j : J) : CommSq (u ≫ c₁.π.app j) i (f.app j) (v ≫ c₂.π.app j) :=
      ⟨by rw [assoc, ← hφ j, ← assoc, sq.w, assoc]⟩
    let d : Cone F₁ :=
      { pt := B
        π :=
          { app := fun j ↦ (hsq j).lift
            naturality := fun j₁ j₂ α ↦ by
              dsimp
              rw [id_comp]
              have sqNat : CommSq (u ≫ c₁.π.app j₂) i (f.app j₂) (v ≫ c₂.π.app j₂) := hsq j₂
              refine (_root_.CategoryTheory.HasUniqueLiftingProperty.lift_eq_of_fac sqNat
                ((hsq j₁).lift ≫ F₁.map α) (hsq j₂).lift ?_ ?_
                (hsq j₂).fac_left (hsq j₂).fac_right).symm
              · rw [← assoc, (hsq j₁).fac_left, assoc, c₁.w]
              · rw [assoc, f.naturality α, ← assoc, (hsq j₁).fac_right, assoc, c₂.w] } }
    refine ⟨⟨{
      l := hc₁.lift d
      fac_left := hc₁.hom_ext fun j ↦ by
        rw [assoc, hc₁.fac d j]
        exact (hsq j).fac_left
      fac_right := hc₂.hom_ext fun j ↦ by
        rw [assoc, hφ j, ← assoc, hc₁.fac d j]
        exact (hsq j).fac_right }⟩⟩⟩
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| hc₁.hom_ext fun j ↦ by
    have hsq : CommSq (u ≫ c₁.π.app j) i (f.app j) (v ≫ c₂.π.app j) :=
      ⟨by rw [assoc, ← hφ j, ← assoc, sq.w, assoc]⟩
    exact _root_.CategoryTheory.HasUniqueLiftingProperty.lift_eq_of_fac hsq
      (l₁.l ≫ c₁.π.app j) (l₂.l ≫ c₁.π.app j)
      (by rw [← assoc, l₁.fac_left]) (by rw [assoc, ← hφ j, ← assoc, l₁.fac_right])
      (by rw [← assoc, l₂.fac_left]) (by rw [assoc, ← hφ j, ← assoc, l₂.fac_right])⟩

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- Every unique left lifting class `T.ullp` is stable under colimits of arbitrary shape `J`. -/
instance ullp_isStableUnderColimitsOfShape (T : _root_.CategoryTheory.MorphismProperty C)
    (J : Type u') [Category.{v'} J] : T.ullp.IsStableUnderColimitsOfShape J where
  condition _ _ _ _ h₁ h₂ f hf _ hφ _ _ p hp := by
    have := fun j ↦ hf j p hp
    exact HasUniqueLiftingProperty.of_isColimit h₁ h₂ f hφ p

/-- Every unique right lifting class `T.urlp` is stable under limits of arbitrary shape `J`. -/
instance urlp_isStableUnderLimitsOfShape (T : _root_.CategoryTheory.MorphismProperty C)
    (J : Type u') [Category.{v'} J] : T.urlp.IsStableUnderLimitsOfShape J where
  condition _ _ _ _ h₁ h₂ f hf _ hφ _ _ i hi := by
    have := fun j ↦ hf j i hi
    exact HasUniqueLiftingProperty.of_isLimit h₁ h₂ f hφ i

/-- Stability of `T.ullp` under colimits of shape `J` expressed directly in the arrow category
`Arrow C` (via `T.ullp.commaObj (𝟭 C) (𝟭 C)`). -/
instance isClosedUnderColimitsOfShape_ullp_arrowObj (T : _root_.CategoryTheory.MorphismProperty C)
    (J : Type u') [Category.{v'} J] [HasColimitsOfShape J C] :
    (T.ullp.commaObj (𝟭 C) (𝟭 C)).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le Y := by
    rintro ⟨d⟩
    let c₁ : Cocone (d.diag ⋙ Comma.fst (𝟭 C) (𝟭 C)) := (Comma.fst (𝟭 C) (𝟭 C)).mapCocone d.cocone
    let c₂ : Cocone (d.diag ⋙ Comma.snd (𝟭 C) (𝟭 C)) := (Comma.snd (𝟭 C) (𝟭 C)).mapCocone d.cocone
    let hc₁ : IsColimit c₁ := isColimitOfPreserves (Comma.fst (𝟭 C) (𝟭 C)) d.isColimit
    let hc₂ : IsColimit c₂ := isColimitOfPreserves (Comma.snd (𝟭 C) (𝟭 C)) d.isColimit
    let α : d.diag ⋙ Comma.fst (𝟭 C) (𝟭 C) ⟶ d.diag ⋙ Comma.snd (𝟭 C) (𝟭 C) :=
      { app := fun j ↦ (d.diag.obj j).hom
        naturality := fun _ _ u ↦ (d.diag.map u).w }
    exact IsStableUnderColimitsOfShape.condition (W := T.ullp)
      (d.diag ⋙ Comma.fst (𝟭 C) (𝟭 C)) (d.diag ⋙ Comma.snd (𝟭 C) (𝟭 C)) c₁ c₂ hc₁ hc₂ α
      (fun j ↦ d.prop_diag_obj j) Y.hom (fun j ↦ (d.cocone.ι.app j).w)

/-- Stability of `T.urlp` under limits of shape `J` expressed directly in the arrow category
`Arrow C` (via `T.urlp.commaObj (𝟭 C) (𝟭 C)`), whenever `HasLimitsOfShape J C` holds. -/
instance isClosedUnderLimitsOfShape_urlp_arrowObj (T : _root_.CategoryTheory.MorphismProperty C)
    (J : Type u') [Category.{v'} J] [HasLimitsOfShape J C] :
    (T.urlp.commaObj (𝟭 C) (𝟭 C)).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le Y := by
    rintro ⟨d⟩
    let F₁ : J ⥤ C := d.diag ⋙ Comma.fst (𝟭 C) (𝟭 C)
    let F₂ : J ⥤ C := d.diag ⋙ Comma.snd (𝟭 C) (𝟭 C)
    let c₁ : Cone F₁ := (Comma.fst (𝟭 C) (𝟭 C)).mapCone d.cone
    let c₂ : Cone F₂ := (Comma.snd (𝟭 C) (𝟭 C)).mapCone d.cone
    let limArrow : Cone d.diag :=
      Comma.coneOfPreserves d.diag (limit.cone F₁) (limit.isLimit F₂)
    let hlimArrow : IsLimit limArrow :=
      Comma.coneOfPreservesIsLimit d.diag (limit.isLimit F₁) (limit.isLimit F₂)
    let e : limArrow.pt ≅ d.cone.pt := hlimArrow.conePointUniqueUpToIso d.isLimit
    let hc₁ : IsLimit c₁ :=
      IsLimit.ofIsoLimit (limit.isLimit F₁)
        (Cone.ext ((Comma.fst (𝟭 C) (𝟭 C)).mapIso e) fun j ↦ by
          have h := hlimArrow.conePointUniqueUpToIso_hom_comp d.isLimit j
          exact (congrArg CommaMorphism.left h).symm)
    let hc₂ : IsLimit c₂ :=
      IsLimit.ofIsoLimit (limit.isLimit F₂)
        (Cone.ext ((Comma.snd (𝟭 C) (𝟭 C)).mapIso e) fun j ↦ by
          have h := hlimArrow.conePointUniqueUpToIso_hom_comp d.isLimit j
          exact (congrArg CommaMorphism.right h).symm)
    let α : F₁ ⟶ F₂ :=
      { app := fun j ↦ (d.diag.obj j).hom
        naturality := fun _ _ u ↦ (d.diag.map u).w }
    exact IsStableUnderLimitsOfShape.condition (W := T.urlp)
      F₁ F₂ c₁ c₂ hc₁ hc₂ α (fun j ↦ d.prop_diag_obj j) Y.hom
      (fun j ↦ (d.cone.π.app j).w.symm)

namespace IsOrthogonalFactorization

/-- The left class `W₁` of an orthogonal factorization system is stable under colimits of
arbitrary shape `J`. -/
theorem isStableUnderColimitsOfShape_left (W₁ W₂ : _root_.CategoryTheory.MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] :
    W₁.IsStableUnderColimitsOfShape J :=
  ullp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of an orthogonal factorization system is stable under limits of
arbitrary shape `J`. -/
theorem isStableUnderLimitsOfShape_right (W₁ W₂ : _root_.CategoryTheory.MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] :
    W₂.IsStableUnderLimitsOfShape J :=
  urlp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The left class `W₁` of an orthogonal factorization system is closed under colimits of shape `J`
in `Arrow C`. -/
theorem isClosedUnderColimitsOfShape_left_arrowObj
    (W₁ W₂ : _root_.CategoryTheory.MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] [HasColimitsOfShape J C] :
    (W₁.commaObj (𝟭 C) (𝟭 C)).IsClosedUnderColimitsOfShape J :=
  ullp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of an orthogonal factorization system is closed under limits of shape `J`
in `Arrow C`. -/
theorem isClosedUnderLimitsOfShape_right_arrowObj
    (W₁ W₂ : _root_.CategoryTheory.MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] [HasLimitsOfShape J C] :
    (W₂.commaObj (𝟭 C) (𝟭 C)).IsClosedUnderLimitsOfShape J :=
  urlp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

end IsOrthogonalFactorization

end MorphismProperty

end UniqueLiftingLimits

/-! ### Part 2: Arrow Range and Diagonally Universal Morphisms -/

section DiagonallyUniversal

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace Functor

open _root_.CategoryTheory.Functor

/-- The strict arrow range of a functor `U : C ⥤ D`: the morphism property on `D` consisting of
all morphisms of the form `U.map u` for some morphism `u : A₁ ⟶ A₂` in `C`. -/
@[expose]
def arrowRange (U : C ⥤ D) : _root_.CategoryTheory.MorphismProperty D :=
  (⊤ : _root_.CategoryTheory.MorphismProperty C).strictMap U

/-- Definitional equality for `Functor.arrowRange`. -/
lemma arrowRange_def (U : C ⥤ D) :
    arrowRange U = (⊤ : _root_.CategoryTheory.MorphismProperty C).strictMap U :=
  rfl

/-- Every morphism `U.map u` lies in `Functor.arrowRange U`. -/
@[simp, grind ←]
lemma map_mem_arrowRange (U : C ⥤ D) {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    arrowRange U (U.map u) :=
  _root_.CategoryTheory.MorphismProperty.map_mem_strictMap ⊤ U u trivial

/-- Membership criterion for `Functor.arrowRange U`: a morphism `f : X ⟶ Y` in `D` lies in
`Functor.arrowRange U` if and only if there exists `u : A₁ ⟶ A₂` in `C` with
`Arrow.mk f = Arrow.mk (U.map u)`. -/
@[grind =]
theorem mem_arrowRange_iff (U : C ⥤ D) {X Y : D} (f : X ⟶ Y) :
    arrowRange U f ↔ ∃ (A₁ A₂ : C) (u : A₁ ⟶ A₂), Arrow.mk f = Arrow.mk (U.map u) := by
  constructor
  · rintro ⟨_⟩
    exact ⟨_, _, _, rfl⟩
  · rintro ⟨A₁, A₂, u, h⟩
    rw [← (arrowRange U).arrow_mk_mem_toSet_iff, h,
      _root_.CategoryTheory.MorphismProperty.arrow_mk_mem_toSet_iff]
    exact map_mem_arrowRange U u

end Functor

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- A morphism `n : B ⟶ C'` in `D` is diagonally universal with respect to `U : C ⥤ D` if it has
the unique left lifting property against `U.map u` for every morphism `u : A₁ ⟶ A₂` in `C`. -/
@[expose]
def isDiagonallyUniversal (U : C ⥤ D) : _root_.CategoryTheory.MorphismProperty D :=
  fun _ _ n ↦ ∀ {A₁ A₂ : C} (u : A₁ ⟶ A₂), HasUniqueLiftingProperty n (U.map u)

/-- Definitional equality for `MorphismProperty.isDiagonallyUniversal`. -/
lemma isDiagonallyUniversal_def (U : C ⥤ D) :
    isDiagonallyUniversal U =
      fun _ _ n ↦ ∀ {A₁ A₂ : C} (u : A₁ ⟶ A₂), HasUniqueLiftingProperty n (U.map u) :=
  rfl

/-- Membership criterion for `isDiagonallyUniversal U`: a morphism `n` is diagonally universal
with respect to `U` if and only if `HasUniqueLiftingProperty n (U.map u)` holds for every
morphism `u` in `C`. -/
@[grind =]
lemma mem_isDiagonallyUniversal_iff (U : C ⥤ D) {X Y : D} (n : X ⟶ Y) :
    isDiagonallyUniversal U n ↔ ∀ {A₁ A₂ : C} (u : A₁ ⟶ A₂), HasUniqueLiftingProperty n (U.map u) :=
  Iff.rfl

/-- The diagonally universal morphisms with respect to `U : C ⥤ D` coincide with the unique left
lifting class `(Functor.arrowRange U).ullp` against the strict arrow range of `U`. -/
theorem isDiagonallyUniversal_eq_ullp (U : C ⥤ D) :
    isDiagonallyUniversal U = (Functor.arrowRange U).ullp := by
  ext X Y n
  constructor
  · intro hn _ _ _ ⟨_⟩
    exact hn _
  · intro hn A₁ A₂ u
    exact hn (U.map u) (Functor.map_mem_arrowRange U u)

/-- Closing `Functor.arrowRange U` under arrow isomorphisms does not change the class of diagonally
universal morphisms: `isDiagonallyUniversal U = ((⊤ : MorphismProperty C).map U).ullp`. -/
theorem isDiagonallyUniversal_eq_map_top_ullp (U : C ⥤ D) :
    isDiagonallyUniversal U = ((⊤ : _root_.CategoryTheory.MorphismProperty C).map U).ullp := by
  rw [isDiagonallyUniversal_eq_ullp, Functor.arrowRange_def, map_eq_isoClosure, ullp_isoClosure]

/-- Every isomorphism in `D` is diagonally universal with respect to `U`. -/
theorem isomorphisms_le_isDiagonallyUniversal (U : C ⥤ D) :
    isomorphisms D ≤ isDiagonallyUniversal U := by
  rw [isDiagonallyUniversal_eq_ullp]
  exact isomorphisms_le_ullp (Functor.arrowRange U)

/-- `isDiagonallyUniversal U` contains identities and is closed under composition. -/
instance isDiagonallyUniversal_isMultiplicative (U : C ⥤ D) :
    (isDiagonallyUniversal U).IsMultiplicative :=
  isDiagonallyUniversal_eq_ullp U ▸ inferInstance

/-- Right cancellation for diagonally universal morphisms: if `n` and `n ≫ m` are diagonally
universal with respect to `U`, then so is `m`. -/
instance isDiagonallyUniversal_hasOfPrecompProperty (U : C ⥤ D) :
    (isDiagonallyUniversal U).HasOfPrecompProperty (isDiagonallyUniversal U) :=
  isDiagonallyUniversal_eq_ullp U ▸ inferInstance

/-- Standalone right cancellation for diagonally universal morphisms: if `n` and `n ≫ m` are
diagonally universal with respect to `U`, then `m` is diagonally universal with respect to `U`. -/
theorem isDiagonallyUniversal_of_precomp (U : C ⥤ D) {X Y Z : D} {n : X ⟶ Y} {m : Y ⟶ Z}
    (hn : isDiagonallyUniversal U n) (hnm : isDiagonallyUniversal U (n ≫ m)) :
    isDiagonallyUniversal U m :=
  _root_.CategoryTheory.MorphismProperty.of_precomp
    (isDiagonallyUniversal U) (W' := isDiagonallyUniversal U) n m hn hnm

/-- `isDiagonallyUniversal U` is closed under retracts in `Arrow D`. -/
instance isDiagonallyUniversal_isStableUnderRetracts (U : C ⥤ D) :
    (isDiagonallyUniversal U).IsStableUnderRetracts :=
  isDiagonallyUniversal_eq_ullp U ▸ inferInstance

/-- `isDiagonallyUniversal U` is stable under cobase change along pushouts. -/
instance isDiagonallyUniversal_isStableUnderCobaseChange (U : C ⥤ D) :
    (isDiagonallyUniversal U).IsStableUnderCobaseChange :=
  isDiagonallyUniversal_eq_ullp U ▸ inferInstance

/-- `isDiagonallyUniversal U` is stable under colimits of arbitrary shape `J`. -/
instance isDiagonallyUniversal_isStableUnderColimitsOfShape (U : C ⥤ D)
    (J : Type u'') [Category.{v''} J] :
    (isDiagonallyUniversal U).IsStableUnderColimitsOfShape J :=
  isDiagonallyUniversal_eq_ullp U ▸ inferInstance

/-- `isDiagonallyUniversal U` is closed under colimits of arbitrary shape `J` in `Arrow D`. -/
instance isClosedUnderColimitsOfShape_isDiagonallyUniversal_arrowObj (U : C ⥤ D)
    (J : Type u'') [Category.{v''} J] [HasColimitsOfShape J D] :
    ((isDiagonallyUniversal U).commaObj (𝟭 D) (𝟭 D)).IsClosedUnderColimitsOfShape J :=
  isDiagonallyUniversal_eq_ullp U ▸ inferInstance

/-- Under an adjunction `F ⊣ U`, a morphism `n` in `D` is diagonally universal with respect to `U`
if and only if `F.map n` is an isomorphism in `C`. -/
theorem isDiagonallyUniversal_eq_inverseImage_isomorphisms {F : D ⥤ C} {U : C ⥤ D}
    (adj : F ⊣ U) :
    isDiagonallyUniversal U = (isomorphisms C).inverseImage F := by
  rw [isDiagonallyUniversal_eq_ullp, Functor.arrowRange_def, adj.ullp_strictMap, ullp_top]

end MorphismProperty

end DiagonallyUniversal

/-! ### Part 3: Relatively Full and Faithful Functors -/

section RelativelyFullFaithful

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace Functor

open _root_.CategoryTheory.Functor

/-- A functor `U : C ⥤ D` is relatively full and faithful if for every commutative triangle
`f ≫ U.map u₂ = U.map u₁` in `D` (with `u₁ : A₁ ⟶ A` and `u₂ : A₂ ⟶ A` in `C`), there exists a
unique morphism `u : A₁ ⟶ A₂` in `C` with `U.map u = f`. -/
@[expose]
def IsRelativelyFullFaithful (U : C ⥤ D) : Prop :=
  ∀ {A₁ A₂ A : C} (u₁ : A₁ ⟶ A) (u₂ : A₂ ⟶ A) (f : U.obj A₁ ⟶ U.obj A₂),
    f ≫ U.map u₂ = U.map u₁ → ∃! u : A₁ ⟶ A₂, U.map u = f

/-- Definitional equality for `Functor.IsRelativelyFullFaithful`. -/
lemma isRelativelyFullFaithful_def (U : C ⥤ D) :
    IsRelativelyFullFaithful U =
      ∀ {A₁ A₂ A : C} (u₁ : A₁ ⟶ A) (u₂ : A₂ ⟶ A) (f : U.obj A₁ ⟶ U.obj A₂),
        f ≫ U.map u₂ = U.map u₁ → ∃! u : A₁ ⟶ A₂, U.map u = f :=
  rfl

namespace IsRelativelyFullFaithful

/-- Every full and faithful functor is relatively full and faithful. -/
theorem of_fullyFaithful (U : C ⥤ D) [U.Full] [U.Faithful] :
    IsRelativelyFullFaithful U := fun {_ _ _} _ _ f _ ↦
  ⟨U.preimage f, U.map_preimage f, fun _ hu ↦ U.map_injective (hu.trans (U.map_preimage f).symm)⟩

/-- If `U` is relatively full and faithful and `f ≫ U.map u₂ = U.map u₁`, then the unique lift
`u : A₁ ⟶ A₂` of `f` automatically makes the triangle `u ≫ u₂ = u₁` commute in `C`. -/
theorem comp_eq_of_map_eq {U : C ⥤ D} (hU : IsRelativelyFullFaithful U)
    {A₁ A₂ A : C} {u₁ : A₁ ⟶ A} {u₂ : A₂ ⟶ A} {u : A₁ ⟶ A₂}
    (hcomm : U.map u ≫ U.map u₂ = U.map u₁) :
    u ≫ u₂ = u₁ := by
  obtain ⟨w, _, huniq⟩ := hU u₁ (𝟙 A) (U.map u₁) (by rw [U.map_id, comp_id])
  have hw₁ : u ≫ u₂ = w := huniq (u ≫ u₂) (by dsimp; rw [U.map_comp, hcomm])
  have hw₂ : u₁ = w := huniq u₁ rfl
  exact hw₁.trans hw₂.symm

/-- Strengthened existence-and-uniqueness characterization: for a relatively full and faithful
functor `U`, any triangle `f ≫ U.map u₂ = U.map u₁` in `D` lifts to a unique `u : A₁ ⟶ A₂` with
both `U.map u = f` and `u ≫ u₂ = u₁`. -/
theorem existsUnique_lift_comm {U : C ⥤ D} (hU : IsRelativelyFullFaithful U)
    {A₁ A₂ A : C} (u₁ : A₁ ⟶ A) (u₂ : A₂ ⟶ A) (f : U.obj A₁ ⟶ U.obj A₂)
    (hcomm : f ≫ U.map u₂ = U.map u₁) :
    ∃! u : A₁ ⟶ A₂, U.map u = f ∧ u ≫ u₂ = u₁ := by
  obtain ⟨u, hu, huniq⟩ := hU u₁ u₂ f hcomm
  refine ⟨u, ⟨hu, hU.comp_eq_of_map_eq (by rw [hu, hcomm])⟩, fun u' ⟨hu', _⟩ ↦ huniq u' hu'⟩

/-- Every relatively full and faithful functor is faithful: parallel morphisms with the same image
under `U` are equal. -/
theorem faithful {U : C ⥤ D} (hU : IsRelativelyFullFaithful U) : U.Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨w, _, huniq⟩ := hU f (𝟙 Y) (U.map f) (by rw [U.map_id, comp_id])
    exact (huniq f rfl).trans (huniq g h.symm).symm

/-- Every relatively full and faithful functor reflects isomorphisms (is conservative). -/
theorem reflectsIsomorphisms {U : C ⥤ D} (hU : IsRelativelyFullFaithful U) :
    U.ReflectsIsomorphisms where
  reflects {A₁ A₂} u (_ : IsIso (U.map u)) := by
    let g : U.obj A₂ ⟶ U.obj A₁ := _root_.CategoryTheory.inv (U.map u)
    obtain ⟨v, ⟨hv_map, hv_comp⟩, _⟩ :=
      hU.existsUnique_lift_comm (𝟙 A₂) u g (by dsimp [g]; rw [IsIso.inv_hom_id, U.map_id])
    have huv : u ≫ v = 𝟙 A₁ := by
      have : U.Faithful := hU.faithful
      exact U.map_injective
        (by rw [U.map_comp, hv_map]; dsimp [g]; rw [IsIso.hom_inv_id, U.map_id])
    exact ⟨v, huv, hv_comp⟩

end IsRelativelyFullFaithful

end Functor

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- A morphism of the form `U.map u` is diagonally universal with respect to `U` if and only if
`U.map u` is an isomorphism in `D`. -/
theorem isDiagonallyUniversal_map_iff_isIso_map (U : C ⥤ D) {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    isDiagonallyUniversal U (U.map u) ↔ IsIso (U.map u) := by
  constructor
  · intro h
    exact (hasUniqueLiftingProperty_self_iff (U.map u)).mp (h u)
  · intro h
    exact isomorphisms_le_isDiagonallyUniversal U (U.map u) h

/-- When `U : C ⥤ D` is relatively full and faithful, `U.map u` is diagonally universal with
respect to `U` if and only if `u` is an isomorphism in `C`. -/
theorem isDiagonallyUniversal_map_iff_isIso {U : C ⥤ D} (hU : Functor.IsRelativelyFullFaithful U)
    {A₁ A₂ : C} (u : A₁ ⟶ A₂) :
    isDiagonallyUniversal U (U.map u) ↔ IsIso u := by
  rw [isDiagonallyUniversal_map_iff_isIso_map]
  have := hU.reflectsIsomorphisms
  exact ⟨fun _ ↦ isIso_of_reflects_iso u U, fun _ ↦ inferInstance⟩

/-- If `U.map u` is diagonally universal with respect to a relatively full and faithful functor
`U`, then `u` is an isomorphism in `C`. -/
theorem isIso_of_isDiagonallyUniversal_map {U : C ⥤ D} (hU : Functor.IsRelativelyFullFaithful U)
    {A₁ A₂ : C} {u : A₁ ⟶ A₂} (hu : isDiagonallyUniversal U (U.map u)) :
    IsIso u :=
  (isDiagonallyUniversal_map_iff_isIso hU u).mp hu

end MorphismProperty

end RelativelyFullFaithful

/-! ### Part 4: Cross-Factorization Constraints, Coequalizers, and Simultaneous Orthogonality -/

section OrthogonalityLemmas

variable {C : Type u} [Category.{v} C]

namespace HasUniqueLiftingProperty

open _root_.CategoryTheory.HasUniqueLiftingProperty

/-- If `l ≫ f = r` and `HasUniqueLiftingProperty l r`, then `l` is a split monomorphism whose
retraction `d` also satisfies `d ≫ r = f`. -/
theorem exists_retraction_of_comp_eq {A B X : C} {l : A ⟶ X} {f : X ⟶ B} {r : A ⟶ B}
    [HasUniqueLiftingProperty l r] (hfac : l ≫ f = r) :
    ∃ d : X ⟶ A, l ≫ d = 𝟙 A ∧ d ≫ r = f := by
  have sq : CommSq (𝟙 A) l r f := ⟨by rw [id_comp, hfac]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- If `l ≫ f = r` and `HasUniqueLiftingProperty l r`, then `l` is a split monomorphism. -/
theorem isSplitMono_of_comp_eq {A B X : C} {l : A ⟶ X} {f : X ⟶ B} {r : A ⟶ B}
    [HasUniqueLiftingProperty l r] (hfac : l ≫ f = r) :
    IsSplitMono l := by
  obtain ⟨d, hd, _⟩ := exists_retraction_of_comp_eq hfac
  exact ⟨⟨{ retraction := d, id := hd }⟩⟩

/-- Dual to `exists_retraction_of_comp_eq`: if `f ≫ r = l` and `HasUniqueLiftingProperty l r`,
then `r` is a split epimorphism whose section `d` also satisfies `l ≫ d = f`. -/
theorem exists_section_of_comp_eq {A B X : C} {f : A ⟶ B} {r : B ⟶ X} {l : A ⟶ X}
    [HasUniqueLiftingProperty l r] (hfac : f ≫ r = l) :
    ∃ d : X ⟶ B, l ≫ d = f ∧ d ≫ r = 𝟙 X := by
  have sq : CommSq f l r (𝟙 X) := ⟨by rw [comp_id, hfac]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Dual to `isSplitMono_of_comp_eq`: if `f ≫ r = l` and `HasUniqueLiftingProperty l r`, then `r`
is a split epimorphism. -/
theorem isSplitEpi_of_comp_eq {A B X : C} {f : A ⟶ B} {r : B ⟶ X} {l : A ⟶ X}
    [HasUniqueLiftingProperty l r] (hfac : f ≫ r = l) :
    IsSplitEpi r := by
  obtain ⟨d, _, hd⟩ := exists_section_of_comp_eq hfac
  exact ⟨⟨{ section_ := d, id := hd }⟩⟩

/-- Diers's coequalizer lemma for unique diagonal lifting: if a parallel pair `a, b : X ⟶ Y` is
equalized by `l : Z ⟶ X` (`l ≫ a = l ≫ b`) and `HasUniqueLiftingProperty l r`, then any
coequalizer colimit `c` of `(a, b)` has `HasUniqueLiftingProperty c.π r`. -/
theorem of_isColimit_cofork {Z X Y A B : C} {a b : X ⟶ Y} {l : Z ⟶ X}
    (hl : l ≫ a = l ≫ b) {c : Cofork a b} (hc : IsColimit c) (r : A ⟶ B)
    [HasUniqueLiftingProperty l r] :
    HasUniqueLiftingProperty c.π r where
  toHasLiftingProperty := ⟨fun {f g} sq ↦ by
    have hfa : a ≫ f = b ≫ f := by
      have sq' : CommSq (l ≫ a ≫ f) l r (a ≫ c.π ≫ g) :=
        ⟨by rw [assoc, assoc, sq.w, ← assoc a, ← assoc l]⟩
      exact lift_eq_of_fac sq' (a ≫ f) (b ≫ f)
        rfl (by rw [assoc, sq.w])
        (by rw [← assoc, ← hl, assoc])
        (by rw [assoc, sq.w, ← assoc, ← c.condition, assoc])
    let d : c.pt ⟶ A := Cofork.IsColimit.desc hc f hfa
    have hπd : c.π ≫ d = f := Cofork.IsColimit.π_desc hc
    have hdr : d ≫ r = g := by
      have : Epi c.π := epi_of_isColimit_cofork hc
      exact (cancel_epi c.π).mp (by rw [← assoc, hπd, sq.w])
    exact ⟨⟨{ l := d, fac_left := hπd, fac_right := hdr }⟩⟩⟩
  subsingleton_liftStruct sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have : Epi c.π := epi_of_isColimit_cofork hc
    exact (cancel_epi c.π).mp (l₁.fac_left.trans l₂.fac_left.symm)⟩

/-- Chosen-coequalizer specialization of `HasUniqueLiftingProperty.of_isColimit_cofork`: if `l`
equalizes `a, b` and `HasUniqueLiftingProperty l r`, then
`HasUniqueLiftingProperty (coequalizer.π a b) r`. -/
theorem coequalizer_pi {Z X Y A B : C} {a b : X ⟶ Y} [HasCoequalizer a b] {l : Z ⟶ X}
    (hl : l ≫ a = l ≫ b) (r : A ⟶ B) [HasUniqueLiftingProperty l r] :
    HasUniqueLiftingProperty (coequalizer.π a b) r :=
  of_isColimit_cofork hl (coequalizerIsCoequalizer a b) r

/-- Dual to `HasUniqueLiftingProperty.of_isColimit_cofork`: if a parallel pair `a, b : X ⟶ Y` is
coequalized by `r : Y ⟶ W` (`a ≫ r = b ≫ r`) and `HasUniqueLiftingProperty l r`, then any
equalizer limit `c` of `(a, b)` has `HasUniqueLiftingProperty l c.ι`. -/
theorem of_isLimit_fork {X Y W A B : C} {a b : X ⟶ Y} {r : Y ⟶ W}
    (hr : a ≫ r = b ≫ r) {c : Fork a b} (hc : IsLimit c) (l : A ⟶ B)
    [HasUniqueLiftingProperty l r] :
    HasUniqueLiftingProperty l c.ι where
  toHasLiftingProperty := ⟨fun {f g} sq ↦ by
    have hga : g ≫ a = g ≫ b := by
      have sq' : CommSq (f ≫ c.ι ≫ a) l r (g ≫ a ≫ r) :=
        ⟨by rw [← assoc, ← assoc, sq.w, assoc, assoc]⟩
      exact lift_eq_of_fac sq' (g ≫ a) (g ≫ b)
        (by rw [← assoc, ← sq.w, assoc]) (assoc g a r)
        (by rw [← assoc, ← sq.w, assoc, c.condition]) (by rw [assoc, hr])
    let d : B ⟶ c.pt := Fork.IsLimit.lift hc g hga
    have hdι : d ≫ c.ι = g := Fork.IsLimit.lift_ι hc
    have hld : l ≫ d = f := by
      have : Mono c.ι := mono_of_isLimit_fork hc
      exact (cancel_mono c.ι).mp (by rw [assoc, hdι, sq.w])
    exact ⟨⟨{ l := d, fac_left := hld, fac_right := hdι }⟩⟩⟩
  subsingleton_liftStruct sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have : Mono c.ι := mono_of_isLimit_fork hc
    exact (cancel_mono c.ι).mp (l₁.fac_right.trans l₂.fac_right.symm)⟩

/-- Chosen-equalizer specialization of `HasUniqueLiftingProperty.of_isLimit_fork`: if `r`
coequalizes `a, b` and `HasUniqueLiftingProperty l r`, then
`HasUniqueLiftingProperty l (equalizer.ι a b)`. -/
theorem equalizer_ι {X Y W A B : C} {a b : X ⟶ Y} [HasEqualizer a b] {r : Y ⟶ W}
    (hr : a ≫ r = b ≫ r) (l : A ⟶ B) [HasUniqueLiftingProperty l r] :
    HasUniqueLiftingProperty l (equalizer.ι a b) :=
  of_isLimit_fork hr (equalizerIsEqualizer a b) l

/-- Simultaneous left equalization and right coequalization forces equality: if `l ≫ a = l ≫ b`,
`a ≫ r = b ≫ r`, and `HasUniqueLiftingProperty l r`, then `a = b`. Notice this holds in any
category without assuming existence of equalizers or coequalizers. -/
theorem eq_of_equalizes_of_coequalizes {Z X Y W : C} {l : Z ⟶ X} {a b : X ⟶ Y} {r : Y ⟶ W}
    [HasUniqueLiftingProperty l r] (hl : l ≫ a = l ≫ b) (hr : a ≫ r = b ≫ r) :
    a = b := by
  have sq : CommSq (l ≫ a) l r (a ≫ r) := ⟨assoc l a r⟩
  exact lift_eq_of_fac sq a b rfl rfl hl.symm hr.symm

end HasUniqueLiftingProperty

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- If `l ≫ f = r` with `l ∈ W.ullp` and `r ∈ W`, then `l` is a split monomorphism (and `f`
factors through `r`). -/
theorem isSplitMono_of_mem_left_of_fac_right {W : _root_.CategoryTheory.MorphismProperty C}
    {A B X : C} {l : A ⟶ X} {f : X ⟶ B} {r : A ⟶ B}
    (hl : W.ullp l) (hr : W r) (hfac : l ≫ f = r) :
    IsSplitMono l := by
  have : HasUniqueLiftingProperty l r := hl r hr
  exact HasUniqueLiftingProperty.isSplitMono_of_comp_eq hfac

/-- If `f ≫ r = l` with `l ∈ W` and `r ∈ W.urlp`, then `r` is a split epimorphism (and `f`
factors through `l`). -/
theorem isSplitEpi_of_mem_right_of_fac_left {W : _root_.CategoryTheory.MorphismProperty C}
    {A B X : C} {f : A ⟶ B} {r : B ⟶ X} {l : A ⟶ X}
    (hl : W l) (hr : W.urlp r) (hfac : f ≫ r = l) :
    IsSplitEpi r := by
  have : HasUniqueLiftingProperty l r := hr l hl
  exact HasUniqueLiftingProperty.isSplitEpi_of_comp_eq hfac

/-- If `l ≫ a = l ≫ b` with `l ∈ W.ullp`, then the coequalizer projection `coequalizer.π a b`
lies in `W.ullp`. -/
theorem coequalizer_pi_mem_ullp {W : _root_.CategoryTheory.MorphismProperty C}
    {Z X Y : C} {a b : X ⟶ Y} [HasCoequalizer a b] {l : Z ⟶ X}
    (hl : l ≫ a = l ≫ b) (hlW : W.ullp l) :
    W.ullp (coequalizer.π a b) := fun _ _ r hr ↦ by
  have : HasUniqueLiftingProperty l r := hlW r hr
  exact HasUniqueLiftingProperty.coequalizer_pi hl r

/-- Dual to `coequalizer_pi_mem_ullp`: if `a ≫ r = b ≫ r` with `r ∈ W.urlp`, then the equalizer
inclusion `equalizer.ι a b` lies in `W.urlp`. -/
theorem equalizer_ι_mem_urlp {W : _root_.CategoryTheory.MorphismProperty C}
    {X Y W' : C} {a b : X ⟶ Y} [HasEqualizer a b] {r : Y ⟶ W'}
    (hr : a ≫ r = b ≫ r) (hrW : W.urlp r) :
    W.urlp (equalizer.ι a b) := fun _ _ l hl ↦ by
  have : HasUniqueLiftingProperty l r := hrW l hl
  exact HasUniqueLiftingProperty.equalizer_ι hr l

/-- If two parallel morphisms `a, b : X ⟶ Y` are simultaneously equalized by `l ∈ W.ullp` and
coequalized by `r ∈ W`, then `a = b`. -/
theorem eq_of_equalizes_of_coequalizes {W : _root_.CategoryTheory.MorphismProperty C}
    {Z X Y W' : C} {l : Z ⟶ X} {a b : X ⟶ Y} {r : Y ⟶ W'}
    (hlW : W.ullp l) (hrW : W r) (hl : l ≫ a = l ≫ b) (hr : a ≫ r = b ≫ r) :
    a = b := by
  have : HasUniqueLiftingProperty l r := hlW r hrW
  exact HasUniqueLiftingProperty.eq_of_equalizes_of_coequalizes hl hr

namespace IsOrthogonalFactorization

open _root_.CategoryTheory.MorphismProperty.IsOrthogonalFactorization

/-- In an orthogonal factorization system `(W₁, W₂)`, if `l ≫ f = r` with `l ∈ W₁` and `r ∈ W₂`,
then `l` is a split monomorphism. -/
theorem isSplitMono_of_comp_eq {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {A B X : C} {l : A ⟶ X} {f : X ⟶ B} {r : A ⟶ B}
    (hl : W₁ l) (hr : W₂ r) (hfac : l ≫ f = r) :
    IsSplitMono l := by
  have : HasUniqueLiftingProperty l r := hasUniqueLiftingProperty_of_mem l r hl hr
  exact HasUniqueLiftingProperty.isSplitMono_of_comp_eq hfac

/-- In an orthogonal factorization system `(W₁, W₂)`, if `f ≫ r = l` with `l ∈ W₁` and `r ∈ W₂`,
then `r` is a split epimorphism. -/
theorem isSplitEpi_of_comp_eq {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {A B X : C} {f : A ⟶ B} {r : B ⟶ X} {l : A ⟶ X}
    (hl : W₁ l) (hr : W₂ r) (hfac : f ≫ r = l) :
    IsSplitEpi r := by
  have : HasUniqueLiftingProperty l r := hasUniqueLiftingProperty_of_mem l r hl hr
  exact HasUniqueLiftingProperty.isSplitEpi_of_comp_eq hfac

/-- In an orthogonal factorization system `(W₁, W₂)`, if `l ∈ W₁` equalizes `a, b`, then
`coequalizer.π a b ∈ W₁`. -/
theorem coequalizer_pi_mem_left {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {Z X Y : C} {a b : X ⟶ Y} [HasCoequalizer a b] {l : Z ⟶ X}
    (hl : l ≫ a = l ≫ b) (hlW : W₁ l) :
    W₁ (coequalizer.π a b) := by
  rw [← ullp_eq_of_isOrthogonalFactorization W₁ W₂] at hlW ⊢
  exact coequalizer_pi_mem_ullp hl hlW

/-- In an orthogonal factorization system `(W₁, W₂)`, if `r ∈ W₂` coequalizes `a, b`, then
`equalizer.ι a b ∈ W₂`. -/
theorem equalizer_ι_mem_right {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y W' : C} {a b : X ⟶ Y} [HasEqualizer a b] {r : Y ⟶ W'}
    (hr : a ≫ r = b ≫ r) (hrW : W₂ r) :
    W₂ (equalizer.ι a b) := by
  rw [← urlp_eq_of_isOrthogonalFactorization W₁ W₂] at hrW ⊢
  exact equalizer_ι_mem_urlp hr hrW

/-- In an orthogonal factorization system `(W₁, W₂)`, if `a, b` are equalized by `l ∈ W₁` and
coequalized by `r ∈ W₂`, then `a = b`. -/
theorem eq_of_equalizes_of_coequalizes {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {Z X Y W' : C} {l : Z ⟶ X} {a b : X ⟶ Y} {r : Y ⟶ W'}
    (hlW : W₁ l) (hrW : W₂ r) (hl : l ≫ a = l ≫ b) (hr : a ≫ r = b ≫ r) :
    a = b := by
  have : HasUniqueLiftingProperty l r := hasUniqueLiftingProperty_of_mem l r hlW hrW
  exact HasUniqueLiftingProperty.eq_of_equalizes_of_coequalizes hl hr

end IsOrthogonalFactorization

end MorphismProperty

end OrthogonalityLemmas

/-! ### Part 5: Concrete Nontrivial Witnesses -/

section Witnesses

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

private def diagWitnessSurj : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private def diagWitnessInj : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private instance instEpiDiagWitnessSurj : Epi diagWitnessSurj.{u} :=
  (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
    cases b
    · exact ⟨ULift.up 1, rfl⟩
    · exact ⟨ULift.up 0, rfl⟩

private instance instMonoDiagWitnessInj : Mono diagWitnessInj.{u} :=
  (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
    have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
    cases x₁ <;> cases x₂
    · rfl
    · exact absurd (congrArg Fin.val hval) (by decide)
    · exact absurd (congrArg Fin.val hval) (by decide)
    · rfl

private lemma not_isIso_diagWitnessSurj : ¬ IsIso diagWitnessSurj.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    ((isIso_iff_bijective _).mp h).1 rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

private lemma not_isIso_diagWitnessInj : ¬ IsIso diagWitnessInj.{u} := fun h ↦ by
  obtain ⟨⟨x⟩, hx⟩ := ((isIso_iff_bijective _).mp h).2 (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

/-- The wide-subcategory inclusion `U = wideSubcategoryInclusion (monomorphisms (Type u))` into
`Type u` has `isDiagonallyUniversal U = epimorphisms (Type u)`. -/
theorem isDiagonallyUniversal_wideSubcategoryInclusion_monomorphisms_type :
    isDiagonallyUniversal (wideSubcategoryInclusion (monomorphisms (Type u))) =
      epimorphisms (Type u) := by
  apply le_antisymm
  · intro X Y n hn
    rw [← ullp_eq_of_isOrthogonalFactorization (epimorphisms (Type u)) (monomorphisms (Type u))]
    intro A B p hp
    exact hn (A₁ := ⟨A⟩) (A₂ := ⟨B⟩) ⟨p, hp⟩
  · intro X Y n hn A₁ A₂ u
    have : Epi n := hn
    have : Mono ((wideSubcategoryInclusion (monomorphisms (Type u))).map u) := u.property
    exact hasUniqueLiftingProperty_of_epi_of_mono_type n _

/-- The wide-subcategory inclusion `wideSubcategoryInclusion (monomorphisms (Type u))` is
relatively full and faithful even though it is not full. -/
theorem isRelativelyFullFaithful_wideSubcategoryInclusion_monomorphisms_type :
    Functor.IsRelativelyFullFaithful (wideSubcategoryInclusion (monomorphisms (Type u))) := by
  intro A₁ A₂ A u₁ u₂ f hcomm
  have hf_mono : Mono f := by
    have h₁ : Mono (f ≫ u₂.hom) := by
      change Mono (f ≫ (wideSubcategoryInclusion (monomorphisms (Type u))).map u₂)
      rw [hcomm]
      exact u₁.property
    exact mono_of_mono f u₂.hom
  refine ⟨⟨f, hf_mono⟩, rfl, fun _ hu ↦ ?_⟩
  exact WideSubcategory.hom_ext (P := monomorphisms (Type u)) hu

/-- The wide-subcategory inclusion `wideSubcategoryInclusion (monomorphisms (Type u))` is not full
(witnessed by a non-injective surjection between nontrivial types). -/
theorem not_full_wideSubcategoryInclusion_monomorphisms_type :
    ¬ (wideSubcategoryInclusion (monomorphisms (Type u))).Full := fun hfull ↦ by
  let A₁ : WideSubcategory (monomorphisms (Type u)) := ⟨ULift.{u} (Fin 3)⟩
  let A₂ : WideSubcategory (monomorphisms (Type u)) := ⟨ULift.{u} Bool⟩
  let u : A₁ ⟶ A₂ :=
    (wideSubcategoryInclusion (monomorphisms (Type u))).preimage diagWitnessSurj.{u}
  have hu_mono : Mono diagWitnessSurj.{u} := by
    rw [← (wideSubcategoryInclusion (monomorphisms (Type u))).map_preimage diagWitnessSurj.{u}]
    exact u.property
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    (mono_iff_injective _).mp hu_mono rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

/-- Non-trivial satisfiability witness for `isDiagonallyUniversal`: for the inclusion
`U = wideSubcategoryInclusion (monomorphisms (Type u))`, the diagonally universal class is
strictly larger than `isomorphisms (Type u)` and strictly smaller than `⊤`. -/
theorem exists_nontrivial_isDiagonallyUniversal :
    ∃ (X Y : Type u) (n : X ⟶ Y) (m : Y ⟶ X),
      ¬ IsIso n ∧
        isDiagonallyUniversal (wideSubcategoryInclusion (monomorphisms (Type u))) n ∧
        ¬ isDiagonallyUniversal (wideSubcategoryInclusion (monomorphisms (Type u))) m := by
  refine ⟨ULift.{u} (Fin 3), ULift.{u} Bool, diagWitnessSurj.{u}, diagWitnessInj.{u},
    not_isIso_diagWitnessSurj, ?_, ?_⟩
  · rw [isDiagonallyUniversal_wideSubcategoryInclusion_monomorphisms_type]
    exact inferInstance
  · rw [isDiagonallyUniversal_wideSubcategoryInclusion_monomorphisms_type]
    intro hepi
    have hiso : IsIso diagWitnessInj.{u} :=
      (isIso_iff_bijective _).mpr ⟨(mono_iff_injective _).mp inferInstance,
        (epi_iff_surjective _).mp hepi⟩
    exact not_isIso_diagWitnessInj hiso

/-- Non-trivial satisfiability witness showing `Functor.IsRelativelyFullFaithful` is strictly
weaker than `Functor.Full`: `wideSubcategoryInclusion (monomorphisms (Type u))` is relatively
full and faithful yet not full. -/
theorem exists_nontrivial_isRelativelyFullFaithful :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (U : C ⥤ Type u),
      Functor.IsRelativelyFullFaithful U ∧ ¬ U.Full :=
  ⟨WideSubcategory (monomorphisms (Type u)), inferInstance,
    wideSubcategoryInclusion (monomorphisms (Type u)),
    isRelativelyFullFaithful_wideSubcategoryInclusion_monomorphisms_type,
    not_full_wideSubcategoryInclusion_monomorphisms_type⟩

end MorphismProperty

end Witnesses

end PaperLib.CategoryTheory
