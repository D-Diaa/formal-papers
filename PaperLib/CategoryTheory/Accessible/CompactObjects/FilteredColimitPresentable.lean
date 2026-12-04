/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.Presentable.CardinalFilteredPresentation
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Compact Objects and Filtered Colimit Presentations

This module develops the theory of finitely presentable (compact) objects (`IsFinitelyPresentable`
from `Mathlib.CategoryTheory.Presentable.Finite`) in arbitrary categories and their canonical
filtered colimit presentations over comma categories, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Factorization Criterion and Hom--Colimit Bijection**:
   Characterization of `IsFinitelyPresentable.{w} X` via factorization and local equalization over
   `w`-small filtered cocones
   (`PaperLib.CategoryTheory.Accessible.isFinitelyPresentable_iff_factorization`) and the canonical
   hom--colimit bijection (`PaperLib.CategoryTheory.Accessible.homColimitEquiv`).
2. **Closure Under Split Epimorphisms and Finite Colimits**:
   Stability of finitely presentable objects under isomorphism equivalences, split epimorphisms,
   arbitrary finite colimits
   (`PaperLib.CategoryTheory.Accessible.finitelyPresentable_closed_finiteColimits`), and concrete
   finite colimit shapes (initial objects, binary and finite coproducts, coequalizers, and
   pushouts).
3. **Adjunctions and Reflection**:
   Preservation by left adjoints whose right adjoint preserves `w`-small filtered colimits, and
   reflection by fully faithful functors preserving `w`-small filtered colimits.
4. **Canonical Comma-Category Filtered Presentations**:
   Definition of `PaperLib.CategoryTheory.Accessible.canonicalCommaDiagram` and
   `PaperLib.CategoryTheory.Accessible.canonicalCommaCocone` over `CostructuredArrow ι Y`,
   equivalence between density of `ι` and colimiting canonical cocones, filteredness of
   `CostructuredArrow P.ι Y` for finite-colimit-closed subcategories `P`, and recognition criteria
   for finitely accessible and locally finitely presentable categories.
5. **Concrete Type-Theoretic Characterizations**:
   Equivalence between `IsFinitelyPresentable.{u} X` and `Finite X` in `Type u`, concrete positive
   and negative results (`PUnit`, `ULift Bool`, `ULift (Fin n)`, `ULift ℕ`), and the canonical
   filtered colimit presentation in `Type u`.

## Main definitions

* `PaperLib.CategoryTheory.Accessible.homColimitEquiv`: canonical bijection between `X ⟶ c.pt` and
  `colimit (D ⋙ coyoneda.obj (op X))` when `X` is finitely presentable and `c` is a filtered
  colimit cocone.
* `PaperLib.CategoryTheory.Accessible.canonicalCommaDiagram`: diagram `CostructuredArrow ι Y ⥤ C`
  sending `(X, f : ι.obj X ⟶ Y)` to `ι.obj X`.
* `PaperLib.CategoryTheory.Accessible.canonicalCommaCocone`: canonical cocone over
  `canonicalCommaDiagram ι Y` with vertex `Y` and leg `f.hom` at `f`.
* `PaperLib.CategoryTheory.Accessible.isColimitCanonicalCommaCoconeOfIsDense`: colimit witness for
  `canonicalCommaCocone ι Y` when `ι` is dense.
* `PaperLib.CategoryTheory.Accessible.canonicalCommaCoconeIsColimitOfIsFinitelyAccessible`:
  colimit witness for `canonicalCommaCocone` over finitely presentable objects in a finitely
  accessible category.
* `PaperLib.CategoryTheory.Accessible.isColimitCanonicalCommaCoconeType`: canonical colimit
  presentation of any `X : Type u` by finite types mapping into `X`.

## Main results

* `PaperLib.CategoryTheory.Accessible.isFinitelyPresentable_iff_factorization`: factorization and
  local-equalization characterization of `IsFinitelyPresentable.{w}`.
* `PaperLib.CategoryTheory.Accessible.finitelyPresentable_iff_of_iso`,
  `PaperLib.CategoryTheory.Accessible.finitelyPresentable_of_splitEpi`,
  `PaperLib.CategoryTheory.Accessible.finitelyPresentable_closed_finiteColimits`,
  `PaperLib.CategoryTheory.Accessible.instIsClosedUnderFiniteColimitsIsFinitelyPresentable`:
  invariance under isomorphism, split epimorphisms, and finite colimits.
* `PaperLib.CategoryTheory.Accessible.finitelyPresentable_leftAdjoint_obj`,
  `PaperLib.CategoryTheory.Accessible.finitelyPresentable_of_isLeftAdjoint`,
  `PaperLib.CategoryTheory.Accessible.finitelyPresentable_of_fullyFaithful_preservesFiltered`:
  preservation by left adjoints and reflection by fully faithful filtered-colimit-preserving
  functors.
* `PaperLib.CategoryTheory.Accessible.isDense_iff_nonempty_isColimit_canonicalCommaCocone`,
  `PaperLib.CategoryTheory.Accessible.isFiltered_costructuredArrow_of_closed_finiteColimits`,
  `PaperLib.CategoryTheory.Accessible.canonical_filtered_presentation_of_dense_finitelyPresentable`,
  `PaperLib.CategoryTheory.Accessible.isFinitelyAccessibleCategory_of_dense_finitelyPresentable`,
  `PaperLib.CategoryTheory.Accessible.isLocallyFinitelyPresentable_of_dense_finitelyPresentable`:
  comma-category filtered presentations and recognition of finitely accessible and locally finitely
  presentable categories.
* `PaperLib.CategoryTheory.Accessible.isFinitelyPresentable_type_iff_finite`: characterization of
  finitely presentable objects in `Type u` as finite types.

## References

* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994],
  London Mathematical Society Lecture Note Series 189, Cambridge University Press, 1994,
  Chapters 1–2, ISBN 0-521-42261-2, doi:10.1017/CBO9780511600579.

## Tags

compact object, finitely presentable, filtered colimit, accessible category, locally finitely
presentable, dense functor, comma category
-/

public section

universe w v' v u' u

open CategoryTheory Limits Opposite Cardinal

namespace PaperLib.CategoryTheory.Accessible

attribute [local instance] Cardinal.fact_isRegular_aleph0

section CompactObjects

/-- Exact factorization and local-equalization characterization of finitely presentable objects:
`X` is finitely presentable if and only if for every `w`-small filtered colimit cocone `c`,
every morphism `X ⟶ c.pt` factors through some leg `c.ι.app j`, and any two parallel factorizations
into `D.obj i₁` and `D.obj i₂` with equal composites in `c.pt` are equalized in `D`. -/
theorem isFinitelyPresentable_iff_factorization
    {C : Type u} [Category.{v} C] (X : C) :
    IsFinitelyPresentable.{w} X ↔
      ∀ (J : Type w) [SmallCategory J] [IsFiltered J]
        (D : J ⥤ C) (c : Cocone D), IsColimit c →
        (∀ f : X ⟶ c.pt, ∃ (j : J) (p : X ⟶ D.obj j), p ≫ c.ι.app j = f) ∧
        (∀ {i₁ i₂ : J} (f₁ : X ⟶ D.obj i₁) (f₂ : X ⟶ D.obj i₂),
          f₁ ≫ c.ι.app i₁ = f₂ ≫ c.ι.app i₂ →
          ∃ (k : J) (u : i₁ ⟶ k) (v : i₂ ⟶ k), f₁ ≫ D.map u = f₂ ≫ D.map v) := by
  constructor
  · intro hX J _ _ D c hc
    have : IsFinitelyPresentable.{w} X := hX
    exact ⟨fun f ↦ IsFinitelyPresentable.exists_hom_of_isColimit hc f,
      fun f₁ f₂ hf ↦ IsFinitelyPresentable.exists_eq_of_isColimit hc f₁ f₂ hf⟩
  · intro h
    rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
    refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
    refine ⟨Types.FilteredColimit.isColimitOf (D ⋙ coyoneda.obj (op X))
      ((coyoneda.obj (op X)).mapCocone c) (fun f ↦ ?_) (fun i₁ i₂ f₁ f₂ hf ↦ ?_)⟩
    · obtain ⟨j, p, hp⟩ := (h J D c hc).1 f
      exact ⟨j, p, hp.symm⟩
    · obtain ⟨k, u, v, huv⟩ := (h J D c hc).2 f₁ f₂ hf
      exact ⟨k, u, v, huv⟩

/-- Canonical bijection between `X ⟶ c.pt` and `colimit (D ⋙ coyoneda.obj (op X))` when `X` is
finitely presentable and `c` is a colimit cocone of a filtered diagram `D`. -/
noncomputable def homColimitEquiv
    {C : Type u} [Category.{v} C] {X : C} [IsFinitelyPresentable.{w} X]
    {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ coyoneda.obj (op X))] :
    (X ⟶ c.pt) ≃ colimit (D ⋙ coyoneda.obj (op X)) :=
  (IsColimit.coconePointUniqueUpToIso
    (isColimitOfPreserves (coyoneda.obj (op X)) hc)
    (colimit.isColimit (D ⋙ coyoneda.obj (op X)))).toEquiv

/-- Action of `homColimitEquiv` on a morphism factored through a cocone leg `c.ι.app j`. -/
@[simp]
theorem homColimitEquiv_comp_iota
    {C : Type u} [Category.{v} C] {X : C} [IsFinitelyPresentable.{w} X]
    {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ coyoneda.obj (op X))]
    (j : J) (f : X ⟶ D.obj j) :
    homColimitEquiv hc (f ≫ c.ι.app j) = colimit.ι (D ⋙ coyoneda.obj (op X)) j f := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfPreserves (coyoneda.obj (op X)) hc)
    (colimit.isColimit (D ⋙ coyoneda.obj (op X))) j
  exact congr($h f)

/-- Action of `(homColimitEquiv hc).symm` on a colimit injection `colimit.ι _ j f`. -/
theorem homColimitEquiv_symm_iota
    {C : Type u} [Category.{v} C] {X : C} [IsFinitelyPresentable.{w} X]
    {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    [HasColimit (D ⋙ coyoneda.obj (op X))]
    (j : J) (f : X ⟶ D.obj j) :
    (homColimitEquiv hc).symm (colimit.ι (D ⋙ coyoneda.obj (op X)) j f) =
      f ≫ c.ι.app j := by
  rw [Equiv.symm_apply_eq]
  exact (homColimitEquiv_comp_iota hc j f).symm

end CompactObjects

section ClosureProperties

/-- Isomorphic objects are simultaneously finitely presentable. -/
theorem finitelyPresentable_iff_of_iso
    {C : Type u} [Category.{v} C] {X Y : C} (e : X ≅ Y) :
    IsFinitelyPresentable.{w} X ↔ IsFinitelyPresentable.{w} Y :=
  ⟨fun _ ↦ isCardinalPresentable_of_iso e ℵ₀, fun _ ↦ isCardinalPresentable_of_iso e.symm ℵ₀⟩

/-- Finitely presentable objects are closed under split epimorphic quotients. -/
theorem finitelyPresentable_of_splitEpi
    {C : Type u} [Category.{v} C] {X Y : C} (p : X ⟶ Y) [IsSplitEpi p]
    (hX : IsFinitelyPresentable.{w} X) :
    IsFinitelyPresentable.{w} Y := by
  have : IsCardinalPresentable.{w} X ℵ₀ := hX
  exact (⟨section_ p, p, IsSplitEpi.id p⟩ : Retract Y X).isCardinalPresentable ℵ₀

/-- The arrow category of any finite category has cardinality strictly less than `ℵ₀`. -/
theorem hasCardinalLT_arrow_of_finCategory
    (K : Type u') [SmallCategory K] [FinCategory K] :
    HasCardinalLT (Arrow K) Cardinal.aleph0.{w} := by
  simp only [hasCardinalLT_aleph0_iff]
  infer_instance

/-- Finitely presentable objects in a locally `w`-small category are closed under arbitrary finite
colimits. -/
theorem finitelyPresentable_closed_finiteColimits
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {K : Type u'} [SmallCategory K] [FinCategory K]
    (Y : K ⥤ C) (c : Cocone Y) (hc : IsColimit c)
    (hY : ∀ k, IsFinitelyPresentable.{w} (Y.obj k)) :
    IsFinitelyPresentable.{w} c.pt := by
  have : ∀ k, IsCardinalPresentable.{w} (Y.obj k) ℵ₀ := hY
  exact isCardinalPresentable_of_isColimit c hc ℵ₀ (hasCardinalLT_arrow_of_finCategory K)

/-- For any finite category `K`, the property `ObjectProperty.isFinitelyPresentable.{w} C` is
closed under colimits of shape `K`. -/
theorem isClosedUnderFiniteColimits_isFinitelyPresentable
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (K : Type u') [SmallCategory K] [FinCategory K] :
    (ObjectProperty.isFinitelyPresentable.{w} C).IsClosedUnderColimitsOfShape K where
  colimitsOfShape_le := by
    rintro X ⟨hX⟩
    exact finitelyPresentable_closed_finiteColimits hX.diag hX.cocone hX.isColimit hX.prop_diag_obj

/-- Scoped typeclass instance showing `ObjectProperty.isFinitelyPresentable.{w} C` is closed under
all finite colimits when `C` is locally `w`-small. -/
scoped instance instIsClosedUnderFiniteColimitsIsFinitelyPresentable
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C] :
    (ObjectProperty.isFinitelyPresentable.{w} C).IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape K _ _ :=
    isClosedUnderFiniteColimits_isFinitelyPresentable K

/-- Every initial object in a locally `w`-small category is finitely presentable. -/
theorem finitelyPresentable_of_isInitial
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X : C} (hX : IsInitial X) :
    IsFinitelyPresentable.{w} X := by
  have := isClosedUnderFiniteColimits_isFinitelyPresentable.{w} (C := C) (Discrete.{0} PEmpty)
  exact (ObjectProperty.isFinitelyPresentable.{w} C).prop_of_isInitial X hX

/-- The chosen initial object `⊥_ C` in a locally `w`-small category is finitely presentable. -/
theorem finitelyPresentable_initial
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C] [HasInitial C] :
    IsFinitelyPresentable.{w} (⊥_ C) :=
  finitelyPresentable_of_isInitial initialIsInitial

/-- The point of a colimiting binary cofan of finitely presentable objects is finitely
presentable. -/
theorem finitelyPresentable_of_isBinaryCofan
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y : C} {B : BinaryCofan X Y} (hB : IsColimit B)
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y) :
    IsFinitelyPresentable.{w} B.pt := by
  have := isClosedUnderFiniteColimits_isFinitelyPresentable.{w} (C := C) (Discrete WalkingPair)
  exact (ObjectProperty.isFinitelyPresentable.{w} C).prop_of_isColimit_binaryCofan hB hX hY

/-- The binary coproduct of two finitely presentable objects is finitely presentable. -/
theorem finitelyPresentable_coprod
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y : C} [HasBinaryCoproduct X Y]
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y) :
    IsFinitelyPresentable.{w} (X ⨿ Y) :=
  finitelyPresentable_of_isBinaryCofan (colimit.isColimit (pair X Y)) hX hY

/-- The point of a colimiting cofork of finitely presentable objects is finitely presentable. -/
theorem finitelyPresentable_of_isColimit_cofork
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y : C} {f g : X ⟶ Y} {c : Cofork f g} (hc : IsColimit c)
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y) :
    IsFinitelyPresentable.{w} c.pt := by
  refine finitelyPresentable_closed_finiteColimits (parallelPair f g) c hc ?_
  rintro (_ | _)
  · exact hX
  · exact hY

/-- The coequalizer of two morphisms between finitely presentable objects is finitely
presentable. -/
theorem finitelyPresentable_coequalizer
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y : C} (f g : X ⟶ Y) [HasCoequalizer f g]
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y) :
    IsFinitelyPresentable.{w} (coequalizer f g) :=
  finitelyPresentable_of_isColimit_cofork (colimit.isColimit (parallelPair f g)) hX hY

/-- The point of a colimiting pushout cocone of finitely presentable objects is finitely
presentable. -/
theorem finitelyPresentable_of_isColimit_pushoutCocone
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z} {c : PushoutCocone f g} (hc : IsColimit c)
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y)
    (hZ : IsFinitelyPresentable.{w} Z) :
    IsFinitelyPresentable.{w} c.pt := by
  refine finitelyPresentable_closed_finiteColimits (span f g) c hc ?_
  rintro (_ | _ | _)
  · exact hX
  · exact hY
  · exact hZ

/-- The pushout of two morphisms among finitely presentable objects is finitely presentable. -/
theorem finitelyPresentable_pushout
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) [HasPushout f g]
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y)
    (hZ : IsFinitelyPresentable.{w} Z) :
    IsFinitelyPresentable.{w} (pushout f g) :=
  finitelyPresentable_of_isColimit_pushoutCocone (colimit.isColimit (span f g)) hX hY hZ

/-- The point of a colimiting finite cofan of finitely presentable objects is finitely
presentable. -/
theorem finitelyPresentable_of_isColimit_cofan
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {ι : Type u'} [Finite ι] {f : ι → C} {c : Cofan f} (hc : IsColimit c)
    (hf : ∀ i, IsFinitelyPresentable.{w} (f i)) :
    IsFinitelyPresentable.{w} c.pt :=
  (ObjectProperty.isFinitelyPresentable.{w} C).prop_of_isColimit_cofan hc hf

/-- Any finite coproduct of finitely presentable objects is finitely presentable. -/
theorem finitelyPresentable_sigma
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {ι : Type u'} [Finite ι] {f : ι → C} [HasCoproduct f]
    (hf : ∀ i, IsFinitelyPresentable.{w} (f i)) :
    IsFinitelyPresentable.{w} (∐ f) :=
  (ObjectProperty.isFinitelyPresentable.{w} C).prop_coproduct hf

end ClosureProperties

section AdjunctionsAndReflection

/-- If `adj : F ⊣ G` and `G` preserves `w`-small filtered colimits, then `F` preserves
`w`-finitely presentable objects. -/
theorem finitelyPresentable_leftAdjoint_obj
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [PreservesFilteredColimitsOfSize.{w, w} G]
    {X : C} (hX : IsFinitelyPresentable.{w} X) :
    IsFinitelyPresentable.{w} (F.obj X) := by
  have : IsCardinalPresentable.{w} X ℵ₀ := hX
  have : G.IsCardinalAccessible.{w} ℵ₀ :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr ‹_›
  exact adj.isCardinalPresentable_leftAdjoint_obj ℵ₀ X

/-- A left adjoint functor whose right adjoint preserves `w`-small filtered colimits preserves
`w`-finitely presentable objects. -/
theorem finitelyPresentable_of_isLeftAdjoint
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) [F.IsLeftAdjoint]
    [PreservesFilteredColimitsOfSize.{w, w} F.rightAdjoint]
    {X : C} (hX : IsFinitelyPresentable.{w} X) :
    IsFinitelyPresentable.{w} (F.obj X) :=
  finitelyPresentable_leftAdjoint_obj (Adjunction.ofIsLeftAdjoint F) hX

/-- A fully faithful functor preserving `w`-small filtered colimits reflects `w`-finitely
presentable objects. -/
theorem finitelyPresentable_of_fullyFaithful_preservesFiltered
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (G : D ⥤ C) [G.Full] [G.Faithful]
    [PreservesFilteredColimitsOfSize.{w, w} G]
    {Y : D} (hGY : IsFinitelyPresentable.{w} (G.obj Y)) :
    IsFinitelyPresentable.{w} Y := by
  rw [isFinitelyPresentable_iff_factorization]
  intro J _ _ F c hc
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  have hfact := (isFinitelyPresentable_iff_factorization.{w} (G.obj Y)).mp hGY J
    (F ⋙ G) (G.mapCocone c) hcG
  refine ⟨fun f ↦ ?_, fun {i₁ i₂} f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, q, hq⟩ := hfact.1 (G.map f)
    refine ⟨j, G.preimage q, G.map_injective ?_⟩
    simpa using hq
  · have hfG : G.map f₁ ≫ (G.mapCocone c).ι.app i₁ = G.map f₂ ≫ (G.mapCocone c).ι.app i₂ := by
      simpa using congrArg G.map hf
    obtain ⟨k, u, v, huv⟩ := hfact.2 (G.map f₁) (G.map f₂) hfG
    refine ⟨k, u, v, G.map_injective ?_⟩
    simpa using huv

end AdjunctionsAndReflection

section CanonicalCommaPresentation

/-- The canonical diagram `CostructuredArrow ι Y ⥤ C` sending `(X, f : ι.obj X ⟶ Y)` to
`ι.obj X`. -/
@[expose]
def canonicalCommaDiagram
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) (Y : C) : CostructuredArrow ι Y ⥤ C :=
  CostructuredArrow.proj ι Y ⋙ ι

/-- Object action of `canonicalCommaDiagram`. -/
@[simp]
theorem canonicalCommaDiagram_obj
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) (Y : C) (f : CostructuredArrow ι Y) :
    (canonicalCommaDiagram ι Y).obj f = ι.obj f.left :=
  rfl

/-- Morphism action of `canonicalCommaDiagram`. -/
@[simp]
theorem canonicalCommaDiagram_map
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) (Y : C) {f g : CostructuredArrow ι Y} (φ : f ⟶ g) :
    (canonicalCommaDiagram ι Y).map φ = ι.map φ.left :=
  rfl

/-- The canonical cocone over `canonicalCommaDiagram ι Y` with vertex `Y` and leg `f.hom` at
`f : CostructuredArrow ι Y`. -/
@[expose]
def canonicalCommaCocone
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) (Y : C) : Cocone (canonicalCommaDiagram ι Y) where
  pt := Y
  ι :=
    { app f := f.hom
      naturality _ _ φ := by simp }

/-- Vertex of `canonicalCommaCocone`. -/
@[simp]
theorem canonicalCommaCocone_pt
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) (Y : C) :
    (canonicalCommaCocone ι Y).pt = Y :=
  rfl

/-- Leg of `canonicalCommaCocone` at `f : CostructuredArrow ι Y`. -/
@[simp]
theorem canonicalCommaCocone_iota_app
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) (Y : C) (f : CostructuredArrow ι Y) :
    (canonicalCommaCocone ι Y).ι.app f = f.hom :=
  rfl

/-- If `ι : G ⥤ C` is dense, then for every `Y : C`, the canonical comma cocone
`canonicalCommaCocone ι Y` is a colimit cocone. -/
noncomputable def isColimitCanonicalCommaCoconeOfIsDense
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) [ι.IsDense] (Y : C) :
    IsColimit (canonicalCommaCocone ι Y) :=
  IsColimit.ofIsoColimit ((Functor.denseAtEquiv ι Y) (ι.denseAt Y))
    (Cocone.ext (Iso.refl Y) (fun _ ↦ by simp))

/-- A functor `ι : G ⥤ C` is dense if and only if `canonicalCommaCocone ι Y` is a colimit cocone
for every `Y : C`. -/
theorem isDense_iff_nonempty_isColimit_canonicalCommaCocone
    {G : Type u'} [Category.{v'} G] {C : Type u} [Category.{v} C]
    (ι : G ⥤ C) :
    ι.IsDense ↔ ∀ Y : C, Nonempty (IsColimit (canonicalCommaCocone ι Y)) := by
  constructor
  · intro _ Y
    exact ⟨isColimitCanonicalCommaCoconeOfIsDense ι Y⟩
  · intro h
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨hc⟩ := h Y
    rw [Functor.isDenseAt_iff]
    exact ⟨IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl Y) (fun _ ↦ by simp))⟩

/-- If `C` has initial objects, binary coproducts, and coequalizers, and `P : ObjectProperty C`
is closed under initial objects, binary coproducts, and coequalizers, then the comma category
`CostructuredArrow P.ι Y` is filtered for every `Y : C`. -/
theorem isFiltered_costructuredArrow_of_closed_initial_coprod_coequalizer
    {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C] [HasCoequalizers C]
    (P : ObjectProperty C)
    [P.IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty)]
    [P.IsClosedUnderBinaryCoproducts]
    [P.IsClosedUnderColimitsOfShape WalkingParallelPair]
    (Y : C) :
    IsFiltered (CostructuredArrow P.ι Y) where
  nonempty :=
    ⟨CostructuredArrow.mk (Y := (⟨⊥_ C, P.prop_initial⟩ : P.FullSubcategory)) (initial.to Y)⟩
  cocone_objs f g := by
    let Z : P.FullSubcategory :=
      ⟨f.left.obj ⨿ g.left.obj, P.prop_coprod f.left.obj g.left.obj f.left.property g.left.property⟩
    let W : CostructuredArrow P.ι Y :=
      CostructuredArrow.mk (Y := Z) (coprod.desc f.hom g.hom)
    exact ⟨W, CostructuredArrow.homMk (ObjectProperty.homMk coprod.inl),
      CostructuredArrow.homMk (ObjectProperty.homMk coprod.inr), trivial⟩
  cocone_maps {f g} u v := by
    have hPcoeq : P (coequalizer u.left.hom v.left.hom) := by
      refine P.prop_colimit (parallelPair u.left.hom v.left.hom) ?_
      rintro (_ | _)
      · exact f.left.property
      · exact g.left.property
    let Z : P.FullSubcategory := ⟨coequalizer u.left.hom v.left.hom, hPcoeq⟩
    have hw : u.left.hom ≫ g.hom = v.left.hom ≫ g.hom :=
      (CostructuredArrow.w u).trans (CostructuredArrow.w v).symm
    let W : CostructuredArrow P.ι Y :=
      CostructuredArrow.mk (Y := Z) (coequalizer.desc g.hom hw)
    refine ⟨W, CostructuredArrow.homMk
      (ObjectProperty.homMk (coequalizer.π u.left.hom v.left.hom)), ?_⟩
    ext
    exact coequalizer.condition u.left.hom v.left.hom

/-- If `C` has finite colimits and `P : ObjectProperty C` is closed under finite colimits, then
`CostructuredArrow P.ι Y` is filtered for every `Y : C`. -/
theorem isFiltered_costructuredArrow_of_closed_finiteColimits
    {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (P : ObjectProperty C) [P.IsClosedUnderFiniteColimits] (Y : C) :
    IsFiltered (CostructuredArrow P.ι Y) :=
  isFiltered_costructuredArrow_of_closed_initial_coprod_coequalizer P Y

/-- An essentially `w`-small dense subcategory `P` of `w`-finitely presentable objects whose
comma categories `CostructuredArrow P.ι Y` are filtered is an `ℵ₀`-filtered generator. -/
theorem isCardinalFilteredGenerator_of_dense_finitelyPresentable
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (P : ObjectProperty C) [ObjectProperty.EssentiallySmall.{w} P]
    [P.ι.IsDense] (hP : P ≤ ObjectProperty.isFinitelyPresentable.{w} C)
    [∀ Y : C, IsFiltered (CostructuredArrow P.ι Y)] :
    P.IsCardinalFilteredGenerator Cardinal.aleph0.{w} := by
  have : ∀ Y : C, IsCardinalFiltered (CostructuredArrow P.ι Y) Cardinal.aleph0.{w} := fun Y ↦
    (isCardinalFiltered_aleph0_iff (CostructuredArrow P.ι Y)).mpr inferInstance
  exact IsCardinalFilteredGenerator.of_isDense_ι P Cardinal.aleph0.{w} hP

/-- If `C` is locally `w`-small and admits an essentially `w`-small dense subcategory `P` of
`w`-finitely presentable objects with filtered comma categories `CostructuredArrow P.ι Y`, then
`C` has an `ℵ₀`-filtered generator, every `w`-finitely presentable object is a retract of an
object in `P`, and every object `Y` is the colimit of `canonicalCommaDiagram P.ι Y`. -/
theorem canonical_filtered_presentation_of_dense_finitelyPresentable
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (P : ObjectProperty C) [ObjectProperty.EssentiallySmall.{w} P]
    [P.ι.IsDense] (hP : P ≤ ObjectProperty.isFinitelyPresentable.{w} C)
    [∀ Y : C, IsFiltered (CostructuredArrow P.ι Y)] :
    P.IsCardinalFilteredGenerator Cardinal.aleph0.{w} ∧
      HasCardinalFilteredGenerator C Cardinal.aleph0.{w} ∧
      ObjectProperty.isFinitelyPresentable.{w} C = P.retractClosure ∧
      ∀ Y : C, Nonempty (IsColimit (canonicalCommaCocone P.ι Y)) := by
  have hGen : P.IsCardinalFilteredGenerator Cardinal.aleph0.{w} :=
    isCardinalFilteredGenerator_of_dense_finitelyPresentable P hP
  refine ⟨hGen, hGen.hasCardinalFilteredGenerator, ?_,
    fun Y ↦ ⟨isColimitCanonicalCommaCoconeOfIsDense P.ι Y⟩⟩
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
  exact hGen.isPresentable_eq_retractClosure

/-- A locally `w`-small category with `w`-small filtered colimits and an essentially `w`-small
dense subcategory of `w`-finitely presentable objects with filtered comma categories is finitely
accessible. -/
theorem isFinitelyAccessibleCategory_of_dense_finitelyPresentable
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    [HasFilteredColimitsOfSize.{w, w} C]
    (P : ObjectProperty C) [ObjectProperty.EssentiallySmall.{w} P]
    [P.ι.IsDense] (hP : P ≤ ObjectProperty.isFinitelyPresentable.{w} C)
    [∀ Y : C, IsFiltered (CostructuredArrow P.ι Y)] :
    IsFinitelyAccessibleCategory.{w} C :=
  { toHasCardinalFilteredGenerator :=
      (canonical_filtered_presentation_of_dense_finitelyPresentable P hP).2.1
    toHasCardinalFilteredColimits :=
      HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr ‹_› }

/-- A locally `w`-small cocomplete category with an essentially `w`-small dense subcategory of
`w`-finitely presentable objects with filtered comma categories is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_dense_finitelyPresentable
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    [HasColimitsOfSize.{w, w} C]
    (P : ObjectProperty C) [ObjectProperty.EssentiallySmall.{w} P]
    [P.ι.IsDense] (hP : P ≤ ObjectProperty.isFinitelyPresentable.{w} C)
    [∀ Y : C, IsFiltered (CostructuredArrow P.ι Y)] :
    IsLocallyFinitelyPresentable.{w} C :=
  { toHasCardinalFilteredGenerator :=
      (canonical_filtered_presentation_of_dense_finitelyPresentable P hP).2.1 }

/-- In a finitely accessible category `C`, for every object `Y : C`, the comma category of
finitely presentable objects over `Y` is filtered and `canonicalCommaCocone` is a colimit
cocone. -/
theorem canonical_filtered_colimit_isFinitelyAccessible
    {C : Type u} [Category.{v} C] [IsFinitelyAccessibleCategory.{w} C] (Y : C) :
    IsFiltered (CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} C).ι Y) ∧
      Nonempty (IsColimit (canonicalCommaCocone
        (ObjectProperty.isFinitelyPresentable.{w} C).ι Y)) :=
  ⟨inferInstance, ⟨isColimitCanonicalCommaCoconeOfIsDense _ Y⟩⟩

/-- Explicit colimit cocone witness for the canonical comma diagram of finitely presentable
objects over `Y` in a finitely accessible category. -/
noncomputable def canonicalCommaCoconeIsColimitOfIsFinitelyAccessible
    {C : Type u} [Category.{v} C] [IsFinitelyAccessibleCategory.{w} C] (Y : C) :
    IsColimit (canonicalCommaCocone (ObjectProperty.isFinitelyPresentable.{w} C).ι Y) :=
  isColimitCanonicalCommaCoconeOfIsDense _ Y

end CanonicalCommaPresentation

section TypeWitnesses

/-- In `Type u`, an object is finitely presentable at universe `u` if and only if it is finite. -/
theorem isFinitelyPresentable_type_iff_finite {X : Type u} :
    IsFinitelyPresentable.{u} X ↔ Finite X := by
  change IsCardinalPresentable.{u} X Cardinal.aleph0.{u} ↔ Finite X
  rw [Types.isCardinalPresentable_iff Cardinal.aleph0.{u}, hasCardinalLT_aleph0_iff]

/-- `PUnit.{u + 1}` is finitely presentable in `Type u`. -/
theorem isFinitelyPresentable_punit :
    IsFinitelyPresentable.{u} PUnit.{u + 1} :=
  isFinitelyPresentable_type_iff_finite.mpr inferInstance

/-- `ULift.{u} Bool` is finitely presentable in `Type u`. -/
theorem isFinitelyPresentable_bool :
    IsFinitelyPresentable.{u} (ULift.{u} Bool) :=
  isFinitelyPresentable_type_iff_finite.mpr inferInstance

/-- `ULift.{u} (Fin n)` is finitely presentable in `Type u` for every `n : ℕ`. -/
theorem isFinitelyPresentable_fin (n : ℕ) :
    IsFinitelyPresentable.{u} (ULift.{u} (Fin n)) :=
  isFinitelyPresentable_type_iff_finite.mpr inferInstance

/-- `ULift.{u} ℕ` is not finitely presentable in `Type u`. -/
theorem not_isFinitelyPresentable_ulift_nat :
    ¬ IsFinitelyPresentable.{u} (ULift.{u} ℕ) := by
  rw [isFinitelyPresentable_type_iff_finite]
  exact not_finite_iff_infinite.mpr inferInstance

-- Non-vacuity and sharpness witness: `Type u` contains both finitely presentable and
-- non-finitely-presentable objects.
example :
    ∃ (X Y : Type u), IsFinitelyPresentable.{u} X ∧ ¬ IsFinitelyPresentable.{u} Y :=
  ⟨PUnit.{u + 1}, ULift.{u} ℕ, isFinitelyPresentable_punit,
    not_isFinitelyPresentable_ulift_nat⟩

/-- Every type `X : Type u` is the canonical colimit of all finite types mapping into `X`. -/
noncomputable def isColimitCanonicalCommaCoconeType (X : Type u) :
    IsColimit (canonicalCommaCocone
      (ObjectProperty.isFinitelyPresentable.{u} (Type u)).ι X) :=
  isColimitCanonicalCommaCoconeOfIsDense _ X

end TypeWitnesses

end PaperLib.CategoryTheory.Accessible
