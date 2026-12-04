/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Presentable.DiagramCategories
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits

import PaperLib.CategoryTheory.Accessible.CompactObjects.FilteredColimitPresentable
import PaperLib.CategoryTheory.Presentable.Completeness
import PaperLib.CategoryTheory.Presentable.Presheaf
import PaperLib.CategoryTheory.Presentable.WellCopowered
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Gabriel–Ulmer Duality, Orthogonality Reflection, and Accessible Adjoints

Foundations of Gabriel–Ulmer duality and Adámek–Rosický orthogonality theory under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `PaperLib.CategoryTheory.Accessible.LexFunctor`,
   `PaperLib.CategoryTheory.Accessible.LexPresheaf`, closure under `{w, w}`-limits and filtered
   colimits, and `PaperLib.CategoryTheory.Accessible.lexShrinkYoneda : D ⥤ LexPresheaf.{w} D`.
2. Codiagonal augmentation `PaperLib.CategoryTheory.Accessible.withCodiagonals`, lifting
   characterization, smallness/presentability, and Adámek–Rosický reflection
   `PaperLib.CategoryTheory.Accessible.smallOrthogonalityClass_reflective`.
3. Gabriel–Ulmer duality
   `PaperLib.CategoryTheory.Accessible.gabrielUlmer_lexPresheaf_locallyFPEquiv`,
   `PaperLib.CategoryTheory.Accessible.gabrielUlmerLexEquiv`, and identification of compact objects
   in `LexPresheaf.{w} D`.
4. Accessible Adjoint Functor Theorem
   `PaperLib.CategoryTheory.Accessible.accessibleFunctor_adjointFunctorTheorem`.

## Main definitions

* `PaperLib.CategoryTheory.Accessible.LexFunctor`: full subcategory of finite-limit-preserving
  functors `K ⥤ Type w`.
* `PaperLib.CategoryTheory.Accessible.LexPresheaf`: full subcategory of finite-limit-preserving
  presheaves `Dᵒᵖ ⥤ Type w`.
* `PaperLib.CategoryTheory.Accessible.lexShrinkYoneda`: restricted shrunk Yoneda embedding
  `D ⥤ LexPresheaf.{w} D`.
* `PaperLib.CategoryTheory.Accessible.orthogonalClass`,
  `PaperLib.CategoryTheory.Accessible.withCodiagonals`: orthogonality class of `W` and its
  codiagonal augmentation.
* `PaperLib.CategoryTheory.Accessible.gabrielUlmerLexEquiv`: Gabriel–Ulmer equivalence
  `A ≌ LexPresheaf.{w} (PresentableSmallModel A ℵ₀)` for any locally finitely presentable `A`.

## Main results

* `PaperLib.CategoryTheory.Accessible.smallOrthogonalityClass_reflective`: Adámek–Rosický
  reflection theorem for small orthogonality classes between `μ`-presentable objects.
* `PaperLib.CategoryTheory.Accessible.gabrielUlmer_lexPresheaf_locallyFPEquiv`: Gabriel–Ulmer
  duality relating locally finitely presentable categories and `LexPresheaf.{w} D`.
* `PaperLib.CategoryTheory.Accessible.accessibleFunctor_adjointFunctorTheorem`: accessible left and
  right adjoint functor theorems for locally presentable categories.

## References

* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994],
  London Mathematical Society Lecture Note Series 189, Cambridge University Press, 1994,
  Chapters 1–2, ISBN 0-521-42261-2, doi:10.1017/CBO9780511600579.

## Tags

Gabriel-Ulmer duality, left-exact presheaf, orthogonality class, reflective subcategory, accessible
adjoint functor theorem
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

namespace PaperLib.CategoryTheory.Accessible

attribute [local instance] Cardinal.fact_isRegular_aleph0

universe t t' w v' v u' u

section LeftExactFunctorsAndPresheaves

/-- A functor `K ⥤ Type w` is left exact if it preserves all finite limits. -/
@[expose] def lexFunctorProperty (K : Type u') [Category.{v'} K] : ObjectProperty (K ⥤ Type w) :=
  fun F ↦ PreservesFiniteLimits F

/-- Definitional equality for `lexFunctorProperty`. -/
theorem lexFunctorProperty_def (K : Type u') [Category.{v'} K] :
    lexFunctorProperty.{w} K = fun F ↦ PreservesFiniteLimits F := rfl

/-- Membership characterization for `lexFunctorProperty`. -/
@[simp] theorem lexFunctorProperty_iff (K : Type u') [Category.{v'} K] (F : K ⥤ Type w) :
    lexFunctorProperty.{w} K F ↔ PreservesFiniteLimits F := Iff.rfl

/-- Full subcategory of left-exact functors `K ⥤ Type w`. -/
@[pp_with_univ] abbrev LexFunctor (K : Type u') [Category.{v'} K] :=
  (lexFunctorProperty.{w} K).FullSubcategory

/-- Smart constructor for `LexFunctor`. -/
@[expose] def lexFunctorMk {K : Type u'} [Category.{v'} K] (F : K ⥤ Type w)
    [PreservesFiniteLimits F] : LexFunctor.{w} K := ⟨F, ‹_›⟩

/-- Underlying functor of `lexFunctorMk`. -/
@[simp] theorem lexFunctorMk_obj {K : Type u'} [Category.{v'} K] (F : K ⥤ Type w)
    [PreservesFiniteLimits F] : (lexFunctorMk F).obj = F := rfl

/-- Morphism extensionality for `LexFunctor`. -/
theorem lexFunctor_hom_ext {K : Type u'} [Category.{v'} K] {F G : LexFunctor.{w} K}
    {α β : F ⟶ G} (h : α.hom = β.hom) : α = β :=
  ObjectProperty.hom_ext (lexFunctorProperty.{w} K) h

/-- Underlying functor of a `LexFunctor` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsLexFunctorObj {K : Type u'} [Category.{v'} K]
    (F : LexFunctor.{w} K) : PreservesFiniteLimits F.obj := F.property

/-- A presheaf `Dᵒᵖ ⥤ Type w` is left exact if it preserves all finite limits. -/
@[expose] def lexPresheafProperty (D : Type u') [Category.{v'} D] :
    ObjectProperty (Dᵒᵖ ⥤ Type w) := fun F ↦ PreservesFiniteLimits F

/-- Definitional equality for `lexPresheafProperty`. -/
theorem lexPresheafProperty_def (D : Type u') [Category.{v'} D] :
    lexPresheafProperty.{w} D = fun F ↦ PreservesFiniteLimits F := rfl

/-- Membership characterization for `lexPresheafProperty`. -/
@[simp] theorem lexPresheafProperty_iff (D : Type u') [Category.{v'} D] (F : Dᵒᵖ ⥤ Type w) :
    lexPresheafProperty.{w} D F ↔ PreservesFiniteLimits F := Iff.rfl

/-- Full subcategory of left-exact presheaves `Dᵒᵖ ⥤ Type w`. -/
@[pp_with_univ] abbrev LexPresheaf (D : Type u') [Category.{v'} D] :=
  (lexPresheafProperty.{w} D).FullSubcategory

/-- Smart constructor for `LexPresheaf`. -/
@[expose] def lexPresheafMk {D : Type u'} [Category.{v'} D] (F : Dᵒᵖ ⥤ Type w)
    [PreservesFiniteLimits F] : LexPresheaf.{w} D := ⟨F, ‹_›⟩

/-- Underlying presheaf of `lexPresheafMk`. -/
@[simp] theorem lexPresheafMk_obj {D : Type u'} [Category.{v'} D] (F : Dᵒᵖ ⥤ Type w)
    [PreservesFiniteLimits F] : (lexPresheafMk F).obj = F := rfl

/-- Morphism extensionality for `LexPresheaf`. -/
theorem lexPresheaf_hom_ext {D : Type u'} [Category.{v'} D] {F G : LexPresheaf.{w} D}
    {α β : F ⟶ G} (h : α.hom = β.hom) : α = β :=
  ObjectProperty.hom_ext (lexPresheafProperty.{w} D) h

/-- Underlying presheaf of a `LexPresheaf` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsLexPresheafObj {D : Type u'} [Category.{v'} D]
    (F : LexPresheaf.{w} D) : PreservesFiniteLimits F.obj := F.property

/-- An `ObjectProperty C` is closed under limits of size `{t, t'}`. -/
@[expose] def IsClosedUnderLimitsOfSize {C : Type u} [Category.{v} C]
    (P : ObjectProperty C) : Prop :=
  ∀ (J : Type t') [Category.{t} J], P.IsClosedUnderLimitsOfShape J

/-- Definitional characterization of `IsClosedUnderLimitsOfSize`. -/
theorem isClosedUnderLimitsOfSize_iff {C : Type u} [Category.{v} C] (P : ObjectProperty C) :
    IsClosedUnderLimitsOfSize.{t, t'} P ↔
      ∀ (J : Type t') [Category.{t} J], P.IsClosedUnderLimitsOfShape J := Iff.rfl

private theorem lexFunctorProperty_eq_preservesFiniteLimits (K : Type u') [Category.{v'} K] :
    lexFunctorProperty.{w} K = ObjectProperty.preservesFiniteLimits := by
  ext F; exact (ObjectProperty.preservesFiniteLimits_iff F).symm

/-- `lexFunctorProperty` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsLexFunctorProperty
    (K : Type u') [Category.{v'} K] : (lexFunctorProperty.{w} K).IsClosedUnderIsomorphisms := by
  rw [lexFunctorProperty_eq_preservesFiniteLimits]; infer_instance

/-- `lexFunctorProperty` is stable under retracts. -/
scoped instance instIsStableUnderRetractsLexFunctorProperty
    (K : Type u') [Category.{v'} K] : (lexFunctorProperty.{w} K).IsStableUnderRetracts := by
  rw [lexFunctorProperty_eq_preservesFiniteLimits]; infer_instance

/-- `lexPresheafProperty` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsLexPresheafProperty
    (D : Type u') [Category.{v'} D] : (lexPresheafProperty.{w} D).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((lexFunctorProperty.{w} Dᵒᵖ).IsClosedUnderIsomorphisms)

/-- `lexPresheafProperty` is stable under retracts. -/
scoped instance instIsStableUnderRetractsLexPresheafProperty
    (D : Type u') [Category.{v'} D] : (lexPresheafProperty.{w} D).IsStableUnderRetracts :=
  inferInstanceAs ((lexFunctorProperty.{w} Dᵒᵖ).IsStableUnderRetracts)

private noncomputable def coneRestrictionFromLimit
    {K : Type u'} [Category.{v'} K] {J : Type t'} [Category.{t} J]
    {D : J ⥤ K ⥤ Type w} (pCone : Cone D) {L : Type} [SmallCategory L] {H : L ⥤ K}
    (s : Cone (H ⋙ pCone.pt)) (j : J) : Cone (H ⋙ D.obj j) where
  pt := s.pt
  π :=
    { app l := s.π.app l ≫ (pCone.π.app j).app (H.obj l)
      naturality {l₁ l₂} u := by
        have hs := s.π.naturality u
        have hpnat := (pCone.π.app j).naturality (H.map u)
        dsimp at hs hpnat ⊢; simp only [Category.id_comp] at hs ⊢
        rw [hs, Category.assoc, hpnat, Category.assoc] }

private noncomputable def coneLiftAtVertex
    {K : Type u'} [Category.{v'} K] {J : Type t'} [Category.{t} J]
    {D : J ⥤ K ⥤ Type w} (pCone : Cone D) (hD : ∀ j : J, PreservesFiniteLimits (D.obj j))
    {L : Type} [SmallCategory L] [FinCategory L] {H : L ⥤ K} {c : Cone H} (hc : IsLimit c)
    (s : Cone (H ⋙ pCone.pt)) : Cone (D ⋙ (evaluation K (Type w)).obj c.pt) where
  pt := s.pt
  π :=
    { app j :=
        have _ := hD j
        (isLimitOfPreserves (D.obj j) hc).lift (coneRestrictionFromLimit pCone s j)
      naturality {j₁ j₂} a := by
        let hcJ₁ : IsLimit ((D.obj j₁).mapCone c) :=
          have _ := hD j₁; isLimitOfPreserves (D.obj j₁) hc
        let hcJ₂ : IsLimit ((D.obj j₂).mapCone c) :=
          have _ := hD j₂; isLimitOfPreserves (D.obj j₂) hc
        dsimp; apply hcJ₂.hom_ext; intro l
        have hfac₁ := hcJ₁.fac (coneRestrictionFromLimit pCone s j₁) l
        have hfac₂ := hcJ₂.fac (coneRestrictionFromLimit pCone s j₂) l
        have hnat := (D.map a).naturality (c.π.app l)
        have hpw := congr_app (pCone.w a) (H.obj l)
        dsimp [coneRestrictionFromLimit] at hfac₁ hfac₂ hnat hpw ⊢
        simp only [Category.id_comp]
        rw [hfac₂, Category.assoc, ← hnat, ← Category.assoc, hfac₁, Category.assoc, hpw] }

private noncomputable def isLimitMapConeOfPointwiseLimit
    {K : Type u'} [Category.{v'} K] {J : Type t'} [Category.{t} J] [HasLimitsOfShape J (Type w)]
    {D : J ⥤ K ⥤ Type w} {pCone : Cone D} (hp : IsLimit pCone)
    (hD : ∀ j : J, PreservesFiniteLimits (D.obj j))
    {L : Type} [SmallCategory L] [FinCategory L] {H : L ⥤ K} {c : Cone H} (hc : IsLimit c) :
    IsLimit (pCone.pt.mapCone c) := by
  have evalIsLimit (k : K) : IsLimit (((evaluation K (Type w)).obj k).mapCone pCone) :=
    isLimitOfPreserves ((evaluation K (Type w)).obj k) hp
  refine
    { lift := fun s ↦ (evalIsLimit c.pt).lift (coneLiftAtVertex pCone hD hc s)
      fac := fun s l ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · apply (evalIsLimit (H.obj l)).hom_ext; intro j
    have _ := hD j
    let hcJ : IsLimit ((D.obj j).mapCone c) := isLimitOfPreserves (D.obj j) hc
    let f₀ : s.pt ⟶ pCone.pt.obj c.pt := (evalIsLimit c.pt).lift (coneLiftAtVertex pCone hD hc s)
    have hnat : pCone.pt.map (c.π.app l) ≫ (pCone.π.app j).app (H.obj l) =
        (pCone.π.app j).app c.pt ≫ (D.obj j).map (c.π.app l) :=
      (pCone.π.app j).naturality (c.π.app l)
    have hfacPt : f₀ ≫ (pCone.π.app j).app c.pt =
        hcJ.lift (coneRestrictionFromLimit pCone s j) :=
      (evalIsLimit c.pt).fac (coneLiftAtVertex pCone hD hc s) j
    have hfacJ : hcJ.lift (coneRestrictionFromLimit pCone s j) ≫ (D.obj j).map (c.π.app l) =
        s.π.app l ≫ (pCone.π.app j).app (H.obj l) :=
      hcJ.fac (coneRestrictionFromLimit pCone s j) l
    have h₁ : (f₀ ≫ pCone.pt.map (c.π.app l)) ≫ (pCone.π.app j).app (H.obj l) =
        f₀ ≫ (pCone.π.app j).app c.pt ≫ (D.obj j).map (c.π.app l) := by
      rw [Category.assoc, hnat]
    have h₂ : f₀ ≫ (pCone.π.app j).app c.pt ≫ (D.obj j).map (c.π.app l) =
        hcJ.lift (coneRestrictionFromLimit pCone s j) ≫ (D.obj j).map (c.π.app l) := by
      rw [← Category.assoc, hfacPt]; rfl
    exact h₁.trans (h₂.trans hfacJ)
  · apply (evalIsLimit c.pt).hom_ext; intro j
    have _ := hD j
    let hcJ : IsLimit ((D.obj j).mapCone c) := isLimitOfPreserves (D.obj j) hc
    let f₀ : s.pt ⟶ pCone.pt.obj c.pt := (evalIsLimit c.pt).lift (coneLiftAtVertex pCone hD hc s)
    have hfacPt : f₀ ≫ (pCone.π.app j).app c.pt =
        hcJ.lift (coneRestrictionFromLimit pCone s j) :=
      (evalIsLimit c.pt).fac (coneLiftAtVertex pCone hD hc s) j
    have hpt : m ≫ (pCone.π.app j).app c.pt = hcJ.lift (coneRestrictionFromLimit pCone s j) := by
      apply hcJ.hom_ext; intro l
      have hnat : pCone.pt.map (c.π.app l) ≫ (pCone.π.app j).app (H.obj l) =
          (pCone.π.app j).app c.pt ≫ (D.obj j).map (c.π.app l) :=
        (pCone.π.app j).naturality (c.π.app l)
      have hm_l : m ≫ pCone.pt.map (c.π.app l) = s.π.app l := hm l
      have hfacJ : hcJ.lift (coneRestrictionFromLimit pCone s j) ≫ (D.obj j).map (c.π.app l) =
          s.π.app l ≫ (pCone.π.app j).app (H.obj l) :=
        hcJ.fac (coneRestrictionFromLimit pCone s j) l
      have h₁ : (m ≫ (pCone.π.app j).app c.pt) ≫ (D.obj j).map (c.π.app l) =
          m ≫ pCone.pt.map (c.π.app l) ≫ (pCone.π.app j).app (H.obj l) := by
        rw [Category.assoc, ← hnat]
      have h₂ : m ≫ pCone.pt.map (c.π.app l) ≫ (pCone.π.app j).app (H.obj l) =
          s.π.app l ≫ (pCone.π.app j).app (H.obj l) := by
        rw [← Category.assoc, hm_l]
      exact h₁.trans (h₂.trans hfacJ.symm)
    exact hpt.trans hfacPt.symm

/-- `lexFunctorProperty` is closed under limits of any shape `J` with `Type w`-limits. -/
scoped instance instIsClosedUnderLimitsOfShapeLexFunctorProperty
    (K : Type u') [Category.{v'} K] (J : Type t') [Category.{t} J]
    [HasLimitsOfShape J (Type w)] :
    (lexFunctorProperty.{w} K).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro F ⟨p⟩; rw [lexFunctorProperty_iff]
    exact ⟨fun L _ _ ↦ ⟨fun {H} ↦ ⟨fun {c} hc ↦
      ⟨isLimitMapConeOfPointwiseLimit p.isLimit p.prop_diag_obj hc⟩⟩⟩⟩

/-- `lexFunctorProperty.{w} K` is closed under all `{w, w}`-limits. -/
theorem lexFunctorProperty_isClosedUnderLimitsOfSize (K : Type u') [Category.{v'} K] :
    IsClosedUnderLimitsOfSize.{w, w} (lexFunctorProperty.{w} K) := fun _ _ ↦ inferInstance

/-- `lexPresheafProperty` is closed under limits of any shape `J` with `Type w`-limits. -/
scoped instance instIsClosedUnderLimitsOfShapeLexPresheafProperty
    (D : Type u') [Category.{v'} D] (J : Type t') [Category.{t} J]
    [HasLimitsOfShape J (Type w)] :
    (lexPresheafProperty.{w} D).IsClosedUnderLimitsOfShape J :=
  inferInstanceAs ((lexFunctorProperty.{w} Dᵒᵖ).IsClosedUnderLimitsOfShape J)

/-- `lexPresheafProperty.{w} D` is closed under all `{w, w}`-limits. -/
theorem lexPresheafProperty_isClosedUnderLimitsOfSize (D : Type u') [Category.{v'} D] :
    IsClosedUnderLimitsOfSize.{w, w} (lexPresheafProperty.{w} D) :=
  lexFunctorProperty_isClosedUnderLimitsOfSize Dᵒᵖ

/-- `LexFunctor.{w} K` has all `{w, w}`-limits. -/
scoped instance instHasLimitsOfSizeLexFunctor (K : Type u') [Category.{v'} K] :
    HasLimitsOfSize.{w, w} (LexFunctor.{w} K) where
  has_limits_of_shape J _ := hasLimitsOfShape_of_closedUnderLimits J (lexFunctorProperty.{w} K)

/-- `LexPresheaf.{w} D` has all `{w, w}`-limits. -/
scoped instance instHasLimitsOfSizeLexPresheaf (D : Type u') [Category.{v'} D] :
    HasLimitsOfSize.{w, w} (LexPresheaf.{w} D) where
  has_limits_of_shape J _ := hasLimitsOfShape_of_closedUnderLimits J (lexPresheafProperty.{w} D)

/-- `lexFunctorProperty.{w} K` is closed under `ℵ₀`-filtered colimits in `K ⥤ Type w`. -/
scoped instance instIsClosedUnderCardinalFilteredColimitsLexFunctorProperty
    (K : Type u') [Category.{v'} K] :
    (lexFunctorProperty.{w} K).IsClosedUnderCardinalFilteredColimits Cardinal.aleph0.{w} := by
  refine ⟨fun J _ _ ↦ ⟨fun F ⟨p⟩ ↦ ?_⟩⟩
  have _ : IsFiltered J := (isCardinalFiltered_aleph0_iff J).mp inferInstance
  rw [lexFunctorProperty_iff]
  have _ : PreservesFiniteLimits p.diag.flip :=
    preservesFiniteLimits_of_evaluation p.diag.flip fun j ↦ p.prop_diag_obj j
  have _ : PreservesFiniteLimits (colim : (J ⥤ Type w) ⥤ Type w) :=
    filtered_colim_preservesFiniteLimits_of_types
  have _ : PreservesFiniteLimits (p.diag.flip ⋙ colim) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso ((colimitIsoFlipCompColim p.diag).symm ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit p.diag) p.isColimit)

/-- `lexPresheafProperty.{w} D` is closed under `ℵ₀`-filtered colimits in `Dᵒᵖ ⥤ Type w`. -/
scoped instance instIsClosedUnderCardinalFilteredColimitsLexPresheafProperty
    (D : Type u') [Category.{v'} D] :
    (lexPresheafProperty.{w} D).IsClosedUnderCardinalFilteredColimits Cardinal.aleph0.{w} :=
  inferInstanceAs
    ((lexFunctorProperty.{w} Dᵒᵖ).IsClosedUnderCardinalFilteredColimits Cardinal.aleph0.{w})

/-- `lexPresheafProperty.{w} D` is closed under `w`-small filtered colimits. -/
scoped instance instIsClosedUnderColimitsOfShapeFilteredLexPresheafProperty
    (D : Type u') [Category.{v'} D] (J : Type w) [SmallCategory J] [IsFiltered J] :
    (lexPresheafProperty.{w} D).IsClosedUnderColimitsOfShape J := by
  have _ : IsCardinalFiltered J Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff J).mpr inferInstance
  exact ObjectProperty.IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape
    (lexPresheafProperty.{w} D) Cardinal.aleph0.{w} J

/-- `LexPresheaf.{w} D` admits all `w`-small filtered colimits. -/
scoped instance instHasFilteredColimitsOfSizeLexPresheaf (D : Type u') [Category.{v'} D] :
    HasFilteredColimitsOfSize.{w, w} (LexPresheaf.{w} D) where
  HasColimitsOfShape J _ _ :=
    hasColimitsOfShape_of_closedUnderColimits J (lexPresheafProperty.{w} D)

/-- Every representable presheaf `shrinkYoneda.{w}.obj X` preserves finite limits. -/
theorem shrinkYoneda_preservesFiniteLimits
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] (X : D) :
    PreservesFiniteLimits (shrinkYoneda.{w}.obj X) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} (shrinkYoneda.{w}.obj X)

/-- `shrinkYoneda.{w}.obj X` belongs to `lexPresheafProperty.{w} D`. -/
theorem lexPresheafProperty_shrinkYoneda
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] (X : D) :
    lexPresheafProperty.{w} D (shrinkYoneda.{w}.obj X) :=
  shrinkYoneda_preservesFiniteLimits D X

/-- Restricted Yoneda embedding `D ⥤ LexPresheaf.{w} D`. -/
@[expose]
noncomputable def lexShrinkYoneda
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] :
    D ⥤ LexPresheaf.{w} D :=
  (lexPresheafProperty.{w} D).lift shrinkYoneda.{w} (lexPresheafProperty_shrinkYoneda D)

/-- Object action of `lexShrinkYoneda`. -/
@[simp]
theorem lexShrinkYoneda_obj_obj
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] (X : D) :
    ((lexShrinkYoneda.{w} D).obj X).obj = shrinkYoneda.{w}.obj X := rfl

/-- Morphism action of `lexShrinkYoneda`. -/
@[simp]
theorem lexShrinkYoneda_map_hom
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D]
    {X Y : D} (f : X ⟶ Y) :
    ((lexShrinkYoneda.{w} D).map f).hom = shrinkYoneda.{w}.map f := rfl

/-- `lexShrinkYoneda D` is full. -/
scoped instance instFullLexShrinkYoneda
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] :
    (lexShrinkYoneda.{w} D).Full where
  map_surjective f := ⟨shrinkYoneda.{w}.preimage f.hom, by
    apply lexPresheaf_hom_ext; dsimp [lexShrinkYoneda]; exact shrinkYoneda.{w}.map_preimage f.hom⟩

/-- `lexShrinkYoneda D` is faithful. -/
scoped instance instFaithfulLexShrinkYoneda
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] :
    (lexShrinkYoneda.{w} D).Faithful where
  map_injective {X Y _ _} h := shrinkYoneda.{w}.map_injective
    (congrArg (fun φ : (lexShrinkYoneda.{w} D).obj X ⟶ (lexShrinkYoneda.{w} D).obj Y ↦ φ.hom) h)

end LeftExactFunctorsAndPresheaves

section OrthogonalityReflection

/-- The orthogonality class of a morphism property `W`, consisting of all `W`-local objects. -/
@[expose]
def orthogonalClass {C : Type u} [Category.{v} C] (W : MorphismProperty C) : ObjectProperty C :=
  W.isLocal

/-- Definitional equality for `orthogonalClass`. -/
theorem orthogonalClass_def {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    orthogonalClass W = W.isLocal := rfl

/-- Membership characterization for `orthogonalClass`. -/
theorem orthogonalClass_iff {C : Type u} [Category.{v} C] (W : MorphismProperty C) (Z : C) :
    orthogonalClass W Z ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → Function.Bijective (fun g : Y ⟶ Z ↦ f ≫ g) := Iff.rfl

/-- Codiagonal augmentation of a morphism property `W`: adjoins to `W` the codiagonal maps
`pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y` for all `f : X ⟶ Y` in `W`. -/
inductive withCodiagonals {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    [HasPushouts C] : MorphismProperty C
  | base {X Y : C} {f : X ⟶ Y} (hf : W f) : withCodiagonals W f
  | codiagonal {X Y : C} {f : X ⟶ Y} (hf : W f) :
      withCodiagonals W (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y)

/-- Any morphism in `W` belongs to `withCodiagonals W`. -/
theorem withCodiagonals_base {C : Type u} [Category.{v} C] {W : MorphismProperty C}
    [HasPushouts C] {X Y : C} {f : X ⟶ Y} (hf : W f) : withCodiagonals W f :=
  withCodiagonals.base hf

/-- For any `f : X ⟶ Y` in `W`, the codiagonal `pushout f f ⟶ Y` belongs to
`withCodiagonals W`. -/
theorem withCodiagonals_codiagonal {C : Type u} [Category.{v} C] {W : MorphismProperty C}
    [HasPushouts C] {X Y : C} {f : X ⟶ Y} (hf : W f) :
    withCodiagonals W (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout f f ⟶ Y) :=
  withCodiagonals.codiagonal hf

/-- `Z` is `W`-orthogonal iff `terminal.from Z` has right lifting wrt `withCodiagonals W`. -/
theorem orthogonalClass_iff_terminal_rlp_withCodiagonals
    {C : Type u} [Category.{v} C] [HasPushouts C] [HasTerminal C]
    (W : MorphismProperty C) (Z : C) :
    W.isLocal Z ↔ (withCodiagonals W).rlp (terminal.from Z) := by
  constructor
  · intro hZ A B u hu; refine ⟨fun {top bot} sq ↦ ?_⟩
    cases hu with
    | base hf =>
      obtain ⟨l, hl⟩ := (hZ _ hf).2 top
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩
    | codiagonal hf =>
      have heq : pushout.inl _ _ ≫ top = pushout.inr _ _ ≫ top := by
        apply (hZ _ hf).1; simp only [← Category.assoc, pushout.condition]
      refine ⟨⟨{ l := pushout.inl _ _ ≫ top, fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
      apply pushout.hom_ext <;> simp [heq]
  · intro hrlp X Y f hf; refine ⟨fun g₁ g₂ hg ↦ ?_, fun g ↦ ?_⟩
    · have _ := hrlp _ (withCodiagonals.codiagonal hf)
      let top : pushout f f ⟶ Z := pushout.desc g₁ g₂ hg
      have sq : CommSq top (pushout.desc (𝟙 Y) (𝟙 Y) rfl) (terminal.from Z) (terminal.from Y) :=
        ⟨terminal.hom_ext _ _⟩
      have hl₁ : sq.lift = g₁ := by
        have h := congrArg (pushout.inl f f ≫ ·) sq.fac_left
        rw [← Category.assoc, pushout.inl_desc, Category.id_comp] at h; simpa [top] using h
      have hl₂ : sq.lift = g₂ := by
        have h := congrArg (pushout.inr f f ≫ ·) sq.fac_left
        rw [← Category.assoc, pushout.inr_desc, Category.id_comp] at h; simpa [top] using h
      exact hl₁.symm.trans hl₂
    · have _ := hrlp _ (withCodiagonals.base hf)
      have sq : CommSq g f (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
      exact ⟨sq.lift, sq.fac_left⟩

/-- `orthogonalClass` characterization via `withCodiagonals` and `terminal.from`. -/
theorem orthogonalClass_mem_iff_terminal_rlp_withCodiagonals
    {C : Type u} [Category.{v} C] [HasPushouts C] [HasTerminal C]
    (W : MorphismProperty C) (Z : C) :
    orthogonalClass W Z ↔ (withCodiagonals W).rlp (terminal.from Z) :=
  orthogonalClass_iff_terminal_rlp_withCodiagonals W Z

private theorem hasCardinalLT_arrow_walkingSpan (μ : Cardinal.{w}) [Fact μ.IsRegular] :
    HasCardinalLT (Arrow WalkingSpan) μ := by
  have _ : Fintype (Arrow WalkingSpan) :=
    Fintype.ofEquiv (Σ p : WalkingSpan × WalkingSpan, p.1 ⟶ p.2)
      { toFun x := Arrow.mk x.2, invFun a := ⟨(a.left, a.right), a.hom⟩,
        left_inv _ := rfl, right_inv _ := rfl }
  exact hasCardinalLT_of_finite (Arrow WalkingSpan) μ (Cardinal.IsRegular.aleph0_le Fact.out)

/-- If domains/codomains of `W` are `μ`-presentable, so are those of `withCodiagonals W`. -/
theorem isCardinalPresentable_withCodiagonals
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C] [HasPushouts C]
    (W : MorphismProperty C) (μ : Cardinal.{w}) [Fact μ.IsRegular]
    (hW : ∀ {X Y : C} (f : X ⟶ Y), W f →
      IsCardinalPresentable.{w} X μ ∧ IsCardinalPresentable.{w} Y μ) :
    ∀ {A B : C} (g : A ⟶ B), withCodiagonals W g →
      IsCardinalPresentable.{w} A μ ∧ IsCardinalPresentable.{w} B μ := by
  intro A B g hg; induction hg with
  | base hf => exact hW _ hf
  | @codiagonal X Y f hf =>
    obtain ⟨hX, hY⟩ := hW f hf; refine ⟨?_, hY⟩
    have _ : ∀ k : WalkingSpan, IsCardinalPresentable.{w} ((span f f).obj k) μ := by
      rintro (_ | _ | _) <;> assumption
    have _ : HasLimitsOfShape WalkingSpanᵒᵖ (Type w) :=
      (hasFiniteLimits_of_hasLimitsOfSize.{0, 0} (Type w)).out WalkingSpanᵒᵖ
    exact isCardinalPresentable_of_isColimit (colimit.cocone (span f f))
      (colimit.isColimit (span f f)) μ (hasCardinalLT_arrow_walkingSpan μ)

private theorem exists_withCodiagonals_rep
    {C : Type u} [Category.{v} C] [HasPushouts C] {W : MorphismProperty C}
    {A B : C} {g : A ⟶ B} (hg : withCodiagonals W g) :
    ∃ x : W.toSet ⊕ W.toSet,
      (match x with
      | .inl y => y.1
      | .inr y => Arrow.mk (pushout.desc (𝟙 y.1.right) (𝟙 y.1.right) rfl :
          pushout y.1.hom y.1.hom ⟶ y.1.right)) = Arrow.mk g := by
  induction hg with
  | base hf => exact ⟨.inl ⟨Arrow.mk _, hf⟩, rfl⟩
  | codiagonal hf => exact ⟨.inr ⟨Arrow.mk _, hf⟩, rfl⟩

/-- If `W` is `w`-small, then `withCodiagonals W` is also `w`-small. -/
theorem isSmall_withCodiagonals
    {C : Type u} [Category.{v} C] [HasPushouts C]
    (W : MorphismProperty C) [MorphismProperty.IsSmall.{w} W] :
    MorphismProperty.IsSmall.{w} (withCodiagonals W) := by
  refine ⟨?_⟩
  let f : W.toSet ⊕ W.toSet → (withCodiagonals W).toSet := fun s ↦
    match s with
    | .inl x => ⟨x.1, withCodiagonals.base x.2⟩
    | .inr x => ⟨Arrow.mk (pushout.desc (𝟙 x.1.right) (𝟙 x.1.right) rfl :
        pushout x.1.hom x.1.hom ⟶ x.1.right), withCodiagonals.codiagonal x.2⟩
  refine small_of_surjective (f := f) ?_
  rintro ⟨⟨A, B, g⟩, hg⟩; obtain ⟨x, hx⟩ := exists_withCodiagonals_rep hg
  refine ⟨x, Subtype.ext ?_⟩; rcases x with y | y <;> exact hx

private theorem isRightAdjoint_ι_of_small
    {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    (W : MorphismProperty C) [MorphismProperty.IsSmall.{w} W]
    (μ : Cardinal.{w}) [Fact μ.IsRegular]
    (hW : ∀ {X Y : C} (f : X ⟶ Y), W f →
      IsCardinalPresentable.{w} X μ ∧ IsCardinalPresentable.{w} Y μ) :
    W.isLocal.ι.IsRightAdjoint := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨ν, _, hκν, hμν⟩ := Cardinal.SharplyLT.exists_of_pair κ μ
  have _ : IsCardinalAccessibleCategory.{w} C ν := hκν.isCardinalAccessibleCategory C
  have hWν : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable.{w} X ν ∧ IsCardinalPresentable.{w} Y ν := fun _ _ f hf ↦ by
    obtain ⟨hX, hY⟩ := hW f hf
    exact ⟨isCardinalPresentable_of_le _ hμν.le, isCardinalPresentable_of_le _ hμν.le⟩
  exact MorphismProperty.isRightAdjoint_ι_isLocal W ν hWν

/-- Explicit `Reflective W.isLocal.ι` for a `w`-small family `W` between `μ`-presentables. -/
@[instance_reducible]
noncomputable def orthogonalReflective
    {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    (W : MorphismProperty C) [MorphismProperty.IsSmall.{w} W]
    (μ : Cardinal.{w}) [Fact μ.IsRegular]
    (hW : ∀ {X Y : C} (f : X ⟶ Y), W f →
      IsCardinalPresentable.{w} X μ ∧ IsCardinalPresentable.{w} Y μ) :
    Reflective W.isLocal.ι :=
  have _ : W.isLocal.ι.IsRightAdjoint := isRightAdjoint_ι_of_small W μ hW
  ⟨W.isLocal.ι.leftAdjoint, Adjunction.ofIsRightAdjoint W.isLocal.ι⟩

/-- **Adámek–Rosický Orthogonality-Class Reflection Theorem** for a `w`-small family `W` of
morphisms between `μ`-presentable objects in a locally presentable category `C`. -/
theorem smallOrthogonalityClass_reflective
    {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    (W : MorphismProperty C) [MorphismProperty.IsSmall.{w} W]
    (μ : Cardinal.{w}) [Fact μ.IsRegular]
    (hW : ∀ {X Y : C} (f : X ⟶ Y), W f →
      IsCardinalPresentable.{w} X μ ∧ IsCardinalPresentable.{w} Y μ) :
    Nonempty (Reflective W.isLocal.ι) ∧
      W.isLocal.IsClosedUnderCardinalFilteredColimits μ ∧
      IsLocallyPresentable.{w} W.isLocal.FullSubcategory ∧
      (IsCardinalLocallyPresentable.{w} C μ →
        IsCardinalLocallyPresentable.{w} W.isLocal.FullSubcategory μ) ∧
      ∀ Z : C, ∃ (ν : Cardinal.{w}) (_ : Fact ν.IsRegular) (_ : OrderBot ν.ord.ToType)
        (R : C) (η : Z ⟶ R), W.isLocal R ∧
          Nonempty (W.isLocal.isLocal.TransfiniteCompositionOfShape ν.ord.ToType η) := by
  have hRefl : Reflective W.isLocal.ι := orthogonalReflective W μ hW
  have hCol := MorphismProperty.isClosedUnderCardinalFilteredColimits_isLocal W μ
    (fun _ _ f hf ↦ hW f hf)
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨ν, hνReg, hκν, hμν⟩ := Cardinal.SharplyLT.exists_of_pair κ μ
  have _ : IsCardinalAccessibleCategory.{w} C ν := hκν.isCardinalAccessibleCategory C
  have hCν : IsCardinalLocallyPresentable.{w} C ν := ⟨⟩
  have hWν : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable.{w} X ν ∧ IsCardinalPresentable.{w} Y ν := fun _ _ f hf ↦ by
    obtain ⟨hX, hY⟩ := hW f hf
    exact ⟨isCardinalPresentable_of_le _ hμν.le, isCardinalPresentable_of_le _ hμν.le⟩
  refine ⟨⟨hRefl⟩, hCol, ⟨ν, hνReg, MorphismProperty.isLocallyPresentable_isLocal W ν hWν⟩,
    fun _ ↦ MorphismProperty.isLocallyPresentable_isLocal W μ (fun _ _ f hf ↦ hW f hf), fun Z ↦ ?_⟩
  have _ : Nonempty ν.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero hνReg.out
  have _ : OrderBot ν.ord.ToType := WellFoundedLT.toOrderBot ν.ord.ToType
  have _ := fun Z' : C ↦ OrthogonalReflection.D₁.hasCoproductsOfShape W Z'
  have _ := fun Z' : C ↦ OrthogonalReflection.D₂.hasColimitsOfShape W Z'
  exact ⟨ν, hνReg, inferInstance, OrthogonalReflection.reflectionObj W Z ν,
    OrthogonalReflection.reflection W Z ν, OrthogonalReflection.isLocal_reflectionObj Z hWν,
    ⟨OrthogonalReflection.transfiniteCompositionOfShapeReflection W Z ν⟩⟩

end OrthogonalityReflection

section GabrielUlmerDuality

/-- Generating finitary family of limit-comparison morphisms in `Dᵒᵖ ⥤ Type w`. -/
inductive lexOrthogonalityMorphisms
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] [HasFiniteColimits D] :
    MorphismProperty (Dᵒᵖ ⥤ Type w)
  | initial : lexOrthogonalityMorphisms D (initial.to (shrinkYoneda.{w}.obj (⊥_ D)))
  | coprod (X Y : D) :
      lexOrthogonalityMorphisms D (coprodComparison (shrinkYoneda.{w} (C := D)) X Y)
  | coequalizer {X Y : D} (f g : X ⟶ Y) :
      lexOrthogonalityMorphisms D (coequalizerComparison f g (shrinkYoneda.{w} (C := D)))

private theorem exists_lexOrthogonalityMorphisms_rep
    {D : Type w} [SmallCategory D] [HasFiniteColimits D]
    {P Q : Dᵒᵖ ⥤ Type w} {φ : P ⟶ Q} (hφ : lexOrthogonalityMorphisms.{w} D φ) :
    ∃ s : Unit ⊕ (D × D) ⊕ (Σ (p : D × D), (p.1 ⟶ p.2) × (p.1 ⟶ p.2)),
      (match s with
      | .inl () => Arrow.mk (initial.to (shrinkYoneda.{w}.obj (⊥_ D)))
      | .inr (.inl ⟨X, Y⟩) => Arrow.mk (coprodComparison (shrinkYoneda.{w} (C := D)) X Y)
      | .inr (.inr ⟨⟨_, _⟩, g₁, g₂⟩) =>
          Arrow.mk (coequalizerComparison g₁ g₂ (shrinkYoneda.{w} (C := D)))) = Arrow.mk φ := by
  induction hφ with
  | initial => exact ⟨.inl (), rfl⟩
  | coprod X Y => exact ⟨.inr (.inl ⟨X, Y⟩), rfl⟩
  | coequalizer f g => exact ⟨.inr (.inr ⟨⟨_, _⟩, f, g⟩), rfl⟩

/-- When `D` is `w`-small with finite colimits, `lexOrthogonalityMorphisms D` is `w`-small. -/
theorem lexOrthogonalityMorphisms_isSmall
    (D : Type w) [SmallCategory D] [HasFiniteColimits D] :
    MorphismProperty.IsSmall.{w} (lexOrthogonalityMorphisms.{w} D) := by
  refine ⟨?_⟩
  let ι := Unit ⊕ (D × D) ⊕ (Σ (p : D × D), (p.1 ⟶ p.2) × (p.1 ⟶ p.2))
  let f : ι → (lexOrthogonalityMorphisms.{w} D).toSet := fun s ↦
    match s with
    | .inl () => ⟨Arrow.mk (initial.to (shrinkYoneda.{w}.obj (⊥_ D))),
        lexOrthogonalityMorphisms.initial⟩
    | .inr (.inl ⟨X, Y⟩) => ⟨Arrow.mk (coprodComparison (shrinkYoneda.{w} (C := D)) X Y),
        lexOrthogonalityMorphisms.coprod X Y⟩
    | .inr (.inr ⟨⟨_, _⟩, g₁, g₂⟩) =>
        ⟨Arrow.mk (coequalizerComparison g₁ g₂ (shrinkYoneda.{w} (C := D))),
          lexOrthogonalityMorphisms.coequalizer g₁ g₂⟩
  refine small_of_surjective (f := f) ?_
  rintro ⟨⟨P, Q, φ⟩, hφ⟩; obtain ⟨s, hs⟩ := exists_lexOrthogonalityMorphisms_rep hφ
  refine ⟨s, Subtype.ext ?_⟩; rcases s with ⟨⟩ | ⟨X, Y⟩ | ⟨⟨X, Y⟩, g₁, g₂⟩ <;> exact hs

/-- Domains and codomains of `lexOrthogonalityMorphisms D` are finitely presentable. -/
theorem lexOrthogonalityMorphisms_isFinitelyPresentable
    (D : Type w) [SmallCategory D] [HasFiniteColimits D] :
    ∀ {P Q : Dᵒᵖ ⥤ Type w} (φ : P ⟶ Q), lexOrthogonalityMorphisms.{w} D φ →
      IsFinitelyPresentable.{w} P ∧ IsFinitelyPresentable.{w} Q := by
  have hy (X : D) : IsFinitelyPresentable.{w} (shrinkYoneda.{w}.obj X) :=
    isCardinalPresentable_of_iso (shrinkYonedaIsoYoneda.app X).symm Cardinal.aleph0.{w}
  intro P Q φ hφ; cases hφ with
  | initial => exact ⟨finitelyPresentable_initial, hy (⊥_ D)⟩
  | coprod X Y => exact ⟨finitelyPresentable_coprod (hy X) (hy Y), hy (X ⨿ Y)⟩
  | coequalizer f g =>
    exact ⟨finitelyPresentable_coequalizer
      (shrinkYoneda.{w}.map f) (shrinkYoneda.{w}.map g) (hy _) (hy _), hy (coequalizer f g)⟩

private theorem bijective_initial_comp_iff_isTerminal
    {D : Type u'} [Category.{v'} D] [LocallySmall.{w} D] [HasFiniteColimits D]
    (F : Dᵒᵖ ⥤ Type w) :
    Function.Bijective (fun (g : shrinkYoneda.{w}.obj (⊥_ D) ⟶ F) ↦
      initial.to (shrinkYoneda.{w}.obj (⊥_ D)) ≫ g) ↔
      Nonempty (IsTerminal (F.obj (op (⊥_ D)))) := by
  have _ : Unique (⊥_ (Dᵒᵖ ⥤ Type w) ⟶ F) := inferInstance
  constructor
  · intro hbij; obtain ⟨g₀, _⟩ := hbij.2 default
    let x₀ : F.obj (op (⊥_ D)) := shrinkYonedaEquiv g₀
    have hsub : Subsingleton (F.obj (op (⊥_ D))) := ⟨fun x₁ x₂ ↦
      shrinkYonedaEquiv.symm.injective (hbij.1 (Subsingleton.elim _ _))⟩
    have : ∀ Y : Type w, Unique (Y ⟶ F.obj (op (⊥_ D))) := fun Y ↦
      { default := ↾fun _ ↦ x₀, uniq φ := by ext y; exact hsub.elim _ _ }
    exact ⟨IsTerminal.ofUnique (F.obj (op (⊥_ D)))⟩
  · rintro ⟨ht⟩
    refine ⟨fun g₁ g₂ _ ↦ shrinkYonedaEquiv.injective ?_, fun _ ↦
      ⟨shrinkYonedaEquiv.symm ((ht.from PUnit.{w + 1}) PUnit.unit), Subsingleton.elim _ _⟩⟩
    exact types_congr_hom (ht.hom_ext (↾fun (_ : PUnit.{w + 1}) ↦ shrinkYonedaEquiv g₁)
      (↾fun _ ↦ shrinkYonedaEquiv g₂)) PUnit.unit

private theorem preservesTerminal_iff_isTerminal_op_initial
    {D : Type u'} [Category.{v'} D] [HasFiniteColimits D] (F : Dᵒᵖ ⥤ Type w) :
    PreservesLimit (Functor.empty.{0} Dᵒᵖ) F ↔ Nonempty (IsTerminal (F.obj (op (⊥_ D)))) := by
  have hterm : IsTerminal (op (⊥_ D) : Dᵒᵖ) := initialIsInitial.op
  constructor
  · intro _; exact ⟨(isLimitMapConeEmptyConeEquiv F (op (⊥_ D))).toFun (isLimitOfPreserves F hterm)⟩
  · rintro ⟨htF⟩
    have ht' : IsTerminal (F.obj (⊤_ Dᵒᵖ)) :=
      htF.ofIso (F.mapIso (terminalIsTerminal.uniqueUpToIso hterm)).symm
    have _ : IsIso (terminalComparison F) :=
      ⟨ht'.from (⊤_ (Type w)), ht'.hom_ext _ _, terminal.hom_ext _ _⟩
    exact PreservesTerminal.of_iso_comparison F

private theorem bijective_comp_equiv_iff
    {α β α' β' : Type*} (eL : α ≃ α') (eR : β ≃ β') (f : α → β) (g : α' → β')
    (hcomm : ∀ a : α, eR (f a) = g (eL a)) :
    Function.Bijective f ↔ Function.Bijective g := by
  constructor
  · intro hf
    refine ⟨fun a₁ a₂ ha ↦ eL.symm.injective (hf.1 (eR.injective ?_)), fun b' ↦ ?_⟩
    · rw [hcomm, hcomm, eL.apply_symm_apply, eL.apply_symm_apply, ha]
    · obtain ⟨a, ha⟩ := hf.2 (eR.symm b'); exact ⟨eL a, by rw [← hcomm, ha, eR.apply_symm_apply]⟩
  · intro hg
    refine ⟨fun a₁ a₂ ha ↦ eL.injective (hg.1 ?_), fun b ↦ ?_⟩
    · rw [← hcomm, ← hcomm, ha]
    · obtain ⟨a', ha'⟩ := hg.2 (eR b)
      exact ⟨eL.symm a', eR.injective (by rw [hcomm, eL.apply_symm_apply, ha'])⟩

private theorem bijective_coprodComparison_iff
    {D : Type u'} [Category.{v'} D] [LocallySmall.{w} D] [HasFiniteColimits D]
    (F : Dᵒᵖ ⥤ Type w) (X Y : D) :
    Function.Bijective (fun (g : shrinkYoneda.{w}.obj (X ⨿ Y) ⟶ F) ↦
      coprodComparison (shrinkYoneda.{w} (C := D)) X Y ≫ g) ↔
      Function.Bijective (fun z : F.obj (op (X ⨿ Y)) ↦
        (F.map coprod.inl.op z, F.map coprod.inr.op z)) := by
  let eL : (shrinkYoneda.{w}.obj (X ⨿ Y) ⟶ F) ≃ F.obj (op (X ⨿ Y)) := shrinkYonedaEquiv
  let eR : (shrinkYoneda.{w}.obj X ⨿ shrinkYoneda.{w}.obj Y ⟶ F) ≃
      (F.obj (op X) × F.obj (op Y)) :=
    { toFun α := (shrinkYonedaEquiv (coprod.inl ≫ α), shrinkYonedaEquiv (coprod.inr ≫ α))
      invFun p := coprod.desc (shrinkYonedaEquiv.symm p.1) (shrinkYonedaEquiv.symm p.2)
      left_inv α := by
        apply coprod.hom_ext <;>
          simp only [coprod.inl_desc, coprod.inr_desc, Equiv.symm_apply_apply]
      right_inv p := by
        ext <;> simp only [coprod.inl_desc, coprod.inr_desc, Equiv.apply_symm_apply] }
  refine bijective_comp_equiv_iff eL eR _ _ fun g ↦ Prod.ext ?_ ?_
  · dsimp [eL, eR]; rw [← Category.assoc, coprodComparison, coprod.inl_desc]
    exact (shrinkYonedaEquiv_naturality g coprod.inl).symm
  · dsimp [eL, eR]; rw [← Category.assoc, coprodComparison, coprod.inr_desc]
    exact (shrinkYonedaEquiv_naturality g coprod.inr).symm

private theorem bijective_mapPair_iff_preservesLimit_pair
    {D : Type u'} [Category.{v'} D] [HasFiniteColimits D]
    (F : Dᵒᵖ ⥤ Type w) (X Y : D) :
    Function.Bijective (fun z : F.obj (op (X ⨿ Y)) ↦
      (F.map coprod.inl.op z, F.map coprod.inr.op z)) ↔
      PreservesLimit (pair (op X) (op Y)) F := by
  let bf : BinaryFan (op X) (op Y) := BinaryFan.mk coprod.inl.op coprod.inr.op
  have hcone : IsLimit bf := by
    refine BinaryFan.IsLimit.mk bf (fun {T} f g ↦ (coprod.desc f.unop g.unop).op)
      (fun f g ↦ by dsimp [bf]; rw [← op_comp, coprod.inl_desc, Quiver.Hom.op_unop])
      (fun f g ↦ by dsimp [bf]; rw [← op_comp, coprod.inr_desc, Quiver.Hom.op_unop])
      (fun f g m hm₁ hm₂ ↦ Quiver.Hom.unop_inj (coprod.hom_ext ?_ ?_))
    · have h := congrArg Quiver.Hom.unop hm₁
      dsimp [bf] at h; rw [Quiver.Hom.unop_op, coprod.inl_desc]; exact h
    · have h := congrArg Quiver.Hom.unop hm₂
      dsimp [bf] at h; rw [Quiver.Hom.unop_op, coprod.inr_desc]; exact h
  let mapPair : F.obj (op (X ⨿ Y)) → F.obj (op X) × F.obj (op Y) :=
    fun z ↦ (F.map coprod.inl.op z, F.map coprod.inr.op z)
  constructor
  · intro hbij
    let eqv := Equiv.ofBijective mapPair hbij
    have hlim : IsLimit (F.mapCone bf) :=
      { lift s := ↾fun t ↦ eqv.symm
          ((ConcreteCategory.hom (s.π.app ⟨WalkingPair.left⟩)) t,
            (ConcreteCategory.hom (s.π.app ⟨WalkingPair.right⟩)) t)
        fac s := by
          rintro ⟨_ | _⟩ <;> ext t
          · exact congrArg Prod.fst (eqv.apply_symm_apply _)
          · exact congrArg Prod.snd (eqv.apply_symm_apply _)
        uniq s m hm := by
          ext t; apply eqv.injective
          refine Eq.trans ?_ (eqv.apply_symm_apply
            ((ConcreteCategory.hom (s.π.app ⟨WalkingPair.left⟩)) t,
              (ConcreteCategory.hom (s.π.app ⟨WalkingPair.right⟩)) t)).symm
          exact Prod.ext (types_congr_hom (hm ⟨WalkingPair.left⟩) t)
            (types_congr_hom (hm ⟨WalkingPair.right⟩) t) }
    exact preservesLimit_of_preserves_limit_cone hcone hlim
  · intro _
    have hlim := isLimitOfPreserves F hcone
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun p ↦ ?_⟩
    · have heq : (↾fun (_ : PUnit.{w + 1}) ↦ z₁ : PUnit.{w + 1} ⟶ F.obj (op (X ⨿ Y))) =
          ↾fun _ ↦ z₂ := hlim.hom_ext <| by
        rintro ⟨_ | _⟩
        · ext ⟨⟩; exact congrArg Prod.fst hz
        · ext ⟨⟩; exact congrArg Prod.snd hz
      exact types_congr_hom heq PUnit.unit
    · let c : Cone (pair (op X) (op Y) ⋙ F) :=
        { pt := PUnit.{w + 1}
          π :=
            { app := fun ⟨b⟩ ↦ match b with
                | .left => ↾fun _ ↦ p.1
                | .right => ↾fun _ ↦ p.2
              naturality := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨h⟩ <;> cases h <;> simp } }
      refine ⟨hlim.lift c PUnit.unit, Prod.ext ?_ ?_⟩
      · exact types_congr_hom (hlim.fac c ⟨WalkingPair.left⟩) PUnit.unit
      · exact types_congr_hom (hlim.fac c ⟨WalkingPair.right⟩) PUnit.unit

private theorem coequalizer_op_cond
    {D : Type u'} [Category.{v'} D] [HasFiniteColimits D]
    (F : Dᵒᵖ ⥤ Type w) {X Y : D} (f g : X ⟶ Y) :
    F.map (coequalizer.π f g).op ≫ F.map f.op =
      F.map (coequalizer.π f g).op ≫ F.map g.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, coequalizer.condition]

private theorem bijective_coequalizerComparison_iff
    {D : Type u'} [Category.{v'} D] [LocallySmall.{w} D] [HasFiniteColimits D]
    (F : Dᵒᵖ ⥤ Type w) {X Y : D} (f g : X ⟶ Y) :
    Function.Bijective (fun (h : shrinkYoneda.{w}.obj (coequalizer f g) ⟶ F) ↦
      coequalizerComparison f g (shrinkYoneda.{w} (C := D)) ≫ h) ↔
      Function.Bijective (fun z : F.obj (op (coequalizer f g)) ↦
        (⟨F.map (coequalizer.π f g).op z,
          types_congr_hom (coequalizer_op_cond F f g) z⟩ :
          { y : F.obj (op Y) // F.map f.op y = F.map g.op y })) := by
  let EqSub := { y : F.obj (op Y) // F.map f.op y = F.map g.op y }
  let eL : (shrinkYoneda.{w}.obj (coequalizer f g) ⟶ F) ≃ F.obj (op (coequalizer f g)) :=
    shrinkYonedaEquiv
  let eR : (coequalizer (shrinkYoneda.{w}.map f) (shrinkYoneda.{w}.map g) ⟶ F) ≃ EqSub :=
    { toFun α := ⟨shrinkYonedaEquiv (coequalizer.π _ _ ≫ α), by
        rw [shrinkYonedaEquiv_naturality, shrinkYonedaEquiv_naturality,
          ← Category.assoc, ← Category.assoc, coequalizer.condition]⟩
      invFun y := coequalizer.desc (shrinkYonedaEquiv.symm y.1) (by
        have hy := congrArg shrinkYonedaEquiv.symm y.2
        rwa [shrinkYonedaEquiv_symm_map, shrinkYonedaEquiv_symm_map] at hy)
      left_inv α := by
        apply coequalizer.hom_ext; simp only [coequalizer.π_desc, Equiv.symm_apply_apply]
      right_inv y := by ext; simp only [coequalizer.π_desc, Equiv.apply_symm_apply] }
  refine bijective_comp_equiv_iff eL eR _ _ fun h ↦ Subtype.ext ?_
  dsimp [eL, eR]; rw [← Category.assoc, coequalizerComparison, coequalizer.π_desc]
  exact (shrinkYonedaEquiv_naturality h (coequalizer.π f g)).symm

private theorem bijective_mapFork_iff_preservesLimit_parallelPair
    {D : Type u'} [Category.{v'} D] [HasFiniteColimits D]
    (F : Dᵒᵖ ⥤ Type w) {X Y : D} (f g : X ⟶ Y) :
    Function.Bijective (fun z : F.obj (op (coequalizer f g)) ↦
      (⟨F.map (coequalizer.π f g).op z, types_congr_hom (coequalizer_op_cond F f g) z⟩ :
        { y : F.obj (op Y) // F.map f.op y = F.map g.op y })) ↔
      PreservesLimit (parallelPair f.op g.op) F := by
  let EqSub := { y : F.obj (op Y) // F.map f.op y = F.map g.op y }
  let mapFork : F.obj (op (coequalizer f g)) → EqSub := fun z ↦
    ⟨F.map (coequalizer.π f g).op z, types_congr_hom (coequalizer_op_cond F f g) z⟩
  let fkOp : Fork f.op g.op := Fork.ofι (coequalizer.π f g).op
    (by rw [← op_comp, ← op_comp, coequalizer.condition])
  have hcone : IsLimit fkOp := by
    refine Fork.IsLimit.mk fkOp (fun s ↦ (coequalizer.desc s.ι.unop (Quiver.Hom.op_inj (by
      rw [op_comp, op_comp, Quiver.Hom.op_unop, s.condition]))).op) (fun s ↦ by
        dsimp [fkOp]; rw [← op_comp, coequalizer.π_desc, Quiver.Hom.op_unop])
      (fun s m hm ↦ Quiver.Hom.unop_inj (coequalizer.hom_ext ?_))
    have h := congrArg Quiver.Hom.unop hm
    dsimp [fkOp] at h; rw [Quiver.Hom.unop_op, coequalizer.π_desc]; exact h
  constructor
  · intro hbij
    let eqv := Equiv.ofBijective mapFork hbij
    let liftFn (s : Cone (parallelPair f.op g.op ⋙ F)) : s.pt ⟶ (F.mapCone fkOp).pt :=
      ↾fun t ↦ eqv.symm ⟨(ConcreteCategory.hom (s.π.app WalkingParallelPair.zero)) t,
        (types_congr_hom (s.w WalkingParallelPairHom.left) t).trans
          (types_congr_hom (s.w WalkingParallelPairHom.right) t).symm⟩
    have hlim : IsLimit (F.mapCone fkOp) :=
      { lift := liftFn
        fac s := by
          have h0 : liftFn s ≫ (F.mapCone fkOp).π.app WalkingParallelPair.zero =
              s.π.app WalkingParallelPair.zero := by
            ext t; exact congrArg Subtype.val (eqv.apply_symm_apply _)
          rintro (_ | _)
          · exact h0
          · rw [← (F.mapCone fkOp).w WalkingParallelPairHom.left, ← Category.assoc, h0,
              s.w WalkingParallelPairHom.left]
        uniq s m hm := by
          ext t; apply eqv.injective
          refine Eq.trans ?_ (eqv.apply_symm_apply
            ⟨(ConcreteCategory.hom (s.π.app WalkingParallelPair.zero)) t, _⟩).symm
          exact Subtype.ext (types_congr_hom (hm WalkingParallelPair.zero) t) }
    exact preservesLimit_of_preserves_limit_cone hcone hlim
  · intro _
    have hlim := isLimitOfPreserves F hcone
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun y ↦ ?_⟩
    · have heq : (↾fun (_ : PUnit.{w + 1}) ↦ z₁ :
          PUnit.{w + 1} ⟶ F.obj (op (coequalizer f g))) = ↾fun _ ↦ z₂ := hlim.hom_ext <| by
        rintro (_ | _)
        · ext ⟨⟩; exact congrArg Subtype.val hz
        · have h0 : (↾fun (_ : PUnit.{w + 1}) ↦ z₁ :
              PUnit.{w + 1} ⟶ F.obj (op (coequalizer f g))) ≫
              (F.mapCone fkOp).π.app WalkingParallelPair.zero =
            (↾fun _ ↦ z₂) ≫ (F.mapCone fkOp).π.app WalkingParallelPair.zero := by
            ext ⟨⟩; exact congrArg Subtype.val hz
          have hw := (F.mapCone fkOp).w WalkingParallelPairHom.left
          rw [← hw, reassoc_of% h0]
      exact types_congr_hom heq PUnit.unit
    · let fk : Cone (parallelPair f.op g.op ⋙ F) :=
        { pt := PUnit.{w + 1}
          π :=
            { app j := match j with
                | .zero => ↾fun _ ↦ y.1
                | .one => ↾fun _ ↦ F.map f.op y.1
              naturality j₁ j₂ φ := by
                cases φ with
                | id => simp
                | left => ext ⟨⟩; simp
                | right => ext ⟨⟩; simp [y.2] } }
      refine ⟨hlim.lift fk PUnit.unit, Subtype.ext ?_⟩
      exact types_congr_hom (hlim.fac fk WalkingParallelPair.zero) PUnit.unit

/-- An object `F : Dᵒᵖ ⥤ Type w` is orthogonal to `lexOrthogonalityMorphisms D` iff `F`
preserves finite limits (`lexPresheafProperty.{w} D`). -/
theorem lexOrthogonalityMorphisms_isLocal_eq
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] [HasFiniteColimits D] :
    (lexOrthogonalityMorphisms.{w} D).isLocal = lexPresheafProperty.{w} D := by
  ext F; rw [MorphismProperty.isLocal_iff, lexPresheafProperty_iff]; constructor
  · intro hloc
    have _ : PreservesLimit (Functor.empty.{0} Dᵒᵖ) F :=
      (preservesTerminal_iff_isTerminal_op_initial F).mpr
        ((bijective_initial_comp_iff_isTerminal F).mp (hloc _ lexOrthogonalityMorphisms.initial))
    have _ : ∀ A B : Dᵒᵖ, PreservesLimit (pair A B) F := fun A B ↦
      (bijective_mapPair_iff_preservesLimit_pair F A.unop B.unop).mp
        ((bijective_coprodComparison_iff F A.unop B.unop).mp
          (hloc _ (lexOrthogonalityMorphisms.coprod A.unop B.unop)))
    have _ : ∀ {A B : Dᵒᵖ} (u v : A ⟶ B), PreservesLimit (parallelPair u v) F :=
      fun {A B} u v ↦
        (bijective_mapFork_iff_preservesLimit_parallelPair F u.unop v.unop).mp
          ((bijective_coequalizerComparison_iff F u.unop v.unop).mp
            (hloc _ (lexOrthogonalityMorphisms.coequalizer u.unop v.unop)))
    have _ : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
      preservesLimitsOfShape_pempty_of_preservesTerminal F
    have _ : PreservesLimitsOfShape (Discrete WalkingPair) F := ⟨fun {K} ↦
      preservesLimit_of_iso_diagram F (diagramIsoPair K).symm⟩
    have _ : PreservesFiniteProducts F :=
      PreservesFiniteProducts.of_preserves_binary_and_terminal F
    have _ : PreservesLimitsOfShape WalkingParallelPair F := ⟨fun {K} ↦
      preservesLimit_of_iso_diagram F (diagramIsoParallelPair K).symm⟩
    exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts F
  · intro _ P Q φ hφ; cases hφ with
    | initial =>
      exact (bijective_initial_comp_iff_isTerminal F).mpr
        ((preservesTerminal_iff_isTerminal_op_initial F).mp inferInstance)
    | coprod X Y =>
      exact (bijective_coprodComparison_iff F X Y).mpr
        ((bijective_mapPair_iff_preservesLimit_pair F X Y).mpr inferInstance)
    | coequalizer f g =>
      exact (bijective_coequalizerComparison_iff F f g).mpr
        ((bijective_mapFork_iff_preservesLimit_parallelPair F f g).mpr inferInstance)

/-- Explicit `Reflective (lexPresheafProperty.{w} D).ι` for small finitely cocomplete `D`. -/
@[instance_reducible]
noncomputable def lexPresheafReflective
    (D : Type w) [SmallCategory D] [HasFiniteColimits D] :
    Reflective (lexPresheafProperty.{w} D).ι := by
  have _ : MorphismProperty.IsSmall.{w} (lexOrthogonalityMorphisms.{w} D) :=
    lexOrthogonalityMorphisms_isSmall D
  have hRefl : Reflective (lexOrthogonalityMorphisms.{w} D).isLocal.ι :=
    orthogonalReflective (lexOrthogonalityMorphisms.{w} D) Cardinal.aleph0.{w}
      (lexOrthogonalityMorphisms_isFinitelyPresentable D)
  rw [lexOrthogonalityMorphisms_isLocal_eq D] at hRefl; exact hRefl

/-- `LexPresheaf.{w} D` is locally finitely presentable for small finitely cocomplete `D`. -/
theorem isLocallyFinitelyPresentable_lexPresheaf
    (D : Type w) [SmallCategory D] [HasFiniteColimits D] :
    IsLocallyFinitelyPresentable.{w} (LexPresheaf.{w} D) := by
  have _ : MorphismProperty.IsSmall.{w} (lexOrthogonalityMorphisms.{w} D) :=
    lexOrthogonalityMorphisms_isSmall D
  have h := (smallOrthogonalityClass_reflective (lexOrthogonalityMorphisms.{w} D)
    Cardinal.aleph0.{w} (lexOrthogonalityMorphisms_isFinitelyPresentable D)).2.2.2.1
    inferInstance
  rw [lexOrthogonalityMorphisms_isLocal_eq D] at h; exact h

private theorem hasFiniteColimits_of_equivalence
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (e : C ≌ D) [HasFiniteColimits C] : HasFiniteColimits D :=
  { out _ _ _ := Adjunction.hasColimitsOfShape_of_equivalence e.inverse }

/-- For any locally finitely presentable `A`, `PresentableSmallModel A ℵ₀` has finite colimits. -/
scoped instance instHasFiniteColimitsPresentableSmallModel
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    HasFiniteColimits (PresentableSmallModel A ℵ₀) := by
  have _ : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize.{w, w} A
  have _ : (isCardinalPresentable.{w} A ℵ₀).IsClosedUnderFiniteColimits := by
    rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    exact instIsClosedUnderFiniteColimitsIsFinitelyPresentable
  have _ : HasFiniteColimits (isCardinalPresentable.{w} A ℵ₀).FullSubcategory := inferInstance
  exact hasFiniteColimits_of_equivalence
    (equivSmallModel.{w} (isCardinalPresentable A ℵ₀).FullSubcategory)

/-- `presentableSmallInclusion A ℵ₀` preserves finite colimits when `A` is LFP. -/
theorem preservesFiniteColimits_presentableSmallInclusion
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    PreservesFiniteColimits (presentableSmallInclusion A ℵ₀) := by
  have _ : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize.{w, w} A
  have _ : (isCardinalPresentable.{w} A ℵ₀).IsClosedUnderFiniteColimits := by
    rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    exact instIsClosedUnderFiniteColimitsIsFinitelyPresentable
  have _ : PreservesFiniteColimits (isCardinalPresentable.{w} A ℵ₀).ι := inferInstance
  have _ : PreservesFiniteColimits
      (equivSmallModel.{w} (isCardinalPresentable A ℵ₀).FullSubcategory).inverse := inferInstance
  rw [presentableSmallInclusion_def]; exact comp_preservesFiniteColimits _ _

/-- `(presentableRestrictedYoneda A ℵ₀).obj X` preserves finite limits when `A` is LFP. -/
theorem preservesFiniteLimits_presentableRestrictedYoneda_obj
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] (X : A) :
    PreservesFiniteLimits ((presentableRestrictedYoneda A ℵ₀).obj X) := by
  have _ := preservesFiniteColimits_presentableSmallInclusion A
  have _ := preservesFiniteLimits_op (presentableSmallInclusion A ℵ₀)
  have _ := shrinkYoneda_preservesFiniteLimits A X
  exact comp_preservesFiniteLimits (presentableSmallInclusion A ℵ₀).op (shrinkYoneda.{w}.obj X)

/-- Gabriel–Ulmer embedding `A ⥤ LexPresheaf.{w} (PresentableSmallModel A ℵ₀)`. -/
@[expose]
noncomputable def gabrielUlmerToLexPresheaf
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    A ⥤ LexPresheaf.{w} (PresentableSmallModel A ℵ₀) :=
  (lexPresheafProperty.{w} (PresentableSmallModel A ℵ₀)).lift
    (presentableRestrictedYoneda A ℵ₀)
    (fun X ↦ preservesFiniteLimits_presentableRestrictedYoneda_obj A X)

/-- `gabrielUlmerToLexPresheaf A` is full. -/
scoped instance instFullGabrielUlmerToLexPresheaf
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    (gabrielUlmerToLexPresheaf.{w} A).Full where
  map_surjective f := ⟨(presentableRestrictedYoneda A ℵ₀).preimage f.hom, by
    apply lexPresheaf_hom_ext; dsimp [gabrielUlmerToLexPresheaf]
    exact (presentableRestrictedYoneda A ℵ₀).map_preimage f.hom⟩

/-- `gabrielUlmerToLexPresheaf A` is faithful. -/
scoped instance instFaithfulGabrielUlmerToLexPresheaf
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    (gabrielUlmerToLexPresheaf.{w} A).Faithful where
  map_injective {X Y _ _} h := (presentableRestrictedYoneda A ℵ₀).map_injective
    (congrArg (fun φ : (gabrielUlmerToLexPresheaf.{w} A).obj X ⟶
      (gabrielUlmerToLexPresheaf.{w} A).obj Y ↦ φ.hom) h)

/-- For `F : LexPresheaf.{w} D`, `CostructuredArrow shrinkYoneda.{w} F.obj` is filtered. -/
theorem isFiltered_costructuredArrow_shrinkYoneda_lexPresheaf
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] [HasFiniteColimits D]
    (F : LexPresheaf.{w} D) :
    IsFiltered (CostructuredArrow (shrinkYoneda.{w} (C := D)) F.obj) := by
  have hloc : (lexOrthogonalityMorphisms.{w} D).isLocal F.obj := by
    rw [lexOrthogonalityMorphisms_isLocal_eq D, lexPresheafProperty_iff]; exact F.property
  refine
    { nonempty := by
        obtain ⟨α, _⟩ := (hloc _ lexOrthogonalityMorphisms.initial).2 (initial.to F.obj)
        exact ⟨CostructuredArrow.mk α⟩
      cocone_objs x y := by
        obtain ⟨α, hα⟩ := (hloc _ (lexOrthogonalityMorphisms.coprod x.left y.left)).2
          (coprod.desc x.hom y.hom)
        refine ⟨CostructuredArrow.mk α,
          CostructuredArrow.homMk coprod.inl ?_, CostructuredArrow.homMk coprod.inr ?_, trivial⟩
        · have h := congrArg (coprod.inl ≫ ·) hα; simpa [coprodComparison] using h
        · have h := congrArg (coprod.inr ≫ ·) hα; simpa [coprodComparison] using h
      cocone_maps {x y} u v := by
        have hcoeq_cond : shrinkYoneda.{w}.map u.left ≫ y.hom =
            shrinkYoneda.{w}.map v.left ≫ y.hom := by
          rw [CostructuredArrow.w u, CostructuredArrow.w v]
        obtain ⟨α, hα⟩ := (hloc _ (lexOrthogonalityMorphisms.coequalizer u.left v.left)).2
          (coequalizer.desc y.hom hcoeq_cond)
        refine ⟨CostructuredArrow.mk α,
          CostructuredArrow.homMk (coequalizer.π u.left v.left) ?_, ?_⟩
        · have h := congrArg (coequalizer.π _ _ ≫ ·) hα; simpa [coequalizerComparison] using h
        · ext; exact coequalizer.condition u.left v.left }

private theorem isDense_shrinkYoneda (D : Type w) [SmallCategory D] :
    (shrinkYoneda.{w} (C := D)).IsDense := by
  refine Functor.IsDense.of_fullyFaithful_restrictedShrinkYoneda
    (F := shrinkYoneda.{w} (C := D)) ?_
  let isoAt (P : Dᵒᵖ ⥤ Type w) (d : Dᵒᵖ) :
      ((Presheaf.restrictedShrinkYoneda.{w} (shrinkYoneda.{w} (C := D))).obj P).obj d ≅ P.obj d :=
    Equiv.toIso (shrinkYonedaObjObjEquiv.trans shrinkYonedaEquiv)
  let e : Presheaf.restrictedShrinkYoneda.{w} (shrinkYoneda.{w} (C := D)) ≅ 𝟭 (Dᵒᵖ ⥤ Type w) :=
    NatIso.ofComponents (fun P ↦ NatIso.ofComponents (isoAt P) (fun {d₁ d₂} g ↦ by
      ext x
      change shrinkYonedaEquiv (shrinkYonedaObjObjEquiv ((shrinkYoneda.{w}.obj P).map
          (shrinkYoneda.{w}.map g.unop).op x)) =
        P.map g (shrinkYonedaEquiv (shrinkYonedaObjObjEquiv x))
      rw [shrinkYonedaObjObjEquiv_obj_map]; simp only [Quiver.Hom.unop_op]
      exact (shrinkYonedaEquiv_naturality _ g.unop).symm))
      (fun {P₁ P₂} η ↦ by
        ext d x
        change shrinkYonedaEquiv (shrinkYonedaObjObjEquiv ((shrinkYoneda.{w}.map η).app
            (op (shrinkYoneda.{w}.obj (unop d))) x)) =
          η.app d (shrinkYonedaEquiv (shrinkYonedaObjObjEquiv x))
        rw [shrinkYonedaObjObjEquiv_map_app, shrinkYonedaEquiv_comp])
  have _ : (Presheaf.restrictedShrinkYoneda.{w} (shrinkYoneda.{w} (C := D))).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  exact Functor.FullyFaithful.ofFullyFaithful _

private theorem essentiallySmall_costructuredArrow_shrinkYoneda
    (D : Type w) [SmallCategory D] (P : Dᵒᵖ ⥤ Type w) :
    EssentiallySmall.{w} (CostructuredArrow (shrinkYoneda.{w} (C := D)) P) := by
  have _ : LocallySmall.{w} (CostructuredArrow (shrinkYoneda.{w} (C := D)) P) :=
    ⟨fun x y ↦ small_of_injective (f := fun φ : x ⟶ y ↦ φ.left)
      (fun _ _ h ↦ CostructuredArrow.hom_ext _ _ h)⟩
  have _ : Small.{w} (CostructuredArrow (shrinkYoneda.{w} (C := D)) P) := by
    let e : CostructuredArrow (shrinkYoneda.{w} (C := D)) P ≃
        Σ d : D, Shrink.{w} (shrinkYoneda.{w}.obj d ⟶ P) :=
      { toFun c := ⟨c.left, equivShrink.{w} _ c.hom⟩
        invFun p := CostructuredArrow.mk ((equivShrink.{w} _).symm p.2)
        left_inv c := by rcases c with ⟨l, ⟨⟨⟩⟩, h⟩; dsimp; rw [Equiv.symm_apply_apply]; rfl
        right_inv p := by rcases p with ⟨d, x⟩; dsimp; rw [Equiv.apply_symm_apply] }
    exact small_of_surjective e.symm.surjective
  exact essentiallySmall_of_small_of_locallySmall _

/-- `gabrielUlmerToLexPresheaf A` is essentially surjective for any LFP category `A`. -/
scoped instance instEssSurjGabrielUlmerToLexPresheaf
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    (gabrielUlmerToLexPresheaf.{w} A).EssSurj where
  mem_essImage F := by
    let D := PresentableSmallModel A ℵ₀; let ι := presentableSmallInclusion A ℵ₀
    let Y := presentableRestrictedYoneda A ℵ₀
    let J := CostructuredArrow (shrinkYoneda.{w} (C := D)) F.obj
    have _ := isFiltered_costructuredArrow_shrinkYoneda_lexPresheaf D F
    have _ := essentiallySmall_costructuredArrow_shrinkYoneda D F.obj
    have _ : IsCardinalFiltered J Cardinal.aleph0.{w} :=
      (isCardinalFiltered_aleph0_iff J).mpr inferInstance
    have _ : HasColimitsOfShape J A := hasColimitsOfShape_of_essentiallySmall J A
    let diag : J ⥤ A := CostructuredArrow.proj (shrinkYoneda.{w} (C := D)) F.obj ⋙ ι
    have _ : PreservesColimitsOfShape J Y :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall Y
        Cardinal.aleph0.{w} J
    have e₁ : Y.obj (colimit diag) ≅ colimit (diag ⋙ Y) := preservesColimitIso Y diag
    have eYon : ι ⋙ Y ≅ shrinkYoneda.{w} (C := D) := (asIso (shrinkYonedaMap₂.{w} ι)).symm
    have e₂ : colimit (diag ⋙ Y) ≅
        colimit (CostructuredArrow.proj (shrinkYoneda.{w} (C := D)) F.obj ⋙
          shrinkYoneda.{w} (C := D)) :=
      HasColimit.isoOfNatIso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eYon)
    have _ : (shrinkYoneda.{w} (C := D)).IsDense := isDense_shrinkYoneda D
    have hc := isColimitCanonicalCommaCoconeOfIsDense
      (shrinkYoneda.{w} (C := D)) F.obj
    have e₃ : colimit (CostructuredArrow.proj (shrinkYoneda.{w} (C := D)) F.obj ⋙
          shrinkYoneda.{w} (C := D)) ≅ F.obj :=
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc
    exact ⟨colimit diag, ⟨ObjectProperty.isoMk (lexPresheafProperty.{w} D) (e₁ ≪≫ e₂ ≪≫ e₃)⟩⟩

/-- `gabrielUlmerToLexPresheaf A` is an equivalence of categories. -/
scoped instance instIsEquivalenceGabrielUlmerToLexPresheaf
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    (gabrielUlmerToLexPresheaf.{w} A).IsEquivalence := {}

/-- **Gabriel–Ulmer Duality Equivalence**: every LFP category `A` is equivalent to
`LexPresheaf.{w} (PresentableSmallModel A ℵ₀)`. -/
noncomputable def gabrielUlmerLexEquiv
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    A ≌ LexPresheaf.{w} (PresentableSmallModel A ℵ₀) :=
  (gabrielUlmerToLexPresheaf.{w} A).asEquivalence

private theorem isIdempotentComplete_of_hasCoequalizers
    (D : Type u') [Category.{v'} D] [HasCoequalizers D] : IsIdempotentComplete D where
  idempotents_split X p hp := by
    let Q := coequalizer (𝟙 X) p
    have hw : 𝟙 X ≫ p = p ≫ p := by rw [Category.id_comp, hp]
    refine ⟨Q, coequalizer.desc p hw, coequalizer.π (𝟙 X) p, ?_, coequalizer.π_desc p hw⟩
    apply coequalizer.hom_ext; rw [← Category.assoc, coequalizer.π_desc, Category.comp_id]
    simpa only [Category.id_comp] using (coequalizer.condition (𝟙 X) p).symm

/-- Every object in the image of `lexShrinkYoneda D` is finitely presentable. -/
theorem isFinitelyPresentable_lexShrinkYoneda_obj
    (D : Type w) [SmallCategory D] (X : D) :
    IsFinitelyPresentable.{w} ((lexShrinkYoneda.{w} D).obj X) := by
  have hy : IsFinitelyPresentable.{w} (shrinkYoneda.{w}.obj X) :=
    isCardinalPresentable_of_iso (shrinkYonedaIsoYoneda.app X).symm Cardinal.aleph0.{w}
  have _ : HasCardinalFilteredColimits.{w} (Dᵒᵖ ⥤ Type w) Cardinal.aleph0.{w} :=
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr inferInstance
  have _ : PreservesFilteredColimitsOfSize.{w, w} (lexPresheafProperty.{w} D).ι :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mp inferInstance
  exact finitelyPresentable_of_fullyFaithful_preservesFiltered
    (lexPresheafProperty.{w} D).ι hy

/-- Embedding of `D` into the finitely presentable objects of `LexPresheaf.{w} D`. -/
@[expose]
noncomputable def lexShrinkYonedaToFinitelyPresentable
    (D : Type w) [SmallCategory D] :
    D ⥤ (ObjectProperty.isFinitelyPresentable.{w} (LexPresheaf.{w} D)).FullSubcategory :=
  (ObjectProperty.isFinitelyPresentable.{w} (LexPresheaf.{w} D)).lift
    (lexShrinkYoneda.{w} D) (isFinitelyPresentable_lexShrinkYoneda_obj D)

/-- `lexShrinkYonedaToFinitelyPresentable D` is full. -/
scoped instance instFullLexShrinkYonedaToFinitelyPresentable
    (D : Type w) [SmallCategory D] :
    (lexShrinkYonedaToFinitelyPresentable.{w} D).Full where
  map_surjective f := ⟨(lexShrinkYoneda.{w} D).preimage f.hom, by
    apply ObjectProperty.hom_ext (ObjectProperty.isFinitelyPresentable.{w} (LexPresheaf.{w} D))
    dsimp [lexShrinkYonedaToFinitelyPresentable]; exact (lexShrinkYoneda.{w} D).map_preimage f.hom⟩

/-- `lexShrinkYonedaToFinitelyPresentable D` is faithful. -/
scoped instance instFaithfulLexShrinkYonedaToFinitelyPresentable
    (D : Type w) [SmallCategory D] :
    (lexShrinkYonedaToFinitelyPresentable.{w} D).Faithful where
  map_injective {X Y _ _} h := (lexShrinkYoneda.{w} D).map_injective
    (congrArg (fun φ : (lexShrinkYonedaToFinitelyPresentable.{w} D).obj X ⟶
      (lexShrinkYonedaToFinitelyPresentable.{w} D).obj Y ↦ φ.hom) h)

/-- Every finitely presentable object of `LexPresheaf.{w} D` lies in the essential image of
`lexShrinkYonedaToFinitelyPresentable D`. -/
scoped instance instEssSurjLexShrinkYonedaToFinitelyPresentable
    (D : Type w) [SmallCategory D] [HasFiniteColimits D] :
    (lexShrinkYonedaToFinitelyPresentable.{w} D).EssSurj where
  mem_essImage F := by
    let F₀ : LexPresheaf.{w} D := F.obj; have _ : IsFinitelyPresentable.{w} F₀ := F.property
    let J := CostructuredArrow (shrinkYoneda.{w} (C := D)) F₀.obj
    have _ := isFiltered_costructuredArrow_shrinkYoneda_lexPresheaf D F₀
    have _ := essentiallySmall_costructuredArrow_shrinkYoneda D F₀.obj
    let diag : J ⥤ LexPresheaf.{w} D :=
      CostructuredArrow.proj (shrinkYoneda.{w} (C := D)) F₀.obj ⋙ lexShrinkYoneda.{w} D
    have _ : (shrinkYoneda.{w} (C := D)).IsDense := isDense_shrinkYoneda D
    have hc₀ := isColimitCanonicalCommaCoconeOfIsDense
      (shrinkYoneda.{w} (C := D)) F₀.obj
    let cLex : Cocone diag :=
      { pt := F₀
        ι :=
          { app j := ObjectProperty.homMk j.hom
            naturality _ _ φ := by apply lexPresheaf_hom_ext; exact CostructuredArrow.w φ } }
    have hcLex : IsColimit cLex :=
      { desc s := ObjectProperty.homMk (hc₀.desc ((lexPresheafProperty.{w} D).ι.mapCocone s))
        fac s j := by
          apply lexPresheaf_hom_ext; exact hc₀.fac ((lexPresheafProperty.{w} D).ι.mapCocone s) j
        uniq s m hm := by
          apply lexPresheaf_hom_ext
          exact hc₀.uniq ((lexPresheafProperty.{w} D).ι.mapCocone s) m.hom
            (fun j ↦ congrArg (fun φ : diag.obj j ⟶ s.pt ↦ φ.hom) (hm j)) }
    let eSmall : J ≌ SmallModel.{w} J := equivSmallModel.{w} J
    have _ : IsFiltered (SmallModel.{w} J) := IsFiltered.of_equivalence eSmall
    have hcSmall : IsColimit (cLex.whisker eSmall.inverse) :=
      (Functor.Final.isColimitWhiskerEquiv eSmall.inverse cLex).symm hcLex
    obtain ⟨j, s, hs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcSmall (𝟙 F₀)
    let X : D := (eSmall.inverse.obj j).left
    let r : (lexShrinkYoneda.{w} D).obj X ⟶ F₀ := cLex.ι.app (eSmall.inverse.obj j)
    have hs' : s ≫ r = 𝟙 F₀ := hs
    let p : X ⟶ X := (lexShrinkYoneda.{w} D).preimage (r ≫ s)
    have hp_map : (lexShrinkYoneda.{w} D).map p = r ≫ s := (lexShrinkYoneda.{w} D).map_preimage _
    have hp : p ≫ p = p := by
      apply (lexShrinkYoneda.{w} D).map_injective
      rw [Functor.map_comp, hp_map, Category.assoc, ← Category.assoc s r s, hs', Category.id_comp]
    have _ : IsIdempotentComplete D := isIdempotentComplete_of_hasCoequalizers D
    obtain ⟨X', i', π', hiπ, hπi⟩ := IsIdempotentComplete.idempotents_split X p hp
    have eIso : (lexShrinkYoneda.{w} D).obj X' ≅ F₀ :=
      { hom := (lexShrinkYoneda.{w} D).map i' ≫ r
        inv := s ≫ (lexShrinkYoneda.{w} D).map π'
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc r s _, ← hp_map, ← Functor.map_comp,
            ← Functor.map_comp, ← hπi, Category.assoc, hiπ, Category.comp_id, hiπ,
            CategoryTheory.Functor.map_id]
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc ((lexShrinkYoneda.{w} D).map π') _,
            ← Functor.map_comp, hπi, hp_map, ← Category.assoc, ← Category.assoc s r s, hs',
            Category.id_comp, hs'] }
    exact ⟨X', ⟨ObjectProperty.isoMk _ eIso⟩⟩

/-- **Gabriel–Ulmer Duality Headline Theorem** relating LFP categories `A` and `LexPresheaf.{w} D`
and identifying compact objects of `LexPresheaf.{w} D` with `D`. -/
theorem gabrielUlmer_lexPresheaf_locallyFPEquiv
    (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{w} A] :
    Nonempty (A ≌ LexPresheaf.{w} (PresentableSmallModel A ℵ₀)) ∧
      (∀ (D : Type w) [SmallCategory D] [HasFiniteColimits D],
        IsLocallyFinitelyPresentable.{w} (LexPresheaf.{w} D)) ∧
      Nonempty ((ObjectProperty.isFinitelyPresentable.{w} A).FullSubcategory ≌
        PresentableSmallModel A ℵ₀) ∧
      (∀ (D : Type w) [SmallCategory D] [HasFiniteColimits D],
        (lexShrinkYonedaToFinitelyPresentable.{w} D).Full ∧
        (lexShrinkYonedaToFinitelyPresentable.{w} D).Faithful ∧
        Nonempty (D ≌
          (ObjectProperty.isFinitelyPresentable.{w} (LexPresheaf.{w} D)).FullSubcategory)) := by
  refine ⟨⟨gabrielUlmerLexEquiv A⟩, fun D _ _ ↦ isLocallyFinitelyPresentable_lexPresheaf D,
    ⟨equivSmallModel.{w} (isCardinalPresentable A ℵ₀).FullSubcategory⟩, fun D _ _ ↦ ?_⟩
  have _ : (lexShrinkYonedaToFinitelyPresentable.{w} D).IsEquivalence := {}
  exact ⟨inferInstance, inferInstance, ⟨(lexShrinkYonedaToFinitelyPresentable.{w} D).asEquivalence⟩⟩

end GabrielUlmerDuality

section AccessibleAdjointFunctorTheorem

/-- **Accessible Left Adjoint Functor Theorem**: `F : C ⥤ D` between locally `w`-presentable
categories is a left adjoint iff it preserves `{w, w}`-small colimits. -/
theorem isLeftAdjoint_iff_preservesColimitsOfSize
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D] (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ Nonempty (PreservesColimitsOfSize.{w, w} F) := by
  refine ⟨fun _ ↦ ⟨inferInstance⟩, fun ⟨_⟩ ↦ ?_⟩
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  have _ : WellPowered.{w} Cᵒᵖ := wellCopowered_of_isCardinalLocallyPresentable C κ
  obtain ⟨P, _, hPgen⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  exact isLeftAdjoint_of_preservesColimits_of_isSeparating hPgen.isStrongGenerator.isSeparating F

/-- **Accessible Right Adjoint Functor Theorem**: `G : C ⥤ D` between locally `w`-presentable
categories is a right adjoint iff it is `w`-accessible and preserves `{w, w}`-small limits. -/
theorem isRightAdjoint_iff_isAccessible_and_preservesLimitsOfSize
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D] (G : C ⥤ D) :
    G.IsRightAdjoint ↔ G.IsAccessible.{w} ∧ Nonempty (PreservesLimitsOfSize.{w, w} G) :=
  Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits G

/-- **Accessible Adjoint Functor Theorem (Unified Packaging)** for locally `w`-presentable
categories `C` and `D`, including adjoint `κ`-presentability criteria. -/
theorem accessibleFunctor_adjointFunctorTheorem
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D] :
    (∀ (F : C ⥤ D), F.IsLeftAdjoint ↔ Nonempty (PreservesColimitsOfSize.{w, w} F)) ∧
      (∀ (G : D ⥤ C),
        G.IsRightAdjoint ↔ G.IsAccessible.{w} ∧ Nonempty (PreservesLimitsOfSize.{w, w} G)) ∧
      (∀ (κ : Cardinal.{w}) [Fact κ.IsRegular] (G : D ⥤ C)
        [G.IsRightAdjoint] [G.IsCardinalAccessible κ],
        G.leftAdjoint.PreservesCardinalPresentable κ) ∧
      (∀ (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ]
        {F : C ⥤ D} {G : D ⥤ C} (_ : F ⊣ G),
        F.PreservesCardinalPresentable κ ↔ G.IsCardinalAccessible κ) :=
  ⟨fun F ↦ isLeftAdjoint_iff_preservesColimitsOfSize F,
   fun G ↦ isRightAdjoint_iff_isAccessible_and_preservesLimitsOfSize G,
   fun κ _ G _ _ ↦ preservesCardinalPresentable_leftAdjoint_of_isCardinalAccessible κ G,
   fun κ _ _ _ _ adj ↦ adj.preservesCardinalPresentable_iff_isCardinalAccessible κ⟩

end AccessibleAdjointFunctorTheorem

section Witnesses

/-- Concrete Gabriel–Ulmer duality witness for `Type u` with `ULift.{u} Bool` and `ULift.{u} ℕ`. -/
private theorem type_gabrielUlmer_equiv_witness :
    Nonempty ((Type u) ≌ LexPresheaf.{u} (PresentableSmallModel (Type u) ℵ₀)) ∧
      IsFinitelyPresentable.{u} (ULift.{u} Bool) ∧ ¬ IsFinitelyPresentable.{u} (ULift.{u} ℕ) := by
  have hBool : IsFinitelyPresentable.{u} (ULift.{u} Bool) := by
    change IsCardinalPresentable.{u} (ULift.{u} Bool) Cardinal.aleph0.{u}
    rw [Types.isCardinalPresentable_iff Cardinal.aleph0.{u}, hasCardinalLT_aleph0_iff]
    infer_instance
  have hNat : ¬ IsFinitelyPresentable.{u} (ULift.{u} ℕ) := by
    change ¬ IsCardinalPresentable.{u} (ULift.{u} ℕ) Cardinal.aleph0.{u}
    rw [Types.isCardinalPresentable_iff Cardinal.aleph0.{u}, hasCardinalLT_aleph0_iff]
    exact not_finite_iff_infinite.mpr inferInstance
  exact ⟨⟨gabrielUlmerLexEquiv (Type u)⟩, hBool, hNat⟩

/-- The `ObjectProperty (Type u)` of subsingleton types. -/
@[expose] def subsingletonObjectProperty : ObjectProperty (Type u) := fun X ↦ Subsingleton X

/-- The unique morphism `ULift.{u} Bool ⟶ PUnit.{u + 1}` generating `subsingletonObjectProperty`. -/
@[expose] def subsingletonMorph : ULift.{u} Bool ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit

/-- A type `Z : Type u` is orthogonal to `subsingletonMorph.{u}` iff `Z` is a `Subsingleton`. -/
theorem isLocal_single_subsingletonMorph :
    (MorphismProperty.single subsingletonMorph.{u}).isLocal = subsingletonObjectProperty.{u} := by
  ext Z; rw [MorphismProperty.isLocal_single_iff_bijective]; constructor
  · intro hbij; refine ⟨fun z₁ z₂ ↦ ?_⟩
    let φ : ULift.{u} Bool ⟶ Z := ↾fun (b : ULift.{u} Bool) ↦ if b.down then z₁ else z₂
    obtain ⟨g, hg⟩ := hbij.2 φ
    exact (types_congr_hom hg (ULift.up true)).symm.trans (types_congr_hom hg (ULift.up false))
  · intro hsub; refine ⟨fun g₁ g₂ _ ↦ ?_, fun φ ↦ ?_⟩
    · ext ⟨⟩; exact hsub.elim _ _
    · refine ⟨↾fun _ ↦ φ (ULift.up true), ?_⟩; ext x; exact hsub.elim _ _

private theorem isSmall_single_subsingletonMorph :
    MorphismProperty.IsSmall.{u} (MorphismProperty.single subsingletonMorph.{u}) := by
  have hsub : Subsingleton (MorphismProperty.single subsingletonMorph.{u}).toSet :=
    ⟨by
      rintro ⟨⟨_, _, h₁⟩, hh₁⟩ ⟨⟨_, _, h₂⟩, hh₂⟩; cases hh₁; cases hh₂
      exact Subtype.ext (Arrow.ext rfl rfl
        (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; ext ⟨⟩))⟩
  exact ⟨small_of_injective
    (f := fun _ : (MorphismProperty.single subsingletonMorph.{u}).toSet ↦
      (PUnit.unit : PUnit.{u + 1})) (fun _ _ _ ↦ hsub.elim _ _)⟩

private theorem subsingletonMorph_isFinitelyPresentable
    {X Y : Type u} (f : X ⟶ Y) (hf : MorphismProperty.single subsingletonMorph.{u} f) :
    IsCardinalPresentable.{u} X Cardinal.aleph0.{u} ∧
      IsCardinalPresentable.{u} Y Cardinal.aleph0.{u} := by
  cases hf
  simp only [Types.isCardinalPresentable_iff, hasCardinalLT_aleph0_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- Reflective instance for `subsingletonObjectProperty.{u}.ι`. -/
@[instance_reducible] noncomputable def reflectiveSubsingletonObjectProperty :
    Reflective subsingletonObjectProperty.{u}.ι := by
  have _ := isSmall_single_subsingletonMorph.{u}
  have hRefl := orthogonalReflective (MorphismProperty.single subsingletonMorph.{u})
    Cardinal.aleph0.{u} subsingletonMorph_isFinitelyPresentable
  rw [isLocal_single_subsingletonMorph] at hRefl; exact hRefl

/-- Concrete non-trivial orthogonality-class witness: `subsingletonObjectProperty.{u}` is
reflective and LFP, contains `PUnit.{u + 1}`, and excludes `ULift.{u} Bool`. -/
private theorem subsingletonObjectProperty_witness :
    Nonempty (Reflective subsingletonObjectProperty.{u}.ι) ∧
      IsLocallyFinitelyPresentable.{u} subsingletonObjectProperty.{u}.FullSubcategory ∧
      subsingletonObjectProperty.{u} PUnit.{u + 1} ∧
      ¬ subsingletonObjectProperty.{u} (ULift.{u} Bool) := by
  have _ := isSmall_single_subsingletonMorph.{u}
  have hLP := (smallOrthogonalityClass_reflective (MorphismProperty.single subsingletonMorph.{u})
    Cardinal.aleph0.{u} subsingletonMorph_isFinitelyPresentable).2.2.2.1 inferInstance
  rw [isLocal_single_subsingletonMorph] at hLP
  refine ⟨⟨reflectiveSubsingletonObjectProperty⟩, hLP,
    by dsimp [subsingletonObjectProperty]; infer_instance, fun hsub ↦ ?_⟩
  have h : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ := hsub.elim _ _; cases h

/-- Concrete accessible right-adjoint witness `coyoneda.obj (op (ULift.{u} Bool))` on `Type u`. -/
private theorem coyoneda_ulift_bool_accessible_rightAdjoint_witness :
    (coyoneda.obj (op (ULift.{u} Bool))).IsRightAdjoint ∧
      (coyoneda.obj (op (ULift.{u} Bool))).IsFinitelyAccessible.{u} ∧
      Nonempty (PreservesLimitsOfSize.{u, u} (coyoneda.obj (op (ULift.{u} Bool)))) :=
  ⟨isRightAdjoint_coyoneda_ulift_bool,
   (isCardinalPresentable_iff_isCardinalAccessible_coyoneda_obj (ULift.{u} Bool)
     Cardinal.aleph0.{u}).mp type_gabrielUlmer_equiv_witness.2.1,
   ⟨inferInstance⟩⟩

/-- Concrete limit-preserving right-adjoint witness `coyoneda.obj (op (ULift.{u} ℕ))` on
`Type u` which is accessible yet not finitely accessible (`ℵ₀`-accessible). -/
private theorem coyoneda_ulift_nat_limit_preserving_not_finitelyAccessible_witness :
    Nonempty (PreservesLimitsOfSize.{u, u} (coyoneda.obj (op (ULift.{u} ℕ)))) ∧
      (coyoneda.obj (op (ULift.{u} ℕ))).IsAccessible.{u} ∧
      ¬ (coyoneda.obj (op (ULift.{u} ℕ))).IsFinitelyAccessible.{u} :=
  ⟨⟨inferInstance⟩, inferInstanceAs (IsPresentable.{u} (ULift.{u} ℕ)), fun hAcc ↦
    type_gabrielUlmer_equiv_witness.2.2
      ((isCardinalPresentable_iff_isCardinalAccessible_coyoneda_obj (ULift.{u} ℕ)
        Cardinal.aleph0.{u}).mpr hAcc)⟩

/-- Concrete witness separating accessibility from right-adjointness:
`(Functor.const (Type u)).obj PEmpty.{u + 1}` is finitely accessible, yet not a right adjoint. -/
private theorem const_pempty_accessible_not_rightAdjoint_witness :
    ((Functor.const (Type u)).obj PEmpty.{u + 1}).IsFinitelyAccessible.{u} ∧
      ((Functor.const (Type u)).obj PEmpty.{u + 1}).IsAccessible.{u} ∧
      ¬ ((Functor.const (Type u)).obj PEmpty.{u + 1}).IsRightAdjoint ∧
      ¬ Nonempty (PreservesLimitsOfSize.{u, u}
        ((Functor.const (Type u)).obj PEmpty.{u + 1})) :=
  ⟨inferInstance, inferInstance, not_isRightAdjoint_const_pempty.{u}, fun ⟨_⟩ ↦
    not_isRightAdjoint_const_pempty.{u}
      ((isRightAdjoint_iff_isAccessible_and_preservesLimitsOfSize _).mpr
        ⟨inferInstance, ⟨inferInstance⟩⟩)⟩

end Witnesses

end PaperLib.CategoryTheory.Accessible
