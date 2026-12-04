/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import TauCeti.Algebra.Homology.ShortComplex.Preadditive
public import TauCeti.CategoryTheory.Exact.Conflation
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

import PaperLib.CategoryTheory.Exact.QuillenExact.DiagramLemmas
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Data.ZMod.MulCastHom

/-!
# Pointwise Functor Exactness, the Nine Lemma, and the Exact Category of Conflations

This module extends Quillen exact structures pointwise to functor categories and componentwise to
three-term complexes, proves all row and column forms of the `3 × 3` (nine) lemma in any Quillen
exact category, deduces Quillen's exact structure on `ConflationCategory E`, and exhibits
`[Nontrivial]` module-category realizations and sharpness witnesses. All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `CategoryTheory.Exact.functorCategory`: pointwise Quillen exact structure on `J ⥤ C`.
- `CategoryTheory.ShortComplex.transpose`, `CategoryTheory.ShortComplex.transposeEquivalence`:
  involutive transpose endofunctor and self-equivalence on `ShortComplex (ShortComplex C)`
  exchanging rows with columns.
- `CategoryTheory.Exact.shortComplex`: componentwise Quillen exact structure on `ShortComplex C`.
- `CategoryTheory.Exact.conflationCategory`: Quillen's canonical exact structure on
  `E.ConflationCategory`.
- `CategoryTheory.Exact.intSubgroupNineLemmaGrid`: `3 × 3` subgroup-chain grid in
  `ModuleCat.{0} ℤ` attached to `(m * k)ℤ ⊆ mℤ ⊆ ℤ`.
- `CategoryTheory.Exact.HasSharpMiddleRowWitness`: existence predicate witnessing sharpness of
  the middle-row complex condition `f₂ ≫ g₂ = 0`.

## Main results

- `CategoryTheory.Exact.IsKernelCokernelPair.of_evaluation`,
  `CategoryTheory.Exact.functorCategory_conflation_iff`,
  `CategoryTheory.Exact.functorCategory_isInflation_iff`,
  `CategoryTheory.Exact.functorCategory_isDeflation_iff`,
  `CategoryTheory.Exact.isConflationExact_evaluation`,
  `CategoryTheory.Exact.isConflationExact_const`,
  `CategoryTheory.Exact.isConflationExact_whiskeringLeft`,
  `CategoryTheory.Exact.IsConflationExact.whiskeringRight`: characterizations of pointwise
  conflations, inflations, and deflations on `J ⥤ C` and exactness of evaluation, constant,
  and whiskering functors.
- `CategoryTheory.Exact.IsKernelCokernelPair.of_shortComplex_π`,
  `CategoryTheory.Exact.shortComplex_conflation_iff`,
  `CategoryTheory.Exact.shortComplex_isInflation_iff`,
  `CategoryTheory.Exact.shortComplex_isDeflation_iff`,
  `CategoryTheory.Exact.isConflationExact_shortComplex_π₁`,
  `CategoryTheory.Exact.isConflationExact_shortComplex_π₂`,
  `CategoryTheory.Exact.isConflationExact_shortComplex_π₃`,
  `CategoryTheory.Exact.IsConflationExact.mapShortComplex`: characterizations of componentwise
  conflations, inflations, and deflations on `ShortComplex C`, exactness of coordinate
  projections, and functoriality of `mapShortComplex`.
- `CategoryTheory.Exact.nine_lemma_row₃`, `CategoryTheory.Exact.nine_lemma_row₁`,
  `CategoryTheory.Exact.nine_lemma_row₂`, `CategoryTheory.Exact.nine_lemma_col₃`,
  `CategoryTheory.Exact.nine_lemma_col₁`, `CategoryTheory.Exact.nine_lemma_col₂`,
  `CategoryTheory.Exact.conflation_X₃_of_shortComplex_conflation`,
  `CategoryTheory.Exact.conflation_X₁_of_shortComplex_conflation`,
  `CategoryTheory.Exact.conflation_X₂_of_shortComplex_conflation`: all six row and column forms
  of the `3 × 3` (nine) lemma in an arbitrary Quillen exact category.
- `CategoryTheory.Exact.isExtensionClosed_conflation`,
  `CategoryTheory.Exact.isClosedUnderKernelsOfDeflations_conflation`,
  `CategoryTheory.Exact.isClosedUnderCokernelsOfInflations_conflation`,
  `CategoryTheory.Exact.isConflationExact_conflationCategory_ι`,
  `CategoryTheory.Exact.reflectsConflations_conflationCategory_ι`,
  `CategoryTheory.Exact.isConflationExact_conflationCategory_π₁`,
  `CategoryTheory.Exact.isConflationExact_conflationCategory_π₂`,
  `CategoryTheory.Exact.isConflationExact_conflationCategory_π₃`,
  `CategoryTheory.Exact.IsConflationExact.conflationCategoryMap`: closure properties of
  `E`-conflations inside `ShortComplex C` and exactness/functoriality of `conflationCategory E`.
- `CategoryTheory.Exact.intSubgroupNineLemmaGrid_conflations`,
  `CategoryTheory.Exact.intSubgroupNineLemmaGrid_nonSplit`,
  `CategoryTheory.Exact.intSubgroupNineLemmaGrid_two_three_nonSplit`,
  `CategoryTheory.Exact.intSubgroupNineLemmaGrid_two_two_nonSplit_X₃`,
  `CategoryTheory.Exact.middleRowComplexCondition_sharpness`,
  `CategoryTheory.Exact.middleRowComplexCondition_sharpness_fgModuleCat_rat`,
  `CategoryTheory.Exact.middleRowComplexCondition_sharpness_moduleCat_rat`: non-split
  realizations and sharpness of the middle-row complex condition.

## Implementation notes

Auxiliary additive, zero-object, binary-biproduct, and full-subcategory closure instances on
Mathlib and `TauCeti` types (`CategoryTheory.Functor.instAdditiveConst`,
`CategoryTheory.Functor.instAdditiveMapShortComplex`,
`CategoryTheory.ShortComplex.instHasZeroObject`,
`CategoryTheory.ShortComplex.instHasBinaryBiproducts`,
`CategoryTheory.Exact.ConflationCategory.instAdditiveMap`,
`CategoryTheory.Exact.instContainsZeroConflation`,
`CategoryTheory.Exact.instIsClosedUnderBinaryProductsConflation`) are scoped to
`CategoryTheory.Exact` (enable via `open scoped CategoryTheory.Exact`).

## References

- T. Bühler, *Exact categories*, Expo. Math. **28** (2010), 1–69,
  <https://doi.org/10.1016/j.exmath.2009.04.004>.
- D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. **341** (1973), 85–147,
  <https://doi.org/10.1007/bfb0067053>.
- S. Mac Lane, *Homology*, Grundlehren Math. Wiss. **114**, Springer, 1963,
  <https://doi.org/10.1007/978-3-642-62029-4>.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Stud. Adv. Math. **38**, 1994,
  <https://doi.org/10.1017/cbo9781139644136>.

## Tags

exact category, nine lemma, 3x3 lemma, functor category, short complex, conflation category
-/

public section
universe v v' v'' u u' u''

namespace CategoryTheory
open Limits ZeroObject
namespace Functor

/-- The constant-diagram functor into a preadditive category is additive. -/
theorem instAdditiveConst {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    [Preadditive C] : (Functor.const J : C ⥤ J ⥤ C).Additive where
scoped[CategoryTheory.Exact] attribute [instance] CategoryTheory.Functor.instAdditiveConst

/-- Mapping short complexes along an additive functor defines an additive functor. -/
theorem instAdditiveMapShortComplex {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    F.mapShortComplex.Additive := ⟨ShortComplex.hom_ext _ _ F.map_add F.map_add F.map_add⟩
scoped[CategoryTheory.Exact] attribute [instance] CategoryTheory.Functor.instAdditiveMapShortComplex

end Functor

namespace ShortComplex
/-- If `C` has zero morphisms and a zero object, then `ShortComplex C` has a zero object. -/
theorem instHasZeroObject {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] :
    HasZeroObject (ShortComplex C) :=
  ⟨⟨ShortComplex.mk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0) (by simp),
    fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ by apply ShortComplex.hom_ext <;> exact (isZero_zero C).eq_of_src _ _⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ by apply ShortComplex.hom_ext <;> exact (isZero_zero C).eq_of_tgt _ _⟩⟩⟩⟩
scoped[CategoryTheory.Exact] attribute [instance] CategoryTheory.ShortComplex.instHasZeroObject

/-- If `C` is preadditive with binary biproducts, then `ShortComplex C` has binary biproducts. -/
theorem instHasBinaryBiproducts {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : HasBinaryBiproducts (ShortComplex C) :=
  HasBinaryBiproducts.of_hasBinaryProducts
scoped[CategoryTheory.Exact] attribute [instance]
  CategoryTheory.ShortComplex.instHasBinaryBiproducts

section Transpose
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (G : ShortComplex (ShortComplex C))
  {G₁ G₂ : ShortComplex (ShortComplex C)} (φ : G₁ ⟶ G₂)

/-- Involutive transpose endofunctor on `ShortComplex (ShortComplex C)` exchanging rows with
columns. -/
@[expose] def transpose : ShortComplex (ShortComplex C) ⥤ ShortComplex (ShortComplex C) where
  obj G :=
    { X₁ := G.map π₁, X₂ := G.map π₂, X₃ := G.map π₃
      f := homMk G.X₁.f G.X₂.f G.X₃.f G.f.comm₁₂.symm G.g.comm₁₂.symm
      g := homMk G.X₁.g G.X₂.g G.X₃.g G.f.comm₂₃.symm G.g.comm₂₃.symm
      zero := hom_ext _ _ G.X₁.zero G.X₂.zero G.X₃.zero }
  map φ :=
    { τ₁ := π₁.mapShortComplex.map φ, τ₂ := π₂.mapShortComplex.map φ, τ₃ := π₃.mapShortComplex.map φ
      comm₁₂ := hom_ext _ _ φ.τ₁.comm₁₂ φ.τ₂.comm₁₂ φ.τ₃.comm₁₂
      comm₂₃ := hom_ext _ _ φ.τ₁.comm₂₃ φ.τ₂.comm₂₃ φ.τ₃.comm₂₃ }

/-- Explicit definition of `ShortComplex.transpose` on objects. -/
theorem transpose_obj_def :
    transpose.obj G = ShortComplex.mk (X₁ := G.map π₁) (X₂ := G.map π₂) (X₃ := G.map π₃)
      (homMk G.X₁.f G.X₂.f G.X₃.f G.f.comm₁₂.symm G.g.comm₁₂.symm)
      (homMk G.X₁.g G.X₂.g G.X₃.g G.f.comm₂₃.symm G.g.comm₂₃.symm)
      (hom_ext _ _ G.X₁.zero G.X₂.zero G.X₃.zero) := rfl

/-- The first row of `transpose.obj G` is the first column `G.map π₁`. -/
@[simp] theorem transpose_obj_X₁ : (transpose.obj G).X₁ = G.map π₁ := rfl

/-- The second row of `transpose.obj G` is the second column `G.map π₂`. -/
@[simp] theorem transpose_obj_X₂ : (transpose.obj G).X₂ = G.map π₂ := rfl

/-- The third row of `transpose.obj G` is the third column `G.map π₃`. -/
@[simp] theorem transpose_obj_X₃ : (transpose.obj G).X₃ = G.map π₃ := rfl

/-- The first differential of `transpose.obj G` assembles `G.X₁.f`, `G.X₂.f`, and `G.X₃.f`. -/
@[simp] theorem transpose_obj_f :
    (transpose.obj G).f = homMk G.X₁.f G.X₂.f G.X₃.f G.f.comm₁₂.symm G.g.comm₁₂.symm := rfl

/-- The second differential of `transpose.obj G` assembles `G.X₁.g`, `G.X₂.g`, and `G.X₃.g`. -/
@[simp] theorem transpose_obj_g :
    (transpose.obj G).g = homMk G.X₁.g G.X₂.g G.X₃.g G.f.comm₂₃.symm G.g.comm₂₃.symm := rfl

/-- First component of `transpose.map φ` is `π₁.mapShortComplex.map φ`. -/
@[simp] theorem transpose_map_τ₁ : (transpose.map φ).τ₁ = π₁.mapShortComplex.map φ := rfl

/-- Second component of `transpose.map φ` is `π₂.mapShortComplex.map φ`. -/
@[simp] theorem transpose_map_τ₂ : (transpose.map φ).τ₂ = π₂.mapShortComplex.map φ := rfl

/-- Third component of `transpose.map φ` is `π₃.mapShortComplex.map φ`. -/
@[simp] theorem transpose_map_τ₃ : (transpose.map φ).τ₃ = π₃.mapShortComplex.map φ := rfl

/-- The first column of `transpose.obj G` is the first row `G.X₁`. -/
@[simp] theorem transpose_map_π₁ : (transpose.obj G).map π₁ = G.X₁ := rfl

/-- The second column of `transpose.obj G` is the second row `G.X₂`. -/
@[simp] theorem transpose_map_π₂ : (transpose.obj G).map π₂ = G.X₂ := rfl

/-- The third column of `transpose.obj G` is the third row `G.X₃`. -/
@[simp] theorem transpose_map_π₃ : (transpose.obj G).map π₃ = G.X₃ := rfl

/-- `ShortComplex.transpose` is strictly involutive as an endofunctor. -/
@[simp] theorem transpose_transpose :
    (transpose : ShortComplex (ShortComplex C) ⥤ _) ⋙ transpose = 𝟭 _ := rfl

/-- `ShortComplex.transpose` is strictly involutive on objects. -/
@[simp] theorem transpose_obj_transpose_obj : transpose.obj (transpose.obj G) = G := rfl

/-- Involutive self-equivalence of `ShortComplex (ShortComplex C)` exchanging rows and columns. -/
@[expose] def transposeEquivalence :
    ShortComplex (ShortComplex C) ≌ ShortComplex (ShortComplex C) :=
  { functor := transpose, inverse := transpose, unitIso := Iso.refl _, counitIso := Iso.refl _,
    functor_unitIso_comp := fun _ ↦ by simp }

/-- Explicit definition of `ShortComplex.transposeEquivalence`. -/
theorem transposeEquivalence_def : (transposeEquivalence (C := C)) =
    { functor := transpose, inverse := transpose, unitIso := Iso.refl _, counitIso := Iso.refl _,
      functor_unitIso_comp := fun _ ↦ by simp } := rfl

/-- The forward functor of `ShortComplex.transposeEquivalence` is `ShortComplex.transpose`. -/
@[simp] theorem transposeEquivalence_functor :
    (transposeEquivalence (C := C)).functor = transpose := rfl

/-- The inverse functor of `ShortComplex.transposeEquivalence` is `ShortComplex.transpose`. -/
@[simp] theorem transposeEquivalence_inverse :
    (transposeEquivalence (C := C)).inverse = transpose := rfl

/-- The unit isomorphism of `ShortComplex.transposeEquivalence` is the identity. -/
@[simp] theorem transposeEquivalence_unitIso :
    (transposeEquivalence (C := C)).unitIso = Iso.refl _ := rfl

/-- The counit isomorphism of `ShortComplex.transposeEquivalence` is the identity. -/
@[simp] theorem transposeEquivalence_counitIso :
    (transposeEquivalence (C := C)).counitIso = Iso.refl _ := rfl

end Transpose

/-- Over a preadditive category, `ShortComplex.transpose` is an additive functor. -/
instance instAdditiveTranspose {C : Type u} [Category.{v} C] [Preadditive C] :
    (transpose (C := C)).Additive where
end ShortComplex
end CategoryTheory

namespace CategoryTheory.Exact
open TauCeti CategoryTheory CategoryTheory.Limits ZeroObject
open scoped CategoryTheory.Exact

/-- A short complex in `J ⥤ C` whose evaluations are kernel–cokernel pairs is a kernel–cokernel
pair. -/
theorem IsKernelCokernelPair.of_evaluation {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {J : Type u'} [Category.{v'} J] {S : ShortComplex (J ⥤ C)}
    (h : ∀ j : J, IsKernelCokernelPair (S.map ((evaluation J C).obj j))) :
    IsKernelCokernelPair S :=
  ⟨⟨evaluationJointlyReflectsLimits _ fun j ↦
      (isLimitMapConeForkEquiv' ((evaluation J C).obj j) S.zero).symm (h j).fIsKernel⟩,
    ⟨evaluationJointlyReflectsColimits _ fun j ↦
      (isColimitMapCoconeCoforkEquiv' ((evaluation J C).obj j) S.zero).symm (h j).gIsCokernel⟩⟩

/-- A short complex of short complexes whose three projections `π₁, π₂, π₃` are kernel–cokernel
pairs is itself a kernel–cokernel pair in `ShortComplex C`. -/
theorem IsKernelCokernelPair.of_shortComplex_π {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {G : ShortComplex (ShortComplex C)} (h₁ : IsKernelCokernelPair (G.map ShortComplex.π₁))
    (h₂ : IsKernelCokernelPair (G.map ShortComplex.π₂))
    (h₃ : IsKernelCokernelPair (G.map ShortComplex.π₃)) : IsKernelCokernelPair G :=
  ⟨⟨ShortComplex.isLimitOfIsLimitπ _ ((isLimitMapConeForkEquiv' _ G.zero).symm h₁.fIsKernel)
      ((isLimitMapConeForkEquiv' _ G.zero).symm h₂.fIsKernel)
      ((isLimitMapConeForkEquiv' _ G.zero).symm h₃.fIsKernel)⟩,
    ⟨ShortComplex.isColimitOfIsColimitπ _
      ((isColimitMapCoconeCoforkEquiv' _ G.zero).symm h₁.gIsCokernel)
      ((isColimitMapCoconeCoforkEquiv' _ G.zero).symm h₂.gIsCokernel)
      ((isColimitMapCoconeCoforkEquiv' _ G.zero).symm h₃.gIsCokernel)⟩⟩

/-- The functor on conflation categories induced by an additive conflation-preserving functor is
additive. -/
theorem ConflationCategory.instAdditiveMap
    {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u''} [Category.{v''} D] [Preadditive D]
    {E : ConflationClass C} {E' : ConflationClass D} (F : C ⥤ D) [F.Additive]
    (hF : ∀ {S : ShortComplex C}, E.Conflation S → E'.Conflation (S.map F)) :
    (ConflationClass.ConflationCategory.map F hF).Additive := by
  have := Functor.additive_of_iso (ConflationClass.ConflationCategory.mapCompιIso F hF).symm
  exact Functor.additive_of_comp_faithful _ (ConflationClass.ConflationCategory.ι E')
scoped[CategoryTheory.Exact] attribute [instance]
  CategoryTheory.Exact.ConflationCategory.instAdditiveMap

/-! ### 1. Pointwise Exact Structure on Functor Categories -/

section ParallelPairHelpers
variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private lemma hasColimit_parallelPair_comp {E : ExactStructure C} {X Y : D} (α : X ⟶ Y)
    (F : D ⥤ C) [F.PreservesZeroMorphisms] (h : E.IsInflation (F.map α)) :
    HasColimit (parallelPair α 0 ⋙ F) := by
  obtain ⟨_, _, _, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass (F.map α)).mp h
  have : HasCokernel (F.map α) := ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).gIsCokernel⟩⟩⟩
  exact hasColimit_of_iso (F := parallelPair (F.map α) 0)
    (diagramIsoParallelPair _ ≪≫ parallelPair.ext (Iso.refl _) (Iso.refl _)
      (by dsimp; rw [Category.comp_id, Category.id_comp])
      (by dsimp; rw [Category.comp_id, Category.id_comp, F.map_zero]))

private lemma hasLimit_parallelPair_comp {E : ExactStructure C} {X Y : D} (β : X ⟶ Y)
    (F : D ⥤ C) [F.PreservesZeroMorphisms] (h : E.IsDeflation (F.map β)) :
    HasLimit (parallelPair β 0 ⋙ F) := by
  obtain ⟨_, _, _, hS⟩ := (ConflationClass.isDeflation_iff E.toConflationClass (F.map β)).mp h
  have : HasKernel (F.map β) := ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).fIsKernel⟩⟩⟩
  let e : parallelPair β 0 ⋙ F ≅ parallelPair (F.map β) 0 :=
    diagramIsoParallelPair (parallelPair β 0 ⋙ F) ≪≫ parallelPair.ext (Iso.refl _) (Iso.refl _)
      (by dsimp; rw [Category.comp_id, Category.id_comp])
      (by dsimp; rw [Category.comp_id, Category.id_comp, F.map_zero])
  exact hasLimit_of_iso (F := parallelPair (F.map β) 0) e.symm

end ParallelPairHelpers

section SpanFlipHelpers
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]

private lemma hasColimit_span_flip {F G H : J ⥤ C} {α : F ⟶ G} {β : F ⟶ H}
    (h : ∀ j : J, HasPushout (α.app j) (β.app j)) (j : J) : HasColimit ((span α β).flip.obj j) :=
  have := h j
  hasColimit_of_iso (F := span (α.app j) (β.app j)) (spanCompIso ((evaluation J C).obj j) α β)

private lemma hasLimit_cospan_flip {F G H : J ⥤ C} {α : F ⟶ H} {β : G ⟶ H}
    (h : ∀ j : J, HasPullback (α.app j) (β.app j)) (j : J) : HasLimit ((cospan α β).flip.obj j) :=
  have := h j
  hasLimit_of_iso (F := cospan (α.app j) (β.app j))
    (cospanCompIso ((evaluation J C).obj j) α β).symm

end SpanFlipHelpers

section FunctorCategory
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) (J : Type u') [Category.{v'} J]

private def functorCategoryConflationClass : ConflationClass (J ⥤ C) where
  Conflation S := ∀ j : J, E.Conflation (S.map ((evaluation J C).obj j))
  isKernelCokernelPair _ hS :=
    IsKernelCokernelPair.of_evaluation fun j ↦ E.isKernelCokernelPair _ (hS j)
  isClosedUnderIsomorphisms :=
    ⟨fun e hS j ↦ E.conflation_of_iso (((evaluation J C).obj j).mapShortComplex.mapIso e) (hS j)⟩

private theorem functorCategoryConflationClass_isInflation_iff {E : ExactStructure C}
    {J : Type u'} [Category.{v'} J] {F G : J ⥤ C} (α : F ⟶ G) :
    (functorCategoryConflationClass E J).IsInflation α ↔ ∀ j : J, E.IsInflation (α.app j) := by
  refine ⟨fun hα j ↦ ?_, fun hα ↦ ?_⟩
  · obtain ⟨H, β, z, hS⟩ := (ConflationClass.isInflation_iff _ _).mp hα
    exact (ConflationClass.isInflation_iff _ _).mpr
      ⟨H.obj j, β.app j, by rw [← NatTrans.comp_app, z, NatTrans.app_zero], hS j⟩
  · have : ∀ j : J, HasColimit ((parallelPair α 0).flip.obj j) :=
      fun j ↦ hasColimit_parallelPair_comp α ((evaluation J C).obj j) (hα j)
    exact (ConflationClass.isInflation_iff _ _).mpr ⟨cokernel α, cokernel.π α,
      cokernel.condition α, fun j ↦ E.conflation_of_isColimit_of_isInflation
        ((isColimitMapCoconeCoforkEquiv' ((evaluation J C).obj j) (cokernel.condition α))
          (isColimitOfPreserves ((evaluation J C).obj j) (cokernelIsCokernel α))) (hα j)⟩

private theorem functorCategoryConflationClass_isDeflation_iff {E : ExactStructure C}
    {J : Type u'} [Category.{v'} J] {G H : J ⥤ C} (β : G ⟶ H) :
    (functorCategoryConflationClass E J).IsDeflation β ↔ ∀ j : J, E.IsDeflation (β.app j) := by
  refine ⟨fun hβ j ↦ ?_, fun hβ ↦ ?_⟩
  · obtain ⟨F, α, z, hS⟩ := (ConflationClass.isDeflation_iff _ _).mp hβ
    exact (ConflationClass.isDeflation_iff _ _).mpr
      ⟨F.obj j, α.app j, by rw [← NatTrans.comp_app, z, NatTrans.app_zero], hS j⟩
  · have : ∀ j : J, HasLimit ((parallelPair β 0).flip.obj j) :=
      fun j ↦ hasLimit_parallelPair_comp β ((evaluation J C).obj j) (hβ j)
    exact (ConflationClass.isDeflation_iff _ _).mpr ⟨kernel β, kernel.ι β,
      kernel.condition β, fun j ↦ E.conflation_of_isLimit_of_isDeflation
        ((isLimitMapConeForkEquiv' ((evaluation J C).obj j) (kernel.condition β))
          (isLimitOfPreserves ((evaluation J C).obj j) (kernelIsKernel β))) (hβ j)⟩

/-- **Pointwise Quillen exact structure on `J ⥤ C`.** -/
noncomputable def functorCategory : ExactStructure (J ⥤ C) where
  toConflationClass := functorCategoryConflationClass E J
  -- Step: identity and composition axioms lift pointwise from `E`.
  isInflation_id F := (functorCategoryConflationClass_isInflation_iff _).2 fun j ↦ by
    simpa using E.isInflation_id (F.obj j)
  isDeflation_id F := (functorCategoryConflationClass_isDeflation_iff _).2 fun j ↦ by
    simpa using E.isDeflation_id (F.obj j)
  isInflation_comp α β hα hβ := (functorCategoryConflationClass_isInflation_iff _).2 fun j ↦ by
    simpa using E.isInflation_comp _ _ ((functorCategoryConflationClass_isInflation_iff α).1 hα j)
      ((functorCategoryConflationClass_isInflation_iff β).1 hβ j)
  isDeflation_comp α β hα hβ := (functorCategoryConflationClass_isDeflation_iff _).2 fun j ↦ by
    simpa using E.isDeflation_comp _ _ ((functorCategoryConflationClass_isDeflation_iff α).1 hα j)
      ((functorCategoryConflationClass_isDeflation_iff β).1 hβ j)
  -- Step: pushouts along inflations and cobase change stability lift objectwise.
  hasPushouts_inflations := ⟨fun β hα ↦ by
    have := hasColimit_span_flip fun j ↦ E.hasPushouts_inflations.hasPushout (β.app j)
      ((functorCategoryConflationClass_isInflation_iff _).1 hα j)
    infer_instance⟩
  isStableUnderCobaseChange_inflations := ⟨fun {_ _ _ _ α β _ _} sq hα ↦ by
    have hα' := (functorCategoryConflationClass_isInflation_iff α).1 hα
    have := hasColimit_span_flip fun j ↦
      have := E.hasPushouts_inflations.hasPushout (β.app j) (hα' j)
      hasPushout_symmetry (α.app j) (β.app j)
    exact (functorCategoryConflationClass_isInflation_iff _).2 fun j ↦
      E.isStableUnderCobaseChange_inflations.of_isPushout (sq.map ((evaluation J C).obj j)) (hα' j)⟩
  -- Step: pullbacks along deflations and base change stability lift objectwise.
  hasPullbacks_deflations := ⟨fun β hα ↦ by
    have := hasLimit_cospan_flip fun j ↦ E.hasPullbacks_deflations.hasPullback (β.app j)
      ((functorCategoryConflationClass_isDeflation_iff _).1 hα j)
    infer_instance⟩
  isStableUnderBaseChange_deflations := ⟨fun {_ _ _ _ α β _ _} sq hβ ↦ by
    have hβ' := (functorCategoryConflationClass_isDeflation_iff β).1 hβ
    have := hasLimit_cospan_flip fun j ↦ E.hasPullbacks_deflations.hasPullback (α.app j) (hβ' j)
    exact (functorCategoryConflationClass_isDeflation_iff _).2 fun j ↦
      E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ((evaluation J C).obj j)) (hβ' j)⟩

/-- A short complex in `J ⥤ C` is a conflation for `functorCategory E J` iff every evaluation at
`j : J` is an `E`-conflation. -/
@[grind =] theorem functorCategory_conflation_iff (S : ShortComplex (J ⥤ C)) :
    (functorCategory E J).Conflation S ↔
      ∀ j : J, E.Conflation (S.map ((evaluation J C).obj j)) := Iff.rfl

/-- A natural transformation is an inflation for `functorCategory E J` iff each component is an
`E`-inflation. -/
@[grind =] theorem functorCategory_isInflation_iff {F G : J ⥤ C} (α : F ⟶ G) :
    (functorCategory E J).IsInflation α ↔ ∀ j : J, E.IsInflation (α.app j) :=
  functorCategoryConflationClass_isInflation_iff α

/-- A natural transformation is a deflation for `functorCategory E J` iff each component is an
`E`-deflation. -/
@[grind =] theorem functorCategory_isDeflation_iff {G H : J ⥤ C} (β : G ⟶ H) :
    (functorCategory E J).IsDeflation β ↔ ∀ j : J, E.IsDeflation (β.app j) :=
  functorCategoryConflationClass_isDeflation_iff β

/-- Every evaluation functor `ev_j : (J ⥤ C) ⥤ C` is conflation-exact. -/
theorem isConflationExact_evaluation (j : J) :
    (functorCategory E J).IsConflationExact E ((evaluation J C).obj j) := ⟨fun hS ↦ hS j⟩

/-- The constant-diagram functor `Functor.const J : C ⥤ (J ⥤ C)` is conflation-exact. -/
theorem isConflationExact_const :
    E.IsConflationExact (functorCategory E J) (Functor.const J) :=
  ⟨fun hS _ ↦ hS⟩

end FunctorCategory

section FunctorCategoryWhiskering
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Precomposition `(whiskeringLeft J K C).obj G` along `G : J ⥤ K` is conflation-exact. -/
theorem isConflationExact_whiskeringLeft (E : ExactStructure C) {J : Type u'} [Category.{v'} J]
    {K : Type u''} [Category.{v''} K] (G : J ⥤ K) :
    (functorCategory E K).IsConflationExact (functorCategory E J)
      ((Functor.whiskeringLeft J K C).obj G) := ⟨fun hS j ↦ hS (G.obj j)⟩

/-- Postcomposition `(whiskeringRight J C D).obj F` along a conflation-exact `F` is exact. -/
theorem IsConflationExact.whiskeringRight {D : Type u''} [Category.{v''} D] [Preadditive D]
    [HasZeroObject D] [HasBinaryBiproducts D] {E : ExactStructure C} {E' : ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (J : Type u') [Category.{v'} J] :
    (functorCategory E J).IsConflationExact (functorCategory E' J)
      ((Functor.whiskeringRight J C D).obj F) := ⟨fun hS j ↦ hF.map_conflation (hS j)⟩

end FunctorCategoryWhiskering

/-! ### 2. Componentwise Exact Structure on `ShortComplex C` -/

section ShortComplexSpanHelpers
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

private lemma hasPushout_shortComplex_of_π {R S T : ShortComplex C} {α : R ⟶ S} {β : R ⟶ T}
    (_h₁ : HasPushout α.τ₁ β.τ₁) (_h₂ : HasPushout α.τ₂ β.τ₂) (_h₃ : HasPushout α.τ₃ β.τ₃) :
    HasColimit (span α β ⋙ ShortComplex.π₁) ∧ HasColimit (span α β ⋙ ShortComplex.π₂) ∧
      HasColimit (span α β ⋙ ShortComplex.π₃) :=
  ⟨hasColimit_of_iso (F := span α.τ₁ β.τ₁) (spanCompIso ShortComplex.π₁ α β),
    hasColimit_of_iso (F := span α.τ₂ β.τ₂) (spanCompIso ShortComplex.π₂ α β),
    hasColimit_of_iso (F := span α.τ₃ β.τ₃) (spanCompIso ShortComplex.π₃ α β)⟩

private lemma hasPullback_shortComplex_of_π {R S T : ShortComplex C} {α : R ⟶ T} {β : S ⟶ T}
    (_h₁ : HasPullback α.τ₁ β.τ₁) (_h₂ : HasPullback α.τ₂ β.τ₂) (_h₃ : HasPullback α.τ₃ β.τ₃) :
    HasLimit (cospan α β ⋙ ShortComplex.π₁) ∧ HasLimit (cospan α β ⋙ ShortComplex.π₂) ∧
      HasLimit (cospan α β ⋙ ShortComplex.π₃) :=
  ⟨hasLimit_of_iso (F := cospan α.τ₁ β.τ₁) (cospanCompIso ShortComplex.π₁ α β).symm,
    hasLimit_of_iso (F := cospan α.τ₂ β.τ₂) (cospanCompIso ShortComplex.π₂ α β).symm,
    hasLimit_of_iso (F := cospan α.τ₃ β.τ₃) (cospanCompIso ShortComplex.π₃ α β).symm⟩

end ShortComplexSpanHelpers

section ShortComplexExact
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private def shortComplexConflationClass (E : ExactStructure C) :
    ConflationClass (ShortComplex C) where
  Conflation G := E.Conflation (G.map ShortComplex.π₁) ∧
    E.Conflation (G.map ShortComplex.π₂) ∧ E.Conflation (G.map ShortComplex.π₃)
  isKernelCokernelPair _ hG := IsKernelCokernelPair.of_shortComplex_π
    (E.isKernelCokernelPair _ hG.1) (E.isKernelCokernelPair _ hG.2.1)
    (E.isKernelCokernelPair _ hG.2.2)
  isClosedUnderIsomorphisms := ⟨fun e hG ↦
    ⟨E.conflation_of_iso (ShortComplex.π₁.mapShortComplex.mapIso e) hG.1,
      E.conflation_of_iso (ShortComplex.π₂.mapShortComplex.mapIso e) hG.2.1,
      E.conflation_of_iso (ShortComplex.π₃.mapShortComplex.mapIso e) hG.2.2⟩⟩

private theorem shortComplexConflationClass_isInflation_iff {E : ExactStructure C}
    {R S : ShortComplex C} (α : R ⟶ S) : (shortComplexConflationClass E).IsInflation α ↔
      E.IsInflation α.τ₁ ∧ E.IsInflation α.τ₂ ∧ E.IsInflation α.τ₃ := by
  refine ⟨fun hα ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · obtain ⟨T, β, z, h₁, h₂, h₃⟩ := (ConflationClass.isInflation_iff _ α).mp hα
    have hf (F : ShortComplex C ⥤ C) [F.PreservesZeroMorphisms] (h : E.Conflation _) :
        E.IsInflation (F.map α) := (ConflationClass.isInflation_iff _ _).mpr
      ⟨F.obj T, F.map β, by rw [← F.map_comp, z, F.map_zero], h⟩
    exact ⟨hf ShortComplex.π₁ h₁, hf ShortComplex.π₂ h₂, hf ShortComplex.π₃ h₃⟩
  · have := hasColimit_parallelPair_comp α ShortComplex.π₁ h₁
    have := hasColimit_parallelPair_comp α ShortComplex.π₂ h₂
    have := hasColimit_parallelPair_comp α ShortComplex.π₃ h₃
    have hc (F : ShortComplex C ⥤ C) [F.PreservesZeroMorphisms]
        [PreservesColimit (parallelPair α 0) F] (h : E.IsInflation (F.map α)) :
        E.Conflation ((ShortComplex.mk α (cokernel.π α) (cokernel.condition α)).map F) :=
      E.conflation_of_isColimit_of_isInflation ((isColimitMapCoconeCoforkEquiv' F
        (cokernel.condition α)) (isColimitOfPreserves F (cokernelIsCokernel α))) h
    exact (ConflationClass.isInflation_iff _ α).mpr ⟨cokernel α, cokernel.π α,
      cokernel.condition α, hc ShortComplex.π₁ h₁, hc ShortComplex.π₂ h₂, hc ShortComplex.π₃ h₃⟩

private theorem shortComplexConflationClass_isDeflation_iff {E : ExactStructure C}
    {S T : ShortComplex C} (β : S ⟶ T) : (shortComplexConflationClass E).IsDeflation β ↔
      E.IsDeflation β.τ₁ ∧ E.IsDeflation β.τ₂ ∧ E.IsDeflation β.τ₃ := by
  refine ⟨fun hβ ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · obtain ⟨R, α, z, h₁, h₂, h₃⟩ := (ConflationClass.isDeflation_iff _ β).mp hβ
    have hf (F : ShortComplex C ⥤ C) [F.PreservesZeroMorphisms] (h : E.Conflation _) :
        E.IsDeflation (F.map β) := (ConflationClass.isDeflation_iff _ _).mpr
      ⟨F.obj R, F.map α, by rw [← F.map_comp, z, F.map_zero], h⟩
    exact ⟨hf ShortComplex.π₁ h₁, hf ShortComplex.π₂ h₂, hf ShortComplex.π₃ h₃⟩
  · have := hasLimit_parallelPair_comp β ShortComplex.π₁ h₁
    have := hasLimit_parallelPair_comp β ShortComplex.π₂ h₂
    have := hasLimit_parallelPair_comp β ShortComplex.π₃ h₃
    have hk (F : ShortComplex C ⥤ C) [F.PreservesZeroMorphisms]
        [PreservesLimit (parallelPair β 0) F] (h : E.IsDeflation (F.map β)) :
        E.Conflation ((ShortComplex.mk (kernel.ι β) β (kernel.condition β)).map F) :=
      E.conflation_of_isLimit_of_isDeflation ((isLimitMapConeForkEquiv' F
        (kernel.condition β)) (isLimitOfPreserves F (kernelIsKernel β))) h
    exact (ConflationClass.isDeflation_iff _ β).mpr ⟨kernel β, kernel.ι β,
      kernel.condition β, hk ShortComplex.π₁ h₁, hk ShortComplex.π₂ h₂, hk ShortComplex.π₃ h₃⟩

/-- **Componentwise Quillen exact structure on `ShortComplex C`.** -/
noncomputable def shortComplex (E : ExactStructure C) : ExactStructure (ShortComplex C) where
  toConflationClass := shortComplexConflationClass E
  -- Step: identity and composition axioms hold componentwise in `π₁`, `π₂`, `π₃`.
  isInflation_id R := (shortComplexConflationClass_isInflation_iff _).2
    ⟨E.isInflation_id R.X₁, E.isInflation_id R.X₂, E.isInflation_id R.X₃⟩
  isDeflation_id R := (shortComplexConflationClass_isDeflation_iff _).2
    ⟨E.isDeflation_id R.X₁, E.isDeflation_id R.X₂, E.isDeflation_id R.X₃⟩
  isInflation_comp α β hα hβ := by
    obtain ⟨a₁, a₂, a₃⟩ := (shortComplexConflationClass_isInflation_iff α).1 hα
    obtain ⟨b₁, b₂, b₃⟩ := (shortComplexConflationClass_isInflation_iff β).1 hβ
    exact (shortComplexConflationClass_isInflation_iff _).2
      ⟨E.isInflation_comp _ _ a₁ b₁, E.isInflation_comp _ _ a₂ b₂, E.isInflation_comp _ _ a₃ b₃⟩
  isDeflation_comp α β hα hβ := by
    obtain ⟨a₁, a₂, a₃⟩ := (shortComplexConflationClass_isDeflation_iff α).1 hα
    obtain ⟨b₁, b₂, b₃⟩ := (shortComplexConflationClass_isDeflation_iff β).1 hβ
    exact (shortComplexConflationClass_isDeflation_iff _).2
      ⟨E.isDeflation_comp _ _ a₁ b₁, E.isDeflation_comp _ _ a₂ b₂, E.isDeflation_comp _ _ a₃ b₃⟩
  -- Step: pushouts along inflations and cobase change stability assemble componentwise.
  hasPushouts_inflations := ⟨fun β hα ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := (shortComplexConflationClass_isInflation_iff _).1 hα
    obtain ⟨_, _, _⟩ := hasPushout_shortComplex_of_π (E.hasPushouts_inflations.hasPushout β.τ₁ h₁)
      (E.hasPushouts_inflations.hasPushout β.τ₂ h₂) (E.hasPushouts_inflations.hasPushout β.τ₃ h₃)
    infer_instance⟩
  isStableUnderCobaseChange_inflations := ⟨fun {_ _ _ _ α β _ _} sq hα ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := (shortComplexConflationClass_isInflation_iff α).1 hα
    obtain ⟨_, _, _⟩ := hasPushout_shortComplex_of_π
      (have := E.hasPushouts_inflations.hasPushout β.τ₁ h₁; hasPushout_symmetry α.τ₁ β.τ₁)
      (have := E.hasPushouts_inflations.hasPushout β.τ₂ h₂; hasPushout_symmetry α.τ₂ β.τ₂)
      (have := E.hasPushouts_inflations.hasPushout β.τ₃ h₃; hasPushout_symmetry α.τ₃ β.τ₃)
    exact (shortComplexConflationClass_isInflation_iff _).2
      ⟨E.isStableUnderCobaseChange_inflations.of_isPushout (sq.map ShortComplex.π₁) h₁,
        E.isStableUnderCobaseChange_inflations.of_isPushout (sq.map ShortComplex.π₂) h₂,
        E.isStableUnderCobaseChange_inflations.of_isPushout (sq.map ShortComplex.π₃) h₃⟩⟩
  -- Step: pullbacks along deflations and base change stability assemble componentwise.
  hasPullbacks_deflations := ⟨fun β hα ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := (shortComplexConflationClass_isDeflation_iff _).1 hα
    obtain ⟨_, _, _⟩ := hasPullback_shortComplex_of_π
      (E.hasPullbacks_deflations.hasPullback β.τ₁ h₁)
      (E.hasPullbacks_deflations.hasPullback β.τ₂ h₂)
      (E.hasPullbacks_deflations.hasPullback β.τ₃ h₃)
    infer_instance⟩
  isStableUnderBaseChange_deflations := ⟨fun {_ _ _ _ α β _ _} sq hβ ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := (shortComplexConflationClass_isDeflation_iff β).1 hβ
    obtain ⟨_, _, _⟩ := hasPullback_shortComplex_of_π
      (E.hasPullbacks_deflations.hasPullback α.τ₁ h₁)
      (E.hasPullbacks_deflations.hasPullback α.τ₂ h₂)
      (E.hasPullbacks_deflations.hasPullback α.τ₃ h₃)
    exact (shortComplexConflationClass_isDeflation_iff _).2
      ⟨E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ShortComplex.π₁) h₁,
        E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ShortComplex.π₂) h₂,
        E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ShortComplex.π₃) h₃⟩⟩

/-- A short complex of short complexes is a conflation for `shortComplex E` iff all three column
projections `π₁, π₂, π₃` are `E`-conflations. -/
@[grind =] theorem shortComplex_conflation_iff (E : ExactStructure C)
    (G : ShortComplex (ShortComplex C)) : (shortComplex E).Conflation G ↔
      E.Conflation (G.map ShortComplex.π₁) ∧ E.Conflation (G.map ShortComplex.π₂) ∧
        E.Conflation (G.map ShortComplex.π₃) := Iff.rfl

/-- A morphism of short complexes is an inflation for `shortComplex E` iff its three components are
`E`-inflations. -/
@[grind =] theorem shortComplex_isInflation_iff (E : ExactStructure C) {R S : ShortComplex C}
    (α : R ⟶ S) :
    (shortComplex E).IsInflation α ↔
      E.IsInflation α.τ₁ ∧ E.IsInflation α.τ₂ ∧ E.IsInflation α.τ₃ :=
  shortComplexConflationClass_isInflation_iff α

/-- A morphism of short complexes is a deflation for `shortComplex E` iff its three components are
`E`-deflations. -/
@[grind =] theorem shortComplex_isDeflation_iff (E : ExactStructure C) {S T : ShortComplex C}
    (β : S ⟶ T) :
    (shortComplex E).IsDeflation β ↔
      E.IsDeflation β.τ₁ ∧ E.IsDeflation β.τ₂ ∧ E.IsDeflation β.τ₃ :=
  shortComplexConflationClass_isDeflation_iff β

/-- The first coordinate projection `ShortComplex.π₁ : ShortComplex C ⥤ C` is conflation-exact. -/
theorem isConflationExact_shortComplex_π₁ (E : ExactStructure C) :
    (shortComplex E).IsConflationExact E ShortComplex.π₁ := ⟨fun hG ↦ hG.1⟩

/-- The middle coordinate projection `ShortComplex.π₂ : ShortComplex C ⥤ C` is conflation-exact. -/
theorem isConflationExact_shortComplex_π₂ (E : ExactStructure C) :
    (shortComplex E).IsConflationExact E ShortComplex.π₂ := ⟨fun hG ↦ hG.2.1⟩

/-- The third coordinate projection `ShortComplex.π₃ : ShortComplex C ⥤ C` is conflation-exact. -/
theorem isConflationExact_shortComplex_π₃ (E : ExactStructure C) :
    (shortComplex E).IsConflationExact E ShortComplex.π₃ := ⟨fun hG ↦ hG.2.2⟩

/-- `F.mapShortComplex` is conflation-exact whenever `F : (C, E) ⥤ (D, E')` is conflation-exact. -/
theorem IsConflationExact.mapShortComplex {D : Type u''} [Category.{v''} D] [Preadditive D]
    [HasZeroObject D] [HasBinaryBiproducts D] {E : ExactStructure C} {E' : ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    (shortComplex E).IsConflationExact (shortComplex E') F.mapShortComplex :=
  ⟨fun hG ↦ ⟨hF.map_conflation hG.1, hF.map_conflation hG.2.1, hF.map_conflation hG.2.2⟩⟩

end ShortComplexExact

/-! ### 3. The `3 × 3` (Nine) Lemma in Arbitrary Quillen Exact Categories -/

section NineLemma
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Bottom-row `3 × 3` (nine) lemma in an arbitrary Quillen exact category.** -/
theorem nine_lemma_row₃ (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃))
    (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂) : E.Conflation G.X₃ :=
  PaperLib.CategoryTheory.Exact.ExactStructure.conflation_row₃_of_nine E
    (α := G.f) (β := G.g) hC₁ hC₂ hC₃ hR₁ hR₂

/-- Packaged `shortComplex E` form of the bottom-row nine lemma. -/
theorem conflation_X₃_of_shortComplex_conflation (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hG : (shortComplex E).Conflation G)
    (h₁ : E.Conflation G.X₁) (h₂ : E.Conflation G.X₂) : E.Conflation G.X₃ :=
  nine_lemma_row₃ E hG.1 hG.2.1 hG.2.2 h₁ h₂

/-- **Top-row `3 × 3` (nine) lemma in an arbitrary Quillen exact category.** -/
theorem nine_lemma_row₁ (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃)) (hR₂ : E.Conflation G.X₂)
    (hR₃ : E.Conflation G.X₃) : E.Conflation G.X₁ :=
  PaperLib.CategoryTheory.Exact.ExactStructure.conflation_row₁_of_nine E
    (α := G.f) (β := G.g) hC₁ hC₂ hC₃ hR₂ hR₃

/-- Packaged `shortComplex E` form of the top-row nine lemma. -/
theorem conflation_X₁_of_shortComplex_conflation (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hG : (shortComplex E).Conflation G)
    (h₂ : E.Conflation G.X₂) (h₃ : E.Conflation G.X₃) : E.Conflation G.X₁ :=
  nine_lemma_row₁ E hG.1 hG.2.1 hG.2.2 h₂ h₃

/-- **Middle-row `3 × 3` (nine) lemma in an arbitrary Quillen exact category.** -/
theorem nine_lemma_row₂ (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂))
    (hC₃ : E.Conflation (G.map ShortComplex.π₃))
    (hR₁ : E.Conflation G.X₁) (hR₃ : E.Conflation G.X₃) : E.Conflation G.X₂ :=
  PaperLib.CategoryTheory.Exact.ExactStructure.conflation_row₂_of_nine E
    (α := G.f) (β := G.g) hC₁ hC₂ hC₃ hR₁ hR₃

/-- Packaged `shortComplex E` form of the middle-row nine lemma. -/
theorem conflation_X₂_of_shortComplex_conflation (E : ExactStructure C)
    {G : ShortComplex (ShortComplex C)} (hG : (shortComplex E).Conflation G)
    (hR₁ : E.Conflation G.X₁) (hR₃ : E.Conflation G.X₃) : E.Conflation G.X₂ :=
  nine_lemma_row₂ E hG.1 hG.2.1 hG.2.2 hR₁ hR₃

/-- **Right-column `3 × 3` (nine) lemma** via `ShortComplex.transpose`. -/
theorem nine_lemma_col₃ (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂) (hR₃ : E.Conflation G.X₃)
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₂ : E.Conflation (G.map ShortComplex.π₂)) :
    E.Conflation (G.map ShortComplex.π₃) :=
  nine_lemma_row₃ E (G := ShortComplex.transpose.obj G) hR₁ hR₂ hR₃ hC₁ hC₂

/-- **Left-column `3 × 3` (nine) lemma** via `ShortComplex.transpose`. -/
theorem nine_lemma_col₁ (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂) (hR₃ : E.Conflation G.X₃)
    (hC₂ : E.Conflation (G.map ShortComplex.π₂)) (hC₃ : E.Conflation (G.map ShortComplex.π₃)) :
    E.Conflation (G.map ShortComplex.π₁) :=
  nine_lemma_row₁ E (G := ShortComplex.transpose.obj G) hR₁ hR₂ hR₃ hC₂ hC₃

/-- **Middle-column `3 × 3` (nine) lemma** via `ShortComplex.transpose`. -/
theorem nine_lemma_col₂ (E : ExactStructure C) {G : ShortComplex (ShortComplex C)}
    (hR₁ : E.Conflation G.X₁) (hR₂ : E.Conflation G.X₂) (hR₃ : E.Conflation G.X₃)
    (hC₁ : E.Conflation (G.map ShortComplex.π₁)) (hC₃ : E.Conflation (G.map ShortComplex.π₃)) :
    E.Conflation (G.map ShortComplex.π₂) :=
  nine_lemma_row₂ E (G := ShortComplex.transpose.obj G) hR₁ hR₂ hR₃ hC₁ hC₃

/-- `ShortComplex.transpose.obj G` is a `shortComplex E`-conflation iff all rows lie in `E`. -/
theorem shortComplex_conflation_transpose_iff (E : ExactStructure C)
    (G : ShortComplex (ShortComplex C)) :
    (shortComplex E).Conflation (ShortComplex.transpose.obj G) ↔
      E.Conflation G.X₁ ∧ E.Conflation G.X₂ ∧ E.Conflation G.X₃ := Iff.rfl

end NineLemma

/-! ### 4. Quillen's Exact Structure on `ConflationCategory E` -/

section ConflationCategory
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- `fun S ↦ E.Conflation S` on `ShortComplex C` is extension-closed in `shortComplex E`. -/
theorem isExtensionClosed_conflation :
    (shortComplex E).IsExtensionClosed (fun S ↦ E.Conflation S) :=
  ⟨fun hG h₁ h₃ ↦ conflation_X₂_of_shortComplex_conflation E hG h₁ h₃⟩

/-- `E`-conflations in `(ShortComplex C, shortComplex E)` are closed under kernels of deflations. -/
theorem isClosedUnderKernelsOfDeflations_conflation {R₂ R₃ : ShortComplex C} {β : R₂ ⟶ R₃}
    (hβ : (shortComplex E).IsDeflation β) (hR₂ : E.Conflation R₂) (hR₃ : E.Conflation R₃)
    {R₁ : ShortComplex C} {α : R₁ ⟶ R₂} {hz : α ≫ β = 0} (hk : IsLimit (KernelFork.ofι α hz)) :
    E.Conflation R₁ := conflation_X₁_of_shortComplex_conflation E (G := ShortComplex.mk α β hz)
  ((shortComplex E).conflation_of_isLimit_of_isDeflation hk hβ) hR₂ hR₃

/-- `E`-conflations in `(ShortComplex C, shortComplex E)` are closed under cokernels of
inflations. -/
theorem isClosedUnderCokernelsOfInflations_conflation {R₁ R₂ : ShortComplex C} {α : R₁ ⟶ R₂}
    (hα : (shortComplex E).IsInflation α) (hR₁ : E.Conflation R₁) (hR₂ : E.Conflation R₂)
    {R₃ : ShortComplex C} {β : R₂ ⟶ R₃} {hz : α ≫ β = 0}
    (hc : IsColimit (CokernelCofork.ofπ β hz)) :
    E.Conflation R₃ := conflation_X₃_of_shortComplex_conflation E (G := ShortComplex.mk α β hz)
  ((shortComplex E).conflation_of_isColimit_of_isInflation hc hα) hR₁ hR₂

/-- The zero three-term complex `0 : ShortComplex C` is an `E`-conflation. -/
scoped instance instContainsZeroConflation :
    ObjectProperty.ContainsZero (fun S : ShortComplex C ↦ E.Conflation S) :=
  ⟨0, isZero_zero _, E.conflation_of_splitting (ShortComplex.Splitting.ofIsZero (S := 0)
    (ShortComplex.π₁.map_isZero (isZero_zero _)) (ShortComplex.π₂.map_isZero (isZero_zero _))
    (ShortComplex.π₃.map_isZero (isZero_zero _)))⟩

/-- `E`-conflations inside `ShortComplex C` are closed under binary products. -/
scoped instance instIsClosedUnderBinaryProductsConflation :
    ObjectProperty.IsClosedUnderBinaryProducts (fun S : ShortComplex C ↦ E.Conflation S) :=
  (isExtensionClosed_conflation E).isClosedUnderBinaryProducts

/-- **Quillen's canonical exact structure on `E.ConflationCategory`**. -/
@[expose] noncomputable def conflationCategory : ExactStructure E.ConflationCategory :=
  (shortComplex E).fullSubcategory (fun S ↦ E.Conflation S) (isExtensionClosed_conflation E)

/-- Explicit definition of `CategoryTheory.Exact.conflationCategory`. -/
theorem conflationCategory_def : conflationCategory E =
    (shortComplex E).fullSubcategory (fun S ↦ E.Conflation S) (isExtensionClosed_conflation E) :=
  rfl

/-- A short complex in `E.ConflationCategory` is a conflation iff its image in `ShortComplex C` is
a conflation for `shortComplex E`. -/
@[simp] theorem conflationCategory_conflation_iff (G : ShortComplex E.ConflationCategory) :
    (conflationCategory E).Conflation G ↔
      (shortComplex E).Conflation (G.map (ConflationClass.ConflationCategory.ι _)) :=
  (shortComplex E).fullSubcategory_conflation_iff (isExtensionClosed_conflation E) G

/-- `ConflationCategory.ι : E.ConflationCategory ⥤ ShortComplex C` is conflation-exact. -/
theorem isConflationExact_conflationCategory_ι : (conflationCategory E).IsConflationExact
    (shortComplex E) (ConflationClass.ConflationCategory.ι E.toConflationClass) :=
  (shortComplex E).isConflationExact_ι (isExtensionClosed_conflation E)

/-- `ConflationCategory.ι : E.ConflationCategory ⥤ ShortComplex C` reflects conflations. -/
theorem reflectsConflations_conflationCategory_ι : (conflationCategory E).ReflectsConflations
    (shortComplex E) (ConflationClass.ConflationCategory.ι E.toConflationClass) :=
  (shortComplex E).reflectsConflations_ι (isExtensionClosed_conflation E)

/-- The left-term projection `π₁ : E.ConflationCategory ⥤ C` is conflation-exact. -/
theorem isConflationExact_conflationCategory_π₁ : (conflationCategory E).IsConflationExact E
    (ConflationClass.ConflationCategory.π₁ E.toConflationClass) :=
  (isConflationExact_conflationCategory_ι E).comp (isConflationExact_shortComplex_π₁ E)

/-- The middle-term projection `π₂ : E.ConflationCategory ⥤ C` is conflation-exact. -/
theorem isConflationExact_conflationCategory_π₂ : (conflationCategory E).IsConflationExact E
    (ConflationClass.ConflationCategory.π₂ E.toConflationClass) :=
  (isConflationExact_conflationCategory_ι E).comp (isConflationExact_shortComplex_π₂ E)

/-- The right-term projection `π₃ : E.ConflationCategory ⥤ C` is conflation-exact. -/
theorem isConflationExact_conflationCategory_π₃ : (conflationCategory E).IsConflationExact E
    (ConflationClass.ConflationCategory.π₃ E.toConflationClass) :=
  (isConflationExact_conflationCategory_ι E).comp (isConflationExact_shortComplex_π₃ E)

end ConflationCategory

section ConflationCategoryMap
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Any conflation-exact functor `F : (C, E) ⥤ (D, E')` induces a conflation-exact functor
`ConflationCategory.map hF : E.ConflationCategory ⥤ E'.ConflationCategory`. -/
theorem IsConflationExact.conflationCategoryMap
    {D : Type u''} [Category.{v''} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) :
    (conflationCategory E).IsConflationExact (conflationCategory E')
      (ExactStructure.ConflationCategory.map hF) :=
  ⟨fun {S} hS ↦ by
    rw [conflationCategory_conflation_iff] at hS ⊢
    exact (shortComplex E').conflation_of_iso
      (by simpa only [ShortComplex.map_comp] using
        (S.mapNatIso (ExactStructure.ConflationCategory.mapCompιIso hF)).symm)
      ((IsConflationExact.mapShortComplex hF).map_conflation hS)⟩

end ConflationCategoryMap

/-! ### 5. Non-Split Realization & Sharpness of the Middle-Row Complex Condition -/

section SharpnessAndWitnesses

private abbrev ModZ : Type 1 := ModuleCat.{0} ℤ

private noncomputable abbrev EabZ : ExactStructure ModZ := ExactStructure.abelian ModZ

private noncomputable abbrev EsplZ : ExactStructure ModZ := ExactStructure.split ModZ

private def intMulHom (k : ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ k)

private def intQuotHom (n : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod n) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod n)).toIntLinearMap

private lemma intMulHom_comp_intQuotHom (n : ℕ) : intMulHom n ≫ intQuotHom n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    change (Int.castRingHom (ZMod n)) ((n : ℤ) * x) = 0; simp)

private lemma conflation_intMul_intQuot (n : ℕ) (hn : n ≠ 0) : EabZ.Conflation
    (ShortComplex.mk (intMulHom n) (intQuotHom n) (intMulHom_comp_intQuotHom n)) := by
  rw [ExactStructure.abelian_conflation]
  refine ModuleCat.shortComplex_shortExact _ (fun y ↦ ?_)
    (fun _ _ hab ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) hab) ZMod.intCast_surjective
  change (y : ZMod n) = 0 ↔ ∃ x : ℤ, (n : ℤ) * x = y; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

private lemma not_split_intMul_intQuot (n : ℕ) (hn : 1 < n) :
    ¬ EsplZ.Conflation
      (ShortComplex.mk (intMulHom n) (intQuotHom n) (intMulHom_comp_intQuotHom n)) := by
  rw [ExactStructure.split_conflation]; rintro ⟨s⟩
  let σ : ZMod n →+ ℤ := s.s.hom.toAddMonoidHom
  have h1 : σ (n • (1 : ZMod n)) = n • σ 1 := map_nsmul σ n 1
  have hn0 : (n : ℕ) • (1 : ZMod n) = 0 := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rw [hn0, map_zero, nsmul_eq_mul] at h1
  have hσ1 : σ 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left (by omega)
  have hsg : (σ 1 : ZMod n) = (1 : ZMod n) :=
    congrArg (fun φ : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ (ZMod n) ↦ φ.hom 1) s.s_g
  rw [hσ1, Int.cast_zero] at hsg; have : Fact (1 < n) := ⟨hn⟩; exact zero_ne_one hsg

private def zModMulHom (m k : ℕ) : ModuleCat.of ℤ (ZMod m) ⟶ ModuleCat.of ℤ (ZMod (m * k)) :=
  ModuleCat.ofHom (ZMod.mulCastHom k rfl).toIntLinearMap

private def zModProjHom (m k : ℕ) : ModuleCat.of ℤ (ZMod (m * k)) ⟶ ModuleCat.of ℤ (ZMod k) :=
  ModuleCat.ofHom (ZMod.castHom (dvd_mul_left k m) (ZMod k)).toIntLinearMap

private lemma zModMulHom_comp_zModProjHom (m k : ℕ) : zModMulHom m k ≫ zModProjHom m k = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ ZMod.castHom_mulCastHom k rfl x)

/-- The `3 × 3` subgroup-chain grid in `ModuleCat.{0} ℤ` attached to `((m * k)ℤ ⊆ mℤ ⊆ ℤ)`. -/
noncomputable def intSubgroupNineLemmaGrid (m k : ℕ) :
    ShortComplex (ShortComplex (ModuleCat.{0} ℤ)) :=
  -- Step: define the three row complexes `R₁`, `R₂`, `R₃`.
  let R₁ := ShortComplex.mk (𝟙 (ModuleCat.of ℤ ℤ)) (0 : ModuleCat.of ℤ ℤ ⟶ (0 : ModZ)) (by simp)
  let R₂ := ShortComplex.mk (intMulHom k) (intQuotHom k) (intMulHom_comp_intQuotHom k)
  let R₃ := ShortComplex.mk (zModMulHom m k) (zModProjHom m k) (zModMulHom_comp_zModProjHom m k)
  -- Step: assemble the two vertical short-complex morphisms and check commutativity.
  ShortComplex.mk
    (ShortComplex.homMk (S₁ := R₁) (S₂ := R₂) (intMulHom m) (intMulHom ↑(m * k)) 0
      (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change (k : ℤ) * ((m : ℤ) * x) = ((m * k : ℕ) : ℤ) * x; push_cast; ring)
      (by change intMulHom ↑(m * k) ≫ intQuotHom k = 0 ≫ (0 : (0 : ModZ) ⟶ _); rw [zero_comp]
          exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            change (Int.castRingHom (ZMod k)) (((m * k : ℕ) : ℤ) * x) = 0; simp))
    (ShortComplex.homMk (S₁ := R₂) (S₂ := R₃) (intQuotHom m) (intQuotHom (m * k)) (𝟙 _)
      (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change ZMod.mulCastHom k rfl (x : ZMod m) = (Int.castRingHom _) ((k : ℤ) * x)
        rw [ZMod.mulCastHom_intCast]; simp [mul_comm])
      (by change intQuotHom (m * k) ≫ zModProjHom m k = intQuotHom k ≫ 𝟙 _; rw [Category.comp_id]
          exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            change ZMod.castHom (dvd_mul_left k m) _ (x : ZMod (m * k)) = (x : ZMod k); simp))
    (ShortComplex.hom_ext _ _ (intMulHom_comp_intQuotHom m)
      (intMulHom_comp_intQuotHom _) (by simp))

/-- Explicit characterization of the bottom-row objects of `intSubgroupNineLemmaGrid m k`. -/
theorem intSubgroupNineLemmaGrid_X₃_objs (m k : ℕ) :
    (intSubgroupNineLemmaGrid m k).X₃.X₁ = ModuleCat.of ℤ (ZMod m) ∧
    (intSubgroupNineLemmaGrid m k).X₃.X₂ = ModuleCat.of ℤ (ZMod (m * k)) ∧
    (intSubgroupNineLemmaGrid m k).X₃.X₃ = ModuleCat.of ℤ (ZMod k) := ⟨rfl, rfl, rfl⟩

/-- The first bottom-row morphism of `intSubgroupNineLemmaGrid m k` acts on `ℤ/mℤ → ℤ/(mk)ℤ` as
multiplication by `k`. -/
theorem intSubgroupNineLemmaGrid_X₃_f_apply (m k : ℕ) (x : ℤ) :
    (eqToHom (intSubgroupNineLemmaGrid_X₃_objs m k).1.symm ≫
        (intSubgroupNineLemmaGrid m k).X₃.f ≫
          eqToHom (intSubgroupNineLemmaGrid_X₃_objs m k).2.1).hom (x : ZMod m) =
      ((k : ℤ) * x : ZMod (m * k)) := by
  change ZMod.mulCastHom k rfl (x : ZMod m) = ((k : ℤ) * x : ZMod (m * k))
  rw [ZMod.mulCastHom_intCast]; simp [mul_comm]

/-- The second bottom-row morphism of `intSubgroupNineLemmaGrid m k` acts on `ℤ/(mk)ℤ → ℤ/kℤ` as
the canonical quotient projection. -/
theorem intSubgroupNineLemmaGrid_X₃_g_apply (m k : ℕ) (x : ℤ) :
    (eqToHom (intSubgroupNineLemmaGrid_X₃_objs m k).2.1.symm ≫
        (intSubgroupNineLemmaGrid m k).X₃.g ≫
          eqToHom (intSubgroupNineLemmaGrid_X₃_objs m k).2.2).hom (x : ZMod (m * k)) =
      (x : ZMod k) := by
  change ZMod.castHom (dvd_mul_left k m) (ZMod k) (x : ZMod (m * k)) = (x : ZMod k)
  simp

/-- For nonzero `m, k`, `intSubgroupNineLemmaGrid m k` has abelian conflations in all columns and
rows, realizing the third-isomorphism conflation `ℤ/mℤ -k→ ℤ/(mk)ℤ ↠ ℤ/kℤ` via `nine_lemma_row₃`. -/
theorem intSubgroupNineLemmaGrid_conflations {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    let G := intSubgroupNineLemmaGrid m k; let Eab := ExactStructure.abelian (ModuleCat.{0} ℤ)
    Nontrivial (ModuleCat.{0} ℤ) ∧ (shortComplex Eab).Conflation G ∧ Eab.Conflation G.X₁ ∧
      Eab.Conflation G.X₂ ∧ Eab.Conflation G.X₃ := by
  have hn : Nontrivial ModZ := ⟨0, ModuleCat.of ℤ ℤ, fun h ↦ by
    have hid : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ _) = 0 :=
      (h ▸ isZero_zero ModZ).eq_of_src _ _
    exact one_ne_zero (congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ _ ↦ φ.hom (1 : ℤ)) hid)⟩
  have hc : (shortComplex EabZ).Conflation (intSubgroupNineLemmaGrid m k) :=
    ⟨conflation_intMul_intQuot m hm, conflation_intMul_intQuot (m * k) (Nat.mul_ne_zero hm hk),
      EabZ.conflation_zero_id (ModuleCat.of ℤ (ZMod k))⟩
  have h₁ := EabZ.conflation_id_zero (ModuleCat.of ℤ ℤ)
  have h₂ := conflation_intMul_intQuot k hk
  exact ⟨hn, hc, h₁, h₂, conflation_X₃_of_shortComplex_conflation EabZ hc h₁ h₂⟩

/-- **General non-split realization**: for all `m, k ≥ 2`, `intSubgroupNineLemmaGrid m k` is a
grid of abelian conflations in which `C₁`, `C₂`, `R₂`, and the whole grid fail to split in
`ExactStructure.split (ModuleCat.{0} ℤ)`. -/
theorem intSubgroupNineLemmaGrid_nonSplit {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    let G := intSubgroupNineLemmaGrid m k; let Eab := ExactStructure.abelian (ModuleCat.{0} ℤ)
    let Espl := ExactStructure.split (ModuleCat.{0} ℤ)
    Nontrivial (ModuleCat.{0} ℤ) ∧ (shortComplex Eab).Conflation G ∧ Eab.Conflation G.X₁ ∧
      Eab.Conflation G.X₂ ∧ Eab.Conflation G.X₃ ∧ ¬ Espl.Conflation (G.map ShortComplex.π₁) ∧
      ¬ Espl.Conflation (G.map ShortComplex.π₂) ∧ ¬ Espl.Conflation G.X₂ ∧
      ¬ (shortComplex Espl).Conflation G := by
  obtain ⟨hn, hc, h₁, h₂, h₃⟩ :=
    intSubgroupNineLemmaGrid_conflations (m := m) (k := k) (by omega) (by omega)
  have hnC₁ : ¬ EsplZ.Conflation ((intSubgroupNineLemmaGrid m k).map ShortComplex.π₁) :=
    not_split_intMul_intQuot m (by omega)
  have hnC₂ : ¬ EsplZ.Conflation ((intSubgroupNineLemmaGrid m k).map ShortComplex.π₂) :=
    not_split_intMul_intQuot (m * k) (by nlinarith)
  exact ⟨hn, hc, h₁, h₂, h₃, hnC₁, hnC₂, not_split_intMul_intQuot k (by omega), fun h ↦ hnC₁ h.1⟩

/-- **Non-split `6ℤ ⊆ 2ℤ ⊆ ℤ` realization** (`0 → ℤ/2ℤ -3→ ℤ/6ℤ → ℤ/3ℤ → 0`). -/
theorem intSubgroupNineLemmaGrid_two_three_nonSplit :
    let G := intSubgroupNineLemmaGrid 2 3; let Eab := ExactStructure.abelian (ModuleCat.{0} ℤ)
    let Espl := ExactStructure.split (ModuleCat.{0} ℤ)
    Nontrivial (ModuleCat.{0} ℤ) ∧ (shortComplex Eab).Conflation G ∧ Eab.Conflation G.X₁ ∧
      Eab.Conflation G.X₂ ∧ Eab.Conflation G.X₃ ∧ ¬ Espl.Conflation (G.map ShortComplex.π₁) ∧
      ¬ Espl.Conflation G.X₂ ∧ ¬ (shortComplex Espl).Conflation G := by
  obtain ⟨hn, hc, h₁, h₂, h₃, hnC₁, _, hnR₂, hnG⟩ :=
    intSubgroupNineLemmaGrid_nonSplit (m := 2) (k := 3) (by decide) (by decide)
  exact ⟨hn, hc, h₁, h₂, h₃, hnC₁, hnR₂, hnG⟩

/-- **Non-split bottom-row `4ℤ ⊆ 2ℤ ⊆ ℤ` realization** (`0 → ℤ/2ℤ -2→ ℤ/4ℤ → ℤ/2ℤ → 0`). -/
theorem intSubgroupNineLemmaGrid_two_two_nonSplit_X₃ :
    let G := intSubgroupNineLemmaGrid 2 2; let Eab := ExactStructure.abelian (ModuleCat.{0} ℤ)
    Nontrivial (ModuleCat.{0} ℤ) ∧ (shortComplex Eab).Conflation G ∧ Eab.Conflation G.X₁ ∧
      Eab.Conflation G.X₂ ∧ Eab.Conflation G.X₃ ∧
      ¬ (ExactStructure.split (ModuleCat.{0} ℤ)).Conflation G.X₃ := by
  obtain ⟨hn, hc, h₁, h₂, h₃⟩ :=
    intSubgroupNineLemmaGrid_conflations (m := 2) (k := 2) (by decide) (by decide)
  refine ⟨hn, hc, h₁, h₂, h₃, ?_⟩; rw [ExactStructure.split_conflation]; rintro ⟨s⟩
  -- Step: extract an integer lift `a` of `σ 1` and derive contradictory parity modulo `2` and `4`.
  let σ : ZMod 2 →+ ZMod 4 := s.s.hom.toAddMonoidHom
  have hgx : ZMod.castHom (dvd_mul_left 2 2) (ZMod 2) (σ 1) = ((1 : ℤ) : ZMod 2) :=
    congrArg (fun φ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) ↦ φ.hom 1) s.s_g
  have h2x : (2 : ZMod 4) * σ 1 = 0 := by
    have h2 : σ (2 • (1 : ZMod 2)) = 2 • σ 1 := map_nsmul σ 2 1
    have h20 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    rw [h20, map_zero, nsmul_eq_mul, Nat.cast_ofNat] at h2; exact h2.symm
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (σ 1)
  rw [← ha, map_intCast] at hgx; rw [← ha] at h2x
  obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a 1 2).mp hgx
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp (by simpa using h2x)
  have : 1 - a = 2 * u := by simpa using hu
  have : 2 * a = 4 * v := by simpa using hv
  omega

/-- Existence of a commutative `3 × 3` diagram in `(C, E)` on a corner object `V` whose three
columns and outer two rows are `E`-conflations, with `f₂` an `E`-inflation and `g₂` an
`E`-deflation, yet `f₂ ≫ g₂ = 𝟙 V ≠ 0`. -/
@[expose] def HasSharpMiddleRowWitness {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C) (V : C) : Prop :=
  ∃ (Z M : C) (f₁ : Z ⟶ V) (g₁ : V ⟶ V) (hf₁g₁ : f₁ ≫ g₁ = 0)
    (f₃ : V ⟶ V) (g₃ : V ⟶ Z) (hf₃g₃ : f₃ ≫ g₃ = 0) (i₁ : Z ⟶ V) (p₁ : V ⟶ V) (hi₁ : i₁ ≫ p₁ = 0)
    (i₂ : V ⟶ M) (p₂ : M ⟶ V) (hi₂ : i₂ ≫ p₂ = 0) (i₃ : V ⟶ V) (p₃ : V ⟶ Z) (hi₃ : i₃ ≫ p₃ = 0)
    (f₂ : V ⟶ M) (g₂ : M ⟶ V),
    i₁ ≫ f₂ = f₁ ≫ i₂ ∧ g₁ ≫ i₃ = i₂ ≫ g₂ ∧ f₂ ≫ p₂ = p₁ ≫ f₃ ∧ g₂ ≫ p₃ = p₂ ≫ g₃ ∧
    E.Conflation (ShortComplex.mk i₁ p₁ hi₁) ∧ E.Conflation (ShortComplex.mk i₂ p₂ hi₂) ∧
    E.Conflation (ShortComplex.mk i₃ p₃ hi₃) ∧ E.Conflation (ShortComplex.mk f₁ g₁ hf₁g₁) ∧
    E.Conflation (ShortComplex.mk f₃ g₃ hf₃g₃) ∧ E.IsInflation f₂ ∧ E.IsDeflation g₂ ∧
    f₂ ≫ g₂ = 𝟙 V ∧ f₂ ≫ g₂ ≠ 0

/-- Explicit unfolding of `CategoryTheory.Exact.HasSharpMiddleRowWitness`. -/
theorem hasSharpMiddleRowWitness_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C) (V : C) :
    HasSharpMiddleRowWitness E V ↔
      ∃ (Z M : C) (f₁ : Z ⟶ V) (g₁ : V ⟶ V) (hf₁ : f₁ ≫ g₁ = 0) (f₃ : V ⟶ V) (g₃ : V ⟶ Z)
        (hf₃ : f₃ ≫ g₃ = 0) (i₁ : Z ⟶ V) (p₁ : V ⟶ V) (hi₁ : i₁ ≫ p₁ = 0) (i₂ : V ⟶ M)
        (p₂ : M ⟶ V) (hi₂ : i₂ ≫ p₂ = 0) (i₃ : V ⟶ V) (p₃ : V ⟶ Z) (hi₃ : i₃ ≫ p₃ = 0)
        (f₂ : V ⟶ M) (g₂ : M ⟶ V),
        i₁ ≫ f₂ = f₁ ≫ i₂ ∧ g₁ ≫ i₃ = i₂ ≫ g₂ ∧ f₂ ≫ p₂ = p₁ ≫ f₃ ∧ g₂ ≫ p₃ = p₂ ≫ g₃ ∧
        E.Conflation (ShortComplex.mk i₁ p₁ hi₁) ∧ E.Conflation (ShortComplex.mk i₂ p₂ hi₂) ∧
        E.Conflation (ShortComplex.mk i₃ p₃ hi₃) ∧ E.Conflation (ShortComplex.mk f₁ g₁ hf₁) ∧
        E.Conflation (ShortComplex.mk f₃ g₃ hf₃) ∧ E.IsInflation f₂ ∧ E.IsDeflation g₂ ∧
        f₂ ≫ g₂ = 𝟙 V ∧ f₂ ≫ g₂ ≠ 0 := Iff.rfl

/-- **General sharpness of `f₂ ≫ g₂ = 0`** in any exact category `(C, E)` with `¬ IsZero V`. -/
theorem middleRowComplexCondition_sharpness {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C) {V : C} (hV : ¬ IsZero V) :
    HasSharpMiddleRowWitness E V := by
  have hg₂ : E.IsDeflation (biprod.fst : V ⊞ V ⟶ V) :=
    E.isDeflation_of_split_isDeflation ((ExactStructure.split_isDeflation_iff _).mpr
      ⟨V, biprod.braiding V V, by apply biprod.hom_ext' <;> simp⟩)
  refine ⟨0, V ⊞ V, 0, 𝟙 V, by simp, 𝟙 V, 0, by simp, 0, 𝟙 V, by simp,
    biprod.inl, biprod.snd, by simp, 𝟙 V, 0, by simp, biprod.lift (𝟙 V) (𝟙 V), biprod.fst,
    by simp, by simp, by simp, by simp,
    E.conflation_zero_id V, E.conflation_biprodShortComplex V V, E.conflation_id_zero V,
    E.conflation_zero_id V, E.conflation_id_zero V,
    E.isInflation_of_split_isInflation (ExactStructure.split_isInflation_biprod_lift_id_left (𝟙 V)),
    hg₂, biprod.lift_fst (𝟙 V) (𝟙 V), ?_⟩
  rw [biprod.lift_fst]; exact fun hid ↦ hV ((IsZero.iff_id_eq_zero V).mpr hid)

/-- **Sharpness of `f₂ ≫ g₂ = 0` in `(FGModuleCat.{0} ℚ, ExactStructure.split _)`**. -/
theorem middleRowComplexCondition_sharpness_fgModuleCat_rat :
    Nontrivial (FGModuleCat.{0} ℚ) ∧
    HasSharpMiddleRowWitness (ExactStructure.split (FGModuleCat.{0} ℚ))
      (FGModuleCat.of ℚ ℚ) := by
  let V : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  have hV : ¬ IsZero V := fun hz ↦
    one_ne_zero (congrArg (fun φ : V ⟶ V ↦ φ.hom.hom (1 : ℚ)) (hz.eq_of_src (𝟙 V) 0))
  exact ⟨⟨0, V, fun h ↦ hV (h ▸ isZero_zero _)⟩,
    middleRowComplexCondition_sharpness (ExactStructure.split _) hV⟩

/-- **Sharpness of `f₂ ≫ g₂ = 0` in `(ModuleCat.{0} ℚ, ExactStructure.split _)`**. -/
theorem middleRowComplexCondition_sharpness_moduleCat_rat :
    Nontrivial (ModuleCat.{0} ℚ) ∧
    HasSharpMiddleRowWitness (ExactStructure.split (ModuleCat.{0} ℚ)) (ModuleCat.of ℚ ℚ) := by
  let V : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hV : ¬ IsZero V := fun hz ↦
    one_ne_zero (congrArg (fun φ : V ⟶ V ↦ φ.hom (1 : ℚ)) (hz.eq_of_src (𝟙 V) 0))
  exact ⟨⟨0, V, fun h ↦ hV (h ▸ isZero_zero _)⟩,
    middleRowComplexCondition_sharpness (ExactStructure.split _) hV⟩

end SharpnessAndWitnesses
end CategoryTheory.Exact
