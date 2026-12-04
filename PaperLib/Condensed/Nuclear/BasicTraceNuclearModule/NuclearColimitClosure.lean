/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Almost.Projective.Dualizable
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import TauCeti.Algebra.Category.ModuleCat.DualTensorIhom
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
import PaperLib.CategoryTheory.Presentable.DiagramCategories
import PaperLib.CategoryTheory.Accessible.CompactObjects.FilteredColimitPresentable

/-!
# Categorical Trace-Class Morphisms, Basic Nuclear Sequences, and Nuclear Closure

Develops categorical trace-class morphisms, categorical traces, basic nuclear sequences, and
`P`-nuclear objects in symmetric monoidal closed categories (`dualObj`, `dualMap`,
`dualTensorToIhom`, `IsTraceClassMorphism`, `traceOfWitness`, `traceClassInterleaver`,
`IsBasicNuclearSequence`, `IsBasicNuclearObject`, `IsNuclearObject`, `IsIndBasicNuclearObject`),
with dualizable trace comparison (`nuclearModule_dualizableEvaluation_trace`), closure
(`nuclearObjects_colimitFiniteLimit_closed`), and `ModuleCat` separation witnesses.

All results are proved under standard Lean axioms.

## References

* P. Scholze, *Lectures on Condensed Mathematics* (2019), Appendix to Lecture 7.
* P. Scholze, *Lectures on Analytic Geometry* (2026), arXiv:2605.03655, §10.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory

public section

namespace PaperLib.Condensed.NuclearSolidGabrielUlmer

universe u v w

section DualAndTraceClass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The internal dual object `X ⟶[C] 𝟙_ C` in a monoidal closed category. -/
abbrev dualObj (X : C) : C := (ihom X).obj (𝟙_ C)

theorem dualObj_def (X : C) : dualObj X = (ihom X).obj (𝟙_ C) := rfl

/-- The contravariant dual map `dualObj Y ⟶ dualObj X` induced by a morphism `f : X ⟶ Y`. -/
@[expose]
def dualMap {X Y : C} (f : X ⟶ Y) : dualObj Y ⟶ dualObj X := (MonoidalClosed.pre f).app (𝟙_ C)

theorem dualMap_def {X Y : C} (f : X ⟶ Y) : dualMap f = (MonoidalClosed.pre f).app (𝟙_ C) := rfl

@[simp] theorem dualMap_id (X : C) : dualMap (𝟙 X) = 𝟙 (dualObj X) := by
  simp [dualMap_def, MonoidalClosed.pre_id]

@[simp] theorem dualMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by simp [dualMap_def, MonoidalClosed.pre_map]

/-- The canonical evaluation-tensor morphism `dualObj X ⊗ Y ⟶ (ihom X).obj Y`. -/
@[expose]
def dualTensorToIhom (X Y : C) : dualObj X ⊗ Y ⟶ (ihom X).obj Y :=
  MonoidalClosed.curry
    ((α_ X (dualObj X) Y).inv ≫ (((ihom.ev X).app (𝟙_ C)) ▷ Y) ≫ (λ_ Y).hom)

theorem dualTensorToIhom_def (X Y : C) :
    dualTensorToIhom X Y =
      MonoidalClosed.curry
        ((α_ X (dualObj X) Y).inv ≫ (((ihom.ev X).app (𝟙_ C)) ▷ Y) ≫ (λ_ Y).hom) := rfl

private theorem dualTensorToIhom_eq_tauCeti (X Y : C) :
    dualTensorToIhom X Y = (TauCeti.dualTensorIhom X).app Y := by
  rw [dualTensorToIhom_def, TauCeti.dualTensorIhom_app]

@[simp] theorem uncurry_dualTensorToIhom (X Y : C) :
    MonoidalClosed.uncurry (dualTensorToIhom X Y) =
      (α_ X (dualObj X) Y).inv ≫ (((ihom.ev X).app (𝟙_ C)) ▷ Y) ≫ (λ_ Y).hom := by
  rw [dualTensorToIhom_def, MonoidalClosed.uncurry_curry]

@[simp] theorem whiskerLeft_dualTensorToIhom_comp_ev (X Y : C) :
    X ◁ dualTensorToIhom X Y ≫ (ihom.ev X).app Y =
      (α_ X (dualObj X) Y).inv ≫ (((ihom.ev X).app (𝟙_ C)) ▷ Y) ≫ (λ_ Y).hom := by
  rw [← MonoidalClosed.uncurry_eq, uncurry_dualTensorToIhom]

@[reassoc (attr := simp)]
theorem whiskerLeft_comp_dualTensorToIhom (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (dualObj X ◁ g) ≫ dualTensorToIhom X Y' = dualTensorToIhom X Y ≫ (ihom X).map g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    uncurry_dualTensorToIhom, uncurry_dualTensorToIhom]
  simp only [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]; rw [leftUnitor_naturality]

@[reassoc (attr := simp)]
theorem dualMap_whiskerRight_comp_dualTensorToIhom {X X' : C} (h : X' ⟶ X) (Y : C) :
    (dualMap h ▷ Y) ≫ dualTensorToIhom X' Y =
      dualTensorToIhom X Y ≫ (MonoidalClosed.pre h).app Y := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app,
    uncurry_dualTensorToIhom, uncurry_dualTensorToIhom, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, dualMap_def, MonoidalClosed.id_tensor_pre_app_comp_ev,
    comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]

@[simp] theorem dualTensorToIhom_unit_right (X : C) :
    dualTensorToIhom X (𝟙_ C) = (ρ_ (dualObj X)).hom := by
  rw [dualTensorToIhom_eq_tauCeti X (𝟙_ C)]; exact TauCeti.dualTensorIhom_app_unit (Y := X)

private theorem ihom_ev_unit_eq (Z : C) :
    (ihom.ev (𝟙_ C)).app Z =
      (λ_ ((ihom (𝟙_ C)).obj Z)).hom ≫ (MonoidalClosed.unitIsoSelf (X := Z)).hom := by
  have hunit : (MonoidalClosed.unitIsoSelf (X := Z)).hom =
      (λ_ ((ihom (𝟙_ C)).obj Z)).inv ≫ (ihom.ev (𝟙_ C)).app Z := by
    have hconj := conjugateEquiv_adjunction_id (ihom.adjunction (𝟙_ C))
      (MonoidalCategory.leftUnitorNatIso C).inv Z
    simp [MonoidalClosed.unitIsoSelf, MonoidalClosed.unitNatIso, hconj]
  rw [hunit, Iso.hom_inv_id_assoc]

theorem dualTensorToIhom_unit_left_comp_unitIsoSelf (Y : C) :
    dualTensorToIhom (𝟙_ C) Y ≫ (MonoidalClosed.unitIsoSelf (X := Y)).hom =
      ((MonoidalClosed.unitIsoSelf (X := 𝟙_ C)).hom ▷ Y) ≫ (λ_ Y).hom := by
  have hunitY : (MonoidalClosed.unitIsoSelf (X := Y)).hom =
      (λ_ ((ihom (𝟙_ C)).obj Y)).inv ≫ (ihom.ev (𝟙_ C)).app Y := by
    rw [ihom_ev_unit_eq Y, Iso.inv_hom_id_assoc]
  rw [hunitY, leftUnitor_inv_naturality_assoc, whiskerLeft_dualTensorToIhom_comp_ev,
    ihom_ev_unit_eq (𝟙_ C), comp_whiskerRight_assoc]
  rw [reassoc_of% (by monoidal : (λ_ (dualObj (𝟙_ C) ⊗ Y)).inv ≫
    (α_ (𝟙_ C) (dualObj (𝟙_ C)) Y).inv ≫ ((λ_ (dualObj (𝟙_ C))).hom ▷ Y) =
    𝟙 (dualObj (𝟙_ C) ⊗ Y))]

theorem isIso_dualTensorToIhom_unit_left (Y : C) : IsIso (dualTensorToIhom (𝟙_ C) Y) := by
  have h := congrArg (· ≫ (MonoidalClosed.unitIsoSelf (X := Y)).inv)
    (dualTensorToIhom_unit_left_comp_unitIsoSelf Y)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h; rw [h]; infer_instance

/-- A morphism `f : X ⟶ Y` is trace-class if `MonoidalClosed.curry' f` factors through
`dualTensorToIhom X Y : dualObj X ⊗ Y ⟶ (ihom X).obj Y`. -/
@[expose]
def IsTraceClassMorphism {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ η : 𝟙_ C ⟶ dualObj X ⊗ Y, η ≫ dualTensorToIhom X Y = MonoidalClosed.curry' f

theorem isTraceClassMorphism_def {X Y : C} (f : X ⟶ Y) :
    IsTraceClassMorphism f ↔
      ∃ η : 𝟙_ C ⟶ dualObj X ⊗ Y, η ≫ dualTensorToIhom X Y = MonoidalClosed.curry' f := Iff.rfl

private theorem uncurry_witness_eq {X Y : C} {f : X ⟶ Y} {η : 𝟙_ C ⟶ dualObj X ⊗ Y}
    (hη : η ≫ dualTensorToIhom X Y = MonoidalClosed.curry' f) :
    f = (ρ_ X).inv ≫ X ◁ η ≫ (α_ X (dualObj X) Y).inv ≫
      ((ihom.ev X).app (𝟙_ C) ▷ Y) ≫ (λ_ Y).hom := by
  have hu := congrArg MonoidalClosed.uncurry hη
  rw [MonoidalClosed.uncurry_natural_left, uncurry_dualTensorToIhom,
    MonoidalClosed.curry', MonoidalClosed.uncurry_curry] at hu
  rw [← Category.id_comp f, ← Iso.inv_hom_id (ρ_ X), Category.assoc, ← hu]

theorem isTraceClassMorphism_iff {X Y : C} (f : X ⟶ Y) :
    IsTraceClassMorphism f ↔
      ∃ η : 𝟙_ C ⟶ dualObj X ⊗ Y,
        f = (ρ_ X).inv ≫ X ◁ η ≫ (α_ X (dualObj X) Y).inv ≫
          ((ihom.ev X).app (𝟙_ C) ▷ Y) ≫ (λ_ Y).hom :=
  (isTraceClassMorphism_def f).trans
    ⟨fun ⟨η, hη⟩ ↦ ⟨η, uncurry_witness_eq hη⟩, fun ⟨η, hη⟩ ↦ ⟨η, by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, uncurry_dualTensorToIhom,
        MonoidalClosed.curry', MonoidalClosed.uncurry_curry, hη, Iso.hom_inv_id_assoc]⟩⟩

theorem IsTraceClassMorphism.of_classifier {X Y : C} {f : X ⟶ Y}
    (η : 𝟙_ C ⟶ dualObj X ⊗ Y) (hη : η ≫ dualTensorToIhom X Y = MonoidalClosed.curry' f) :
    IsTraceClassMorphism f := ⟨η, hη⟩

theorem IsTraceClassMorphism.of_isIso_dualTensorToIhom {X Y : C}
    (hIso : IsIso (dualTensorToIhom X Y)) (f : X ⟶ Y) : IsTraceClassMorphism f :=
  ⟨MonoidalClosed.curry' f ≫ inv (dualTensorToIhom X Y), by simp⟩

theorem IsTraceClassMorphism.comp_right {X Y Z : C} {f : X ⟶ Y}
    (hf : IsTraceClassMorphism f) (g : Y ⟶ Z) : IsTraceClassMorphism (f ≫ g) :=
  let ⟨η, hη⟩ := hf; ⟨η ≫ dualObj X ◁ g, by
    rw [Category.assoc, whiskerLeft_comp_dualTensorToIhom, reassoc_of% hη,
      MonoidalClosed.curry'_ihom_map]⟩

theorem IsTraceClassMorphism.comp_left {W X Y : C} (g : W ⟶ X) {f : X ⟶ Y}
    (hf : IsTraceClassMorphism f) : IsTraceClassMorphism (g ≫ f) := by
  rcases hf with ⟨η, hη⟩; refine ⟨η ≫ dualMap g ▷ Y, ?_⟩
  rw [Category.assoc, dualMap_whiskerRight_comp_dualTensorToIhom, reassoc_of% hη]
  simp only [MonoidalClosed.curry', MonoidalClosed.curry_pre_app]; rw [rightUnitor_naturality_assoc]

theorem IsTraceClassMorphism.id_of_exactPairing (D : C) {X : C} [ExactPairing D X] :
    IsTraceClassMorphism (𝟙 X) :=
  have : IsIso (dualTensorToIhom X X) := by
    rw [dualTensorToIhom_eq_tauCeti X X,
      TauCeti.dualTensorIhom_app_eq_ihomUnitIso_hom_whiskerRight_comp D X]
    infer_instance
  .of_isIso_dualTensorToIhom this (𝟙 X)

theorem IsTraceClassMorphism.of_exactPairing_left (D : C) {X Y : C} [ExactPairing D X]
    (f : X ⟶ Y) : IsTraceClassMorphism f := by
  simpa using (IsTraceClassMorphism.id_of_exactPairing D).comp_right f

theorem IsTraceClassMorphism.of_exactPairing_right (D : C) {X Y : C} [ExactPairing D Y]
    (f : X ⟶ Y) : IsTraceClassMorphism f := by
  simpa using (IsTraceClassMorphism.id_of_exactPairing D).comp_left f

theorem IsTraceClassMorphism.of_isDualizable_left {X Y : C} [HasLeftDual X] (f : X ⟶ Y) :
    IsTraceClassMorphism f := .of_exactPairing_left (ᘁX) f

theorem IsTraceClassMorphism.of_isDualizable_right {X Y : C} [HasLeftDual Y] (f : X ⟶ Y) :
    IsTraceClassMorphism f := .of_exactPairing_right (ᘁY) f

theorem IsTraceClassMorphism.of_unit_left {Y : C} (f : 𝟙_ C ⟶ Y) : IsTraceClassMorphism f :=
  .of_isIso_dualTensorToIhom (isIso_dualTensorToIhom_unit_left Y) f

theorem IsTraceClassMorphism.of_unit_right {X : C} (f : X ⟶ 𝟙_ C) : IsTraceClassMorphism f := by
  simpa using (IsTraceClassMorphism.of_unit_left (𝟙 (𝟙_ C))).comp_left f

section AdditiveTraceClass

variable [Preadditive C] [MonoidalPreadditive C]

private theorem curry'_zero (X Y : C) : MonoidalClosed.curry' (0 : X ⟶ Y) = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry, comp_zero,
    MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

private theorem curry'_add {X Y : C} (f g : X ⟶ Y) :
    MonoidalClosed.curry' (f + g) = MonoidalClosed.curry' f + MonoidalClosed.curry' g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry, Preadditive.comp_add,
    MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq, MonoidalClosed.curry',
    MonoidalClosed.uncurry_curry, MonoidalClosed.curry', MonoidalClosed.uncurry_curry]

private theorem curry'_neg {X Y : C} (f : X ⟶ Y) :
    MonoidalClosed.curry' (-f) = -MonoidalClosed.curry' f :=
  eq_neg_of_add_eq_zero_left <| by rw [← curry'_add, neg_add_cancel, curry'_zero]

theorem IsTraceClassMorphism.zero {X Y : C} : IsTraceClassMorphism (0 : X ⟶ Y) :=
  ⟨0, by rw [zero_comp, curry'_zero]⟩

theorem IsTraceClassMorphism.neg {X Y : C} {f : X ⟶ Y} (hf : IsTraceClassMorphism f) :
    IsTraceClassMorphism (-f) :=
  let ⟨η, hη⟩ := hf; ⟨-η, by rw [Preadditive.neg_comp, hη, curry'_neg]⟩

theorem IsTraceClassMorphism.add {X Y : C} {f g : X ⟶ Y}
    (hf : IsTraceClassMorphism f) (hg : IsTraceClassMorphism g) : IsTraceClassMorphism (f + g) :=
  let ⟨η₁, h₁⟩ := hf; let ⟨η₂, h₂⟩ := hg
  ⟨η₁ + η₂, by rw [Preadditive.add_comp, h₁, h₂, curry'_add]⟩

theorem IsTraceClassMorphism.sub {X Y : C} {f g : X ⟶ Y}
    (hf : IsTraceClassMorphism f) (hg : IsTraceClassMorphism g) : IsTraceClassMorphism (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

end AdditiveTraceClass

section BraidedTraceClass

variable [BraidedCategory C]

/-- The canonical tensor product map `dualObj X₁ ⊗ dualObj X₂ ⟶ dualObj (X₁ ⊗ X₂)` in a
braided monoidal closed category. -/
@[expose]
def dualTensorProduct (X₁ X₂ : C) : dualObj X₁ ⊗ dualObj X₂ ⟶ dualObj (X₁ ⊗ X₂) :=
  MonoidalClosed.curry
    (tensorμ X₁ X₂ (dualObj X₁) (dualObj X₂) ≫
      (((ihom.ev X₁).app (𝟙_ C)) ⊗ₘ ((ihom.ev X₂).app (𝟙_ C))) ≫ (λ_ (𝟙_ C)).hom)

theorem dualTensorProduct_def (X₁ X₂ : C) :
    dualTensorProduct X₁ X₂ =
      MonoidalClosed.curry
        (tensorμ X₁ X₂ (dualObj X₁) (dualObj X₂) ≫
          (((ihom.ev X₁).app (𝟙_ C)) ⊗ₘ ((ihom.ev X₂).app (𝟙_ C))) ≫ (λ_ (𝟙_ C)).hom) := rfl

@[reassoc]
private theorem whiskerLeft_dualTensorProduct_comp_ev (X₁ X₂ : C) :
    (X₁ ⊗ X₂) ◁ dualTensorProduct X₁ X₂ ≫ (ihom.ev (X₁ ⊗ X₂)).app (𝟙_ C) =
      tensorμ X₁ X₂ (dualObj X₁) (dualObj X₂) ≫
        (((ihom.ev X₁).app (𝟙_ C)) ⊗ₘ ((ihom.ev X₂).app (𝟙_ C))) ≫ (λ_ (𝟙_ C)).hom :=
  MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ _

private theorem dualTensorProduct_tensor_associativity (X₁ X₂ Y₁ Y₂ : C) :
    (X₁ ⊗ X₂) ◁ tensorδ (dualObj X₁) (dualObj X₂) Y₁ Y₂ ≫
        (α_ (X₁ ⊗ X₂) (dualObj X₁ ⊗ dualObj X₂) (Y₁ ⊗ Y₂)).inv ≫
        tensorμ X₁ X₂ (dualObj X₁) (dualObj X₂) ▷ (Y₁ ⊗ Y₂) =
      tensorμ X₁ X₂ (dualObj X₁ ⊗ Y₁) (dualObj X₂ ⊗ Y₂) ≫
        ((α_ X₁ (dualObj X₁) Y₁).inv ⊗ₘ (α_ X₂ (dualObj X₂) Y₂).inv) ≫
        tensorδ (X₁ ⊗ dualObj X₁) (X₂ ⊗ dualObj X₂) Y₁ Y₂ := by
  have h1 := congrArg (fun k ↦ (X₁ ⊗ X₂) ◁ tensorδ (dualObj X₁) (dualObj X₂) Y₁ Y₂ ≫
      (α_ (X₁ ⊗ X₂) (dualObj X₁ ⊗ dualObj X₂) (Y₁ ⊗ Y₂)).inv ≫ k ≫
      ((α_ X₁ (dualObj X₁) Y₁).inv ⊗ₘ (α_ X₂ (dualObj X₂) Y₂).inv) ≫
      tensorδ (X₁ ⊗ dualObj X₁) (X₂ ⊗ dualObj X₂) Y₁ Y₂)
    (tensor_associativity X₁ X₂ (dualObj X₁) (dualObj X₂) Y₁ Y₂)
  have hα : ((α_ X₁ (dualObj X₁) Y₁).hom ⊗ₘ (α_ X₂ (dualObj X₂) Y₂).hom) ≫
      ((α_ X₁ (dualObj X₁) Y₁).inv ⊗ₘ (α_ X₂ (dualObj X₂) Y₂).inv) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id]
  simpa only [Category.assoc, reassoc_of% hα, tensorμ_tensorδ, Category.comp_id,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    tensorδ_tensorμ, MonoidalCategory.whiskerLeft_id, Category.id_comp] using h1

private theorem dualTensorProduct_nat_ev (X₁ X₂ Y₁ Y₂ : C) :
    tensorδ (X₁ ⊗ dualObj X₁) (X₂ ⊗ dualObj X₂) Y₁ Y₂ ≫
        (((ihom.ev X₁).app (𝟙_ C) ⊗ₘ (ihom.ev X₂).app (𝟙_ C)) ▷ (Y₁ ⊗ Y₂)) =
      (((ihom.ev X₁).app (𝟙_ C) ▷ Y₁) ⊗ₘ ((ihom.ev X₂).app (𝟙_ C) ▷ Y₂)) ≫
        tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ := by
  let e₁ : X₁ ⊗ dualObj X₁ ⟶ 𝟙_ C := (ihom.ev X₁).app (𝟙_ C)
  let e₂ : X₂ ⊗ dualObj X₂ ⟶ 𝟙_ C := (ihom.ev X₂).app (𝟙_ C)
  have h1 := congrArg (fun k ↦ tensorδ (X₁ ⊗ dualObj X₁) (X₂ ⊗ dualObj X₂) Y₁ Y₂ ≫
    k ≫ tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂) (tensorμ_natural_left e₁ e₂ Y₁ Y₂).symm
  simpa only [Category.assoc, tensorμ_tensorδ, tensorδ_tensorμ_assoc, Category.comp_id] using
    h1.symm

theorem IsTraceClassMorphism.tensorHom {X₁ Y₁ X₂ Y₂ : C} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (hf₁ : IsTraceClassMorphism f₁) (hf₂ : IsTraceClassMorphism f₂) :
    IsTraceClassMorphism (f₁ ⊗ₘ f₂) := by
  rcases hf₁ with ⟨η₁, hη₁⟩; rcases hf₂ with ⟨η₂, hη₂⟩
  refine ⟨(λ_ (𝟙_ C)).inv ≫ (η₁ ⊗ₘ η₂) ≫
    tensorδ (dualObj X₁) (dualObj X₂) Y₁ Y₂ ≫ dualTensorProduct X₁ X₂ ▷ (Y₁ ⊗ Y₂), ?_⟩
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_dualTensorToIhom,
    MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_dualTensorProduct_comp_ev]
  have hLunit : tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ ≫ (λ_ (𝟙_ C)).hom ▷ (Y₁ ⊗ Y₂) ≫
      (λ_ (Y₁ ⊗ Y₂)).hom = (λ_ Y₁).hom ⊗ₘ (λ_ Y₂).hom := by
    have h2 := congrArg (fun k ↦ tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ ≫
      (λ_ (𝟙_ C)).hom ▷ (Y₁ ⊗ Y₂) ≫ k) (tensor_left_unitality Y₁ Y₂)
    simpa only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, tensorδ_tensorμ_assoc] using h2
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    reassoc_of% (dualTensorProduct_tensor_associativity X₁ X₂ Y₁ Y₂),
    reassoc_of% (dualTensorProduct_nat_ev X₁ X₂ Y₁ Y₂), hLunit,
    tensorμ_natural_right_assoc X₁ X₂ η₁ η₂, tensor_right_unitality_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom]
  have h1 : (ρ_ X₁).hom ≫ f₁ = X₁ ◁ η₁ ≫ (α_ X₁ (dualObj X₁) Y₁).inv ≫
      (ihom.ev X₁).app (𝟙_ C) ▷ Y₁ ≫ (λ_ Y₁).hom := by
    rw [uncurry_witness_eq hη₁, Iso.hom_inv_id_assoc]
  have h2 : (ρ_ X₂).hom ≫ f₂ = X₂ ◁ η₂ ≫ (α_ X₂ (dualObj X₂) Y₂).inv ≫
      (ihom.ev X₂).app (𝟙_ C) ▷ Y₂ ≫ (λ_ Y₂).hom := by
    rw [uncurry_witness_eq hη₂, Iso.hom_inv_id_assoc]
  rw [h1, h2]

/-- The categorical trace `𝟙_ C ⟶ 𝟙_ C` associated to a trace-class witness
`η : 𝟙_ C ⟶ dualObj X ⊗ X`. -/
@[expose]
def traceOfWitness {X : C} (η : 𝟙_ C ⟶ dualObj X ⊗ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η ≫ (β_ (dualObj X) X).hom ≫ (ihom.ev X).app (𝟙_ C)

theorem traceOfWitness_def {X : C} (η : 𝟙_ C ⟶ dualObj X ⊗ X) :
    traceOfWitness η = η ≫ (β_ (dualObj X) X).hom ≫ (ihom.ev X).app (𝟙_ C) := rfl

/-- Witness-level cyclicity of the categorical trace for arbitrary morphisms `g : Y ⟶ X` and
witnesses `η : 𝟙_ C ⟶ dualObj X ⊗ Y`. -/
theorem traceOfWitness_comp_comm {X Y : C} (η : 𝟙_ C ⟶ dualObj X ⊗ Y) (g : Y ⟶ X) :
    traceOfWitness (η ≫ dualObj X ◁ g) = traceOfWitness (η ≫ dualMap g ▷ Y) := by
  rw [traceOfWitness_def, traceOfWitness_def, Category.assoc, Category.assoc]
  congr 1; rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc]
  congr 1; rw [dualMap_def, MonoidalClosed.id_tensor_pre_app_comp_ev]

end BraidedTraceClass

section SymmetricTrace

variable [SymmetricCategory C]

/-- For a dualizable object (`ExactPairing D X`), the dual-tensor comparison `dualTensorToIhom X Y`
is an isomorphism for all `Y`, every endomorphism `f : X ⟶ X` is trace-class, and the witness
trace `traceOfWitness η` coincides with `CategoryTheory.exactPairingTrace p f`. -/
theorem nuclearModule_dualizableEvaluation_trace {D X : C} [p : ExactPairing D X] :
    (∀ Y : C, IsIso (dualTensorToIhom X Y)) ∧
      (∀ f : X ⟶ X, IsTraceClassMorphism f) ∧
      ∀ (f : X ⟶ X) (η : 𝟙_ C ⟶ dualObj X ⊗ X),
        η ≫ dualTensorToIhom X X = MonoidalClosed.curry' f →
          traceOfWitness η = CategoryTheory.exactPairingTrace p f := by
  have hIsoAll (Y : C) : IsIso (dualTensorToIhom X Y) := by
    rw [dualTensorToIhom_eq_tauCeti X Y,
      TauCeti.dualTensorIhom_app_eq_ihomUnitIso_hom_whiskerRight_comp D Y]; infer_instance
  refine ⟨hIsoAll, fun f ↦ .of_isIso_dualTensorToIhom (hIsoAll X) f, fun f η hη ↦ ?_⟩
  have hIsoXX : IsIso ((TauCeti.dualTensorIhom X).app X) := by
    rw [← dualTensorToIhom_eq_tauCeti X X]; exact hIsoAll X
  let pIhom : ExactPairing (dualObj X) X := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let ηId : 𝟙_ C ⟶ dualObj X ⊗ X := MonoidalClosed.id X ≫ inv ((TauCeti.dualTensorIhom X).app X)
  have hη_eq : η = ηId ≫ dualObj X ◁ f := by
    have _ := hIsoAll X
    rw [← cancel_mono (dualTensorToIhom X X), hη, Category.assoc, whiskerLeft_comp_dualTensorToIhom]
    dsimp [ηId]
    rw [dualTensorToIhom_eq_tauCeti X X, Category.assoc, IsIso.inv_hom_id_assoc,
      ← MonoidalClosed.curry'_id X, MonoidalClosed.curry'_ihom_map, Category.id_comp]
  rw [traceOfWitness_def, hη_eq, Category.assoc]
  rw [show ηId ≫ dualObj X ◁ f ≫ (β_ (dualObj X) X).hom ≫ (ihom.ev X).app (𝟙_ C) =
      CategoryTheory.exactPairingTrace pIhom f by
    rw [CategoryTheory.exactPairingTrace_def,
      TauCeti.exactPairingOfIsIsoDualTensorIhom_coevaluation,
      TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation]]
  exact CategoryTheory.exactPairingTrace_eq pIhom p f

theorem traceOfWitness_eq_exactPairingTrace {D X : C} [p : ExactPairing D X]
    {f : X ⟶ X} {η : 𝟙_ C ⟶ dualObj X ⊗ X}
    (hη : η ≫ dualTensorToIhom X X = MonoidalClosed.curry' f) :
    traceOfWitness η = CategoryTheory.exactPairingTrace p f :=
  (nuclearModule_dualizableEvaluation_trace (p := p)).2.2 f η hη

theorem traceOfWitness_comp_comm_of_exactPairing {D_X X D_Y Y : C}
    [pX : ExactPairing D_X X] [pY : ExactPairing D_Y Y] {f : X ⟶ Y} {g : Y ⟶ X}
    {η₁ : 𝟙_ C ⟶ dualObj X ⊗ X} {η₂ : 𝟙_ C ⟶ dualObj Y ⊗ Y}
    (hη₁ : η₁ ≫ dualTensorToIhom X X = MonoidalClosed.curry' (f ≫ g))
    (hη₂ : η₂ ≫ dualTensorToIhom Y Y = MonoidalClosed.curry' (g ≫ f)) :
    traceOfWitness η₁ = traceOfWitness η₂ := by
  rw [traceOfWitness_eq_exactPairingTrace (p := pX) hη₁,
    traceOfWitness_eq_exactPairingTrace (p := pY) hη₂]
  exact CategoryTheory.exactPairingTrace_comp_comm pX pY f g

end SymmetricTrace

section InterleaverAndBasicNuclear

/-- The canonical interleaving morphism `(ihom K).obj Y₀ ⟶ dualObj K ⊗ Y₁` associated to a
trace-class witness `η : 𝟙_ C ⟶ dualObj Y₀ ⊗ Y₁`. -/
@[expose]
def traceClassInterleaver (K : C) {Y₀ Y₁ : C} (η : 𝟙_ C ⟶ dualObj Y₀ ⊗ Y₁) :
    (ihom K).obj Y₀ ⟶ dualObj K ⊗ Y₁ :=
  (ρ_ ((ihom K).obj Y₀)).inv ≫ ((ihom K).obj Y₀ ◁ η) ≫
    (α_ ((ihom K).obj Y₀) (dualObj Y₀) Y₁).inv ≫
    (MonoidalClosed.comp K Y₀ (𝟙_ C) ▷ Y₁)

theorem traceClassInterleaver_def (K : C) {Y₀ Y₁ : C} (η : 𝟙_ C ⟶ dualObj Y₀ ⊗ Y₁) :
    traceClassInterleaver K η =
      (ρ_ ((ihom K).obj Y₀)).inv ≫ ((ihom K).obj Y₀ ◁ η) ≫
        (α_ ((ihom K).obj Y₀) (dualObj Y₀) Y₁).inv ≫
        (MonoidalClosed.comp K Y₀ (𝟙_ C) ▷ Y₁) :=
  rfl

private theorem interleaver_eval_interchange (K Y₀ : C) :
    (α_ K (dualObj K ⊗ Y₀) (dualObj Y₀)).hom ≫
        K ◁ (α_ (dualObj K) Y₀ (dualObj Y₀)).hom ≫
        K ◁ dualObj K ◁ (ihom.ev Y₀).app (𝟙_ C) ≫
        K ◁ (ρ_ (dualObj K)).hom ≫ (ihom.ev K).app (𝟙_ C) =
      (α_ K (dualObj K) Y₀).inv ▷ dualObj Y₀ ≫
        (((ihom.ev K).app (𝟙_ C) ▷ Y₀) ▷ dualObj Y₀) ≫
        (λ_ Y₀).hom ▷ dualObj Y₀ ≫ (ihom.ev Y₀).app (𝟙_ C) := by
  have hα : (K ⊗ dualObj K) ◁ (ihom.ev Y₀).app (𝟙_ C) ≫ (α_ K (dualObj K) (𝟙_ C)).hom =
      (α_ K (dualObj K) (Y₀ ⊗ dualObj Y₀)).hom ≫ K ◁ dualObj K ◁ (ihom.ev Y₀).app (𝟙_ C) :=
    associator_naturality_right K (dualObj K) ((ihom.ev Y₀).app (𝟙_ C))
  have h1 : (α_ K (dualObj K ⊗ Y₀) (dualObj Y₀)).hom ≫
      K ◁ (α_ (dualObj K) Y₀ (dualObj Y₀)).hom ≫ K ◁ dualObj K ◁ (ihom.ev Y₀).app (𝟙_ C) =
      (α_ K (dualObj K) Y₀).inv ▷ dualObj Y₀ ≫ (α_ (K ⊗ dualObj K) Y₀ (dualObj Y₀)).hom ≫
        (K ⊗ dualObj K) ◁ (ihom.ev Y₀).app (𝟙_ C) ≫ (α_ K (dualObj K) (𝟙_ C)).hom := by
    rw [hα]; monoidal
  have hlu : (𝟙_ C) ◁ (ihom.ev Y₀).app (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
      (λ_ (Y₀ ⊗ dualObj Y₀)).hom ≫ (ihom.ev Y₀).app (𝟙_ C) :=
    leftUnitor_naturality ((ihom.ev Y₀).app (𝟙_ C))
  have hlt : (α_ (𝟙_ C) Y₀ (dualObj Y₀)).hom ≫ (λ_ (Y₀ ⊗ dualObj Y₀)).hom =
      (λ_ Y₀).hom ▷ dualObj Y₀ := by monoidal
  have h2 : (((ihom.ev K).app (𝟙_ C) ▷ Y₀) ▷ dualObj Y₀) ≫ (λ_ Y₀).hom ▷ dualObj Y₀ ≫
      (ihom.ev Y₀).app (𝟙_ C) =
      (α_ (K ⊗ dualObj K) Y₀ (dualObj Y₀)).hom ≫ (ihom.ev K).app (𝟙_ C) ▷ (Y₀ ⊗ dualObj Y₀) ≫
        (𝟙_ C) ◁ (ihom.ev Y₀).app (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [hlu, ← associator_naturality_left_assoc]; congr 1
    dsimp only [Functor.id_obj]; rw [reassoc_of% hlt]
  have hru : (ρ_ (K ⊗ dualObj K)).hom ≫ (ihom.ev K).app (𝟙_ C) =
      (ihom.ev K).app (𝟙_ C) ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom :=
    (rightUnitor_naturality ((ihom.ev K).app (𝟙_ C))).symm
  have hexch : (K ⊗ dualObj K) ◁ (ihom.ev Y₀).app (𝟙_ C) ≫ (ihom.ev K).app (𝟙_ C) ▷ (𝟙_ C) =
      (ihom.ev K).app (𝟙_ C) ▷ (Y₀ ⊗ dualObj Y₀) ≫ (𝟙_ C) ◁ (ihom.ev Y₀).app (𝟙_ C) :=
    whisker_exchange ((ihom.ev K).app (𝟙_ C)) ((ihom.ev Y₀).app (𝟙_ C))
  rw [reassoc_of% h1, whiskerLeft_rightUnitor_assoc, Iso.hom_inv_id_assoc, hru,
    reassoc_of% hexch, ← unitors_equal, ← h2]

@[reassoc]
theorem traceClassInterleaver_comp_dualTensorToIhom (K : C) {Y₀ Y₁ : C}
    {f : Y₀ ⟶ Y₁} {η : 𝟙_ C ⟶ dualObj Y₀ ⊗ Y₁}
    (hη : η ≫ dualTensorToIhom Y₀ Y₁ = MonoidalClosed.curry' f) :
    traceClassInterleaver K η ≫ dualTensorToIhom K Y₁ = (ihom K).map f := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_dualTensorToIhom,
    MonoidalClosed.uncurry_ihom_map, traceClassInterleaver_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, uncurry_witness_eq hη]
  simp only [comp_whiskerRight, Category.assoc]
  have hstep1 : K ◁ (ρ_ ((ihom K).obj Y₀)).inv ≫ K ◁ (ihom K).obj Y₀ ◁ η ≫
      K ◁ (α_ ((ihom K).obj Y₀) (dualObj Y₀) Y₁).inv ≫
      (α_ K ((ihom K).obj Y₀ ⊗ dualObj Y₀) Y₁).inv ≫
      (α_ K ((ihom K).obj Y₀) (dualObj Y₀)).inv ▷ Y₁ =
      (ρ_ (K ⊗ (ihom K).obj Y₀)).inv ≫ (K ⊗ (ihom K).obj Y₀) ◁ η ≫
        (α_ (K ⊗ (ihom K).obj Y₀) (dualObj Y₀) Y₁).inv := by
    rw [(by monoidal : K ◁ (α_ ((ihom K).obj Y₀) (dualObj Y₀) Y₁).inv ≫
        (α_ K ((ihom K).obj Y₀ ⊗ dualObj Y₀) Y₁).inv ≫
        (α_ K ((ihom K).obj Y₀) (dualObj Y₀)).inv ▷ Y₁ =
        (α_ K ((ihom K).obj Y₀) (dualObj Y₀ ⊗ Y₁)).inv ≫
          (α_ (K ⊗ (ihom K).obj Y₀) (dualObj Y₀) Y₁).inv),
      associator_inv_naturality_right_assoc, reassoc_of% (by monoidal :
        K ◁ (ρ_ ((ihom K).obj Y₀)).inv ≫ (α_ K ((ihom K).obj Y₀) (𝟙_ C)).inv =
        (ρ_ (K ⊗ (ihom K).obj Y₀)).inv)]
  have hev_left : (α_ (K ⊗ (ihom K).obj Y₀) (dualObj Y₀) Y₁).inv ≫
      ((ihom.ev K).app Y₀ ▷ dualObj Y₀) ▷ Y₁ =
      (ihom.ev K).app Y₀ ▷ (dualObj Y₀ ⊗ Y₁) ≫ (α_ Y₀ (dualObj Y₀) Y₁).inv :=
    (associator_inv_naturality_left ((ihom.ev K).app Y₀) (dualObj Y₀) Y₁).symm
  rw [reassoc_of% hstep1, reassoc_of% hev_left, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

@[reassoc]
theorem dualTensorToIhom_comp_traceClassInterleaver (K : C) {Y₀ Y₁ : C}
    {f : Y₀ ⟶ Y₁} {η : 𝟙_ C ⟶ dualObj Y₀ ⊗ Y₁}
    (hη : η ≫ dualTensorToIhom Y₀ Y₁ = MonoidalClosed.curry' f) :
    dualTensorToIhom K Y₀ ≫ traceClassInterleaver K η = dualObj K ◁ f := by
  rw [traceClassInterleaver_def, uncurry_witness_eq hη]
  have hcomp_eval : dualTensorToIhom K Y₀ ▷ dualObj Y₀ ≫ MonoidalClosed.comp K Y₀ (𝟙_ C) =
      (α_ (dualObj K) Y₀ (dualObj Y₀)).hom ≫
        dualObj K ◁ (ihom.ev Y₀).app (𝟙_ C) ≫ (ρ_ (dualObj K)).hom := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
      MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_dualTensorToIhom_comp_ev]
    simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
    rw [Iso.inv_comp_eq]; exact (interleaver_eval_interchange K Y₀).symm
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, hcomp_eval]
  simp only [comp_whiskerRight]
  have hstep1 : (ρ_ (dualObj K ⊗ Y₀)).inv ≫ (dualObj K ⊗ Y₀) ◁ η ≫
      (α_ (dualObj K ⊗ Y₀) (dualObj Y₀) Y₁).inv ≫
      (α_ (dualObj K) Y₀ (dualObj Y₀)).hom ▷ Y₁ =
      dualObj K ◁ (ρ_ Y₀).inv ≫ dualObj K ◁ Y₀ ◁ η ≫
        dualObj K ◁ (α_ Y₀ (dualObj Y₀) Y₁).inv ≫
        (α_ (dualObj K) (Y₀ ⊗ dualObj Y₀) Y₁).inv := by
    rw [(by monoidal : (α_ (dualObj K ⊗ Y₀) (dualObj Y₀) Y₁).inv ≫
        (α_ (dualObj K) Y₀ (dualObj Y₀)).hom ▷ Y₁ =
        (α_ (dualObj K) Y₀ (dualObj Y₀ ⊗ Y₁)).hom ≫
          dualObj K ◁ (α_ Y₀ (dualObj Y₀) Y₁).inv ≫
          (α_ (dualObj K) (Y₀ ⊗ dualObj Y₀) Y₁).inv),
      associator_naturality_right_assoc, reassoc_of% (by monoidal :
        (ρ_ (dualObj K ⊗ Y₀)).inv ≫ (α_ (dualObj K) Y₀ (𝟙_ C)).hom = dualObj K ◁ (ρ_ Y₀).inv)]
  have hstep2 : (α_ (dualObj K) (Y₀ ⊗ dualObj Y₀) Y₁).inv ≫
      (dualObj K ◁ (ihom.ev Y₀).app (𝟙_ C)) ▷ Y₁ =
      dualObj K ◁ ((ihom.ev Y₀).app (𝟙_ C) ▷ Y₁) ≫ (α_ (dualObj K) (𝟙_ C) Y₁).inv :=
    (associator_inv_naturality_middle (dualObj K) ((ihom.ev Y₀).app (𝟙_ C)) Y₁).symm
  rw [reassoc_of% hstep1, reassoc_of% hstep2]
  simp only [MonoidalCategory.whiskerLeft_comp]; congr 4; monoidal

/-- A sequential diagram `X : ℕ ⥤ C` is a *basic nuclear sequence* if every one-step transition
morphism `X.map (homOfLE (Nat.le_succ n))` is trace-class. -/
@[expose]
def IsBasicNuclearSequence (X : ℕ ⥤ C) : Prop :=
  ∀ n : ℕ, IsTraceClassMorphism (X.map (homOfLE (Nat.le_succ n)))

theorem isBasicNuclearSequence_def (X : ℕ ⥤ C) :
    IsBasicNuclearSequence X =
      ∀ n : ℕ, IsTraceClassMorphism (X.map (homOfLE (Nat.le_succ n))) := rfl

theorem isBasicNuclearSequence_iff (X : ℕ ⥤ C) :
    IsBasicNuclearSequence X ↔
      ∀ n : ℕ, IsTraceClassMorphism (X.map (homOfLE (Nat.le_succ n))) := Iff.rfl

theorem IsBasicNuclearSequence.map_le_of_lt {X : ℕ ⥤ C} (hX : IsBasicNuclearSequence X)
    {m n : ℕ} (hmn : m < n) : IsTraceClassMorphism (X.map (homOfLE hmn.le)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction k with
  | zero => simpa using hX m
  | succ k ih =>
    have hlt : m < m + k + 1 := by omega
    rw [show homOfLE (show m ≤ m + (k + 1) + 1 by omega) =
        homOfLE hlt.le ≫ homOfLE (Nat.le_succ (m + k + 1)) from Subsingleton.elim _ _, X.map_comp]
    exact (ih hlt).comp_right _

theorem IsBasicNuclearSequence.tensor [BraidedCategory C] {X₁ X₂ : ℕ ⥤ C}
    (hX₁ : IsBasicNuclearSequence X₁) (hX₂ : IsBasicNuclearSequence X₂) :
    IsBasicNuclearSequence (X₁ ⊗ X₂) := fun n ↦ .tensorHom (hX₁ n) (hX₂ n)

/-- An object `Y : C` is *basic nuclear* if it is isomorphic to the colimit of some basic
nuclear sequence `X : ℕ ⥤ C`. -/
@[expose]
def IsBasicNuclearObject (Y : C) : Prop :=
  ∃ (X : ℕ ⥤ C) (_ : IsBasicNuclearSequence X) (c : Cocone X),
    Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)

theorem isBasicNuclearObject_def (Y : C) :
    IsBasicNuclearObject Y =
      ∃ (X : ℕ ⥤ C) (_ : IsBasicNuclearSequence X) (c : Cocone X),
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := rfl

theorem isBasicNuclearObject_iff (Y : C) :
    IsBasicNuclearObject Y ↔
      ∃ (X : ℕ ⥤ C) (_ : IsBasicNuclearSequence X) (c : Cocone X),
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := Iff.rfl

theorem IsBasicNuclearObject.of_iso {Y Z : C} (hY : IsBasicNuclearObject Y) (e : Y ≅ Z) :
    IsBasicNuclearObject Z := let ⟨X, hX, c, hc, ⟨eY⟩⟩ := hY; ⟨X, hX, c, hc, ⟨eY.trans e⟩⟩

theorem IsBasicNuclearObject.of_colimit {X : ℕ ⥤ C} (hX : IsBasicNuclearSequence X)
    {c : Cocone X} (hc : IsColimit c) : IsBasicNuclearObject c.pt :=
  ⟨X, hX, c, ⟨hc⟩, ⟨.refl _⟩⟩

theorem IsBasicNuclearObject.of_isTraceClass_id {Y : C} (hY : IsTraceClassMorphism (𝟙 Y)) :
    IsBasicNuclearObject Y :=
  ⟨(Functor.const ℕ).obj Y, fun _ ↦ hY, ⟨Y, { app := fun _ ↦ 𝟙 Y }⟩,
    ⟨{ desc := fun s ↦ s.ι.app 0, fac := fun s n ↦ by simpa using (s.w (homOfLE n.zero_le)).symm
       uniq := fun _ _ hm ↦ by simpa using hm 0 }⟩, ⟨.refl _⟩⟩

theorem IsBasicNuclearObject.of_exactPairing (D : C) {Y : C} [ExactPairing D Y] :
    IsBasicNuclearObject Y := .of_isTraceClass_id (.id_of_exactPairing D)

theorem IsBasicNuclearObject.of_isDualizable (Y : C) [HasLeftDual Y] :
    IsBasicNuclearObject Y := .of_exactPairing (ᘁY)

theorem IsBasicNuclearObject.of_unit : IsBasicNuclearObject (𝟙_ C) :=
  .of_isTraceClass_id (.of_unit_left (𝟙 (𝟙_ C)))

private def tensorProdCocone {J₁ : Type*} [Category* J₁] {J₂ : Type*} [Category* J₂]
    {D₁ : J₁ ⥤ C} {D₂ : J₂ ⥤ C} (c₁ : Cocone D₁) (c₂ : Cocone D₂) :
    Cocone (Functor.prod D₁ D₂ ⋙ MonoidalCategory.tensor C) where
  pt := c₁.pt ⊗ c₂.pt
  ι := { app := fun j ↦ c₁.ι.app j.1 ⊗ₘ c₂.ι.app j.2
         naturality := fun _ _ _ ↦ by
           dsimp; rw [tensorHom_comp_tensorHom, c₁.w, c₂.w, Category.comp_id] }

private noncomputable def isColimitTensorProdCocone [BraidedCategory C]
    {J₁ : Type*} [Category* J₁] {J₂ : Type*} [Category* J₂]
    {D₁ : J₁ ⥤ C} {D₂ : J₂ ⥤ C} {c₁ : Cocone D₁} {c₂ : Cocone D₂}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) : IsColimit (tensorProdCocone c₁ c₂) := by
  have hL (j₁ : J₁) := isColimitOfPreserves (tensorLeft (D₁.obj j₁)) hc₂
  have hR := isColimitOfPreserves (tensorRight c₂.pt) hc₁
  let sliceCocone (s : Cocone (Functor.prod D₁ D₂ ⋙ MonoidalCategory.tensor C)) (j₁ : J₁) :
      Cocone (D₂ ⋙ tensorLeft (D₁.obj j₁)) :=
    { pt := s.pt
      ι := { app := fun j₂ ↦ s.ι.app (j₁, j₂)
             naturality := fun j₂ j₂' f ↦ by
               simpa using s.w ((𝟙 j₁, f) : (j₁, j₂) ⟶ (j₁, j₂')) } }
  let sliceDesc (s : Cocone (Functor.prod D₁ D₂ ⋙ MonoidalCategory.tensor C)) (j₁ : J₁) :
      D₁.obj j₁ ⊗ c₂.pt ⟶ s.pt := (hL j₁).desc (sliceCocone s j₁)
  have hslice_nat (s : Cocone (Functor.prod D₁ D₂ ⋙ MonoidalCategory.tensor C))
      {j₁ j₁' : J₁} (f : j₁ ⟶ j₁') : (D₁.map f ▷ c₂.pt) ≫ sliceDesc s j₁' = sliceDesc s j₁ := by
    apply (hL j₁).hom_ext; intro j₂; dsimp [sliceDesc]
    rw [← Category.assoc, whisker_exchange, Category.assoc]
    have h1 := (hL j₁').fac (sliceCocone s j₁') j₂; have h0 := (hL j₁).fac (sliceCocone s j₁) j₂
    dsimp [sliceCocone] at h1 h0; rw [h1, h0]
    simpa using s.w ((f, 𝟙 j₂) : (j₁, j₂) ⟶ (j₁', j₂))
  let outerCocone (s : Cocone (Functor.prod D₁ D₂ ⋙ MonoidalCategory.tensor C)) :
      Cocone (D₁ ⋙ tensorRight c₂.pt) :=
    { pt := s.pt
      ι := { app := sliceDesc s, naturality := fun _ _ f ↦ by simpa using hslice_nat s f } }
  exact
    { desc := fun s ↦ hR.desc (outerCocone s)
      fac := fun s j ↦ by
        dsimp [tensorProdCocone]
        have h1 : (c₁.ι.app j.1 ▷ c₂.pt) ≫ hR.desc (outerCocone s) = sliceDesc s j.1 :=
          hR.fac (outerCocone s) j.1
        rw [tensorHom_def', Category.assoc, h1]; exact (hL j.1).fac (sliceCocone s j.1) j.2
      uniq := fun s m hm ↦ by
        dsimp only [tensorProdCocone] at m hm
        apply hR.hom_ext; intro j₁; rw [hR.fac (outerCocone s) j₁]
        apply (hL j₁).hom_ext; intro j₂; dsimp [outerCocone, sliceDesc]
        have hfac := (hL j₁).fac (sliceCocone s j₁) j₂
        have hm' : (c₁.ι.app j₁ ⊗ₘ c₂.ι.app j₂) ≫ m = s.ι.app (j₁, j₂) := hm (j₁, j₂)
        dsimp [sliceCocone] at hfac
        rw [hfac, ← hm', tensorHom_def', Category.assoc]; dsimp only [Functor.const_obj_obj] }

theorem IsBasicNuclearObject.tensor [BraidedCategory C] {Y₁ Y₂ : C}
    (hY₁ : IsBasicNuclearObject Y₁) (hY₂ : IsBasicNuclearObject Y₂) :
    IsBasicNuclearObject (Y₁ ⊗ Y₂) := by
  rcases hY₁ with ⟨X₁, hX₁, c₁, ⟨hc₁⟩, ⟨e₁⟩⟩; rcases hY₂ with ⟨X₂, hX₂, c₂, ⟨hc₂⟩, ⟨e₂⟩⟩
  have hdiag := (Functor.Final.isColimitWhiskerEquiv (Functor.diag ℕ)
    (tensorProdCocone c₁ c₂)).symm (isColimitTensorProdCocone hc₁ hc₂)
  let α : Functor.diag ℕ ⋙ (Functor.prod X₁ X₂ ⋙ MonoidalCategory.tensor C) ≅ X₁ ⊗ X₂ :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)
  exact ⟨X₁ ⊗ X₂, hX₁.tensor hX₂,
    (Cocone.precompose α.inv).obj ((tensorProdCocone c₁ c₂).whisker (Functor.diag ℕ)),
    ⟨(IsColimit.precomposeInvEquiv α _).symm hdiag⟩, ⟨tensorIso e₁ e₂⟩⟩

theorem isIso_dualTensorToIhom_of_sequentialColimit (K : C) (X : ℕ ⥤ C)
    (hX : IsBasicNuclearSequence X) (c : Cocone X) (hc : IsColimit c)
    [PreservesColimitsOfShape ℕ (ihom K)] : IsIso (dualTensorToIhom K c.pt) := by
  classical
  let hL := isColimitOfPreserves (tensorLeft (dualObj K)) hc
  let hR := isColimitOfPreserves (ihom K) hc
  let η (n : ℕ) : 𝟙_ C ⟶ dualObj (X.obj n) ⊗ X.obj (n + 1) := (hX n).choose
  have hη (n : ℕ) : η n ≫ dualTensorToIhom (X.obj n) (X.obj (n + 1)) =
      MonoidalClosed.curry' (X.map (homOfLE (Nat.le_succ n))) := (hX n).choose_spec
  let leg (n : ℕ) : (ihom K).obj (X.obj n) ⟶ dualObj K ⊗ c.pt :=
    traceClassInterleaver K (η n) ≫ dualObj K ◁ c.ι.app (n + 1)
  have hleg_step (n : ℕ) :
      (ihom K).map (X.map (homOfLE (Nat.le_succ n))) ≫ leg (n + 1) = leg n := by
    dsimp only [leg]
    rw [← traceClassInterleaver_comp_dualTensorToIhom K (hη n), Category.assoc,
      dualTensorToIhom_comp_traceClassInterleaver_assoc K (hη (n + 1)),
      ← MonoidalCategory.whiskerLeft_comp, c.w (homOfLE (Nat.le_succ (n + 1)))]
  have hleg_w {i j : ℕ} (hij : i ⟶ j) : (ihom K).map (X.map hij) ≫ leg j = leg i := by
    have hle : i ≤ j := leOfHom hij
    rw [show hij = homOfLE hle from Subsingleton.elim _ _]; clear hij
    induction j, hle using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [show homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) from rfl,
        X.map_comp, (ihom K).map_comp, Category.assoc]
      exact (congrArg _ (hleg_step k)).trans ih
  let s : Cocone (X ⋙ ihom K) :=
    { pt := dualObj K ⊗ c.pt
      ι := { app := leg, naturality := fun {i j} hij ↦ by simpa using hleg_w hij } }
  let invMap : (ihom K).obj c.pt ⟶ dualObj K ⊗ c.pt := hR.desc s
  have hfac (n : ℕ) : (ihom K).map (c.ι.app n) ≫ invMap = leg n := hR.fac s n
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply hL.hom_ext; intro n; simp only [Functor.mapCocone_ι_app, curriedTensor_obj_map]
    rw [whiskerLeft_comp_dualTensorToIhom_assoc, hfac n]; dsimp only [leg]
    rw [dualTensorToIhom_comp_traceClassInterleaver_assoc K (hη n),
      ← MonoidalCategory.whiskerLeft_comp, c.w (homOfLE (Nat.le_succ n))]; simp
  · apply hR.hom_ext; intro n; simp only [Functor.mapCocone_ι_app]
    rw [reassoc_of% (hfac n)]; dsimp only [leg]
    rw [Category.assoc, whiskerLeft_comp_dualTensorToIhom,
      traceClassInterleaver_comp_dualTensorToIhom_assoc K (hη n),
      ← (ihom K).map_comp, c.w (homOfLE (Nat.le_succ n))]; simp

theorem isIso_dualTensorToIhom_of_isBasicNuclearObject (K Y : C)
    (hY : IsBasicNuclearObject Y) [PreservesColimitsOfShape ℕ (ihom K)] :
    IsIso (dualTensorToIhom K Y) := by
  rcases hY with ⟨X, hX, c, ⟨hc⟩, ⟨e⟩⟩
  have _ := isIso_dualTensorToIhom_of_sequentialColimit K X hX c hc
  rw [show dualTensorToIhom K Y = (dualObj K ◁ e.inv) ≫ dualTensorToIhom K c.pt ≫ (ihom K).map e.hom
    by rw [whiskerLeft_comp_dualTensorToIhom_assoc, ← (ihom K).map_comp, e.inv_hom_id,
      (ihom K).map_id, Category.comp_id]]
  infer_instance

theorem isIso_dualTensorToIhom_of_isBasicNuclearObject_of_preservesFilteredColimits (K Y : C)
    (hY : IsBasicNuclearObject Y) [PreservesFilteredColimitsOfSize.{w, w} (ihom K)] :
    IsIso (dualTensorToIhom K Y) :=
  let _ := preservesSmallestFilteredColimits_of_preservesFilteredColimits (ihom K)
  isIso_dualTensorToIhom_of_isBasicNuclearObject K Y hY

theorem isIso_dualTensorToIhom_of_isBasicNuclearObject_of_isFinitelyAccessible
    [IsFinitelyAccessibleCategory.{w} C] (K Y : C)
    (hK : ∀ X : C, IsFinitelyPresentable.{w} X → IsFinitelyPresentable.{w} (K ⊗ X))
    (hY : IsBasicNuclearObject Y) : IsIso (dualTensorToIhom K Y) :=
  let hPK := (Functor.preservesFinitelyPresentable_iff (tensorLeft K)).mpr
    (fun X _ ↦ hK X inferInstance)
  let _ := (Adjunction.preservesFinitelyPresentable_iff_preservesFilteredColimitsOfSize
    (ihom.adjunction K)).mp hPK
  isIso_dualTensorToIhom_of_isBasicNuclearObject_of_preservesFilteredColimits K Y hY

/-- When the tensor unit `𝟙_ C` is finitely presentable and `ihom K` preserves `ℕ`-indexed
colimits, any morphism from `K` into a sequential colimit factors through a finite stage. -/
theorem exists_factor_of_sequentialColimit_of_isFinitelyPresentable_unit (K : C)
    [IsFinitelyPresentable.{w} (𝟙_ C)] [PreservesColimitsOfShape ℕ (ihom K)]
    {X : ℕ ⥤ C} {c : Cocone X} (hc : IsColimit c) (f : K ⟶ c.pt) :
    ∃ (n : ℕ) (p : K ⟶ X.obj n), p ≫ c.ι.app n = f := by
  have _ : IsFinitelyPresentable.{0} (𝟙_ C) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
      (preservesSmallestFilteredColimits_of_preservesFilteredColimits _)
  obtain ⟨n, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitOfPreserves (ihom K) hc) (MonoidalClosed.curry' f)
  refine ⟨n, MonoidalClosed.uncurry' g, ?_⟩
  apply MonoidalClosed.curry'_injective
  rw [← MonoidalClosed.curry'_ihom_map, MonoidalClosed.curry'_uncurry']; exact hg

theorem isTraceClassMorphism_of_sequentialColimit_of_isFinitelyPresentable_unit (K : C)
    [IsFinitelyPresentable.{w} (𝟙_ C)] [PreservesColimitsOfShape ℕ (ihom K)]
    {X : ℕ ⥤ C} (hX : IsBasicNuclearSequence X) {c : Cocone X} (hc : IsColimit c)
    (f : K ⟶ c.pt) : IsTraceClassMorphism f := by
  obtain ⟨n, p, hp⟩ :=
    exists_factor_of_sequentialColimit_of_isFinitelyPresentable_unit.{u, v, w} K hc f
  rw [← hp, ← c.w (homOfLE (Nat.le_succ n)), ← Category.assoc]
  exact ((hX n).comp_left p).comp_right (c.ι.app (n + 1))

/-- Compact-unit factorization theorem for basic nuclear objects: if `𝟙_ C` is finitely
presentable and `ihom K` preserves `ℕ`-indexed colimits, then every morphism `f : K ⟶ Y` into
a basic nuclear object factors through a finite stage of a basic nuclear presentation and is
trace-class. -/
theorem exists_factor_and_isTraceClassMorphism_of_isBasicNuclearObject (K Y : C)
    [IsFinitelyPresentable.{w} (𝟙_ C)] [PreservesColimitsOfShape ℕ (ihom K)]
    (hY : IsBasicNuclearObject Y) (f : K ⟶ Y) :
    (∃ (X : ℕ ⥤ C) (_ : IsBasicNuclearSequence X) (c : Cocone X) (_ : IsColimit c)
      (e : c.pt ≅ Y) (n : ℕ) (p : K ⟶ X.obj n), p ≫ c.ι.app n ≫ e.hom = f) ∧
      IsTraceClassMorphism f := by
  rcases hY with ⟨X, hX, c, ⟨hc⟩, ⟨e⟩⟩
  obtain ⟨n, p, hp⟩ :=
    exists_factor_of_sequentialColimit_of_isFinitelyPresentable_unit.{u, v, w} K hc (f ≫ e.inv)
  exact ⟨⟨X, hX, c, hc, e, n, p,
    by rw [← Category.assoc, hp, Category.assoc, e.inv_hom_id, Category.comp_id]⟩, by
    simpa using (isTraceClassMorphism_of_sequentialColimit_of_isFinitelyPresentable_unit.{u, v, w}
      K hX hc (f ≫ e.inv)).comp_right e.hom⟩

theorem isTraceClassMorphism_of_isBasicNuclearObject_of_preservesFilteredColimits (K Y : C)
    [IsFinitelyPresentable.{w} (𝟙_ C)] [PreservesFilteredColimitsOfSize.{w, w} (ihom K)]
    (hY : IsBasicNuclearObject Y) (f : K ⟶ Y) : IsTraceClassMorphism f :=
  let _ := preservesSmallestFilteredColimits_of_preservesFilteredColimits (ihom K)
  (exists_factor_and_isTraceClassMorphism_of_isBasicNuclearObject.{u, v, w} K Y hY f).2

end InterleaverAndBasicNuclear

section NuclearObjectsAndClosure

/-- Relative to a class `P : ObjectProperty C` of compact/test objects, an object `Y : C` is
`P`-nuclear if the canonical comparison `dualTensorToIhom K Y : dualObj K ⊗ Y ⟶ (ihom K).obj Y`
is an isomorphism for every `K` satisfying `P K`. -/
@[expose]
def IsNuclearObject (P : ObjectProperty C) (Y : C) : Prop :=
  ∀ K : C, P K → IsIso (dualTensorToIhom K Y)

theorem isNuclearObject_def (P : ObjectProperty C) (Y : C) :
    IsNuclearObject P Y = ∀ K : C, P K → IsIso (dualTensorToIhom K Y) := rfl

theorem isNuclearObject_iff (P : ObjectProperty C) (Y : C) :
    IsNuclearObject P Y ↔ ∀ K : C, P K → IsIso (dualTensorToIhom K Y) := Iff.rfl

theorem IsNuclearObject.dualTensorToIhom_bijective {P : ObjectProperty C} {Y : C}
    (hY : IsNuclearObject P Y) {K : C} (hK : P K) (Z : C) :
    Function.Bijective (fun g : Z ⟶ dualObj K ⊗ Y ↦ g ≫ dualTensorToIhom K Y) :=
  let _ := hY K hK
  ⟨fun _ _ h ↦ (cancel_mono (dualTensorToIhom K Y)).mp h,
    fun f ↦ ⟨f ≫ inv (dualTensorToIhom K Y), by simp⟩⟩

theorem IsNuclearObject.dualTensorToIhom_unit_bijective {P : ObjectProperty C} {Y : C}
    (hY : IsNuclearObject P Y) {K : C} (hK : P K) :
    Function.Bijective
      (fun η : 𝟙_ C ⟶ dualObj K ⊗ Y ↦ MonoidalClosed.uncurry' (η ≫ dualTensorToIhom K Y)) :=
  have h2 : Function.Bijective (MonoidalClosed.uncurry' : (𝟙_ C ⟶ (ihom K).obj Y) → (K ⟶ Y)) :=
    ⟨fun _ _ h ↦ MonoidalClosed.uncurry'_injective h,
      fun f ↦ ⟨MonoidalClosed.curry' f, MonoidalClosed.uncurry'_curry' f⟩⟩
  h2.comp (hY.dualTensorToIhom_bijective hK (𝟙_ C))

theorem IsNuclearObject.existsUnique_traceClass_classifier {P : ObjectProperty C} {Y : C}
    (hY : IsNuclearObject P Y) {K : C} (hK : P K) (f : K ⟶ Y) :
    ∃! η : 𝟙_ C ⟶ dualObj K ⊗ Y, η ≫ dualTensorToIhom K Y = MonoidalClosed.curry' f := by
  have _ := hY K hK
  refine ⟨MonoidalClosed.curry' f ≫ inv (dualTensorToIhom K Y), by simp, fun η hη ↦ ?_⟩
  rw [← cancel_mono (dualTensorToIhom K Y), hη, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- An object `Y : C` is an `Ind`-basic nuclear object at universe `w` if it is isomorphic to a
`w`-small filtered colimit of basic nuclear objects. -/
@[expose]
def IsIndBasicNuclearObject (Y : C) : Prop :=
  ∃ (J : Type w) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (_ : ∀ j : J, IsBasicNuclearObject (F.obj j)) (c : Cocone F),
    Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y)

theorem isIndBasicNuclearObject_def (Y : C) :
    IsIndBasicNuclearObject.{u, v, w} Y =
      ∃ (J : Type w) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
        (_ : ∀ j : J, IsBasicNuclearObject (F.obj j)) (c : Cocone F),
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := rfl

theorem isIndBasicNuclearObject_iff (Y : C) :
    IsIndBasicNuclearObject.{u, v, w} Y ↔
      ∃ (J : Type w) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
        (_ : ∀ j : J, IsBasicNuclearObject (F.obj j)) (c : Cocone F),
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := Iff.rfl

theorem IsIndBasicNuclearObject.of_isBasicNuclearObject {Y : C} (hY : IsBasicNuclearObject Y) :
    IsIndBasicNuclearObject.{u, v, w} Y :=
  ⟨Discrete PUnit.{w + 1}, inferInstance,
    { cocone_objs := fun a b ↦ ⟨⟨PUnit.unit⟩,
        eqToHom (by cases a; rfl), eqToHom (by cases b; rfl), trivial⟩
      cocone_maps := fun {_ _} _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨⟨PUnit.unit⟩⟩ },
    (Functor.const _).obj Y, fun _ ↦ hY, ⟨Y, { app := fun _ ↦ 𝟙 Y }⟩,
    ⟨{ desc := fun s ↦ s.ι.app ⟨PUnit.unit⟩, fac := fun _ ⟨u⟩ ↦ by cases u; simp
       uniq := fun _ _ hm ↦ by simpa using hm ⟨PUnit.unit⟩ }⟩, ⟨Iso.refl Y⟩⟩

theorem IsIndBasicNuclearObject.of_iso {Y Z : C}
    (hY : IsIndBasicNuclearObject.{u, v, w} Y) (e : Y ≅ Z) : IsIndBasicNuclearObject.{u, v, w} Z :=
  let ⟨J, _, hFilt, F, hF, c, hc, ⟨eY⟩⟩ := hY; ⟨J, inferInstance, hFilt, F, hF, c, hc, ⟨eY.trans e⟩⟩

theorem IsIndBasicNuclearObject.tensor [BraidedCategory C] {Y₁ Y₂ : C}
    (hY₁ : IsIndBasicNuclearObject.{u, v, w} Y₁) (hY₂ : IsIndBasicNuclearObject.{u, v, w} Y₂) :
    IsIndBasicNuclearObject.{u, v, w} (Y₁ ⊗ Y₂) := by
  rcases hY₁ with ⟨J₁, _, hFilt₁, F₁, hF₁, c₁, ⟨hc₁⟩, ⟨e₁⟩⟩
  rcases hY₂ with ⟨J₂, _, hFilt₂, F₂, hF₂, c₂, ⟨hc₂⟩, ⟨e₂⟩⟩
  let _ : IsFiltered J₁ := hFilt₁; let _ : IsFiltered J₂ := hFilt₂
  exact ⟨J₁ × J₂, inferInstance,
    { cocone_objs := fun j k ↦ ⟨(IsFiltered.max j.1 k.1, IsFiltered.max j.2 k.2),
        (IsFiltered.leftToMax j.1 k.1, IsFiltered.leftToMax j.2 k.2),
        (IsFiltered.rightToMax j.1 k.1, IsFiltered.rightToMax j.2 k.2), trivial⟩
      cocone_maps := fun {_ _} f g ↦ ⟨(IsFiltered.coeq f.1 g.1, IsFiltered.coeq f.2 g.2),
        (IsFiltered.coeqHom f.1 g.1, IsFiltered.coeqHom f.2 g.2),
        Prod.ext (IsFiltered.coeq_condition f.1 g.1) (IsFiltered.coeq_condition f.2 g.2)⟩
      nonempty := ⟨(IsFiltered.nonempty.some, IsFiltered.nonempty.some)⟩ },
    Functor.prod F₁ F₂ ⋙ MonoidalCategory.tensor C, fun j ↦ (hF₁ j.1).tensor (hF₂ j.2),
    tensorProdCocone c₁ c₂, ⟨isColimitTensorProdCocone hc₁ hc₂⟩, ⟨tensorIso e₁ e₂⟩⟩

theorem IsNuclearObject.of_isIso {P : ObjectProperty C} {Y Z : C}
    (hY : IsNuclearObject P Y) (e : Y ≅ Z) : IsNuclearObject P Z := by
  intro K hK; have _ := hY K hK
  rw [show dualTensorToIhom K Z = (dualObj K ◁ e.inv) ≫ dualTensorToIhom K Y ≫ (ihom K).map e.hom
    by rw [whiskerLeft_comp_dualTensorToIhom_assoc, ← (ihom K).map_comp, e.inv_hom_id,
      (ihom K).map_id, Category.comp_id]]
  infer_instance

theorem IsNuclearObject.of_retract {P : ObjectProperty C} {Y Z : C}
    (hZ : IsNuclearObject P Z) (r : Retract Y Z) : IsNuclearObject P Y := by
  intro K hK; have _ := hZ K hK
  refine ⟨⟨(ihom K).map r.i ≫ inv (dualTensorToIhom K Z) ≫ dualObj K ◁ r.r, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← whiskerLeft_comp_dualTensorToIhom, Category.assoc,
      IsIso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, r.retract,
      MonoidalCategory.whiskerLeft_id]
  · rw [Category.assoc, Category.assoc, whiskerLeft_comp_dualTensorToIhom,
      IsIso.inv_hom_id_assoc, ← (ihom K).map_comp, r.retract, (ihom K).map_id]

theorem IsNuclearObject.of_isBasicNuclearObject {P : ObjectProperty C} {Y : C}
    (hK : ∀ K : C, P K → PreservesColimitsOfShape ℕ (ihom K))
    (hY : IsBasicNuclearObject Y) : IsNuclearObject P Y := fun K hPK ↦
  let _ := hK K hPK; isIso_dualTensorToIhom_of_isBasicNuclearObject K Y hY

theorem IsNuclearObject.of_isBasicNuclearObject_of_preservesFilteredColimits
    {P : ObjectProperty C} {Y : C}
    (hK : ∀ K : C, P K → PreservesFilteredColimitsOfSize.{w, w} (ihom K))
    (hY : IsBasicNuclearObject Y) : IsNuclearObject P Y := fun K hPK ↦
  let _ := hK K hPK
  isIso_dualTensorToIhom_of_isBasicNuclearObject_of_preservesFilteredColimits.{u, v, w} K Y hY

theorem IsNuclearObject.colimit {P : ObjectProperty C} {J : Type*} [Category* J] {F : J ⥤ C}
    (hK : ∀ K : C, P K → PreservesColimitsOfShape J (ihom K))
    (hF : ∀ j : J, IsNuclearObject P (F.obj j)) {c : Cocone F} (hc : IsColimit c) :
    IsNuclearObject P c.pt := by
  intro K hPK; have _ := hK K hPK
  have _ : ∀ j : J, IsIso (dualTensorToIhom K (F.obj j)) := fun j ↦ hF j K hPK
  let hL := isColimitOfPreserves (tensorLeft (dualObj K)) hc
  let hR := isColimitOfPreserves (ihom K) hc
  let s : Cocone (F ⋙ ihom K) :=
    { pt := dualObj K ⊗ c.pt
      ι := { app := fun j ↦ inv (dualTensorToIhom K (F.obj j)) ≫ dualObj K ◁ c.ι.app j
             naturality := fun j _ _ ↦ by
               dsimp; rw [Category.comp_id, ← cancel_epi (dualTensorToIhom K (F.obj j)),
                 ← Category.assoc, ← whiskerLeft_comp_dualTensorToIhom, Category.assoc,
                 IsIso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, c.w,
                 IsIso.hom_inv_id_assoc] } }
  let invMap : (ihom K).obj c.pt ⟶ dualObj K ⊗ c.pt := hR.desc s
  have hfac (j : J) : (ihom K).map (c.ι.app j) ≫ invMap =
      inv (dualTensorToIhom K (F.obj j)) ≫ dualObj K ◁ c.ι.app j := hR.fac s j
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply hL.hom_ext; intro j; simp only [Functor.mapCocone_ι_app, curriedTensor_obj_map]
    rw [whiskerLeft_comp_dualTensorToIhom_assoc, hfac j, IsIso.hom_inv_id_assoc]; simp
  · apply hR.hom_ext; intro j; simp only [Functor.mapCocone_ι_app]
    rw [reassoc_of% (hfac j), ← Category.assoc]; simp

theorem IsNuclearObject.of_isIndBasicNuclearObject {P : ObjectProperty C} {Y : C}
    (hK : ∀ K : C, P K → PreservesFilteredColimitsOfSize.{w, w} (ihom K))
    (hY : IsIndBasicNuclearObject.{u, v, w} Y) : IsNuclearObject P Y := by
  rcases hY with ⟨J, _, hFilt, F, hF, c, ⟨hc⟩, ⟨e⟩⟩; let _ : IsFiltered J := hFilt
  exact .of_isIso (.colimit (fun K hPK ↦ have _ := hK K hPK; inferInstance)
    (fun j ↦ .of_isBasicNuclearObject_of_preservesFilteredColimits hK (hF j)) hc) e

theorem IsNuclearObject.limit {P : ObjectProperty C} {L : Type*} [Category* L] {F : L ⥤ C}
    (hK : ∀ K : C, P K → PreservesLimitsOfShape L (tensorLeft (dualObj K)))
    (hF : ∀ l : L, IsNuclearObject P (F.obj l)) {c : Cone F} (hc : IsLimit c) :
    IsNuclearObject P c.pt := by
  intro K hPK; have _ := hK K hPK
  have _ : ∀ l : L, IsIso (dualTensorToIhom K (F.obj l)) := fun l ↦ hF l K hPK
  let hL := isLimitOfPreserves (tensorLeft (dualObj K)) hc
  let hR := isLimitOfPreserves (ihom K) hc
  let s : Cone (F ⋙ tensorLeft (dualObj K)) :=
    { pt := (ihom K).obj c.pt
      π := { app := fun l ↦ (ihom K).map (c.π.app l) ≫ inv (dualTensorToIhom K (F.obj l))
             naturality := fun _ l' _ ↦ by
               dsimp; rw [Category.id_comp, Category.assoc,
                 ← cancel_mono (dualTensorToIhom K (F.obj l')), Category.assoc, Category.assoc,
                 IsIso.inv_hom_id, Category.comp_id, Category.assoc,
                 whiskerLeft_comp_dualTensorToIhom, IsIso.inv_hom_id_assoc,
                 ← (ihom K).map_comp, c.w] } }
  let invMap : (ihom K).obj c.pt ⟶ dualObj K ⊗ c.pt := hL.lift s
  have hfac (l : L) : invMap ≫ dualObj K ◁ c.π.app l =
      (ihom K).map (c.π.app l) ≫ inv (dualTensorToIhom K (F.obj l)) := hL.fac s l
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply hL.hom_ext; intro l
    simp only [Functor.mapCone_π_app, curriedTensor_obj_map, Category.id_comp]
    rw [Category.assoc, hfac l, ← whiskerLeft_comp_dualTensorToIhom_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · apply hR.hom_ext; intro l; simp only [Functor.mapCone_π_app, Category.id_comp]
    rw [Category.assoc, ← whiskerLeft_comp_dualTensorToIhom, reassoc_of% (hfac l),
      IsIso.inv_hom_id, Category.comp_id]

theorem IsNuclearObject.finiteLimit {P : ObjectProperty C} {L : Type} [SmallCategory L]
    [FinCategory L] {F : L ⥤ C} (hK : ∀ K : C, P K → PreservesFiniteLimits (tensorLeft (dualObj K)))
    (hF : ∀ l : L, IsNuclearObject P (F.obj l)) {c : Cone F} (hc : IsLimit c) :
    IsNuclearObject P c.pt :=
  .limit (fun K hPK ↦ (hK K hPK).preservesFiniteLimits L) hF hc

section PreadditiveNuclear

variable [Preadditive C] [MonoidalPreadditive C]

private theorem ihom_map_add (K : C) {Y₁ Y₂ : C} (f g : Y₁ ⟶ Y₂) :
    (ihom K).map (f + g) = (ihom K).map f + (ihom K).map g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_ihom_map, Preadditive.comp_add, MonoidalClosed.uncurry_eq,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ← MonoidalClosed.uncurry_eq,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_ihom_map, MonoidalClosed.uncurry_ihom_map]

private theorem ihom_map_sum (K : C) {ι : Type*} (s : Finset ι) {Y₁ Y₂ : C}
    (f : ι → (Y₁ ⟶ Y₂)) : (ihom K).map (∑ i ∈ s, f i) = ∑ i ∈ s, (ihom K).map (f i) :=
  map_sum (AddMonoidHom.mk' (fun g : Y₁ ⟶ Y₂ ↦ (ihom K).map g) (ihom_map_add K)) f s

omit [MonoidalClosed C] in
private theorem whiskerLeft_sum (K : C) {ι : Type*} (s : Finset ι) {Y₁ Y₂ : C}
    (f : ι → (Y₁ ⟶ Y₂)) : K ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, K ◁ f i :=
  map_sum (AddMonoidHom.mk' (fun g : Y₁ ⟶ Y₂ ↦ K ◁ g)
    (fun a b ↦ MonoidalPreadditive.whiskerLeft_add (X := K) a b)) f s

theorem IsNuclearObject.biproduct {P : ObjectProperty C} {ι : Type*} [Finite ι] {f : ι → C}
    [HasBiproduct f] (hf : ∀ i : ι, IsNuclearObject P (f i)) : IsNuclearObject P (⨁ f) := by
  cases nonempty_fintype ι; intro K hPK
  have _ : ∀ i : ι, IsIso (dualTensorToIhom K (f i)) := fun i ↦ hf i K hPK
  let invMap : (ihom K).obj (⨁ f) ⟶ dualObj K ⊗ ⨁ f :=
    ∑ i : ι, (ihom K).map (biproduct.π f i) ≫ inv (dualTensorToIhom K (f i)) ≫
      dualObj K ◁ biproduct.ι f i
  have h1 (i : ι) : dualTensorToIhom K (⨁ f) ≫ (ihom K).map (biproduct.π f i) ≫
      inv (dualTensorToIhom K (f i)) ≫ dualObj K ◁ biproduct.ι f i =
      dualObj K ◁ (biproduct.π f i ≫ biproduct.ι f i) := by
    rw [← Category.assoc, ← whiskerLeft_comp_dualTensorToIhom, Category.assoc,
      IsIso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
  have h2 (i : ι) : (ihom K).map (biproduct.π f i) ≫ inv (dualTensorToIhom K (f i)) ≫
      dualObj K ◁ biproduct.ι f i ≫ dualTensorToIhom K (⨁ f) =
      (ihom K).map (biproduct.π f i ≫ biproduct.ι f i) := by
    rw [whiskerLeft_comp_dualTensorToIhom, IsIso.inv_hom_id_assoc, ← (ihom K).map_comp]
  exact ⟨⟨invMap,
    by simp only [invMap, Preadditive.comp_sum, h1, ← whiskerLeft_sum, biproduct.total,
      MonoidalCategory.whiskerLeft_id],
    by simp only [invMap, Preadditive.sum_comp, Category.assoc, h2, ← ihom_map_sum, biproduct.total,
      (ihom K).map_id]⟩⟩

theorem IsNuclearObject.biprod {P : ObjectProperty C} {Y₁ Y₂ : C} [HasBinaryBiproduct Y₁ Y₂]
    (h₁ : IsNuclearObject P Y₁) (h₂ : IsNuclearObject P Y₂) : IsNuclearObject P (Y₁ ⊞ Y₂) := by
  intro K hPK; have _ := h₁ K hPK; have _ := h₂ K hPK
  let invMap : (ihom K).obj (Y₁ ⊞ Y₂) ⟶ dualObj K ⊗ (Y₁ ⊞ Y₂) :=
    (ihom K).map biprod.fst ≫ inv (dualTensorToIhom K Y₁) ≫ dualObj K ◁ biprod.inl +
      (ihom K).map biprod.snd ≫ inv (dualTensorToIhom K Y₂) ≫ dualObj K ◁ biprod.inr
  have hL (Z : C) (π : Y₁ ⊞ Y₂ ⟶ Z) (ι : Z ⟶ Y₁ ⊞ Y₂) [IsIso (dualTensorToIhom K Z)] :
      dualTensorToIhom K (Y₁ ⊞ Y₂) ≫ (ihom K).map π ≫ inv (dualTensorToIhom K Z) ≫
        dualObj K ◁ ι = dualObj K ◁ (π ≫ ι) := by
    rw [← Category.assoc, ← whiskerLeft_comp_dualTensorToIhom, Category.assoc,
      IsIso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
  exact ⟨⟨invMap,
    by simp only [invMap, Preadditive.comp_add, hL Y₁ biprod.fst biprod.inl,
      hL Y₂ biprod.snd biprod.inr, ← MonoidalPreadditive.whiskerLeft_add, biprod.total,
      MonoidalCategory.whiskerLeft_id],
    by simp only [invMap, Preadditive.add_comp, Category.assoc, whiskerLeft_comp_dualTensorToIhom,
      IsIso.inv_hom_id_assoc, ← (ihom K).map_comp, ← ihom_map_add, biprod.total, (ihom K).map_id]⟩⟩

theorem IsNuclearObject.binProd {P : ObjectProperty C} {Y₁ Y₂ : C} [HasBinaryProduct Y₁ Y₂]
    (h₁ : IsNuclearObject P Y₁) (h₂ : IsNuclearObject P Y₂) : IsNuclearObject P (Y₁ ⨯ Y₂) :=
  let _ := HasBinaryBiproduct.of_hasBinaryProduct Y₁ Y₂
  .of_isIso (.biprod h₁ h₂) (biprod.isoProd Y₁ Y₂)

theorem IsNuclearObject.coproduct {P : ObjectProperty C} {α : Type w} {f : α → C}
    [HasFiniteCoproducts C] [HasCoproduct f]
    (hK : ∀ K : C, P K → PreservesFilteredColimitsOfSize.{w, w} (ihom K))
    (hf : ∀ a : α, IsNuclearObject P (f a)) : IsNuclearObject P (∐ f) := by
  let F : Finset (Discrete α) ⥤ C :=
    { obj := fun S ↦ ∐ fun x : S ↦ f x.1.as
      map := fun {S T} h ↦ Sigma.desc fun x : S ↦
        Sigma.ι (fun y : T ↦ f y.1.as) ⟨x.1, leOfHom h x.2⟩
      map_id := fun _ ↦ by apply Sigma.hom_ext; intro x; simp
      map_comp := fun _ _ ↦ by apply Sigma.hom_ext; intro x; simp }
  let c : Cocone F :=
    { pt := ∐ f
      ι := { app := fun S ↦ Sigma.desc fun x : S ↦ Sigma.ι f x.1.as
             naturality := fun _ _ _ ↦ by apply Sigma.hom_ext; intro x; simp [F] } }
  let sing (a : α) := Sigma.ι (fun x : ({Discrete.mk a} : Finset (Discrete α)) ↦ f x.1.as)
    ⟨Discrete.mk a, by simp⟩
  have hc : IsColimit c :=
    { desc := fun s ↦ Sigma.desc fun a ↦ sing a ≫ s.ι.app {Discrete.mk a}
      fac := fun s S ↦ by
        apply Sigma.hom_ext; intro ⟨⟨a⟩, ha⟩; dsimp [c]
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
        have hw := congrArg (sing a ≫ ·) (s.w (homOfLE (Finset.singleton_subset_iff.2 ha)))
        dsimp [F, sing] at hw; rw [Sigma.ι_comp_desc_assoc] at hw; exact hw.symm
      uniq := fun s m hm ↦ by
        apply Sigma.hom_ext; intro a; rw [Sigma.ι_comp_desc]
        have h1 := congrArg (sing a ≫ ·) (hm {Discrete.mk a})
        dsimp [c, sing] at h1; rw [Sigma.ι_comp_desc_assoc] at h1; exact h1 }
  have hStage (S : Finset (Discrete α)) : IsNuclearObject P (F.obj S) :=
    let _ := HasBiproduct.of_hasCoproduct (fun x : S ↦ f x.1.as)
    .of_isIso (.biproduct fun x : S ↦ hf x.1.as) (biproduct.isoCoproduct _)
  exact .colimit (fun K hPK ↦ have _ := hK K hPK; inferInstance) hStage hc

end PreadditiveNuclear

private def ihomTensorRightIsoHom (K Y Z : C) : (ihom K).obj Y ⊗ Z ⟶ (ihom K).obj (Y ⊗ Z) :=
  MonoidalClosed.curry ((α_ K ((ihom K).obj Y) Z).inv ≫ (ihom.ev K).app Y ▷ Z)

private theorem dualTensorToIhom_tensorRight (K Y Z : C) :
    (α_ (dualObj K) Y Z).hom ≫ dualTensorToIhom K (Y ⊗ Z) =
      (dualTensorToIhom K Y ▷ Z) ≫ ihomTensorRightIsoHom K Y Z := by
  apply MonoidalClosed.uncurry_injective
  simp only [MonoidalClosed.uncurry_natural_left, ihomTensorRightIsoHom,
    uncurry_dualTensorToIhom, MonoidalClosed.uncurry_curry]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    whiskerLeft_dualTensorToIhom_comp_ev]
  simp only [comp_whiskerRight]
  let e : K ⊗ dualObj K ⟶ 𝟙_ C := (ihom.ev K).app (𝟙_ C)
  have he : (e ▷ Y) ▷ Z = (α_ (K ⊗ dualObj K) Y Z).hom ≫ e ▷ (Y ⊗ Z) ≫ (α_ (𝟙_ C) Y Z).inv :=
    by rw [associator_inv_naturality_left, Iso.hom_inv_id_assoc]
  have hm1 : K ◁ (α_ (dualObj K) Y Z).hom ≫ (α_ K (dualObj K) (Y ⊗ Z)).inv =
      (α_ K (dualObj K ⊗ Y) Z).inv ≫ (α_ K (dualObj K) Y).inv ▷ Z ≫
        (α_ (K ⊗ dualObj K) Y Z).hom := by monoidal
  change K ◁ (α_ (dualObj K) Y Z).hom ≫ (α_ K (dualObj K) (Y ⊗ Z)).inv ≫
      e ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom =
      (α_ K (dualObj K ⊗ Y) Z).inv ≫ (α_ K (dualObj K) Y).inv ▷ Z ≫ (e ▷ Y) ▷ Z ≫ (λ_ Y).hom ▷ Z
  rw [reassoc_of% hm1, he, Category.assoc, Category.assoc,
    (by monoidal : (α_ (𝟙_ C) Y Z).inv ≫ (λ_ Y).hom ▷ Z = (λ_ (Y ⊗ Z)).hom)]

private def ihomTensorRightCollapse (K Y D Z : C) [ExactPairing D Z] :
    (ihom K).obj (Y ⊗ Z) ⊗ D ⟶ (ihom K).obj Y :=
  MonoidalClosed.curry ((α_ K ((ihom K).obj (Y ⊗ Z)) D).inv ≫
    (ihom.ev K).app (Y ⊗ Z) ▷ D ≫ (α_ Y Z D).hom ≫ Y ◁ ε_ D Z ≫ (ρ_ Y).hom)

private def ihomTensorRightIsoInv (K Y D Z : C) [ExactPairing D Z] :
    (ihom K).obj (Y ⊗ Z) ⟶ (ihom K).obj Y ⊗ Z :=
  (ρ_ ((ihom K).obj (Y ⊗ Z))).inv ≫ ((ihom K).obj (Y ⊗ Z) ◁ η_ D Z) ≫
    (α_ ((ihom K).obj (Y ⊗ Z)) D Z).inv ≫ (ihomTensorRightCollapse K Y D Z ▷ Z)

omit [MonoidalClosed C] in
private theorem ihomTensorRight_zig_aux (W D Z : C) [ExactPairing D Z] :
    (W ⊗ Z) ◁ η_ D Z ≫ (α_ (W ⊗ Z) D Z).inv ≫ (α_ W Z D).hom ▷ Z ≫
      (W ◁ ε_ D Z) ▷ Z ≫ (ρ_ W).hom ▷ Z = (ρ_ (W ⊗ Z)).hom := by
  have hZ := congrArg (W ◁ ·) (ExactPairing.coevaluation_evaluation D Z)
  simp only [MonoidalCategory.whiskerLeft_comp] at hZ
  have hp : (α_ (W ⊗ Z) D Z).inv ≫ (α_ W Z D).hom ▷ Z ≫ (W ◁ ε_ D Z) ▷ Z =
      (α_ W Z (D ⊗ Z)).hom ≫ W ◁ (α_ Z D Z).inv ≫ W ◁ ε_ D Z ▷ Z ≫ (α_ W (𝟙_ C) Z).inv := by
    rw [← Iso.hom_inv_id_assoc (α_ W (Z ⊗ D) Z) ((W ◁ ε_ D Z) ▷ Z),
      ← associator_inv_naturality_middle W (ε_ D Z) Z,
      reassoc_of% (by monoidal : (α_ (W ⊗ Z) D Z).inv ≫ (α_ W Z D).hom ▷ Z ≫
        (α_ W (Z ⊗ D) Z).hom = (α_ W Z (D ⊗ Z)).hom ≫ W ◁ (α_ Z D Z).inv)]
  rw [reassoc_of% hp, reassoc_of% (associator_naturality_right W Z (η_ D Z)), reassoc_of% hZ]
  monoidal

private theorem ihomTensorRightIsoHom_comp_inv (K Y D Z : C) [ExactPairing D Z] :
    ihomTensorRightIsoHom K Y Z ≫ ihomTensorRightIsoInv K Y D Z = 𝟙 ((ihom K).obj Y ⊗ Z) := by
  let A := (ihom K).obj Y; let eY : K ⊗ A ⟶ Y := (ihom.ev K).app Y
  have hcol : (ihomTensorRightIsoHom K Y Z ▷ D) ≫ ihomTensorRightCollapse K Y D Z =
      (α_ A Z D).hom ≫ (A ◁ ε_ D Z) ≫ (ρ_ A).hom := by
    apply MonoidalClosed.uncurry_injective
    dsimp [ihomTensorRightCollapse, ihomTensorRightIsoHom]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    simp only [comp_whiskerRight, Category.assoc]
    change (α_ K (A ⊗ Z) D).inv ≫ (α_ K A Z).inv ▷ D ≫ (eY ▷ Z) ▷ D ≫
        (α_ Y Z D).hom ≫ Y ◁ ε_ D Z ≫ (ρ_ Y).hom =
        K ◁ ((α_ A Z D).hom ≫ (A ◁ ε_ D Z) ≫ (ρ_ A).hom) ≫ eY
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_rightUnitor_assoc, reassoc_of% (by monoidal :
      (α_ K (A ⊗ Z) D).inv ≫ (α_ K A Z).inv ▷ D ≫ (α_ (K ⊗ A) Z D).hom =
      K ◁ (α_ A Z D).hom ≫ (α_ K A (Z ⊗ D)).inv), ← associator_inv_naturality_right_assoc]
  dsimp [ihomTensorRightIsoInv]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, hcol]
  simp only [comp_whiskerRight]; rw [ihomTensorRight_zig_aux A D Z, Iso.inv_hom_id]

private theorem ihomTensorRightIsoInv_comp_hom (K Y D Z : C) [ExactPairing D Z] :
    ihomTensorRightIsoInv K Y D Z ≫ ihomTensorRightIsoHom K Y Z = 𝟙 ((ihom K).obj (Y ⊗ Z)) := by
  let I := (ihom K).obj (Y ⊗ Z); let e : K ⊗ I ⟶ Y ⊗ Z := (ihom.ev K).app (Y ⊗ Z)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, ihomTensorRightIsoHom, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev]
  dsimp [ihomTensorRightIsoInv, ihomTensorRightCollapse]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  simp only [comp_whiskerRight]
  have h1 : K ◁ (α_ I D Z).inv ≫ (α_ K (I ⊗ D) Z).inv ≫ (α_ K I D).inv ▷ Z ≫ (e ▷ D) ▷ Z =
      (α_ K I (D ⊗ Z)).inv ≫ (e ▷ (D ⊗ Z)) ≫ (α_ (Y ⊗ Z) D Z).inv := by
    rw [reassoc_of% (by monoidal : K ◁ (α_ I D Z).inv ≫ (α_ K (I ⊗ D) Z).inv ≫
      (α_ K I D).inv ▷ Z = (α_ K I (D ⊗ Z)).inv ≫ (α_ (K ⊗ I) D Z).inv),
      associator_inv_naturality_left]
  rw [reassoc_of% h1, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    reassoc_of% (by monoidal : K ◁ (ρ_ I).inv ≫ (α_ K I (𝟙_ C)).inv = (ρ_ (K ⊗ I)).inv),
    ← rightUnitor_inv_naturality_assoc, ihomTensorRight_zig_aux Y D Z,
    Iso.inv_hom_id, Category.comp_id]

theorem IsNuclearObject.tensor_of_exactPairing_right {P : ObjectProperty C} {Y : C} (D : C)
    {Z : C} [ExactPairing D Z] (hY : IsNuclearObject P Y) : IsNuclearObject P (Y ⊗ Z) := by
  intro K hPK; have _ := hY K hPK
  have _ : IsIso (ihomTensorRightIsoHom K Y Z) :=
    ⟨⟨ihomTensorRightIsoInv K Y D Z, ihomTensorRightIsoHom_comp_inv K Y D Z,
      ihomTensorRightIsoInv_comp_hom K Y D Z⟩⟩
  rw [show dualTensorToIhom K (Y ⊗ Z) =
      (α_ (dualObj K) Y Z).inv ≫ (dualTensorToIhom K Y ▷ Z) ≫ ihomTensorRightIsoHom K Y Z by
    rw [← dualTensorToIhom_tensorRight, Iso.inv_hom_id_assoc]]
  infer_instance

theorem IsNuclearObject.tensor_of_isDualizable_right {P : ObjectProperty C} {Y Z : C}
    [HasLeftDual Z] (hY : IsNuclearObject P Y) : IsNuclearObject P (Y ⊗ Z) :=
  .tensor_of_exactPairing_right (ᘁZ) hY

theorem IsNuclearObject.tensor_of_exactPairing_left [BraidedCategory C] {P : ObjectProperty C}
    (D : C) {Z Y : C} [ExactPairing D Z] (hY : IsNuclearObject P Y) :
    IsNuclearObject P (Z ⊗ Y) :=
  .of_isIso (.tensor_of_exactPairing_right D hY) (β_ Y Z)

theorem IsNuclearObject.tensor_of_isDualizable_left [BraidedCategory C] {P : ObjectProperty C}
    {Z Y : C} [HasLeftDual Z] (hY : IsNuclearObject P Y) : IsNuclearObject P (Z ⊗ Y) :=
  .tensor_of_exactPairing_left (ᘁZ) hY

theorem IsNuclearObject.tensor_of_isBasicNuclearObject [BraidedCategory C]
    {P : ObjectProperty C} {Y₁ Y₂ : C} (hK : ∀ K : C, P K → PreservesColimitsOfShape ℕ (ihom K))
    (hY₁ : IsBasicNuclearObject Y₁) (hY₂ : IsBasicNuclearObject Y₂) :
    IsNuclearObject P (Y₁ ⊗ Y₂) :=
  .of_isBasicNuclearObject hK (hY₁.tensor hY₂)

theorem IsNuclearObject.tensor_of_isIndBasicNuclearObject [BraidedCategory C]
    {P : ObjectProperty C} {Y₁ Y₂ : C}
    (hK : ∀ K : C, P K → PreservesFilteredColimitsOfSize.{w, w} (ihom K))
    (hY₁ : IsIndBasicNuclearObject.{u, v, w} Y₁) (hY₂ : IsIndBasicNuclearObject.{u, v, w} Y₂) :
    IsNuclearObject P (Y₁ ⊗ Y₂) :=
  .of_isIndBasicNuclearObject hK (hY₁.tensor hY₂)

/-- Closure package for `P`-nuclear objects under retracts, colimits, limits, and tensors. -/
theorem nuclearObjects_colimitFiniteLimit_closed [BraidedCategory C] (P : ObjectProperty C) :
    (∀ {Y Z : C}, IsNuclearObject P Z → Retract Y Z → IsNuclearObject P Y) ∧
    (∀ {J : Type*} [Category* J] {F : J ⥤ C} {c : Cocone F},
      (∀ K : C, P K → PreservesColimitsOfShape J (ihom K)) →
      (∀ j : J, IsNuclearObject P (F.obj j)) → IsColimit c → IsNuclearObject P c.pt) ∧
    (∀ {L : Type*} [Category* L] {F : L ⥤ C} {c : Cone F},
      (∀ K : C, P K → PreservesLimitsOfShape L (tensorLeft (dualObj K))) →
      (∀ l : L, IsNuclearObject P (F.obj l)) → IsLimit c → IsNuclearObject P c.pt) ∧
    (∀ {Y Z : C} [HasLeftDual Z], IsNuclearObject P Y →
      IsNuclearObject P (Y ⊗ Z) ∧ IsNuclearObject P (Z ⊗ Y)) ∧
    (∀ {Y₁ Y₂ : C}, (∀ K : C, P K → PreservesColimitsOfShape ℕ (ihom K)) →
      IsBasicNuclearObject Y₁ → IsBasicNuclearObject Y₂ → IsNuclearObject P (Y₁ ⊗ Y₂)) :=
  ⟨fun hZ r ↦ .of_retract hZ r, fun hK hF hc ↦ .colimit hK hF hc,
   fun hK hF hc ↦ .limit hK hF hc,
   fun hY ↦ ⟨.tensor_of_isDualizable_right hY, .tensor_of_isDualizable_left hY⟩,
   fun hK h₁ h₂ ↦ .tensor_of_isBasicNuclearObject hK h₁ h₂⟩

theorem IsNuclearObject.of_unit (P : ObjectProperty C) : IsNuclearObject P (𝟙_ C) :=
  fun K _ ↦ by rw [dualTensorToIhom_unit_right]; infer_instance

theorem IsNuclearObject.of_isDualizable (P : ObjectProperty C) (Y : C) [HasLeftDual Y] :
    IsNuclearObject P Y :=
  .of_isIso ((IsNuclearObject.of_unit P).tensor_of_isDualizable_right) (λ_ Y)

end NuclearObjectsAndClosure

end DualAndTraceClass

section NuclearModuleWitnesses

private theorem not_moduleFinite_finsupp_nat (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Module.Finite R (ℕ →₀ R) := by
  intro _; obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ℕ →₀ R)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
  have hzero : ∀ x ∈ Submodule.span R (s : Set (ℕ →₀ R)), x n = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      by_contra h; exact hn (Finset.mem_biUnion.mpr ⟨y, hy, Finsupp.mem_support_iff.mpr h⟩)
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  simpa using hzero _ (by rw [hs]; trivial : Finsupp.single n (1 : R) ∈ Submodule.span R _)

/-- Finite free modules `ModuleCat.of R (Fin n → R)` are basic nuclear, `⊤`-nuclear, and have
all endomorphisms trace-class. -/
private theorem moduleCat_finFree_nuclear_witness (R : Type u) [CommRing R] (n : ℕ) :
    IsBasicNuclearObject (ModuleCat.of R (Fin n → R)) ∧
      IsNuclearObject (⊤ : ObjectProperty (ModuleCat.{u} R)) (ModuleCat.of R (Fin n → R)) ∧
      (∀ f : ModuleCat.of R (Fin n → R) ⟶ ModuleCat.of R (Fin n → R), IsTraceClassMorphism f) :=
  ⟨IsBasicNuclearObject.of_isDualizable _, IsNuclearObject.of_isDualizable _ _,
    fun f ↦ IsTraceClassMorphism.of_isDualizable_left f⟩

/-- Any trace-class witness for `𝟙 (ModuleCat.of R (Fin 2 → R))` has trace `2 • 𝟙 _`. -/
theorem moduleCat_finTwo_traceOfWitness (R : Type u) [CommRing R]
    (η : 𝟙_ (ModuleCat.{u} R) ⟶
      dualObj (ModuleCat.of R (Fin 2 → R)) ⊗ ModuleCat.of R (Fin 2 → R))
    (hη : η ≫ dualTensorToIhom (ModuleCat.of R (Fin 2 → R)) (ModuleCat.of R (Fin 2 → R)) =
      MonoidalClosed.curry' (𝟙 (ModuleCat.of R (Fin 2 → R)))) :
    traceOfWitness η = (2 : ℕ) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  let M : ModuleCat.{u} R := ModuleCat.of R (Fin 2 → R)
  let p (k : Fin 2) : M ⟶ 𝟙_ (ModuleCat.{u} R) :=
    ModuleCat.ofHom { toFun := fun v ↦ v k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let i (k : Fin 2) : 𝟙_ (ModuleCat.{u} R) ⟶ M :=
    ModuleCat.ofHom
      { toFun := fun r j ↦ if j = k then r else 0
        map_add' := fun _ _ ↦ funext fun j ↦ by by_cases hj : j = k <;> simp [hj]
        map_smul' := fun _ _ ↦ funext fun j ↦ by by_cases hj : j = k <;> simp [hj] }
  have hid : 𝟙 M = p 0 ≫ i 0 + p 1 ≫ i 1 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; ext k
    rcases k with ⟨_ | _ | _, hk⟩
    · change v 0 = (if (0 : Fin 2) = 0 then v 0 else 0) + (if (0 : Fin 2) = 1 then v 1 else 0)
      simp
    · change v 1 = (if (1 : Fin 2) = 0 then v 0 else 0) + (if (1 : Fin 2) = 1 then v 1 else 0)
      simp
    · omega
  have hpi (k : Fin 2) : i k ≫ p k = 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
    apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_; simp [p, i]
  have hadd (f g : M ⟶ M) :
      CategoryTheory.exactPairingTrace (HasLeftDual.exact (Y := M)) (f + g) =
        CategoryTheory.exactPairingTrace (HasLeftDual.exact (Y := M)) f +
          CategoryTheory.exactPairingTrace (HasLeftDual.exact (Y := M)) g := by
    simp [CategoryTheory.exactPairingTrace_def, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add]
  rw [traceOfWitness_eq_exactPairingTrace (p := HasLeftDual.exact (Y := M)) hη, hid, hadd,
    CategoryTheory.exactPairingTrace_comp_comm _ (inferInstance : ExactPairing (𝟙_ _) (𝟙_ _)),
    CategoryTheory.exactPairingTrace_comp_comm _ (inferInstance : ExactPairing (𝟙_ _) (𝟙_ _)),
    hpi 0, hpi 1, CategoryTheory.exactPairingTrace_id_unit, two_nsmul]

/-- When `2 ≠ 0` in `R`, any trace-class witness for `𝟙 (Fin 2 → R)` has nonzero trace. -/
theorem moduleCat_finTwo_traceOfWitness_ne_zero (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0)
    (η : 𝟙_ (ModuleCat.{u} R) ⟶
      dualObj (ModuleCat.of R (Fin 2 → R)) ⊗ ModuleCat.of R (Fin 2 → R))
    (hη : η ≫ dualTensorToIhom (ModuleCat.of R (Fin 2 → R)) (ModuleCat.of R (Fin 2 → R)) =
      MonoidalClosed.curry' (𝟙 (ModuleCat.of R (Fin 2 → R)))) :
    traceOfWitness η ≠ 0 := by
  rw [moduleCat_finTwo_traceOfWitness R η hη]; intro h0
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) ↦ f.hom (1 : R)) h0
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, nsmul_eq_mul, Nat.cast_ofNat, mul_apply_eq_comp,
    LinearMap.id_coe, id_eq, Module.End.ofNat_apply, mul_one, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h1
  exact h2 h1

/-- For nontrivial `R`, `ModuleCat.of R (ℕ →₀ R)` fails dual-tensor invertibility and is not
`⊤`-nuclear. -/
private theorem moduleCat_finsuppNat_not_nuclear_witness (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsIso (dualTensorToIhom (ModuleCat.of R (ℕ →₀ R)) (ModuleCat.of R (ℕ →₀ R))) ∧
      ¬ IsNuclearObject (⊤ : ObjectProperty (ModuleCat.{u} R)) (ModuleCat.of R (ℕ →₀ R)) := by
  let M : ModuleCat.{u} R := ModuleCat.of R (ℕ →₀ R)
  have hnot : ¬ IsIso (dualTensorToIhom M M) := by
    intro hIso
    have _ : IsIso ((TauCeti.dualTensorIhom M).app M) := by
      rw [← dualTensorToIhom_eq_tauCeti M M]; exact hIso
    let _ : ExactPairing (dualObj M) M := TauCeti.exactPairingOfIsIsoDualTensorIhom
    let _ : HasLeftDual M := HasLeftDual.mk (dualObj M)
    exact not_moduleFinite_finsupp_nat R (ModuleCat.finite_projective_of_hasLeftDual M).1
  exact ⟨hnot, fun hNuc ↦ hnot (hNuc M trivial)⟩

end NuclearModuleWitnesses

end PaperLib.Condensed.NuclearSolidGabrielUlmer
