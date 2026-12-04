/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TraceClass
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

/-!
# Categorical Nuclear Modules, Trace-Class Maps, and Sequential Colimits

This module develops Clausen–Scholze's categorical theory of dualizable objects and
`κ`-nuclear objects in a closed symmetric monoidal category, built under standard Lean axioms
on top of the canonical trace-class API (`CategoryTheory.MonoidalClosed.internalDual`,
`dualTensorComparison`, `IsTraceClass`, `IsTraceClassClassifier`, and `IsBasicNuclear`).

## Main definitions

* `PaperLib.Condensed.NuclearLiquidAccessible.realizeTraceClass`: realization map sending a
  global element `η : 𝟙_ C ⟶ internalDual X ⊗ Y` to the morphism `X ⟶ Y` it classifies.
* `PaperLib.Condensed.NuclearLiquidAccessible.IsDualizable`: dualizability predicate on objects
  of a monoidal category.
* `PaperLib.Condensed.NuclearLiquidAccessible.IsNuclearObject`: Clausen–Scholze `κ`-nuclearity
  via bijective realization for all `κ`-presentable test objects.
* `PaperLib.Condensed.NuclearLiquidAccessible.rapidDecayFactorialDiagram`,
  `PaperLib.Condensed.NuclearLiquidAccessible.intDoubleDiagram`: sequential diagrams in
  `ModuleCat.{0} ℤ` realizing a factorial rapid-decay colimit and `ℤ[1/2]`.

## Main results

* `PaperLib.Condensed.NuclearLiquidAccessible.isTraceClass_id_iff_isDualizable`: equivalence
  between dualizability of `X` and `IsTraceClass (𝟙 X)`.
* `PaperLib.Condensed.NuclearLiquidAccessible.isTraceClassMorphism_idealComp_tensorClosed`:
  two-sided ideal, tensor product, zero-object, dualizable-factor, and dual stability of
  `IsTraceClass`.
* `PaperLib.Condensed.NuclearLiquidAccessible.isNuclearObject_compactUnit_traceClass_iff`:
  unit-hom trace-class characterization of `κ`-nuclear objects, together with closure under
  retracts, biproducts, colimits, `κ`-filtered colimits, and preserved limits/products.
* `PaperLib.Condensed.NuclearLiquidAccessible.basicNuclear_sequentialTraceColimit_isNuclear`:
  `ℵ₀`-nuclearity of cofinally trace-class sequential colimits (and compatibility with
  `IsBasicNuclear`).
* `PaperLib.Condensed.NuclearLiquidAccessible.nuclearObject_dualizable_iff_compact`:
  equivalence between dualizable objects and `κ`-presentable `κ`-nuclear objects.

## References

* P. Scholze, *Lectures on Condensed Mathematics* (2019), Appendix to Lecture 7.
* P. Scholze, *Lectures on Analytic Geometry* (2026), arXiv:2605.03655, §10.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite
open scoped Cardinal

namespace PaperLib.Condensed.NuclearLiquidAccessible

universe w' w v' v u

section TraceClassRealization

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Realization of a global element `η : 𝟙_ C ⟶ internalDual X ⊗ Y` as a morphism `X ⟶ Y` via
`dualTensorComparison X Y`. -/
noncomputable def realizeTraceClass {X Y : C} (η : 𝟙_ C ⟶ internalDual X ⊗ Y) : X ⟶ Y :=
  MonoidalClosed.uncurry' (η ≫ dualTensorComparison X Y)

/-- Definitional unfolding of `realizeTraceClass`. -/
theorem realizeTraceClass_def {X Y : C} :
    (realizeTraceClass (X := X) (Y := Y)) =
      fun η ↦ MonoidalClosed.uncurry' (η ≫ dualTensorComparison X Y) := by rfl

/-- Characterization of `IsTraceClassClassifier` in terms of `realizeTraceClass`. -/
@[simp, grind =]
theorem isTraceClassClassifier_iff_realizeTraceClass {X Y : C} {f : X ⟶ Y}
    {η : 𝟙_ C ⟶ internalDual X ⊗ Y} :
    IsTraceClassClassifier f η ↔ realizeTraceClass η = f := by
  rw [isTraceClassClassifier_iff_curry', realizeTraceClass_def]
  constructor
  · intro h; exact MonoidalClosed.curry'_injective (by rw [MonoidalClosed.curry'_uncurry', h])
  · intro h; rw [← h, MonoidalClosed.curry'_uncurry']

/-- Every `η : 𝟙_ C ⟶ internalDual X ⊗ Y` classifies `realizeTraceClass η`. -/
theorem isTraceClassClassifier_realizeTraceClass {X Y : C}
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    IsTraceClassClassifier (realizeTraceClass η) η :=
  isTraceClassClassifier_iff_realizeTraceClass.mpr rfl

/-- Characterization of `IsTraceClass` via `realizeTraceClass`. -/
theorem isTraceClass_iff_exists_realizeTraceClass {X Y : C} (f : X ⟶ Y) :
    IsTraceClass f ↔ ∃ η : 𝟙_ C ⟶ internalDual X ⊗ Y, realizeTraceClass η = f := by
  simp only [isTraceClass_def, isTraceClassClassifier_iff_realizeTraceClass]

/-- Explicit uncurried formula for `realizeTraceClass`. -/
theorem realizeTraceClass_eq_uncurry {X Y : C} (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    realizeTraceClass η = (ρ_ X).inv ≫ X ◁ η ≫ (α_ X (internalDual X) Y).inv ≫
      ((ihom.ev X).app (𝟙_ C)) ▷ Y ≫ (λ_ Y).hom :=
  (isTraceClassClassifier_realizeTraceClass η).symm ▸ rfl

/-- Internal-hom transpose of `realizeTraceClass η`. -/
@[simp]
theorem curry'_realizeTraceClass {X Y : C} (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    MonoidalClosed.curry' (realizeTraceClass η) = η ≫ dualTensorComparison X Y := by
  rw [realizeTraceClass, MonoidalClosed.curry'_uncurry']

/-- Postcomposition compatibility for `realizeTraceClass`. -/
@[simp]
theorem realizeTraceClass_comp_right {X Y Z : C} (η : 𝟙_ C ⟶ internalDual X ⊗ Y) (h : Y ⟶ Z) :
    realizeTraceClass (η ≫ internalDual X ◁ h) = realizeTraceClass η ≫ h :=
  isTraceClassClassifier_iff_realizeTraceClass.mp
    ((isTraceClassClassifier_realizeTraceClass η).comp_right h)

/-- Precomposition compatibility for `realizeTraceClass`. -/
@[simp]
theorem realizeTraceClass_comp_left {W X Y : C} (k : W ⟶ X) (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    realizeTraceClass (η ≫ ((MonoidalClosed.pre k).app (𝟙_ C)) ▷ Y) = k ≫ realizeTraceClass η :=
  isTraceClassClassifier_iff_realizeTraceClass.mp
    ((isTraceClassClassifier_realizeTraceClass η).comp_left k)

/-- Crucial trace-class factorization lemma: evaluating a realized trace-class map `τ` on the
codomain of a trace-class lift `u` agrees with precomposing the dual component of `τ` with
`(MonoidalClosed.pre (realizeTraceClass u)).app (𝟙_ C)`. -/
theorem realizeTraceClass_whiskerLeft_realizeTraceClass {P D D' : C}
    (u : 𝟙_ C ⟶ internalDual P ⊗ D) (τ : 𝟙_ C ⟶ internalDual D ⊗ D') :
    u ≫ (internalDual P) ◁ (realizeTraceClass τ) =
      τ ≫ ((MonoidalClosed.pre (realizeTraceClass u)).app (𝟙_ C)) ▷ D' := by
  rw [realizeTraceClass_eq_uncurry τ,
    pre_app_unit_eq_of_classifier (isTraceClassClassifier_realizeTraceClass u)]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  have hL : u ≫ internalDual P ◁ ((ρ_ D).inv ≫ D ◁ τ) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ τ) ≫ (α_ (internalDual P) D (internalDual D ⊗ D')).hom := by
    have hm : internalDual P ◁ (ρ_ D).inv =
        (ρ_ (internalDual P ⊗ D)).inv ≫ (α_ (internalDual P) D (𝟙_ C)).hom := by monoidal
    rw [MonoidalCategory.whiskerLeft_comp, hm, Category.assoc,
      ← associator_naturality_right (internalDual P) D τ, ← Category.assoc u,
      rightUnitor_inv_naturality u, Category.assoc, unitors_inv_equal, tensorHom_def]
    simp only [Category.assoc]
  have hR : τ ≫ ((λ_ (internalDual D)).inv ≫ u ▷ internalDual D) ▷ D' =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ τ) ≫ (α_ (internalDual P ⊗ D) (internalDual D) D').inv := by
    have hm : (λ_ (internalDual D)).inv ▷ D' =
        (λ_ (internalDual D ⊗ D')).inv ≫ (α_ (𝟙_ C) (internalDual D) D').inv := by monoidal
    rw [comp_whiskerRight, hm, ← Category.assoc τ, ← Category.assoc τ, leftUnitor_inv_naturality,
      Category.assoc, Category.assoc, ← associator_inv_naturality_left, tensorHom_def']
    simp only [Category.assoc]
  have hmid : internalDual P ◁ (((ihom.ev D).app (𝟙_ C)) ▷ D') =
      (α_ (internalDual P) (D ⊗ internalDual D) D').inv ≫
        (internalDual P ◁ ((ihom.ev D).app (𝟙_ C))) ▷ D' ≫
        (α_ (internalDual P) (𝟙_ C) D').hom := by
    have h := associator_naturality_middle (internalDual P) ((ihom.ev D).app (𝟙_ C)) D'
    rw [← Iso.inv_hom_id_assoc (α_ (internalDual P) (D ⊗ internalDual D) D')
      (internalDual P ◁ (((ihom.ev D).app (𝟙_ C)) ▷ D'))]
    exact congrArg ((α_ (internalDual P) (D ⊗ internalDual D) D').inv ≫ ·) h.symm
  have hm1 : ∀ {Z : C} (k : (internalDual P ⊗ (D ⊗ internalDual D)) ⊗ D' ⟶ Z),
      (α_ (internalDual P) D (internalDual D ⊗ D')).hom ≫
          internalDual P ◁ (α_ D (internalDual D) D').inv ≫
          (α_ (internalDual P) (D ⊗ internalDual D) D').inv ≫ k =
        (α_ (internalDual P ⊗ D) (internalDual D) D').inv ≫
          (α_ (internalDual P) D (internalDual D)).hom ▷ D' ≫ k :=
    fun k ↦ by simp only [← Category.assoc]; congr 1; monoidal
  have hm2 : (α_ (internalDual P) (𝟙_ C) D').hom ≫ internalDual P ◁ (λ_ D').hom =
      (ρ_ (internalDual P)).hom ▷ D' := by monoidal
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [← Category.assoc (internalDual P ◁ (ρ_ D).inv), ← MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc u, hL, hmid]; simp only [Category.assoc]; rw [hm1, hm2]
  simp only [comp_whiskerRight]
  rw [← Category.assoc _ (α_ (internalDual P ⊗ D) (internalDual D) D').inv,
    ← Category.assoc (λ_ (𝟙_ C)).inv, ← hR]; simp only [Category.assoc, comp_whiskerRight]

/-- Every morphism out of a zero object is trace-class. -/
theorem isTraceClass_of_isZero_left {X Y : C} (hX : Limits.IsZero X) (f : X ⟶ Y) :
    IsTraceClass f := by
  obtain ⟨u⟩ := hX.unique_from (𝟙_ C); obtain ⟨v⟩ := hX.unique_to (internalDual X ⊗ Y)
  exact isTraceClass_iff_exists_realizeTraceClass f |>.mpr ⟨u.default ≫ v.default, hX.eq_of_src _ _⟩

/-- Every morphism into a zero object is trace-class. -/
theorem isTraceClass_of_isZero_right {X Y : C} (hY : Limits.IsZero Y) (f : X ⟶ Y) :
    IsTraceClass f := by
  obtain ⟨u⟩ := hY.unique_from (𝟙_ C); obtain ⟨v⟩ := hY.unique_to (internalDual X ⊗ Y)
  obtain ⟨_⟩ := hY.unique_from X
  exact isTraceClass_iff_exists_realizeTraceClass f |>.mpr ⟨u.default ≫ v.default,
    Subsingleton.elim _ _⟩

/-- Every morphism factoring through a zero object on either side is trace-class. -/
theorem isTraceClass_of_isZero {X Y : C}
    (hXY : Limits.IsZero X ∨ Limits.IsZero Y) (f : X ⟶ Y) : IsTraceClass f :=
  hXY.elim (fun hX ↦ isTraceClass_of_isZero_left hX f) (fun hY ↦ isTraceClass_of_isZero_right hY f)

section PreadditiveTraceClass

variable [Preadditive C] [MonoidalPreadditive C]

/-- Realization of the zero trace-class morphism is zero. -/
@[simp]
theorem realizeTraceClass_zero (X Y : C) :
    realizeTraceClass (0 : 𝟙_ C ⟶ internalDual X ⊗ Y) = 0 := by
  simp [realizeTraceClass_eq_uncurry]

/-- Additivity of `realizeTraceClass`. -/
@[simp]
theorem realizeTraceClass_add {X Y : C} (η₁ η₂ : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    realizeTraceClass (η₁ + η₂) = realizeTraceClass η₁ + realizeTraceClass η₂ := by
  simp [realizeTraceClass_eq_uncurry, Preadditive.comp_add, Preadditive.add_comp]

/-- Negation compatibility of `realizeTraceClass`. -/
@[simp]
theorem realizeTraceClass_neg {X Y : C} (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    realizeTraceClass (-η) = -realizeTraceClass η :=
  add_right_cancel (b := realizeTraceClass η) (by
    rw [← realizeTraceClass_add, neg_add_cancel, realizeTraceClass_zero, neg_add_cancel])

/-- Subtraction compatibility of `realizeTraceClass`. -/
@[simp]
theorem realizeTraceClass_sub {X Y : C} (η₁ η₂ : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    realizeTraceClass (η₁ - η₂) = realizeTraceClass η₁ - realizeTraceClass η₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, realizeTraceClass_add, realizeTraceClass_neg]

/-- The sum of two trace-class classifiers classifies the sum morphism. -/
theorem isTraceClassClassifier_add {X Y : C} {f₁ f₂ : X ⟶ Y}
    {η₁ η₂ : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (h₁ : IsTraceClassClassifier f₁ η₁) (h₂ : IsTraceClassClassifier f₂ η₂) :
    IsTraceClassClassifier (f₁ + f₂) (η₁ + η₂) := by
  rw [isTraceClassClassifier_iff_realizeTraceClass] at h₁ h₂ ⊢; rw [realizeTraceClass_add, h₁, h₂]

/-- Negating a trace-class classifier classifies the negated morphism. -/
theorem isTraceClassClassifier_neg {X Y : C} {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (h : IsTraceClassClassifier f η) : IsTraceClassClassifier (-f) (-η) := by
  rw [isTraceClassClassifier_iff_realizeTraceClass] at h ⊢; rw [realizeTraceClass_neg, h]

/-- Subtracting two trace-class classifiers classifies the difference morphism. -/
theorem isTraceClassClassifier_sub {X Y : C} {f₁ f₂ : X ⟶ Y}
    {η₁ η₂ : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (h₁ : IsTraceClassClassifier f₁ η₁) (h₂ : IsTraceClassClassifier f₂ η₂) :
    IsTraceClassClassifier (f₁ - f₂) (η₁ - η₂) := by
  rw [isTraceClassClassifier_iff_realizeTraceClass] at h₁ h₂ ⊢; rw [realizeTraceClass_sub, h₁, h₂]

/-- Trace-class morphisms are closed under addition. -/
theorem isTraceClass_add {X Y : C} {f₁ f₂ : X ⟶ Y}
    (hf₁ : IsTraceClass f₁) (hf₂ : IsTraceClass f₂) : IsTraceClass (f₁ + f₂) :=
  let ⟨η₁, h₁⟩ := hf₁; let ⟨η₂, h₂⟩ := hf₂; ⟨η₁ + η₂, isTraceClassClassifier_add h₁ h₂⟩

/-- Trace-class morphisms are closed under negation. -/
theorem isTraceClass_neg {X Y : C} {f : X ⟶ Y} (hf : IsTraceClass f) : IsTraceClass (-f) :=
  let ⟨η, h⟩ := hf; ⟨-η, isTraceClassClassifier_neg h⟩

/-- Trace-class morphisms are closed under subtraction. -/
theorem isTraceClass_sub {X Y : C} {f₁ f₂ : X ⟶ Y}
    (hf₁ : IsTraceClass f₁) (hf₂ : IsTraceClass f₂) : IsTraceClass (f₁ - f₂) :=
  let ⟨η₁, h₁⟩ := hf₁; let ⟨η₂, h₂⟩ := hf₂; ⟨η₁ - η₂, isTraceClassClassifier_sub h₁ h₂⟩

end PreadditiveTraceClass

section SymmetricTraceClass

variable [SymmetricCategory C]

/-- Tensor product realization formula using `dualTensorMul`. -/
theorem realizeTraceClass_tensorHom {X₁ Y₁ X₂ Y₂ : C}
    (η₁ : 𝟙_ C ⟶ internalDual X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ internalDual X₂ ⊗ Y₂) :
    realizeTraceClass ((λ_ (𝟙_ C)).inv ≫ (η₁ ⊗ₘ η₂) ≫
        tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
        dualTensorMul X₁ X₂ ▷ (Y₁ ⊗ Y₂)) =
      realizeTraceClass η₁ ⊗ₘ realizeTraceClass η₂ :=
  isTraceClassClassifier_iff_realizeTraceClass.mp
    ((isTraceClassClassifier_realizeTraceClass η₁).tensorHom
      (isTraceClassClassifier_realizeTraceClass η₂))

end SymmetricTraceClass

end TraceClassRealization

section DualizableBasic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `X` is dualizable if it admits a right (equivalently left) dual. -/
def IsDualizable (X : C) : Prop := Nonempty (HasRightDual X)

/-- Definitional unfolding of `IsDualizable`. -/
theorem isDualizable_def (X : C) : IsDualizable X = Nonempty (HasRightDual X) := by rfl

/-- Characterization of `IsDualizable`. -/
@[simp, grind =]
theorem isDualizable_iff (X : C) : IsDualizable X ↔ Nonempty (HasRightDual X) := Iff.rfl

/-- The tensor unit `𝟙_ C` is dualizable. -/
theorem isDualizable_unit : IsDualizable (𝟙_ C) := ⟨inferInstance⟩

/-- Dualizable objects are closed under tensor products. -/
theorem IsDualizable.tensor {X Y : C} (hX : IsDualizable X) (hY : IsDualizable Y) :
    IsDualizable (X ⊗ Y) :=
  let ⟨_⟩ := hX; let ⟨_⟩ := hY; ⟨hasRightDualTensor⟩

/-- Dualizable objects are closed under isomorphism. -/
theorem IsDualizable.of_iso {X Y : C} (hX : IsDualizable X) (e : X ≅ Y) : IsDualizable Y :=
  let ⟨_⟩ := hX; ⟨{ rightDual := Xᘁ, exact := exactPairingCongrLeft e.symm }⟩

/-- Dualizability is invariant under isomorphism. -/
theorem isDualizable_iff_of_iso {X Y : C} (e : X ≅ Y) : IsDualizable X ↔ IsDualizable Y :=
  ⟨fun hX ↦ hX.of_iso e, fun hY ↦ hY.of_iso e.symm⟩

end DualizableBasic

section Dualizable

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Equivalence between `IsDualizable X` and admitting a left dual. -/
theorem isDualizable_iff_nonempty_hasLeftDual (X : C) :
    IsDualizable X ↔ Nonempty (HasLeftDual X) :=
  ⟨fun ⟨_⟩ ↦ ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩,
    fun ⟨_⟩ ↦ ⟨BraidedCategory.hasRightDualOfHasLeftDual⟩⟩

variable [MonoidalClosed C]

/-- Exact pairing between `X` and `internalDual X` whenever `X` is dualizable. -/
theorem IsDualizable.exactPairing_internalDual {X : C} (hX : IsDualizable X) :
    Nonempty (ExactPairing X (internalDual X)) := by
  obtain ⟨_⟩ := (isDualizable_iff_nonempty_hasLeftDual X).mp hX
  have : ExactPairing (internalDual X) X := TauCeti.exactPairingIhomUnit (ᘁX) X
  exact ⟨BraidedCategory.exactPairing_swap (internalDual X) X⟩

/-- The internal dual `internalDual X` of a dualizable object `X` is dualizable. -/
theorem IsDualizable.isDualizable_internalDual {X : C} (hX : IsDualizable X) :
    IsDualizable (internalDual X) :=
  let ⟨_⟩ := hX.exactPairing_internalDual
  ⟨{ rightDual := X, exact := BraidedCategory.exactPairing_swap X (internalDual X) }⟩

private noncomputable def dualTensorComparisonInvAux (P X Y : C) [ExactPairing Y X] :
    (P ⟶[C] X) ⟶ internalDual P ⊗ X :=
  (ρ_ (P ⟶[C] X)).inv ≫ (P ⟶[C] X) ◁ η_ Y X ≫ (α_ (P ⟶[C] X) Y X).inv ≫
    (MonoidalClosed.curry
      ((α_ P (P ⟶[C] X) Y).inv ≫ ((ihom.ev P).app X) ▷ Y ≫ ε_ Y X)) ▷ X

omit [SymmetricCategory C] in
private lemma dualTensorComparisonInvAux_comp (P X Y : C) [ExactPairing Y X] :
    dualTensorComparisonInvAux P X Y ≫ dualTensorComparison P X = 𝟙 (P ⟶[C] X) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_dualTensorComparison_comp_ev, dualTensorComparisonInvAux]
  let K : P ⊗ (P ⟶[C] X) ⊗ Y ⟶ 𝟙_ C :=
    (α_ P (P ⟶[C] X) Y).inv ≫ ((ihom.ev P).app X) ▷ Y ≫ ε_ Y X
  let rhs : P ⊗ ((P ⟶[C] X) ⊗ Y) ⊗ X ⟶ X :=
    (α_ P ((P ⟶[C] X) ⊗ Y) X).inv ≫ (α_ P (P ⟶[C] X) Y).inv ▷ X ≫
      (((ihom.ev P).app X) ▷ Y) ▷ X ≫ (ε_ Y X) ▷ X ≫ (λ_ X).hom
  have hK' : P ◁ (MonoidalClosed.curry K ▷ X) ≫ (α_ P (internalDual P) X).inv ≫
      ((ihom.ev P).app (𝟙_ C)) ▷ X ≫ (λ_ X).hom = rhs := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_curry_ihom_ev_app]; simp only [K, rhs, comp_whiskerRight, Category.assoc]
  have ha1 : P ◁ ((P ⟶[C] X) ◁ η_ Y X) = (α_ P (P ⟶[C] X) (𝟙_ C)).inv ≫
      (P ⊗ (P ⟶[C] X)) ◁ η_ Y X ≫ (α_ P (P ⟶[C] X) (Y ⊗ X)).hom := by
    rw [← Iso.inv_hom_id_assoc (α_ P (P ⟶[C] X) (𝟙_ C)) (P ◁ ((P ⟶[C] X) ◁ η_ Y X)),
      ← associator_naturality_right]
  have ha2 : ∀ {Z : C} (k : (P ⊗ (P ⟶[C] X)) ⊗ 𝟙_ C ⟶ Z),
      P ◁ (ρ_ (P ⟶[C] X)).inv ≫ (α_ P (P ⟶[C] X) (𝟙_ C)).inv ≫ k =
        (ρ_ (P ⊗ (P ⟶[C] X))).inv ≫ k := fun k ↦ by rw [← Category.assoc]; congr 1; monoidal
  have ha3 : ∀ {Z : C} (k : ((P ⊗ (P ⟶[C] X)) ⊗ Y) ⊗ X ⟶ Z),
      (α_ P (P ⟶[C] X) (Y ⊗ X)).hom ≫ P ◁ (α_ (P ⟶[C] X) Y X).inv ≫
          (α_ P ((P ⟶[C] X) ⊗ Y) X).inv ≫ (α_ P (P ⟶[C] X) Y).inv ▷ X ≫ k =
        (α_ (P ⊗ (P ⟶[C] X)) Y X).inv ≫ k :=
          fun k ↦ by simp only [← Category.assoc]; congr 1; monoidal
  have hmid := congrArg (P ◁ (ρ_ (P ⟶[C] X)).inv ≫ P ◁ ((P ⟶[C] X) ◁ η_ Y X) ≫
    P ◁ (α_ (P ⟶[C] X) Y X).inv ≫ ·) hK'
  rw [hmid, ha1]; dsimp only [rhs]; simp only [Category.assoc]
  rw [ha2, ha3, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

omit [SymmetricCategory C] in
private lemma whiskerLeft_ev_rightUnitor {P Y : C} (k : Y ⟶ 𝟙_ C) :
    (P ⊗ internalDual P) ◁ k ≫ (ρ_ (P ⊗ internalDual P)).hom ≫ (ihom.ev P).app (𝟙_ C) =
      ((ihom.ev P).app (𝟙_ C)) ▷ Y ≫ (λ_ Y).hom ≫ k := by
  have hnat : ((ihom.ev P).app (𝟙_ C)) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom =
      (ρ_ (P ⊗ internalDual P)).hom ≫ (ihom.ev P).app (𝟙_ C) := rightUnitor_naturality _
  dsimp only [Functor.id_obj] at hnat ⊢
  rw [← hnat, whisker_exchange_assoc, ← unitors_equal, ← leftUnitor_naturality]

omit [SymmetricCategory C] in
private lemma comp_dualTensorComparisonInvAux (P X Y : C) [ExactPairing Y X] :
    dualTensorComparison P X ≫ dualTensorComparisonInvAux P X Y = 𝟙 (internalDual P ⊗ X) := by
  dsimp only [dualTensorComparisonInvAux]
  let K : P ⊗ (P ⟶[C] X) ⊗ Y ⟶ 𝟙_ C :=
    (α_ P (P ⟶[C] X) Y).inv ≫ ((ihom.ev P).app X) ▷ Y ≫ ε_ Y X
  have hmid : dualTensorComparison P X ▷ Y ≫ MonoidalClosed.curry K =
      (α_ (internalDual P) X Y).hom ≫ internalDual P ◁ ε_ Y X ≫ (ρ_ (internalDual P)).hom := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_dualTensorComparison_comp_ev]; dsimp only [K, Functor.id_obj]
    have hdual : P ◁ (internalDual P ◁ ε_ Y X) = (α_ P (internalDual P) (X ⊗ Y)).inv ≫
        (P ⊗ internalDual P) ◁ ε_ Y X ≫ (α_ P (internalDual P) (𝟙_ C)).hom := by
      have h := associator_naturality_right P (internalDual P) (ε_ Y X)
      rw [← Iso.inv_hom_id_assoc (α_ P (internalDual P) (X ⊗ Y))
        (P ◁ (internalDual P ◁ ε_ Y X)), ← h]
    have hm1 : ∀ {Z : C} (k : ((P ⊗ internalDual P) ⊗ X) ⊗ Y ⟶ Z),
        P ◁ (α_ (internalDual P) X Y).hom ≫ (α_ P (internalDual P) (X ⊗ Y)).inv ≫
            (α_ (P ⊗ internalDual P) X Y).inv ≫ k =
          (α_ P (internalDual P ⊗ X) Y).inv ≫ (α_ P (internalDual P) X).inv ▷ Y ≫ k :=
      fun k ↦ by simp only [← Category.assoc]; congr 1; monoidal
    have hm2 : ∀ {Z : C} (k : P ⊗ internalDual P ⟶ Z),
        (α_ P (internalDual P) (𝟙_ C)).hom ≫ P ◁ (ρ_ (internalDual P)).hom ≫ k =
          (ρ_ (P ⊗ internalDual P)).hom ≫ k := fun k ↦ by rw [← Category.assoc]; congr 1; monoidal
    have hm3 : ∀ {Z : C} (k : X ⊗ Y ⟶ Z),
        ((ihom.ev P).app (𝟙_ C)) ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom ≫ k =
        (α_ (P ⊗ internalDual P) X Y).inv ≫ (((ihom.ev P).app (𝟙_ C)) ▷ X) ▷ Y ≫
          (λ_ X).hom ▷ Y ≫ k := fun k ↦ by
      have h : ((ihom.ev P).app (𝟙_ C)) ▷ (X ⊗ Y) ≫ (α_ (𝟙_ C) X Y).inv =
          (α_ (P ⊗ internalDual P) X Y).inv ≫ (((ihom.ev P).app (𝟙_ C)) ▷ X) ▷ Y :=
        associator_inv_naturality_left ((ihom.ev P).app (𝟙_ C)) X Y
      have hm3' : (α_ (P ⊗ internalDual P) X Y).inv ≫ (((ihom.ev P).app (𝟙_ C)) ▷ X) ▷ Y ≫
          (λ_ X).hom ▷ Y = ((ihom.ev P).app (𝟙_ C)) ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
        rw [← Category.assoc, ← h, Category.assoc]; congr 1; monoidal
      rw [← Category.assoc _ _ k, ← hm3']; simp only [Category.assoc]
    symm; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hdual]; simp only [Category.assoc]; rw [hm2, whiskerLeft_ev_rightUnitor, hm3, hm1]
    simp only [comp_whiskerRight, Category.assoc]
  have hpush : dualTensorComparison P X ≫ (ρ_ (P ⟶[C] X)).inv ≫ (P ⟶[C] X) ◁ η_ Y X ≫
        (α_ (P ⟶[C] X) Y X).inv ≫ (MonoidalClosed.curry K) ▷ X =
      (ρ_ (internalDual P ⊗ X)).inv ≫ (internalDual P ⊗ X) ◁ η_ Y X ≫
        (α_ (internalDual P ⊗ X) Y X).inv ≫
        (dualTensorComparison P X ▷ Y ≫ MonoidalClosed.curry K) ▷ X := by
    rw [← Category.assoc (dualTensorComparison P X), rightUnitor_inv_naturality,
      Category.assoc (ρ_ (internalDual P ⊗ X)).inv, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, comp_whiskerRight]
  rw [hpush, hmid]
  have ha : (internalDual P ⊗ X) ◁ η_ Y X = (α_ (internalDual P) X (𝟙_ C)).hom ≫
      internalDual P ◁ (X ◁ η_ Y X) ≫ (α_ (internalDual P) X (Y ⊗ X)).inv := by
    rw [← Category.comp_id ((internalDual P ⊗ X) ◁ η_ Y X),
      ← Iso.hom_inv_id (α_ (internalDual P) X (Y ⊗ X)), ← Category.assoc,
      associator_naturality_right, Category.assoc]
  have hb : (internalDual P ◁ ε_ Y X) ▷ X = (α_ (internalDual P) (X ⊗ Y) X).hom ≫
      internalDual P ◁ ((ε_ Y X) ▷ X) ≫ (α_ (internalDual P) (𝟙_ C) X).inv := by
    rw [← Category.comp_id ((internalDual P ◁ ε_ Y X) ▷ X),
      ← Iso.hom_inv_id (α_ (internalDual P) (𝟙_ C) X), ← Category.assoc,
      associator_naturality_middle, Category.assoc]
  have hm1 : ∀ {Z : C} (k : internalDual P ⊗ (X ⊗ 𝟙_ C) ⟶ Z),
      (ρ_ (internalDual P ⊗ X)).inv ≫ (α_ (internalDual P) X (𝟙_ C)).hom ≫ k =
        internalDual P ◁ (ρ_ X).inv ≫ k := fun k ↦ by rw [← Category.assoc]; congr 1; monoidal
  have hm2 : ∀ {Z : C} (k : internalDual P ⊗ ((X ⊗ Y) ⊗ X) ⟶ Z),
      (α_ (internalDual P) X (Y ⊗ X)).inv ≫ (α_ (internalDual P ⊗ X) Y X).inv ≫
          (α_ (internalDual P) X Y).hom ▷ X ≫ (α_ (internalDual P) (X ⊗ Y) X).hom ≫ k =
        internalDual P ◁ (α_ X Y X).inv ≫ k :=
    fun k ↦ by simp only [← Category.assoc]; congr 1; monoidal
  have hm3 : (α_ (internalDual P) (𝟙_ C) X).inv ≫ (ρ_ (internalDual P)).hom ▷ X =
      internalDual P ◁ (λ_ X).hom := by monoidal
  rw [comp_whiskerRight, comp_whiskerRight, ha, hb]; simp only [Category.assoc]
  rw [hm1, hm2, hm3]; simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

/-- For every dualizable object `X` and every object `P`, `dualTensorComparison P X` is an
isomorphism. -/
theorem IsDualizable.isIso_dualTensorComparison (P : C) {X : C} (hX : IsDualizable X) :
    IsIso (dualTensorComparison P X) := by
  obtain ⟨_⟩ := hX; have _ : ExactPairing (Xᘁ) X := BraidedCategory.exactPairing_swap X (Xᘁ)
  exact ⟨⟨dualTensorComparisonInvAux P X (Xᘁ),
    comp_dualTensorComparisonInvAux P X (Xᘁ), dualTensorComparisonInvAux_comp P X (Xᘁ)⟩⟩

/-- For every dualizable object `P` and every object `X`, `dualTensorComparison P X` is an
isomorphism. -/
theorem IsDualizable.isIso_dualTensorComparison_left {P : C} (hP : IsDualizable P) (X : C) :
    IsIso (dualTensorComparison P X) := by
  obtain ⟨_⟩ := (isDualizable_iff_nonempty_hasLeftDual P).mp hP
  have _ : IsIso (TauCeti.dualTensorIhom P) := TauCeti.isIso_dualTensorIhom_of_exactPairing (ᘁP)
  rw [dualTensorComparison_def]; infer_instance

/-- An object `X` is dualizable if and only if its identity morphism is trace-class. -/
theorem isTraceClass_id_iff_isDualizable (X : C) :
    IsTraceClass (𝟙 X) ↔ IsDualizable X := by
  refine ⟨fun h ↦ ?_, fun ⟨_⟩ ↦ ?_⟩
  · rw [isTraceClass_iff_exists_curry', MonoidalClosed.curry'_id] at h
    obtain ⟨η, hη⟩ := h; rw [dualTensorComparison_def] at hη
    have _ : ExactPairing (internalDual X) X := TauCeti.exactPairingOfDualTensorIhom η hη.symm
    exact ⟨{ rightDual := internalDual X
             exact := BraidedCategory.exactPairing_swap (internalDual X) X }⟩
  · have _ : ExactPairing (Xᘁ) X := BraidedCategory.exactPairing_swap X (Xᘁ)
    exact IsTraceClass.id_of_exactPairing (Xᘁ) X

/-- Every morphism out of a dualizable object is trace-class. -/
theorem IsDualizable.isTraceClass_of_domain {X Y : C}
    (hX : IsDualizable X) (f : X ⟶ Y) : IsTraceClass f := by
  obtain ⟨_⟩ := hX; have _ : ExactPairing (Xᘁ) X := BraidedCategory.exactPairing_swap X (Xᘁ)
  exact IsTraceClass.of_exactPairing (Xᘁ) f

/-- Every morphism into a dualizable object is trace-class. -/
theorem IsDualizable.isTraceClass_of_codomain {X Y : C}
    (hY : IsDualizable Y) (f : X ⟶ Y) : IsTraceClass f := by
  simpa only [Category.comp_id] using ((isTraceClass_id_iff_isDualizable Y).mpr hY).comp_left f

/-- Retracts of dualizable objects are dualizable. -/
theorem IsDualizable.of_retract {X Y : C} (hX : IsDualizable X)
    (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y) : IsDualizable Y := by
  rw [← isTraceClass_id_iff_isDualizable]
  simpa only [Category.id_comp, hir] using
    (((isTraceClass_id_iff_isDualizable X).mpr hX).comp_right r).comp_left i

/-- Zero objects are dualizable. -/
theorem IsDualizable.of_isZero {X : C} (hX : Limits.IsZero X) : IsDualizable X :=
  (isTraceClass_id_iff_isDualizable X).mp (isTraceClass_of_isZero_left hX (𝟙 X))

/-- Dualizable objects are closed under binary biproducts in a preadditive closed symmetric
monoidal category. -/
theorem IsDualizable.biprod [Preadditive C] [MonoidalPreadditive C]
    {X Y : C} [Limits.HasBinaryBiproduct X Y] (hX : IsDualizable X) (hY : IsDualizable Y) :
    IsDualizable (X ⊞ Y) := by
  rw [← isTraceClass_id_iff_isDualizable, ← biprod.total]
  exact isTraceClass_add
    (by simpa only [Category.id_comp] using
      ((hX.isTraceClass_of_domain (𝟙 X)).comp_right biprod.inl).comp_left biprod.fst)
    (by simpa only [Category.id_comp] using
      ((hY.isTraceClass_of_domain (𝟙 Y)).comp_right biprod.inr).comp_left biprod.snd)

/-- Two-sided ideal, tensor product, zero-object, dualizable-factor, and dual stability of
`CategoryTheory.MonoidalClosed.IsTraceClass` in any closed symmetric monoidal category. -/
theorem isTraceClassMorphism_idealComp_tensorClosed :
    (∀ {W X Y Z : C} (k : W ⟶ X) {f : X ⟶ Y} (h : Y ⟶ Z),
      IsTraceClass f → IsTraceClass (k ≫ f ≫ h)) ∧
    (∀ {X₁ Y₁ X₂ Y₂ : C} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂},
      IsTraceClass f₁ → IsTraceClass f₂ → IsTraceClass (f₁ ⊗ₘ f₂)) ∧
    (∀ {X Y : C} (f : X ⟶ Y),
      (Limits.IsZero X ∨ Limits.IsZero Y) → IsTraceClass f) ∧
    (∀ {X Y : C} (f : X ⟶ Y),
      (IsDualizable X ∨ IsDualizable Y) → IsTraceClass f) ∧
    (∀ {X Y : C} {f : X ⟶ Y},
      IsTraceClass f → IsTraceClass ((MonoidalClosed.pre f).app (𝟙_ C))) :=
  ⟨fun k _ h hf ↦ (hf.comp_right h).comp_left k, fun hf₁ hf₂ ↦ hf₁.tensorHom hf₂,
    fun f hXY ↦ isTraceClass_of_isZero hXY f,
    fun f hXY ↦ hXY.elim (fun hX ↦ hX.isTraceClass_of_domain f)
      (fun hY ↦ hY.isTraceClass_of_codomain f),
    fun hf ↦ hf.dual⟩

/-- Additive two-sided ideal, tensor product, and dual stability of
`CategoryTheory.MonoidalClosed.IsTraceClass` in a closed preadditive symmetric monoidal category.
-/
theorem isTraceClassMorphism_addIdeal_tensorClosed [Preadditive C] [MonoidalPreadditive C] :
    (∀ X Y : C, IsTraceClass (0 : X ⟶ Y)) ∧
    (∀ {X Y : C} {f₁ f₂ : X ⟶ Y},
      IsTraceClass f₁ → IsTraceClass f₂ → IsTraceClass (f₁ + f₂)) ∧
    (∀ {X Y : C} {f : X ⟶ Y}, IsTraceClass f → IsTraceClass (-f)) ∧
    (∀ {W X Y Z : C} (k : W ⟶ X) {f : X ⟶ Y} (h : Y ⟶ Z),
      IsTraceClass f → IsTraceClass (k ≫ f ≫ h)) ∧
    (∀ {X₁ Y₁ X₂ Y₂ : C} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂},
      IsTraceClass f₁ → IsTraceClass f₂ → IsTraceClass (f₁ ⊗ₘ f₂)) ∧
    (∀ {X Y : C} {f : X ⟶ Y},
      IsTraceClass f → IsTraceClass ((MonoidalClosed.pre f).app (𝟙_ C))) :=
  ⟨fun _ _ ↦ IsTraceClass.zero, fun h₁ h₂ ↦ isTraceClass_add h₁ h₂, fun h ↦ isTraceClass_neg h,
    fun k _ h hf ↦ (hf.comp_right h).comp_left k, fun hf₁ hf₂ ↦ hf₁.tensorHom hf₂,
    fun hf ↦ hf.dual⟩

end Dualizable

section NuclearObjectsBasic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- An object `X : C` is `κ`-nuclear if for every `κ`-presentable object `P`, the realization map
`realizeTraceClass : (𝟙_ C ⟶ internalDual P ⊗ X) → (P ⟶ X)` is a bijection. -/
def IsNuclearObject (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) : Prop :=
  ∀ P : C, IsCardinalPresentable.{w} P κ →
    Function.Bijective (realizeTraceClass (X := P) (Y := X))

/-- Definitional unfolding of `IsNuclearObject`. -/
theorem isNuclearObject_def (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) :
    IsNuclearObject κ X = (∀ P : C, IsCardinalPresentable.{w} P κ →
      Function.Bijective (realizeTraceClass (X := P) (Y := X))) := by rfl

/-- Characterization of `IsNuclearObject`. -/
theorem isNuclearObject_iff (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) :
    IsNuclearObject κ X ↔ ∀ P : C, IsCardinalPresentable.{w} P κ →
      Function.Bijective (realizeTraceClass (X := P) (Y := X)) := Iff.rfl

/-- Characterization of `κ`-nuclear objects via unique trace-class classifiers from the unit
object for every `κ`-compact object `P` across both `IsTraceClassClassifier` and
`dualTensorComparison`. -/
theorem isNuclearObject_compactUnit_traceClass_iff
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C) :
    IsNuclearObject κ X ↔
      ∀ P : C, IsCardinalPresentable.{w} P κ →
        (∀ f : P ⟶ X, ∃! η : 𝟙_ C ⟶ internalDual P ⊗ X, IsTraceClassClassifier f η) ∧
        (∀ h : 𝟙_ C ⟶ (P ⟶[C] X),
          ∃! η : 𝟙_ C ⟶ internalDual P ⊗ X, η ≫ dualTensorComparison P X = h) := by
  refine ⟨fun hX P hP ↦ ⟨fun f ↦ ?_, fun h ↦ ?_⟩,
    fun h P hP ↦ (Function.bijective_iff_existsUnique _).mpr ?_⟩
  · simpa only [isTraceClassClassifier_iff_realizeTraceClass] using (hX P hP).existsUnique f
  · obtain ⟨η, hη, huniq⟩ := (hX P hP).existsUnique (MonoidalClosed.uncurry' h)
    refine ⟨η, MonoidalClosed.uncurry'_injective (by simpa [realizeTraceClass] using hη),
      fun η' hη' ↦ huniq η' ?_⟩
    change MonoidalClosed.uncurry' (η' ≫ dualTensorComparison P X) = MonoidalClosed.uncurry' h
    rw [hη']
  · simpa only [← isTraceClassClassifier_iff_realizeTraceClass] using (h P hP).1

/-- Every `κ`-nuclear object is nuclear relative to `κ`-presentable objects in the sense of
`CategoryTheory.MonoidalClosed.IsNuclear`. -/
theorem IsNuclearObject.isNuclear {κ : Cardinal.{w}} [Fact κ.IsRegular] {X : C}
    (hX : IsNuclearObject κ X) :
    CategoryTheory.MonoidalClosed.IsNuclear (fun P ↦ IsCardinalPresentable.{w} P κ) X :=
  fun P hP f ↦ let ⟨η, hη, _⟩ := (hX P hP).existsUnique f
    ⟨η, isTraceClassClassifier_iff_realizeTraceClass.mpr hη⟩

/-- If `dualTensorComparison P X` is an isomorphism for every `κ`-presentable object `P`, then
`X` is `κ`-nuclear. -/
theorem IsNuclearObject.of_isIso_dualTensorComparison
    (κ : Cardinal.{w}) [Fact κ.IsRegular] {X : C}
    (hiso : ∀ P : C, IsCardinalPresentable.{w} P κ → IsIso (dualTensorComparison P X)) :
    IsNuclearObject κ X := fun P hP ↦ by
  have _ := hiso P hP
  exact MonoidalClosed.curryHomEquiv'.symm.bijective.comp <|
    Function.bijective_iff_has_inverse.mpr
      ⟨fun h ↦ h ≫ inv (dualTensorComparison P X), fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Monotonicity of `IsNuclearObject` in the regularity cardinal (contravariant in `κ`). -/
theorem IsNuclearObject.of_le {κ κ' : Cardinal.{w}} [Fact κ.IsRegular] [Fact κ'.IsRegular]
    (hκ : κ ≤ κ') {X : C} (hX : IsNuclearObject κ' X) : IsNuclearObject κ X :=
  fun P _ ↦ hX P (isCardinalPresentable_of_le P hκ)

/-- Nuclear objects are closed under retracts. -/
theorem isNuclearObject_retract (κ : Cardinal.{w}) [Fact κ.IsRegular] {X Y : C}
    (hX : IsNuclearObject κ X) (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y) :
    IsNuclearObject κ Y := fun P hP ↦ ⟨fun η₁ η₂ hη ↦ by
  have hη' : realizeTraceClass (η₁ ≫ internalDual P ◁ i) =
      realizeTraceClass (η₂ ≫ internalDual P ◁ i) := by
    rw [realizeTraceClass_comp_right, realizeTraceClass_comp_right, hη]
  simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hir,
    MonoidalCategory.whiskerLeft_id, Category.comp_id] using
    congrArg (· ≫ internalDual P ◁ r) ((hX P hP).1 hη'), fun f ↦ by
  obtain ⟨h, hh⟩ := (hX P hP).2 (f ≫ i)
  exact ⟨h ≫ internalDual P ◁ r,
    by rw [realizeTraceClass_comp_right, hh, Category.assoc, hir, Category.comp_id]⟩⟩

/-- Nuclearity is invariant under isomorphism. -/
theorem isNuclearObject_of_iso (κ : Cardinal.{w}) [Fact κ.IsRegular] {X Y : C}
    (hX : IsNuclearObject κ X) (e : X ≅ Y) : IsNuclearObject κ Y :=
  isNuclearObject_retract κ hX e.inv e.hom e.inv_hom_id

/-- Nuclear objects are closed under binary biproducts in a preadditive closed monoidal
category. -/
theorem isNuclearObject_biprod (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [Preadditive C] [MonoidalPreadditive C] {X Y : C} [Limits.HasBinaryBiproduct X Y]
    (hX : IsNuclearObject κ X) (hY : IsNuclearObject κ Y) :
    IsNuclearObject κ (X ⊞ Y) := fun P hP ↦ ⟨fun η₁ η₂ hη ↦ by
  have hfst : η₁ ≫ internalDual P ◁ biprod.fst = η₂ ≫ internalDual P ◁ biprod.fst :=
    (hX P hP).1 (by rw [realizeTraceClass_comp_right, realizeTraceClass_comp_right, hη])
  have hsnd : η₁ ≫ internalDual P ◁ biprod.snd = η₂ ≫ internalDual P ◁ biprod.snd :=
    (hY P hP).1 (by rw [realizeTraceClass_comp_right, realizeTraceClass_comp_right, hη])
  have htot : internalDual P ◁ biprod.fst ≫ internalDual P ◁ biprod.inl +
      internalDual P ◁ biprod.snd ≫ internalDual P ◁ biprod.inr =
      𝟙 (internalDual P ⊗ (X ⊞ Y)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, MonoidalCategory.whiskerLeft_id]
  rw [← Category.comp_id η₁, ← htot, Preadditive.comp_add, ← Category.assoc, hfst,
    ← Category.assoc, hsnd, Category.assoc, Category.assoc, ← Preadditive.comp_add, htot,
    Category.comp_id], fun f ↦ by
  obtain ⟨η₁, hη₁⟩ := (hX P hP).2 (f ≫ biprod.fst)
  obtain ⟨η₂, hη₂⟩ := (hY P hP).2 (f ≫ biprod.snd)
  exact ⟨η₁ ≫ internalDual P ◁ biprod.inl + η₂ ≫ internalDual P ◁ biprod.inr, by
    rw [realizeTraceClass_add, realizeTraceClass_comp_right, realizeTraceClass_comp_right,
      hη₁, hη₂, Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
      Category.comp_id]⟩⟩

private noncomputable def traceClassNatIso {J : Type w'} [Category.{v'} J] (D : J ⥤ C)
    (P : C) (hD : ∀ j, Function.Bijective (realizeTraceClass (X := P) (Y := D.obj j))) :
    (D ⋙ MonoidalCategory.tensorLeft (internalDual P) ⋙ coyoneda.obj (Opposite.op (𝟙_ C))) ≅
      (D ⋙ coyoneda.obj (Opposite.op P)) :=
  have : ∀ j, IsIso (TypeCat.ofHom (realizeTraceClass (X := P) (Y := D.obj j))) :=
    fun j ↦ (bijective_iff_isIso_ofHom _).mp (hD j)
  NatIso.ofComponents (fun j ↦ asIso (TypeCat.ofHom (realizeTraceClass (X := P) (Y := D.obj j))))
    fun {j j'} u ↦ by ext η; exact realizeTraceClass_comp_right η (D.map u)

private lemma bijective_realizeTraceClass_of_colimit
    {J : Type w'} [Category.{v'} J] {D : J ⥤ C} {c : Limits.Cocone D} (hc : Limits.IsColimit c)
    (P : C) (hD : ∀ j, Function.Bijective (realizeTraceClass (X := P) (Y := D.obj j)))
    (hP_pres : Limits.PreservesColimit D (coyoneda.obj (Opposite.op P)))
    (hUnit_pres : Limits.PreservesColimit (D ⋙ MonoidalCategory.tensorLeft (internalDual P))
      (coyoneda.obj (Opposite.op (𝟙_ C)))) :
    Function.Bijective (realizeTraceClass (X := P) (Y := c.pt)) := by
  let e := traceClassNatIso D P hD
  let _ := (ihom.adjunction (internalDual P)).isLeftAdjoint
  have hc₁ : IsColimit ((coyoneda.obj (Opposite.op (𝟙_ C))).mapCocone
      ((MonoidalCategory.tensorLeft (internalDual P)).mapCocone c)) :=
    isColimitOfPreserves _ (isColimitOfPreserves (MonoidalCategory.tensorLeft (internalDual P)) hc)
  have hc₂' : IsColimit
      ((Cocone.precompose e.hom).obj ((coyoneda.obj (Opposite.op P)).mapCocone c)) :=
    (IsColimit.precomposeHomEquiv e _).symm (isColimitOfPreserves (coyoneda.obj (Opposite.op P)) hc)
  have hmap : TypeCat.ofHom (realizeTraceClass (X := P) (Y := c.pt)) =
      (hc₁.coconePointUniqueUpToIso hc₂').hom := by
    apply hc₁.hom_ext; intro j; rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    ext η; exact realizeTraceClass_comp_right η (c.ι.app j)
  exact (bijective_iff_isIso_ofHom _).mpr (by rw [hmap]; infer_instance)

/-- Colimits of `κ`-nuclear objects preserved by `Hom(P, -)` and
`Hom(𝟙_ C, internalDual P ⊗ -)` for all `κ`-compact objects `P` remain `κ`-nuclear. -/
theorem isNuclearObject_colimit_of_preserves
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {J : Type w'} [Category.{v'} J] {D : J ⥤ C} {c : Limits.Cocone D} (hc : Limits.IsColimit c)
    (hD : ∀ j, IsNuclearObject κ (D.obj j))
    (hP_pres : ∀ P : C, IsCardinalPresentable.{w} P κ →
      Limits.PreservesColimit D (coyoneda.obj (Opposite.op P)))
    (hUnit_pres : ∀ P : C, IsCardinalPresentable.{w} P κ →
      Limits.PreservesColimit (D ⋙ MonoidalCategory.tensorLeft (internalDual P))
        (coyoneda.obj (Opposite.op (𝟙_ C)))) :
    IsNuclearObject κ c.pt := fun P hP ↦
  bijective_realizeTraceClass_of_colimit hc P (fun j ↦ hD j P hP) (hP_pres P hP) (hUnit_pres P hP)

/-- Closure of `κ`-nuclear objects under `κ`-filtered colimits whenever `𝟙_ C` is
`κ`-presentable. -/
theorem isNuclearObject_cardinalFilteredColimit
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalPresentable.{w} (𝟙_ C) κ]
    {J : Type w'} [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    {D : J ⥤ C} {c : Limits.Cocone D} (hc : Limits.IsColimit c)
    (hD : ∀ j, IsNuclearObject κ (D.obj j)) :
    IsNuclearObject κ c.pt :=
  isNuclearObject_colimit_of_preserves κ hc hD
    (fun P hP ↦ by
      have _ := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall P κ J
      infer_instance)
    (fun _ _ ↦ by
      have _ := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall (𝟙_ C) κ J
      infer_instance)

/-- Limits of `κ`-nuclear objects preserved by `internalDual P ⊗ -` for every `κ`-presentable
object `P` remain `κ`-nuclear. -/
theorem isNuclearObject_limit_of_preserves
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {J : Type w'} [Category.{v'} J] {D : J ⥤ C} {c : Limits.Cone D} (hc : Limits.IsLimit c)
    (hD : ∀ j, IsNuclearObject κ (D.obj j))
    (hPres : ∀ P : C, IsCardinalPresentable.{w} P κ →
      Limits.PreservesLimit D (MonoidalCategory.tensorLeft (internalDual P))) :
    IsNuclearObject κ c.pt := fun P hP ↦ by
  let e := traceClassNatIso D P fun j ↦ hD j P hP
  have _ := hPres P hP
  have hc₁ : IsLimit ((coyoneda.obj (Opposite.op (𝟙_ C))).mapCone
      ((MonoidalCategory.tensorLeft (internalDual P)).mapCone c)) :=
    isLimitOfPreserves _ (isLimitOfPreserves (MonoidalCategory.tensorLeft (internalDual P)) hc)
  have hc₁' : IsLimit ((Cone.postcompose e.inv).obj ((coyoneda.obj (Opposite.op P)).mapCone c)) :=
    (IsLimit.postcomposeInvEquiv e _).symm (isLimitOfPreserves (coyoneda.obj (Opposite.op P)) hc)
  have hmap : TypeCat.ofHom (realizeTraceClass (X := P) (Y := c.pt)) =
      (hc₁.conePointUniqueUpToIso hc₁').hom := by
    apply hc₁'.hom_ext; intro j; rw [IsLimit.conePointUniqueUpToIso_hom_comp]; ext η
    change (e.inv.app j) ((realizeTraceClass η) ≫ c.π.app j) = η ≫ internalDual P ◁ c.π.app j
    rw [← realizeTraceClass_comp_right η (c.π.app j)]
    change (e.hom.app j ≫ e.inv.app j) (η ≫ internalDual P ◁ c.π.app j) = _
    rw [e.hom_inv_id_app]; rfl
  exact (bijective_iff_isIso_ofHom _).mpr (by rw [hmap]; infer_instance)

/-- Products of `κ`-nuclear objects preserved by `internalDual P ⊗ -` for every `κ`-presentable
object `P` remain `κ`-nuclear. -/
theorem isNuclearObject_pi_of_preservesLimits
    (κ : Cardinal.{w}) [Fact κ.IsRegular] {ι : Type w'} {F : ι → C} [Limits.HasProduct F]
    (hF : ∀ i, IsNuclearObject κ (F i))
    (hPres : ∀ P : C, IsCardinalPresentable.{w} P κ →
      Limits.PreservesLimitsOfShape (Discrete ι) (MonoidalCategory.tensorLeft (internalDual P))) :
    IsNuclearObject κ (∏ᶜ F) :=
  isNuclearObject_limit_of_preserves κ (limit.isLimit (Discrete.functor F)) (fun ⟨i⟩ ↦ hF i)
    fun P hP ↦ by have _ := hPres P hP; infer_instance

/-- Finite products of `κ`-nuclear objects in a preadditive closed monoidal category with finite
biproducts remain `κ`-nuclear. -/
theorem isNuclearObject_pi_of_finite_preadditive
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [Preadditive C] [MonoidalPreadditive C] [Limits.HasFiniteBiproducts C]
    {ι : Type w'} [Finite ι] {F : ι → C}
    (hF : ∀ i, IsNuclearObject κ (F i)) : IsNuclearObject κ (∏ᶜ F) :=
  isNuclearObject_pi_of_preservesLimits κ hF fun P _ ↦ by
    have _ : Finite (Shrink.{0} ι) := Finite.of_equiv ι (equivShrink.{0} ι)
    have _ := preservesProductsOfShape_of_preservesBiproductsOfShape
      (MonoidalCategory.tensorLeft (internalDual P)) (J := Shrink.{0} ι)
    exact preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{0} ι).symm)
      (MonoidalCategory.tensorLeft (internalDual P))

end NuclearObjectsBasic

section NuclearObjectsSymm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- A `κ`-presentable object is `κ`-nuclear if and only if its identity morphism is trace-class. -/
theorem isNuclearObject_iff_isTraceClass_id
    {κ : Cardinal.{w}} [Fact κ.IsRegular] {X : C} (hX : IsCardinalPresentable.{w} X κ) :
    IsNuclearObject κ X ↔ IsTraceClass (𝟙 X) :=
  ⟨fun hnuc ↦ (hnuc.isNuclear hX) (𝟙 X), fun hid ↦
    IsNuclearObject.of_isIso_dualTensorComparison κ fun P _ ↦
      ((isTraceClass_id_iff_isDualizable X).mp hid).isIso_dualTensorComparison P⟩

/-- Every dualizable object is `κ`-nuclear for every regular cardinal `κ`. -/
theorem IsDualizable.isNuclearObject (κ : Cardinal.{w}) [Fact κ.IsRegular] {X : C}
    (hX : IsDualizable X) : IsNuclearObject κ X :=
  IsNuclearObject.of_isIso_dualTensorComparison κ fun P _ ↦ hX.isIso_dualTensorComparison P

/-- The tensor unit `𝟙_ C` is `κ`-nuclear for every regular cardinal `κ`. -/
theorem isNuclearObject_unit (κ : Cardinal.{w}) [Fact κ.IsRegular] : IsNuclearObject κ (𝟙_ C) :=
  isDualizable_unit.isNuclearObject κ

/-- Zero objects are `κ`-nuclear. -/
theorem isNuclearObject_of_isZero (κ : Cardinal.{w}) [Fact κ.IsRegular] {X : C}
    (hX : Limits.IsZero X) : IsNuclearObject κ X := (IsDualizable.of_isZero hX).isNuclearObject κ

end NuclearObjectsSymm

section BasicNuclear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

private lemma small_nat_univ : Small.{w} ℕ := ⟨⟨ULift.{w} ℕ, ⟨Equiv.ulift.symm⟩⟩⟩

/-- **Basic nuclear objects**: any sequential colimit along a diagram `D : ℕ ⥤ C` whose transitions
are cofinally trace-class is `ℵ₀`-nuclear whenever the tensor unit `𝟙_ C` is finitely presentable.
-/
theorem basicNuclear_sequentialTraceColimit_isNuclear
    [IsFinitelyPresentable.{w} (𝟙_ C)] {D : ℕ ⥤ C} {c : Limits.Cocone D} (hc : Limits.IsColimit c)
    (hstep : ∀ n : ℕ, ∃ (m : ℕ) (hnm : n ≤ m), IsTraceClass (D.map (homOfLE hnm))) :
    IsNuclearObject Cardinal.aleph0.{w} c.pt := by
  have _ : Small.{w} ℕ := small_nat_univ
  have _ : EssentiallySmall.{w} ℕ := essentiallySmall_of_small_of_locallySmall ℕ
  have _ : IsCardinalFiltered ℕ Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
  intro P hP
  have _ : IsCardinalPresentable.{w} P Cardinal.aleph0.{w} := hP
  let _ := (ihom.adjunction (internalDual P)).isLeftAdjoint
  have hcT := isColimitOfPreserves (MonoidalCategory.tensorLeft (internalDual P)) hc
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨n₁, u₁, hu₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hcT g₁
    obtain ⟨n₂, u₂, hu₂⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hcT g₂
    let n := max n₁ n₂
    let v₁ := u₁ ≫ internalDual P ◁ D.map (homOfLE (le_max_left n₁ n₂))
    let v₂ := u₂ ≫ internalDual P ◁ D.map (homOfLE (le_max_right n₁ n₂))
    have hv₁ : v₁ ≫ internalDual P ◁ c.ι.app n = g₁ := by
      dsimp only [v₁]; rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, c.w]; exact hu₁
    have hv₂ : v₂ ≫ internalDual P ◁ c.ι.app n = g₂ := by
      dsimp only [v₂]; rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, c.w]; exact hu₂
    have heq : realizeTraceClass v₁ ≫ c.ι.app n = realizeTraceClass v₂ ≫ c.ι.app n := by
      rw [← realizeTraceClass_comp_right, ← realizeTraceClass_comp_right, hv₁, hv₂, hg]
    obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} hc
      (realizeTraceClass v₁) (realizeTraceClass v₂) heq
    obtain ⟨m, hkm, τ, hτ⟩ := hstep k
    have hstage : (v₁ ≫ internalDual P ◁ D.map a) ≫ internalDual P ◁ D.map (homOfLE hkm) =
        (v₂ ≫ internalDual P ◁ D.map a) ≫ internalDual P ◁ D.map (homOfLE hkm) := by
      rw [← isTraceClassClassifier_iff_realizeTraceClass.mp hτ,
        realizeTraceClass_whiskerLeft_realizeTraceClass,
        realizeTraceClass_whiskerLeft_realizeTraceClass,
        realizeTraceClass_comp_right, ha, ← realizeTraceClass_comp_right]
    rw [← hv₁, ← c.w a, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← c.w (homOfLE hkm),
      MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hstage, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, c.w (homOfLE hkm), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, c.w a, hv₂]
  · obtain ⟨n, f₀, hf₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hc f
    obtain ⟨m, hnm, htr⟩ := hstep n; obtain ⟨g₀, hg₀⟩ := htr.comp_left f₀
    rw [isTraceClassClassifier_iff_realizeTraceClass] at hg₀
    exact ⟨g₀ ≫ internalDual P ◁ c.ι.app m, by
      rw [realizeTraceClass_comp_right, hg₀, Category.assoc, c.w, hf₀]⟩

/-- Sequential colimit along step-by-step trace-class morphisms is `ℵ₀`-nuclear. -/
theorem isNuclearObject_sequentialColimit_stepTraceClass
    [IsFinitelyPresentable.{w} (𝟙_ C)] {D : ℕ ⥤ C} {c : Limits.Cocone D} (hc : Limits.IsColimit c)
    (hstep : ∀ n : ℕ, IsTraceClass (D.map (homOfLE (Nat.le_succ n)))) :
    IsNuclearObject Cardinal.aleph0.{w} c.pt :=
  basicNuclear_sequentialTraceColimit_isNuclear hc (fun n ↦ ⟨n + 1, Nat.le_succ n, hstep n⟩)

/-- Direct `isIso_dualTensorComparison_of_sequentialColimit` specialization: when `ihom P`
preserves the sequential colimit `c` for every finitely presentable `P`, `c.pt` is `ℵ₀`-nuclear.
-/
theorem isNuclearObject_of_sequentialColimit_of_preserves
    {D : ℕ ⥤ C} {c : Limits.Cocone D} (hc : Limits.IsColimit c)
    (htr : ∀ n : ℕ, IsTraceClass (D.map (homOfLE (Nat.le_succ n))))
    (hPresIhom : ∀ P : C, IsFinitelyPresentable.{w} P → Limits.PreservesColimit D (ihom P)) :
    IsNuclearObject Cardinal.aleph0.{w} c.pt :=
  IsNuclearObject.of_isIso_dualTensorComparison Cardinal.aleph0.{w} fun P hP ↦ by
    have _ := hPresIhom P hP; let _ := (ihom.adjunction (internalDual P)).isLeftAdjoint
    exact isIso_dualTensorComparison_of_sequentialColimit P D c hc htr

/-- Every `CategoryTheory.MonoidalClosed.IsBasicNuclear` object is `ℵ₀`-nuclear when `𝟙_ C` is
finitely presentable. -/
theorem isNuclearObject_of_isBasicNuclear
    [IsFinitelyPresentable.{w} (𝟙_ C)] {M : C} (hM : IsBasicNuclear M) :
    IsNuclearObject Cardinal.aleph0.{w} M := by
  obtain ⟨D, c, ⟨hc⟩, ⟨e⟩, htr⟩ := hM
  exact isNuclearObject_of_iso Cardinal.aleph0.{w}
    (isNuclearObject_sequentialColimit_stepTraceClass hc htr) e.symm

end BasicNuclear

section DualizableCompactNuclear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- When the tensor unit `𝟙_ C` is `κ`-presentable, every dualizable object is `κ`-presentable. -/
theorem IsDualizable.isCardinalPresentable_of_unit
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalPresentable.{w} (𝟙_ C) κ]
    {X : C} (hX : IsDualizable X) : IsCardinalPresentable.{w} X κ := by
  obtain ⟨_⟩ := hX; have _ : ExactPairing (Xᘁ) X := BraidedCategory.exactPairing_swap X (Xᘁ)
  let iso : coyoneda.obj (Opposite.op X) ≅
      MonoidalCategory.tensorLeft (Xᘁ) ⋙ coyoneda.obj (Opposite.op (𝟙_ C)) :=
    NatIso.ofComponents (fun Z ↦ Equiv.toIso
      { toFun := fun f ↦ (tensorLeftHomEquiv (𝟙_ C) (Xᘁ) X Z) ((ρ_ X).hom ≫ f)
        invFun := fun g ↦ (ρ_ X).inv ≫ (tensorLeftHomEquiv (𝟙_ C) (Xᘁ) X Z).symm g
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp })
      fun {Z Z'} h ↦ by
        ext f; change (tensorLeftHomEquiv (𝟙_ C) (Xᘁ) X Z') ((ρ_ X).hom ≫ (f ≫ h)) =
          (tensorLeftHomEquiv (𝟙_ C) (Xᘁ) X Z) ((ρ_ X).hom ≫ f) ≫ (Xᘁ) ◁ h
        rw [← Category.assoc, tensorLeftHomEquiv_naturality]
  let _ := (ihom.adjunction (Xᘁ)).isLeftAdjoint
  have _ : (MonoidalCategory.tensorLeft (Xᘁ) ⋙
      coyoneda.obj (Opposite.op (𝟙_ C))).IsCardinalAccessible κ := inferInstance
  exact Functor.isCardinalAccessible_of_natIso iso.symm κ

/-- Equivalence between dualizable objects and compact nuclear objects whenever `𝟙_ C` is
`κ`-presentable. -/
theorem nuclearObject_dualizable_iff_compact
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalPresentable.{w} (𝟙_ C) κ] (X : C) :
    IsDualizable X ↔ IsCardinalPresentable.{w} X κ ∧ IsNuclearObject κ X :=
  ⟨fun hX ↦ ⟨hX.isCardinalPresentable_of_unit κ, hX.isNuclearObject κ⟩,
    fun ⟨hP, hN⟩ ↦ (isTraceClass_id_iff_isDualizable X).mp
      ((isNuclearObject_iff_isTraceClass_id hP).mp hN)⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- Equivalence between dualizable objects and finitely presentable `ℵ₀`-nuclear objects whenever
`𝟙_ C` is finitely presentable. -/
theorem isDualizable_iff_finitelyPresentable_and_nuclear
    [IsFinitelyPresentable.{w} (𝟙_ C)] (X : C) :
    IsDualizable X ↔ IsFinitelyPresentable.{w} X ∧ IsNuclearObject Cardinal.aleph0.{w} X :=
  nuclearObject_dualizable_iff_compact Cardinal.aleph0.{w} X

end DualizableCompactNuclear

section CategoricalWitnesses

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Sequential diagram in `ModuleCat.{0} ℤ` with constant object `ℤ` and transition maps
multiplication by `2 ^ (m - n)` (whose colimit is `ℤ[1/2]`). -/
@[expose] noncomputable def intDoubleDiagram : ℕ ⥤ ModuleCat.{0} ℤ where
  obj _ := ModuleCat.of ℤ ℤ
  map {n m} _ := ModuleCat.ofHom (((2 : ℤ) ^ (m - n)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ by simp
  map_comp {n m k} hnm hmk := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    have hsub : k - n = (m - n) + (k - m) := by have := leOfHom hnm; have := leOfHom hmk; omega
    change ((2 : ℤ) ^ (k - n)) * x = ((2 : ℤ) ^ (k - m)) * (((2 : ℤ) ^ (m - n)) * x)
    rw [hsub, pow_add]; ring

/-- Colimit existence instance for `intDoubleDiagram`. -/
instance instHasColimitIntDoubleDiagram : Limits.HasColimit intDoubleDiagram := inferInstance

/-- Stage object formula for `intDoubleDiagram`. -/
theorem intDoubleDiagram_obj (n : ℕ) : intDoubleDiagram.obj n = ModuleCat.of ℤ ℤ := rfl

/-- Transition morphism formula for `intDoubleDiagram`. -/
theorem intDoubleDiagram_map {n m : ℕ} (h : n ⟶ m) :
    intDoubleDiagram.map h =
      ModuleCat.ofHom (((2 : ℤ) ^ (m - n)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := rfl

/-- Sequential diagram in `ModuleCat.{0} ℤ` with constant object `ℤ` and transition map
`n ≤ m` given by multiplication by `(m + 1)! / (n + 1)! = ∏ i ∈ [n, m), (i + 2)` (so the step
`n ⟶ n + 1` multiplies by `n + 2`, embedding into `ℚ` via `k ↦ k / (n + 1)!`). -/
@[expose] noncomputable def rapidDecayFactorialDiagram : ℕ ⥤ ModuleCat.{0} ℤ where
  obj _ := ModuleCat.of ℤ ℤ
  map {n m} _ :=
    ModuleCat.ofHom ((∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℤ)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ by simp
  map_comp {n m k} hnm hmk := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    have hprod := (Finset.prod_Ico_consecutive
      (fun i ↦ ((i + 2 : ℕ) : ℤ)) (leOfHom hnm) (leOfHom hmk)).symm
    change (∏ i ∈ Finset.Ico n k, ((i + 2 : ℕ) : ℤ)) * x =
      (∏ i ∈ Finset.Ico m k, ((i + 2 : ℕ) : ℤ)) *
        ((∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℤ)) * x)
    rw [hprod]; ring

/-- Colimit existence instance for `rapidDecayFactorialDiagram`. -/
instance instHasColimitRapidDecayFactorialDiagram :
    Limits.HasColimit rapidDecayFactorialDiagram := inferInstance

/-- Stage object formula for `rapidDecayFactorialDiagram`. -/
theorem rapidDecayFactorialDiagram_obj (n : ℕ) :
    rapidDecayFactorialDiagram.obj n = ModuleCat.of ℤ ℤ := rfl

/-- Transition morphism formula for `rapidDecayFactorialDiagram`. -/
theorem rapidDecayFactorialDiagram_map {n m : ℕ} (h : n ⟶ m) :
    rapidDecayFactorialDiagram.map h =
      ModuleCat.ofHom ((∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℤ)) •
        (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := rfl

/-- Step-1 transition map formula for `rapidDecayFactorialDiagram`: `n ⟶ n + 1` is multiplication
by `(n + 2 : ℤ)`. -/
theorem rapidDecayFactorialDiagram_map_succ (n : ℕ) :
    rapidDecayFactorialDiagram.map (homOfLE (Nat.le_succ n)) =
      ModuleCat.ofHom (((n + 2 : ℤ)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) :=
  ModuleCat.hom_ext <| LinearMap.ext fun (x : ℤ) ↦ by
    change (∏ i ∈ Finset.Ico n (n + 1), ((i + 2 : ℕ) : ℤ)) * x = (n + 2 : ℤ) * x
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton]; push_cast; rfl

private lemma prod_ico_mul_factorial_eq {n m : ℕ} (hnm : n ≤ m) :
    (∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℚ)) * ((n + 1).factorial : ℚ) =
      ((m + 1).factorial : ℚ) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    rw [Finset.prod_Ico_succ_top hnk, mul_assoc, mul_comm ((k + 2 : ℕ) : ℚ), ← mul_assoc, ih,
      Nat.factorial_succ (k + 1)]; push_cast; ring

/-- Canonical rational functional `ℤ ⟶ ℚ` at stage `n` sending `k ↦ k / (n + 1)!`. -/
@[expose] noncomputable def rapidDecayRationalMap (n : ℕ) :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ :=
  ModuleCat.ofHom
    { toFun := fun k : ℤ ↦ (k : ℚ) / ((n + 1).factorial : ℚ)
      map_add' := fun a b ↦ by push_cast; ring
      map_smul' := fun r a ↦ by simp only [smul_eq_mul, RingHom.id_apply]; push_cast; ring }

/-- Evaluation formula for `rapidDecayRationalMap`. -/
@[simp]
theorem rapidDecayRationalMap_apply (n : ℕ) (k : ℤ) :
    rapidDecayRationalMap n k = (k : ℚ) / ((n + 1).factorial : ℚ) := rfl

/-- Canonical rational cocone over `rapidDecayFactorialDiagram` formed by `rapidDecayRationalMap`.
-/
@[expose] noncomputable def rapidDecayRationalCocone :
    Limits.Cocone rapidDecayFactorialDiagram where
  pt := ModuleCat.of ℤ ℚ
  ι :=
    { app := rapidDecayRationalMap
      naturality {n m} hnm := ModuleCat.hom_ext <| LinearMap.ext fun (k : ℤ) ↦ by
        change ((∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℤ)) * k : ℤ) /
            ((m + 1).factorial : ℚ) = (k : ℚ) / ((n + 1).factorial : ℚ)
        have hfac := prod_ico_mul_factorial_eq (leOfHom hnm)
        have hprod : ((∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℤ) : ℤ) : ℚ) =
            ∏ i ∈ Finset.Ico n m, ((i + 2 : ℕ) : ℚ) := by push_cast; rfl
        have hnpos : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmpos : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Int.cast_mul, hprod, div_eq_div_iff hmpos hnpos, mul_right_comm, hfac, mul_comm] }

/-- Stage evaluation formula for `rapidDecayRationalCocone`. -/
@[simp]
theorem rapidDecayRationalCocone_ι_app (n : ℕ) :
    rapidDecayRationalCocone.ι.app n = rapidDecayRationalMap n := rfl

private lemma isFinitelyPresentable_int_self : IsFinitelyPresentable.{0} (ModuleCat.of ℤ ℤ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  let e : coyoneda.obj (Opposite.op (ModuleCat.of ℤ ℤ)) ≅ forget (ModuleCat.{0} ℤ) :=
    NatIso.ofComponents (fun M ↦
      (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ ↥M).toEquiv).toIso)
      fun {_ _} _ ↦ by ext; rfl
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e.symm⟩

private lemma int_dualizable_fp_nuclear :
    IsDualizable (ModuleCat.of ℤ ℤ) ∧ IsFinitelyPresentable.{0} (ModuleCat.of ℤ ℤ) ∧
    IsTraceClass (𝟙 (ModuleCat.of ℤ ℤ)) ∧
    IsNuclearObject Cardinal.aleph0.{0} (ModuleCat.of ℤ ℤ) :=
  ⟨(ModuleCat.nonempty_hasRightDual_iff_finite_projective (ModuleCat.of ℤ ℤ)).mpr
      ⟨inferInstance, inferInstance⟩,
    isFinitelyPresentable_int_self, IsTraceClass.id_unit, isNuclearObject_unit Cardinal.aleph0.{0}⟩

private lemma zmodTwo_not_traceClass_and_not_dualizable :
    ¬ IsTraceClass (𝟙 (ModuleCat.of ℤ (ZMod 2))) ∧
    ¬ IsDualizable (ModuleCat.of ℤ (ZMod 2)) := by
  let X : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  have h2 : (𝟙 X + 𝟙 X : X ⟶ X) = 0 := ModuleCat.hom_ext <| LinearMap.ext fun (x : ZMod 2) ↦ by
    change (x + x : ZMod 2) = 0; fin_cases x <;> decide
  have hev : (ihom.ev X).app (𝟙_ (ModuleCat.{0} ℤ)) = 0 := by
    have hadd : (ihom.ev X).app (𝟙_ (ModuleCat.{0} ℤ)) +
        (ihom.ev X).app (𝟙_ (ModuleCat.{0} ℤ)) = 0 := by
      have hid : 𝟙 ((ihom X ⋙ tensorLeft X).obj (𝟙_ (ModuleCat.{0} ℤ))) =
          (𝟙 X) ▷ (internalDual X) := (MonoidalCategory.id_whiskerRight X (internalDual X)).symm
      rw [← Category.id_comp ((ihom.ev X).app (𝟙_ (ModuleCat.{0} ℤ))), hid, ← Preadditive.add_comp,
        ← MonoidalPreadditive.add_whiskerRight, h2, MonoidalPreadditive.zero_whiskerRight,
        Limits.zero_comp]
    exact ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      let a : ℤ := ((ihom.ev X).app (𝟙_ (ModuleCat.{0} ℤ))).hom z
      have h0 : a + a = 0 := by
        simpa only [a, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] using
          congrArg (fun φ : X ⊗ internalDual X ⟶ 𝟙_ (ModuleCat.{0} ℤ) ↦ (φ.hom z : ℤ)) hadd
      change a = 0; omega
  have hnot_tr : ¬ IsTraceClass (𝟙 X) := fun ⟨η, hη⟩ ↦ by
    rw [isTraceClassClassifier_iff_realizeTraceClass] at hη
    have hid0 : (𝟙 X : X ⟶ X) = 0 := hη.symm.trans (by
      rw [realizeTraceClass_eq_uncurry, hev, MonoidalPreadditive.zero_whiskerRight,
        Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero])
    have h1 := congrArg (fun φ : X ⟶ X ↦ φ.hom (1 : ZMod 2)) hid0
    simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h1
    exact absurd h1 (by decide)
  exact ⟨hnot_tr, mt (isTraceClass_id_iff_isDualizable X).mpr hnot_tr⟩

private lemma isFinitelyPresentable_zmod_two_int :
    IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ZMod 2)) := by
  let Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let f : Z0 ⟶ Z0 := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  let π : Z0 ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom
    { toFun := fun k : ℤ ↦ (k : ZMod 2), map_add' := Int.cast_add
      map_smul' := fun r a ↦ by simp [Int.cast_mul] }
  have hw : f ≫ π = 0 ≫ π := ModuleCat.hom_ext <| LinearMap.ext fun k ↦ by
    change (((2 * k : ℤ) : ZMod 2)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right 2 k
  let c : Limits.Cofork f 0 := Limits.Cofork.ofπ π hw
  have h2 (s : Limits.Cofork f 0) : s.π.hom.toAddMonoidHom ((2 : ℕ) : ℤ) = 0 := by
    have hcond := congrArg (fun φ : Z0 ⟶ s.pt ↦ φ.hom (1 : ℤ)) s.condition
    simp only [f, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one, Limits.zero_comp,
      ModuleCat.hom_zero, LinearMap.zero_apply] at hcond
    exact hcond
  let liftHom (s : Limits.Cofork f 0) : ZMod 2 →+ ↥s.pt :=
    ZMod.lift 2 ⟨s.π.hom.toAddMonoidHom, h2 s⟩
  have hc : Limits.IsColimit c := Limits.Cofork.IsColimit.mk c
    (fun s ↦ ModuleCat.ofHom
      { toFun := liftHom s, map_add' := (liftHom s).map_add
        map_smul' := fun r x ↦ by
          simpa only [RingHom.id_apply, Int.cast_id] using
            map_intCast_smul (liftHom s) ℤ ℤ r x })
    (fun s ↦ ModuleCat.hom_ext <| LinearMap.ext fun (k : ℤ) ↦
      ZMod.lift_coe 2 ⟨s.π.hom.toAddMonoidHom, h2 s⟩ k)
    (fun s m hm ↦ ModuleCat.hom_ext <| LinearMap.ext fun (x : ZMod 2) ↦ by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := 2) x
      have hk := congrArg (fun φ : Z0 ⟶ s.pt ↦ φ.hom k) hm
      simpa [c, π, liftHom] using
        hk.trans (ZMod.lift_coe 2 ⟨s.π.hom.toAddMonoidHom, h2 s⟩ k).symm)
  have hK : HasCardinalLT (Arrow WalkingParallelPair) Cardinal.aleph0.{0} :=
    hasCardinalLT_of_finite (Arrow WalkingParallelPair) Cardinal.aleph0.{0} le_rfl
  let _ : ∀ k : WalkingParallelPair,
      IsCardinalPresentable.{0} ((Limits.parallelPair f 0).obj k) Cardinal.aleph0.{0} :=
    fun k ↦ by cases k <;> exact isFinitelyPresentable_int_self
  exact isCardinalPresentable_of_isColimit' c hc Cardinal.aleph0.{0} hK

private lemma zmodTwo_fp_not_nuclear_not_dualizable :
    IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ZMod 2)) ∧
    ¬ IsTraceClass (𝟙 (ModuleCat.of ℤ (ZMod 2))) ∧
    ¬ IsNuclearObject Cardinal.aleph0.{0} (ModuleCat.of ℤ (ZMod 2)) ∧
    ¬ IsDualizable (ModuleCat.of ℤ (ZMod 2)) := by
  let _ : IsFinitelyPresentable.{0} (𝟙_ (ModuleCat.{0} ℤ)) := isFinitelyPresentable_int_self
  have hfp := isFinitelyPresentable_zmod_two_int
  have hnt := zmodTwo_not_traceClass_and_not_dualizable
  exact ⟨hfp, hnt.1, fun hn ↦ hnt.1 ((isNuclearObject_iff_isTraceClass_id hfp).mp hn), hnt.2⟩

private lemma intSeqColimit_properties {D : ℕ ⥤ ModuleCat.{0} ℤ}
    (e : ∀ n : ℕ, ModuleCat.of ℤ ℤ ≅ D.obj n) (w : ∀ n : ℕ, D.obj n ⟶ ModuleCat.of ℤ ℚ)
    (hw : ∀ {n m : ℕ} (h : n ⟶ m), D.map h ≫ w m = w n)
    (h0 : ((w 0 ((e 0).hom (1 : ℤ))) : ℚ) ≠ 0)
    (hstep_scale : ∀ n : ℕ, ∃ d : ℤ, 2 ≤ d ∧
      ((w (n + 1) ((e (n + 1)).hom (1 : ℤ))) : ℚ) ≠ 0 ∧ ∀ k : ℤ,
        ((w n ((e n).hom k)) : ℚ) =
          ((d * k : ℤ) : ℚ) * ((w (n + 1) ((e (n + 1)).hom (1 : ℤ))) : ℚ))
    (htr : ∀ n : ℕ, IsTraceClass (D.map (homOfLE (Nat.le_succ n)))) :
    ¬ Limits.IsZero (Limits.colimit D) ∧ Nontrivial ↥(Limits.colimit D) ∧
    IsBasicNuclear (Limits.colimit D) ∧ IsNuclearObject Cardinal.aleph0.{0} (Limits.colimit D) ∧
    ¬ IsFinitelyPresentable.{0} (Limits.colimit D) ∧ ¬ IsDualizable (Limits.colimit D) := by
  let _ : IsFinitelyPresentable.{0} (𝟙_ (ModuleCat.{0} ℤ)) := isFinitelyPresentable_int_self
  have hbasic : IsBasicNuclear (Limits.colimit D) :=
    ⟨D, Limits.colimit.cocone D, ⟨Limits.colimit.isColimit D⟩, ⟨Iso.refl _⟩, htr⟩
  let qCocone : Limits.Cocone D :=
    { pt := ModuleCat.of ℤ ℚ, ι := { app := w, naturality := fun {_ _} h ↦ by simpa using hw h } }
  let ψ : Limits.colimit D ⟶ ModuleCat.of ℤ ℚ := Limits.colimit.desc D qCocone
  have hψ (n : ℕ) (x : ↥(D.obj n)) : (ψ ((Limits.colimit.ι D n) x) : ℚ) = (w n x : ℚ) :=
    congrArg (fun φ : D.obj n ⟶ ModuleCat.of ℤ ℚ ↦ (φ x : ℚ)) (Limits.colimit.ι_desc qCocone n)
  have hnt : Nontrivial ↥(Limits.colimit D) :=
    ⟨(Limits.colimit.ι D 0) ((e 0).hom (1 : ℤ)), 0, fun heq ↦ by
      have hq0 := congrArg (fun x ↦ (ψ x : ℚ)) heq; rw [hψ, map_zero] at hq0; exact h0 hq0⟩
  have hnz : ¬ Limits.IsZero (Limits.colimit D) := fun hz ↦ by
    obtain ⟨x, y, hxy⟩ := hnt
    exact hxy ((congrArg (fun φ : Limits.colimit D ⟶ Limits.colimit D ↦ φ x)
      (hz.eq_of_src 0 (𝟙 _))).symm.trans
      (congrArg (fun φ : Limits.colimit D ⟶ Limits.colimit D ↦ φ y) (hz.eq_of_src 0 (𝟙 _))))
  have hnot_fp : ¬ IsFinitelyPresentable.{0} (Limits.colimit D) := fun hfp ↦ by
    obtain ⟨n, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (Limits.colimit.isColimit D) (𝟙 (Limits.colimit D))
    let x₁ := (e (n + 1)).hom (1 : ℤ)
    let k : ℤ := (e n).inv (p ((Limits.colimit.ι D (n + 1)) x₁))
    have hk : (Limits.colimit.ι D n) ((e n).hom k) = (Limits.colimit.ι D (n + 1)) x₁ := by
      have hek : (e n).hom k = p ((Limits.colimit.ι D (n + 1)) x₁) :=
        congrArg (fun φ : D.obj n ⟶ D.obj n ↦ φ (p ((Limits.colimit.ι D (n + 1)) x₁)))
          (e n).inv_hom_id
      rw [hek]
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        colimit.cocone_ι] using congrArg
        (fun φ : Limits.colimit D ⟶ Limits.colimit D ↦ φ ((Limits.colimit.ι D (n + 1)) x₁)) hp
    have hqeq := congrArg (fun x ↦ (ψ x : ℚ)) hk; rw [hψ, hψ] at hqeq
    obtain ⟨d, hd2, hv_nz, hscale⟩ := hstep_scale n; rw [hscale k] at hqeq
    have hmul : ((((d * k : ℤ) - 1 : ℤ) : ℚ)) * ((w (n + 1) x₁) : ℚ) = 0 := by
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, hqeq, sub_self]
    rcases mul_eq_zero.mp hmul with hdk | hv0
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (sub_eq_zero.mp (by exact_mod_cast hdk)) with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · exact hv_nz hv0
  exact ⟨hnz, hnt, hbasic, isNuclearObject_of_isBasicNuclear hbasic, hnot_fp, fun hd ↦
    hnot_fp ((nuclearObject_dualizable_iff_compact Cardinal.aleph0.{0} _).mp hd).1⟩

private lemma rapidDecay_factorial_bound (r : ℕ) :
    ∃ C : ℚ, ∀ n : ℕ, ((n : ℚ) + 1) ^ r * |rapidDecayRationalMap n (1 : ℤ)| ≤ C := by
  refine ⟨((2 ^ r : ℚ) + 1) ^ r, fun n ↦ ?_⟩
  rw [rapidDecayRationalMap_apply, Int.cast_one, one_div,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← div_eq_mul_inv]
  have hdec : ∀ m : ℕ, 2 ^ r ≤ m →
      ((m + 1 : ℕ) + 1 : ℚ) ^ r / ((m + 1 + 1).factorial : ℚ) ≤
        ((m : ℚ) + 1) ^ r / ((m + 1).factorial : ℚ) := fun m hm ↦ by
    have hfacpos : (0 : ℚ) < ((m + 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm' : (2 ^ r : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hnum : ((m + 1 : ℕ) + 1 : ℚ) ^ r ≤ ((m : ℚ) + 2) * ((m : ℚ) + 1) ^ r := calc
      ((m + 1 : ℕ) + 1 : ℚ) ^ r ≤ (2 * ((m : ℚ) + 1)) ^ r :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) r
      _ = (2 : ℚ) ^ r * ((m : ℚ) + 1) ^ r := mul_pow 2 _ r
      _ ≤ ((m : ℚ) + 2) * ((m : ℚ) + 1) ^ r :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, div_le_div_iff₀ (by positivity) hfacpos]
    calc ((m + 1 : ℕ) + 1 : ℚ) ^ r * ((m + 1).factorial : ℚ)
        ≤ (((m : ℚ) + 2) * ((m : ℚ) + 1) ^ r) * ((m + 1).factorial : ℚ) :=
          mul_le_mul_of_nonneg_right hnum hfacpos.le
      _ = ((m : ℚ) + 1) ^ r * (((m + 1 + 1 : ℕ) : ℚ) * ((m + 1).factorial : ℚ)) := by
          push_cast; ring
  have hsmall : ∀ m : ℕ, m ≤ 2 ^ r →
      ((m : ℚ) + 1) ^ r / ((m + 1).factorial : ℚ) ≤ ((2 ^ r : ℚ) + 1) ^ r := fun m hm ↦ by
    have h1le : (1 : ℚ) ≤ ((m + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    have hm' : (m : ℚ) ≤ (2 ^ r : ℚ) := by exact_mod_cast hm
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one h1le).trans <| by
      rw [div_one]; exact pow_le_pow_left₀ (by positivity) (by linarith) r
  by_cases hn : n ≤ 2 ^ r
  · exact hsmall n hn
  · have hle : 2 ^ r ≤ n := by omega
    clear hn; induction n, hle using Nat.le_induction with
    | base => exact hsmall (2 ^ r) le_rfl
    | succ m hm ih => exact (hdec m hm).trans ih

/-- Every step morphism of `rapidDecayFactorialDiagram` is trace-class. -/
theorem rapidDecayFactorialDiagram_step_isTraceClass (n : ℕ) :
    IsTraceClass (rapidDecayFactorialDiagram.map (homOfLE (Nat.le_succ n))) :=
  (isDualizable_unit : IsDualizable (ModuleCat.of ℤ ℤ)).isTraceClass_of_domain _

/-- The colimit of `rapidDecayFactorialDiagram` is `IsBasicNuclear`, `ℵ₀`-nuclear, nonzero,
nontrivial, not finitely presentable, not dualizable, and satisfies factorial rapid decay along
`rapidDecayRationalMap`. -/
private theorem rapidDecayFactorialDiagram_colimit_witness :
    (∀ n : ℕ, IsTraceClass (rapidDecayFactorialDiagram.map (homOfLE (Nat.le_succ n)))) ∧
    IsBasicNuclear (Limits.colimit rapidDecayFactorialDiagram) ∧
    IsNuclearObject Cardinal.aleph0.{0} (Limits.colimit rapidDecayFactorialDiagram) ∧
    ¬ Limits.IsZero (Limits.colimit rapidDecayFactorialDiagram) ∧
    Nontrivial ↥(Limits.colimit rapidDecayFactorialDiagram) ∧
    ¬ IsFinitelyPresentable.{0} (Limits.colimit rapidDecayFactorialDiagram) ∧
    ¬ IsDualizable (Limits.colimit rapidDecayFactorialDiagram) ∧
    (∀ r : ℕ, ∃ C : ℚ, ∀ n : ℕ,
      ((n : ℚ) + 1) ^ r * |rapidDecayRationalMap n (1 : ℤ)| ≤ C) := by
  have hcol := intSeqColimit_properties (fun _ ↦ Iso.refl _)
    (fun n ↦ rapidDecayRationalCocone.ι.app n) (fun h ↦ rapidDecayRationalCocone.w h)
    (by change ((1 : ℤ) : ℚ) / ((0 + 1).factorial : ℚ) ≠ 0; norm_num)
    (fun n ↦ ⟨(n + 2 : ℤ), by omega,
      div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), fun k ↦ by
        change (k : ℚ) / ((n + 1).factorial : ℚ) =
          (((n + 2 : ℤ) * k : ℤ) : ℚ) * (((1 : ℤ) : ℚ) / ((n + 2).factorial : ℚ))
        rw [Nat.factorial_succ (n + 1)]
        have hfac : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast; field_simp; ring⟩)
    rapidDecayFactorialDiagram_step_isTraceClass
  exact ⟨rapidDecayFactorialDiagram_step_isTraceClass, hcol.2.2.1, hcol.2.2.2.1,
    hcol.1, hcol.2.1, hcol.2.2.2.2.1, hcol.2.2.2.2.2, rapidDecay_factorial_bound⟩

private lemma intDoubleColimit_witness :
    ¬ Limits.IsZero (Limits.colimit intDoubleDiagram) ∧
    Nontrivial ↥(Limits.colimit intDoubleDiagram) ∧
    IsBasicNuclear (Limits.colimit intDoubleDiagram) ∧
    IsNuclearObject Cardinal.aleph0.{0} (Limits.colimit intDoubleDiagram) ∧
    ¬ IsFinitelyPresentable.{0} (Limits.colimit intDoubleDiagram) ∧
    ¬ IsDualizable (Limits.colimit intDoubleDiagram) := by
  let w : ∀ n : ℕ, intDoubleDiagram.obj n ⟶ ModuleCat.of ℤ ℚ := fun n ↦ ModuleCat.ofHom
    { toFun := fun k : ℤ ↦ (k : ℚ) / (2 : ℚ) ^ n, map_add' := fun a b ↦ by push_cast; ring
      map_smul' := fun r a ↦ by simp only [smul_eq_mul, RingHom.id_apply]; push_cast; ring }
  refine intSeqColimit_properties (fun _ ↦ Iso.refl _) w (fun {n m} hnm ↦ ?_)
    (by change (1 : ℚ) / (2 : ℚ) ^ 0 ≠ 0; norm_num)
    (fun n ↦ ⟨2, le_rfl, one_div_ne_zero (pow_ne_zero _ (by norm_num)), fun k ↦ by
      change (k : ℚ) / (2 : ℚ) ^ n = (((2 * k : ℤ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (n + 1)))
      have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      rw [pow_succ]; push_cast; field_simp⟩)
    (fun _ ↦ (isDualizable_unit : IsDualizable (ModuleCat.of ℤ ℤ)).isTraceClass_of_domain _)
  exact ModuleCat.hom_ext <| LinearMap.ext fun (k : ℤ) ↦ by
    change (((2 : ℤ) ^ (m - n) * k : ℤ) : ℚ) / (2 : ℚ) ^ m = (k : ℚ) / (2 : ℚ) ^ n
    have hm : (2 : ℚ) ^ m = (2 : ℚ) ^ n * (2 : ℚ) ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_of_le (leOfHom hnm)]
    have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2mn : (2 : ℚ) ^ (m - n) ≠ 0 := pow_ne_zero (m - n) (by norm_num)
    push_cast; rw [hm]; field_simp

/-- Combined non-vacuity and separation witness across four regimes in `ModuleCat.{0} ℤ`:
(1) the factorial rapid-decay trace-class sequential colimit `rapidDecayFactorialDiagram`
(`k ↦ k / (n + 1)!`, whose transitions are all `IsTraceClass` and whose colimit is
`IsBasicNuclear`, `ℵ₀`-nuclear, nonzero, nontrivial, non-compact, and non-dualizable),
(2) `ℤ` (dualizable, finitely presentable, `IsTraceClass (𝟙 _)`, `ℵ₀`-nuclear),
(3) `ZMod 2` (finitely presentable, `¬ IsTraceClass (𝟙 _)`, non-`ℵ₀`-nuclear, non-dualizable), and
(4) `ℤ[1/2] = colim intDoubleDiagram` (nonzero, nontrivial, `IsBasicNuclear`, `ℵ₀`-nuclear,
non-compact, non-dualizable). -/
private theorem rapidDecaySchwartzSeq_nuclear_witness :
    ((∀ n : ℕ, IsTraceClass (rapidDecayFactorialDiagram.map (homOfLE (Nat.le_succ n)))) ∧
      IsBasicNuclear (Limits.colimit rapidDecayFactorialDiagram) ∧
      IsNuclearObject Cardinal.aleph0.{0} (Limits.colimit rapidDecayFactorialDiagram) ∧
      ¬ Limits.IsZero (Limits.colimit rapidDecayFactorialDiagram) ∧
      Nontrivial ↥(Limits.colimit rapidDecayFactorialDiagram) ∧
      ¬ IsFinitelyPresentable.{0} (Limits.colimit rapidDecayFactorialDiagram) ∧
      ¬ IsDualizable (Limits.colimit rapidDecayFactorialDiagram) ∧
      (∀ r : ℕ, ∃ C : ℚ, ∀ n : ℕ,
        ((n : ℚ) + 1) ^ r * |rapidDecayRationalMap n (1 : ℤ)| ≤ C)) ∧
    (IsDualizable (ModuleCat.of ℤ ℤ) ∧
      IsFinitelyPresentable.{0} (ModuleCat.of ℤ ℤ) ∧
      IsTraceClass (𝟙 (ModuleCat.of ℤ ℤ)) ∧
      IsNuclearObject Cardinal.aleph0.{0} (ModuleCat.of ℤ ℤ)) ∧
    (IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ZMod 2)) ∧
      ¬ IsTraceClass (𝟙 (ModuleCat.of ℤ (ZMod 2))) ∧
      ¬ IsNuclearObject Cardinal.aleph0.{0} (ModuleCat.of ℤ (ZMod 2)) ∧
      ¬ IsDualizable (ModuleCat.of ℤ (ZMod 2))) ∧
    (¬ Limits.IsZero (Limits.colimit intDoubleDiagram) ∧
      Nontrivial ↥(Limits.colimit intDoubleDiagram) ∧
      IsBasicNuclear (Limits.colimit intDoubleDiagram) ∧
      IsNuclearObject Cardinal.aleph0.{0} (Limits.colimit intDoubleDiagram) ∧
      ¬ IsFinitelyPresentable.{0} (Limits.colimit intDoubleDiagram) ∧
      ¬ IsDualizable (Limits.colimit intDoubleDiagram)) :=
  ⟨rapidDecayFactorialDiagram_colimit_witness, int_dualizable_fp_nuclear,
    zmodTwo_fp_not_nuclear_not_dualizable, intDoubleColimit_witness⟩

end CategoricalWitnesses

end PaperLib.Condensed.NuclearLiquidAccessible
