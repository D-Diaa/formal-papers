/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Pushout-Product Axioms, Initial Whiskering, and Tensor Power Cofibrancy

This module develops the pushout-product cofibration axioms in monoidal categories with pushouts
and deduces cofibrancy and trivial-cofibrancy stability for whiskering, tensor products of
morphisms, and iterated tensor powers `TauCeti.tensorPow` and `TauCeti.tensorPowMap`:

- **Functorial tensor powers (`PaperLib.HomotopicalAlgebra.tensorPowFunctor`)**: bundles
  `TauCeti.tensorPow` and `TauCeti.tensorPowMap` into an endofunctor $X \mapsto X^{\otimes n}$ of
  any monoidal category.
- **Pushout-product cofibration classes (`PaperLib.HomotopicalAlgebra.HasMonoidalCofibrations`,
  `PaperLib.HomotopicalAlgebra.HasMonoidalTrivialCofibrations`)**: mixin classes asserting closure
  of cofibrations and trivial cofibrations under the Leibniz pushout-product $f \mathbin{\square}
  g$.
- **Non-Cartesian initial pushout-product isomorphisms**: explicit arrow isomorphisms
  $(\bot \to W) \mathbin{\square} g \cong W \triangleleft g$ and
  $f \mathbin{\square} (\bot \to W) \cong f \triangleright W$ in any monoidal category with pushouts
  whose tensor product preserves initial objects
  (`PaperLib.HomotopicalAlgebra.TensorPreservesInitial`), satisfied automatically by braided
  monoidal closed and Cartesian monoidal closed categories.
- **Tensor power cofibrancy**: stability of cofibrations and trivial cofibrations under whiskering
  by cofibrant objects, tensor products of morphisms with cofibrant domains, cofibrancy of
  `TauCeti.tensorPow X n` for $n \ge 1$ without assuming a cofibrant monoidal unit, and cofibrancy
  of `TauCeti.tensorPowMap f n` for all $n \in \mathbb{N}$ without assuming a cofibrant unit.
- **Concrete nontrivial separation results**: monomorphism pushout-product stability in `Type u`,
  together with nontrivial positive and negative separation results on `Bool` and `Type`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.HomotopicalAlgebra.tensorPowFunctor`: the $n$-fold tensor power endofunctor `C ⥤ C`.
- `PaperLib.HomotopicalAlgebra.HasMonoidalCofibrations`,
  `PaperLib.HomotopicalAlgebra.HasMonoidalTrivialCofibrations`: pushout-product cofibration and
  trivial-cofibration axioms.
- `PaperLib.HomotopicalAlgebra.TensorPreservesInitial`: preservation of initial objects under
  tensoring in both variables.
- `PaperLib.HomotopicalAlgebra.isInitialLeftIso`,
  `PaperLib.HomotopicalAlgebra.isInitialRightIso`,
  `PaperLib.HomotopicalAlgebra.initialWhiskerLeftIso`,
  `PaperLib.HomotopicalAlgebra.initialWhiskerRightIso`: non-Cartesian initial pushout-product arrow
  isomorphisms.
- `PaperLib.HomotopicalAlgebra.monoCategoryWithCofibrations`,
  `PaperLib.HomotopicalAlgebra.isoCategoryWithWeakEquivalences`,
  `PaperLib.HomotopicalAlgebra.subsingletonDomCategoryWithCofibrations`,
  `PaperLib.HomotopicalAlgebra.boolOrMonoidal`: concrete cofibration, weak-equivalence, and
  monoidal structures on `Type` and `Bool`.

## Main results

- `PaperLib.HomotopicalAlgebra.isIso_pushoutProduct_left`,
  `PaperLib.HomotopicalAlgebra.isIso_pushoutProduct_right`: pushout-products with isomorphisms are
  isomorphisms.
- `PaperLib.HomotopicalAlgebra.cofibration_whiskerLeft`,
  `PaperLib.HomotopicalAlgebra.cofibration_whiskerRight`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_whiskerLeft`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_whiskerRight`,
  `PaperLib.HomotopicalAlgebra.cofibration_tensorHom`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_tensorHom`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_tensorObj`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_tensorPow_of_pos`,
  `PaperLib.HomotopicalAlgebra.isCofibrant_tensorPow`,
  `PaperLib.HomotopicalAlgebra.cofibration_tensorPowMap`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_tensorPowMap_of_pos`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_tensorPowMap`: whiskering, tensor-product, and
  tensor-power cofibrancy and trivial-cofibrancy stability.
- `PaperLib.HomotopicalAlgebra.mono_pushoutProduct_hom`,
  `PaperLib.HomotopicalAlgebra.hasMonoidalCofibrations_type`,
  `PaperLib.HomotopicalAlgebra.hasMonoidalTrivialCofibrations_type`,
  `PaperLib.HomotopicalAlgebra.tensorPreservesInitial_type`,
  `PaperLib.HomotopicalAlgebra.cofibration_tensorPowMap_boolNot`,
  `PaperLib.HomotopicalAlgebra.weakEquivalence_tensorPowMap_boolNot`,
  `PaperLib.HomotopicalAlgebra.not_cofibration_boolConstTrue`,
  `PaperLib.HomotopicalAlgebra.not_hasMonoidalCofibrations_subsingletonDom`,
  `PaperLib.HomotopicalAlgebra.not_tensorPreservesInitial_boolOr`: concrete positive realizations
  and negative hypothesis-separation theorems.

## References

* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs **63**, American Mathematical
  Society, Providence, RI (2007), Section 4.2, doi:10.1090/surv/063.
* S. Schwede and B. E. Shipley, *Algebras and Modules in Monoidal Model Categories*, Proc. Lond.
  Math. Soc. **80** (2000), 491–511, doi:10.1112/s002461150001220x.
* C. Berger and I. Moerdijk, *Axiomatic homotopy theory for operads*, Comment. Math. Helv. **78**
  (2003), 805–831, doi:10.1007/s00014-003-0772-y.
* B. Fresse, *Modules over Operads and Functors*, Lecture Notes in Mathematics **1967**, Springer,
  Berlin (2009), Chapter 11, doi:10.1007/978-3-540-89056-0.
* P. S. Hirschhorn, *Model Categories and Their Localizations*, Mathematical Surveys and Monographs
  **99**, American Mathematical Society, Providence, RI (2009), doi:10.1090/surv/099.

## Tags

pushout-product, model category, monoidal category, cofibration, trivial cofibration, tensor power
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory TauCeti
open HomotopicalAlgebra

namespace PaperLib.HomotopicalAlgebra

section TensorPowFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Recursive unfolding characterization of `TauCeti.tensorPowMap`. -/
lemma tensorPowMap_def {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f n =
      match n with
      | 0 => 𝟙 (𝟙_ C)
      | m + 1 => f ⊗ₘ tensorPowMap f m := by
  rcases n with _ | m
  · exact tensorPowMap_zero f
  · exact tensorPowMap_succ f m

/-- On the first tensor power $X \otimes \mathbb{I}$, `TauCeti.tensorPowMap f 1` is right
whiskering $f \triangleright \mathbb{I}$ with the monoidal unit. -/
lemma tensorPowMap_one {X Y : C} (f : X ⟶ Y) :
    tensorPowMap f 1 = f ▷ 𝟙_ C := by rw [tensorPowMap_succ, tensorPowMap_zero, tensorHom_id]

/-- The $n$-fold tensor power endofunctor $X \mapsto X^{\otimes n}$ on a monoidal category `C`,
sending a morphism $f : X \to Y$ to `TauCeti.tensorPowMap f n`. -/
@[expose]
def tensorPowFunctor (n : ℕ) : C ⥤ C where
  obj X := tensorPow X n
  map f := tensorPowMap f n

/-- Definitional equality for `PaperLib.HomotopicalAlgebra.tensorPowFunctor`. -/
lemma tensorPowFunctor_def (n : ℕ) :
    tensorPowFunctor (C := C) n =
      { obj := fun X ↦ tensorPow X n
        map := fun f ↦ tensorPowMap f n } := rfl

/-- Object action of `PaperLib.HomotopicalAlgebra.tensorPowFunctor`. -/
@[simp, grind =]
lemma tensorPowFunctor_obj (n : ℕ) (X : C) :
    (tensorPowFunctor n).obj X = tensorPow X n := rfl

/-- Morphism action of `PaperLib.HomotopicalAlgebra.tensorPowFunctor`. -/
@[simp, grind =]
lemma tensorPowFunctor_map (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (tensorPowFunctor n).map f = tensorPowMap f n := rfl

end TensorPowFunctor

section MonoidalCofibrationDefs

/-- A monoidal category with pushouts and cofibrations satisfies `HasMonoidalCofibrations` if the
Leibniz pushout-product $f \mathbin{\square} g$ of any two cofibrations $f$ and $g$ is again a
cofibration. -/
class HasMonoidalCofibrations (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasPushouts C] [CategoryWithCofibrations C] : Prop where
  /-- The pushout-product of two cofibrations is a cofibration. -/
  cofibration_pushoutProduct :
    ∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g],
      Cofibration (Arrow.mk f □ Arrow.mk g).hom

/-- A monoidal category with pushouts, cofibrations, and weak equivalences satisfies
`HasMonoidalTrivialCofibrations` if the pushout-product $f \mathbin{\square} g$ of two cofibrations
is a weak equivalence whenever either $f$ or $g$ is a weak equivalence. -/
class HasMonoidalTrivialCofibrations (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasPushouts C] [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] : Prop where
  /-- The pushout-product of a trivial cofibration on the left with a cofibration on the right is a
  weak equivalence. -/
  weakEquivalence_pushoutProduct_left :
    ∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g] [WeakEquivalence f],
      WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom
  /-- The pushout-product of a cofibration on the left with a trivial cofibration on the right is a
  weak equivalence. -/
  weakEquivalence_pushoutProduct_right :
    ∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g] [WeakEquivalence g],
      WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

/-- Unfolding equivalence for `HasMonoidalCofibrations`. -/
lemma hasMonoidalCofibrations_iff [CategoryWithCofibrations C] :
    HasMonoidalCofibrations C ↔
      ∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g],
        Cofibration (Arrow.mk f □ Arrow.mk g).hom :=
  ⟨fun h ↦ h.cofibration_pushoutProduct, fun h ↦ ⟨h⟩⟩

variable (C) in
/-- Propositional equality characterizing `HasMonoidalCofibrations`. -/
lemma hasMonoidalCofibrations_def [CategoryWithCofibrations C] :
    HasMonoidalCofibrations C =
      (∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g],
        Cofibration (Arrow.mk f □ Arrow.mk g).hom) :=
  propext hasMonoidalCofibrations_iff

/-- In a category with monoidal cofibrations, the pushout-product of two cofibrations is a
cofibration. -/
scoped instance instCofibrationPushoutProduct [CategoryWithCofibrations C]
    [HasMonoidalCofibrations C] {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y)
    [Cofibration f] [Cofibration g] :
    Cofibration (Arrow.mk f □ Arrow.mk g).hom :=
  HasMonoidalCofibrations.cofibration_pushoutProduct f g

/-- Unfolding equivalence for `HasMonoidalTrivialCofibrations`. -/
lemma hasMonoidalTrivialCofibrations_iff [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] :
    HasMonoidalTrivialCofibrations C ↔
      (∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g]
          [WeakEquivalence f], WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom) ∧
        (∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g]
          [WeakEquivalence g], WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom) :=
  ⟨fun h ↦ ⟨h.weakEquivalence_pushoutProduct_left, h.weakEquivalence_pushoutProduct_right⟩,
    fun h ↦ ⟨h.1, h.2⟩⟩

variable (C) in
/-- Propositional equality characterizing `HasMonoidalTrivialCofibrations`. -/
lemma hasMonoidalTrivialCofibrations_def [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] :
    HasMonoidalTrivialCofibrations C =
      ((∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g]
          [WeakEquivalence f], WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom) ∧
        (∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g]
          [WeakEquivalence g], WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom)) :=
  propext hasMonoidalTrivialCofibrations_iff

/-- In a category with monoidal trivial cofibrations, the pushout-product of a trivial cofibration
on the left with a cofibration on the right is a weak equivalence. -/
scoped instance instWeakEquivalencePushoutProductLeft [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] [HasMonoidalTrivialCofibrations C]
    {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g] [WeakEquivalence f] :
    WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom :=
  HasMonoidalTrivialCofibrations.weakEquivalence_pushoutProduct_left f g

/-- In a category with monoidal trivial cofibrations, the pushout-product of a cofibration on the
left with a trivial cofibration on the right is a weak equivalence. -/
scoped instance instWeakEquivalencePushoutProductRight [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] [HasMonoidalTrivialCofibrations C]
    {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [Cofibration f] [Cofibration g] [WeakEquivalence g] :
    WeakEquivalence (Arrow.mk f □ Arrow.mk g).hom :=
  HasMonoidalTrivialCofibrations.weakEquivalence_pushoutProduct_right f g

/-- The pushout-product of a trivial cofibration on the left with a cofibration on the right
belongs to `trivialCofibrations C`. -/
theorem mem_trivialCofibrations_pushoutProduct_left [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] [HasMonoidalCofibrations C]
    [HasMonoidalTrivialCofibrations C] {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y)
    [Cofibration f] [Cofibration g] [WeakEquivalence f] :
    trivialCofibrations C (Arrow.mk f □ Arrow.mk g).hom :=
  mem_trivialCofibrations (Arrow.mk f □ Arrow.mk g).hom

/-- The pushout-product of a cofibration on the left with a trivial cofibration on the right
belongs to `trivialCofibrations C`. -/
theorem mem_trivialCofibrations_pushoutProduct_right [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] [HasMonoidalCofibrations C]
    [HasMonoidalTrivialCofibrations C] {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y)
    [Cofibration f] [Cofibration g] [WeakEquivalence g] :
    trivialCofibrations C (Arrow.mk f □ Arrow.mk g).hom :=
  mem_trivialCofibrations (Arrow.mk f □ Arrow.mk g).hom

end MonoidalCofibrationDefs

section TensorPreservesInitial

/-- A monoidal category satisfies `TensorPreservesInitial` if tensoring on either side with any
object sends initial objects to initial objects. -/
class TensorPreservesInitial (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop where
  /-- Left tensoring $X \otimes -$ preserves initial objects. -/
  isInitial_tensorLeft : ∀ (X : C) {I : C}, IsInitial I → Nonempty (IsInitial (X ⊗ I))
  /-- Right tensoring $- \otimes X$ preserves initial objects. -/
  isInitial_tensorRight : ∀ (X : C) {I : C}, IsInitial I → Nonempty (IsInitial (I ⊗ X))

/-- Unfolding equivalence for `TensorPreservesInitial`. -/
lemma tensorPreservesInitial_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    TensorPreservesInitial C ↔
      (∀ (X : C) {I : C}, IsInitial I → Nonempty (IsInitial (X ⊗ I))) ∧
        (∀ (X : C) {I : C}, IsInitial I → Nonempty (IsInitial (I ⊗ X))) :=
  ⟨fun h ↦ ⟨h.isInitial_tensorLeft, h.isInitial_tensorRight⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Propositional equality characterizing `TensorPreservesInitial`. -/
lemma tensorPreservesInitial_def (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    TensorPreservesInitial C =
      ((∀ (X : C) {I : C}, IsInitial I → Nonempty (IsInitial (X ⊗ I))) ∧
        (∀ (X : C) {I : C}, IsInitial I → Nonempty (IsInitial (I ⊗ X)))) :=
  propext tensorPreservesInitial_iff

/-- Chosen `IsInitial (X ⊗ I)` witness extracted from `[TensorPreservesInitial C]`. -/
noncomputable def TensorPreservesInitial.isInitialTensorLeft {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [TensorPreservesInitial C] (X : C) {I : C} (hI : IsInitial I) :
    IsInitial (X ⊗ I) :=
  (TensorPreservesInitial.isInitial_tensorLeft X hI).some

/-- Chosen `IsInitial (I ⊗ X)` witness extracted from `[TensorPreservesInitial C]`. -/
noncomputable def TensorPreservesInitial.isInitialTensorRight {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [TensorPreservesInitial C] (X : C) {I : C} (hI : IsInitial I) :
    IsInitial (I ⊗ X) :=
  (TensorPreservesInitial.isInitial_tensorRight X hI).some

/-- Any braided monoidal closed category preserves initial objects in both tensor variables,
because `tensorLeft X` is a left adjoint via `ihom.adjunction X` and the braiding transports
initiality to `tensorRight X`. -/
instance instTensorPreservesInitialOfMonoidalClosed {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C] :
    TensorPreservesInitial C where
  isInitial_tensorLeft X _ hI := by
    have : (tensorLeft X).IsLeftAdjoint := ⟨ihom X, ⟨ihom.adjunction X⟩⟩
    exact ⟨IsInitial.isInitialObj (tensorLeft X) _ hI⟩
  isInitial_tensorRight X _ hI := by
    have : (tensorLeft X).IsLeftAdjoint := ⟨ihom X, ⟨ihom.adjunction X⟩⟩
    exact ⟨(IsInitial.isInitialObj (tensorLeft X) _ hI).ofIso (β_ _ X).symm⟩

/-- Any Cartesian monoidal closed category preserves initial objects in both tensor variables. -/
instance instTensorPreservesInitialOfCartesianMonoidalClosed {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] :
    TensorPreservesInitial C where
  isInitial_tensorLeft X _ hI := ⟨hI.ofIso (zeroMul hI).symm⟩
  isInitial_tensorRight X I hI :=
    let swapIso : I ⊗ X ≅ X ⊗ I :=
      { hom := CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd I X) (CartesianMonoidalCategory.fst I X)
        inv := CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd X I) (CartesianMonoidalCategory.fst X I) }
    ⟨(hI.ofIso (zeroMul hI).symm).ofIso swapIso.symm⟩

end TensorPreservesInitial

section GeneralInitialAndIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

/-- In any monoidal category with pushouts, if $I$, $I \otimes X$, and $I \otimes Y$ are initial,
then the pushout-product $(\mathrm{Arrow.mk}\,(h_I.\mathrm{to}\, W)) \mathbin{\square}
\mathrm{Arrow.mk}\, g$ is canonically isomorphic to $\mathrm{Arrow.mk}\,(W \triangleleft g)$. -/
noncomputable def isInitialLeftIso {I W X Y : C} (hI : IsInitial I) (g : X ⟶ Y)
    (hIX : IsInitial (I ⊗ X)) (hIY : IsInitial (I ⊗ Y)) :
    (Arrow.mk (hI.to W) □ Arrow.mk g) ≅ Arrow.mk (W ◁ g) :=
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (hI.to W) g
  { hom :=
      { left := sq.isPushout.desc (𝟙 (W ⊗ X)) (hIY.to (W ⊗ X)) (hIX.hom_ext _ _)
        right := 𝟙 (W ⊗ Y)
        w := sq.hom_ext
          (by change sq.inl ≫ sq.isPushout.desc _ _ _ ≫ (W ◁ g) = sq.inl ≫ sq.ι ≫ 𝟙 (W ⊗ Y); simp)
          (hIY.hom_ext _ _) }
    inv :=
      { left := sq.inl
        right := 𝟙 (W ⊗ Y)
        w := by change sq.inl ≫ sq.ι = (W ◁ g) ≫ 𝟙 (W ⊗ Y); simp }
    hom_inv_id := by
      ext
      · change sq.isPushout.desc _ _ _ ≫ sq.inl = 𝟙 sq.pt
        exact sq.hom_ext (by simp) (hIY.hom_ext _ _)
      · exact Category.comp_id (𝟙 (W ⊗ Y))
    inv_hom_id := by
      ext
      · exact sq.isPushout.inl_desc _ _ _
      · exact Category.comp_id (𝟙 (W ⊗ Y)) }

/-- Left component of the forward morphism of `isInitialLeftIso`. -/
@[simp, grind =]
lemma isInitialLeftIso_hom_left {I W X Y : C} (hI : IsInitial I) (g : X ⟶ Y)
    (hIX : IsInitial (I ⊗ X)) (hIY : IsInitial (I ⊗ Y)) :
    (isInitialLeftIso hI g hIX hIY).hom.left =
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (hI.to W) g).isPushout.desc
        (𝟙 (W ⊗ X)) (hIY.to (W ⊗ X)) (hIX.hom_ext _ _) := by
  rfl

/-- Left component of the inverse morphism of `isInitialLeftIso`. -/
@[simp, grind =]
lemma isInitialLeftIso_inv_left {I W X Y : C} (hI : IsInitial I) (g : X ⟶ Y)
    (hIX : IsInitial (I ⊗ X)) (hIY : IsInitial (I ⊗ Y)) :
    (isInitialLeftIso hI g hIX hIY).inv.left =
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (hI.to W) g).inl := by
  rfl

/-- Right component of the forward morphism of `isInitialLeftIso`. -/
@[simp, grind =]
lemma isInitialLeftIso_hom_right {I W X Y : C} (hI : IsInitial I) (g : X ⟶ Y)
    (hIX : IsInitial (I ⊗ X)) (hIY : IsInitial (I ⊗ Y)) :
    (isInitialLeftIso (W := W) hI g hIX hIY).hom.right = 𝟙 (W ⊗ Y) := by
  rfl

/-- Right component of the inverse morphism of `isInitialLeftIso`. -/
@[simp, grind =]
lemma isInitialLeftIso_inv_right {I W X Y : C} (hI : IsInitial I) (g : X ⟶ Y)
    (hIX : IsInitial (I ⊗ X)) (hIY : IsInitial (I ⊗ Y)) :
    (isInitialLeftIso (W := W) hI g hIX hIY).inv.right = 𝟙 (W ⊗ Y) := by
  rfl

/-- In any monoidal category with pushouts, if $I$, $A \otimes I$, and $B \otimes I$ are initial,
then the pushout-product $\mathrm{Arrow.mk}\, f \mathbin{\square}
\mathrm{Arrow.mk}\,(h_I.\mathrm{to}\, W)$ is canonically isomorphic to
$\mathrm{Arrow.mk}\,(f \triangleright W)$. -/
noncomputable def isInitialRightIso {I A B W : C} (f : A ⟶ B) (hI : IsInitial I)
    (hAI : IsInitial (A ⊗ I)) (hBI : IsInitial (B ⊗ I)) :
    (Arrow.mk f □ Arrow.mk (hI.to W)) ≅ Arrow.mk (f ▷ W) :=
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor C) f (hI.to W)
  { hom :=
      { left := sq.isPushout.desc (hBI.to (A ⊗ W)) (𝟙 (A ⊗ W)) (hAI.hom_ext _ _)
        right := 𝟙 (B ⊗ W)
        w := sq.hom_ext (hBI.hom_ext _ _)
          (by change sq.inr ≫ sq.isPushout.desc _ _ _ ≫ (f ▷ W) = sq.inr ≫ sq.ι ≫ 𝟙 (B ⊗ W); simp) }
    inv :=
      { left := sq.inr
        right := 𝟙 (B ⊗ W)
        w := by change sq.inr ≫ sq.ι = (f ▷ W) ≫ 𝟙 (B ⊗ W); simp }
    hom_inv_id := by
      ext
      · change sq.isPushout.desc _ _ _ ≫ sq.inr = 𝟙 sq.pt
        exact sq.hom_ext (hBI.hom_ext _ _) (by simp)
      · exact Category.comp_id (𝟙 (B ⊗ W))
    inv_hom_id := by
      ext
      · exact sq.isPushout.inr_desc _ _ _
      · exact Category.comp_id (𝟙 (B ⊗ W)) }

/-- Left component of the forward morphism of `isInitialRightIso`. -/
@[simp, grind =]
lemma isInitialRightIso_hom_left {I A B W : C} (f : A ⟶ B) (hI : IsInitial I)
    (hAI : IsInitial (A ⊗ I)) (hBI : IsInitial (B ⊗ I)) :
    (isInitialRightIso f hI hAI hBI).hom.left =
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) f (hI.to W)).isPushout.desc
        (hBI.to (A ⊗ W)) (𝟙 (A ⊗ W)) (hAI.hom_ext _ _) := by
  rfl

/-- Left component of the inverse morphism of `isInitialRightIso`. -/
@[simp, grind =]
lemma isInitialRightIso_inv_left {I A B W : C} (f : A ⟶ B) (hI : IsInitial I)
    (hAI : IsInitial (A ⊗ I)) (hBI : IsInitial (B ⊗ I)) :
    (isInitialRightIso f hI hAI hBI).inv.left =
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) f (hI.to W)).inr := by
  rfl

/-- Right component of the forward morphism of `isInitialRightIso`. -/
@[simp, grind =]
lemma isInitialRightIso_hom_right {I A B W : C} (f : A ⟶ B) (hI : IsInitial I)
    (hAI : IsInitial (A ⊗ I)) (hBI : IsInitial (B ⊗ I)) :
    (isInitialRightIso (W := W) f hI hAI hBI).hom.right = 𝟙 (B ⊗ W) := by
  rfl

/-- Right component of the inverse morphism of `isInitialRightIso`. -/
@[simp, grind =]
lemma isInitialRightIso_inv_right {I A B W : C} (f : A ⟶ B) (hI : IsInitial I)
    (hAI : IsInitial (A ⊗ I)) (hBI : IsInitial (B ⊗ I)) :
    (isInitialRightIso (W := W) f hI hAI hBI).inv.right = 𝟙 (B ⊗ W) := by
  rfl

/-- Specialization of `isInitialLeftIso` to `⊥_ C` under `[TensorPreservesInitial C]`. -/
noncomputable def initialWhiskerLeftIso [HasInitial C] [TensorPreservesInitial C]
    (W : C) {X Y : C} (g : X ⟶ Y) :
    (Arrow.mk (initial.to W) □ Arrow.mk g) ≅ Arrow.mk (W ◁ g) :=
  isInitialLeftIso initialIsInitial g
    (TensorPreservesInitial.isInitialTensorRight X initialIsInitial)
    (TensorPreservesInitial.isInitialTensorRight Y initialIsInitial)

/-- Specialization of `isInitialRightIso` to `⊥_ C` under `[TensorPreservesInitial C]`. -/
noncomputable def initialWhiskerRightIso [HasInitial C] [TensorPreservesInitial C]
    {A B : C} (f : A ⟶ B) (W : C) :
    (Arrow.mk f □ Arrow.mk (initial.to W)) ≅ Arrow.mk (f ▷ W) :=
  isInitialRightIso f initialIsInitial
    (TensorPreservesInitial.isInitialTensorLeft A initialIsInitial)
    (TensorPreservesInitial.isInitialTensorLeft B initialIsInitial)

/-- In any monoidal category with pushouts, the pushout-product $f \mathbin{\square} g$ is an
isomorphism whenever $f$ is an isomorphism. -/
theorem isIso_pushoutProduct_left {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [IsIso f] :
    IsIso (Arrow.mk f □ Arrow.mk g).hom := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor C) f g
  refine ⟨⟨(inv f ▷ Y) ≫ sq.inr, sq.hom_ext ?_ ?_, ?_⟩⟩
  · have hw : (f ▷ X) ≫ sq.inl = (A ◁ g) ≫ sq.inr := sq.isPushout.w
    have hex : (B ◁ g) ≫ (inv f ▷ Y) = (inv f ▷ X) ≫ (A ◁ g) := whisker_exchange (inv f) g
    calc sq.inl ≫ sq.ι ≫ (inv f ▷ Y) ≫ sq.inr
        = ((B ◁ g) ≫ (inv f ▷ Y)) ≫ sq.inr := by simp
      _ = (inv f ▷ X) ≫ (A ◁ g) ≫ sq.inr := by rw [hex, Category.assoc]
      _ = (inv f ▷ X) ≫ (f ▷ X) ≫ sq.inl := by rw [← hw]
      _ = sq.inl ≫ 𝟙 sq.pt := by simp [← comp_whiskerRight_assoc]
  · calc sq.inr ≫ sq.ι ≫ (inv f ▷ Y) ≫ sq.inr
        = (f ▷ Y) ≫ (inv f ▷ Y) ≫ sq.inr := by simp
      _ = sq.inr ≫ 𝟙 sq.pt := by simp [← comp_whiskerRight_assoc]
  · calc ((inv f ▷ Y) ≫ sq.inr) ≫ sq.ι
        = (inv f ▷ Y) ≫ (f ▷ Y) := by simp
      _ = 𝟙 (B ⊗ Y) := by simp [← comp_whiskerRight]

/-- In any monoidal category with pushouts, the pushout-product $f \mathbin{\square} g$ is an
isomorphism whenever $g$ is an isomorphism. -/
theorem isIso_pushoutProduct_right {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y) [IsIso g] :
    IsIso (Arrow.mk f □ Arrow.mk g).hom := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor C) f g
  refine ⟨⟨(B ◁ inv g) ≫ sq.inl, sq.hom_ext ?_ ?_, ?_⟩⟩
  · calc sq.inl ≫ sq.ι ≫ (B ◁ inv g) ≫ sq.inl
        = (B ◁ g) ≫ (B ◁ inv g) ≫ sq.inl := by simp
      _ = sq.inl ≫ 𝟙 sq.pt := by simp [← whiskerLeft_comp_assoc]
  · have hw : (f ▷ X) ≫ sq.inl = (A ◁ g) ≫ sq.inr := sq.isPushout.w
    have hex : (f ▷ Y) ≫ (B ◁ inv g) = (A ◁ inv g) ≫ (f ▷ X) := (whisker_exchange f (inv g)).symm
    calc sq.inr ≫ sq.ι ≫ (B ◁ inv g) ≫ sq.inl
        = ((f ▷ Y) ≫ (B ◁ inv g)) ≫ sq.inl := by simp
      _ = (A ◁ inv g) ≫ (f ▷ X) ≫ sq.inl := by rw [hex, Category.assoc]
      _ = (A ◁ inv g) ≫ (A ◁ g) ≫ sq.inr := by rw [hw]
      _ = sq.inr ≫ 𝟙 sq.pt := by simp [← whiskerLeft_comp_assoc]
  · calc ((B ◁ inv g) ≫ sq.inl) ≫ sq.ι
        = (B ◁ inv g) ≫ (B ◁ g) := by simp
      _ = 𝟙 (B ⊗ Y) := by simp [← whiskerLeft_comp]

end GeneralInitialAndIso

section WhiskeringAndTensorPowers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]
  [HasInitial C] [TensorPreservesInitial C] [CategoryWithCofibrations C]

/-- Left whiskering a cofibration $g : X \to Y$ by a cofibrant object $W$ preserves cofibrations. -/
@[scoped instance]
theorem cofibration_whiskerLeft [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    (W : C) {X Y : C} (g : X ⟶ Y) [IsCofibrant W] [Cofibration g] :
    Cofibration (W ◁ g) := by
  have hcof : Cofibration (Arrow.mk (initial.to W) □ Arrow.mk g).hom := inferInstance
  rw [cofibration_iff] at hcof ⊢
  exact ((cofibrations C).arrow_mk_iso_iff (initialWhiskerLeftIso W g)).1 hcof

/-- Right whiskering a cofibration $f : A \to B$ by a cofibrant object $W$ preserves
cofibrations. -/
@[scoped instance]
theorem cofibration_whiskerRight [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    {A B : C} (f : A ⟶ B) (W : C) [Cofibration f] [IsCofibrant W] :
    Cofibration (f ▷ W) := by
  have hcof : Cofibration (Arrow.mk f □ Arrow.mk (initial.to W)).hom := inferInstance
  rw [cofibration_iff] at hcof ⊢
  exact ((cofibrations C).arrow_mk_iso_iff (initialWhiskerRightIso f W)).1 hcof

/-- Left whiskering a trivial cofibration $g : X \to Y$ by a cofibrant object $W$ yields a weak
equivalence. -/
@[scoped instance]
theorem weakEquivalence_whiskerLeft [CategoryWithWeakEquivalences C]
    [(weakEquivalences C).RespectsIso] [HasMonoidalTrivialCofibrations C]
    (W : C) {X Y : C} (g : X ⟶ Y) [IsCofibrant W] [Cofibration g] [WeakEquivalence g] :
    WeakEquivalence (W ◁ g) := by
  have hw : WeakEquivalence (Arrow.mk (initial.to W) □ Arrow.mk g).hom := inferInstance
  rw [weakEquivalence_iff] at hw ⊢
  exact ((weakEquivalences C).arrow_mk_iso_iff (initialWhiskerLeftIso W g)).1 hw

/-- Right whiskering a trivial cofibration $f : A \to B$ by a cofibrant object $W$ yields a weak
equivalence. -/
@[scoped instance]
theorem weakEquivalence_whiskerRight [CategoryWithWeakEquivalences C]
    [(weakEquivalences C).RespectsIso] [HasMonoidalTrivialCofibrations C]
    {A B : C} (f : A ⟶ B) (W : C) [Cofibration f] [WeakEquivalence f] [IsCofibrant W] :
    WeakEquivalence (f ▷ W) := by
  have hw : WeakEquivalence (Arrow.mk f □ Arrow.mk (initial.to W)).hom := inferInstance
  rw [weakEquivalence_iff] at hw ⊢
  exact ((weakEquivalences C).arrow_mk_iso_iff (initialWhiskerRightIso f W)).1 hw

/-- Left whiskering a trivial cofibration by a cofibrant object yields a trivial cofibration. -/
theorem mem_trivialCofibrations_whiskerLeft [CategoryWithWeakEquivalences C]
    [(cofibrations C).RespectsIso] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    (W : C) {X Y : C} (g : X ⟶ Y) [IsCofibrant W] [Cofibration g] [WeakEquivalence g] :
    trivialCofibrations C (W ◁ g) :=
  mem_trivialCofibrations (W ◁ g)

/-- Right whiskering a trivial cofibration by a cofibrant object yields a trivial cofibration. -/
theorem mem_trivialCofibrations_whiskerRight [CategoryWithWeakEquivalences C]
    [(cofibrations C).RespectsIso] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    {A B : C} (f : A ⟶ B) (W : C) [Cofibration f] [WeakEquivalence f] [IsCofibrant W] :
    trivialCofibrations C (f ▷ W) :=
  mem_trivialCofibrations (f ▷ W)

/-- If $f : A_1 \to A_2$ and $g : B_1 \to B_2$ are cofibrations with cofibrant domains $A_1$ and
$B_1$, then their tensor product $f \otimes g$ is a cofibration. -/
@[scoped instance]
theorem cofibration_tensorHom [(cofibrations C).IsStableUnderComposition]
    [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂)
    [Cofibration f] [Cofibration g] [IsCofibrant A₁] [IsCofibrant B₁] :
    Cofibration (f ⊗ₘ g) := by
  have : IsCofibrant A₂ := isCofibrant_of_cofibration f
  rw [tensorHom_def]
  infer_instance

/-- If $f : A_1 \to A_2$ and $g : B_1 \to B_2$ are trivial cofibrations with cofibrant domains
$A_1$ and $B_1$, then their tensor product $f \otimes g$ is a weak equivalence. -/
@[scoped instance]
theorem weakEquivalence_tensorHom [CategoryWithWeakEquivalences C]
    [(cofibrations C).IsStableUnderComposition]
    [(weakEquivalences C).IsStableUnderComposition] [(weakEquivalences C).RespectsIso]
    [HasMonoidalTrivialCofibrations C]
    {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂)
    [Cofibration f] [Cofibration g] [WeakEquivalence f] [WeakEquivalence g]
    [IsCofibrant A₁] [IsCofibrant B₁] :
    WeakEquivalence (f ⊗ₘ g) := by
  have : IsCofibrant A₂ := isCofibrant_of_cofibration f
  rw [tensorHom_def]
  infer_instance

/-- If $f : A_1 \to A_2$ and $g : B_1 \to B_2$ are trivial cofibrations with cofibrant domains,
then $f \otimes g$ belongs to `trivialCofibrations C`. -/
theorem mem_trivialCofibrations_tensorHom [CategoryWithWeakEquivalences C]
    [(cofibrations C).IsStableUnderComposition] [(cofibrations C).RespectsIso]
    [(weakEquivalences C).IsStableUnderComposition] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂)
    [Cofibration f] [Cofibration g] [WeakEquivalence f] [WeakEquivalence g]
    [IsCofibrant A₁] [IsCofibrant B₁] :
    trivialCofibrations C (f ⊗ₘ g) :=
  mem_trivialCofibrations (f ⊗ₘ g)

/-- The tensor product $X \otimes Y$ of two cofibrant objects is cofibrant. -/
theorem isCofibrant_tensorObj [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) :=
  (isCofibrant_iff_of_isInitial (X ◁ initial.to Y)
    (TensorPreservesInitial.isInitialTensorLeft X initialIsInitial)).2 inferInstance

/-- For any cofibrant object $X$ and any $n \ge 1$, the tensor power `TauCeti.tensorPow X n` is
cofibrant without requiring the monoidal unit `𝟙_ C` to be cofibrant. -/
theorem isCofibrant_tensorPow_of_pos [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    (X : C) [hX : IsCofibrant X] {n : ℕ} (hn : 1 ≤ n) :
    IsCofibrant (TauCeti.tensorPow X n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [isCofibrant_iff, cofibration_iff] at hX ⊢
    have heq : 𝟙 (⊥_ C) ≫ initial.to X = initial.to (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom :=
      initialIsInitial.hom_ext _ _
    exact ((cofibrations C).arrow_mk_iso_iff (Arrow.isoMk (Iso.refl (⊥_ C)) (ρ_ X) heq)).2 hX
  | succ k ih =>
    have : IsCofibrant (TauCeti.tensorPow X (k + 1)) := ih (Nat.succ_pos k)
    exact isCofibrant_tensorObj X (TauCeti.tensorPow X (k + 1))

/-- If both the monoidal unit `𝟙_ C` and $X$ are cofibrant, then `TauCeti.tensorPow X n` is
cofibrant for every $n \in \mathbb{N}$. -/
theorem isCofibrant_tensorPow [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    (X : C) [hUnit : IsCofibrant (𝟙_ C)] [IsCofibrant X] (n : ℕ) :
    IsCofibrant (TauCeti.tensorPow X n) := by
  rcases n with _ | k
  · exact hUnit
  · exact isCofibrant_tensorPow_of_pos X (Nat.succ_pos k)

/-- If $X$ is cofibrant and $f : X \to Y$ is a cofibration, then `TauCeti.tensorPowMap f n` is a
cofibration for every $n \in \mathbb{N}$ (without assuming `IsCofibrant (𝟙_ C)`). -/
theorem cofibration_tensorPowMap [(cofibrations C).IsMultiplicative]
    [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [hf : Cofibration f] (n : ℕ) :
    Cofibration (TauCeti.tensorPowMap f n) := by
  rcases n with _ | k
  · rw [TauCeti.tensorPowMap_zero, cofibration_iff]
    exact MorphismProperty.id_mem (cofibrations C) (𝟙_ C)
  · induction k with
    | zero =>
      rw [tensorPowMap_one, cofibration_iff]
      rw [cofibration_iff] at hf
      exact ((cofibrations C).arrow_mk_iso_iff
        (Arrow.isoMk (ρ_ X) (ρ_ Y) (rightUnitor_naturality f).symm)).2 hf
    | succ k ih =>
      have : IsCofibrant (TauCeti.tensorPow X (k + 1)) :=
        isCofibrant_tensorPow_of_pos X (Nat.succ_pos k)
      rw [TauCeti.tensorPowMap_succ]
      exact cofibration_tensorHom f (TauCeti.tensorPowMap f (k + 1))

/-- If $X$ is cofibrant and $f : X \to Y$ is a trivial cofibration, then
`TauCeti.tensorPowMap f n` is a weak equivalence for every $n \ge 1$. -/
theorem weakEquivalence_tensorPowMap_of_pos [CategoryWithWeakEquivalences C]
    [(cofibrations C).IsMultiplicative] [(cofibrations C).RespectsIso]
    [(weakEquivalences C).IsStableUnderComposition] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] [hw : WeakEquivalence f]
    {n : ℕ} (hn : 1 ≤ n) :
    WeakEquivalence (TauCeti.tensorPowMap f n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [tensorPowMap_one, weakEquivalence_iff]
    rw [weakEquivalence_iff] at hw
    exact ((weakEquivalences C).arrow_mk_iso_iff
      (Arrow.isoMk (ρ_ X) (ρ_ Y) (rightUnitor_naturality f).symm)).2 hw
  | succ k ih =>
    have : IsCofibrant (TauCeti.tensorPow X (k + 1)) :=
      isCofibrant_tensorPow_of_pos X (Nat.succ_pos k)
    have : Cofibration (TauCeti.tensorPowMap f (k + 1)) := cofibration_tensorPowMap f (k + 1)
    have : WeakEquivalence (TauCeti.tensorPowMap f (k + 1)) := ih (Nat.succ_pos k)
    rw [TauCeti.tensorPowMap_succ]
    exact weakEquivalence_tensorHom f (TauCeti.tensorPowMap f (k + 1))

/-- If $X$ is cofibrant, $f : X \to Y$ is a trivial cofibration, and weak equivalences are
multiplicative, then `TauCeti.tensorPowMap f n` is a weak equivalence for all $n \in \mathbb{N}$. -/
theorem weakEquivalence_tensorPowMap [CategoryWithWeakEquivalences C]
    [(cofibrations C).IsMultiplicative] [(cofibrations C).RespectsIso]
    [(weakEquivalences C).IsMultiplicative] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [Cofibration f] [WeakEquivalence f] (n : ℕ) :
    WeakEquivalence (TauCeti.tensorPowMap f n) := by
  rcases n with _ | k
  · rw [TauCeti.tensorPowMap_zero, weakEquivalence_iff]
    exact MorphismProperty.id_mem (weakEquivalences C) (𝟙_ C)
  · exact weakEquivalence_tensorPowMap_of_pos f (Nat.succ_pos k)

end WhiskeringAndTensorPowers

section TypePushoutProduct

private lemma mono_whiskerRight_of_mono {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {A B : C} (f : A ⟶ B) (X : C) [Mono f] :
    Mono (f ▷ X) :=
  ⟨fun u v huv ↦ CartesianMonoidalCategory.hom_ext u v
    ((cancel_mono f).1 (by
      have h := huv =≫ CartesianMonoidalCategory.fst B X
      rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, ← Category.assoc] at h))
    (by
      have h := huv =≫ CartesianMonoidalCategory.snd B X
      rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd] at h)⟩

private lemma mono_whiskerLeft_of_mono {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (B : C) {X Y : C} (g : X ⟶ Y) [Mono g] :
    Mono (B ◁ g) :=
  ⟨fun u v huv ↦ CartesianMonoidalCategory.hom_ext u v
    (by
      have h := huv =≫ CartesianMonoidalCategory.fst B Y
      rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] at h)
    ((cancel_mono g).1 (by
      have h := huv =≫ CartesianMonoidalCategory.snd B Y
      rwa [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        ← Category.assoc, ← Category.assoc] at h))⟩

/-- In `Type u`, the pushout-product of two monomorphisms is a monomorphism. -/
theorem mono_pushoutProduct_hom {A B X Y : Type u} (f : A ⟶ B) (g : X ⟶ Y)
    [Mono f] [Mono g] : Mono (Arrow.mk f □ Arrow.mk g).hom := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor (Type u)) f g
  have hmono_fx : Mono (f ▷ X) := mono_whiskerRight_of_mono f X
  have hmono_fy : Mono (f ▷ Y) := mono_whiskerRight_of_mono f Y
  have hmono_bg : Mono (B ◁ g) := mono_whiskerLeft_of_mono B g
  have hfac₁ : ∀ s : PullbackCone (B ◁ g) (f ▷ Y),
      CartesianMonoidalCategory.lift
        (s.snd ≫ CartesianMonoidalCategory.fst A Y)
        (s.fst ≫ CartesianMonoidalCategory.snd B X) ≫ (f ▷ X) = s.fst :=
    fun s ↦ CartesianMonoidalCategory.hom_ext _ _
      (by
        have h1 := s.condition =≫ CartesianMonoidalCategory.fst B Y
        rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc] at h1
        simpa [CartesianMonoidalCategory.whiskerRight_fst] using h1.symm)
      (by simp)
  have hpb : IsPullback (((curriedTensor (Type u)).map f).app X)
      (((curriedTensor (Type u)).obj A).map g) (B ◁ g) (f ▷ Y) :=
    { w := (whisker_exchange f g).symm
      isLimit' := ⟨PullbackCone.IsLimit.mk (whisker_exchange f g).symm
        (fun s ↦ CartesianMonoidalCategory.lift
          (s.snd ≫ CartesianMonoidalCategory.fst A Y)
          (s.fst ≫ CartesianMonoidalCategory.snd B X))
        hfac₁
        (fun s ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
          have h2 := s.condition =≫ CartesianMonoidalCategory.snd B Y
          rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.whiskerRight_snd, ← Category.assoc] at h2
          simpa [CartesianMonoidalCategory.whiskerLeft_snd] using h2))
        (fun s m hm₁ _ ↦ (@cancel_mono _ _ _ _ _ (f ▷ X) hmono_fx _ _).1
          (hm₁.trans (hfac₁ s).symm))⟩ }
  exact @Types.mono_of_isPushout_of_isPullback _ _ _ _ _ _ _ _ _ _ sq.isPushout _ _ hpb
    sq.inl_ι sq.inr_ι hmono_bg
    (fun _ _ _ _ h ↦ (mono_iff_injective (f ▷ Y)).1 hmono_fy h)

end TypePushoutProduct

section MonoTypeWitnesses

/-- Concrete `CategoryWithCofibrations` structure on `Type u` whose cofibrations are the
monomorphisms (injective maps). -/
@[expose, instance_reducible]
def monoCategoryWithCofibrations : CategoryWithCofibrations (Type u) where
  cofibrations := MorphismProperty.monomorphisms (Type u)

/-- Definitional equality for `monoCategoryWithCofibrations`. -/
lemma monoCategoryWithCofibrations_def :
    monoCategoryWithCofibrations.{u} =
      { cofibrations := MorphismProperty.monomorphisms (Type u) } := rfl

/-- Concrete `CategoryWithWeakEquivalences` structure on `Type u` whose weak equivalences are the
isomorphisms (bijections). -/
@[expose, instance_reducible]
def isoCategoryWithWeakEquivalences : CategoryWithWeakEquivalences (Type u) where
  weakEquivalences := MorphismProperty.isomorphisms (Type u)

/-- Definitional equality for `isoCategoryWithWeakEquivalences`. -/
lemma isoCategoryWithWeakEquivalences_def :
    isoCategoryWithWeakEquivalences.{u} =
      { weakEquivalences := MorphismProperty.isomorphisms (Type u) } := rfl

attribute [local instance] monoCategoryWithCofibrations isoCategoryWithWeakEquivalences

/-- Under `monoCategoryWithCofibrations`, a morphism in `Type u` is a cofibration iff it is a
monomorphism. -/
@[grind =]
lemma cofibration_type_iff {X Y : Type u} (f : X ⟶ Y) :
    Cofibration f ↔ Mono f := by
  rw [cofibration_iff]
  exact MorphismProperty.monomorphisms.iff f

/-- Under `isoCategoryWithWeakEquivalences`, a morphism in `Type u` is a weak equivalence iff it is
an isomorphism. -/
@[grind =]
lemma weakEquivalence_type_iff {X Y : Type u} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso f := by
  rw [weakEquivalence_iff]
  exact MorphismProperty.isomorphisms.iff f

/-- Positive witness: `Type u` with monomorphisms as cofibrations satisfies
`HasMonoidalCofibrations`. -/
theorem hasMonoidalCofibrations_type : HasMonoidalCofibrations (Type u) where
  cofibration_pushoutProduct f g hf hg := by
    have : Mono f := (cofibration_type_iff f).1 hf
    have : Mono g := (cofibration_type_iff g).1 hg
    exact (cofibration_type_iff _).2 (mono_pushoutProduct_hom f g)

/-- Positive witness: `Type u` with monomorphisms as cofibrations and isomorphisms as weak
equivalences satisfies `HasMonoidalTrivialCofibrations`. -/
theorem hasMonoidalTrivialCofibrations_type : HasMonoidalTrivialCofibrations (Type u) where
  weakEquivalence_pushoutProduct_left f g _ _ hf := by
    have : IsIso f := (weakEquivalence_type_iff f).1 hf
    exact (weakEquivalence_type_iff _).2 (isIso_pushoutProduct_left f g)
  weakEquivalence_pushoutProduct_right f g _ _ hg := by
    have : IsIso g := (weakEquivalence_type_iff g).1 hg
    exact (weakEquivalence_type_iff _).2 (isIso_pushoutProduct_right f g)

/-- Positive witness: `Type u` satisfies `TensorPreservesInitial`. -/
theorem tensorPreservesInitial_type : TensorPreservesInitial (Type u) := inferInstance

/-- Boolean negation as an endomorphism in `Type`, serving as an active nontrivial cofibration and
weak equivalence on `[Nontrivial Bool]`. -/
@[expose]
def boolNotHom : (Bool : Type) ⟶ Bool :=
  TypeCat.ofHom (! ·)

/-- Definitional equality for `boolNotHom`. -/
lemma boolNotHom_def : boolNotHom = TypeCat.ofHom (! ·) := rfl

/-- Evaluation of `boolNotHom` on a boolean value. -/
@[simp, grind =]
lemma boolNotHom_apply (b : Bool) : boolNotHom b = !b := rfl

/-- Constant `true` endomorphism on `Bool` in `Type`, serving as a nontrivial non-cofibration. -/
@[expose]
def boolConstTrueHom : (Bool : Type) ⟶ Bool :=
  TypeCat.ofHom (fun _ ↦ true)

/-- Definitional equality for `boolConstTrueHom`. -/
lemma boolConstTrueHom_def : boolConstTrueHom = TypeCat.ofHom (fun _ ↦ true) := rfl

/-- Evaluation of `boolConstTrueHom` on a boolean value. -/
@[simp, grind =]
lemma boolConstTrueHom_apply (b : Bool) : boolConstTrueHom b = true := rfl

/-- Every object of `Type`, and in particular `[Nontrivial Bool]`, is cofibrant with respect to
monomorphisms. -/
theorem isCofibrant_bool : IsCofibrant (Bool : Type) := by
  rw [isCofibrant_iff, cofibration_type_iff, mono_iff_injective]
  intro x _ _
  exact PEmpty.elim (initial.to PEmpty x)

/-- Boolean negation `boolNotHom` is a cofibration in `Type`. -/
theorem cofibration_boolNot : Cofibration boolNotHom := by
  rw [cofibration_type_iff, mono_iff_injective]
  intro a b h
  simpa using h

/-- Boolean negation `boolNotHom` is an involutive isomorphism, hence a weak equivalence. -/
theorem weakEquivalence_boolNot : WeakEquivalence boolNotHom :=
  (weakEquivalence_type_iff _).2 ⟨⟨boolNotHom, by ext b; cases b <;> rfl,
    by ext b; cases b <;> rfl⟩⟩

/-- Active positive witness: for every $n \in \mathbb{N}$, the $n$-th tensor power of boolean
negation on the nontrivial carrier `Bool` is a cofibration. -/
theorem cofibration_tensorPowMap_boolNot (n : ℕ) :
    Cofibration (TauCeti.tensorPowMap boolNotHom n) := by
  have : HasMonoidalCofibrations Type := hasMonoidalCofibrations_type
  have : (cofibrations Type).IsMultiplicative :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).IsMultiplicative
  have : (cofibrations Type).RespectsIso :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).RespectsIso
  have : IsCofibrant (Bool : Type) := isCofibrant_bool
  have : Cofibration boolNotHom := cofibration_boolNot
  exact cofibration_tensorPowMap boolNotHom n

/-- Active positive witness: for every $n \in \mathbb{N}$, the $n$-th tensor power of boolean
negation on `[Nontrivial Bool]` is a weak equivalence. -/
theorem weakEquivalence_tensorPowMap_boolNot (n : ℕ) :
    WeakEquivalence (TauCeti.tensorPowMap boolNotHom n) := by
  have : HasMonoidalCofibrations Type := hasMonoidalCofibrations_type
  have : HasMonoidalTrivialCofibrations Type := hasMonoidalTrivialCofibrations_type
  have : (cofibrations Type).IsMultiplicative :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).IsMultiplicative
  have : (cofibrations Type).RespectsIso :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).RespectsIso
  have : (weakEquivalences Type).IsMultiplicative :=
    inferInstanceAs (MorphismProperty.isomorphisms Type).IsMultiplicative
  have : (weakEquivalences Type).RespectsIso :=
    inferInstanceAs (MorphismProperty.isomorphisms Type).RespectsIso
  have : IsCofibrant (Bool : Type) := isCofibrant_bool
  have : Cofibration boolNotHom := cofibration_boolNot
  have : WeakEquivalence boolNotHom := weakEquivalence_boolNot
  exact weakEquivalence_tensorPowMap boolNotHom n

/-- Negative separation witness: the constant map `boolConstTrueHom` on `[Nontrivial Bool]` is not
a cofibration. -/
theorem not_cofibration_boolConstTrue : ¬ Cofibration boolConstTrueHom := by
  rw [cofibration_type_iff, mono_iff_injective]
  intro hinj
  have htf : true = false := hinj (rfl : boolConstTrueHom true = boolConstTrueHom false)
  exact Bool.noConfusion htf

/-- Negative separation witness on tensor powers: `TauCeti.tensorPowMap boolConstTrueHom 1` is not
a cofibration. -/
theorem not_cofibration_tensorPowMap_boolConstTrue_one :
    ¬ Cofibration (TauCeti.tensorPowMap boolConstTrueHom 1) := by
  have : (cofibrations Type).RespectsIso :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).RespectsIso
  intro hcof
  rw [tensorPowMap_one, cofibration_iff] at hcof
  have h := ((cofibrations Type).arrow_mk_iso_iff
    (Arrow.isoMk (ρ_ Bool) (ρ_ Bool) (rightUnitor_naturality boolConstTrueHom).symm)).1 hcof
  exact not_cofibration_boolConstTrue ((cofibration_iff _).2 h)

end MonoTypeWitnesses

section SubsingletonDomWitness

/-- Cofibration structure on `Type` selecting morphisms with `Subsingleton` domain, used to
separate `HasMonoidalCofibrations`. -/
@[expose, instance_reducible]
def subsingletonDomCategoryWithCofibrations : CategoryWithCofibrations Type where
  cofibrations A _ _ := Subsingleton A

/-- Definitional equality for `subsingletonDomCategoryWithCofibrations`. -/
lemma subsingletonDomCategoryWithCofibrations_def :
    subsingletonDomCategoryWithCofibrations = { cofibrations := fun A _ _ ↦ Subsingleton A } := rfl

attribute [local instance] subsingletonDomCategoryWithCofibrations

/-- Negative separation witness: `Type` equipped with `subsingletonDomCategoryWithCofibrations`
does not satisfy `HasMonoidalCofibrations`. -/
theorem not_hasMonoidalCofibrations_subsingletonDom : ¬ HasMonoidalCofibrations Type := by
  intro hmon
  let t : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
  have hf : Cofibration f := ⟨inferInstanceAs (Subsingleton PUnit)⟩
  have hprod : Cofibration (Arrow.mk f □ Arrow.mk f).hom :=
    HasMonoidalCofibrations.cofibration_pushoutProduct f f
  have hsub : Subsingleton (Arrow.mk f □ Arrow.mk f).left := hprod.mem
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) f f
  let proj : sq.pt ⟶ Bool :=
    sq.isPushout.desc (CartesianMonoidalCategory.fst Bool PUnit)
      (CartesianMonoidalCategory.fst PUnit Bool ≫ f)
      (by simp [CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc])
  let ptTrue : (PUnit : Type) ⟶ Bool ⊗ PUnit := CartesianMonoidalCategory.lift t (𝟙 PUnit)
  let ptFalse : (PUnit : Type) ⟶ Bool ⊗ PUnit := CartesianMonoidalCategory.lift f (𝟙 PUnit)
  have heqHom : ptTrue ≫ sq.inl = ptFalse ≫ sq.inl := by
    ext u
    exact @Subsingleton.elim sq.pt hsub _ _
  have heqProj : ptTrue ≫ sq.inl ≫ proj = ptFalse ≫ sq.inl ≫ proj := by
    rw [← Category.assoc, heqHom, Category.assoc]
  have h1 : ptTrue ≫ sq.inl ≫ proj = t := by simp [proj, ptTrue]
  have h2 : ptFalse ≫ sq.inl ≫ proj = f := by simp [proj, ptFalse]
  have htf : t = f := h1.symm.trans (heqProj.trans h2)
  exact Bool.noConfusion (ConcreteCategory.congr_hom htf PUnit.unit)

end SubsingletonDomWitness

section BoolOrWitness

/-- Strict monoidal category structure on the preorder category `Bool` given by boolean disjunction
`||` with unit `false`, used to separate `TensorPreservesInitial`. -/
@[expose, instance_reducible]
def boolOrMonoidal : MonoidalCategory Bool where
  tensorObj a b := a || b
  whiskerLeft a b₁ b₂ h := homOfLE (by
    have hle := leOfHom h
    cases a <;> cases b₁ <;> cases b₂ <;> first | rfl | exact hle)
  whiskerRight {a₁ a₂} h b := homOfLE (by
    have hle := leOfHom h
    cases a₁ <;> cases a₂ <;> cases b <;> first | rfl | exact hle)
  tensorHom {a₁ b₁ a₂ b₂} h₁ h₂ := homOfLE (by
    have hle₁ := leOfHom h₁
    have hle₂ := leOfHom h₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> first | rfl | exact hle₁ | exact hle₂)
  tensorUnit := false
  associator a b c := eqToIso (Bool.or_assoc a b c)
  leftUnitor a := eqToIso (Bool.false_or a)
  rightUnitor a := eqToIso (Bool.or_false a)

attribute [local instance] boolOrMonoidal

/-- Negative separation witness: the nontrivial preorder monoidal category `(Bool, ||, false)` does
not satisfy `TensorPreservesInitial`, since `false` is initial while `true || false = true` is not
initial. -/
theorem not_tensorPreservesInitial_boolOr : ¬ TensorPreservesInitial Bool := by
  intro hpres
  have hInitFalse : IsInitial (false : Bool) :=
    IsInitial.ofUniqueHom (fun b ↦ homOfLE (Bool.false_le b)) (fun _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨hInitTrue⟩ := TensorPreservesInitial.isInitial_tensorLeft true hInitFalse
  have hhom : (true : Bool) ⟶ false := hInitTrue.to false
  have hle : true ≤ false := leOfHom hhom
  exact Bool.noConfusion (le_antisymm hle (Bool.false_le true))

end BoolOrWitness

end PaperLib.HomotopicalAlgebra
