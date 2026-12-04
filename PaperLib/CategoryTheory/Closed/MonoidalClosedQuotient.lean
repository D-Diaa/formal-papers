/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Rigid
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Functor

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

/-!
# Closed Structures on Monoidal Ideal Quotients and Whiskering Congruence

This module develops the bridge between tensor ideals (`TauCeti.MonoidalIdeal`) in a monoidal
preadditive closed category `C` and internal Hom structures on the quotient category
`TauCeti.MonoidalQuotient I`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Closed.monoidalIdealBot`,
  `PaperLib.CategoryTheory.Closed.monoidalIdealTop`,
  `PaperLib.CategoryTheory.Closed.monoidalIdealInf`, the `scoped` partial order and bounded
  order instances on `TauCeti.MonoidalIdeal C`, and inclusion characterization
  `PaperLib.CategoryTheory.Closed.monoidalIdeal_le_iff`.
* `PaperLib.CategoryTheory.Closed.IsClosedCompatible`: predicate requiring `(ihom A).map` to
  preserve membership in `I` for every `A : C`.
* `PaperLib.CategoryTheory.Closed.quotientIhom`,
  `PaperLib.CategoryTheory.Closed.quotientIhomAdjunction`,
  `PaperLib.CategoryTheory.Closed.monoidalClosedOfClosedCompatible`: descent of `(ihom A)`, the
  tensor-Hom adjunction, and the `MonoidalClosed` structure to `TauCeti.MonoidalQuotient I`.
* `PaperLib.CategoryTheory.Closed.scalarTorsionIdeal`,
  `PaperLib.CategoryTheory.Closed.monoidalIdealOfTensorLeftKernel`: scalar torsion tensor ideals
  and tensor-left kernel ideals in braided monoidal preadditive categories.

## Main results

* **Whiskering and tensor congruence**:
  `PaperLib.CategoryTheory.Closed.monoidalIdeal_whisker_congruence_simp`,
  `PaperLib.CategoryTheory.Closed.monoidalIdeal_whiskerRight_congruence_simp`,
  `PaperLib.CategoryTheory.Closed.monoidalIdeal_tensorHom_congruence`,
  `PaperLib.CategoryTheory.Closed.toMonoidalQuotient_map_tensorHom_eq_zero_of_left`, and
  `PaperLib.CategoryTheory.Closed.toMonoidalQuotient_map_tensorHom_eq_zero_of_right`.
* **Additivity and linearity of closed operations**: preservation of `0`, `+`, negation,
  subtraction, and scalar multiplication under `MonoidalClosed.uncurry`, `MonoidalClosed.curry`,
  `(ihom A).map`, and `(MonoidalClosed.pre f).app`, together with `scoped` additive and linear
  instances `PaperLib.CategoryTheory.Closed.instAdditiveIhom` and
  `PaperLib.CategoryTheory.Closed.instLinearIhom`.
* **Closed-compatible tensor ideals**: currying characterizations
  (`PaperLib.CategoryTheory.Closed.isClosedCompatible_iff_curry_mem`,
  `PaperLib.CategoryTheory.Closed.isClosedCompatible_iff_rel_curry`), precomposition stability
  (`PaperLib.CategoryTheory.Closed.IsClosedCompatible.pre_app_mem`), and closure under `⊥`, `⊤`,
  and `monoidalIdealInf`.
* **Descent of the monoidal closed structure**: uniqueness
  (`PaperLib.CategoryTheory.Closed.quotientIhom_unique`), compatibility of `ihom.ev`,
  `ihom.coev`, `curry`, `uncurry`, and `pre` with `TauCeti.toMonoidalQuotient I`, and the exact
  characterization
  `PaperLib.CategoryTheory.Closed.isClosedCompatible_iff_quotient_preserves_eval_curry`.
* **Canonical classes**: left rigid categories
  (`PaperLib.CategoryTheory.Closed.isClosedCompatible_of_leftRigid`,
  `PaperLib.CategoryTheory.Closed.quotientLeftRigidIhomIsoTensorLeft`,
  `PaperLib.CategoryTheory.Closed.quotientLeftRigidIhomIsoTensorLeft_hom_app`, and
  `PaperLib.CategoryTheory.Closed.quotientLeftRigidIhomIsoTensorLeft_inv_app`) and scalar
  torsion ideals (`PaperLib.CategoryTheory.Closed.isClosedCompatible_scalarTorsionIdeal`).

## References

* [B. Day, *A reflection theorem for closed categories*][day1972] (1972), J. Pure Appl. Algebra
  2(1), 1--11, doi:10.1016/0022-4049(72)90021-7.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics,
  Chapters XI and XIV, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15] (2015),
  Chapters 2 and 7, ISBN 978-1-4704-3441-0.

## Tags

monoidal closed category, tensor ideal, monoidal quotient, internal hom, rigid category
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace PaperLib.CategoryTheory.Closed

universe v u

section WhiskeringAndTensorCongruence

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]

/-- If the left factor of `f ⊗ₘ g` lies in `I`, then `f ⊗ₘ g` vanishes in `MonoidalQuotient I`. -/
theorem toMonoidalQuotient_map_tensorHom_eq_zero_of_left (I : TauCeti.MonoidalIdeal C)
    {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} (hf : f ∈ I.hom X₁ Y₁) (g : X₂ ⟶ Y₂) :
    (TauCeti.toMonoidalQuotient I).map (f ⊗ₘ g) = 0 := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
  exact I.tensorHom_mem_right g hf

/-- If the right factor of `f ⊗ₘ g` lies in `I`, then `f ⊗ₘ g` vanishes in
`MonoidalQuotient I`. -/
theorem toMonoidalQuotient_map_tensorHom_eq_zero_of_right (I : TauCeti.MonoidalIdeal C)
    {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) {g : X₂ ⟶ Y₂} (hg : g ∈ I.hom X₂ Y₂) :
    (TauCeti.toMonoidalQuotient I).map (f ⊗ₘ g) = 0 := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
  exact I.tensorHom_mem_left f hg

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]
  [MonoidalPreadditive C]

/-- Left whiskering by `W` produces equal morphisms in `TauCeti.MonoidalQuotient I` if and only
if `W ◁ (f - g)` lies in `I`. -/
@[scoped simp]
theorem monoidalIdeal_whisker_congruence_simp (I : TauCeti.MonoidalIdeal C)
    (W : C) {X Y : C} (f g : X ⟶ Y) :
    ((TauCeti.toMonoidalQuotient I).map (W ◁ f) =
        (TauCeti.toMonoidalQuotient I).map (W ◁ g)) ↔
      W ◁ (f - g) ∈ I.hom (W ⊗ X) (W ⊗ Y) := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, ← whiskerLeft_sub]

/-- Right whiskering by `W` produces equal morphisms in `TauCeti.MonoidalQuotient I` if and only
if `(f - g) ▷ W` lies in `I`. -/
@[scoped simp]
theorem monoidalIdeal_whiskerRight_congruence_simp (I : TauCeti.MonoidalIdeal C)
    {X Y : C} (f g : X ⟶ Y) (W : C) :
    ((TauCeti.toMonoidalQuotient I).map (f ▷ W) =
        (TauCeti.toMonoidalQuotient I).map (g ▷ W)) ↔
      (f - g) ▷ W ∈ I.hom (X ⊗ W) (Y ⊗ W) := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, ← sub_whiskerRight]

/-- Congruence modulo a tensor ideal is preserved by the tensor product of morphisms. -/
theorem monoidalIdeal_tensorHom_congruence (I : TauCeti.MonoidalIdeal C)
    {X₁ Y₁ X₂ Y₂ : C} {f₁ f₂ : X₁ ⟶ Y₁} {g₁ g₂ : X₂ ⟶ Y₂}
    (hf : I.rel f₁ f₂) (hg : I.rel g₁ g₂) :
    I.rel (f₁ ⊗ₘ g₁) (f₂ ⊗ₘ g₂) := by
  rw [TauCeti.MorphismIdeal.rel_iff, ← TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff] at hf hg ⊢
  change (TauCeti.toMonoidalQuotient I).map (f₁ ⊗ₘ g₁) =
    (TauCeti.toMonoidalQuotient I).map (f₂ ⊗ₘ g₂)
  rw [← CategoryTheory.Quotient.map_tensorHom_map, hf, hg,
    CategoryTheory.Quotient.map_tensorHom_map]

end WhiskeringAndTensorCongruence

section AdditivityAndLinearity

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]

/-- Every tensor ideal is unconditionally stable under `MonoidalClosed.uncurry`. -/
theorem monoidalIdeal_uncurry_mem (I : TauCeti.MonoidalIdeal C) {A X Y : C} [Closed A]
    {h : Y ⟶ A ⟶[C] X} (hh : h ∈ I.hom Y (A ⟶[C] X)) :
    MonoidalClosed.uncurry h ∈ I.hom (A ⊗ Y) X := by
  rw [MonoidalClosed.uncurry_eq]
  exact I.comp_mem_right _ (I.whiskerLeft_mem A hh)

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]
  [MonoidalPreadditive C]

/-- `MonoidalClosed.uncurry` sends `0` to `0`. -/
private lemma monoidalClosed_uncurry_zero {A X Y : C} [Closed A] :
    MonoidalClosed.uncurry (0 : Y ⟶ A ⟶[C] X) = 0 := by
  rw [MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]

/-- `MonoidalClosed.uncurry` preserves addition. -/
theorem monoidalClosed_uncurry_add {A X Y : C} [Closed A] (h₁ h₂ : Y ⟶ A ⟶[C] X) :
    MonoidalClosed.uncurry (h₁ + h₂) = MonoidalClosed.uncurry h₁ + MonoidalClosed.uncurry h₂ := by
  rw [MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq]

/-- `MonoidalClosed.uncurry` preserves negation. -/
theorem monoidalClosed_uncurry_neg {A X Y : C} [Closed A] (h : Y ⟶ A ⟶[C] X) :
    MonoidalClosed.uncurry (-h) = -MonoidalClosed.uncurry h := by
  rw [MonoidalClosed.uncurry_eq, whiskerLeft_neg, Preadditive.neg_comp,
    ← MonoidalClosed.uncurry_eq]

/-- `MonoidalClosed.uncurry` preserves subtraction. -/
theorem monoidalClosed_uncurry_sub {A X Y : C} [Closed A] (h₁ h₂ : Y ⟶ A ⟶[C] X) :
    MonoidalClosed.uncurry (h₁ - h₂) = MonoidalClosed.uncurry h₁ - MonoidalClosed.uncurry h₂ := by
  rw [MonoidalClosed.uncurry_eq, whiskerLeft_sub, Preadditive.sub_comp,
    ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq]

/-- `MonoidalClosed.uncurry` preserves scalar multiplication in a monoidal `R`-linear category. -/
theorem monoidalClosed_uncurry_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    {A X Y : C} [Closed A] (r : R) (h : Y ⟶ A ⟶[C] X) :
    MonoidalClosed.uncurry (r • h) = r • MonoidalClosed.uncurry h := by
  rw [MonoidalClosed.uncurry_eq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    ← MonoidalClosed.uncurry_eq]

/-- Congruence modulo a tensor ideal is unconditionally preserved by `MonoidalClosed.uncurry`. -/
theorem monoidalIdeal_uncurry_congruence (I : TauCeti.MonoidalIdeal C) {A X Y : C} [Closed A]
    {h₁ h₂ : Y ⟶ A ⟶[C] X} (hh : I.rel h₁ h₂) :
    I.rel (MonoidalClosed.uncurry h₁) (MonoidalClosed.uncurry h₂) := by
  rw [TauCeti.MorphismIdeal.rel_iff, ← monoidalClosed_uncurry_sub]
  exact monoidalIdeal_uncurry_mem I (I.rel_iff.mp hh)

/-- The internal Hom functor `ihom A` sends `0` to `0`. -/
theorem ihom_map_zero (A : C) [Closed A] (X Y : C) :
    (ihom A).map (0 : X ⟶ Y) = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_ihom_map, Limits.comp_zero, monoidalClosed_uncurry_zero]

/-- The internal Hom functor `ihom A` preserves addition. -/
theorem ihom_map_add (A : C) [Closed A] {X Y : C} (f g : X ⟶ Y) :
    (ihom A).map (f + g) = (ihom A).map f + (ihom A).map g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_ihom_map, Preadditive.comp_add, monoidalClosed_uncurry_add,
    MonoidalClosed.uncurry_ihom_map, MonoidalClosed.uncurry_ihom_map]

/-- Scoped additive instance for `ihom A`, requiring no binary products. -/
scoped instance instAdditiveIhom (A : C) [Closed A] : (ihom A).Additive where
  map_add {_ _} f g := ihom_map_add A f g

/-- The internal Hom functor `ihom A` preserves negation. -/
theorem ihom_map_neg (A : C) [Closed A] {X Y : C} (f : X ⟶ Y) :
    (ihom A).map (-f) = -(ihom A).map f :=
  Functor.map_neg (ihom A)

/-- The internal Hom functor `ihom A` preserves subtraction. -/
theorem ihom_map_sub (A : C) [Closed A] {X Y : C} (f g : X ⟶ Y) :
    (ihom A).map (f - g) = (ihom A).map f - (ihom A).map g :=
  Functor.map_sub (ihom A)

/-- The internal Hom functor `ihom A` preserves scalar multiplication in a monoidal `R`-linear
category. -/
theorem ihom_map_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] (A : C)
    [Closed A] {X Y : C} (r : R) (f : X ⟶ Y) :
    (ihom A).map (r • f) = r • (ihom A).map f := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_ihom_map, Linear.comp_smul, monoidalClosed_uncurry_smul,
    MonoidalClosed.uncurry_ihom_map]

/-- Scoped `R`-linear instance for `ihom A` in a monoidal `R`-linear category. -/
scoped instance instLinearIhom (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (A : C) [Closed A] : (ihom A).Linear R where
  map_smul f r := ihom_map_smul A r f

/-- `MonoidalClosed.curry` sends `0` to `0`. -/
theorem monoidalClosed_curry_zero {A X Y : C} [Closed A] :
    MonoidalClosed.curry (0 : A ⊗ Y ⟶ X) = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, monoidalClosed_uncurry_zero]

/-- `MonoidalClosed.curry` preserves addition. -/
theorem monoidalClosed_curry_add {A X Y : C} [Closed A] (g₁ g₂ : A ⊗ Y ⟶ X) :
    MonoidalClosed.curry (g₁ + g₂) = MonoidalClosed.curry g₁ + MonoidalClosed.curry g₂ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, monoidalClosed_uncurry_add,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]

/-- `MonoidalClosed.curry` preserves negation. -/
theorem monoidalClosed_curry_neg {A X Y : C} [Closed A] (g : A ⊗ Y ⟶ X) :
    MonoidalClosed.curry (-g) = -MonoidalClosed.curry g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, monoidalClosed_uncurry_neg, MonoidalClosed.uncurry_curry]

/-- `MonoidalClosed.curry` preserves subtraction. -/
theorem monoidalClosed_curry_sub {A X Y : C} [Closed A] (g₁ g₂ : A ⊗ Y ⟶ X) :
    MonoidalClosed.curry (g₁ - g₂) = MonoidalClosed.curry g₁ - MonoidalClosed.curry g₂ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, monoidalClosed_uncurry_sub,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]

/-- `MonoidalClosed.curry` preserves scalar multiplication in a monoidal `R`-linear category. -/
theorem monoidalClosed_curry_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    {A X Y : C} [Closed A] (r : R) (g : A ⊗ Y ⟶ X) :
    MonoidalClosed.curry (r • g) = r • MonoidalClosed.curry g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, monoidalClosed_uncurry_smul, MonoidalClosed.uncurry_curry]

/-- `MonoidalClosed.pre` sends `0` to `0`, without requiring a braiding. -/
theorem pre_app_zero {A B : C} [Closed A] [Closed B] (X : C) :
    (MonoidalClosed.pre (0 : B ⟶ A)).app X = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    monoidalClosed_uncurry_zero]

/-- `MonoidalClosed.pre` preserves addition in its morphism argument. -/
theorem pre_app_add {A B : C} [Closed A] [Closed B] (f g : B ⟶ A) (X : C) :
    (MonoidalClosed.pre (f + g)).app X =
      (MonoidalClosed.pre f).app X + (MonoidalClosed.pre g).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    monoidalClosed_uncurry_add, MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre]

/-- `MonoidalClosed.pre` preserves negation in its morphism argument. -/
theorem pre_app_neg {A B : C} [Closed A] [Closed B] (f : B ⟶ A) (X : C) :
    (MonoidalClosed.pre (-f)).app X = -(MonoidalClosed.pre f).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, neg_whiskerRight, Preadditive.neg_comp,
    monoidalClosed_uncurry_neg, MonoidalClosed.uncurry_pre]

/-- `MonoidalClosed.pre` preserves subtraction in its morphism argument. -/
theorem pre_app_sub {A B : C} [Closed A] [Closed B] (f g : B ⟶ A) (X : C) :
    (MonoidalClosed.pre (f - g)).app X =
      (MonoidalClosed.pre f).app X - (MonoidalClosed.pre g).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, sub_whiskerRight, Preadditive.sub_comp,
    monoidalClosed_uncurry_sub, MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre]

/-- `MonoidalClosed.pre` preserves scalar multiplication in its morphism argument. -/
theorem pre_app_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    {A B : C} [Closed A] [Closed B] (r : R) (f : B ⟶ A) (X : C) :
    (MonoidalClosed.pre (r • f)).app X = r • (MonoidalClosed.pre f).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    monoidalClosed_uncurry_smul, MonoidalClosed.uncurry_pre]

end AdditivityAndLinearity

section IsClosedCompatibleSection

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]

/-- The zero tensor ideal containing only zero morphisms. -/
def monoidalIdealBot [MonoidalPreadditive C] : TauCeti.MonoidalIdeal C where
  toMorphismIdeal := ⊥
  whiskerLeft_mem W _ _ _ hf := by
    rw [TauCeti.MorphismIdeal.mem_bot] at hf ⊢
    rw [hf, MonoidalPreadditive.whiskerLeft_zero]
  whiskerRight_mem W hf := by
    rw [TauCeti.MorphismIdeal.mem_bot] at hf ⊢
    rw [hf, MonoidalPreadditive.zero_whiskerRight]

/-- Definitional formula for the hom subgroups of `monoidalIdealBot`. -/
theorem monoidalIdealBot_def [MonoidalPreadditive C] :
    (monoidalIdealBot (C := C)).toMorphismIdeal = ⊥ := by
  unfold monoidalIdealBot
  rfl

/-- The hom subgroups of `monoidalIdealBot` are `⊥`. -/
@[simp]
theorem monoidalIdealBot_hom [MonoidalPreadditive C] (X Y : C) :
    (monoidalIdealBot (C := C)).hom X Y = ⊥ := by
  unfold monoidalIdealBot
  rfl

/-- A morphism lies in `monoidalIdealBot` if and only if it is `0`. -/
theorem mem_monoidalIdealBot_hom [MonoidalPreadditive C] {X Y : C} {f : X ⟶ Y} :
    f ∈ (monoidalIdealBot (C := C)).hom X Y ↔ f = 0 := by
  rw [monoidalIdealBot_hom, AddSubgroup.mem_bot]

/-- The top tensor ideal containing all morphisms. -/
def monoidalIdealTop : TauCeti.MonoidalIdeal C where
  toMorphismIdeal := ⊤
  whiskerLeft_mem _ _ _ _ _ := TauCeti.MorphismIdeal.mem_top _
  whiskerRight_mem _ _ := TauCeti.MorphismIdeal.mem_top _

/-- Definitional formula for the underlying morphism ideal of `monoidalIdealTop`. -/
theorem monoidalIdealTop_def :
    (monoidalIdealTop (C := C)).toMorphismIdeal = ⊤ := by
  unfold monoidalIdealTop
  rfl

/-- The hom subgroups of `monoidalIdealTop` are `⊤`. -/
@[simp]
theorem monoidalIdealTop_hom (X Y : C) :
    (monoidalIdealTop (C := C)).hom X Y = ⊤ := by
  unfold monoidalIdealTop
  rfl

/-- Every morphism lies in `monoidalIdealTop`. -/
theorem mem_monoidalIdealTop_hom {X Y : C} (f : X ⟶ Y) :
    f ∈ (monoidalIdealTop (C := C)).hom X Y := by
  rw [monoidalIdealTop_hom]
  exact AddSubgroup.mem_top f

/-- Partial order on `TauCeti.MonoidalIdeal C` lifted from `TauCeti.MorphismIdeal C`. -/
scoped instance instPartialOrderMonoidalIdeal : PartialOrder (TauCeti.MonoidalIdeal C) :=
  PartialOrder.lift TauCeti.MonoidalIdeal.toMorphismIdeal
    TauCeti.MonoidalIdeal.toMorphismIdeal_injective

/-- Bottom element `⊥` on `TauCeti.MonoidalIdeal C` given by `monoidalIdealBot`. -/
scoped instance instBotMonoidalIdeal [MonoidalPreadditive C] : Bot (TauCeti.MonoidalIdeal C) :=
  ⟨monoidalIdealBot⟩

/-- Top element `⊤` on `TauCeti.MonoidalIdeal C` given by `monoidalIdealTop`. -/
scoped instance instTopMonoidalIdeal : Top (TauCeti.MonoidalIdeal C) :=
  ⟨monoidalIdealTop⟩

/-- `OrderBot` instance on `TauCeti.MonoidalIdeal C` with least element `monoidalIdealBot`. -/
scoped instance instOrderBotMonoidalIdeal [MonoidalPreadditive C] :
    OrderBot (TauCeti.MonoidalIdeal C) where
  bot_le I _ _ f hf := by
    rw [mem_monoidalIdealBot_hom.mp hf]
    exact zero_mem _

/-- `OrderTop` instance on `TauCeti.MonoidalIdeal C` with greatest element `monoidalIdealTop`. -/
scoped instance instOrderTopMonoidalIdeal : OrderTop (TauCeti.MonoidalIdeal C) where
  le_top _ _ _ f _ := by
    exact mem_monoidalIdealTop_hom f

/-- Characterization of inclusion on `TauCeti.MonoidalIdeal`. -/
theorem monoidalIdeal_le_iff {I J : TauCeti.MonoidalIdeal C} :
    I ≤ J ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y → f ∈ J.hom X Y :=
  Iff.rfl

/-- The intersection (infimum) of two tensor ideals. -/
def monoidalIdealInf (I J : TauCeti.MonoidalIdeal C) : TauCeti.MonoidalIdeal C where
  hom X Y := I.hom X Y ⊓ J.hom X Y
  comp_mem_left f _ hg := ⟨I.comp_mem_left f hg.1, J.comp_mem_left f hg.2⟩
  comp_mem_right g hf := ⟨I.comp_mem_right g hf.1, J.comp_mem_right g hf.2⟩
  whiskerLeft_mem W _ _ _ hf := ⟨I.whiskerLeft_mem W hf.1, J.whiskerLeft_mem W hf.2⟩
  whiskerRight_mem W hf := ⟨I.whiskerRight_mem W hf.1, J.whiskerRight_mem W hf.2⟩

/-- The hom subgroups of `monoidalIdealInf I J` are the intersections `I.hom X Y ⊓ J.hom X Y`. -/
@[simp]
theorem monoidalIdealInf_hom (I J : TauCeti.MonoidalIdeal C) (X Y : C) :
    (monoidalIdealInf I J).hom X Y = I.hom X Y ⊓ J.hom X Y := by
  unfold monoidalIdealInf
  rfl

/-- Membership in `monoidalIdealInf I J`. -/
theorem mem_monoidalIdealInf_hom (I J : TauCeti.MonoidalIdeal C) {X Y : C} {f : X ⟶ Y} :
    f ∈ (monoidalIdealInf I J).hom X Y ↔ f ∈ I.hom X Y ∧ f ∈ J.hom X Y := by
  rw [monoidalIdealInf_hom]
  exact AddSubgroup.mem_inf

variable [MonoidalClosed C]

/-- A tensor ideal `I` is **closed-compatible** when `(ihom A).map` preserves membership in `I`
for every object `A : C`. -/
def IsClosedCompatible (I : TauCeti.MonoidalIdeal C) : Prop :=
  ∀ (A : C) {X Y : C} {f : X ⟶ Y}, f ∈ I.hom X Y → (ihom A).map f ∈ I.hom (A ⟶[C] X) (A ⟶[C] Y)

/-- Characterization of `IsClosedCompatible I`. -/
theorem isClosedCompatible_iff (I : TauCeti.MonoidalIdeal C) :
    IsClosedCompatible I ↔
      ∀ (A : C) {X Y : C} {f : X ⟶ Y},
        f ∈ I.hom X Y → (ihom A).map f ∈ I.hom (A ⟶[C] X) (A ⟶[C] Y) :=
  Iff.rfl

/-- A tensor ideal is closed-compatible if and only if it is closed under
`MonoidalClosed.curry`. -/
theorem isClosedCompatible_iff_curry_mem (I : TauCeti.MonoidalIdeal C) :
    IsClosedCompatible I ↔
      ∀ (A X Y : C) (g : A ⊗ Y ⟶ X),
        g ∈ I.hom (A ⊗ Y) X → MonoidalClosed.curry g ∈ I.hom Y (A ⟶[C] X) := by
  constructor
  · intro hI A X Y g hg
    rw [MonoidalClosed.curry_eq]
    exact I.comp_mem_left ((ihom.coev A).app Y) (hI A hg)
  · intro h A X Y f hf
    have hg : (ihom.ev A).app X ≫ f ∈ I.hom (A ⊗ (A ⟶[C] X)) Y :=
      I.comp_mem_left ((ihom.ev A).app X) hf
    have hcur := h A Y (A ⟶[C] X) ((ihom.ev A).app X ≫ f) hg
    rwa [← MonoidalClosed.uncurry_ihom_map, MonoidalClosed.curry_uncurry] at hcur

/-- A tensor ideal is closed-compatible if and only if `MonoidalClosed.curry` preserves congruence
modulo `I`. -/
theorem isClosedCompatible_iff_rel_curry [MonoidalPreadditive C] (I : TauCeti.MonoidalIdeal C) :
    IsClosedCompatible I ↔
      ∀ (A X Y : C) {g₁ g₂ : A ⊗ Y ⟶ X},
        I.rel g₁ g₂ → I.rel (MonoidalClosed.curry g₁) (MonoidalClosed.curry g₂) := by
  rw [isClosedCompatible_iff_curry_mem]
  constructor
  · intro h A X Y g₁ g₂ hg
    rw [TauCeti.MorphismIdeal.rel_iff, ← monoidalClosed_curry_sub]
    exact h A X Y (g₁ - g₂) (I.rel_iff.mp hg)
  · intro h A X Y g hg
    have hrel : I.rel g 0 := by
      rw [TauCeti.MorphismIdeal.rel_iff, sub_zero]
      exact hg
    have hcur := h A X Y hrel
    rwa [TauCeti.MorphismIdeal.rel_iff, monoidalClosed_curry_zero, sub_zero] at hcur

/-- If `I` is closed-compatible, then precomposition `MonoidalClosed.pre f` sends morphisms in `I`
into `I`. -/
theorem IsClosedCompatible.pre_app_mem {I : TauCeti.MonoidalIdeal C} (hI : IsClosedCompatible I)
    {B A : C} {f : B ⟶ A} (hf : f ∈ I.hom B A) (X : C) :
    (MonoidalClosed.pre f).app X ∈ I.hom (A ⟶[C] X) (B ⟶[C] X) := by
  have hcur : MonoidalClosed.curry (f ▷ (A ⟶[C] X) ≫ (ihom.ev A).app X) ∈
      I.hom (A ⟶[C] X) (B ⟶[C] X) :=
    (isClosedCompatible_iff_curry_mem I).mp hI B X (A ⟶[C] X) _
      (I.comp_mem_right ((ihom.ev A).app X) (I.whiskerRight_mem (A ⟶[C] X) hf))
  rwa [← MonoidalClosed.uncurry_pre, MonoidalClosed.curry_uncurry] at hcur

/-- The zero tensor ideal `⊥` is closed-compatible. -/
theorem isClosedCompatible_bot [MonoidalPreadditive C] :
    IsClosedCompatible (⊥ : TauCeti.MonoidalIdeal C) := by
  rw [isClosedCompatible_iff]
  intro A X Y f hf
  have hf0 : f = 0 := mem_monoidalIdealBot_hom.mp hf
  change (ihom A).map f ∈ (monoidalIdealBot (C := C)).hom (A ⟶[C] X) (A ⟶[C] Y)
  rw [mem_monoidalIdealBot_hom, hf0, ihom_map_zero]

/-- The top tensor ideal `⊤` is closed-compatible. -/
theorem isClosedCompatible_top :
    IsClosedCompatible (⊤ : TauCeti.MonoidalIdeal C) := by
  rw [isClosedCompatible_iff]
  intro A X Y f _
  exact mem_monoidalIdealTop_hom ((ihom A).map f)

/-- Closed-compatibility is preserved under binary intersection of tensor ideals. -/
theorem IsClosedCompatible.inf {I J : TauCeti.MonoidalIdeal C}
    (hI : IsClosedCompatible I) (hJ : IsClosedCompatible J) :
    IsClosedCompatible (monoidalIdealInf I J) := by
  rw [isClosedCompatible_iff]
  intro A X Y f hf
  rw [mem_monoidalIdealInf_hom] at hf ⊢
  exact ⟨hI A hf.1, hJ A hf.2⟩

end IsClosedCompatibleSection

section QuotientClosedDescent

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]
  [MonoidalPreadditive C] [MonoidalClosed C]

/-- The internal Hom functor `(ihom A)` descended to `TauCeti.MonoidalQuotient I` when `I` is
closed-compatible. -/
@[expose]
noncomputable def quotientIhom (I : TauCeti.MonoidalIdeal C) (hI : IsClosedCompatible I)
    (A : C) : TauCeti.MonoidalQuotient I ⥤ TauCeti.MonoidalQuotient I :=
  CategoryTheory.Quotient.lift I.rel (ihom A ⋙ TauCeti.toMonoidalQuotient I) <| by
    intro X Y f g hfg
    rw [Functor.comp_map, Functor.comp_map, TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff,
      ← ihom_map_sub]
    exact hI A (I.rel_iff.mp hfg)

/-- Action of `quotientIhom` on quotient objects. -/
@[simp]
theorem quotientIhom_obj (I : TauCeti.MonoidalIdeal C) (hI : IsClosedCompatible I) (A X : C) :
    (quotientIhom I hI A).obj ((TauCeti.toMonoidalQuotient I).obj X) =
      (TauCeti.toMonoidalQuotient I).obj ((ihom A).obj X) :=
  rfl

/-- Action of `quotientIhom` on quotient morphisms. -/
@[simp]
theorem quotientIhom_map (I : TauCeti.MonoidalIdeal C) (hI : IsClosedCompatible I) (A : C)
    {X Y : C} (f : X ⟶ Y) :
    (quotientIhom I hI A).map ((TauCeti.toMonoidalQuotient I).map f) =
      (TauCeti.toMonoidalQuotient I).map ((ihom A).map f) :=
  rfl

/-- Factorization of `ihom A` along the quotient functor `TauCeti.toMonoidalQuotient I`. -/
theorem monoidalQuotient_internalHom_factor (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A : C) :
    TauCeti.toMonoidalQuotient I ⋙ quotientIhom I hI A =
      ihom A ⋙ TauCeti.toMonoidalQuotient I :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- `quotientIhom` agrees with the morphism-ideal functorial map `TauCeti.MorphismIdeal.map`. -/
theorem quotientIhom_eq_morphismIdeal_map (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A : C) :
    quotientIhom I hI A =
      I.toMorphismIdeal.map I.toMorphismIdeal (ihom A) (fun _ _ f hf ↦ by
        rw [TauCeti.MorphismIdeal.mem_comap_hom]
        exact hI A hf) := by
  apply CategoryTheory.Quotient.lift_unique' I.rel
  rw [monoidalQuotient_internalHom_factor]
  exact (I.toMorphismIdeal.quotientFunctor_comp_map I.toMorphismIdeal (ihom A) _).symm

/-- Uniqueness of the descended internal Hom functor on `MonoidalQuotient I`. -/
theorem quotientIhom_unique (I : TauCeti.MonoidalIdeal C) (hI : IsClosedCompatible I) (A : C)
    (G : TauCeti.MonoidalQuotient I ⥤ TauCeti.MonoidalQuotient I)
    (hG : TauCeti.toMonoidalQuotient I ⋙ G = ihom A ⋙ TauCeti.toMonoidalQuotient I) :
    G = quotientIhom I hI A :=
  CategoryTheory.Quotient.lift_unique' I.rel _ _ <| by
    rw [hG, monoidalQuotient_internalHom_factor]

/-- `quotientIhom` is additive. -/
scoped instance instAdditiveQuotientIhom (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A : C) : (quotientIhom I hI A).Additive :=
  have : (TauCeti.toMonoidalQuotient I ⋙ quotientIhom I hI A).Additive := by
    rw [monoidalQuotient_internalHom_factor]
    infer_instance
  Functor.additive_of_full_essSurj_comp (F := TauCeti.toMonoidalQuotient I) (quotientIhom I hI A)

/-- In a monoidal `R`-linear category, `quotientIhom` is `R`-linear. -/
scoped instance instLinearQuotientIhom (R : Type*) [Semiring R] [Linear R C]
    [MonoidalLinear R C] (I : TauCeti.MonoidalIdeal C) (hI : IsClosedCompatible I) (A : C) :
    (quotientIhom I hI A).Linear R :=
  have : (TauCeti.toMonoidalQuotient I ⋙ quotientIhom I hI A).Linear R := by
    rw [monoidalQuotient_internalHom_factor]
    infer_instance
  Functor.linear_of_full_essSurj_comp (TauCeti.toMonoidalQuotient I) (quotientIhom I hI A)

/-- The descended tensor-Hom adjunction on `TauCeti.MonoidalQuotient I`. -/
noncomputable def quotientIhomAdjunction (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A : C) :
    MonoidalCategory.tensorLeft ((TauCeti.toMonoidalQuotient I).obj A) ⊣
      quotientIhom I hI A :=
  Adjunction.mkOfUnitCounit
    { unit :=
        CategoryTheory.Quotient.natTransLift I.rel
          { app := fun X ↦ (TauCeti.toMonoidalQuotient I).map ((ihom.coev A).app X)
            naturality := fun X Y f ↦ by
              have h := congrArg (TauCeti.toMonoidalQuotient I).map ((ihom.coev A).naturality f)
              rw [Functor.map_comp, Functor.map_comp] at h
              exact h }
      counit :=
        CategoryTheory.Quotient.natTransLift I.rel
          { app := fun X ↦ (TauCeti.toMonoidalQuotient I).map ((ihom.ev A).app X)
            naturality := fun X Y f ↦ by
              have h := congrArg (TauCeti.toMonoidalQuotient I).map ((ihom.ev A).naturality f)
              rw [Functor.map_comp, Functor.map_comp] at h
              exact h }
      left_triangle := by
        ext ⟨X⟩
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_hom_app, Category.id_comp]
        change (TauCeti.toMonoidalQuotient I).obj A ◁
            (TauCeti.toMonoidalQuotient I).map ((ihom.coev A).app X) ≫
          (TauCeti.toMonoidalQuotient I).map ((ihom.ev A).app (A ⊗ X)) =
          𝟙 ((TauCeti.toMonoidalQuotient I).obj (A ⊗ X))
        rw [CategoryTheory.Quotient.whiskerLeft_map, ← Functor.map_comp, ihom.ev_coev]
        exact (TauCeti.toMonoidalQuotient I).map_id (A ⊗ X)
      right_triangle := by
        ext ⟨X⟩
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, Functor.comp_obj, Functor.id_obj, Category.id_comp]
        change (TauCeti.toMonoidalQuotient I).map ((ihom.coev A).app ((ihom A).obj X)) ≫
            (TauCeti.toMonoidalQuotient I).map ((ihom A).map ((ihom.ev A).app X)) =
          𝟙 ((TauCeti.toMonoidalQuotient I).obj ((ihom A).obj X))
        rw [← Functor.map_comp, ihom.coev_ev]
        exact (TauCeti.toMonoidalQuotient I).map_id ((ihom A).obj X) }

/-- Unit component of `quotientIhomAdjunction` on quotient objects. -/
@[simp]
theorem quotientIhomAdjunction_unit_app (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A X : C) :
    (quotientIhomAdjunction I hI A).unit.app ((TauCeti.toMonoidalQuotient I).obj X) =
      (TauCeti.toMonoidalQuotient I).map ((ihom.coev A).app X) := by
  unfold quotientIhomAdjunction
  rfl

/-- Counit component of `quotientIhomAdjunction` on quotient objects. -/
@[simp]
theorem quotientIhomAdjunction_counit_app (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A X : C) :
    (quotientIhomAdjunction I hI A).counit.app ((TauCeti.toMonoidalQuotient I).obj X) =
      (TauCeti.toMonoidalQuotient I).map ((ihom.ev A).app X) := by
  unfold quotientIhomAdjunction
  rfl

/-- The descended `MonoidalClosed` structure on `TauCeti.MonoidalQuotient I` when `I` is
closed-compatible. Kept as a `def` rather than a global `instance` to avoid instance diamonds. -/
@[expose, instance_reducible]
noncomputable def monoidalClosedOfClosedCompatible (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) : MonoidalClosed (TauCeti.MonoidalQuotient I) where
  closed A :=
    { rightAdj := quotientIhom I hI A.as
      adj := quotientIhomAdjunction I hI A.as }

/-- Compatibility of `ihom.ev` with `TauCeti.toMonoidalQuotient I` under
`monoidalClosedOfClosedCompatible`. -/
theorem toMonoidalQuotient_map_ihom_ev (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A X : C) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I hI
    (ihom.ev ((TauCeti.toMonoidalQuotient I).obj A)).app
        ((TauCeti.toMonoidalQuotient I).obj X) =
      (TauCeti.toMonoidalQuotient I).map ((ihom.ev A).app X) := by
  dsimp only
  exact quotientIhomAdjunction_counit_app I hI A X

/-- Compatibility of `ihom.coev` with `TauCeti.toMonoidalQuotient I` under
`monoidalClosedOfClosedCompatible`. -/
theorem toMonoidalQuotient_map_ihom_coev (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) (A X : C) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I hI
    (ihom.coev ((TauCeti.toMonoidalQuotient I).obj A)).app
        ((TauCeti.toMonoidalQuotient I).obj X) =
      (TauCeti.toMonoidalQuotient I).map ((ihom.coev A).app X) := by
  dsimp only
  exact quotientIhomAdjunction_unit_app I hI A X

/-- Compatibility of `MonoidalClosed.curry` with `TauCeti.toMonoidalQuotient I` under
`monoidalClosedOfClosedCompatible`. -/
theorem toMonoidalQuotient_map_curry (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) {A X Y : C} (g : A ⊗ Y ⟶ X) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I hI
    MonoidalClosed.curry ((TauCeti.toMonoidalQuotient I).map g) =
      (TauCeti.toMonoidalQuotient I).map (MonoidalClosed.curry g) := by
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I hI
  dsimp only
  rw [MonoidalClosed.curry_eq, MonoidalClosed.curry_eq, Functor.map_comp]
  rfl

/-- Compatibility of `MonoidalClosed.uncurry` with `TauCeti.toMonoidalQuotient I` under
`monoidalClosedOfClosedCompatible`. -/
theorem toMonoidalQuotient_map_uncurry (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) {A X Y : C} (h : Y ⟶ A ⟶[C] X) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I hI
    MonoidalClosed.uncurry ((TauCeti.toMonoidalQuotient I).map h) =
      (TauCeti.toMonoidalQuotient I).map (MonoidalClosed.uncurry h) := by
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I hI
  dsimp only
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, Functor.map_comp]
  rfl

/-- Compatibility of `MonoidalClosed.pre` with `TauCeti.toMonoidalQuotient I` under
`monoidalClosedOfClosedCompatible`. -/
theorem toMonoidalQuotient_map_pre_app (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) {A B : C} (f : B ⟶ A) (X : C) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I hI
    (MonoidalClosed.pre ((TauCeti.toMonoidalQuotient I).map f)).app
        ((TauCeti.toMonoidalQuotient I).obj X) =
      (TauCeti.toMonoidalQuotient I).map ((MonoidalClosed.pre f).app X) := by
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I hI
  dsimp only
  apply MonoidalClosed.uncurry_injective
  have hlhs : MonoidalClosed.uncurry
      ((MonoidalClosed.pre ((TauCeti.toMonoidalQuotient I).map f)).app
        ((TauCeti.toMonoidalQuotient I).obj X)) =
      (TauCeti.toMonoidalQuotient I).map (f ▷ (A ⟶[C] X) ≫ (ihom.ev A).app X) := by
    rw [MonoidalClosed.uncurry_pre, Functor.map_comp]
    rfl
  have hrhs : MonoidalClosed.uncurry
      ((TauCeti.toMonoidalQuotient I).map ((MonoidalClosed.pre f).app X)) =
      (TauCeti.toMonoidalQuotient I).map (f ▷ (A ⟶[C] X) ≫ (ihom.ev A).app X) := by
    rw [toMonoidalQuotient_map_uncurry, MonoidalClosed.uncurry_pre]
  exact hlhs.trans hrhs.symm

/-- Any morphism inverting modulo `I` induces an invertible `MonoidalClosed.pre` on
`MonoidalQuotient I`. -/
theorem isIso_pre_of_isIso_toMonoidalQuotient_map (I : TauCeti.MonoidalIdeal C)
    (hI : IsClosedCompatible I) {A B : C} (f : B ⟶ A)
    [IsIso ((TauCeti.toMonoidalQuotient I).map f)] :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I hI
    IsIso (MonoidalClosed.pre ((TauCeti.toMonoidalQuotient I).map f)) := by
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I hI
  exact MonoidalClosed.pre_isIso (asIso ((TauCeti.toMonoidalQuotient I).map f))

/-- Exact characterization: `I` is closed-compatible if and only if `TauCeti.MonoidalQuotient I`
admits a `MonoidalClosed` structure preserving `ihom`, `ihom.ev`, and `MonoidalClosed.curry`
along `TauCeti.toMonoidalQuotient I`. -/
theorem isClosedCompatible_iff_quotient_preserves_eval_curry
    (I : TauCeti.MonoidalIdeal C) :
    IsClosedCompatible I ↔
      ∃ (inst : MonoidalClosed (TauCeti.MonoidalQuotient I)),
        let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) := inst
        ∃ (hihom : ∀ A : C,
          TauCeti.toMonoidalQuotient I ⋙
              ihom ((TauCeti.toMonoidalQuotient I).obj A) =
            ihom A ⋙ TauCeti.toMonoidalQuotient I),
          (∀ A X : C,
            ((TauCeti.toMonoidalQuotient I).obj A ◁
                eqToHom (Functor.congr_obj (hihom A) X).symm) ≫
              (ihom.ev ((TauCeti.toMonoidalQuotient I).obj A)).app
                ((TauCeti.toMonoidalQuotient I).obj X) =
              (TauCeti.toMonoidalQuotient I).map ((ihom.ev A).app X)) ∧
          (∀ (A X Y : C) (g : A ⊗ Y ⟶ X),
            MonoidalClosed.curry ((TauCeti.toMonoidalQuotient I).map g) ≫
                eqToHom (Functor.congr_obj (hihom A) X) =
              (TauCeti.toMonoidalQuotient I).map (MonoidalClosed.curry g)) := by
  constructor
  · intro hI
    refine ⟨monoidalClosedOfClosedCompatible I hI,
      fun A ↦ monoidalQuotient_internalHom_factor I hI A, ?_, ?_⟩
    · intro A X
      simp only [whiskerLeft_eqToHom, toMonoidalQuotient_map_ihom_ev]
      exact Category.id_comp _
    · intro A X Y g
      simp only [toMonoidalQuotient_map_curry]
      exact Category.comp_id _
  · rintro ⟨inst, hihom, _, hcurry⟩
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) := inst
    rw [isClosedCompatible_iff_curry_mem]
    intro A X Y g hg
    have hcur := hcurry A X Y g
    rw [(TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff I.toMorphismIdeal).mpr hg,
      monoidalClosed_curry_zero, Limits.zero_comp] at hcur
    rw [← TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff I.toMorphismIdeal]
    exact hcur.symm

end QuotientClosedDescent

section CanonicalClassesAndWitnesses

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]

/-- Every tensor ideal in a left rigid preadditive monoidal closed category is
closed-compatible. -/
theorem isClosedCompatible_of_leftRigid [MonoidalClosed C] [LeftRigidCategory C]
    (I : TauCeti.MonoidalIdeal C) : IsClosedCompatible I := by
  rw [isClosedCompatible_iff]
  intro A X Y f hf
  let e : ihom A ≅ MonoidalCategory.tensorLeft (ᘁA) := TauCeti.ihomIsoTensorLeft (ᘁA) A
  have hnat : (ihom A).map f ≫ e.hom.app Y = e.hom.app X ≫ ((ᘁA) ◁ f) := e.hom.naturality f
  have heq : (ihom A).map f = e.hom.app X ≫ ((ᘁA) ◁ f) ≫ e.inv.app Y := by
    rw [← Category.assoc, ← hnat, Category.assoc, e.hom_inv_id_app, Category.comp_id]
  rw [heq]
  exact I.comp_mem_left (e.hom.app X) (I.comp_mem_right (e.inv.app Y) (I.whiskerLeft_mem _ hf))

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory.{v} C]
  [MonoidalPreadditive C]

/-- In a left rigid category, the descended closed structure on `MonoidalQuotient I` naturally
identifies `ihom` with left tensoring by the descended left dual. -/
noncomputable def quotientLeftRigidIhomIsoTensorLeft [MonoidalClosed C] [LeftRigidCategory C]
    (I : TauCeti.MonoidalIdeal C) (A : TauCeti.MonoidalQuotient I) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I (isClosedCompatible_of_leftRigid I)
    ihom A ≅ MonoidalCategory.tensorLeft (ᘁA) :=
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I (isClosedCompatible_of_leftRigid I)
  TauCeti.ihomIsoTensorLeft (ᘁA) A

/-- Componentwise formula for the forward morphism of `quotientLeftRigidIhomIsoTensorLeft`. -/
theorem quotientLeftRigidIhomIsoTensorLeft_hom_app [MonoidalClosed C] [LeftRigidCategory C]
    (I : TauCeti.MonoidalIdeal C) (A X : TauCeti.MonoidalQuotient I) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I (isClosedCompatible_of_leftRigid I)
    (quotientLeftRigidIhomIsoTensorLeft I A).hom.app X =
      (λ_ _).inv ≫ η_ (ᘁA : TauCeti.MonoidalQuotient I) A ▷ _ ≫
        (α_ (ᘁA : TauCeti.MonoidalQuotient I) A _).hom ≫
        (ᘁA : TauCeti.MonoidalQuotient I) ◁ (ihom.ev A).app X :=
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I (isClosedCompatible_of_leftRigid I)
  TauCeti.ihomIsoTensorLeft_hom_app X

/-- Componentwise formula for the inverse morphism of `quotientLeftRigidIhomIsoTensorLeft`. -/
theorem quotientLeftRigidIhomIsoTensorLeft_inv_app [MonoidalClosed C] [LeftRigidCategory C]
    (I : TauCeti.MonoidalIdeal C) (A X : TauCeti.MonoidalQuotient I) :
    let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
      monoidalClosedOfClosedCompatible I (isClosedCompatible_of_leftRigid I)
    (quotientLeftRigidIhomIsoTensorLeft I A).inv.app X =
      MonoidalClosed.curry
        ((α_ A (ᘁA : TauCeti.MonoidalQuotient I) X).inv ≫
          ε_ (ᘁA : TauCeti.MonoidalQuotient I) A ▷ X ≫ (λ_ X).hom) :=
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I (isClosedCompatible_of_leftRigid I)
  TauCeti.ihomIsoTensorLeft_inv_app X

/-- The `r`-torsion tensor ideal `{ f | r • f = 0 }` in a monoidal `R`-linear category. -/
def scalarTorsionIdeal {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (r : R) : TauCeti.MonoidalIdeal C where
  hom X Y :=
    { carrier := { f : X ⟶ Y | r • f = 0 }
      zero_mem' := smul_zero r
      add_mem' := fun {f g} hf hg ↦ by
        change r • (f + g) = 0
        change r • f = 0 at hf
        change r • g = 0 at hg
        rw [smul_add, hf, hg, add_zero]
      neg_mem' := fun {f} hf ↦ by
        change r • (-f) = 0
        change r • f = 0 at hf
        rw [smul_neg, hf, neg_zero] }
  comp_mem_left f _ hg := by
    change r • (f ≫ _) = 0
    change r • _ = 0 at hg
    rw [← Linear.comp_smul, hg, Limits.comp_zero]
  comp_mem_right g hf := by
    change r • (_ ≫ g) = 0
    change r • _ = 0 at hf
    rw [← Linear.smul_comp, hf, Limits.zero_comp]
  whiskerLeft_mem W _ _ _ hf := by
    change r • (W ◁ _) = 0
    change r • _ = 0 at hf
    rw [← MonoidalLinear.whiskerLeft_smul, hf, MonoidalPreadditive.whiskerLeft_zero]
  whiskerRight_mem W hf := by
    change r • (_ ▷ W) = 0
    change r • _ = 0 at hf
    rw [← MonoidalLinear.smul_whiskerRight, hf, MonoidalPreadditive.zero_whiskerRight]

/-- Definitional characterization of the hom subgroups of `scalarTorsionIdeal`. -/
theorem scalarTorsionIdeal_hom {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (r : R) (X Y : C) :
    ((scalarTorsionIdeal (C := C) r).hom X Y : Set (X ⟶ Y)) = { f : X ⟶ Y | r • f = 0 } := by
  unfold scalarTorsionIdeal
  rfl

/-- Membership in `scalarTorsionIdeal r` holds if and only if `r • f = 0`. -/
@[simp]
theorem mem_scalarTorsionIdeal_hom {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (r : R) {X Y : C} {f : X ⟶ Y} :
    f ∈ (scalarTorsionIdeal (C := C) r).hom X Y ↔ r • f = 0 := by
  unfold scalarTorsionIdeal
  exact Iff.rfl

/-- Every scalar torsion ideal `scalarTorsionIdeal r` is closed-compatible. -/
theorem isClosedCompatible_scalarTorsionIdeal {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] [MonoidalClosed C] (r : R) :
    IsClosedCompatible (scalarTorsionIdeal (C := C) r) := by
  rw [isClosedCompatible_iff]
  intro A X Y f hf
  rw [mem_scalarTorsionIdeal_hom] at hf ⊢
  rw [← ihom_map_smul, hf, ihom_map_zero]

/-- In a braided monoidal preadditive category, the kernel of `MonoidalCategory.tensorLeft T`
is a two-sided tensor ideal. -/
def monoidalIdealOfTensorLeftKernel [BraidedCategory.{v} C] (T : C) :
    TauCeti.MonoidalIdeal C where
  toMorphismIdeal := (MonoidalCategory.tensorLeft T).kerIdeal
  whiskerLeft_mem W X Y f hf := by
    rw [Functor.mem_kerIdeal_hom] at hf ⊢
    change T ◁ (W ◁ f) = 0
    have hT : T ◁ f = 0 := hf
    have h1 : T ◁ (W ◁ f) = (α_ T W X).inv ≫ ((T ⊗ W) ◁ f) ≫ (α_ T W Y).hom := by
      simp
    have h2 : (T ⊗ W) ◁ f =
        (β_ T W).hom ▷ X ≫ ((W ⊗ T) ◁ f) ≫ (β_ T W).inv ▷ Y := by
      have hbr := whisker_exchange (β_ T W).hom f
      rw [← Category.assoc, ← hbr, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
        id_whiskerRight, Category.comp_id]
    have h3 : (W ⊗ T) ◁ f = (α_ W T X).hom ≫ (W ◁ (T ◁ f)) ≫ (α_ W T Y).inv := by
      simp
    simp only [h1, h2, h3, hT, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      Limits.comp_zero]
  whiskerRight_mem {X Y} f W hf := by
    rw [Functor.mem_kerIdeal_hom] at hf ⊢
    change T ◁ (f ▷ W) = 0
    have hT : T ◁ f = 0 := hf
    have heq : T ◁ (f ▷ W) = (α_ T X W).inv ≫ ((T ◁ f) ▷ W) ≫ (α_ T Y W).hom := by
      simp
    simp only [heq, hT, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The underlying morphism ideal of `monoidalIdealOfTensorLeftKernel T` is
`(MonoidalCategory.tensorLeft T).kerIdeal`. -/
theorem monoidalIdealOfTensorLeftKernel_toMorphismIdeal [BraidedCategory.{v} C] (T : C) :
    (monoidalIdealOfTensorLeftKernel T).toMorphismIdeal =
      (MonoidalCategory.tensorLeft T).kerIdeal := by
  unfold monoidalIdealOfTensorLeftKernel
  rfl

/-- Membership in `monoidalIdealOfTensorLeftKernel T` holds if and only if `T ◁ f = 0`. -/
@[simp]
theorem mem_monoidalIdealOfTensorLeftKernel_hom [BraidedCategory.{v} C] (T : C)
    {X Y : C} {f : X ⟶ Y} :
    f ∈ (monoidalIdealOfTensorLeftKernel T).hom X Y ↔ T ◁ f = 0 := by
  unfold monoidalIdealOfTensorLeftKernel
  exact Functor.mem_kerIdeal_hom (MonoidalCategory.tensorLeft T)

private lemma moduleCat_ihom_ev_tmul {R : Type*} [CommRing R] (M N : ModuleCat R)
    (x : M) (f : M ⟶[ModuleCat R] N) :
    ((ihom.ev M).app N) (x ⊗ₜ[R] f) = f.hom x := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]
  exact ModuleCat.monoidalClosed_uncurry (𝟙 ((ihom M).obj N)) x f

-- Positive non-vacuity witness: `ModuleCat.{0} (ZMod 4)` with `scalarTorsionIdeal (2 : ZMod 4)`
-- yields a strictly intermediate closed-compatible tensor ideal `⊥ < I < ⊤` whose quotient
-- carries a nontrivial `MonoidalClosed` structure with `2`-torsion.
private theorem exists_nontrivial_closedCompatible_monoidalQuotient :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory.{0} C)
      (_ : MonoidalPreadditive C) (_ : MonoidalClosed C) (I : TauCeti.MonoidalIdeal C)
      (hI : IsClosedCompatible I),
      ⊥ < I ∧ I < ⊤ ∧
        let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
          monoidalClosedOfClosedCompatible I hI
        ∃ X : C,
          𝟙 ((TauCeti.toMonoidalQuotient I).obj X) ≠ 0 ∧
            (2 : ℕ) • 𝟙 ((TauCeti.toMonoidalQuotient I).obj X) = 0 ∧
            𝟙 ((ihom ((TauCeti.toMonoidalQuotient I).obj X)).obj
                ((TauCeti.toMonoidalQuotient I).obj X)) ≠ 0 := by
  -- Step 1: Construct `I = scalarTorsionIdeal 2` on `ModuleCat.{0} (ZMod 4)` and `X = ZMod 4`.
  let I : TauCeti.MonoidalIdeal (ModuleCat.{0} (ZMod 4)) :=
    scalarTorsionIdeal (C := ModuleCat.{0} (ZMod 4)) (2 : ZMod 4)
  have hI : IsClosedCompatible I :=
    isClosedCompatible_scalarTorsionIdeal (C := ModuleCat.{0} (ZMod 4)) (2 : ZMod 4)
  let X : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)
  -- Step 2: Show `𝟙 X ∉ I`, `(2 : ZMod 4) • 𝟙 X ∈ I`, and `(2 : ZMod 4) • 𝟙 X ≠ 0`.
  have hidNotMem : 𝟙 X ∉ I.hom X X := by
    intro h
    rw [mem_scalarTorsionIdeal_hom] at h
    have h1 := congrArg (fun φ : X ⟶ X ↦ φ (1 : ZMod 4)) h
    have h20 : (2 : ZMod 4) = 0 := by
      simpa [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero] using h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h20
  have h2idMem : (2 : ZMod 4) • 𝟙 X ∈ I.hom X X := by
    rw [mem_scalarTorsionIdeal_hom, smul_smul]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, zero_smul]
  have h2idNe : (2 : ZMod 4) • 𝟙 X ≠ 0 := by
    intro h
    have h1 := congrArg (fun φ : X ⟶ X ↦ φ (1 : ZMod 4)) h
    have h20 : (2 : ZMod 4) = 0 := by
      simpa [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero] using h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h20
  have hBotLt : (⊥ : TauCeti.MonoidalIdeal (ModuleCat.{0} (ZMod 4))) < I := by
    refine lt_of_le_of_ne bot_le ?_
    intro hEq
    have hmem : (2 : ZMod 4) • 𝟙 X ∈
        (⊥ : TauCeti.MonoidalIdeal (ModuleCat.{0} (ZMod 4))).hom X X := by
      rw [hEq]
      exact h2idMem
    exact h2idNe (mem_monoidalIdealBot_hom.mp hmem)
  have hLtTop : I < (⊤ : TauCeti.MonoidalIdeal (ModuleCat.{0} (ZMod 4))) := by
    refine lt_of_le_of_ne le_top ?_
    intro hEq
    have hmem : 𝟙 X ∈ I.hom X X := by
      rw [hEq]
      exact mem_monoidalIdealTop_hom (𝟙 X)
    exact hidNotMem hmem
  -- Step 3: Verify nontriviality and `2`-torsion in the descended closed quotient.
  let _ : MonoidalClosed (TauCeti.MonoidalQuotient I) :=
    monoidalClosedOfClosedCompatible I hI
  have hidQ : 𝟙 ((TauCeti.toMonoidalQuotient I).obj X) ≠ 0 := by
    intro h
    rw [← CategoryTheory.Functor.map_id,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff I.toMorphismIdeal] at h
    exact hidNotMem h
  have h2idQ : (2 : ℕ) • 𝟙 ((TauCeti.toMonoidalQuotient I).obj X) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff I.toMorphismIdeal,
      ← Nat.cast_smul_eq_nsmul (ZMod 4) 2 (𝟙 X)]
    exact h2idMem
  have hIhomQ : 𝟙 ((ihom ((TauCeti.toMonoidalQuotient I).obj X)).obj
      ((TauCeti.toMonoidalQuotient I).obj X)) ≠ 0 := by
    change 𝟙 ((TauCeti.toMonoidalQuotient I).obj ((ihom X).obj X)) ≠ 0
    intro h
    rw [← CategoryTheory.Functor.map_id,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff I.toMorphismIdeal,
      mem_scalarTorsionIdeal_hom] at h
    have hu := congrArg MonoidalClosed.uncurry h
    rw [monoidalClosed_uncurry_smul, MonoidalClosed.uncurry_id_eq_ev,
      monoidalClosed_uncurry_zero] at hu
    let idX : X ⟶[ModuleCat.{0} (ZMod 4)] X := 𝟙 X
    have hev : ((ihom.ev X).app X) ((1 : ZMod 4) ⊗ₜ[ZMod 4] idX) = (1 : ZMod 4) := by
      rw [moduleCat_ihom_ev_tmul]
      rfl
    have h1 := congrArg
      (fun φ : X ⊗ (ihom X).obj X ⟶ X ↦ φ ((1 : ZMod 4) ⊗ₜ[ZMod 4] idX)) hu
    have h20 : (2 : ZMod 4) = 0 := by
      simpa [ModuleCat.hom_smul, ModuleCat.hom_zero, hev] using h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h20
  exact ⟨ModuleCat.{0} (ZMod 4), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, I, hI, hBotLt, hLtTop, X, hidQ, h2idQ, hIhomQ⟩

-- Sharpness counterexample: in `ModuleCat.{0} (ZMod 4)`, the tensor ideal
-- `monoidalIdealOfTensorLeftKernel (ModuleCat.of (ZMod 4) (ZMod 2))` is a genuine tensor ideal
-- that is not closed-compatible.
private theorem exists_monoidalIdeal_not_closedCompatible :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory.{0} C)
      (_ : MonoidalPreadditive C) (_ : BraidedCategory.{0} C) (_ : MonoidalClosed C)
      (I : TauCeti.MonoidalIdeal C), ¬ IsClosedCompatible I := by
  let _ : Module (ZMod 4) (ZMod 2) := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toModule
  let M2 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 2)
  let M4 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)
  let I : TauCeti.MonoidalIdeal (ModuleCat.{0} (ZMod 4)) :=
    monoidalIdealOfTensorLeftKernel M2
  let f : M2 ⟶ M4 := ModuleCat.ofHom
    { toFun := fun x ↦ (2 : ZMod 4) * (x.val : ZMod 4)
      map_add' := fun x y ↦ by fin_cases x <;> fin_cases y <;> decide
      map_smul' := fun r x ↦ by
        fin_cases r <;> fin_cases x <;> simp only [RingHom.coe_id, smul_eq_mul] <;> decide }
  -- Step 1: Verify `f ∈ I.hom M2 M4` since `2` annihilates `M2`.
  have hfMem : f ∈ I.hom M2 M4 := by
    rw [mem_monoidalIdealOfTensorLeftKernel_hom]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro t x
    change (M2 ◁ f) (t ⊗ₜ[ZMod 4] x) = 0
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    let x' : ZMod 2 := x
    have hfx : (ConcreteCategory.hom f) x = (2 : ZMod 4) • (x'.val : ZMod 4) := by
      change (2 : ZMod 4) * (x'.val : ZMod 4) = (2 : ZMod 4) • (x'.val : ZMod 4)
      exact (smul_eq_mul (2 : ZMod 4) (x'.val : ZMod 4)).symm
    rw [hfx, TensorProduct.tmul_smul]
    have ht2 : (2 : ZMod 4) • t = 0 := by
      change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2) * t = 0
      have h2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
      rw [h2, zero_mul]
    exact (congrArg (· ⊗ₜ[ZMod 4] (x'.val : ZMod 4)) ht2).trans (TensorProduct.zero_tmul _ _)
  -- Step 2: Deduce `f ∘ ev = 0` from `IsClosedCompatible I` and evaluate on `1 ⊗ₜ id`.
  have hNotClosed : ¬ IsClosedCompatible I := by
    intro hI
    have him : (ihom M2).map f ∈ I.hom (M2 ⟶[ModuleCat.{0} (ZMod 4)] M2)
        (M2 ⟶[ModuleCat.{0} (ZMod 4)] M4) := hI M2 hfMem
    rw [mem_monoidalIdealOfTensorLeftKernel_hom] at him
    have hev := ihom.ev_naturality M2 f
    rw [him, Limits.zero_comp] at hev
    let idM2 : M2 ⟶[ModuleCat.{0} (ZMod 4)] M2 := 𝟙 M2
    have hEval := congrArg
      (fun φ : M2 ⊗ (M2 ⟶[ModuleCat.{0} (ZMod 4)] M2) ⟶ M4 ↦
        φ ((1 : M2) ⊗ₜ[ZMod 4] idM2)) hev.symm
    have hevId : ((ihom.ev M2).app M2) ((1 : M2) ⊗ₜ[ZMod 4] idM2) = (1 : M2) := by
      rw [moduleCat_ihom_ev_tmul]
      rfl
    have h20 : (2 : ZMod 4) * ((1 : ZMod 2).val : ZMod 4) = 0 := by
      have hcomp : ((ihom.ev M2).app M2 ≫ f) ((1 : M2) ⊗ₜ[ZMod 4] idM2) =
          f (((ihom.ev M2).app M2) ((1 : M2) ⊗ₜ[ZMod 4] idM2)) := rfl
      rw [hcomp, hevId] at hEval
      simpa [f] using hEval
    exact (by decide : (2 : ZMod 4) * ((1 : ZMod 2).val : ZMod 4) ≠ 0) h20
  exact ⟨ModuleCat.{0} (ZMod 4), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, I, hNotClosed⟩

end CanonicalClassesAndWitnesses

end PaperLib.CategoryTheory.Closed
