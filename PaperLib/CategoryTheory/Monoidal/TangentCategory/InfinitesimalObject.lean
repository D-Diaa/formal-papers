/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

import Mathlib.Tactic.FinCases

/-!
# Infinitesimal Objects in Symmetric Monoidal Categories

This module formalizes **infinitesimal objects** (**IO.1**–**IO.5**) in a symmetric monoidal
category following Cockett–Cruttwell (2014) and MacAdam (2023), together with their universal
pushout-power and colift API, iterated tensor-left colimit coherence, and the trivial unit witness.
Concrete non-trivial `ModuleCat.{u} R` and `Type u` rigidity witnesses are developed in
`PaperLib.CategoryTheory.Monoidal.TangentCategory.InfinitesimalObjectExamples`.

## Main declarations

* `CategoryTheory.pushoutPower`, `CategoryTheory.pushoutCopair`, `CategoryTheory.pushoutSwap`,
  `CategoryTheory.pushoutAddLeft`, `CategoryTheory.pushoutAddRight`,
  `CategoryTheory.tensorRightCopair`, `CategoryTheory.tensorLeftCopair`: `n`-fold pushout powers
  `D(n)` of a pointed object `zero : 𝟙_ C ⟶ D` and their binary/ternary universal operations.
* `CategoryTheory.InfinitesimalObject`: structure packaging `(D, zero, counit, mul, coadd)`
  satisfying **IO.1**–**IO.5** and tensor-right preservation of pushout powers and the universal
  colift coequalizer.
* `CategoryTheory.InfinitesimalObject.colift`,
  `CategoryTheory.InfinitesimalObject.isPushout_colift`,
  `CategoryTheory.InfinitesimalObject.isPushoutOfIsColimitColift`,
  `CategoryTheory.InfinitesimalObject.mul_counit`: universal colift morphism `D ⊗ D ⟶ D(2)`, its
  equivalence with a pushout square, and multiplicativity of the counit.
* `CategoryTheory.tensorPower`, `CategoryTheory.iterTensorLeftIso`,
  `CategoryTheory.tensorLeftTensorRightIso`, `CategoryTheory.isColimitIterTensorLeftOfRight`,
  `CategoryTheory.InfinitesimalObject.isColimitIterTensorLeftWidePushout`,
  `CategoryTheory.InfinitesimalObject.isColimitIterTensorLeftColift`: iterated tensor-left
  monoidal coherence and colimit preservation for `D⊗^k ⊗ (-)` and `(-) ⊗ Y`.
* `CategoryTheory.InfinitesimalObject.unit`, `CategoryTheory.InfinitesimalObject.unit_isIso_zero`:
  trivial infinitesimal object on the monoidal unit `𝟙_ C`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417, Definition 5.6.
* B. MacAdam, *Tangent categories, Weil algebras, and synthetic differential geometry*, PhD thesis
  (2023), Chapter 1, Section 1.3.
-/

public section

universe v u w w'

namespace CategoryTheory

open Limits MonoidalCategory BraidedCategory
open PaperLib.CategoryTheory.Functor (iter)

section PushoutPower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The `n`-fold pushout power `D(n)` of a pointed object `zero : 𝟙_ C ⟶ D`. -/
noncomputable abbrev pushoutPower {D : C} (zero : 𝟙_ C ⟶ D) (n : ℕ)
    [HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)] : C :=
  widePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)

/-- The `j`-th canonical inclusion `ι_j : D ⟶ D(n)` into the `n`-fold pushout power. -/
noncomputable abbrev pushoutPowerι {D : C} (zero : 𝟙_ C ⟶ D) (n : ℕ)
    [HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)] (j : Fin n) :
    D ⟶ pushoutPower zero n :=
  WidePushout.ι (fun _ : Fin n ↦ zero) j

/-- The canonical apex inclusion `𝟙_ C ⟶ D(n)` into the `n`-fold pushout power. -/
noncomputable abbrev pushoutPowerHead {D : C} (zero : 𝟙_ C ⟶ D) (n : ℕ)
    [HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)] :
    𝟙_ C ⟶ pushoutPower zero n :=
  WidePushout.head (fun _ : Fin n ↦ zero)

/-- Universal mediating morphism out of the `n`-fold pushout power `D(n)`. -/
noncomputable abbrev pushoutPowerDesc {D : C} (zero : 𝟙_ C ⟶ D) (n : ℕ)
    [HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)] {X : C}
    (f : 𝟙_ C ⟶ X) (fs : Fin n → (D ⟶ X)) (w : ∀ j, zero ≫ fs j = f) :
    pushoutPower zero n ⟶ X :=
  WidePushout.desc f fs w

/-- Binary pushout copairing `(f | g) : D(2) ⟶ X` of two morphisms `f, g : D ⟶ X` agreeing on
`zero : 𝟙_ C ⟶ D`. -/
@[expose]
noncomputable def pushoutCopair {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] {X : C}
    (f g : D ⟶ X) (h : zero ≫ f = zero ≫ g) : pushoutPower zero 2 ⟶ X :=
  pushoutPowerDesc zero 2 (zero ≫ f)
    (fun | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨_ + 2, hk⟩ => absurd hk (by omega))
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => h.symm | ⟨_ + 2, hk⟩ => absurd hk (by omega))

theorem pushoutCopair_def {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] {X : C}
    (f g : D ⟶ X) (h : zero ≫ f = zero ≫ g) :
    pushoutCopair zero f g h = pushoutPowerDesc zero 2 (zero ≫ f)
      (fun | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨_ + 2, hk⟩ => absurd hk (by omega))
      (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => h.symm | ⟨_ + 2, hk⟩ => absurd hk (by omega)) := rfl

@[reassoc (attr := simp)]
theorem pushoutCopair_ι_zero {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] {X : C}
    (f g : D ⟶ X) (h : zero ≫ f = zero ≫ g) :
    pushoutPowerι zero 2 0 ≫ pushoutCopair zero f g h = f :=
  WidePushout.ι_desc (fun _ : Fin 2 ↦ zero) _ _ _ 0

@[reassoc (attr := simp)]
theorem pushoutCopair_ι_one {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] {X : C}
    (f g : D ⟶ X) (h : zero ≫ f = zero ≫ g) :
    pushoutPowerι zero 2 1 ≫ pushoutCopair zero f g h = g :=
  WidePushout.ι_desc (fun _ : Fin 2 ↦ zero) _ _ _ 1

@[reassoc (attr := simp)]
theorem pushoutCopair_head {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] {X : C}
    (f g : D ⟶ X) (h : zero ≫ f = zero ≫ g) :
    pushoutPowerHead zero 2 ≫ pushoutCopair zero f g h = zero ≫ f :=
  WidePushout.head_desc (fun _ : Fin 2 ↦ zero) _ _ _

theorem pushoutCopair_hom_ext {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] {X : C}
    {u v : pushoutPower zero 2 ⟶ X}
    (h₀ : pushoutPowerι zero 2 0 ≫ u = pushoutPowerι zero 2 0 ≫ v)
    (h₁ : pushoutPowerι zero 2 1 ≫ u = pushoutPowerι zero 2 1 ≫ v) : u = v := by
  apply WidePushout.hom_ext (fun _ : Fin 2 ↦ zero)
  · intro j
    fin_cases j
    · exact h₀
    · exact h₁
  · rw [← WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0, Category.assoc, h₀, ← Category.assoc]

/-- The canonical swap involution `(ι₁ | ι₀) : D(2) ⟶ D(2)`. -/
@[expose]
noncomputable def pushoutSwap {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] :
    pushoutPower zero 2 ⟶ pushoutPower zero 2 :=
  pushoutCopair zero (pushoutPowerι zero 2 1) (pushoutPowerι zero 2 0)
    ((WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 1).trans
      (WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0).symm)

theorem pushoutSwap_def {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] :
    pushoutSwap zero = pushoutCopair zero (pushoutPowerι zero 2 1) (pushoutPowerι zero 2 0)
      ((WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 1).trans
        (WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0).symm) := rfl

@[reassoc (attr := simp)]
theorem pushoutSwap_ι_zero {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] :
    pushoutPowerι zero 2 0 ≫ pushoutSwap zero = pushoutPowerι zero 2 1 :=
  pushoutCopair_ι_zero _ _ _ _

@[reassoc (attr := simp)]
theorem pushoutSwap_ι_one {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] :
    pushoutPowerι zero 2 1 ≫ pushoutSwap zero = pushoutPowerι zero 2 0 :=
  pushoutCopair_ι_one _ _ _ _

@[reassoc (attr := simp)]
theorem pushoutSwap_swap {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] :
    pushoutSwap zero ≫ pushoutSwap zero = 𝟙 (pushoutPower zero 2) := by
  apply pushoutCopair_hom_ext <;> simp

/-- Left coslice sum `f +_I D : D(2) ⟶ D(3)` of a coslice morphism `f : D ⟶ D(2)`. -/
@[expose]
noncomputable def pushoutAddLeft {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (f : D ⟶ pushoutPower zero 2) (hf : zero ≫ f = pushoutPowerHead zero 2) :
    pushoutPower zero 2 ⟶ pushoutPower zero 3 :=
  let inc01 : pushoutPower zero 2 ⟶ pushoutPower zero 3 :=
    pushoutCopair zero (pushoutPowerι zero 3 0) (pushoutPowerι zero 3 1)
      ((WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0).trans
        (WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1).symm)
  pushoutCopair zero (f ≫ inc01) (pushoutPowerι zero 3 2) (by
    rw [← Category.assoc, hf, pushoutCopair_head,
      WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0,
      WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 2])

theorem pushoutAddLeft_def {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (f : D ⟶ pushoutPower zero 2) (hf : zero ≫ f = pushoutPowerHead zero 2) :
    pushoutAddLeft zero f hf = pushoutCopair zero
      (f ≫ pushoutCopair zero (pushoutPowerι zero 3 0) (pushoutPowerι zero 3 1)
        ((WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0).trans
          (WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1).symm))
      (pushoutPowerι zero 3 2) (by
        rw [← Category.assoc, hf, pushoutCopair_head,
          WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0,
          WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 2]) := rfl

@[reassoc (attr := simp)]
theorem pushoutAddLeft_ι_zero {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (f : D ⟶ pushoutPower zero 2) (hf : zero ≫ f = pushoutPowerHead zero 2) :
    pushoutPowerι zero 2 0 ≫ pushoutAddLeft zero f hf =
      f ≫ pushoutCopair zero (pushoutPowerι zero 3 0) (pushoutPowerι zero 3 1)
        ((WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0).trans
          (WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1).symm) := by
  rw [pushoutAddLeft_def, pushoutCopair_ι_zero]

@[reassoc (attr := simp)]
theorem pushoutAddLeft_ι_one {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (f : D ⟶ pushoutPower zero 2) (hf : zero ≫ f = pushoutPowerHead zero 2) :
    pushoutPowerι zero 2 1 ≫ pushoutAddLeft zero f hf = pushoutPowerι zero 3 2 := by
  rw [pushoutAddLeft_def, pushoutCopair_ι_one]

@[reassoc (attr := simp)]
theorem pushoutAddLeft_head {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (f : D ⟶ pushoutPower zero 2) (hf : zero ≫ f = pushoutPowerHead zero 2) :
    pushoutPowerHead zero 2 ≫ pushoutAddLeft zero f hf = pushoutPowerHead zero 3 := by
  rw [pushoutAddLeft_def, pushoutCopair_head, ← Category.assoc, hf, pushoutCopair_head,
    WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0]

/-- Right coslice sum `D +_I g : D(2) ⟶ D(3)` of a coslice morphism `g : D ⟶ D(2)`. -/
@[expose]
noncomputable def pushoutAddRight {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (g : D ⟶ pushoutPower zero 2) (hg : zero ≫ g = pushoutPowerHead zero 2) :
    pushoutPower zero 2 ⟶ pushoutPower zero 3 :=
  let inc12 : pushoutPower zero 2 ⟶ pushoutPower zero 3 :=
    pushoutCopair zero (pushoutPowerι zero 3 1) (pushoutPowerι zero 3 2)
      ((WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1).trans
        (WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 2).symm)
  pushoutCopair zero (pushoutPowerι zero 3 0) (g ≫ inc12) (by
    rw [← Category.assoc, hg, pushoutCopair_head,
      WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0,
      WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1])

theorem pushoutAddRight_def {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (g : D ⟶ pushoutPower zero 2) (hg : zero ≫ g = pushoutPowerHead zero 2) :
    pushoutAddRight zero g hg = pushoutCopair zero (pushoutPowerι zero 3 0)
      (g ≫ pushoutCopair zero (pushoutPowerι zero 3 1) (pushoutPowerι zero 3 2)
        ((WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1).trans
          (WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 2).symm))
      (by
        rw [← Category.assoc, hg, pushoutCopair_head,
          WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0,
          WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1]) := rfl

@[reassoc (attr := simp)]
theorem pushoutAddRight_ι_zero {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (g : D ⟶ pushoutPower zero 2) (hg : zero ≫ g = pushoutPowerHead zero 2) :
    pushoutPowerι zero 2 0 ≫ pushoutAddRight zero g hg = pushoutPowerι zero 3 0 := by
  rw [pushoutAddRight_def, pushoutCopair_ι_zero]

@[reassoc (attr := simp)]
theorem pushoutAddRight_ι_one {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (g : D ⟶ pushoutPower zero 2) (hg : zero ≫ g = pushoutPowerHead zero 2) :
    pushoutPowerι zero 2 1 ≫ pushoutAddRight zero g hg =
      g ≫ pushoutCopair zero (pushoutPowerι zero 3 1) (pushoutPowerι zero 3 2)
        ((WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 1).trans
          (WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 2).symm) := by
  rw [pushoutAddRight_def, pushoutCopair_ι_one]

@[reassoc (attr := simp)]
theorem pushoutAddRight_head {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)]
    [HasWidePushout (𝟙_ C) (fun _ : Fin 3 ↦ D) (fun _ ↦ zero)]
    (g : D ⟶ pushoutPower zero 2) (hg : zero ≫ g = pushoutPowerHead zero 2) :
    pushoutPowerHead zero 2 ≫ pushoutAddRight zero g hg = pushoutPowerHead zero 3 := by
  rw [pushoutAddRight_def, pushoutCopair_head, WidePushout.arrow_ι (fun _ : Fin 3 ↦ zero) 0]

/-- Colimit cocone for `(-) ⊗ X` applied to an `n`-fold pushout power `D(n)`. -/
@[expose]
noncomputable def isColimitTensorRightWidePushout {D : C} (zero : 𝟙_ C ⟶ D) (n : ℕ)
    [HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero))
      (tensorRight X)] :
    IsColimit ((tensorRight X).mapCocone
      (colimit.cocone (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)))) :=
  isColimitOfPreserves (tensorRight X)
    (colimit.isColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)))

/-- Colimit cocone for `Y ⊗ (-)` applied to an `n`-fold pushout power `D(n)`. -/
@[expose]
noncomputable def isColimitTensorLeftWidePushout [BraidedCategory C] {D : C}
    (zero : 𝟙_ C ⟶ D) (n : ℕ)
    [HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero))
      (tensorRight Y)] :
    IsColimit ((tensorLeft Y).mapCocone
      (colimit.cocone (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)))) := by
  have : PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero))
      (tensorLeft Y) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight Y).symm
  exact isColimitOfPreserves (tensorLeft Y)
    (colimit.isColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D) (fun _ ↦ zero)))

/-- Right-whiskered binary pushout copairing `(f | g) : D(2) ⊗ X ⟶ Z` when `(-) ⊗ X` preserves
`D(2)`. -/
@[expose]
noncomputable def tensorRightCopair {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight X)]
    {Z : C} (f g : D ⊗ X ⟶ Z) (h : (zero ▷ X) ≫ f = (zero ▷ X) ≫ g) :
    pushoutPower zero 2 ⊗ X ⟶ Z :=
  (isColimitTensorRightWidePushout zero 2 X).desc
    (WidePushoutShape.mkCocone ((zero ▷ X) ≫ f)
      (fun | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨_ + 2, hk⟩ => absurd hk (by omega))
      (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => h.symm | ⟨_ + 2, hk⟩ => absurd hk (by omega)))

theorem tensorRightCopair_def {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight X)]
    {Z : C} (f g : D ⊗ X ⟶ Z) (h : (zero ▷ X) ≫ f = (zero ▷ X) ≫ g) :
    tensorRightCopair zero X f g h = (isColimitTensorRightWidePushout zero 2 X).desc
      (WidePushoutShape.mkCocone ((zero ▷ X) ≫ f)
        (fun | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨_ + 2, hk⟩ => absurd hk (by omega))
        (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => h.symm | ⟨_ + 2, hk⟩ => absurd hk (by omega))) := rfl

@[reassoc (attr := simp)]
theorem tensorRightCopair_ι_zero {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight X)]
    {Z : C} (f g : D ⊗ X ⟶ Z) (h : (zero ▷ X) ≫ f = (zero ▷ X) ≫ g) :
    (pushoutPowerι zero 2 0 ▷ X) ≫ tensorRightCopair zero X f g h = f :=
  (isColimitTensorRightWidePushout zero 2 X).fac _ (some 0)

@[reassoc (attr := simp)]
theorem tensorRightCopair_ι_one {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight X)]
    {Z : C} (f g : D ⊗ X ⟶ Z) (h : (zero ▷ X) ≫ f = (zero ▷ X) ≫ g) :
    (pushoutPowerι zero 2 1 ▷ X) ≫ tensorRightCopair zero X f g h = g :=
  (isColimitTensorRightWidePushout zero 2 X).fac _ (some 1)

@[reassoc (attr := simp)]
theorem tensorRightCopair_head {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight X)]
    {Z : C} (f g : D ⊗ X ⟶ Z) (h : (zero ▷ X) ≫ f = (zero ▷ X) ≫ g) :
    (pushoutPowerHead zero 2 ▷ X) ≫ tensorRightCopair zero X f g h = (zero ▷ X) ≫ f :=
  (isColimitTensorRightWidePushout zero 2 X).fac _ none

theorem tensorRightCopair_hom_ext {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (X : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight X)]
    {Z : C} {u v : pushoutPower zero 2 ⊗ X ⟶ Z}
    (h₀ : (pushoutPowerι zero 2 0 ▷ X) ≫ u = (pushoutPowerι zero 2 0 ▷ X) ≫ v)
    (h₁ : (pushoutPowerι zero 2 1 ▷ X) ≫ u = (pushoutPowerι zero 2 1 ▷ X) ≫ v) : u = v := by
  apply (isColimitTensorRightWidePushout zero 2 X).hom_ext
  intro j
  rcases j with _ | j
  · have ha : pushoutPowerHead zero 2 ▷ X = (zero ▷ X) ≫ (pushoutPowerι zero 2 0 ▷ X) := by
      rw [← comp_whiskerRight, WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0]
    change (pushoutPowerHead zero 2 ▷ X) ≫ u = (pushoutPowerHead zero 2 ▷ X) ≫ v
    rw [ha, Category.assoc, h₀, ← Category.assoc]
  · fin_cases j
    · exact h₀
    · exact h₁

/-- Left-whiskered binary pushout copairing `(f | g) : Y ⊗ D(2) ⟶ Z` in a braided monoidal
category when `(-) ⊗ Y` preserves `D(2)`. -/
@[expose]
noncomputable def tensorLeftCopair [BraidedCategory C] {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight Y)]
    {Z : C} (f g : Y ⊗ D ⟶ Z) (h : (Y ◁ zero) ≫ f = (Y ◁ zero) ≫ g) :
    Y ⊗ pushoutPower zero 2 ⟶ Z :=
  (isColimitTensorLeftWidePushout zero 2 Y).desc
    (WidePushoutShape.mkCocone ((Y ◁ zero) ≫ f)
      (fun | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨_ + 2, hk⟩ => absurd hk (by omega))
      (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => h.symm | ⟨_ + 2, hk⟩ => absurd hk (by omega)))

theorem tensorLeftCopair_def [BraidedCategory C] {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight Y)]
    {Z : C} (f g : Y ⊗ D ⟶ Z) (h : (Y ◁ zero) ≫ f = (Y ◁ zero) ≫ g) :
    tensorLeftCopair zero Y f g h = (isColimitTensorLeftWidePushout zero 2 Y).desc
      (WidePushoutShape.mkCocone ((Y ◁ zero) ≫ f)
        (fun | ⟨0, _⟩ => f | ⟨1, _⟩ => g | ⟨_ + 2, hk⟩ => absurd hk (by omega))
        (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => h.symm | ⟨_ + 2, hk⟩ => absurd hk (by omega))) := rfl

@[reassoc (attr := simp)]
theorem tensorLeftCopair_ι_zero [BraidedCategory C] {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight Y)]
    {Z : C} (f g : Y ⊗ D ⟶ Z) (h : (Y ◁ zero) ≫ f = (Y ◁ zero) ≫ g) :
    (Y ◁ pushoutPowerι zero 2 0) ≫ tensorLeftCopair zero Y f g h = f :=
  (isColimitTensorLeftWidePushout zero 2 Y).fac _ (some 0)

@[reassoc (attr := simp)]
theorem tensorLeftCopair_ι_one [BraidedCategory C] {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight Y)]
    {Z : C} (f g : Y ⊗ D ⟶ Z) (h : (Y ◁ zero) ≫ f = (Y ◁ zero) ≫ g) :
    (Y ◁ pushoutPowerι zero 2 1) ≫ tensorLeftCopair zero Y f g h = g :=
  (isColimitTensorLeftWidePushout zero 2 Y).fac _ (some 1)

@[reassoc (attr := simp)]
theorem tensorLeftCopair_head [BraidedCategory C] {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight Y)]
    {Z : C} (f g : Y ⊗ D ⟶ Z) (h : (Y ◁ zero) ≫ f = (Y ◁ zero) ≫ g) :
    (Y ◁ pushoutPowerHead zero 2) ≫ tensorLeftCopair zero Y f g h = (Y ◁ zero) ≫ f :=
  (isColimitTensorLeftWidePushout zero 2 Y).fac _ none

theorem tensorLeftCopair_hom_ext [BraidedCategory C] {D : C} (zero : 𝟙_ C ⟶ D)
    [HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero)] (Y : C)
    [PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ D) (fun _ ↦ zero))
      (tensorRight Y)]
    {Z : C} {u v : Y ⊗ pushoutPower zero 2 ⟶ Z}
    (h₀ : (Y ◁ pushoutPowerι zero 2 0) ≫ u = (Y ◁ pushoutPowerι zero 2 0) ≫ v)
    (h₁ : (Y ◁ pushoutPowerι zero 2 1) ≫ u = (Y ◁ pushoutPowerι zero 2 1) ≫ v) : u = v := by
  apply (isColimitTensorLeftWidePushout zero 2 Y).hom_ext
  intro j
  rcases j with _ | j
  · have ha : Y ◁ pushoutPowerHead zero 2 = (Y ◁ zero) ≫ (Y ◁ pushoutPowerι zero 2 0) := by
      rw [← MonoidalCategory.whiskerLeft_comp, WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0]
    change (Y ◁ pushoutPowerHead zero 2) ≫ u = (Y ◁ pushoutPowerHead zero 2) ≫ v
    rw [ha, Category.assoc, h₀, ← Category.assoc]
  · fin_cases j
    · exact h₀
    · exact h₁

end PushoutPower

section InfinitesimalObjectDef

/-- An *infinitesimal object* `(D, zero, counit, mul, coadd)` in a symmetric monoidal category
`C` satisfying **IO.1**–**IO.5** and tensor-right preservation of pushout powers `D(n)` and the
universal colift coequalizer. -/
structure InfinitesimalObject (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The underlying object `D`. -/
  obj : C
  /-- The zero section / basepoint `0 : 𝟙_ C ⟶ D`. -/
  zero : 𝟙_ C ⟶ obj
  /-- The augmentation / counit `ε : D ⟶ 𝟙_ C`. -/
  counit : obj ⟶ 𝟙_ C
  /-- The commutative semigroup multiplication `⊙ : D ⊗ D ⟶ D`. -/
  mul : obj ⊗ obj ⟶ obj
  /-- Existence of `n`-fold pushout powers `D(n)` of `zero : 𝟙_ C ⟶ D` (**IO.1**). -/
  hasWidePushout : ∀ n : ℕ, HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ obj) (fun _ ↦ zero)
  /-- Right tensoring `(-) ⊗ X` preserves all pushout powers `D(n)`. -/
  preservesWidePushout : ∀ (n : ℕ) (X : C),
    PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ obj) (fun _ ↦ zero))
      (tensorRight X) := by infer_instance
  /-- Right tensoring `(-) ⊗ X` preserves the universal colift coequalizer. -/
  preservesCoeq : ∀ X : C,
    PreservesColimit (parallelPair ((counit ≫ zero) ⊗ₘ zero) (obj ◁ zero))
      (tensorRight X) := by infer_instance
  /-- The coaddition morphism `δ : D ⟶ D(2)`. -/
  coadd : obj ⟶ @pushoutPower C _ _ obj zero 2 (hasWidePushout 2)
  /-- `zero` is a section of `counit` (**IO.1**). -/
  zero_counit : zero ≫ counit = 𝟙 (𝟙_ C)
  /-- Commutativity of `mul` (**IO.2**). -/
  mul_comm : (β_ obj obj).hom ≫ mul = mul
  /-- Associativity of `mul` (**IO.2**). -/
  mul_assoc : (mul ▷ obj) ≫ mul = (α_ obj obj obj).hom ≫ (obj ◁ mul) ≫ mul
  /-- `zero` is an absorbing element for `mul` (**IO.2**). -/
  mul_zero : (ρ_ obj).inv ≫ (obj ◁ zero) ≫ mul = counit ≫ zero
  /-- `coadd` is a morphism in the coslice `𝟙_ C / C` (**IO.3**). -/
  zero_coadd : zero ≫ coadd = @pushoutPowerHead C _ _ obj zero 2 (hasWidePushout 2)
  /-- Coassociativity of `coadd` (**IO.3**). -/
  coadd_coassoc :
    coadd ≫ @pushoutAddLeft C _ _ obj zero (hasWidePushout 2) (hasWidePushout 3)
        coadd zero_coadd =
      coadd ≫ @pushoutAddRight C _ _ obj zero (hasWidePushout 2) (hasWidePushout 3)
        coadd zero_coadd
  /-- Cocommutativity of `coadd` (**IO.3**). -/
  coadd_cocomm : coadd ≫ @pushoutSwap C _ _ obj zero (hasWidePushout 2) = coadd
  /-- Counitality of `coadd` (**IO.3**). -/
  coadd_counit :
    coadd ≫ @pushoutCopair C _ _ obj zero (hasWidePushout 2) obj (counit ≫ zero) (𝟙 obj)
      (by rw [← Category.assoc, zero_counit, Category.id_comp, Category.comp_id]) = 𝟙 obj
  /-- Coadditivity of `mul` (**IO.4**). -/
  mul_coadd :
    (obj ◁ coadd) ≫
      @tensorLeftCopair C _ _ _ obj zero (hasWidePushout 2) obj (preservesWidePushout 2 obj)
        (@pushoutPower C _ _ obj zero 2 (hasWidePushout 2))
        (mul ≫ @pushoutPowerι C _ _ obj zero 2 (hasWidePushout 2) 0)
        (mul ≫ @pushoutPowerι C _ _ obj zero 2 (hasWidePushout 2) 1)
        (by
          have h0 : (obj ◁ zero) ≫ mul = (ρ_ obj).hom ≫ counit ≫ zero := by
            rw [← mul_zero, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (obj ◁ zero), h0, ← Category.assoc (obj ◁ zero), h0]
          simp only [Category.assoc]
          rw [WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0,
            WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 1]) =
      mul ≫ coadd
  /-- Universal colift coequalizer axiom (**IO.5**). -/
  isColimitCoeq :
    let : HasWidePushout (𝟙_ C) (fun _ : Fin 2 ↦ obj) (fun _ ↦ zero) := hasWidePushout 2
    let : PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin 2 ↦ obj)
        (fun _ ↦ zero)) (tensorRight obj) := preservesWidePushout 2 obj
    let coliftMap : obj ⊗ obj ⟶ pushoutPower zero 2 :=
      (obj ◁ coadd) ≫ tensorLeftCopair zero obj
        ((counit ▷ obj) ≫ (λ_ obj).hom ≫ pushoutPowerι zero 2 0)
        (mul ≫ pushoutPowerι zero 2 1)
        (by
          have h0 : (obj ◁ zero) ≫ mul = (ρ_ obj).hom ≫ counit ≫ zero := by
            rw [← mul_zero, Iso.hom_inv_id_assoc]
          have h1 : ((obj ◁ zero) ≫ (counit ▷ obj)) ≫ (λ_ obj).hom =
              (ρ_ obj).hom ≫ counit ≫ zero := by
            rw [whisker_exchange, Category.assoc, leftUnitor_naturality, ← Category.assoc,
              unitors_equal, rightUnitor_naturality, Category.assoc]
          rw [← Category.assoc (obj ◁ zero),
            ← Category.assoc ((obj ◁ zero) ≫ (counit ▷ obj)), h1,
            ← Category.assoc (obj ◁ zero), h0]
          simp only [Category.assoc]
          rw [WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0,
            WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 1])
    IsColimit (Cofork.ofπ (f := (counit ≫ zero) ⊗ₘ zero) (g := obj ◁ zero) coliftMap (by
      have h1 : ((obj ◁ zero) ≫ (counit ▷ obj)) ≫ (λ_ obj).hom =
          (ρ_ obj).hom ≫ counit ≫ zero := by
        rw [whisker_exchange, Category.assoc, leftUnitor_naturality, ← Category.assoc,
          unitors_equal, rightUnitor_naturality, Category.assoc]
      have hleg : (obj ◁ zero) ≫ coliftMap = (ρ_ obj).hom ≫ counit ≫ pushoutPowerHead zero 2 := by
        dsimp [coliftMap]
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, zero_coadd,
          tensorLeftCopair_head, ← Category.assoc, ← Category.assoc, h1, Category.assoc,
          Category.assoc, WidePushout.arrow_ι (fun _ : Fin 2 ↦ zero) 0]
      rw [hleg]
      have hf : ((counit ≫ zero) ⊗ₘ zero) =
          (counit ▷ 𝟙_ C) ≫ (zero ▷ 𝟙_ C) ≫ (obj ◁ zero) := by
        rw [tensorHom_def, comp_whiskerRight, Category.assoc]
      rw [hf, Category.assoc, Category.assoc, hleg, ← Category.assoc (zero ▷ 𝟙_ C),
        rightUnitor_naturality, Category.assoc, ← Category.assoc zero, zero_counit,
        Category.id_comp, ← Category.assoc (counit ▷ 𝟙_ C), rightUnitor_naturality,
        Category.assoc]))

namespace InfinitesimalObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

attribute [instance] hasWidePushout preservesWidePushout preservesCoeq
attribute [reassoc (attr := simp)] zero_counit
attribute [reassoc] mul_comm mul_assoc mul_zero zero_coadd coadd_coassoc coadd_cocomm
  coadd_counit mul_coadd

/-- The `n`-th pushout power `D(n)` of an infinitesimal object `D`. -/
noncomputable abbrev power (D : InfinitesimalObject C) (n : ℕ) : C := pushoutPower D.zero n

theorem power_def (D : InfinitesimalObject C) (n : ℕ) :
    D.power n = pushoutPower D.zero n := rfl

/-- The `j`-th canonical inclusion `ι_j : D ⟶ D(n)` of an infinitesimal object `D`. -/
noncomputable abbrev ι (D : InfinitesimalObject C) (n : ℕ) (j : Fin n) : D.obj ⟶ D.power n :=
  pushoutPowerι D.zero n j

theorem ι_def (D : InfinitesimalObject C) (n : ℕ) (j : Fin n) :
    D.ι n j = pushoutPowerι D.zero n j := rfl

/-- The canonical apex inclusion `𝟙_ C ⟶ D(n)` of an infinitesimal object `D`. -/
noncomputable abbrev head (D : InfinitesimalObject C) (n : ℕ) : 𝟙_ C ⟶ D.power n :=
  pushoutPowerHead D.zero n

theorem head_def (D : InfinitesimalObject C) (n : ℕ) :
    D.head n = pushoutPowerHead D.zero n := rfl

@[reassoc (attr := simp)]
theorem zero_ι (D : InfinitesimalObject C) (n : ℕ) (j : Fin n) :
    D.zero ≫ D.ι n j = D.head n :=
  WidePushout.arrow_ι (fun _ : Fin n ↦ D.zero) j

@[reassoc]
theorem zero_mul (D : InfinitesimalObject C) :
    (λ_ D.obj).inv ≫ (D.zero ▷ D.obj) ≫ D.mul = D.counit ≫ D.zero := by
  have hb : (D.zero ▷ D.obj) ≫ (β_ D.obj D.obj).hom =
      (β_ (𝟙_ C) D.obj).hom ≫ (D.obj ◁ D.zero) := by simp
  calc
    (λ_ D.obj).inv ≫ (D.zero ▷ D.obj) ≫ D.mul
      = (λ_ D.obj).inv ≫ (D.zero ▷ D.obj) ≫ (β_ D.obj D.obj).hom ≫ D.mul := by rw [D.mul_comm]
    _ = (λ_ D.obj).inv ≫ (β_ (𝟙_ C) D.obj).hom ≫ (D.obj ◁ D.zero) ≫ D.mul := by
        rw [← Category.assoc (D.zero ▷ D.obj), hb, Category.assoc]
    _ = (ρ_ D.obj).inv ≫ (D.obj ◁ D.zero) ≫ D.mul := by simp
    _ = D.counit ≫ D.zero := D.mul_zero

@[reassoc]
theorem mul_zero_hom (D : InfinitesimalObject C) :
    (D.obj ◁ D.zero) ≫ D.mul = (ρ_ D.obj).hom ≫ D.counit ≫ D.zero := by
  rw [← D.mul_zero, Iso.hom_inv_id_assoc]

@[reassoc]
theorem zero_mul_hom (D : InfinitesimalObject C) :
    (D.zero ▷ D.obj) ≫ D.mul = (λ_ D.obj).hom ≫ D.counit ≫ D.zero := by
  rw [← D.zero_mul, Iso.hom_inv_id_assoc]

/-- The multiplication `mul` preserves the counit `counit`. -/
@[reassoc]
theorem mul_counit (D : InfinitesimalObject C) :
    D.mul ≫ D.counit = (D.obj ◁ D.counit) ≫ (ρ_ D.obj).hom ≫ D.counit := by
  have h1 : ((D.obj ⊗ D.obj) ◁ D.zero) ≫ (D.mul ▷ D.obj) ≫ D.mul =
      (ρ_ (D.obj ⊗ D.obj)).hom ≫ D.mul ≫ D.counit ≫ D.zero := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, D.mul_zero_hom,
      ← Category.assoc (D.mul ▷ 𝟙_ C), rightUnitor_naturality, Category.assoc]
  have h2 : ((D.obj ⊗ D.obj) ◁ D.zero) ≫ (D.mul ▷ D.obj) ≫ D.mul =
      (ρ_ (D.obj ⊗ D.obj)).hom ≫ (D.obj ◁ D.counit) ≫ (ρ_ D.obj).hom ≫ D.counit ≫ D.zero := by
    rw [D.mul_assoc, ← Category.assoc, associator_naturality_right, Category.assoc,
      ← Category.assoc (D.obj ◁ (D.obj ◁ D.zero)), ← MonoidalCategory.whiskerLeft_comp,
      D.mul_zero_hom, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, D.mul_zero_hom,
      ← Category.assoc (α_ D.obj D.obj (𝟙_ C)).hom]
    have hcoh : (α_ D.obj D.obj (𝟙_ C)).hom ≫ (D.obj ◁ (ρ_ D.obj).hom) =
        (ρ_ (D.obj ⊗ D.obj)).hom := by
      monoidal_coherence
    rw [hcoh]
  have h3 : D.mul ≫ D.counit ≫ D.zero =
      (D.obj ◁ D.counit) ≫ (ρ_ D.obj).hom ≫ D.counit ≫ D.zero :=
    (cancel_epi (ρ_ (D.obj ⊗ D.obj)).hom).mp (h1.symm.trans h2)
  calc
    D.mul ≫ D.counit
      = (D.mul ≫ D.counit) ≫ (D.zero ≫ D.counit) := by rw [D.zero_counit, Category.comp_id]
    _ = (D.mul ≫ D.counit ≫ D.zero) ≫ D.counit := by simp only [Category.assoc]
    _ = ((D.obj ◁ D.counit) ≫ (ρ_ D.obj).hom ≫ D.counit ≫ D.zero) ≫ D.counit := by rw [h3]
    _ = (D.obj ◁ D.counit) ≫ (ρ_ D.obj).hom ≫ D.counit := by
        simp only [Category.assoc]
        rw [D.zero_counit, Category.comp_id]

/-- Right counitality of `coadd`. -/
@[reassoc]
theorem coadd_counit_right (D : InfinitesimalObject C) :
    D.coadd ≫ pushoutCopair D.zero (𝟙 D.obj) (D.counit ≫ D.zero)
      (by rw [Category.comp_id, ← Category.assoc, D.zero_counit, Category.id_comp]) = 𝟙 D.obj := by
  have hswap : pushoutCopair D.zero (𝟙 D.obj) (D.counit ≫ D.zero)
        (by rw [Category.comp_id, ← Category.assoc, D.zero_counit, Category.id_comp]) =
      pushoutSwap D.zero ≫ pushoutCopair D.zero (D.counit ≫ D.zero) (𝟙 D.obj)
        (by rw [← Category.assoc, D.zero_counit, Category.id_comp, Category.comp_id]) := by
    apply pushoutCopair_hom_ext <;> simp
  rw [hswap, ← Category.assoc, D.coadd_cocomm, D.coadd_counit]

/-- The universal colift morphism `D ⊗ D ⟶ D(2)` in **IO.5**. -/
@[expose]
noncomputable def colift (D : InfinitesimalObject C) : D.obj ⊗ D.obj ⟶ D.power 2 :=
  (D.obj ◁ D.coadd) ≫ tensorLeftCopair D.zero D.obj
    ((D.counit ▷ D.obj) ≫ (λ_ D.obj).hom ≫ D.ι 2 0)
    (D.mul ≫ D.ι 2 1)
    (by
      have h1 : ((D.obj ◁ D.zero) ≫ (D.counit ▷ D.obj)) ≫ (λ_ D.obj).hom =
          (ρ_ D.obj).hom ≫ D.counit ≫ D.zero := by
        rw [whisker_exchange, Category.assoc, leftUnitor_naturality, ← Category.assoc,
          unitors_equal, rightUnitor_naturality, Category.assoc]
      rw [← Category.assoc (D.obj ◁ D.zero),
        ← Category.assoc ((D.obj ◁ D.zero) ≫ (D.counit ▷ D.obj)), h1,
        ← Category.assoc (D.obj ◁ D.zero), D.mul_zero_hom]
      simp only [Category.assoc, D.zero_ι])

theorem colift_def (D : InfinitesimalObject C) :
    D.colift = (D.obj ◁ D.coadd) ≫ tensorLeftCopair D.zero D.obj
      ((D.counit ▷ D.obj) ≫ (λ_ D.obj).hom ≫ D.ι 2 0)
      (D.mul ≫ D.ι 2 1)
      (by
        have h1 : ((D.obj ◁ D.zero) ≫ (D.counit ▷ D.obj)) ≫ (λ_ D.obj).hom =
            (ρ_ D.obj).hom ≫ D.counit ≫ D.zero := by
          rw [whisker_exchange, Category.assoc, leftUnitor_naturality, ← Category.assoc,
            unitors_equal, rightUnitor_naturality, Category.assoc]
        rw [← Category.assoc (D.obj ◁ D.zero),
          ← Category.assoc ((D.obj ◁ D.zero) ≫ (D.counit ▷ D.obj)), h1,
          ← Category.assoc (D.obj ◁ D.zero), D.mul_zero_hom]
        simp only [Category.assoc, D.zero_ι]) := rfl

@[reassoc (attr := simp)]
theorem whiskerLeft_zero_colift (D : InfinitesimalObject C) :
    (D.obj ◁ D.zero) ≫ D.colift = (ρ_ D.obj).hom ≫ D.counit ≫ D.head 2 := by
  have h1 : ((D.obj ◁ D.zero) ≫ (D.counit ▷ D.obj)) ≫ (λ_ D.obj).hom =
      (ρ_ D.obj).hom ≫ D.counit ≫ D.zero := by
    rw [whisker_exchange, Category.assoc, leftUnitor_naturality, ← Category.assoc,
      unitors_equal, rightUnitor_naturality, Category.assoc]
  rw [colift_def, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, D.zero_coadd,
    tensorLeftCopair_head, ← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc,
    D.zero_ι]

@[reassoc (attr := simp)]
theorem zero_tensor_zero_colift (D : InfinitesimalObject C) :
    (D.zero ⊗ₘ D.zero) ≫ D.colift = (λ_ (𝟙_ C)).hom ≫ D.head 2 := by
  rw [tensorHom_def, Category.assoc, D.whiskerLeft_zero_colift,
    ← Category.assoc (D.zero ▷ 𝟙_ C), rightUnitor_naturality, Category.assoc,
    ← Category.assoc D.zero, D.zero_counit, Category.id_comp, unitors_equal]

/-- The parallel-pair compatibility condition for `D.colift`. -/
theorem colift_coeq_cond (D : InfinitesimalObject C) :
    ((D.counit ≫ D.zero) ⊗ₘ D.zero) ≫ D.colift = (D.obj ◁ D.zero) ≫ D.colift := by
  have hf : ((D.counit ≫ D.zero) ⊗ₘ D.zero) =
      (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [hf, Category.assoc, Category.assoc, D.whiskerLeft_zero_colift,
    ← Category.assoc (D.zero ▷ 𝟙_ C), rightUnitor_naturality, Category.assoc,
    ← Category.assoc D.zero, D.zero_counit, Category.id_comp, ← Category.assoc,
    rightUnitor_naturality, Category.assoc]

/-- The cofork of `D.colift` over `((counit ≫ zero) ⊗ₘ zero, obj ◁ zero)`. -/
@[expose]
noncomputable def coliftCofork (D : InfinitesimalObject C) :
    Cofork ((D.counit ≫ D.zero) ⊗ₘ D.zero) (D.obj ◁ D.zero) :=
  Cofork.ofπ D.colift D.colift_coeq_cond

theorem coliftCofork_def (D : InfinitesimalObject C) :
    D.coliftCofork = Cofork.ofπ D.colift D.colift_coeq_cond := rfl

@[simp]
theorem coliftCofork_pt (D : InfinitesimalObject C) : D.coliftCofork.pt = D.power 2 := rfl

@[simp]
theorem coliftCofork_π (D : InfinitesimalObject C) : D.coliftCofork.π = D.colift := rfl

/-- `D.coliftCofork` is a colimit coequalizer cocone (**IO.5**). -/
@[expose]
noncomputable def isColimitColiftCofork (D : InfinitesimalObject C) :
    IsColimit D.coliftCofork :=
  D.isColimitCoeq

private theorem pushout_square_comm (D : InfinitesimalObject C) :
    ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ D.colift = D.counit ≫ (D.zero ≫ D.ι 2 0) := by
  rw [Category.assoc, D.whiskerLeft_zero_colift, Iso.inv_hom_id_assoc, D.zero_ι]

private theorem cocone_coeq_iff_pushout (D : InfinitesimalObject C) {Z : C}
    (u : D.obj ⊗ D.obj ⟶ Z) (v : 𝟙_ C ⟶ Z) :
    (((D.counit ≫ D.zero) ⊗ₘ D.zero) ≫ u = (D.obj ◁ D.zero) ≫ u ∧
      v = (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ u) ↔
    ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ u = D.counit ≫ v := by
  constructor
  · rintro ⟨hu, rfl⟩
    have hf : ((D.counit ≫ D.zero) ⊗ₘ D.zero) =
        (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
      rw [tensorHom_def, comp_whiskerRight, Category.assoc]
    have hzz : (D.zero ⊗ₘ D.zero) = (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
      rw [tensorHom_def]
    calc
      ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ u
        = (ρ_ D.obj).inv ≫ ((D.counit ≫ D.zero) ⊗ₘ D.zero) ≫ u := by rw [Category.assoc, hu]
      _ = (ρ_ D.obj).inv ≫ (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) ≫ u := by
          rw [hf, Category.assoc, Category.assoc]
      _ = D.counit ≫ (ρ_ (𝟙_ C)).inv ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) ≫ u := by
          rw [← Category.assoc (ρ_ D.obj).inv, ← rightUnitor_inv_naturality, Category.assoc]
      _ = D.counit ≫ (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ u := by
          rw [hzz, unitors_inv_equal]
          simp only [Category.assoc]
  · intro hp
    have hv : v = (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ u := by
      have h0 : D.zero ≫ ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ u =
          D.zero ≫ D.counit ≫ v := by rw [hp]
      have h0' : D.zero ≫ D.counit ≫ v = v := by
        rw [← Category.assoc, D.zero_counit, Category.id_comp]
      rw [h0'] at h0
      have hleft : (λ_ (𝟙_ C)).inv ≫ (D.zero ▷ 𝟙_ C) = D.zero ≫ (ρ_ D.obj).inv := by
        rw [unitors_inv_equal, ← rightUnitor_inv_naturality D.zero]
      rw [← h0, tensorHom_def, Category.assoc (D.zero ▷ 𝟙_ C),
        ← Category.assoc (λ_ (𝟙_ C)).inv, hleft]
      simp only [Category.assoc]
    refine ⟨?_, hv⟩
    have hf : ((D.counit ≫ D.zero) ⊗ₘ D.zero) =
        (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
      rw [tensorHom_def, comp_whiskerRight, Category.assoc]
    have hzz : (D.zero ⊗ₘ D.zero) = (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
      rw [tensorHom_def]
    calc
      ((D.counit ≫ D.zero) ⊗ₘ D.zero) ≫ u
        = (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) ≫ u := by
          rw [hf, Category.assoc, Category.assoc]
      _ = ((D.counit ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).inv ≫
            (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) ≫ u := by
          rw [Category.assoc (D.counit ▷ 𝟙_ C), Iso.hom_inv_id_assoc]
      _ = (ρ_ D.obj).hom ≫ D.counit ≫ v := by
          rw [rightUnitor_naturality, Category.assoc, hv, hzz, unitors_inv_equal]
          simp only [Category.assoc]
      _ = (ρ_ D.obj).hom ≫ ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ u := by rw [hp]
      _ = (D.obj ◁ D.zero) ≫ u := by rw [← Category.assoc, Iso.hom_inv_id_assoc]

/-- The universal colift coequalizer (**IO.5**) implies that `D.colift` forms a pushout
square with `D.counit`, `(ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)`, and `D.zero ≫ D.ι 2 0`. -/
theorem isPushout_colift (D : InfinitesimalObject C) :
    IsPushout D.counit ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) (D.zero ≫ D.ι 2 0) D.colift := by
  refine IsPushout.of_isColimit' ⟨D.pushout_square_comm.symm⟩ ?_
  let desc : ∀ s : PushoutCocone D.counit ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)),
      D.power 2 ⟶ s.pt := fun s ↦
    D.isColimitColiftCofork.desc
      (Cofork.ofπ s.inr ((D.cocone_coeq_iff_pushout s.inr s.inl).mpr s.condition.symm).1)
  refine PushoutCocone.IsColimit.mk _ desc (fun s ↦ ?_) (fun s ↦ ?_) (fun s m _ hm2 ↦ ?_)
  · have hv := ((D.cocone_coeq_iff_pushout s.inr s.inl).mpr s.condition.symm).2
    have hπ : D.colift ≫ desc s = s.inr :=
      D.isColimitColiftCofork.fac _ WalkingParallelPair.one
    calc
      (D.zero ≫ D.ι 2 0) ≫ desc s
        = ((λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ D.colift) ≫ desc s := by
          rw [D.zero_tensor_zero_colift, Iso.inv_hom_id_assoc, D.zero_ι]
      _ = (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ s.inr := by
          rw [Category.assoc, Category.assoc, hπ]
      _ = s.inl := hv.symm
  · exact D.isColimitColiftCofork.fac _ WalkingParallelPair.one
  · refine Cofork.IsColimit.hom_ext D.isColimitColiftCofork ?_
    change D.colift ≫ m = D.colift ≫ desc s
    dsimp [desc]
    exact hm2.trans (D.isColimitColiftCofork.fac
      (Cofork.ofπ s.inr ((D.cocone_coeq_iff_pushout s.inr s.inl).mpr s.condition.symm).1)
      WalkingParallelPair.one).symm

/-- Conversely, if `D.colift` forms a pushout square with `D.counit`,
`(ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)`, and `D.zero ≫ D.ι 2 0`, then `D.coliftCofork` is a
colimit coequalizer. -/
@[expose]
noncomputable def isPushoutOfIsColimitColift (D : InfinitesimalObject C)
    (hp : IsPushout D.counit ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) (D.zero ≫ D.ι 2 0) D.colift) :
    IsColimit D.coliftCofork := by
  have cocone_iff : ∀ {Z : C} (u : D.obj ⊗ D.obj ⟶ Z) (v : 𝟙_ C ⟶ Z),
      (((D.counit ≫ D.zero) ⊗ₘ D.zero) ≫ u = (D.obj ◁ D.zero) ≫ u ∧
        v = (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ u) →
      ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ u = D.counit ≫ v := by
    rintro Z u v ⟨hu, rfl⟩
    have hf : ((D.counit ≫ D.zero) ⊗ₘ D.zero) =
        (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
      rw [tensorHom_def, comp_whiskerRight, Category.assoc]
    have hzz : (D.zero ⊗ₘ D.zero) = (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) := by
      rw [tensorHom_def]
    calc
      ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ u
        = (ρ_ D.obj).inv ≫ ((D.counit ≫ D.zero) ⊗ₘ D.zero) ≫ u := by rw [Category.assoc, hu]
      _ = (ρ_ D.obj).inv ≫ (D.counit ▷ 𝟙_ C) ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) ≫ u := by
          rw [hf, Category.assoc, Category.assoc]
      _ = D.counit ≫ (ρ_ (𝟙_ C)).inv ≫ (D.zero ▷ 𝟙_ C) ≫ (D.obj ◁ D.zero) ≫ u := by
          rw [← Category.assoc (ρ_ D.obj).inv, ← rightUnitor_inv_naturality, Category.assoc]
      _ = D.counit ≫ (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ u := by
          rw [hzz, unitors_inv_equal]
          simp only [Category.assoc]
  let desc : ∀ s : Cofork ((D.counit ≫ D.zero) ⊗ₘ D.zero) (D.obj ◁ D.zero),
      D.power 2 ⟶ s.pt := fun s ↦
    let v : 𝟙_ C ⟶ s.pt := (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ s.π
    hp.isColimit.desc
      (PushoutCocone.mk v s.π (cocone_iff s.π v ⟨s.condition, rfl⟩).symm)
  refine Cofork.IsColimit.mk _ desc (fun s ↦ ?_) (fun s m hm ↦ ?_)
  · exact hp.isColimit.fac _ WalkingSpan.right
  · change D.power 2 ⟶ s.pt at m
    change D.colift ≫ m = s.π at hm
    set v : 𝟙_ C ⟶ s.pt := (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ s.π
    have hcond : ((ρ_ D.obj).inv ≫ (D.obj ◁ D.zero)) ≫ s.π = D.counit ≫ v :=
      cocone_iff s.π v ⟨s.condition, rfl⟩
    refine PushoutCocone.IsColimit.hom_ext hp.isColimit ?_ ?_
    · change (D.zero ≫ D.ι 2 0) ≫ m = (D.zero ≫ D.ι 2 0) ≫ desc s
      have hleft : (D.zero ≫ D.ι 2 0) ≫ m = v := by
        calc
          (D.zero ≫ D.ι 2 0) ≫ m
            = ((λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ D.colift) ≫ m := by
              rw [D.zero_tensor_zero_colift, Iso.inv_hom_id_assoc, D.zero_ι]
          _ = (λ_ (𝟙_ C)).inv ≫ (D.zero ⊗ₘ D.zero) ≫ s.π := by
              rw [Category.assoc ((λ_ (𝟙_ C)).inv), Category.assoc (D.zero ⊗ₘ D.zero), hm]
      exact hleft.trans (hp.isColimit.fac (PushoutCocone.mk v s.π hcond.symm)
        WalkingSpan.left).symm
    · change D.colift ≫ m = D.colift ≫ desc s
      exact hm.trans (hp.isColimit.fac (PushoutCocone.mk v s.π hcond.symm)
        WalkingSpan.right).symm

end InfinitesimalObject

end InfinitesimalObjectDef

section SharedCoherence

section TensorPower
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left-associated `k`-fold tensor power `A^{\otimes k}` of an object `A : C`. -/
@[expose]
def tensorPower (A : C) : ℕ → C
  | 0 => 𝟙_ C
  | k + 1 => tensorPower A k ⊗ A

@[simp]
theorem tensorPower_zero (A : C) : tensorPower A 0 = 𝟙_ C := rfl

@[simp]
theorem tensorPower_succ (A : C) (k : ℕ) : tensorPower A (k + 1) = tensorPower A k ⊗ A := rfl

end TensorPower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Natural isomorphism `iter (tensorLeft A) k ≅ tensorLeft (tensorPower A k)` in a braided
monoidal category. -/
@[expose]
noncomputable def iterTensorLeftIso (A : C) :
    ∀ k : ℕ, iter (tensorLeft A) k ≅ tensorLeft (tensorPower A k)
  | 0 => NatIso.ofComponents (fun X ↦ (λ_ X).symm) (fun f ↦ by dsimp [tensorPower]; simp)
  | k + 1 =>
    NatIso.ofComponents
      (fun X ↦ (Functor.isoWhiskerRight (iterTensorLeftIso A k) (tensorLeft A)).app X ≪≫
        (α_ A (tensorPower A k) X).symm ≪≫
        whiskerRightIso (β_ A (tensorPower A k)) X)
      (fun {X Y} f ↦ by
        dsimp [tensorPower]
        simp only [whiskerRightIso_hom, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, (iterTensorLeftIso A k).hom.naturality f,
          MonoidalCategory.whiskerLeft_comp_assoc]
        change (A ◁ (iterTensorLeftIso A k).hom.app X) ≫
            (A ◁ (tensorPower A k ◁ f)) ≫ (α_ A (tensorPower A k) Y).inv ≫
              ((β_ A (tensorPower A k)).hom ▷ Y) =
          (A ◁ (iterTensorLeftIso A k).hom.app X) ≫ (α_ A (tensorPower A k) X).inv ≫
            ((β_ A (tensorPower A k)).hom ▷ X) ≫ ((tensorPower A k ⊗ A) ◁ f)
        rw [associator_inv_naturality_right_assoc, whisker_exchange])

@[simp]
theorem iterTensorLeftIso_zero_hom_app (A X : C) :
    (iterTensorLeftIso A 0).hom.app X = (λ_ X).symm.hom := rfl

@[simp]
theorem iterTensorLeftIso_zero_inv_app (A X : C) :
    (iterTensorLeftIso A 0).inv.app X = (λ_ X).symm.inv := rfl

@[simp]
theorem iterTensorLeftIso_succ_hom_app (A : C) (k : ℕ) (X : C) :
    (iterTensorLeftIso A (k + 1)).hom.app X =
      (A ◁ (iterTensorLeftIso A k).hom.app X) ≫ (α_ A (tensorPower A k) X).inv ≫
        ((β_ A (tensorPower A k)).hom ▷ X) := rfl

@[simp]
theorem iterTensorLeftIso_succ_inv_app (A : C) (k : ℕ) (X : C) :
    (iterTensorLeftIso A (k + 1)).inv.app X =
      ((β_ A (tensorPower A k)).inv ▷ X) ≫ (α_ A (tensorPower A k) X).hom ≫
        (A ◁ (iterTensorLeftIso A k).inv.app X) := by
  simp [iterTensorLeftIso]

/-- Natural isomorphism `tensorRight Y ⋙ tensorLeft B ≅ tensorRight (B ⊗ Y)` in a braided
monoidal category. -/
@[expose]
noncomputable def tensorLeftTensorRightIso (B Y : C) :
    tensorRight Y ⋙ tensorLeft B ≅ tensorRight (B ⊗ Y) :=
  NatIso.ofComponents
    (fun Z ↦ (α_ B Z Y).symm ≪≫ whiskerRightIso (β_ B Z) Y ≪≫ α_ Z B Y)
    (fun {Z₁ Z₂} f ↦ by
      dsimp
      simp only [whiskerRightIso_hom, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left])

@[simp]
theorem tensorLeftTensorRightIso_hom_app (B Y Z : C) :
    (tensorLeftTensorRightIso B Y).hom.app Z =
      (α_ B Z Y).inv ≫ ((β_ B Z).hom ▷ Y) ≫ (α_ Z B Y).hom := rfl

@[simp]
theorem tensorLeftTensorRightIso_inv_app (B Y Z : C) :
    (tensorLeftTensorRightIso B Y).inv.app Z =
      (α_ Z B Y).inv ≫ ((β_ B Z).inv ▷ Y) ≫ (α_ B Z Y).hom := by
  simp [tensorLeftTensorRightIso]

/-- Any cocone whose right-tensorings `(-) ⊗ Z` are colimits is preserved by
`tensorRight Y ⋙ iter (tensorLeft D.obj) k`. -/
@[expose]
noncomputable def isColimitIterTensorLeftOfRight (D : InfinitesimalObject C)
    {J : Type w} [Category.{w'} J] {K : J ⥤ C} (c : Cocone K)
    (hc : ∀ Z : C, IsColimit ((tensorRight Z).mapCocone c)) (k : ℕ) (Y : C) :
    IsColimit ((iter (tensorLeft D.obj) k).mapCocone ((tensorRight Y).mapCocone c)) := by
  have h1 : IsColimit ((tensorRight (tensorPower D.obj k ⊗ Y)).mapCocone c) :=
    hc (tensorPower D.obj k ⊗ Y)
  let isoF : tensorRight (tensorPower D.obj k ⊗ Y) ≅
      tensorRight Y ⋙ iter (tensorLeft D.obj) k :=
    (tensorLeftTensorRightIso (tensorPower D.obj k) Y).symm ≪≫
      Functor.isoWhiskerLeft (tensorRight Y) (iterTensorLeftIso D.obj k).symm
  let α : K ⋙ tensorRight (tensorPower D.obj k ⊗ Y) ≅
      (K ⋙ tensorRight Y) ⋙ iter (tensorLeft D.obj) k :=
    Functor.isoWhiskerLeft K isoF ≪≫
      (Functor.associator K (tensorRight Y) (iter (tensorLeft D.obj) k)).symm
  have h2 : IsColimit ((Cocone.precompose α.inv).obj
      ((tensorRight (tensorPower D.obj k ⊗ Y)).mapCocone c)) :=
    (IsColimit.precomposeInvEquiv α _).symm h1
  have isoCocone : (Cocone.precompose α.inv).obj
        ((tensorRight (tensorPower D.obj k ⊗ Y)).mapCocone c) ≅
      (iter (tensorLeft D.obj) k).mapCocone ((tensorRight Y).mapCocone c) :=
    Cocone.ext (isoF.app c.pt) (fun j ↦ by
      dsimp [α]
      rw [Category.id_comp, Category.assoc]
      change isoF.inv.app (K.obj j) ≫ (tensorRight (tensorPower D.obj k ⊗ Y)).map (c.ι.app j) ≫
          isoF.hom.app c.pt = (tensorRight Y ⋙ iter (tensorLeft D.obj) k).map (c.ι.app j)
      have hnat := isoF.hom.naturality (c.ι.app j)
      dsimp at hnat ⊢
      rw [hnat, Iso.inv_hom_id_app_assoc])
  exact IsColimit.ofIsoColimit h2 isoCocone

/-- `tensorRight Y ⋙ iter (tensorLeft D.obj) k` preserves all pushout powers `D(n)`. -/
@[expose]
noncomputable def InfinitesimalObject.isColimitIterTensorLeftWidePushout
    (D : InfinitesimalObject C) (n k : ℕ) (Y : C) :
    IsColimit ((iter (tensorLeft D.obj) k).mapCocone ((tensorRight Y).mapCocone
      (colimit.cocone (WidePushoutShape.wideSpan (𝟙_ C) (fun _ : Fin n ↦ D.obj)
        (fun _ ↦ D.zero))))) :=
  isColimitIterTensorLeftOfRight D _
    (fun Z ↦ isColimitOfPreserves (tensorRight Z) (colimit.isColimit _)) k Y

/-- `tensorRight Y ⋙ iter (tensorLeft D.obj) k` preserves the universal colift coequalizer
`D.coliftCofork`. -/
@[expose]
noncomputable def InfinitesimalObject.isColimitIterTensorLeftColift
    (D : InfinitesimalObject C) (k : ℕ) (Y : C) :
    IsColimit ((iter (tensorLeft D.obj) k).mapCocone
      ((tensorRight Y).mapCocone D.coliftCofork)) :=
  isColimitIterTensorLeftOfRight D D.coliftCofork
    (fun Z ↦ isColimitOfPreserves (tensorRight Z) D.isColimitColiftCofork) k Y

end SharedCoherence

section Witnesses

section UnitWitness

/-- The trivial infinitesimal object on the monoidal unit `𝟙_ C` in any symmetric monoidal
category `C`. -/
@[expose]
noncomputable def InfinitesimalObject.unit (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : InfinitesimalObject C :=
  let unitCocone : ∀ n : ℕ, Cocone (WidePushoutShape.wideSpan (𝟙_ C)
      (fun _ : Fin n ↦ 𝟙_ C) (fun _ ↦ 𝟙 (𝟙_ C))) := fun n ↦
    WidePushoutShape.mkCocone (𝟙 (𝟙_ C)) (fun _ : Fin n ↦ 𝟙 (𝟙_ C))
      (fun _ ↦ Category.id_comp (𝟙 (𝟙_ C)))
  let mkPushout : ∀ (F : C ⥤ C) (n : ℕ), IsColimit (F.mapCocone (unitCocone n)) := fun F n ↦
    IsColimit.mk (fun s ↦ s.ι.app none)
      (fun s j ↦ by
        rcases j with _ | j
        · dsimp [unitCocone]; rw [F.map_id, Category.id_comp]
        · have hw := (s.w (WidePushoutShape.Hom.init j)).symm
          dsimp [unitCocone] at hw ⊢; simpa using hw)
      (fun s m hm ↦ by have h0 := hm none; dsimp [unitCocone] at h0; simpa using h0)
  have hwp : ∀ n : ℕ, HasWidePushout (𝟙_ C) (fun _ : Fin n ↦ 𝟙_ C) (fun _ ↦ 𝟙 (𝟙_ C)) :=
    fun n ↦ ⟨⟨⟨_, mkPushout (𝟭 C) n⟩⟩⟩
  have hpwp : ∀ (n : ℕ) (Z : C), PreservesColimit (WidePushoutShape.wideSpan (𝟙_ C)
      (fun _ : Fin n ↦ 𝟙_ C) (fun _ ↦ 𝟙 (𝟙_ C))) (tensorRight Z) := fun n Z ↦
    preservesColimit_of_preserves_colimit_cocone (mkPushout (𝟭 C) n) (mkPushout (tensorRight Z) n)
  let mkPair : ∀ (F : C ⥤ C) {X Y : C} {f g : X ⟶ Y} (h : f ≫ 𝟙 Y = g ≫ 𝟙 Y),
      IsColimit (F.mapCocone (Cofork.ofπ (𝟙 Y) h)) := fun F _ _ _ _ h ↦
    IsColimit.mk (fun s ↦ s.ι.app WalkingParallelPair.one)
      (fun s j ↦ by
        rcases j with _ | _
        · have hw := s.w WalkingParallelPairHom.left; dsimp at hw ⊢; simpa using hw
        · simp)
      (fun s m hm ↦ by simpa using hm WalkingParallelPair.one)
  { obj := 𝟙_ C
    zero := 𝟙 (𝟙_ C)
    counit := 𝟙 (𝟙_ C)
    mul := (λ_ (𝟙_ C)).hom
    hasWidePushout := hwp
    preservesWidePushout := hpwp
    preservesCoeq := fun Z ↦ preservesColimit_of_preserves_colimit_cocone
      (mkPair (𝟭 C) (by simp)) (mkPair (tensorRight Z) (by simp))
    coadd := pushoutPowerHead (𝟙 (𝟙_ C)) 2
    zero_counit := Category.id_comp _
    mul_comm := by
      simp only [braiding_tensorUnit_left, Category.assoc]
      rw [← unitors_inv_equal, Iso.hom_inv_id_assoc]
    mul_assoc := by monoidal_coherence
    mul_zero := by monoidal_coherence
    zero_coadd := Category.id_comp _
    coadd_coassoc := (pushoutAddLeft_head (𝟙 (𝟙_ C)) _ _).trans
      (pushoutAddRight_head (𝟙 (𝟙_ C)) _ _).symm
    coadd_cocomm := by
      have h0 : pushoutPowerHead (𝟙 (𝟙_ C)) 2 = pushoutPowerι (𝟙 (𝟙_ C)) 2 0 :=
        (WidePushout.arrow_ι (fun _ : Fin 2 ↦ 𝟙 (𝟙_ C)) 0).symm.trans (Category.id_comp _)
      have h1 : pushoutPowerHead (𝟙 (𝟙_ C)) 2 = pushoutPowerι (𝟙 (𝟙_ C)) 2 1 :=
        (WidePushout.arrow_ι (fun _ : Fin 2 ↦ 𝟙 (𝟙_ C)) 1).symm.trans (Category.id_comp _)
      conv_lhs => rw [h0, pushoutSwap_ι_zero, ← h1]
    coadd_counit := by rw [pushoutCopair_head, Category.id_comp, Category.id_comp]
    mul_coadd := by
      rw [tensorLeftCopair_head]
      simp only [whiskerLeft_id, Category.id_comp]
      rw [← Category.id_comp (pushoutPowerι (𝟙 (𝟙_ C)) 2 0),
        WidePushout.arrow_ι (fun _ : Fin 2 ↦ 𝟙 (𝟙_ C)) 0]
    isColimitCoeq := by
      let invHead := pushoutPowerDesc (𝟙 (𝟙_ C)) 2 (𝟙 (𝟙_ C)) (fun _ ↦ 𝟙 (𝟙_ C))
        (fun _ ↦ Category.id_comp _)
      have hhi : pushoutPowerHead (𝟙 (𝟙_ C)) 2 ≫ invHead = 𝟙 (𝟙_ C) :=
        WidePushout.head_desc _ _ _ _
      have hih : invHead ≫ pushoutPowerHead (𝟙 (𝟙_ C)) 2 = 𝟙 (pushoutPower (𝟙 (𝟙_ C)) 2) := by
        apply WidePushout.hom_ext (fun _ : Fin 2 ↦ 𝟙 (𝟙_ C))
        · intro j
          rw [WidePushout.ι_desc_assoc, Category.id_comp, Category.comp_id]
          exact (WidePushout.arrow_ι (fun _ : Fin 2 ↦ 𝟙 (𝟙_ C)) j).symm.trans
            (Category.id_comp _)
        · rw [WidePushout.head_desc_assoc, Category.id_comp, Category.comp_id]
      have he : ∀ h, (𝟙_ C ◁ pushoutPowerHead (𝟙 (𝟙_ C)) 2) ≫ tensorLeftCopair (𝟙 (𝟙_ C)) (𝟙_ C)
          ((𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ pushoutPowerι (𝟙 (𝟙_ C)) 2 0)
          ((λ_ (𝟙_ C)).hom ≫ pushoutPowerι (𝟙 (𝟙_ C)) 2 1) h =
          (λ_ (𝟙_ C)).hom ≫ pushoutPowerHead (𝟙 (𝟙_ C)) 2 := by
        intro h
        rw [tensorLeftCopair_head]
        simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
        rw [← Category.id_comp (pushoutPowerι (𝟙 (𝟙_ C)) 2 0),
          WidePushout.arrow_ι (fun _ : Fin 2 ↦ 𝟙 (𝟙_ C)) 0]
      exact IsColimit.mk (fun s ↦ invHead ≫ (λ_ (𝟙_ C)).inv ≫ s.ι.app WalkingParallelPair.one)
        (fun s j ↦ by
          rcases j with _ | _
          · have hw := s.w WalkingParallelPairHom.left
            dsimp at hw ⊢
            rw [he, Category.assoc, Category.assoc, ← Category.assoc (pushoutPowerHead _ 2),
              hhi, Category.id_comp ((λ_ (𝟙_ C)).inv ≫ Cofork.π s), Iso.hom_inv_id_assoc]
            exact hw
          · dsimp
            rw [he, Category.assoc, ← Category.assoc (pushoutPowerHead _ 2),
              hhi, Category.id_comp ((λ_ (𝟙_ C)).inv ≫ Cofork.π s), Iso.hom_inv_id_assoc])
        (fun s m hm ↦ by
          have h1 : (λ_ (𝟙_ C)).hom ≫ pushoutPowerHead (𝟙 (𝟙_ C)) 2 ≫ m =
              s.ι.app WalkingParallelPair.one := by
            have h0 := hm WalkingParallelPair.one
            dsimp at h0
            rw [he, Category.assoc] at h0
            exact h0
          calc
            m = 𝟙 (pushoutPower (𝟙 (𝟙_ C)) 2) ≫ m := (Category.id_comp m).symm
            _ = (invHead ≫ pushoutPowerHead (𝟙 (𝟙_ C)) 2) ≫ m := congrArg (· ≫ m) hih.symm
            _ = invHead ≫ (λ_ (𝟙_ C)).inv ≫
                  ((λ_ (𝟙_ C)).hom ≫ pushoutPowerHead (𝟙 (𝟙_ C)) 2 ≫ m) := by
                rw [Category.assoc, Iso.inv_hom_id_assoc]
            _ = invHead ≫ (λ_ (𝟙_ C)).inv ≫ s.ι.app WalkingParallelPair.one :=
                congrArg (invHead ≫ (λ_ (𝟙_ C)).inv ≫ ·) h1) }

@[simp] theorem InfinitesimalObject.unit_obj (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : (InfinitesimalObject.unit C).obj = 𝟙_ C := rfl

@[simp] theorem InfinitesimalObject.unit_zero (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : (InfinitesimalObject.unit C).zero = 𝟙 (𝟙_ C) := rfl

@[simp] theorem InfinitesimalObject.unit_counit_eq (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    (InfinitesimalObject.unit C).counit = 𝟙 (𝟙_ C) := rfl

@[simp] theorem InfinitesimalObject.unit_mul (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : (InfinitesimalObject.unit C).mul = (λ_ (𝟙_ C)).hom := rfl

/-- The zero morphism of the trivial infinitesimal object `InfinitesimalObject.unit C` is an
isomorphism. -/
theorem InfinitesimalObject.unit_isIso_zero (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : IsIso (InfinitesimalObject.unit C).zero := by
  rw [InfinitesimalObject.unit_zero]; exact IsIso.id (𝟙_ C)

end UnitWitness

end Witnesses

end CategoryTheory
