module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Lattice

import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization

/-!
# Extremal Model Category Structures and Separation Witnesses

This module defines the three canonical extremal closed model category structures on any finitely
bicomplete category `C`—the discrete `(⊤, ⊤, isomorphisms)`, left-indiscrete `(isomorphisms, ⊤, ⊤)`,
and right-indiscrete `(⊤, isomorphisms, ⊤)` homotopy structures—via dedicated type synonyms and
explicit `ModelCategory C` constructors, together with cofibrancy/fibrancy characterizations and
`[Nontrivial]` separation witnesses.

## Main declarations

- `HomotopicalAlgebra.DiscreteHomotopy`, `HomotopicalAlgebra.LeftIndiscreteHomotopy`,
  `HomotopicalAlgebra.RightIndiscreteHomotopy`.
- `HomotopicalAlgebra.ModelCategory.discrete`,
  `HomotopicalAlgebra.ModelCategory.leftIndiscrete`,
  `HomotopicalAlgebra.ModelCategory.rightIndiscrete`.
- `HomotopicalAlgebra.ModelCategory.extremal_pairwise_ne_of_not_isIso`,
  `HomotopicalAlgebra.ModelCategory.extremal_pairwise_ne_bool`,
  `HomotopicalAlgebra.ModelCategory.extremal_pairwise_ne_type`,
  `HomotopicalAlgebra.LeftIndiscreteHomotopy.nontrivial_isCofibrant_and_not`,
  `HomotopicalAlgebra.RightIndiscreteHomotopy.nontrivial_isFibrant_and_not`.
-/

@[expose] public section

universe w' w v u

open CategoryTheory Category Limits MorphismProperty
open PaperLib.CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

/-! ### Extremal Model Structures and Separation Witnesses -/

/-- Type synonym endowing a category `C` with the *discrete homotopy structure*
`(cofibrations, fibrations, weakEquivalences) = (⊤, ⊤, isomorphisms)`. -/
def DiscreteHomotopy (C : Type u) : Type u := C

namespace DiscreteHomotopy

/-- Views an object of `C` as an object of `DiscreteHomotopy C`. -/
def of {C : Type u} (X : C) : DiscreteHomotopy C := X

/-- Underlying object in `C` of an object of `DiscreteHomotopy C`. -/
def toBase {C : Type u} (X : DiscreteHomotopy C) : C := X

/-- Applying `toBase` after `of` recovers the original object of `C`. -/
@[simp, grind =] lemma toBase_of {C : Type u} (X : C) : toBase (of X) = X := rfl

/-- Applying `of` after `toBase` recovers the original object of `DiscreteHomotopy C`. -/
@[simp, grind =] lemma of_toBase {C : Type u} (X : DiscreteHomotopy C) : of (toBase X) = X := rfl

/-- `DiscreteHomotopy C` inherits `[Nontrivial]` from `C`. -/
instance instNontrivial {C : Type u} [Nontrivial C] : Nontrivial (DiscreteHomotopy C) :=
  inferInstanceAs (Nontrivial C)

variable {C : Type u} [Category.{v} C]

/-- `DiscreteHomotopy C` inherits its category structure from `C`. -/
instance instCategory : Category.{v} (DiscreteHomotopy C) := inferInstanceAs (Category.{v} C)

/-- Views a morphism of `C` as a morphism in `DiscreteHomotopy C`. -/
def homMk {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y := f

/-- Underlying morphism in `C` of a morphism in `DiscreteHomotopy C`. -/
def homToBase {X Y : DiscreteHomotopy C} (f : X ⟶ Y) : toBase X ⟶ toBase Y := f

/-- `DiscreteHomotopy C` inherits limits of shape `J` from `C`. -/
instance instHasLimitsOfShape {J : Type w} [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (DiscreteHomotopy C) := inferInstanceAs (HasLimitsOfShape J C)

/-- `DiscreteHomotopy C` inherits colimits of shape `J` from `C`. -/
instance instHasColimitsOfShape {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J (DiscreteHomotopy C) := inferInstanceAs (HasColimitsOfShape J C)

/-- `DiscreteHomotopy C` inherits finite limits from `C`. -/
instance instHasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (DiscreteHomotopy C) :=
  inferInstanceAs (HasFiniteLimits C)

/-- `DiscreteHomotopy C` inherits finite colimits from `C`. -/
instance instHasFiniteColimits [HasFiniteColimits C] : HasFiniteColimits (DiscreteHomotopy C) :=
  inferInstanceAs (HasFiniteColimits C)

/-- In `DiscreteHomotopy C`, every morphism is a cofibration (`⊤`). -/
instance instCategoryWithCofibrations : CategoryWithCofibrations (DiscreteHomotopy C) := ⟨⊤⟩

/-- In `DiscreteHomotopy C`, every morphism is a fibration (`⊤`). -/
instance instCategoryWithFibrations : CategoryWithFibrations (DiscreteHomotopy C) := ⟨⊤⟩

/-- In `DiscreteHomotopy C`, weak equivalences are the isomorphisms. -/
instance instCategoryWithWeakEquivalences : CategoryWithWeakEquivalences (DiscreteHomotopy C) :=
  ⟨isomorphisms (DiscreteHomotopy C)⟩

/-- Definitional equality identifying `cofibrations (DiscreteHomotopy C)` with `⊤`. -/
lemma cofibrations_def : cofibrations (DiscreteHomotopy C) = ⊤ := rfl

/-- Definitional equality identifying `fibrations (DiscreteHomotopy C)` with `⊤`. -/
lemma fibrations_def : fibrations (DiscreteHomotopy C) = ⊤ := rfl

/-- Definitional equality identifying `weakEquivalences (DiscreteHomotopy C)` with
`isomorphisms (DiscreteHomotopy C)`. -/
lemma weakEquivalences_def :
    weakEquivalences (DiscreteHomotopy C) = isomorphisms (DiscreteHomotopy C) := rfl

/-- Every morphism in `DiscreteHomotopy C` is a cofibration. -/
@[simp, grind =] lemma cofibration_iff' {X Y : DiscreteHomotopy C} (f : X ⟶ Y) :
    Cofibration f ↔ True := by rw [cofibration_iff, cofibrations_def]; rfl

/-- Every morphism in `DiscreteHomotopy C` is a fibration. -/
@[simp, grind =] lemma fibration_iff' {X Y : DiscreteHomotopy C} (f : X ⟶ Y) :
    Fibration f ↔ True := by rw [fibration_iff, fibrations_def]; rfl

/-- A morphism in `DiscreteHomotopy C` is a weak equivalence iff it is an isomorphism. -/
@[simp, grind =] lemma weakEquivalence_iff' {X Y : DiscreteHomotopy C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso f := by
  rw [weakEquivalence_iff, weakEquivalences_def, isomorphisms.iff]

/-- Every morphism in `DiscreteHomotopy C` is a cofibration. -/
instance instCofibration {X Y : DiscreteHomotopy C} (f : X ⟶ Y) : Cofibration f :=
  (cofibration_iff' f).mpr trivial

/-- Every morphism in `DiscreteHomotopy C` is a fibration. -/
instance instFibration {X Y : DiscreteHomotopy C} (f : X ⟶ Y) : Fibration f :=
  (fibration_iff' f).mpr trivial

/-- Every object in `DiscreteHomotopy C` is cofibrant. -/
@[simp (high), grind =]
theorem isCofibrant_iff' [HasInitial C] (X : DiscreteHomotopy C) : IsCofibrant X ↔ True := by
  rw [isCofibrant_iff, cofibration_iff']

/-- Every object in `DiscreteHomotopy C` is fibrant. -/
@[simp (high), grind =]
theorem isFibrant_iff' [HasTerminal C] (X : DiscreteHomotopy C) : IsFibrant X ↔ True := by
  rw [isFibrant_iff, fibration_iff']

/-- The discrete homotopy model category structure on any finitely bicomplete category `C`. -/
instance instModelCategory [HasFiniteLimits C] [HasFiniteColimits C] :
    ModelCategory (DiscreteHomotopy C) :=
  have : IsWeakFactorizationSystem
      (trivialCofibrations (DiscreteHomotopy C)) (fibrations (DiscreteHomotopy C)) := by
    change IsWeakFactorizationSystem
      ((⊤ : MorphismProperty (DiscreteHomotopy C)) ⊓ isomorphisms (DiscreteHomotopy C))
      (⊤ : MorphismProperty (DiscreteHomotopy C))
    rw [top_inf_eq]; exact isWeakFactorizationSystem_isomorphisms_top (DiscreteHomotopy C)
  have : IsWeakFactorizationSystem
      (cofibrations (DiscreteHomotopy C)) (trivialFibrations (DiscreteHomotopy C)) := by
    change IsWeakFactorizationSystem
      (⊤ : MorphismProperty (DiscreteHomotopy C))
      ((⊤ : MorphismProperty (DiscreteHomotopy C)) ⊓ isomorphisms (DiscreteHomotopy C))
    rw [top_inf_eq]; exact isWeakFactorizationSystem_top_isomorphisms (DiscreteHomotopy C)
  have : (weakEquivalences (DiscreteHomotopy C)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (isomorphisms (DiscreteHomotopy C)).HasTwoOutOfThreeProperty
  ModelCategory.mk' (DiscreteHomotopy C)

end DiscreteHomotopy

/-- Type synonym endowing a category `C` with the *left-indiscrete homotopy structure*
`(cofibrations, fibrations, weakEquivalences) = (isomorphisms, ⊤, ⊤)`. -/
def LeftIndiscreteHomotopy (C : Type u) : Type u := C

namespace LeftIndiscreteHomotopy

/-- Views an object of `C` as an object of `LeftIndiscreteHomotopy C`. -/
def of {C : Type u} (X : C) : LeftIndiscreteHomotopy C := X

/-- Underlying object in `C` of an object of `LeftIndiscreteHomotopy C`. -/
def toBase {C : Type u} (X : LeftIndiscreteHomotopy C) : C := X

/-- Applying `toBase` after `of` recovers the original object of `C`. -/
@[simp, grind =] lemma toBase_of {C : Type u} (X : C) : toBase (of X) = X := rfl

/-- Applying `of` after `toBase` recovers the original object of `LeftIndiscreteHomotopy C`. -/
@[simp, grind =]
lemma of_toBase {C : Type u} (X : LeftIndiscreteHomotopy C) : of (toBase X) = X := rfl

/-- `LeftIndiscreteHomotopy C` inherits `[Nontrivial]` from `C`. -/
instance instNontrivial {C : Type u} [Nontrivial C] : Nontrivial (LeftIndiscreteHomotopy C) :=
  inferInstanceAs (Nontrivial C)

variable {C : Type u} [Category.{v} C]

/-- `LeftIndiscreteHomotopy C` inherits its category structure from `C`. -/
instance instCategory : Category.{v} (LeftIndiscreteHomotopy C) :=
  inferInstanceAs (Category.{v} C)

/-- Views a morphism of `C` as a morphism in `LeftIndiscreteHomotopy C`. -/
def homMk {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y := f

/-- Underlying morphism in `C` of a morphism in `LeftIndiscreteHomotopy C`. -/
def homToBase {X Y : LeftIndiscreteHomotopy C} (f : X ⟶ Y) : toBase X ⟶ toBase Y := f

/-- `LeftIndiscreteHomotopy C` inherits limits of shape `J` from `C`. -/
instance instHasLimitsOfShape {J : Type w} [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (LeftIndiscreteHomotopy C) := inferInstanceAs (HasLimitsOfShape J C)

/-- `LeftIndiscreteHomotopy C` inherits colimits of shape `J` from `C`. -/
instance instHasColimitsOfShape {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J (LeftIndiscreteHomotopy C) := inferInstanceAs (HasColimitsOfShape J C)

/-- `LeftIndiscreteHomotopy C` inherits finite limits from `C`. -/
instance instHasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (LeftIndiscreteHomotopy C) :=
  inferInstanceAs (HasFiniteLimits C)

/-- `LeftIndiscreteHomotopy C` inherits finite colimits from `C`. -/
instance instHasFiniteColimits [HasFiniteColimits C] :
    HasFiniteColimits (LeftIndiscreteHomotopy C) := inferInstanceAs (HasFiniteColimits C)

/-- In `LeftIndiscreteHomotopy C`, cofibrations are the isomorphisms. -/
instance instCategoryWithCofibrations : CategoryWithCofibrations (LeftIndiscreteHomotopy C) :=
  ⟨isomorphisms (LeftIndiscreteHomotopy C)⟩

/-- In `LeftIndiscreteHomotopy C`, every morphism is a fibration (`⊤`). -/
instance instCategoryWithFibrations : CategoryWithFibrations (LeftIndiscreteHomotopy C) := ⟨⊤⟩

/-- In `LeftIndiscreteHomotopy C`, every morphism is a weak equivalence (`⊤`). -/
instance instCategoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (LeftIndiscreteHomotopy C) := ⟨⊤⟩

/-- Definitional equality identifying `cofibrations (LeftIndiscreteHomotopy C)` with
`isomorphisms (LeftIndiscreteHomotopy C)`. -/
lemma cofibrations_def :
    cofibrations (LeftIndiscreteHomotopy C) = isomorphisms (LeftIndiscreteHomotopy C) := rfl

/-- Definitional equality identifying `fibrations (LeftIndiscreteHomotopy C)` with `⊤`. -/
lemma fibrations_def : fibrations (LeftIndiscreteHomotopy C) = ⊤ := rfl

/-- Definitional equality identifying `weakEquivalences (LeftIndiscreteHomotopy C)` with `⊤`. -/
lemma weakEquivalences_def : weakEquivalences (LeftIndiscreteHomotopy C) = ⊤ := rfl

/-- A morphism in `LeftIndiscreteHomotopy C` is a cofibration iff it is an isomorphism. -/
@[simp, grind =] lemma cofibration_iff' {X Y : LeftIndiscreteHomotopy C} (f : X ⟶ Y) :
    Cofibration f ↔ IsIso f := by rw [cofibration_iff, cofibrations_def, isomorphisms.iff]

/-- Every morphism in `LeftIndiscreteHomotopy C` is a fibration. -/
@[simp, grind =] lemma fibration_iff' {X Y : LeftIndiscreteHomotopy C} (f : X ⟶ Y) :
    Fibration f ↔ True := by rw [fibration_iff, fibrations_def]; rfl

/-- Every morphism in `LeftIndiscreteHomotopy C` is a weak equivalence. -/
@[simp, grind =] lemma weakEquivalence_iff' {X Y : LeftIndiscreteHomotopy C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ True := by rw [weakEquivalence_iff, weakEquivalences_def]; rfl

/-- Every morphism in `LeftIndiscreteHomotopy C` is a fibration. -/
instance instFibration {X Y : LeftIndiscreteHomotopy C} (f : X ⟶ Y) : Fibration f :=
  (fibration_iff' f).mpr trivial

/-- Every morphism in `LeftIndiscreteHomotopy C` is a weak equivalence. -/
instance instWeakEquivalence {X Y : LeftIndiscreteHomotopy C} (f : X ⟶ Y) : WeakEquivalence f :=
  (weakEquivalence_iff' f).mpr trivial

/-- In `LeftIndiscreteHomotopy C`, `X` is cofibrant iff `initial.to X` is an isomorphism. -/
@[simp (high), grind =]
theorem isCofibrant_iff_isIso [HasInitial C] (X : LeftIndiscreteHomotopy C) :
    IsCofibrant X ↔ IsIso (initial.to X) := by
  rw [isCofibrant_iff, cofibration_iff']

/-- In `LeftIndiscreteHomotopy C`, `X` is cofibrant iff `X` is initial. -/
theorem isCofibrant_iff_nonempty_isInitial [HasInitial C] (X : LeftIndiscreteHomotopy C) :
    IsCofibrant X ↔ Nonempty (IsInitial X) := by
  rw [isCofibrant_iff_isIso]
  exact ⟨fun _ ↦ ⟨IsInitial.ofIso initialIsInitial (asIso (initial.to X))⟩,
    fun ⟨hX⟩ ↦ by
      have : initial.to X = (IsInitial.uniqueUpToIso initialIsInitial hX).hom :=
        initial.hom_ext _ _
      rw [this]; infer_instance⟩

/-- Every object in `LeftIndiscreteHomotopy C` is fibrant. -/
@[simp (high), grind =]
theorem isFibrant_iff' [HasTerminal C] (X : LeftIndiscreteHomotopy C) : IsFibrant X ↔ True := by
  rw [isFibrant_iff, fibration_iff']

/-- The left-indiscrete homotopy model category structure on any finitely bicomplete category
`C`. -/
instance instModelCategory [HasFiniteLimits C] [HasFiniteColimits C] :
    ModelCategory (LeftIndiscreteHomotopy C) :=
  have : IsWeakFactorizationSystem
      (trivialCofibrations (LeftIndiscreteHomotopy C))
      (fibrations (LeftIndiscreteHomotopy C)) := by
    change IsWeakFactorizationSystem
      (isomorphisms (LeftIndiscreteHomotopy C) ⊓ (⊤ : MorphismProperty (LeftIndiscreteHomotopy C)))
      (⊤ : MorphismProperty (LeftIndiscreteHomotopy C))
    rw [inf_top_eq]; exact isWeakFactorizationSystem_isomorphisms_top (LeftIndiscreteHomotopy C)
  have : IsWeakFactorizationSystem
      (cofibrations (LeftIndiscreteHomotopy C))
      (trivialFibrations (LeftIndiscreteHomotopy C)) := by
    change IsWeakFactorizationSystem
      (isomorphisms (LeftIndiscreteHomotopy C))
      ((⊤ : MorphismProperty (LeftIndiscreteHomotopy C)) ⊓
        (⊤ : MorphismProperty (LeftIndiscreteHomotopy C)))
    rw [inf_idem]; exact isWeakFactorizationSystem_isomorphisms_top (LeftIndiscreteHomotopy C)
  have : (weakEquivalences (LeftIndiscreteHomotopy C)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty (LeftIndiscreteHomotopy C)).HasTwoOutOfThreeProperty
  ModelCategory.mk' (LeftIndiscreteHomotopy C)

end LeftIndiscreteHomotopy

/-- Type synonym endowing a category `C` with the *right-indiscrete homotopy structure*
`(cofibrations, fibrations, weakEquivalences) = (⊤, isomorphisms, ⊤)`. -/
def RightIndiscreteHomotopy (C : Type u) : Type u := C

namespace RightIndiscreteHomotopy

/-- Views an object of `C` as an object of `RightIndiscreteHomotopy C`. -/
def of {C : Type u} (X : C) : RightIndiscreteHomotopy C := X

/-- Underlying object in `C` of an object of `RightIndiscreteHomotopy C`. -/
def toBase {C : Type u} (X : RightIndiscreteHomotopy C) : C := X

/-- Applying `toBase` after `of` recovers the original object of `C`. -/
@[simp, grind =] lemma toBase_of {C : Type u} (X : C) : toBase (of X) = X := rfl

/-- Applying `of` after `toBase` recovers the original object of `RightIndiscreteHomotopy C`. -/
@[simp, grind =]
lemma of_toBase {C : Type u} (X : RightIndiscreteHomotopy C) : of (toBase X) = X := rfl

/-- `RightIndiscreteHomotopy C` inherits `[Nontrivial]` from `C`. -/
instance instNontrivial {C : Type u} [Nontrivial C] : Nontrivial (RightIndiscreteHomotopy C) :=
  inferInstanceAs (Nontrivial C)

variable {C : Type u} [Category.{v} C]

/-- `RightIndiscreteHomotopy C` inherits its category structure from `C`. -/
instance instCategory : Category.{v} (RightIndiscreteHomotopy C) :=
  inferInstanceAs (Category.{v} C)

/-- Views a morphism of `C` as a morphism in `RightIndiscreteHomotopy C`. -/
def homMk {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y := f

/-- Underlying morphism in `C` of a morphism in `RightIndiscreteHomotopy C`. -/
def homToBase {X Y : RightIndiscreteHomotopy C} (f : X ⟶ Y) : toBase X ⟶ toBase Y := f

/-- `RightIndiscreteHomotopy C` inherits limits of shape `J` from `C`. -/
instance instHasLimitsOfShape {J : Type w} [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (RightIndiscreteHomotopy C) := inferInstanceAs (HasLimitsOfShape J C)

/-- `RightIndiscreteHomotopy C` inherits colimits of shape `J` from `C`. -/
instance instHasColimitsOfShape {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J (RightIndiscreteHomotopy C) := inferInstanceAs (HasColimitsOfShape J C)

/-- `RightIndiscreteHomotopy C` inherits finite limits from `C`. -/
instance instHasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (RightIndiscreteHomotopy C) :=
  inferInstanceAs (HasFiniteLimits C)

/-- `RightIndiscreteHomotopy C` inherits finite colimits from `C`. -/
instance instHasFiniteColimits [HasFiniteColimits C] :
    HasFiniteColimits (RightIndiscreteHomotopy C) := inferInstanceAs (HasFiniteColimits C)

/-- In `RightIndiscreteHomotopy C`, every morphism is a cofibration (`⊤`). -/
instance instCategoryWithCofibrations : CategoryWithCofibrations (RightIndiscreteHomotopy C) := ⟨⊤⟩

/-- In `RightIndiscreteHomotopy C`, fibrations are the isomorphisms. -/
instance instCategoryWithFibrations : CategoryWithFibrations (RightIndiscreteHomotopy C) :=
  ⟨isomorphisms (RightIndiscreteHomotopy C)⟩

/-- In `RightIndiscreteHomotopy C`, every morphism is a weak equivalence (`⊤`). -/
instance instCategoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (RightIndiscreteHomotopy C) := ⟨⊤⟩

/-- Definitional equality identifying `cofibrations (RightIndiscreteHomotopy C)` with `⊤`. -/
lemma cofibrations_def : cofibrations (RightIndiscreteHomotopy C) = ⊤ := rfl

/-- Definitional equality identifying `fibrations (RightIndiscreteHomotopy C)` with
`isomorphisms (RightIndiscreteHomotopy C)`. -/
lemma fibrations_def :
    fibrations (RightIndiscreteHomotopy C) = isomorphisms (RightIndiscreteHomotopy C) := rfl

/-- Definitional equality identifying `weakEquivalences (RightIndiscreteHomotopy C)` with `⊤`. -/
lemma weakEquivalences_def : weakEquivalences (RightIndiscreteHomotopy C) = ⊤ := rfl

/-- Every morphism in `RightIndiscreteHomotopy C` is a cofibration. -/
@[simp, grind =] lemma cofibration_iff' {X Y : RightIndiscreteHomotopy C} (f : X ⟶ Y) :
    Cofibration f ↔ True := by rw [cofibration_iff, cofibrations_def]; rfl

/-- A morphism in `RightIndiscreteHomotopy C` is a fibration iff it is an isomorphism. -/
@[simp, grind =] lemma fibration_iff' {X Y : RightIndiscreteHomotopy C} (f : X ⟶ Y) :
    Fibration f ↔ IsIso f := by rw [fibration_iff, fibrations_def, isomorphisms.iff]

/-- Every morphism in `RightIndiscreteHomotopy C` is a weak equivalence. -/
@[simp, grind =] lemma weakEquivalence_iff' {X Y : RightIndiscreteHomotopy C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ True := by rw [weakEquivalence_iff, weakEquivalences_def]; rfl

/-- Every morphism in `RightIndiscreteHomotopy C` is a cofibration. -/
instance instCofibration {X Y : RightIndiscreteHomotopy C} (f : X ⟶ Y) : Cofibration f :=
  (cofibration_iff' f).mpr trivial

/-- Every morphism in `RightIndiscreteHomotopy C` is a weak equivalence. -/
instance instWeakEquivalence {X Y : RightIndiscreteHomotopy C} (f : X ⟶ Y) : WeakEquivalence f :=
  (weakEquivalence_iff' f).mpr trivial

/-- Every object in `RightIndiscreteHomotopy C` is cofibrant. -/
@[simp (high), grind =]
theorem isCofibrant_iff' [HasInitial C] (X : RightIndiscreteHomotopy C) :
    IsCofibrant X ↔ True := by
  rw [isCofibrant_iff, cofibration_iff']

/-- In `RightIndiscreteHomotopy C`, `X` is fibrant iff `terminal.from X` is an isomorphism. -/
@[simp (high), grind =]
theorem isFibrant_iff_isIso [HasTerminal C] (X : RightIndiscreteHomotopy C) :
    IsFibrant X ↔ IsIso (terminal.from X) := by
  rw [isFibrant_iff, fibration_iff']

/-- In `RightIndiscreteHomotopy C`, `X` is fibrant iff `X` is terminal. -/
theorem isFibrant_iff_nonempty_isTerminal [HasTerminal C] (X : RightIndiscreteHomotopy C) :
    IsFibrant X ↔ Nonempty (IsTerminal X) := by
  rw [isFibrant_iff_isIso]
  exact ⟨fun _ ↦ ⟨IsTerminal.ofIso terminalIsTerminal (asIso (terminal.from X)).symm⟩,
    fun ⟨hX⟩ ↦ by
      have : terminal.from X = (IsTerminal.uniqueUpToIso hX terminalIsTerminal).hom :=
        terminal.hom_ext _ _
      rw [this]; infer_instance⟩

/-- The right-indiscrete homotopy model category structure on any finitely bicomplete category
`C`. -/
instance instModelCategory [HasFiniteLimits C] [HasFiniteColimits C] :
    ModelCategory (RightIndiscreteHomotopy C) :=
  have : IsWeakFactorizationSystem
      (trivialCofibrations (RightIndiscreteHomotopy C))
      (fibrations (RightIndiscreteHomotopy C)) := by
    change IsWeakFactorizationSystem
      ((⊤ : MorphismProperty (RightIndiscreteHomotopy C)) ⊓
        (⊤ : MorphismProperty (RightIndiscreteHomotopy C)))
      (isomorphisms (RightIndiscreteHomotopy C))
    rw [inf_idem]; exact isWeakFactorizationSystem_top_isomorphisms (RightIndiscreteHomotopy C)
  have : IsWeakFactorizationSystem
      (cofibrations (RightIndiscreteHomotopy C))
      (trivialFibrations (RightIndiscreteHomotopy C)) := by
    change IsWeakFactorizationSystem
      (⊤ : MorphismProperty (RightIndiscreteHomotopy C))
      (isomorphisms (RightIndiscreteHomotopy C) ⊓
        (⊤ : MorphismProperty (RightIndiscreteHomotopy C)))
    rw [inf_top_eq]; exact isWeakFactorizationSystem_top_isomorphisms (RightIndiscreteHomotopy C)
  have : (weakEquivalences (RightIndiscreteHomotopy C)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty (RightIndiscreteHomotopy C)).HasTwoOutOfThreeProperty
  ModelCategory.mk' (RightIndiscreteHomotopy C)

end RightIndiscreteHomotopy

namespace ModelCategory

/-- The discrete homotopy `ModelCategory C` structure `(⊤, ⊤, isomorphisms C)` on `C`. -/
@[instance_reducible]
def discrete (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C] :
    ModelCategory C := DiscreteHomotopy.instModelCategory (C := C)

/-- The left-indiscrete homotopy `ModelCategory C` structure `(isomorphisms C, ⊤, ⊤)` on `C`. -/
@[instance_reducible]
def leftIndiscrete (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C] :
    ModelCategory C := LeftIndiscreteHomotopy.instModelCategory (C := C)

/-- The right-indiscrete homotopy `ModelCategory C` structure `(⊤, isomorphisms C, ⊤)` on `C`. -/
@[instance_reducible]
def rightIndiscrete (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C] :
    ModelCategory C := RightIndiscreteHomotopy.instModelCategory (C := C)

section ExtremalSimp

variable (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]

/-- Definitional unfolding of `ModelCategory.discrete C`. -/
lemma discrete_def : discrete C = DiscreteHomotopy.instModelCategory (C := C) := rfl

/-- Definitional unfolding of `ModelCategory.leftIndiscrete C`. -/
lemma leftIndiscrete_def :
    leftIndiscrete C = LeftIndiscreteHomotopy.instModelCategory (C := C) := rfl

/-- Definitional unfolding of `ModelCategory.rightIndiscrete C`. -/
lemma rightIndiscrete_def :
    rightIndiscrete C = RightIndiscreteHomotopy.instModelCategory (C := C) := rfl

/-- Cofibrations of the discrete model structure `discrete C` equal `⊤`. -/
@[simp, grind =]
lemma discrete_cofibrations : @cofibrations C _ (discrete C).categoryWithCofibrations = ⊤ := rfl

/-- Fibrations of the discrete model structure `discrete C` equal `⊤`. -/
@[simp, grind =]
lemma discrete_fibrations : @fibrations C _ (discrete C).categoryWithFibrations = ⊤ := rfl

/-- Weak equivalences of the discrete model structure `discrete C` equal `isomorphisms C`. -/
@[simp, grind =]
lemma discrete_weakEquivalences :
    @weakEquivalences C _ (discrete C).categoryWithWeakEquivalences = isomorphisms C := rfl

/-- Cofibrations of the left-indiscrete model structure `leftIndiscrete C` equal
`isomorphisms C`. -/
@[simp, grind =]
lemma leftIndiscrete_cofibrations :
    @cofibrations C _ (leftIndiscrete C).categoryWithCofibrations = isomorphisms C := rfl

/-- Fibrations of the left-indiscrete model structure `leftIndiscrete C` equal `⊤`. -/
@[simp, grind =]
lemma leftIndiscrete_fibrations :
    @fibrations C _ (leftIndiscrete C).categoryWithFibrations = ⊤ := rfl

/-- Weak equivalences of the left-indiscrete model structure `leftIndiscrete C` equal `⊤`. -/
@[simp, grind =]
lemma leftIndiscrete_weakEquivalences :
    @weakEquivalences C _ (leftIndiscrete C).categoryWithWeakEquivalences = ⊤ := rfl

/-- Cofibrations of the right-indiscrete model structure `rightIndiscrete C` equal `⊤`. -/
@[simp, grind =]
lemma rightIndiscrete_cofibrations :
    @cofibrations C _ (rightIndiscrete C).categoryWithCofibrations = ⊤ := rfl

/-- Fibrations of the right-indiscrete model structure `rightIndiscrete C` equal
`isomorphisms C`. -/
@[simp, grind =]
lemma rightIndiscrete_fibrations :
    @fibrations C _ (rightIndiscrete C).categoryWithFibrations = isomorphisms C := rfl

/-- Weak equivalences of the right-indiscrete model structure `rightIndiscrete C` equal `⊤`. -/
@[simp, grind =]
lemma rightIndiscrete_weakEquivalences :
    @weakEquivalences C _ (rightIndiscrete C).categoryWithWeakEquivalences = ⊤ := rfl

end ExtremalSimp

/-- Whenever `C` possesses a morphism `f` that is not an isomorphism, the discrete, left-indiscrete,
and right-indiscrete model structures on `C` have pairwise distinct morphism classes and are
therefore pairwise distinct `ModelCategory C` structures. -/
theorem extremal_pairwise_ne_of_not_isIso {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C] {X Y : C} {f : X ⟶ Y} (hf : ¬ IsIso f) :
    discrete C ≠ leftIndiscrete C ∧
      discrete C ≠ rightIndiscrete C ∧
      leftIndiscrete C ≠ rightIndiscrete C := by
  have hiso_ne_top : isomorphisms C ≠ (⊤ : MorphismProperty C) := fun h ↦
    hf (by change isomorphisms C f; rw [h]; trivial)
  refine ⟨fun h ↦ hiso_ne_top ?_, fun h ↦ hiso_ne_top ?_, fun h ↦ hiso_ne_top ?_⟩
  · exact
      (congrArg (fun M : ModelCategory C ↦ @cofibrations C _ M.categoryWithCofibrations) h).symm
  · exact
      congrArg (fun M : ModelCategory C ↦ @weakEquivalences C _ M.categoryWithWeakEquivalences) h
  · exact congrArg (fun M : ModelCategory C ↦ @cofibrations C _ M.categoryWithCofibrations) h

/-- On the nontrivial poset category `Bool` (`{false < true}`), the three extremal model category
structures are pairwise distinct. -/
theorem extremal_pairwise_ne_bool :
    discrete Bool ≠ leftIndiscrete Bool ∧
      discrete Bool ≠ rightIndiscrete Bool ∧
      leftIndiscrete Bool ≠ rightIndiscrete Bool :=
  extremal_pairwise_ne_of_not_isIso (f := homOfLE (Bool.false_le true)) fun _ ↦
    Bool.false_ne_true (leOfHom (inv (homOfLE (Bool.false_le true))) rfl)

/-- On the category of sets `Type u`, the three extremal model category structures are pairwise
distinct. -/
theorem extremal_pairwise_ne_type :
    discrete (Type u) ≠ leftIndiscrete (Type u) ∧
      discrete (Type u) ≠ rightIndiscrete (Type u) ∧
      leftIndiscrete (Type u) ≠ rightIndiscrete (Type u) := by
  let f : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  refine extremal_pairwise_ne_of_not_isIso (f := f) fun h ↦ ?_
  have heq : (ULift.up false : ULift.{u} Bool) = ULift.up true :=
    ((isIso_iff_bijective f).mp h).1 rfl
  cases ULift.up.inj heq

end ModelCategory

/-- Positive and negative `[Nontrivial]` witnesses for `IsCofibrant` in `LeftIndiscreteHomotopy` on
`Bool`: `false` is cofibrant whereas `true` is not cofibrant. -/
theorem LeftIndiscreteHomotopy.nontrivial_isCofibrant_and_not :
    Nontrivial (LeftIndiscreteHomotopy Bool) ∧
      IsCofibrant (LeftIndiscreteHomotopy.of false) ∧
      ¬ IsCofibrant (LeftIndiscreteHomotopy.of true) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [LeftIndiscreteHomotopy.isCofibrant_iff_nonempty_isInitial]
    exact ⟨IsInitial.ofUniqueHom
      (fun b ↦ LeftIndiscreteHomotopy.homMk
        (homOfLE (Bool.false_le (LeftIndiscreteHomotopy.toBase b))))
      (fun b m ↦ @Subsingleton.elim (false ⟶ LeftIndiscreteHomotopy.toBase b) inferInstance m _)⟩
  · rw [LeftIndiscreteHomotopy.isCofibrant_iff_nonempty_isInitial]
    rintro ⟨hInit⟩
    let g : true ⟶ false :=
      LeftIndiscreteHomotopy.homToBase (hInit.to (LeftIndiscreteHomotopy.of false))
    exact Bool.false_ne_true (leOfHom g rfl)

/-- Positive and negative `[Nontrivial]` witnesses for `IsFibrant` in `RightIndiscreteHomotopy` on
`Bool`: `true` is fibrant whereas `false` is not fibrant. -/
theorem RightIndiscreteHomotopy.nontrivial_isFibrant_and_not :
    Nontrivial (RightIndiscreteHomotopy Bool) ∧
      IsFibrant (RightIndiscreteHomotopy.of true) ∧
      ¬ IsFibrant (RightIndiscreteHomotopy.of false) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [RightIndiscreteHomotopy.isFibrant_iff_nonempty_isTerminal]
    refine ⟨IsTerminal.ofUniqueHom (fun b ↦ ?_)
      (fun b m ↦ @Subsingleton.elim (RightIndiscreteHomotopy.toBase b ⟶ true) inferInstance m _)⟩
    exact RightIndiscreteHomotopy.homMk (X := RightIndiscreteHomotopy.toBase b) (Y := true)
      (homOfLE (Bool.le_true (RightIndiscreteHomotopy.toBase b)))
  · rw [RightIndiscreteHomotopy.isFibrant_iff_nonempty_isTerminal]
    rintro ⟨hTerm⟩
    let g : true ⟶ false :=
      RightIndiscreteHomotopy.homToBase (hTerm.from (RightIndiscreteHomotopy.of true))
    exact Bool.false_ne_true (leOfHom g rfl)

end HomotopicalAlgebra
