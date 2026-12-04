/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Rigidity
public import PaperLib.CategoryTheory.Monoidal.ModuleCategory
public import PaperLib.CategoryTheory.Monoidal.Transparent
public import TauCeti.CategoryTheory.Monoidal.Mod.Tensor

import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Braided `ℂ`-Linear Abelian Monoidal Structure on `Mod C A`

Equips the category `Mod C A` of internal modules over a transparent commutative monoid `A` in a
rigid abelian `ℂ`-linear braided monoidal category `C` with its inherited `Preadditive`,
`Linear ℂ`, `Abelian`, `BraidedCategory`, `MonoidalPreadditive`, and `MonoidalLinear ℂ`
structures, delegating to the canonical instances in
`PaperLib.CategoryTheory.Monoidal.ModuleCategory` and
`PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Rigidity`.

## Main declarations

* `PaperLib.CategoryTheory.modPreadditive`, `PaperLib.CategoryTheory.modLinear`,
  `PaperLib.CategoryTheory.modFiniteDimensional`, `PaperLib.CategoryTheory.modAbelian`,
  `PaperLib.CategoryTheory.modBraidedCategory`,
  `PaperLib.CategoryTheory.modMonoidalPreadditive`, `PaperLib.CategoryTheory.modMonoidalLinear`.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
* [A. Kirillov Jr., V. Ostrik, *On a $q$-analogue of the McKay correspondence and the ADE
  classification of $\mathfrak{sl}_2$ conformal field theories*, Adv. Math. 171 (2002),
  183–227][KO02] (DOI `10.1006/aima.2002.2072`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.MonObj TauCeti
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

universe v u

namespace PaperLib.CategoryTheory

/-! ### 1. Braided `ℂ`-Linear Abelian Monoidal Structure on `Mod C A` -/

section ModCategoryStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  {A : C} [MonObj A]

/-- Preadditive structure on `Mod C A` inherited from `C`. -/
@[expose, instance_reducible]
def modPreadditive : Preadditive (Mod C A) :=
  PaperLib.CategoryTheory.Mod.instPreadditive

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- `tensorLeft X` preserves small colimits in a rigid monoidal category. -/
lemma preservesColimits_tensorLeft (X : C) :
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X) := by
  infer_instance

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- `tensorRight X` preserves small colimits in a rigid monoidal category. -/
lemma preservesColimits_tensorRight (X : C) :
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) := by
  infer_instance

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- `Mod C A` is an abelian category (with limits and colimits created by `Mod.forget A`). -/
@[expose, instance_reducible]
def modAbelian : Abelian (Mod C A) :=
  let _ : PreservesColimitsOfSize.{0, 0} (MonoidalLeftAction.actionLeft C A) :=
    preservesColimits_tensorLeft A
  PaperLib.CategoryTheory.Mod.instAbelian

omit [BraidedCategory C] in
/-- `ℂ`-linear structure on `Mod C A` inherited from `C`. -/
@[expose, instance_reducible]
def modLinear :
    let _ := modAbelian (C := C) (A := A)
    Linear ℂ (Mod C A) :=
  let _ := modAbelian (C := C) (A := A)
  PaperLib.CategoryTheory.Mod.instLinear

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- `Mod.forget A` is additive. -/
lemma modForget_additive :
    let _ := modAbelian (C := C) (A := A)
    (Mod.forget (D := C) A).Additive :=
  let _ := modAbelian (C := C) (A := A)
  PaperLib.CategoryTheory.Mod.instAdditiveForget

omit [BraidedCategory C] in
/-- `Mod.forget A` is `ℂ`-linear. -/
lemma modForget_linear :
    let _ := modAbelian (C := C) (A := A)
    let _ := modLinear (C := C) (A := A)
    let _ := modForget_additive (C := C) (A := A)
    Functor.Linear ℂ (Mod.forget (D := C) A) :=
  let _ := modAbelian (C := C) (A := A)
  let _ := modLinear (C := C) (A := A)
  PaperLib.CategoryTheory.Mod.instLinearForget

omit [BraidedCategory C] in
/-- Hom spaces in `Mod C A` are finite-dimensional over `ℂ` when those of `C` are. -/
lemma modFiniteDimensional [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] (M N : Mod C A) :
    let _ := modAbelian (C := C) (A := A)
    let _ := modLinear (C := C) (A := A)
    FiniteDimensional ℂ (M ⟶ N) :=
  let _ := modAbelian (C := C) (A := A)
  let _ := modLinear (C := C) (A := A)
  PaperLib.CategoryTheory.Mod.instFiniteDimensionalHom M N

section BraidedMod

variable [IsCommMonObj A]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Braided monoidal structure on `Mod C A` when `A` is a transparent commutative monoid. -/
@[expose, instance_reducible]
def modBraidedCategory
    (hA : ∀ Y : C, (β_ A Y).hom ≫ (β_ Y A).hom = 𝟙 (A ⊗ Y)) :
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    BraidedCategory (Mod C A) :=
  let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C)
  let _ : IsTransparent A := ⟨hA⟩
  PaperLib.CategoryTheory.Mod.instBraidedCategory

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- `Mod C A` is monoidal preadditive. -/
theorem modMonoidalPreadditive :
    let _ := modAbelian (C := C) (A := A)
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    MonoidalPreadditive (Mod C A) := by
  let _ := modAbelian (C := C) (A := A)
  let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C)
  refine
    { whiskerLeft_zero := fun {M N P} ↦ by
        apply Mod.Hom.ext; rw [← cancel_epi (Mod.tensorπ M N)]
        change Mod.tensorπ M N ≫ (M ◁ (0 : N ⟶ P)).hom = Mod.tensorπ M N ≫ 0
        rw [Mod.tensorπ_whiskerLeft_hom, comp_zero]
        change (M.X ◁ (0 : N.X ⟶ P.X)) ≫ _ = 0
        rw [MonoidalPreadditive.whiskerLeft_zero, zero_comp]
      zero_whiskerRight := fun {P M N} ↦ by
        apply Mod.Hom.ext; rw [← cancel_epi (Mod.tensorπ M P)]
        change Mod.tensorπ M P ≫ ((0 : M ⟶ N) ▷ P).hom = Mod.tensorπ M P ≫ 0
        rw [Mod.tensorπ_whiskerRight_hom, comp_zero]
        change ((0 : M.X ⟶ N.X) ▷ P.X) ≫ _ = 0
        rw [MonoidalPreadditive.zero_whiskerRight, zero_comp]
      whiskerLeft_add := fun {M N P} f g ↦ by
        apply Mod.Hom.ext; rw [← cancel_epi (Mod.tensorπ M N)]
        change Mod.tensorπ M N ≫ (M ◁ (f + g)).hom =
          Mod.tensorπ M N ≫ ((M ◁ f).hom + (M ◁ g).hom)
        rw [Preadditive.comp_add, Mod.tensorπ_whiskerLeft_hom, Mod.tensorπ_whiskerLeft_hom,
          Mod.tensorπ_whiskerLeft_hom]
        change (M.X ◁ (f.hom + g.hom)) ≫ _ = _
        rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
      add_whiskerRight := fun {P M N} f g ↦ by
        apply Mod.Hom.ext; rw [← cancel_epi (Mod.tensorπ M P)]
        change Mod.tensorπ M P ≫ ((f + g) ▷ P).hom =
          Mod.tensorπ M P ≫ ((f ▷ P).hom + (g ▷ P).hom)
        rw [Preadditive.comp_add, Mod.tensorπ_whiskerRight_hom, Mod.tensorπ_whiskerRight_hom,
          Mod.tensorπ_whiskerRight_hom]
        change ((f.hom + g.hom) ▷ P.X) ≫ _ = _
        rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp] }

/-- `Mod C A` is monoidal `ℂ`-linear. -/
theorem modMonoidalLinear :
    let _ := modAbelian (C := C) (A := A)
    let _ := modLinear (C := C) (A := A)
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    let _ := modMonoidalPreadditive (C := C) (A := A)
    MonoidalLinear ℂ (Mod C A) := by
  let _ := modAbelian (C := C) (A := A)
  let _ := modLinear (C := C) (A := A)
  let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C)
  let _ := modMonoidalPreadditive (C := C) (A := A)
  refine
    { whiskerLeft_smul := fun {M N P} r f ↦ by
        apply Mod.Hom.ext; rw [← cancel_epi (Mod.tensorπ M N)]
        change Mod.tensorπ M N ≫ (M ◁ (r • f)).hom = Mod.tensorπ M N ≫ (r • (M ◁ f).hom)
        rw [Linear.comp_smul, Mod.tensorπ_whiskerLeft_hom, Mod.tensorπ_whiskerLeft_hom]
        change (M.X ◁ (r • f.hom)) ≫ _ = _
        rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
      smul_whiskerRight := fun r {M N} f P ↦ by
        apply Mod.Hom.ext; rw [← cancel_epi (Mod.tensorπ M P)]
        change Mod.tensorπ M P ≫ ((r • f) ▷ P).hom = Mod.tensorπ M P ≫ (r • (f ▷ P).hom)
        rw [Linear.comp_smul, Mod.tensorπ_whiskerRight_hom, Mod.tensorπ_whiskerRight_hom]
        change ((r • f.hom) ▷ P.X) ≫ _ = _
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp] }

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The braiding on `Mod C A` acts on representatives via the braiding of `C`. -/
@[reassoc (attr := simp)]
lemma modBraiding_tensorπ_hom
    (hA : ∀ Y : C, (β_ A Y).hom ≫ (β_ Y A).hom = 𝟙 (A ⊗ Y)) (M N : Mod C A) :
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    let _ := modBraidedCategory (C := C) (A := A) hA
    Mod.tensorπ M N ≫ (β_ M N).hom.hom = (β_ M.X N.X).hom ≫ Mod.tensorπ N M := by
  let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C)
  let _ : IsTransparent A := ⟨hA⟩
  exact PaperLib.CategoryTheory.Mod.tensorπ_braiding_hom_hom M N

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The inverse braiding on `Mod C A` acts on representatives via the inverse braiding of `C`. -/
@[reassoc (attr := simp)]
lemma modBraiding_tensorπ_inv
    (hA : ∀ Y : C, (β_ A Y).hom ≫ (β_ Y A).hom = 𝟙 (A ⊗ Y)) (M N : Mod C A) :
    let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    let _ := modBraidedCategory (C := C) (A := A) hA
    Mod.tensorπ N M ≫ (β_ M N).inv.hom = (β_ M.X N.X).inv ≫ Mod.tensorπ M N := by
  let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C)
  let _ : IsTransparent A := ⟨hA⟩
  exact PaperLib.CategoryTheory.Mod.tensorπ_braiding_inv_hom M N

end BraidedMod

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Addition of module morphisms is computed on underlying morphisms. -/
@[simp]
theorem modPreadditive_add_hom {M N : Mod C A} (f g : M ⟶ N) :
    let _ := modAbelian (C := C) (A := A)
    (f + g).hom = f.hom + g.hom := by
  rfl

omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- The zero module morphism has underlying morphism `0`. -/
@[simp]
theorem modPreadditive_zero_hom {M N : Mod C A} :
    let _ := modAbelian (C := C) (A := A)
    (0 : M ⟶ N).hom = 0 := by
  rfl

omit [BraidedCategory C] in
/-- Scalar multiplication of module morphisms is computed on underlying morphisms. -/
@[simp]
theorem modLinear_smul_hom {M N : Mod C A} (r : ℂ) (f : M ⟶ N) :
    let _ := modAbelian (C := C) (A := A)
    let _ := modLinear (C := C) (A := A)
    (r • f).hom = r • f.hom := by
  rfl

end ModCategoryStructure

end PaperLib.CategoryTheory
