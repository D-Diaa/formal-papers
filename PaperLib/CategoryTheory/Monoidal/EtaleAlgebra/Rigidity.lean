/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import PaperLib.CategoryTheory.Monoidal.ConnectedAlgebra
public import PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Basic
public import PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.LocalMod
public import PaperLib.CategoryTheory.Monoidal.Transparent

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Semisimple.Finite
import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Simple.Endomorphism

/-!
# Braiding, Rigidity, and Fusion Structure on Module Categories over Étale Algebras

Given an internal monoid object `A` in a braided monoidal category `C`, this module constructs the
braided, rigid, and fusion-category structure on `Mod C A`:

1. **Braided monoidal structure (`PaperLib.CategoryTheory.Mod.instBraidedCategory`)**: when `A` is
   commutative and transparent (`IsTransparent A`), every left `A`-module is dyslectic and
   `Mod.localBraiding` descends to a braided monoidal structure on `Mod C A`.
2. **Dual module and coevaluation (`PaperLib.CategoryTheory.Mod.dualMod`,
   `PaperLib.CategoryTheory.Mod.coevMod`)**: over any commutative monoid `A`, every object `M`
   whose underlying object `M.X` admits a right dual `M.Xᘁ` carries a dual left `A`-action
   `Mod.dualSmulHom` on `M.Xᘁ`, with coevaluation `Mod.coevMod : 𝟙_ (Mod C A) ⟶ M ⊗ dualMod M`
   built via `Mod.regularHomFromUnit`.
3. **Separability-weighted evaluation and rigidity (`CasimirElement.exactPairing`,
   `Mod.instRightRigidCategory`, `Mod.instRigidCategory`)**: given a Casimir element
   `c : CasimirElement A` of a commutative algebra `A`, `c.evalMod` descends the Casimir-weighted
   evaluation `M.Xᘁ ⊗ M.X ⟶ A` to `Mod.dualMod M ⊗ M ⟶ 𝟙_ (Mod C A)` and yields
   `ExactPairing M (Mod.dualMod M)`. Consequently, for any étale algebra `A` in a right-rigid (or
   rigid) braided monoidal category with coequalizers preserved by tensoring, `Mod C A` is right
   rigid (and rigid whenever `Mod C A` is braided, e.g. when `A` is transparent).
4. **Simplicity of the unit and essential smallness (`Mod.simple_tensorUnit_of_finrank_eq_one`,
   `Mod.simple_tensorUnit_of_isConnectedMonObj`, `Mod.essentiallySmall`)**: over an arbitrary
   field `k`, if `C` is a finite semisimple `k`-linear abelian monoidal category with
   finite-dimensional Hom spaces, then any connected commutative separable algebra `A` has simple
   monoidal unit `𝟙_ (Mod C A)`, and `Mod C A` is essentially small in the universe of `k` whenever
   `C` has finitely many simple isomorphism classes.

## Main declarations

* `PaperLib.CategoryTheory.Mod.instIsLocalModObjOfIsTransparent`,
  `PaperLib.CategoryTheory.Mod.instBraidedCategory`,
  `PaperLib.CategoryTheory.Mod.tensorπ_braiding_hom_hom`,
  `PaperLib.CategoryTheory.Mod.tensorπ_braiding_inv_hom`.
* `PaperLib.CategoryTheory.Mod.dualSmulHom`, `PaperLib.CategoryTheory.Mod.dualSmulHom_eval`,
  `PaperLib.CategoryTheory.Mod.dualSmulHom_one_smul`,
  `PaperLib.CategoryTheory.Mod.dualSmulHom_mul_smul`,
  `PaperLib.CategoryTheory.Mod.dualMod`, `PaperLib.CategoryTheory.Mod.dualMod_X`,
  `PaperLib.CategoryTheory.Mod.coevMod`, `PaperLib.CategoryTheory.Mod.one_comp_coevMod_hom`.
* `PaperLib.CategoryTheory.CasimirElement.evalPreHom`,
  `PaperLib.CategoryTheory.CasimirElement.evalMod`,
  `PaperLib.CategoryTheory.CasimirElement.tensorπ_evalMod_hom`,
  `PaperLib.CategoryTheory.CasimirElement.exactPairing`,
  `PaperLib.CategoryTheory.CasimirElement.rightRigidCategory`,
  `PaperLib.CategoryTheory.CasimirElement.rigidCategory`,
  `PaperLib.CategoryTheory.Mod.instRightRigidCategory`,
  `PaperLib.CategoryTheory.Mod.instRigidCategory`.
* `PaperLib.CategoryTheory.Mod.simple_regular_of_finrank_eq_one`,
  `PaperLib.CategoryTheory.Mod.simple_tensorUnit_of_finrank_eq_one`,
  `PaperLib.CategoryTheory.Mod.simple_tensorUnit_of_isConnectedMonObj`,
  `PaperLib.CategoryTheory.Mod.essentiallySmall`.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10], §4.2 (DOI `10.1007/s00029-010-0017-z`).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Math. Surveys Monogr. 205,
  AMS (2015)][EGNO15], §§7.8, 8.23 (ISBN `978-1-4704-2024-6`).
* [A. Kirillov Jr., V. Ostrik, *On a $q$-analogue of the McKay correspondence and the ADE
  classification of $\mathfrak{sl}_2$ conformal field theories*, Adv. Math. 171 (2002),
  183–227][KO02] (DOI `10.1006/aima.2002.2072`).
-/

public section

noncomputable section

universe w v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.BraidedCategory _root_.CategoryTheory.MonObj TauCeti
open scoped MonObj ModObj ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

/-! ### 1. Braided Monoidal Structure on `Mod C A` for Transparent Algebras -/

namespace Mod

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- When `A` is a transparent commutative monoid object, every left `A`-module is dyslectic. -/
scoped instance instIsLocalModObjOfIsTransparent {A : C} [MonObj A] [IsCommMonObj A]
    [IsTransparent A] (M : _root_.CategoryTheory.Mod C A) :
    IsLocalModObj A M.X where
  double_braiding_smul := by rw [IsTransparent.braiding_comp_braiding_left_assoc]

/-- Braided monoidal structure on `Mod C A` when `A` is a transparent commutative monoid object
and tensoring preserves coequalizers. -/
scoped instance instBraidedCategory [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] [IsTransparent A] :
    BraidedCategory (_root_.CategoryTheory.Mod C A) where
  braiding M N := Mod.localBraiding M N
  braiding_naturality_right M {_ _} g := Mod.localBraiding_naturality_right M g
  braiding_naturality_left {_ _} f N := Mod.localBraiding_naturality_left f N
  hexagon_forward M N P := Mod.localBraiding_hexagon_forward M N P
  hexagon_reverse M N P := Mod.localBraiding_hexagon_reverse M N P

/-- On representatives, the braiding `(β_ M N).hom` in `Mod C A` acts via `(β_ M.X N.X).hom`. -/
@[reassoc (attr := simp)]
theorem tensorπ_braiding_hom_hom [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] [IsTransparent A]
    (M N : _root_.CategoryTheory.Mod C A) :
    _root_.CategoryTheory.Mod.tensorπ M N ≫ (β_ M N).hom.hom =
      (β_ M.X N.X).hom ≫ _root_.CategoryTheory.Mod.tensorπ N M :=
  Mod.tensorπ_localBraiding_hom_hom M N

/-- On representatives, the inverse braiding `(β_ M N).inv` in `Mod C A` acts via
`(β_ M.X N.X).inv`. -/
@[reassoc (attr := simp)]
theorem tensorπ_braiding_inv_hom [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] [IsTransparent A]
    (M N : _root_.CategoryTheory.Mod C A) :
    _root_.CategoryTheory.Mod.tensorπ N M ≫ (β_ M N).inv.hom =
      (β_ M.X N.X).inv ≫ _root_.CategoryTheory.Mod.tensorπ M N :=
  Mod.tensorπ_localBraiding_inv_hom M N

end Braided

/-! ### 2. Dual `A`-Module and Coevaluation -/

section DualMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Dual left `A`-action on `M.Xᘁ` obtained as the mate of the braided right `A`-action on `M`. -/
@[expose]
def dualSmulHom {A : C} [MonObj A] (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    A ⊗ M.Xᘁ ⟶ M.Xᘁ :=
  tensorRightHomEquiv (A ⊗ M.Xᘁ) M.X M.Xᘁ (𝟙_ C)
    ((β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ) ≫
    (λ_ M.Xᘁ).hom

/-- Evaluation identity characterizing `Mod.dualSmulHom`. -/
@[reassoc]
theorem dualSmulHom_eval {A : C} [MonObj A] (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ := by
  let rhs : (A ⊗ M.Xᘁ) ⊗ M.X ⟶ 𝟙_ C :=
    (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ
  have h1 := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ M.X (A ⊗ M.Xᘁ) _
    (dualSmulHom M)
  have h2 : dualSmulHom M ≫ (λ_ M.Xᘁ).inv =
      tensorRightHomEquiv (A ⊗ M.Xᘁ) M.X M.Xᘁ (𝟙_ C) rhs := by
    dsimp only [dualSmulHom, rhs]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (tensorRightHomEquiv (A ⊗ M.Xᘁ) M.X M.Xᘁ (𝟙_ C)).injective (h1.trans h2)

/-- The unit of `A` acts trivially under `Mod.dualSmulHom`. -/
theorem dualSmulHom_one_smul {A : C} [MonObj A] (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    η[A] ▷ M.Xᘁ ≫ dualSmulHom M = (λ_ M.Xᘁ).hom := by
  apply ExactPairing.rightHom_ext (X := M.X) (Y := M.Xᘁ)
  rw [comp_whiskerRight_assoc, dualSmulHom_eval M, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc]
  have hone := ModObj.one_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
  have hb1 : (β_ (𝟙_ C) M.Xᘁ).hom = (λ_ M.Xᘁ).hom ≫ (ρ_ M.Xᘁ).inv := by
    rw [Iso.eq_comp_inv]
    exact braiding_rightUnitor M.Xᘁ
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hone, hb1,
    comp_whiskerRight_assoc]
  have hcoh : (ρ_ M.Xᘁ).inv ▷ M.X ≫ (α_ M.Xᘁ (𝟙_ C) M.X).hom ≫ M.Xᘁ ◁ (λ_ M.X).hom =
      𝟙 (M.Xᘁ ⊗ M.X) := by
    monoidal_coherence
  rw [reassoc_of% hcoh]

/-- Associativity of the dual action `Mod.dualSmulHom` when `A` is commutative. -/
theorem dualSmulHom_mul_smul {A : C} [MonObj A] [IsCommMonObj A]
    (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    μ[A] ▷ M.Xᘁ ≫ dualSmulHom M =
      (α_ A A M.Xᘁ).hom ≫ A ◁ dualSmulHom M ≫ dualSmulHom M := by
  apply ExactPairing.rightHom_ext (X := M.X) (Y := M.Xᘁ)
  have hmul := ModObj.mul_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
    selfLeftAction_actionAssocIso] at hmul
  have hcomm : (β_ A A).hom ≫ μ[A] = μ[A] := IsCommMonObj.mul_comm A
  have hL : (μ[A] ▷ M.Xᘁ ≫ dualSmulHom M) ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
        M.Xᘁ ◁ (μ[A] ▷ M.X ≫ γ[A, M.X]) ≫ ε_ M.X M.Xᘁ := by
    rw [comp_whiskerRight_assoc, dualSmulHom_eval M, ← comp_whiskerRight_assoc,
      braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      whiskerLeft_comp_assoc]
  have hR : ((α_ A A M.Xᘁ).hom ≫ A ◁ dualSmulHom M ≫ dualSmulHom M) ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫
        (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫
        (α_ M.Xᘁ A (A ⊗ M.X)).hom ≫ M.Xᘁ ◁ (A ◁ γ[A, M.X] ≫ γ[A, M.X]) ≫ ε_ M.X M.Xᘁ := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [dualSmulHom_eval M]
    slice_lhs 2 3 =>
      rw [← comp_whiskerRight, braiding_naturality_right, comp_whiskerRight]
    simp only [Category.assoc]
    have hstep1 : (dualSmulHom M ▷ A) ▷ M.X ≫
        (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ =
        (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (A ⊗ M.Xᘁ) ◁ γ[A, M.X] ≫
          dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    have hstep2 : (A ⊗ M.Xᘁ) ◁ γ[A, M.X] ≫ dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ =
        (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫ (α_ M.Xᘁ A (A ⊗ M.X)).hom ≫
          M.Xᘁ ◁ (A ◁ γ[A, M.X] ≫ γ[A, M.X]) ≫ ε_ M.X M.Xᘁ := by
      rw [dualSmulHom_eval M, whisker_exchange_assoc, associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc]
      rfl
    rw [hstep1, hstep2]
  rw [hL, hR, ← hcomm, comp_whiskerRight_assoc, whiskerLeft_comp_assoc, hmul]
  have hyb : (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
      M.Xᘁ ◁ ((β_ A A).hom ▷ M.X) ≫ M.Xᘁ ◁ (α_ A A M.X).hom =
      (α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫
      (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫
      (α_ M.Xᘁ A (A ⊗ M.X)).hom := by
    have hbr : (β_ (A ⊗ A) M.Xᘁ).hom ≫ M.Xᘁ ◁ (β_ A A).hom =
        (α_ A A M.Xᘁ).hom ≫ (β_ A (A ⊗ M.Xᘁ)).hom ≫
          (β_ A M.Xᘁ).hom ▷ A ≫ (α_ M.Xᘁ A A).hom := by
      rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
      simp only [Category.assoc]
      rw [← yang_baxter]
    have hbrW := congrArg (· ▷ M.X) hbr
    simp only [comp_whiskerRight] at hbrW
    calc (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
            M.Xᘁ ◁ (β_ A A).hom ▷ M.X ≫ M.Xᘁ ◁ (α_ A A M.X).hom
        = ((β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (M.Xᘁ ◁ (β_ A A).hom) ▷ M.X) ≫
            (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom := by
          rw [← associator_naturality_middle_assoc, Category.assoc]
      _ = ((α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫
            ((β_ A M.Xᘁ).hom ▷ A) ▷ M.X ≫ (α_ M.Xᘁ A A).hom ▷ M.X) ≫
            (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom := by
          rw [hbrW]
      _ = _ := by
          simp only [Category.assoc]
          have hpent : (α_ M.Xᘁ A A).hom ▷ M.X ≫ (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
              M.Xᘁ ◁ (α_ A A M.X).hom =
              (α_ (M.Xᘁ ⊗ A) A M.X).hom ≫ (α_ M.Xᘁ A (A ⊗ M.X)).hom := by
            monoidal_coherence
          rw [hpent, ← associator_naturality_left_assoc]
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, reassoc_of% hyb]

/-- The dual left `A`-module `Mod.dualMod M` with underlying object `M.Xᘁ`. -/
@[expose]
def dualMod {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] : _root_.CategoryTheory.Mod C A :=
  let _ : ModObj A M.Xᘁ :=
    { smul := dualSmulHom M
      one_smul := by
        simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] using
          dualSmulHom_one_smul M
      mul_smul := by
        simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso] using dualSmulHom_mul_smul M }
  _root_.CategoryTheory.Mod.mk M.Xᘁ

/-- The underlying object of `Mod.dualMod M` is `M.Xᘁ`. -/
@[simp]
theorem dualMod_X {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] : (dualMod M).X = M.Xᘁ :=
  rfl

/-- The unit `η[A]` viewed as a morphism `𝟙_ C ⟶ (𝟙_ (Mod C A)).X`. -/
@[expose]
def unitHom [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (A : C) [MonObj A] [IsCommMonObj A] :
    𝟙_ C ⟶ (𝟙_ (_root_.CategoryTheory.Mod C A)).X :=
  η[A]

private lemma leftUnitor_inv_hom_mod [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A) :
    (λ_ M).inv.hom =
      (λ_ M.X).inv ≫ unitHom A ▷ M.X ≫
        _root_.CategoryTheory.Mod.tensorπ (𝟙_ (_root_.CategoryTheory.Mod C A)) M := by
  have hcancel : ((λ_ M).inv.hom ≫ (λ_ M).hom.hom) =
      ((λ_ M.X).inv ≫ unitHom A ▷ M.X ≫
        _root_.CategoryTheory.Mod.tensorπ (𝟙_ (_root_.CategoryTheory.Mod C A)) M) ≫
        (λ_ M).hom.hom := by
    have h1 : (λ_ M).inv.hom ≫ (λ_ M).hom.hom = 𝟙 M.X := by
      rw [← _root_.CategoryTheory.Mod.comp_hom', Iso.inv_hom_id, _root_.CategoryTheory.Mod.id_hom']
    rw [h1, Category.assoc, Category.assoc, _root_.CategoryTheory.Mod.tensorπ_leftUnitor_hom_hom]
    have hone := ModObj.one_smul (M := A) (X := M.X)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
    change 𝟙 M.X = (λ_ M.X).inv ≫ η[A] ▷ M.X ≫ γ[A, M.X]
    rw [hone, Iso.inv_hom_id]
  have _ : IsIso (λ_ M).hom.hom := by
    refine ⟨(λ_ M).inv.hom, ?_, ?_⟩
    · rw [← _root_.CategoryTheory.Mod.comp_hom', Iso.hom_inv_id, _root_.CategoryTheory.Mod.id_hom']
    · rw [← _root_.CategoryTheory.Mod.comp_hom', Iso.inv_hom_id, _root_.CategoryTheory.Mod.id_hom']
  exact (cancel_mono (λ_ M).hom.hom).mp hcancel

private lemma rightUnitor_inv_hom_mod [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A) :
    (ρ_ M).inv.hom =
      (ρ_ M.X).inv ≫ M.X ◁ unitHom A ≫
        _root_.CategoryTheory.Mod.tensorπ M (𝟙_ (_root_.CategoryTheory.Mod C A)) := by
  have hcancel : ((ρ_ M).inv.hom ≫ (ρ_ M).hom.hom) =
      ((ρ_ M.X).inv ≫ M.X ◁ unitHom A ≫
        _root_.CategoryTheory.Mod.tensorπ M (𝟙_ (_root_.CategoryTheory.Mod C A))) ≫
        (ρ_ M).hom.hom := by
    have h1 : (ρ_ M).inv.hom ≫ (ρ_ M).hom.hom = 𝟙 M.X := by
      rw [← _root_.CategoryTheory.Mod.comp_hom', Iso.inv_hom_id, _root_.CategoryTheory.Mod.id_hom']
    rw [h1, Category.assoc, Category.assoc, _root_.CategoryTheory.Mod.tensorπ_rightUnitor_hom_hom]
    change 𝟙 M.X = (ρ_ M.X).inv ≫ M.X ◁ η[A] ≫ (β_ A M.X).inv ≫ γ[A, M.X]
    rw [braiding_inv_naturality_right_assoc]
    have hone := ModObj.one_smul (M := A) (X := M.X)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
    rw [hone]
    have hb1 : (β_ (𝟙_ C) M.X).inv = (ρ_ M.X).hom ≫ (λ_ M.X).inv := by
      calc (β_ (𝟙_ C) M.X).inv
          = (β_ (𝟙_ C) M.X).inv ≫ (λ_ M.X).hom ≫ (λ_ M.X).inv := by simp
        _ = (ρ_ M.X).hom ≫ (λ_ M.X).inv := by
            rw [← braiding_rightUnitor M.X, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hb1, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have _ : IsIso (ρ_ M).hom.hom := by
    refine ⟨(ρ_ M).inv.hom, ?_, ?_⟩
    · rw [← _root_.CategoryTheory.Mod.comp_hom', Iso.hom_inv_id, _root_.CategoryTheory.Mod.id_hom']
    · rw [← _root_.CategoryTheory.Mod.comp_hom', Iso.inv_hom_id, _root_.CategoryTheory.Mod.id_hom']
  exact (cancel_mono (ρ_ M).hom.hom).mp hcancel

/-- Coevaluation `η_ M.X M.Xᘁ` typed with codomain `M.X ⊗ (Mod.dualMod M).X`. -/
@[expose]
def coevPre {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    𝟙_ C ⟶ M.X ⊗ (dualMod M).X :=
  η_ M.X M.Xᘁ

/-- Coevaluation `𝟙_ (Mod C A) ⟶ M ⊗ dualMod M` induced via `Mod.regularHomFromUnit`. -/
@[expose]
def coevMod [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    𝟙_ (_root_.CategoryTheory.Mod C A) ⟶ M ⊗ dualMod M :=
  Mod.regularHomFromUnit A (M ⊗ dualMod M)
    (coevPre M ≫ _root_.CategoryTheory.Mod.tensorπ M (dualMod M))

/-- Composing `Mod.coevMod` with `Mod.unitHom A` recovers `Mod.coevPre M ≫ Mod.tensorπ`. -/
@[reassoc (attr := simp)]
theorem one_comp_coevMod_hom [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    unitHom A ≫ (coevMod M).hom =
      coevPre M ≫ _root_.CategoryTheory.Mod.tensorπ M (dualMod M) :=
  Mod.regularHomFromUnit_right_inv A (M ⊗ dualMod M)
    (coevPre M ≫ _root_.CategoryTheory.Mod.tensorπ M (dualMod M))

end DualMod

end Mod

/-! ### 3. Separability-Weighted Evaluation and Rigidity of `Mod C A` -/

section CasimirRigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace CasimirElement

/-- Pre-descended evaluation `M.Xᘁ ⊗ M.X ⟶ A` associated with a Casimir element `c`. -/
@[expose]
def evalPreHom {A : C} [MonObj A] (c : CasimirElement A) (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    M.Xᘁ ⊗ M.X ⟶ A :=
  (λ_ (M.Xᘁ ⊗ M.X)).inv ≫ c.casimir ▷ (M.Xᘁ ⊗ M.X) ≫
    (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫
    A ◁ ((α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ) ≫
    (ρ_ A).hom

private lemma evalPreHom_balanced {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A)
    (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    ((β_ A M.Xᘁ).inv ≫ Mod.dualSmulHom M) ▷ M.X ≫ c.evalPreHom M =
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ c.evalPreHom M := by
  dsimp only [evalPreHom]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc]
  rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  congr 4
  apply congrArg (A ◁ ·)
  have hL : A ◁ (((β_ A M.Xᘁ).inv ≫ Mod.dualSmulHom M) ▷ M.X) ≫
      (α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (α_ A (M.Xᘁ ⊗ A) M.X).inv ≫
        (A ◁ (β_ A M.Xᘁ).inv ≫ (α_ A A M.Xᘁ).inv ≫
          μ[A] ▷ M.Xᘁ ≫ Mod.dualSmulHom M) ▷ M.X ≫ ε_ M.X M.Xᘁ := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_comp, Category.assoc]
    have hmul := Mod.dualSmulHom_mul_smul M
    have hmul' : A ◁ Mod.dualSmulHom M ≫ Mod.dualSmulHom M =
        (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ Mod.dualSmulHom M := by
      rw [← Iso.inv_comp_eq] at hmul
      exact hmul.symm
    rw [hmul', comp_whiskerRight_assoc]
  have hmid : A ◁ (β_ A M.Xᘁ).inv ≫ (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ (β_ A M.Xᘁ).hom =
      (α_ A M.Xᘁ A).inv ≫ (β_ A M.Xᘁ).hom ▷ A ≫ (α_ M.Xᘁ A A).hom ≫ M.Xᘁ ◁ μ[A] := by
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rw [hL, comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    Mod.dualSmulHom_eval M, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  have hmidW := congrArg (· ▷ M.X) hmid
  simp only [comp_whiskerRight, Category.assoc] at hmidW ⊢
  rw [reassoc_of% hmidW]
  have hmulM := ModObj.mul_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
    selfLeftAction_actionAssocIso] at hmulM
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hmulM,
    whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
  have hR : A ◁ (α_ M.Xᘁ A M.X).hom ≫ A ◁ M.Xᘁ ◁ γ[A, M.X] ≫ (α_ A M.Xᘁ M.X).inv =
      (α_ A (M.Xᘁ ⊗ A) M.X).inv ≫ (α_ A M.Xᘁ A).inv ▷ M.X ≫
        (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (A ⊗ M.Xᘁ) ◁ γ[A, M.X] := by
    have hR0 : A ◁ (α_ M.Xᘁ A M.X).hom ≫ (α_ A M.Xᘁ (A ⊗ M.X)).inv =
        (α_ A (M.Xᘁ ⊗ A) M.X).inv ≫ (α_ A M.Xᘁ A).inv ▷ M.X ≫
          (α_ (A ⊗ M.Xᘁ) A M.X).hom := by
      monoidal_coherence
    rw [associator_inv_naturality_right, reassoc_of% hR0]
  rw [reassoc_of% hR]
  slice_rhs 4 5 =>
    rw [whisker_exchange]
  simp only [Category.assoc]
  slice_rhs 5 6 =>
    rw [associator_naturality_right]
  simp only [Category.assoc]
  have hpent : (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫
      (α_ M.Xᘁ A (A ⊗ M.X)).hom =
      ((β_ A M.Xᘁ).hom ▷ A) ▷ M.X ≫ (α_ M.Xᘁ A A).hom ▷ M.X ≫
        (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom := by
    rw [← associator_naturality_left_assoc]
    congr 1
    monoidal_coherence
  rw [reassoc_of% hpent]

private lemma evalPreHom_smul {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A)
    (M : _root_.CategoryTheory.Mod C A) [HasRightDual M.X] :
    (α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫ c.evalPreHom M =
      A ◁ c.evalPreHom M ≫ μ[A] := by
  dsimp only [evalPreHom]
  have hcas := c.comm
  let E : A ⊗ (M.Xᘁ ⊗ M.X) ⟶ 𝟙_ C :=
    (α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ
  have hEmul : A ◁ ((α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X) ≫ E =
      (α_ A A (M.Xᘁ ⊗ M.X)).inv ≫ μ[A] ▷ (M.Xᘁ ⊗ M.X) ≫ E := by
    dsimp only [E]
    have hmul := Mod.dualSmulHom_mul_smul M
    have h1 : A ◁ (α_ A M.Xᘁ M.X).inv ≫ A ◁ Mod.dualSmulHom M ▷ M.X ≫
        (α_ A M.Xᘁ M.X).inv =
        (α_ A A (M.Xᘁ ⊗ M.X)).inv ≫ (α_ (A ⊗ A) M.Xᘁ M.X).inv ≫
          ((α_ A A M.Xᘁ).hom ≫ A ◁ Mod.dualSmulHom M) ▷ M.X := by
      have h10 : A ◁ (α_ A M.Xᘁ M.X).inv ≫ (α_ A (A ⊗ M.Xᘁ) M.X).inv =
          (α_ A A (M.Xᘁ ⊗ M.X)).inv ≫ (α_ (A ⊗ A) M.Xᘁ M.X).inv ≫
            (α_ A A M.Xᘁ).hom ▷ M.X := by
        monoidal_coherence
      rw [comp_whiskerRight, associator_inv_naturality_middle, reassoc_of% h10]
    rw [whiskerLeft_comp_assoc, reassoc_of% h1, ← comp_whiskerRight_assoc, Category.assoc,
      ← hmul, comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]
  calc (α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫
          (λ_ (M.Xᘁ ⊗ M.X)).inv ≫ c.casimir ▷ (M.Xᘁ ⊗ M.X) ≫
          (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ A ◁ E ≫ (ρ_ A).hom
      = (λ_ (A ⊗ (M.Xᘁ ⊗ M.X))).inv ≫ c.casimir ▷ (A ⊗ (M.Xᘁ ⊗ M.X)) ≫
          (α_ A A (A ⊗ (M.Xᘁ ⊗ M.X))).hom ≫
          A ◁ (A ◁ ((α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X) ≫ E) ≫
          (ρ_ A).hom := by
        rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
          whisker_exchange_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, associator_naturality_right_assoc,
          ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        simp only [whiskerLeft_comp, Category.assoc]
    _ = ((λ_ A).inv ≫ c.casimir ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ (M.Xᘁ ⊗ M.X) ≫
          (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ A ◁ E ≫ (ρ_ A).hom := by
        rw [hEmul]
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        have hlu : (λ_ (A ⊗ (M.Xᘁ ⊗ M.X))).inv =
            (λ_ A).inv ▷ (M.Xᘁ ⊗ M.X) ≫ (α_ (𝟙_ C) A (M.Xᘁ ⊗ M.X)).hom := by
          monoidal_coherence
        have hpent : (α_ (A ⊗ A) A (M.Xᘁ ⊗ M.X)).hom ≫
            (α_ A A (A ⊗ (M.Xᘁ ⊗ M.X))).hom ≫ A ◁ (α_ A A (M.Xᘁ ⊗ M.X)).inv =
            (α_ A A A).hom ▷ (M.Xᘁ ⊗ M.X) ≫ (α_ A (A ⊗ A) (M.Xᘁ ⊗ M.X)).hom := by
          monoidal_coherence
        rw [hlu, Category.assoc, ← associator_naturality_left_assoc,
          reassoc_of% hpent, ← associator_naturality_middle_assoc]
    _ = ((ρ_ A).inv ≫ A ◁ c.casimir ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ (M.Xᘁ ⊗ M.X) ≫
          (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ A ◁ E ≫ (ρ_ A).hom := by
        rw [← hcas]
    _ = A ◁ ((λ_ (M.Xᘁ ⊗ M.X)).inv ≫ c.casimir ▷ (M.Xᘁ ⊗ M.X) ≫
          (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ A ◁ E ≫ (ρ_ A).hom) ≫ μ[A] := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        have htri : A ◁ (λ_ (M.Xᘁ ⊗ M.X)).inv =
            (ρ_ A).inv ▷ (M.Xᘁ ⊗ M.X) ≫ (α_ A (𝟙_ C) (M.Xᘁ ⊗ M.X)).hom := by
          monoidal_coherence
        have hpent : (α_ A (A ⊗ A) (M.Xᘁ ⊗ M.X)).hom ≫
            A ◁ (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ (α_ A A (A ⊗ (M.Xᘁ ⊗ M.X))).inv =
            (α_ A A A).inv ▷ (M.Xᘁ ⊗ M.X) ≫ (α_ (A ⊗ A) A (M.Xᘁ ⊗ M.X)).hom := by
          monoidal_coherence
        have hru : A ◁ (ρ_ A).hom = (α_ A A (𝟙_ C)).inv ≫ (ρ_ (A ⊗ A)).hom := by
          monoidal_coherence
        rw [htri, Category.assoc, ← associator_naturality_middle_assoc, hru, Category.assoc,
          ← rightUnitor_naturality, associator_inv_naturality_right_assoc]
        slice_rhs 6 7 =>
          rw [whisker_exchange]
        simp only [Category.assoc]
        rw [reassoc_of% hpent, ← associator_naturality_left_assoc]

/-- Pre-descended evaluation `c.evalPreHom M` typed between `(Mod.dualMod M).X ⊗ M.X` and
`(𝟙_ (Mod C A)).X`. -/
@[expose]
def modEvalPre [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A) (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    (Mod.dualMod M).X ⊗ M.X ⟶ (𝟙_ (_root_.CategoryTheory.Mod C A)).X :=
  c.evalPreHom M

private lemma modEvalPre_balanced [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A) (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    ((β_ A (Mod.dualMod M).X).inv ≫ γ[A, (Mod.dualMod M).X]) ▷ M.X ≫ c.modEvalPre M =
      (α_ (Mod.dualMod M).X A M.X).hom ≫ (Mod.dualMod M).X ◁ γ[A, M.X] ≫
        c.modEvalPre M :=
  evalPreHom_balanced c M

/-- Evaluation `Mod.dualMod M ⊗ M ⟶ 𝟙_ (Mod C A)` descended from `c.evalPreHom M`. -/
def evalMod [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A) (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    Mod.dualMod M ⊗ M ⟶ 𝟙_ (_root_.CategoryTheory.Mod C A) :=
  _root_.CategoryTheory.Mod.Hom.mk' (A := A) (M := Mod.dualMod M ⊗ M)
    (N := 𝟙_ (_root_.CategoryTheory.Mod C A))
    (_root_.CategoryTheory.Mod.tensorDesc (M := Mod.dualMod M) (N := M) (c.modEvalPre M)
      (modEvalPre_balanced c M))
    (by
      change γ[A, (Mod.dualMod M ⊗ M).X] ≫
          _root_.CategoryTheory.Mod.tensorDesc (M := Mod.dualMod M) (N := M) (c.modEvalPre M)
            (modEvalPre_balanced c M) =
        A ◁ _root_.CategoryTheory.Mod.tensorDesc (M := Mod.dualMod M) (N := M) (c.modEvalPre M)
          (modEvalPre_balanced c M) ≫ γ[A, (𝟙_ (_root_.CategoryTheory.Mod C A)).X]
      rw [← cancel_epi (A ◁ _root_.CategoryTheory.Mod.tensorπ (Mod.dualMod M) M),
        _root_.CategoryTheory.Mod.whiskerLeft_tensorπ_smul_assoc, ← whiskerLeft_comp_assoc,
        _root_.CategoryTheory.Mod.tensorπ_tensorDesc]
      exact evalPreHom_smul c M)

/-- Precomposing `c.evalMod M` with `Mod.tensorπ` recovers `c.modEvalPre M`. -/
@[reassoc (attr := simp)]
theorem tensorπ_evalMod_hom [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A) (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    _root_.CategoryTheory.Mod.tensorπ (Mod.dualMod M) M ≫ (c.evalMod M).hom =
      c.modEvalPre M :=
  _root_.CategoryTheory.Mod.tensorπ_tensorDesc (M := Mod.dualMod M) (N := M)
    (c.modEvalPre M) (modEvalPre_balanced c M)

/-- Exact pairing `(M, Mod.dualMod M)` in `Mod C A` induced by a Casimir element `c`. -/
@[expose, instance_reducible]
def exactPairing [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A) (M : _root_.CategoryTheory.Mod C A)
    [HasRightDual M.X] :
    ExactPairing M (Mod.dualMod M) where
  coevaluation' := Mod.coevMod M
  evaluation' := c.evalMod M
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ (Mod.dualMod M)).inv, ← cancel_mono (λ_ (Mod.dualMod M)).hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    apply _root_.CategoryTheory.Mod.Hom.ext
    rw [_root_.CategoryTheory.Mod.comp_hom', _root_.CategoryTheory.Mod.comp_hom',
      _root_.CategoryTheory.Mod.comp_hom', _root_.CategoryTheory.Mod.comp_hom',
      _root_.CategoryTheory.Mod.id_hom',
      Mod.rightUnitor_inv_hom_mod (Mod.dualMod M), Category.assoc, Category.assoc,
      _root_.CategoryTheory.Mod.tensorπ_whiskerLeft_hom_assoc, ← whiskerLeft_comp_assoc,
      Mod.one_comp_coevMod_hom M, whiskerLeft_comp_assoc,
      _root_.CategoryTheory.Mod.tensorπ_associator_inv_hom_assoc,
      _root_.CategoryTheory.Mod.tensorπ_whiskerRight_hom_assoc,
      ← comp_whiskerRight_assoc, tensorπ_evalMod_hom c M,
      _root_.CategoryTheory.Mod.tensorπ_leftUnitor_hom_hom]
    change (ρ_ M.Xᘁ).inv ≫ M.Xᘁ ◁ η_ M.X M.Xᘁ ≫ (α_ M.Xᘁ M.X M.Xᘁ).inv ≫
        c.evalPreHom M ▷ M.Xᘁ ≫ Mod.dualSmulHom M = 𝟙 M.Xᘁ
    dsimp only [evalPreHom]
    simp only [comp_whiskerRight, Category.assoc]
    have hslide : (ρ_ M.Xᘁ).inv ≫ M.Xᘁ ◁ η_ M.X M.Xᘁ ≫ (α_ M.Xᘁ M.X M.Xᘁ).inv ≫
        (λ_ (M.Xᘁ ⊗ M.X)).inv ▷ M.Xᘁ ≫ (c.casimir ▷ (M.Xᘁ ⊗ M.X)) ▷ M.Xᘁ ≫
        (α_ A A (M.Xᘁ ⊗ M.X)).hom ▷ M.Xᘁ ≫
        (A ◁ ((α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ)) ▷ M.Xᘁ ≫
        (ρ_ A).hom ▷ M.Xᘁ =
        (λ_ M.Xᘁ).inv ≫ c.casimir ▷ M.Xᘁ ≫ (α_ A A M.Xᘁ).hom ≫ A ◁ Mod.dualSmulHom M := by
      have hzig : (ρ_ (A ⊗ M.Xᘁ)).inv ≫ (A ⊗ M.Xᘁ) ◁ η_ M.X M.Xᘁ ≫
          (α_ (A ⊗ M.Xᘁ) M.X M.Xᘁ).inv ≫
          (Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ) ▷ M.Xᘁ ≫ (λ_ M.Xᘁ).hom =
          Mod.dualSmulHom M := by
        rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
          whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
        have hz := ExactPairing.coevaluation_evaluation M.X M.Xᘁ
        rw [reassoc_of% hz, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      have h1 : A ◁ ((ρ_ (A ⊗ M.Xᘁ)).inv ≫ (A ⊗ M.Xᘁ) ◁ η_ M.X M.Xᘁ ≫
          (α_ (A ⊗ M.Xᘁ) M.X M.Xᘁ).inv ≫
          (Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ) ▷ M.Xᘁ ≫ (λ_ M.Xᘁ).hom) =
          A ◁ Mod.dualSmulHom M := congrArg (A ◁ ·) hzig
      rw [← h1]
      simp only [whiskerLeft_comp]
      have hlu1 : (ρ_ M.Xᘁ).inv ≫ M.Xᘁ ◁ η_ M.X M.Xᘁ ≫ (α_ M.Xᘁ M.X M.Xᘁ).inv ≫
          (λ_ (M.Xᘁ ⊗ M.X)).inv ▷ M.Xᘁ =
          (λ_ M.Xᘁ).inv ≫ 𝟙_ C ◁ ((ρ_ M.Xᘁ).inv ≫ M.Xᘁ ◁ η_ M.X M.Xᘁ ≫
            (α_ M.Xᘁ M.X M.Xᘁ).inv) ≫ (α_ (𝟙_ C) (M.Xᘁ ⊗ M.X) M.Xᘁ).inv := by
        rw [← leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
        congr 3
        monoidal_coherence
      rw [reassoc_of% hlu1, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
      congr 2
      have hcohB : (A ⊗ A) ◁ ((ρ_ M.Xᘁ).inv ≫ M.Xᘁ ◁ η_ M.X M.Xᘁ ≫
            (α_ M.Xᘁ M.X M.Xᘁ).inv) ≫
          (α_ (A ⊗ A) (M.Xᘁ ⊗ M.X) M.Xᘁ).inv ≫ (α_ A A (M.Xᘁ ⊗ M.X)).hom ▷ M.Xᘁ ≫
          (A ◁ ((α_ A M.Xᘁ M.X).inv ≫ Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ)) ▷ M.Xᘁ ≫
          (ρ_ A).hom ▷ M.Xᘁ =
          (α_ A A M.Xᘁ).hom ≫ A ◁ (ρ_ (A ⊗ M.Xᘁ)).inv ≫
            A ◁ (A ⊗ M.Xᘁ) ◁ η_ M.X M.Xᘁ ≫ A ◁ (α_ (A ⊗ M.Xᘁ) M.X M.Xᘁ).inv ≫
            A ◁ (Mod.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ) ▷ M.Xᘁ ≫ A ◁ (λ_ M.Xᘁ).hom := by
        have hstep1 : (α_ (A ⊗ A) (M.Xᘁ ⊗ M.X) M.Xᘁ).inv ≫
            (α_ A A (M.Xᘁ ⊗ M.X)).hom ▷ M.Xᘁ =
            (α_ A A ((M.Xᘁ ⊗ M.X) ⊗ M.Xᘁ)).hom ≫
              A ◁ (α_ A (M.Xᘁ ⊗ M.X) M.Xᘁ).inv ≫
              (α_ A (A ⊗ (M.Xᘁ ⊗ M.X)) M.Xᘁ).inv := by
          monoidal_coherence
        rw [reassoc_of% hstep1]
        have hr : (ρ_ A).hom ▷ M.Xᘁ = (α_ A (𝟙_ C) M.Xᘁ).hom ≫ A ◁ (λ_ M.Xᘁ).hom := by
          monoidal_coherence
        rw [hr, ← associator_inv_naturality_middle_assoc, Iso.inv_hom_id_assoc,
          associator_naturality_right_assoc]
        simp only [whiskerLeft_comp, Category.assoc]
        congr 1
        simp only [← whiskerLeft_comp]
        apply congrArg (A ◁ ·)
        simp only [comp_whiskerRight, Category.assoc]
        have hB : A ◁ (ρ_ M.Xᘁ).inv ≫ A ◁ M.Xᘁ ◁ η_ M.X M.Xᘁ ≫
            A ◁ (α_ M.Xᘁ M.X M.Xᘁ).inv ≫ (α_ A (M.Xᘁ ⊗ M.X) M.Xᘁ).inv ≫
            (α_ A M.Xᘁ M.X).inv ▷ M.Xᘁ =
            (ρ_ (A ⊗ M.Xᘁ)).inv ≫ (A ⊗ M.Xᘁ) ◁ η_ M.X M.Xᘁ ≫
              (α_ (A ⊗ M.Xᘁ) M.X M.Xᘁ).inv := by
          have hC : A ◁ (ρ_ M.Xᘁ).inv ≫ (α_ A M.Xᘁ (𝟙_ C)).inv =
              (ρ_ (A ⊗ M.Xᘁ)).inv := by monoidal_coherence
          have hE : A ◁ (ρ_ M.Xᘁ).inv ≫ A ◁ M.Xᘁ ◁ η_ M.X M.Xᘁ =
              (ρ_ (A ⊗ M.Xᘁ)).inv ≫ (A ⊗ M.Xᘁ) ◁ η_ M.X M.Xᘁ ≫
                (α_ A M.Xᘁ (M.X ⊗ M.Xᘁ)).hom := by
            rw [← hC, Category.assoc, ← associator_inv_naturality_right_assoc,
              Iso.inv_hom_id, Category.comp_id]
          rw [reassoc_of% hE]
          have hF : (α_ A M.Xᘁ (M.X ⊗ M.Xᘁ)).hom ≫ A ◁ (α_ M.Xᘁ M.X M.Xᘁ).inv ≫
              (α_ A (M.Xᘁ ⊗ M.X) M.Xᘁ).inv ≫ (α_ A M.Xᘁ M.X).inv ▷ M.Xᘁ =
              (α_ (A ⊗ M.Xᘁ) M.X M.Xᘁ).inv := by monoidal_coherence
          rw [hF]
        rw [reassoc_of% hB]
      simpa only [whiskerLeft_comp] using hcohB
    rw [reassoc_of% hslide]
    have hmul := Mod.dualSmulHom_mul_smul M
    have hone := Mod.dualSmulHom_one_smul M
    rw [← hmul, ← comp_whiskerRight_assoc, c.casimir_mul, hone, Iso.inv_hom_id]
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ M).inv, ← cancel_mono (ρ_ M).hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    apply _root_.CategoryTheory.Mod.Hom.ext
    rw [_root_.CategoryTheory.Mod.comp_hom', _root_.CategoryTheory.Mod.comp_hom',
      _root_.CategoryTheory.Mod.comp_hom', _root_.CategoryTheory.Mod.comp_hom',
      _root_.CategoryTheory.Mod.id_hom',
      Mod.leftUnitor_inv_hom_mod M, Category.assoc, Category.assoc,
      _root_.CategoryTheory.Mod.tensorπ_whiskerRight_hom_assoc, ← comp_whiskerRight_assoc,
      Mod.one_comp_coevMod_hom M, comp_whiskerRight_assoc,
      _root_.CategoryTheory.Mod.tensorπ_associator_hom_hom_assoc,
      _root_.CategoryTheory.Mod.tensorπ_whiskerLeft_hom_assoc,
      ← whiskerLeft_comp_assoc, tensorπ_evalMod_hom c M,
      _root_.CategoryTheory.Mod.tensorπ_rightUnitor_hom_hom]
    change (λ_ M.X).inv ≫ η_ M.X M.Xᘁ ▷ M.X ≫ (α_ M.X M.Xᘁ M.X).hom ≫
        M.X ◁ c.evalPreHom M ≫ (β_ A M.X).inv ≫ γ[A, M.X] = 𝟙 M.X
    have hslide : (λ_ M.X).inv ≫ η_ M.X M.Xᘁ ▷ M.X ≫ (α_ M.X M.Xᘁ M.X).hom ≫
        M.X ◁ c.evalPreHom M ≫ (β_ A M.X).inv =
        (λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
      dsimp only [evalPreHom]
      rw [Mod.dualSmulHom_eval M]
      simp only [whiskerLeft_comp, Category.assoc]
      have hcore : (ρ_ M.X).inv ▷ M.Xᘁ ≫ (M.X ◁ c.casimir) ▷ M.Xᘁ ≫
          (α_ M.X (A ⊗ A) M.Xᘁ).hom ≫ M.X ◁ (α_ A A M.Xᘁ).hom ≫
          M.X ◁ A ◁ (β_ A M.Xᘁ).hom ≫ (α_ M.X A (M.Xᘁ ⊗ A)).inv ≫
          (β_ A M.X).inv ▷ (M.Xᘁ ⊗ A) ≫ (α_ A M.X (M.Xᘁ ⊗ A)).hom ≫
          A ◁ (α_ M.X M.Xᘁ A).inv =
          (λ_ (M.X ⊗ M.Xᘁ)).inv ≫ c.casimir ▷ (M.X ⊗ M.Xᘁ) ≫
            (α_ A A (M.X ⊗ M.Xᘁ)).hom ≫ A ◁ (β_ A (M.X ⊗ M.Xᘁ)).hom := by
        have hsep : (ρ_ M.X).inv ≫ M.X ◁ c.casimir =
            (λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (β_ (A ⊗ A) M.X).hom := by
          rw [braiding_naturality_left]
          have hb1 : (λ_ M.X).inv ≫ (β_ (𝟙_ C) M.X).hom = (ρ_ M.X).inv := by
            rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
            exact braiding_rightUnitor M.X
          rw [reassoc_of% hb1]
        rw [← comp_whiskerRight_assoc, hsep, comp_whiskerRight_assoc,
          comp_whiskerRight_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        have hcancel1 : (α_ M.X A A).hom ▷ M.Xᘁ ≫ (α_ M.X (A ⊗ A) M.Xᘁ).hom ≫
            M.X ◁ (α_ A A M.Xᘁ).hom ≫ M.X ◁ A ◁ (β_ A M.Xᘁ).hom ≫
            (α_ M.X A (M.Xᘁ ⊗ A)).inv =
            (α_ (M.X ⊗ A) A M.Xᘁ).hom ≫ (M.X ⊗ A) ◁ (β_ A M.Xᘁ).hom := by
          have h0 : (α_ M.X A A).hom ▷ M.Xᘁ ≫ (α_ M.X (A ⊗ A) M.Xᘁ).hom ≫
              M.X ◁ (α_ A A M.Xᘁ).hom ≫ (α_ M.X A (A ⊗ M.Xᘁ)).inv =
              (α_ (M.X ⊗ A) A M.Xᘁ).hom := by monoidal_coherence
          rw [associator_inv_naturality_right, reassoc_of% h0]
        rw [reassoc_of% hcancel1]
        slice_lhs 8 9 =>
          rw [whisker_exchange]
        simp only [Category.assoc]
        slice_lhs 6 8 =>
          rw [associator_naturality_left_assoc, ← comp_whiskerRight,
            Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
        simp only [Category.assoc]
        have h1 : (λ_ M.X).inv ▷ M.Xᘁ ≫ (c.casimir ▷ M.X) ▷ M.Xᘁ =
            (λ_ (M.X ⊗ M.Xᘁ)).inv ≫ c.casimir ▷ (M.X ⊗ M.Xᘁ) ≫
              (α_ (A ⊗ A) M.X M.Xᘁ).inv := by
          have hlu : (λ_ M.X).inv ▷ M.Xᘁ =
              (λ_ (M.X ⊗ M.Xᘁ)).inv ≫ (α_ (𝟙_ C) M.X M.Xᘁ).inv := by monoidal_coherence
          rw [hlu, Category.assoc, ← associator_inv_naturality_left]
        rw [reassoc_of% h1]
        have h2 : (α_ (A ⊗ A) M.X M.Xᘁ).inv ≫ (α_ A A M.X).hom ▷ M.Xᘁ =
            (α_ A A (M.X ⊗ M.Xᘁ)).hom ≫ A ◁ (α_ A M.X M.Xᘁ).inv ≫
              (α_ A (A ⊗ M.X) M.Xᘁ).inv := by monoidal_coherence
        rw [reassoc_of% h2, ← associator_inv_naturality_middle_assoc]
        have h3 : (α_ A (M.X ⊗ A) M.Xᘁ).inv ≫ (α_ A M.X A).inv ▷ M.Xᘁ ≫
            (α_ (A ⊗ M.X) A M.Xᘁ).hom ≫ (A ⊗ M.X) ◁ (β_ A M.Xᘁ).hom ≫
            (α_ A M.X (M.Xᘁ ⊗ A)).hom =
            A ◁ (α_ M.X A M.Xᘁ).hom ≫ A ◁ M.X ◁ (β_ A M.Xᘁ).hom := by
          rw [associator_naturality_right]
          have h4 : (α_ A (M.X ⊗ A) M.Xᘁ).inv ≫ (α_ A M.X A).inv ▷ M.Xᘁ ≫
              (α_ (A ⊗ M.X) A M.Xᘁ).hom ≫ (α_ A M.X (A ⊗ M.Xᘁ)).hom =
              A ◁ (α_ M.X A M.Xᘁ).hom := by monoidal_coherence
          rw [reassoc_of% h4]
        rw [reassoc_of% h3]
      have hηcore : η_ M.X M.Xᘁ ≫ (ρ_ M.X).inv ▷ M.Xᘁ ≫ (M.X ◁ c.casimir) ▷ M.Xᘁ ≫
          (α_ M.X (A ⊗ A) M.Xᘁ).hom ≫ M.X ◁ (α_ A A M.Xᘁ).hom ≫
          M.X ◁ A ◁ (β_ A M.Xᘁ).hom ≫ (α_ M.X A (M.Xᘁ ⊗ A)).inv ≫
          (β_ A M.X).inv ▷ (M.Xᘁ ⊗ A) ≫ (α_ A M.X (M.Xᘁ ⊗ A)).hom ≫
          A ◁ (α_ M.X M.Xᘁ A).inv =
          c.casimir ≫ A ◁ ((λ_ A).inv ≫ η_ M.X M.Xᘁ ▷ A) := by
        rw [hcore, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, ← whiskerLeft_comp, braiding_naturality_right]
        have hb1 : (β_ A (𝟙_ C)).hom = (ρ_ A).hom ≫ (λ_ A).inv := by
          rw [Iso.eq_comp_inv]
          exact braiding_leftUnitor A
        rw [hb1, Category.assoc, whiskerLeft_comp, whiskerLeft_comp]
        have hunit : (λ_ (𝟙_ C)).inv ≫ c.casimir ▷ 𝟙_ C ≫ (α_ A A (𝟙_ C)).hom ≫
            A ◁ (ρ_ A).hom = c.casimir := by
          have hrl : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by monoidal_coherence
          have h2 : (ρ_ (A ⊗ A)).inv ≫ (α_ A A (𝟙_ C)).hom ≫ A ◁ (ρ_ A).hom =
              𝟙 (A ⊗ A) := by monoidal_coherence
          rw [hrl, ← rightUnitor_inv_naturality_assoc, h2, Category.comp_id]
        rw [reassoc_of% hunit]
      let φ : (M.Xᘁ ⊗ A) ⊗ M.X ⟶ 𝟙_ C :=
        (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ
      let T : (A ⊗ ((M.X ⊗ M.Xᘁ) ⊗ A)) ⊗ M.X ⟶ A ⊗ M.X :=
        (α_ A ((M.X ⊗ M.Xᘁ) ⊗ A) M.X).hom ≫ A ◁ (α_ (M.X ⊗ M.Xᘁ) A M.X).hom ≫
          A ◁ (M.X ⊗ M.Xᘁ) ◁ γ[A, M.X] ≫ A ◁ (α_ M.X M.Xᘁ M.X).hom ≫
          A ◁ M.X ◁ ε_ M.X M.Xᘁ ≫ A ◁ (ρ_ M.X).hom
      have hTRHS : (λ_ M.X).inv ≫
          (c.casimir ≫ A ◁ ((λ_ A).inv ≫ η_ M.X M.Xᘁ ▷ A)) ▷ M.X ≫ T =
          (λ_ M.X).inv ≫ c.casimir ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
        dsimp only [T]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        rw [associator_naturality_middle_assoc, associator_naturality_middle_assoc]
        congr 3
        simp only [← whiskerLeft_comp]
        apply congrArg (A ◁ ·)
        rw [associator_naturality_left_assoc]
        have hlu : (λ_ A).inv ▷ M.X ≫ (α_ (𝟙_ C) A M.X).hom = (λ_ (A ⊗ M.X)).inv := by
          monoidal_coherence
        rw [reassoc_of% hlu, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        have hz := ExactPairing.evaluation_coevaluation M.X M.Xᘁ
        rw [reassoc_of% hz, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      have hU : (α_ A M.X (M.Xᘁ ⊗ A)).hom ▷ M.X ≫ (A ◁ (α_ M.X M.Xᘁ A).inv) ▷ M.X ≫ T =
          (α_ (A ⊗ M.X) (M.Xᘁ ⊗ A) M.X).hom ≫ (A ⊗ M.X) ◁ φ ≫ (ρ_ (A ⊗ M.X)).hom := by
        dsimp only [T, φ]
        simp only [whiskerLeft_comp, Category.assoc]
        have hsw : A ◁ (M.X ⊗ M.Xᘁ) ◁ γ[A, M.X] ≫ A ◁ (α_ M.X M.Xᘁ M.X).hom =
            A ◁ (α_ M.X M.Xᘁ (A ⊗ M.X)).hom ≫ A ◁ M.X ◁ M.Xᘁ ◁ γ[A, M.X] := by
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, associator_naturality_right]
          rfl
        rw [reassoc_of% hsw]
        have hcohU : (α_ A M.X (M.Xᘁ ⊗ A)).hom ▷ M.X ≫
            (A ◁ (α_ M.X M.Xᘁ A).inv) ▷ M.X ≫ (α_ A ((M.X ⊗ M.Xᘁ) ⊗ A) M.X).hom ≫
            A ◁ (α_ (M.X ⊗ M.Xᘁ) A M.X).hom ≫ A ◁ (α_ M.X M.Xᘁ (A ⊗ M.X)).hom =
            (α_ (A ⊗ M.X) (M.Xᘁ ⊗ A) M.X).hom ≫ (A ⊗ M.X) ◁ (α_ M.Xᘁ A M.X).hom ≫
              (α_ A M.X (M.Xᘁ ⊗ (A ⊗ M.X))).hom := by
          monoidal_coherence
        rw [reassoc_of% hcohU, ← associator_naturality_right_assoc,
          ← associator_naturality_right_assoc]
        have hruU : (α_ A M.X (𝟙_ C)).hom ≫ A ◁ (ρ_ M.X).hom = (ρ_ (A ⊗ M.X)).hom := by
          monoidal_coherence
        rw [hruU]
      have hTLHS : (λ_ M.X).inv ≫
          (η_ M.X M.Xᘁ ≫ (ρ_ M.X).inv ▷ M.Xᘁ ≫ (M.X ◁ c.casimir) ▷ M.Xᘁ ≫
            (α_ M.X (A ⊗ A) M.Xᘁ).hom ≫ M.X ◁ (α_ A A M.Xᘁ).hom ≫
            M.X ◁ A ◁ (β_ A M.Xᘁ).hom ≫ (α_ M.X A (M.Xᘁ ⊗ A)).inv ≫
            (β_ A M.X).inv ▷ (M.Xᘁ ⊗ A) ≫ (α_ A M.X (M.Xᘁ ⊗ A)).hom ≫
            A ◁ (α_ M.X M.Xᘁ A).inv) ▷ M.X ≫ T =
          (λ_ M.X).inv ≫ η_ M.X M.Xᘁ ▷ M.X ≫ (α_ M.X M.Xᘁ M.X).hom ≫
            M.X ◁ (λ_ (M.Xᘁ ⊗ M.X)).inv ≫ M.X ◁ c.casimir ▷ (M.Xᘁ ⊗ M.X) ≫
            M.X ◁ (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ M.X ◁ A ◁ (α_ A M.Xᘁ M.X).inv ≫
            M.X ◁ A ◁ (β_ A M.Xᘁ).hom ▷ M.X ≫ M.X ◁ A ◁ φ ≫
            M.X ◁ (ρ_ A).hom ≫ (β_ A M.X).inv := by
        simp only [comp_whiskerRight, Category.assoc]
        rw [hU, associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
        have hpush : (α_ M.X A (M.Xᘁ ⊗ A)).inv ▷ M.X ≫
            (α_ (M.X ⊗ A) (M.Xᘁ ⊗ A) M.X).hom ≫ (M.X ⊗ A) ◁ φ ≫ (ρ_ (M.X ⊗ A)).hom =
            (α_ M.X (A ⊗ (M.Xᘁ ⊗ A)) M.X).hom ≫ M.X ◁ (α_ A (M.Xᘁ ⊗ A) M.X).hom ≫
              M.X ◁ A ◁ φ ≫ M.X ◁ (ρ_ A).hom := by
          have hru : (ρ_ (M.X ⊗ A)).hom = (α_ M.X A (𝟙_ C)).hom ≫ M.X ◁ (ρ_ A).hom := by
            monoidal_coherence
          have hpush0 : (α_ M.X A (M.Xᘁ ⊗ A)).inv ▷ M.X ≫
              (α_ (M.X ⊗ A) (M.Xᘁ ⊗ A) M.X).hom ≫ (α_ M.X A ((M.Xᘁ ⊗ A) ⊗ M.X)).hom =
              (α_ M.X (A ⊗ (M.Xᘁ ⊗ A)) M.X).hom ≫ M.X ◁ (α_ A (M.Xᘁ ⊗ A) M.X).hom := by
            monoidal_coherence
          rw [hru, associator_naturality_right_assoc, reassoc_of% hpush0]
        rw [reassoc_of% hpush]
        congr 2
        rw [associator_naturality_middle_assoc, associator_naturality_middle_assoc]
        have hstepA : (ρ_ M.X).inv ▷ M.Xᘁ ▷ M.X ≫ ((M.X ◁ c.casimir) ▷ M.Xᘁ) ▷ M.X ≫
            (α_ M.X (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (α_ M.X ((A ⊗ A) ⊗ M.Xᘁ) M.X).hom ≫
            M.X ◁ (α_ A A M.Xᘁ).hom ▷ M.X =
            (α_ M.X M.Xᘁ M.X).hom ≫ M.X ◁ (λ_ (M.Xᘁ ⊗ M.X)).inv ≫
              M.X ◁ c.casimir ▷ (M.Xᘁ ⊗ M.X) ≫ M.X ◁ (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫
              M.X ◁ A ◁ (α_ A M.Xᘁ M.X).inv ≫ M.X ◁ (α_ A (A ⊗ M.Xᘁ) M.X).inv := by
          have hru1 : (ρ_ M.X).inv ▷ M.Xᘁ ▷ M.X =
              (α_ M.X M.Xᘁ M.X).hom ≫ M.X ◁ (λ_ (M.Xᘁ ⊗ M.X)).inv ≫
                M.X ◁ (α_ (𝟙_ C) M.Xᘁ M.X).inv ≫ (α_ M.X (𝟙_ C ⊗ M.Xᘁ) M.X).inv ≫
                (α_ M.X (𝟙_ C) M.Xᘁ).inv ▷ M.X := by monoidal_coherence
          rw [hru1, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
          slice_lhs 5 6 =>
            rw [← comp_whiskerRight, ← associator_inv_naturality_middle, comp_whiskerRight]
          simp only [Category.assoc]
          rw [← associator_inv_naturality_middle_assoc]
          slice_lhs 3 4 =>
            rw [← whiskerLeft_comp, ← associator_inv_naturality_left, whiskerLeft_comp]
          simp only [Category.assoc]
          congr 3
          have hrest : M.X ◁ (α_ (A ⊗ A) M.Xᘁ M.X).inv ≫
              (α_ M.X ((A ⊗ A) ⊗ M.Xᘁ) M.X).inv ≫ (α_ M.X (A ⊗ A) M.Xᘁ).inv ▷ M.X ≫
              (α_ M.X (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (α_ M.X ((A ⊗ A) ⊗ M.Xᘁ) M.X).hom ≫
              M.X ◁ (α_ A A M.Xᘁ).hom ▷ M.X =
              M.X ◁ (α_ A A (M.Xᘁ ⊗ M.X)).hom ≫ M.X ◁ A ◁ (α_ A M.Xᘁ M.X).inv ≫
                M.X ◁ (α_ A (A ⊗ M.Xᘁ) M.X).inv := by
            monoidal_coherence
          exact hrest
        rw [reassoc_of% hstepA]
        have hstepB : M.X ◁ (α_ A (A ⊗ M.Xᘁ) M.X).inv ≫
            M.X ◁ (A ◁ (β_ A M.Xᘁ).hom) ▷ M.X ≫ M.X ◁ (α_ A (M.Xᘁ ⊗ A) M.X).hom =
            M.X ◁ A ◁ (β_ A M.Xᘁ).hom ▷ M.X := by
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, associator_naturality_middle,
            Iso.inv_hom_id_assoc]
        rw [reassoc_of% hstepB]
      have hEq := congrArg (fun f ↦ (λ_ M.X).inv ≫ f ▷ M.X ≫ T) hηcore
      rw [hTLHS, hTRHS] at hEq
      simpa only [φ, whiskerLeft_comp, Category.assoc] using hEq
    rw [reassoc_of% hslide]
    have hmul := ModObj.mul_smul (M := A) (X := M.X)
    have hone := ModObj.one_smul (M := A) (X := M.X)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionUnitIso] at hmul hone
    rw [← hmul, ← comp_whiskerRight_assoc, c.casimir_mul, hone, Iso.inv_hom_id]

/-- Right rigidity of `Mod C A` induced by a Casimir element `c` of a commutative algebra `A`. -/
@[expose, instance_reducible]
def rightRigidCategory [RightRigidCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A) :
    RightRigidCategory (_root_.CategoryTheory.Mod C A) where
  rightDual M := @HasRightDual.mk (_root_.CategoryTheory.Mod C A) _ _ M (Mod.dualMod M)
    (c.exactPairing M)

/-- Rigidity of `Mod C A` induced by a Casimir element `c` of a commutative algebra `A` together
with a braided monoidal structure on `Mod C A` (obtaining left duals via the braiding). -/
@[expose, instance_reducible]
def rigidCategory [RightRigidCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A] (c : CasimirElement A)
    [BraidedCategory (_root_.CategoryTheory.Mod C A)] :
    RigidCategory (_root_.CategoryTheory.Mod C A) where
  rightDual M := @HasRightDual.mk (_root_.CategoryTheory.Mod C A) _ _ M (Mod.dualMod M)
    (c.exactPairing M)
  leftDual M := @HasLeftDual.mk (_root_.CategoryTheory.Mod C A) _ _ M (Mod.dualMod M)
    (@BraidedCategory.exactPairing_swap (_root_.CategoryTheory.Mod C A) _ _ _ M (Mod.dualMod M)
      (c.exactPairing M))

end CasimirElement

namespace Mod

/-- Right rigidity of `Mod C A` for any étale algebra object `A` in a right-rigid braided monoidal
category with coequalizers preserved by tensoring. -/
scoped instance instRightRigidCategory [RightRigidCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsEtaleMonObj A] :
    RightRigidCategory (_root_.CategoryTheory.Mod C A) :=
  (IsSeparableMonObj.casimirElement A).rightRigidCategory

/-- Rigidity of `Mod C A` for any étale algebra object `A` whenever `Mod C A` is braided (e.g.
when `A` is transparent). -/
scoped instance instRigidCategory [RightRigidCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {A : C} [MonObj A] [IsEtaleMonObj A] [BraidedCategory (_root_.CategoryTheory.Mod C A)] :
    RigidCategory (_root_.CategoryTheory.Mod C A) :=
  (IsSeparableMonObj.casimirElement A).rigidCategory

end Mod

end CasimirRigidity

/-! ### 4. Simplicity of the Unit and Essential Smallness over an Arbitrary Field `k` -/

namespace Mod

section UnitSimpleAndSmall

/-- Over an arbitrary field `k`, if `A` is a separable algebra object such that `actionLeft C A`
preserves finite colimits and `Module.finrank k (𝟙_ C ⟶ A) = 1`, then the regular module
`Mod.regular A` is simple. -/
theorem simple_regular_of_finrank_eq_one (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [TauCeti.IsFiniteSemisimpleCategory C]
    (A : C) [MonObj A] [IsSeparableMonObj A]
    [PreservesFiniteColimits (MonoidalLeftAction.actionLeft C A)]
    (h1 : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    Simple (_root_.CategoryTheory.Mod.regular A) := by
  have _ : TauCeti.IsFiniteSemisimpleCategory (_root_.CategoryTheory.Mod C A) :=
    Mod.isFiniteSemisimpleCategory
  let e : (_root_.CategoryTheory.Mod.regular A ⟶ _root_.CategoryTheory.Mod.regular A) ≃ₗ[k]
      (𝟙_ C ⟶ A) :=
    Mod.regularHomLinearEquiv k A (_root_.CategoryTheory.Mod.regular A)
  exact _root_.CategoryTheory.simple_of_finrank_end_eq_one k (_root_.CategoryTheory.Mod.regular A)
    (e.finrank_eq.trans h1)

/-- Over an arbitrary field `k`, if `A` is a commutative separable algebra object with
`Module.finrank k (𝟙_ C ⟶ A) = 1`, then the monoidal unit `𝟙_ (Mod C A)` is simple. -/
theorem simple_tensorUnit_of_finrank_eq_one (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    [TauCeti.IsFiniteSemisimpleCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] [IsSeparableMonObj A]
    (h1 : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    Simple (𝟙_ (_root_.CategoryTheory.Mod C A)) :=
  simple_regular_of_finrank_eq_one k A h1

/-- Over an arbitrary field `k`, if `A` is a connected commutative separable algebra object, then
the monoidal unit `𝟙_ (Mod C A)` is simple. -/
theorem simple_tensorUnit_of_isConnectedMonObj (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    [TauCeti.IsFiniteSemisimpleCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] [IsSeparableMonObj A] [IsConnectedMonObj k A] :
    Simple (𝟙_ (_root_.CategoryTheory.Mod C A)) :=
  simple_tensorUnit_of_finrank_eq_one k A (IsConnectedMonObj.finrank_hom_unit_eq_one k A)

/-- Over an arbitrary field `k : Type w`, if `C` is a finite semisimple `k`-linear abelian monoidal
category with finite-dimensional Hom spaces and finitely many simple isomorphism classes, and `A`
is a separable algebra object such that `actionLeft C A` preserves finite colimits, then `Mod C A`
is essentially small in universe `w`. -/
theorem essentiallySmall (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [Finite (TauCeti.SimpleClasses C)]
    (A : C) [MonObj A] [IsSeparableMonObj A]
    [PreservesFiniteColimits (MonoidalLeftAction.actionLeft C A)] :
    EssentiallySmall.{w} (_root_.CategoryTheory.Mod C A) := by
  have _ : Finite (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A)) :=
    Mod.finite_simpleClasses A
  rw [essentiallySmall_iff]
  refine ⟨?_, ⟨fun X Y ↦ ?_⟩⟩
  · have hinj : Function.Injective
        (fun X : Skeleton (_root_.CategoryTheory.Mod C A) ↦
          TauCeti.simpleMultiplicities X.out) := by
      intro X Y hXY
      rw [← Quotient.out_eq X, ← Quotient.out_eq Y]
      exact Quot.sound ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq X.out Y.out).2 hXY)
    classical
    let _ : Fintype (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A)) := Fintype.ofFinite _
    obtain ⟨e⟩ := Fintype.truncEquivFin (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A))
    have _ : Small.{w} (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A) →₀ ℕ) :=
      small_of_injective (f := fun m :
          TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A) →₀ ℕ ↦
        fun i : Fin (Fintype.card (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A))) ↦
          m (e.symm i))
        fun m₁ m₂ h ↦ by ext S; simpa using congrFun h (e S)
    exact small_of_injective hinj
  · let b := Module.finBasis k (X ⟶ Y)
    exact ⟨Fin (Module.finrank k (X ⟶ Y)) → k, ⟨b.equivFun.toEquiv⟩⟩

end UnitSimpleAndSmall

end Mod

end PaperLib.CategoryTheory
