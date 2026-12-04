/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.DyslecticModules
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Rigid, Pivotal, Spherical, and Ribbon Structure on `LocalMod A`

For a commutative special symmetric Frobenius algebra `A` with invertible Frobenius normalization
`specialIso : 𝟙_ C ≅ 𝟙_ C` (satisfying `c_A ≫ μ_A = specialIso.hom ≫ η_A`; in a `𝕜`-linear
category with scalar normalization `c_A ≫ μ_A = β • η_A` for `β ∈ 𝕜ˣ`, `specialIso.hom = β • 𝟙`)
and trivial spherical twist `pivTwist A = 𝟙 A` in a rigid braided category `C`, this file equips
the category `LocalMod A` of dyslectic (local) `A`-modules with:

1. Right and left duals (`RigidCategory (LocalMod A)`), using the Frobenius evaluation and
   `specialIso.inv`-scaled coevaluation.
2. Pivotal and spherical structures (`TauCeti.PivotalCategory (LocalMod A)`,
   `TauCeti.SphericalCategory (LocalMod A)`) induced from `pivTwist`.
3. A balanced/ribbon lift (`TauCeti.BalancedCategory (LocalMod A)`,
   `TauCeti.RibbonCategory (LocalMod A)`) of any ambient balanced/ribbon twist on `C` with
   `θ_A = 𝟙 A`.
4. The trace, quantum-dimension, and free-module Hopf-link reduction formulas (both in general
   categorical form via `specialIso.inv` and in `𝕜`-linear scalar form via `β⁻¹`):
   * `η[A] ≫ (TauCeti.trace f).hom.hom ≫ ε_A = specialIso.inv ≫ TauCeti.trace f.hom.hom`,
   * `η[A] ≫ (TauCeti.quantumDim M).hom.hom ≫ ε_A = specialIso.inv ≫ TauCeti.quantumDim M.obj.X`,
   * `η[A] ≫ (hopfLink M (freeModLocal Y)).hom.hom ≫ ε_A = specialIso.inv ≫ hopfLink M.obj.X Y`.
5. The braided spherical character law `hopfLink_tensor_left_mul_qdim` over any algebraically
   closed field `𝕜`.

## References

* A. Kirillov Jr. and V. Ostrik, *On a q-analogue of the McKay correspondence and the ADE
  classification of `sl_2` conformal field theories*, Adv. Math. 171 (2002), 183–227.
* A. Davydov, M. Müger, D. Nikshych, and V. Ostrik, *The Witt group of non-degenerate braided
  fusion categories*, J. Reine Angew. Math. 677 (2013), 135–177.
-/

public section

universe w v u

namespace PaperLib.CategoryTheory.DyslecticCondensation

open _root_.CategoryTheory MonoidalCategory BraidedCategory Limits
open _root_.CategoryTheory.DyslecticCondensation
open scoped MonObj _root_.CategoryTheory.DyslecticCondensation

/-! ### Internal Right-Action and Frobenius Helpers -/

section ActionHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In any braided monoidal category, left and right scalar multiplication by an endomorphism
`s : 𝟙_ C ⟶ 𝟙_ C` coincide on every object `X`. -/
private theorem unitEnd_right_eq_left (s : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom = (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom := by
  have hbr := braiding_naturality_left s X
  rw [braiding_tensorUnit_left] at hbr
  have h1 := congrArg (fun k ↦ (λ_ X).inv ≫ k ≫ (ρ_ X).hom) hbr
  simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
    Iso.hom_inv_id_assoc] using h1.symm

private theorem braiding_inv_tensor_right (X Y Z : C) :
    (β_ X (Y ⊗ Z)).inv =
      (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫ (α_ Y X Z).inv ≫
        (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom := by
  rw [← cancel_epi (β_ X (Y ⊗ Z)).hom, Iso.hom_inv_id, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
    id_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

variable {A : C} [MonObj A]

/-- The induced right `A`-action `(β_ A M.X).inv ≫ γ[A, M.X] : M.X ⊗ A ⟶ M.X` on a left
`A`-module `M`. -/
private abbrev modRightAct (M : Mod C A) : M.X ⊗ A ⟶ M.X :=
  (β_ A M.X).inv ≫ γ[A, M.X]

private theorem modRightAct_unit (M : Mod C A) :
    (ρ_ M.X).inv ≫ M.X ◁ η[A] ≫ modRightAct M = 𝟙 M.X := by
  dsimp only [modRightAct]
  rw [braiding_inv_naturality_right_assoc]
  have hbr : (ρ_ M.X).inv ≫ (β_ (𝟙_ C) M.X).inv = (λ_ M.X).inv := by
    rw [← cancel_mono (β_ (𝟙_ C) M.X).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hbr]
  have hone := ModObj.one_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
  rw [hone, Iso.inv_hom_id]

private theorem braiding_inv_mul [IsCommMonObj A] : (β_ A A).inv ≫ μ[A] = μ[A] := by
  rw [← cancel_epi (β_ A A).hom, Iso.hom_inv_id_assoc, IsCommMonObj.mul_comm]

private theorem modRightAct_assoc [IsCommMonObj A] (M : Mod C A) :
    (α_ M.X A A).inv ≫ modRightAct M ▷ A ≫ modRightAct M = M.X ◁ μ[A] ≫ modRightAct M := by
  dsimp only [modRightAct]
  rw [comp_whiskerRight_assoc, braiding_inv_naturality_left_assoc, ModObj.mul_smul_self_flip]
  have hcoh : (α_ M.X A A).inv ≫ (β_ A M.X).inv ▷ A ≫ (β_ A (A ⊗ M.X)).inv ≫
      (α_ A A M.X).inv ≫ μ[A] ▷ M.X = M.X ◁ μ[A] ≫ (β_ A M.X).inv := by
    have hleft : (β_ (A ⊗ A) M.X).inv =
        (α_ M.X A A).inv ≫ (β_ A M.X).inv ▷ A ≫ (α_ A M.X A).hom ≫
          A ◁ (β_ A M.X).inv ≫ (α_ A A M.X).inv := by
      rw [← cancel_epi (β_ (A ⊗ A) M.X).hom, Iso.hom_inv_id, braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
        ← whiskerLeft_comp_assoc, whiskerLeft_id]
    rw [braiding_inv_tensor_right]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% hleft, ← comp_whiskerRight, braiding_inv_mul, braiding_inv_naturality_right]
  rw [reassoc_of% hcoh]

private theorem modLeft_right_act_comm [IsCommMonObj A] (M : Mod C A) :
    A ◁ modRightAct M ≫ γ[A, M.X] = (α_ A M.X A).inv ≫ γ[A, M.X] ▷ A ≫ modRightAct M := by
  dsimp only [modRightAct]
  rw [whiskerLeft_comp_assoc, ModObj.mul_smul_self_flip, braiding_inv_naturality_left_assoc,
    ModObj.mul_smul_self_flip]
  simp only [selfLeftAction_actionObj]
  rw [braiding_inv_tensor_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, braiding_inv_mul]

/-- Left unitor inverse on `Mod C A` expressed via `η[A]` and `Mod.tensorπ`. -/
@[reassoc]
private theorem mod_leftUnitor_inv_hom [RigidCategory C] [HasCoequalizers C] [IsCommMonObj A]
    (M : Mod C A) :
    (λ_ M).inv.hom = (λ_ M.X).inv ≫ η[A] ▷ M.X ≫ Mod.tensorπ (𝟙_ (Mod C A)) M := by
  have _ : IsIso (λ_ M).hom.hom := ((Mod.forget (D := C) A).mapIso (λ_ M)).isIso_hom
  rw [← cancel_mono (λ_ M).hom.hom, ← Mod.comp_hom', Iso.inv_hom_id, Mod.id_hom']
  let p : A ⊗ M.X ⟶ (𝟙_ (Mod C A) ⊗ M).X := Mod.tensorπ (𝟙_ (Mod C A)) M
  have hp : p ≫ (λ_ M).hom.hom = γ[A, M.X] := Mod.tensorπ_leftUnitor_hom_hom M
  change 𝟙 M.X = ((λ_ M.X).inv ≫ η[A] ▷ M.X ≫ p) ≫ (λ_ M).hom.hom
  rw [Category.assoc, Category.assoc, hp]
  have hone := ModObj.one_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
  rw [hone, Iso.inv_hom_id]

/-- Right unitor inverse on `Mod C A` expressed via `η[A]` and `Mod.tensorπ`. -/
@[reassoc]
private theorem mod_rightUnitor_inv_hom [RigidCategory C] [HasCoequalizers C] [IsCommMonObj A]
    (M : Mod C A) :
    (ρ_ M).inv.hom = (ρ_ M.X).inv ≫ M.X ◁ η[A] ≫ Mod.tensorπ M (𝟙_ (Mod C A)) := by
  have _ : IsIso (ρ_ M).hom.hom := ((Mod.forget (D := C) A).mapIso (ρ_ M)).isIso_hom
  rw [← cancel_mono (ρ_ M).hom.hom, ← Mod.comp_hom', Iso.inv_hom_id, Mod.id_hom']
  let p : M.X ⊗ A ⟶ (M ⊗ 𝟙_ (Mod C A)).X := Mod.tensorπ M (𝟙_ (Mod C A))
  have hp : p ≫ (ρ_ M).hom.hom = modRightAct M := Mod.tensorπ_rightUnitor_hom_hom M
  change 𝟙 M.X = ((ρ_ M.X).inv ≫ M.X ◁ η[A] ≫ p) ≫ (ρ_ M).hom.hom
  rw [Category.assoc, Category.assoc, hp]
  exact (modRightAct_unit M).symm

/-- Moving an `A`-strand from the left of the copairing `c_A` across its first factor to multiply
its second factor equals multiplying its first factor on the left. -/
private theorem frobenius_braided_copairing [IsCommMonObj A] [SpecialFrobeniusAlgebra A] :
    (ρ_ A).inv ≫ A ◁ SpecialFrobeniusAlgebra.copairing (A := A) ≫ (α_ A A A).inv ≫
        (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ SpecialFrobeniusAlgebra.copairing (A := A) ≫ (α_ A A A).inv ≫
        μ[A] ▷ A := by
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  rw [SpecialFrobeniusAlgebra.frobenius]
  have hbr := braiding_naturality_right A c
  rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at hbr
  have h1 : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
      (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv = (λ_ A).inv ≫ c ▷ A := by
    have h2 := congrArg ((ρ_ A).inv ≫ ·) hbr
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h2
  have h3 := congrArg (· ≫ (α_ A A A).hom ≫ A ◁ μ[A]) h1
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h3
  rw [← whiskerLeft_comp, IsCommMonObj.mul_comm] at h3
  exact h3

end ActionHelpers

/-! ### Scalar Frobenius Normalization Helpers -/

section ScalarFrobenius

/-- Construct a `SpecialFrobeniusAlgebra` from an invertible scalar Frobenius constant `β : 𝕜ˣ`
in a `𝕜`-linear braided monoidal category, with `specialIso.hom = (β : 𝕜) • 𝟙 (𝟙_ C)`. -/
@[instance_reducible]
noncomputable def specialFrobeniusAlgebraOfScalar {𝕜 : Type w} [CommSemiring 𝕜]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear 𝕜 C]
    [MonoidalCategory C] [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
    (counit : A ⟶ 𝟙_ C) (copairing : 𝟙_ C ⟶ A ⊗ A) (β : 𝕜ˣ)
    (unit_counit : η[A] ≫ counit = 𝟙 (𝟙_ C))
    (copairing_mul : copairing ≫ μ[A] = (β : 𝕜) • η[A])
    (copairing_counit_right : copairing ≫ A ◁ counit ≫ (ρ_ A).hom = η[A])
    (copairing_counit_left : copairing ≫ counit ▷ A ≫ (λ_ A).hom = η[A])
    (frobenius :
      (ρ_ A).inv ≫ A ◁ copairing ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
        (λ_ A).inv ≫ copairing ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A])
    (copairing_braiding : copairing ≫ (β_ A A).hom = copairing) :
    SpecialFrobeniusAlgebra A where
  counit := counit
  copairing := copairing
  specialIso :=
    { hom := (β : 𝕜) • 𝟙 (𝟙_ C)
      inv := (↑β⁻¹ : 𝕜) • 𝟙 (𝟙_ C)
      hom_inv_id := by
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul,
          Units.inv_mul, one_smul]
      inv_hom_id := by
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul,
          Units.mul_inv, one_smul] }
  unit_counit := unit_counit
  copairing_mul := by rw [Linear.smul_comp, Category.id_comp]; exact copairing_mul
  copairing_counit_right := copairing_counit_right
  copairing_counit_left := copairing_counit_left
  frobenius := frobenius
  copairing_braiding := copairing_braiding

/-- If a `SpecialFrobeniusAlgebra` has scalar normalization `specialIso.hom = (β : 𝕜) • 𝟙 (𝟙_ C)`
for an invertible scalar `β : 𝕜ˣ`, then `specialIso.inv = (↑β⁻¹ : 𝕜) • 𝟙 (𝟙_ C)`. -/
theorem specialIso_inv_eq_smul {𝕜 : Type w} [CommSemiring 𝕜]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear 𝕜 C]
    [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    [SpecialFrobeniusAlgebra A] (β : 𝕜ˣ)
    (hβ : (SpecialFrobeniusAlgebra.specialIso (A := A)).hom = (β : 𝕜) • 𝟙 (𝟙_ C)) :
    (SpecialFrobeniusAlgebra.specialIso (A := A)).inv = (↑β⁻¹ : 𝕜) • 𝟙 (𝟙_ C) := by
  rw [← cancel_mono (SpecialFrobeniusAlgebra.specialIso (A := A)).hom, Iso.inv_hom_id, hβ,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul, Units.mul_inv, one_smul]

end ScalarFrobenius

/-! ### Dual Actions and Dual Modules -/

section DualAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {A : C} [MonObj A]

/-- The canonical right `A`-action `M.Xᘁ ⊗ A ⟶ M.Xᘁ` dual to `γ[A, M.X]`. -/
noncomputable def dualActRight (M : Mod C A) : M.Xᘁ ⊗ A ⟶ M.Xᘁ :=
  tensorRightHomEquiv (M.Xᘁ ⊗ A) M.X M.Xᘁ (𝟙_ C)
      ((α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ) ≫
    (λ_ M.Xᘁ).hom

@[reassoc (attr := simp)]
theorem dualActRight_whiskerRight_eval (M : Mod C A) :
    dualActRight M ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ ε_ M.X M.Xᘁ := by
  dsimp only [dualActRight]
  rw [comp_whiskerRight_assoc]
  have hlam : (λ_ M.Xᘁ).hom ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (α_ (𝟙_ C) M.Xᘁ M.X).hom ≫ (𝟙_ C) ◁ ε_ M.X M.Xᘁ ≫ (ρ_ (𝟙_ C)).hom := by
    have h1 : (λ_ M.Xᘁ).hom ▷ M.X =
        (α_ (𝟙_ C) M.Xᘁ M.X).hom ≫ (λ_ (M.Xᘁ ⊗ M.X)).hom := by
      monoidal
    rw [reassoc_of% h1, ← leftUnitor_naturality, unitors_equal]
  rw [hlam]
  exact (tensorRightHomEquiv (M.Xᘁ ⊗ A) M.X M.Xᘁ (𝟙_ C)).left_inv _

theorem dualActRight_assoc (M : Mod C A) :
    dualActRight M ▷ A ≫ dualActRight M =
      (α_ M.Xᘁ A A).hom ≫ M.Xᘁ ◁ μ[A] ≫ dualActRight M := by
  apply ExactPairing.rightHom_ext (X := M.X)
  simp only [comp_whiskerRight, Category.assoc, dualActRight_whiskerRight_eval]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    dualActRight_whiskerRight_eval]
  have h1 : (α_ (M.Xᘁ ⊗ A) A M.X).hom ≫ (M.Xᘁ ⊗ A) ◁ γ[A, M.X] ≫
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] =
      (α_ M.Xᘁ A A).hom ▷ M.X ≫ (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
        M.Xᘁ ◁ ((α_ A A M.X).hom ≫ A ◁ γ[A, M.X] ≫ γ[A, M.X]) := by
    simp only [whiskerLeft_comp]
    rw [associator_naturality_right_assoc]
    have hpent :
        (α_ (M.Xᘁ ⊗ A) A M.X).hom ≫ (α_ M.Xᘁ A (A ⊗ M.X)).hom =
        (α_ M.Xᘁ A A).hom ▷ M.X ≫ (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
          M.Xᘁ ◁ (α_ A A M.X).hom := by
      monoidal
    rw [reassoc_of% hpent]
  rw [reassoc_of% h1, ← ModObj.mul_smul_self, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc]

theorem dualActRight_unit (M : Mod C A) :
    (ρ_ M.Xᘁ).inv ≫ M.Xᘁ ◁ η[A] ≫ dualActRight M = 𝟙 M.Xᘁ := by
  apply ExactPairing.rightHom_ext (X := M.X)
  simp only [comp_whiskerRight, Category.assoc, dualActRight_whiskerRight_eval, id_whiskerRight,
    Category.id_comp]
  have h1 : (ρ_ M.Xᘁ).inv ▷ M.X ≫ (M.Xᘁ ◁ η[A]) ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom =
      M.Xᘁ ◁ ((λ_ M.X).inv ≫ η[A] ▷ M.X) := by
    have htri : (ρ_ M.Xᘁ).inv ▷ M.X ≫ (α_ M.Xᘁ (𝟙_ C) M.X).hom =
        M.Xᘁ ◁ (λ_ M.X).inv := by
      monoidal
    rw [associator_naturality_middle, reassoc_of% htri, ← whiskerLeft_comp]
  rw [reassoc_of% h1, ← whiskerLeft_comp_assoc]
  have hone := ModObj.one_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
  rw [Category.assoc, hone, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

end DualAction

section DualModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {A : C} [MonObj A] [IsCommMonObj A]

/-- The left `A`-module structure on `M.Xᘁ` obtained from `dualActRight M` via the braiding. -/
@[expose, instance_reducible]
noncomputable def dualModObj (M : Mod C A) : ModObj A M.Xᘁ where
  smul := (β_ A M.Xᘁ).hom ≫ dualActRight M
  one_smul := by
    apply ExactPairing.rightHom_ext (X := M.X)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso,
      comp_whiskerRight, Category.assoc, dualActRight_whiskerRight_eval]
    rw [← comp_whiskerRight_assoc, braiding_naturality_left, comp_whiskerRight_assoc]
    have hbr : (β_ (𝟙_ C) M.Xᘁ).hom ▷ M.X ≫ (M.Xᘁ ◁ η[A]) ▷ M.X ≫
        (α_ M.Xᘁ A M.X).hom =
        (λ_ M.Xᘁ).hom ▷ M.X ≫ M.Xᘁ ◁ ((λ_ M.X).inv ≫ η[A] ▷ M.X) := by
      rw [braiding_tensorUnit_left, comp_whiskerRight_assoc,
        associator_naturality_middle, whiskerLeft_comp,
        ← triangle_assoc_comp_right_inv_assoc]
    rw [reassoc_of% hbr, ← whiskerLeft_comp_assoc]
    have hone := ModObj.one_smul (M := A) (X := M.X)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
    rw [Category.assoc, hone, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    rw [whiskerLeft_comp_assoc, braiding_naturality_right_assoc, dualActRight_assoc]
    have hcoh : (α_ A A M.Xᘁ).hom ≫ A ◁ (β_ A M.Xᘁ).hom ≫ (β_ A (M.Xᘁ ⊗ A)).hom ≫
        (α_ M.Xᘁ A A).hom = (β_ (A ⊗ A) M.Xᘁ).hom ≫ M.Xᘁ ◁ (β_ A A).hom := by
      rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hcoh, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm,
      braiding_naturality_left_assoc]

/-- The dual `A`-module `Mᘁ` on the underlying dual object `M.Xᘁ`. -/
@[expose]
noncomputable def dualMod (M : Mod C A) : Mod C A :=
  { X := M.Xᘁ, mod := dualModObj M }

@[simp]
theorem dualMod_X (M : Mod C A) : (dualMod M).X = M.Xᘁ := rfl

@[simp]
theorem dualMod_smul (M : Mod C A) :
    γ[A, (dualMod M).X] = (β_ A M.Xᘁ).hom ≫ dualActRight M := rfl

/-- When `pivTwist A = 𝟙 A` and `pivTwist (M.Xᘁ) = (pivTwist M.X)ᘁ`, the dual of a local
`A`-module is again local. -/
theorem isLocal_dualMod_of_pivTwist_rightDual [TauCeti.PivotalCategory C]
    (hA : pivTwist A = 𝟙 A) {M : Mod C A} (hM : isLocal A M)
    (hdual : pivTwist M.Xᘁ = (pivTwist M.X)ᘁ) :
    isLocal A (dualMod M) := by
  have hmod := (isLocal_iff_isModHom_pivTwist hA M).mp hM
  rw [isLocal_iff_isModHom_pivTwist hA (dualMod M)]
  change ((β_ A M.Xᘁ).hom ≫ dualActRight M) ≫ pivTwist M.Xᘁ =
    A ◁ pivTwist M.Xᘁ ≫ ((β_ A M.Xᘁ).hom ≫ dualActRight M)
  have hr : dualActRight M ≫ pivTwist M.Xᘁ = pivTwist M.Xᘁ ▷ A ≫ dualActRight M := by
    apply ExactPairing.rightHom_ext (X := M.X)
    simp only [comp_whiskerRight, Category.assoc, dualActRight_whiskerRight_eval]
    rw [hdual, rightAdjointMate_comp_evaluation,
      associator_naturality_left_assoc, ← whisker_exchange_assoc,
      dualActRight_whiskerRight_eval, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, rightAdjointMate_comp_evaluation,
      ← whiskerLeft_comp_assoc, hmod]
  rw [Category.assoc, hr, ← braiding_naturality_right_assoc]

/-- In a `𝕜`-linear finite semisimple spherical category over an algebraically closed field `𝕜`
with `pivTwist A = 𝟙 A`, the dual of a local `A`-module is again local. -/
theorem isLocal_dualMod (𝕜 : Type w) [Field 𝕜] [IsAlgClosed 𝕜] [Abelian C] [Linear 𝕜 C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalPreadditive C] [MonoidalLinear 𝕜 C]
    [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional 𝕜 (𝟙_ C ⟶ 𝟙_ C)]
    (hA : pivTwist A = 𝟙 A) {M : Mod C A} (hM : isLocal A M) :
    isLocal A (dualMod M) :=
  isLocal_dualMod_of_pivTwist_rightDual hA hM (pivTwist_rightDual 𝕜 M.X)

/-- The right dual of a local `A`-module in `LocalMod A`. -/
@[expose]
noncomputable def localDual [TauCeti.PivotalCategory C]
    [Fact (pivTwist A = 𝟙 A)] [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    (M : LocalMod A) : LocalMod A :=
  ⟨dualMod M.obj, isLocal_dualMod_of_pivTwist_rightDual Fact.out M.property
    ((Fact.out : ∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ) M.obj.X)⟩

end DualModule

/-! ### Frobenius Evaluation on `LocalMod A` -/

section LocalEval

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {A : C} [MonObj A] [IsCommMonObj A] [SpecialFrobeniusAlgebra A]

/-- The Frobenius-lifted evaluation morphism `M.Xᘁ ⊗ M.X ⟶ A` before descending to the
balanced tensor product `dualMod M ⊗_A M`. -/
noncomputable def localEvalRaw (M : Mod C A) : M.Xᘁ ⊗ M.X ⟶ A :=
  (ρ_ (M.Xᘁ ⊗ M.X)).inv ≫ (M.Xᘁ ⊗ M.X) ◁ SpecialFrobeniusAlgebra.copairing (A := A) ≫
    (α_ (M.Xᘁ ⊗ M.X) A A).inv ≫
    (((α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M ≫ ε_ M.X M.Xᘁ) ▷ A) ≫
    (λ_ A).hom

@[reassoc]
theorem localEvalRaw_comp_counit (M : Mod C A) :
    localEvalRaw M ≫ SpecialFrobeniusAlgebra.counit (A := A) = ε_ M.X M.Xᘁ := by
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  let εA := SpecialFrobeniusAlgebra.counit (A := A)
  let ψ : (M.Xᘁ ⊗ M.X) ⊗ A ⟶ 𝟙_ C :=
    (α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M ≫ ε_ M.X M.Xᘁ
  change ((ρ_ (M.Xᘁ ⊗ M.X)).inv ≫ (M.Xᘁ ⊗ M.X) ◁ c ≫
    (α_ (M.Xᘁ ⊗ M.X) A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom) ≫ εA = ε_ M.X M.Xᘁ
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, unitors_equal, ← whisker_exchange_assoc]
  have hcoh : (M.Xᘁ ⊗ M.X) ◁ c ≫ (α_ (M.Xᘁ ⊗ M.X) A A).inv ≫
      ((M.Xᘁ ⊗ M.X) ⊗ A) ◁ εA ≫ ψ ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom =
      (M.Xᘁ ⊗ M.X) ◁ (c ≫ A ◁ εA ≫ (ρ_ A).hom) ≫ ψ := by
    rw [rightUnitor_naturality, ← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    congr 2
    have htri : (α_ (M.Xᘁ ⊗ M.X) A (𝟙_ C)).inv ≫ (ρ_ ((M.Xᘁ ⊗ M.X) ⊗ A)).hom =
        (M.Xᘁ ⊗ M.X) ◁ (ρ_ A).hom := by
      monoidal
    rw [reassoc_of% htri]
  rw [hcoh, SpecialFrobeniusAlgebra.copairing_counit_right]
  dsimp only [ψ]
  have hunit : (ρ_ (M.Xᘁ ⊗ M.X)).inv ≫ (M.Xᘁ ⊗ M.X) ◁ η[A] ≫
      (α_ M.Xᘁ M.X A).hom =
      M.Xᘁ ◁ ((ρ_ M.X).inv ≫ M.X ◁ η[A]) := by
    rw [whiskerLeft_comp, associator_naturality_right, ← Category.assoc]
    congr 1
    monoidal
  rw [reassoc_of% hunit, ← whiskerLeft_comp_assoc, Category.assoc, modRightAct_unit,
    whiskerLeft_id, Category.id_comp]

theorem localEvalRaw_tensorπ_condition (M : Mod C A) :
    ((β_ A (dualMod M).X).inv ≫ γ[A, (dualMod M).X]) ▷ M.X ≫ localEvalRaw M =
      (α_ (dualMod M).X A M.X).hom ≫ (dualMod M).X ◁ γ[A, M.X] ≫ localEvalRaw M := by
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  let ψ : (M.Xᘁ ⊗ M.X) ⊗ A ⟶ 𝟙_ C :=
    (α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M ≫ ε_ M.X M.Xᘁ
  change ((β_ A M.Xᘁ).inv ≫ (β_ A M.Xᘁ).hom ≫ dualActRight M) ▷ M.X ≫
      ((ρ_ (M.Xᘁ ⊗ M.X)).inv ≫ (M.Xᘁ ⊗ M.X) ◁ c ≫
        (α_ (M.Xᘁ ⊗ M.X) A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom) =
    (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫
      ((ρ_ (M.Xᘁ ⊗ M.X)).inv ≫ (M.Xᘁ ⊗ M.X) ◁ c ≫
        (α_ (M.Xᘁ ⊗ M.X) A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom)
  rw [Iso.inv_hom_id_assoc]
  have push (f : (M.Xᘁ ⊗ A) ⊗ M.X ⟶ M.Xᘁ ⊗ M.X) :
      f ≫ ((ρ_ (M.Xᘁ ⊗ M.X)).inv ≫ (M.Xᘁ ⊗ M.X) ◁ c ≫
        (α_ (M.Xᘁ ⊗ M.X) A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom) =
      (ρ_ ((M.Xᘁ ⊗ A) ⊗ M.X)).inv ≫ ((M.Xᘁ ⊗ A) ⊗ M.X) ◁ c ≫
        (α_ ((M.Xᘁ ⊗ A) ⊗ M.X) A A).inv ≫ (f ▷ A ≫ ψ) ▷ A ≫ (λ_ A).hom := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  rw [← Category.assoc (α_ M.Xᘁ A M.X).hom, push, push]
  congr 4
  dsimp only [ψ]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    dualActRight_whiskerRight_eval]
  have h1 : (α_ (M.Xᘁ ⊗ A) M.X A).hom ≫ (M.Xᘁ ⊗ A) ◁ modRightAct M ≫
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] =
      (α_ M.Xᘁ A M.X).hom ▷ A ≫ (M.Xᘁ ◁ γ[A, M.X]) ▷ A ≫
        (α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M := by
    rw [associator_naturality_right_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, modLeft_right_act_comm, whiskerLeft_comp,
      whiskerLeft_comp]
    have hpent :
        (α_ (M.Xᘁ ⊗ A) M.X A).hom ≫ (α_ M.Xᘁ A (M.X ⊗ A)).hom ≫
          M.Xᘁ ◁ (α_ A M.X A).inv =
        (α_ M.Xᘁ A M.X).hom ▷ A ≫ (α_ M.Xᘁ (A ⊗ M.X) A).hom := by
      monoidal
    rw [reassoc_of% hpent]
    rfl
  rw [reassoc_of% h1, comp_whiskerRight_assoc]

theorem localEvalRaw_isModHom (M : Mod C A) :
    (α_ A M.Xᘁ M.X).inv ≫ γ[A, (dualMod M).X] ▷ M.X ≫ localEvalRaw M =
      A ◁ localEvalRaw M ≫ μ[A] := by
  let Z := M.Xᘁ ⊗ M.X
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  let ψ : Z ⊗ A ⟶ 𝟙_ C := (α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M ≫ ε_ M.X M.Xᘁ
  have hstep1 : (α_ A M.Xᘁ M.X).inv ≫ γ[A, (dualMod M).X] ▷ M.X ≫ localEvalRaw M =
      (β_ A Z).hom ≫ (α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M ≫ localEvalRaw M := by
    have ht : dualActRight M ▷ M.X ≫ localEvalRaw M =
        (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ γ[A, M.X] ≫ localEvalRaw M := by
      have h0 := localEvalRaw_tensorπ_condition M
      change ((β_ A M.Xᘁ).inv ≫ (β_ A M.Xᘁ).hom ≫ dualActRight M) ▷ M.X ≫ localEvalRaw M = _ at h0
      rwa [Iso.inv_hom_id_assoc] at h0
    change (α_ A M.Xᘁ M.X).inv ≫ ((β_ A M.Xᘁ).hom ≫ dualActRight M) ▷ M.X ≫ localEvalRaw M = _
    rw [comp_whiskerRight_assoc, ht, braiding_tensor_right_hom_assoc]
    simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, modRightAct, Iso.hom_inv_id_assoc]
  rw [hstep1]
  have hpsi_mul : (α_ Z A A).inv ≫ ((α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M) ▷ A ≫ ψ =
      Z ◁ μ[A] ≫ ψ := by
    dsimp only [ψ]
    rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
    have hpent : (α_ Z A A).inv ≫ (α_ M.Xᘁ M.X A).hom ▷ A ≫ (α_ M.Xᘁ (M.X ⊗ A) A).hom =
        (α_ M.Xᘁ M.X (A ⊗ A)).hom ≫ M.Xᘁ ◁ (α_ M.X A A).inv := by monoidal
    rw [reassoc_of% hpent, ← whiskerLeft_comp_assoc, modRightAct_assoc,
      whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
  have hR : A ◁ localEvalRaw M ≫ μ[A] =
      (β_ A Z).hom ≫ (ρ_ (Z ⊗ A)).inv ≫ (Z ⊗ A) ◁ c ≫ (α_ Z A (A ⊗ A)).hom ≫
        Z ◁ ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫
        (α_ Z A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom := by
    have hbr : A ◁ ψ ≫ (ρ_ A).hom = (β_ A (Z ⊗ A)).hom ≫ ψ ▷ A ≫ (λ_ A).hom := by
      have h := braiding_naturality_right A ψ
      rw [braiding_tensorUnit_right] at h
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (· ≫ (λ_ A).hom) h
    calc A ◁ localEvalRaw M ≫ μ[A]
        = (A ◁ (ρ_ Z).inv ≫ A ◁ Z ◁ c ≫ A ◁ (α_ Z A A).inv ≫ (α_ A (Z ⊗ A) A).inv) ≫
            (A ◁ ψ ≫ (ρ_ A).hom) ▷ A ≫ μ[A] := by
          change A ◁ ((ρ_ Z).inv ≫ Z ◁ c ≫ (α_ Z A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom) ≫ μ[A] = _
          simp only [whiskerLeft_comp, Category.assoc]
          have htri : A ◁ (λ_ A).hom = (α_ A (𝟙_ C) A).inv ≫ (ρ_ A).hom ▷ A := by monoidal
          rw [reassoc_of% htri, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
      _ = (A ◁ (ρ_ Z).inv ≫ A ◁ Z ◁ c ≫ A ◁ (α_ Z A A).inv ≫ (α_ A (Z ⊗ A) A).inv) ≫
            ((β_ A (Z ⊗ A)).hom ▷ A ≫ (ψ ▷ A) ▷ A ≫ (λ_ A).hom ▷ A) ≫ μ[A] := by
          rw [hbr]; simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
          rw [braiding_tensor_right_hom A Z A]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          have hmove1 : (λ_ A).hom ▷ A ≫ μ[A] = (α_ (𝟙_ C) A A).hom ≫ (λ_ (A ⊗ A)).hom ≫ μ[A] := by
            monoidal
          rw [hmove1, ← leftUnitor_naturality, associator_naturality_left_assoc,
            ← whisker_exchange_assoc]
          have hmove2 : A ◁ (ρ_ Z).inv ≫ A ◁ Z ◁ c ≫ A ◁ (α_ Z A A).inv ≫
              (α_ A (Z ⊗ A) A).inv ≫ (α_ A Z A).inv ▷ A ≫ ((β_ A Z).hom ▷ A) ▷ A =
              (β_ A Z).hom ≫ (ρ_ (Z ⊗ A)).inv ≫ (Z ⊗ A) ◁ c ≫ (α_ Z A (A ⊗ A)).hom ≫
                Z ◁ (α_ A A A).inv ≫ (α_ Z (A ⊗ A) A).inv ≫ (α_ Z A A).inv ▷ A := by
            have h1 : A ◁ (ρ_ Z).inv ≫ A ◁ Z ◁ c =
                (ρ_ (A ⊗ Z)).inv ≫ (A ⊗ Z) ◁ c ≫ (α_ A Z (A ⊗ A)).hom := by
              have ha : A ◁ (ρ_ Z).inv = (ρ_ (A ⊗ Z)).inv ≫ (α_ A Z (𝟙_ C)).hom := by monoidal
              rw [ha, Category.assoc, ← associator_naturality_right]
            have h2 : (α_ A Z (A ⊗ A)).hom ≫ A ◁ (α_ Z A A).inv ≫ (α_ A (Z ⊗ A) A).inv ≫
                (α_ A Z A).inv ▷ A = (α_ (A ⊗ Z) A A).inv := by monoidal
            have h3 : (α_ (Z ⊗ A) A A).inv = (α_ Z A (A ⊗ A)).hom ≫ Z ◁ (α_ A A A).inv ≫
                (α_ Z (A ⊗ A) A).inv ≫ (α_ Z A A).inv ▷ A := by monoidal
            rw [reassoc_of% h1, reassoc_of% h2, ← associator_inv_naturality_left,
              whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, h3]
          rw [reassoc_of% hmove2]
          congr 4
          have h4 : Z ◁ (α_ A A A).inv ≫ (α_ Z (A ⊗ A) A).inv ≫ (α_ Z A A).inv ▷ A ≫
              (α_ Z A A).hom ▷ A ≫ (Z ◁ (β_ A A).hom) ▷ A ≫ (α_ Z A A).inv ▷ A ≫
              (α_ (Z ⊗ A) A A).hom ≫ (Z ⊗ A) ◁ μ[A] =
              Z ◁ (α_ A A A).inv ≫ Z ◁ ((β_ A A).hom ▷ A) ≫ Z ◁ (α_ A A A).hom ≫
                Z ◁ (A ◁ μ[A]) ≫ (α_ Z A A).inv := by
            rw [← comp_whiskerRight_assoc (α_ Z A A).inv, Iso.inv_hom_id, id_whiskerRight,
              Category.id_comp, ← associator_inv_naturality_middle_assoc]
            have h5 : (α_ Z (A ⊗ A) A).inv ≫ (α_ Z A A).inv ▷ A ≫ (α_ (Z ⊗ A) A A).hom =
                Z ◁ (α_ A A A).hom ≫ (α_ Z A (A ⊗ A)).inv := by monoidal
            rw [reassoc_of% h5, ← associator_inv_naturality_right]
          rw [reassoc_of% h4]
  rw [hR]
  have hρ : (ρ_ (Z ⊗ A)).inv ≫ (α_ Z A (𝟙_ C)).hom = Z ◁ (ρ_ A).inv := by monoidal
  have hmid : (ρ_ (Z ⊗ A)).inv ≫ (Z ⊗ A) ◁ c ≫ (α_ Z A (A ⊗ A)).hom ≫
      Z ◁ ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) =
      Z ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A) := by
    rw [← frobenius_braided_copairing]
    simp only [whiskerLeft_comp]
    rw [associator_naturality_right_assoc, reassoc_of% hρ]
  have hL : (α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M ≫ localEvalRaw M =
      Z ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫
        (α_ Z A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom := by
    dsimp only [localEvalRaw]
    have hpush : ((α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M) ≫
        (ρ_ Z).inv ≫ Z ◁ c ≫ (α_ Z A A).inv ≫ ψ ▷ A ≫ (λ_ A).hom =
        (ρ_ (Z ⊗ A)).inv ≫ (Z ⊗ A) ◁ c ≫ (α_ (Z ⊗ A) A A).inv ≫
          (((α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M) ▷ A ≫ ψ) ▷ A ≫ (λ_ A).hom := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
    rw [← Category.assoc, hpush]
    have hpent : (α_ (Z ⊗ A) A A).inv = (α_ Z A (A ⊗ A)).hom ≫ Z ◁ (α_ A A A).inv ≫
        (α_ Z (A ⊗ A) A).inv ≫ (α_ Z A A).inv ▷ A := by monoidal
    have hrew : (α_ (Z ⊗ A) A A).inv ≫
        (((α_ M.Xᘁ M.X A).hom ≫ M.Xᘁ ◁ modRightAct M) ▷ A ≫ ψ) ▷ A =
        (α_ Z A (A ⊗ A)).hom ≫ Z ◁ (α_ A A A).inv ≫ Z ◁ (μ[A] ▷ A) ≫ (α_ Z A A).inv ≫ ψ ▷ A := by
      rw [hpent, Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, hpsi_mul,
        comp_whiskerRight, associator_inv_naturality_middle_assoc]
    rw [reassoc_of% hrew]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right_assoc, reassoc_of% hρ]
  rw [reassoc_of% hmid, ← hL]

variable [HasCoequalizers C]

/-- The evaluation morphism `dualMod M ⊗ M ⟶ 𝟙_ (Mod C A)` in `Mod C A`. -/
noncomputable def localEvalMod (M : Mod C A) : dualMod M ⊗ M ⟶ 𝟙_ (Mod C A) :=
  Mod.Hom.mk'
    (Mod.tensorDesc (M := dualMod M) (N := M)
      (localEvalRaw M : (dualMod M).X ⊗ M.X ⟶ A) (localEvalRaw_tensorπ_condition M))
    (by
      let g := Mod.tensorDesc (M := dualMod M) (N := M)
        (localEvalRaw M : (dualMod M).X ⊗ M.X ⟶ A) (localEvalRaw_tensorπ_condition M)
      have hπg : Mod.tensorπ (dualMod M) M ≫ g = localEvalRaw M :=
        Mod.tensorπ_tensorDesc (M := dualMod M) (N := M) _ _
      change γ[A, (dualMod M ⊗ M).X] ≫ g = A ◁ g ≫ μ[A]
      have _ : Epi (A ◁ Mod.tensorπ (dualMod M) M) := Functor.map_epi (tensorLeft A) _
      rw [← cancel_epi (A ◁ Mod.tensorπ (dualMod M) M),
        Mod.whiskerLeft_tensorπ_smul_assoc, hπg, ← whiskerLeft_comp_assoc, hπg]
      exact localEvalRaw_isModHom M)

/-- The evaluation morphism `localDual M ⊗ M ⟶ 𝟙_ (LocalMod A)` in `LocalMod A`. -/
noncomputable def localEval [TauCeti.PivotalCategory C] [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    localDual M ⊗ M ⟶ 𝟙_ (LocalMod A) :=
  ObjectProperty.homMk (localEvalMod M.obj)

@[reassoc (attr := simp)]
theorem tensorπ_localEval_hom [TauCeti.PivotalCategory C] [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    Mod.tensorπ (localDual M).obj M.obj ≫ (localEval M).hom.hom = localEvalRaw M.obj :=
  Mod.tensorπ_tensorDesc (M := dualMod M.obj) (N := M.obj) _ _

end LocalEval

/-! ### Coevaluation and Rigidity of `LocalMod A` -/

section LocalRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] [TauCeti.PivotalCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [SpecialFrobeniusAlgebra A]

/-- The `specialIso.inv`-scaled coevaluation generator `𝟙_ C ⟶ (M ⊗_A localDual M).X`. -/
private noncomputable def localCoevalGen [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    𝟙_ C ⟶ (M.obj ⊗ (localDual M).obj).X :=
  (SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫
    η_ M.obj.X M.obj.Xᘁ ≫ Mod.tensorπ M.obj (localDual M).obj

/-- The coevaluation morphism `𝟙_ (LocalMod A) ⟶ M ⊗ localDual M` in `LocalMod A`. -/
noncomputable def localCoeval [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    𝟙_ (LocalMod A) ⟶ M ⊗ localDual M :=
  ObjectProperty.homMk <| Mod.Hom.mk'
    ((ρ_ A).inv ≫ A ◁ localCoevalGen M ≫ γ[A, (M.obj ⊗ (localDual M).obj).X])
    (by
      let Y := (M.obj ⊗ (localDual M).obj).X
      change μ[A] ≫ (ρ_ A).inv ≫ A ◁ localCoevalGen M ≫ γ[A, Y] =
        A ◁ ((ρ_ A).inv ≫ A ◁ localCoevalGen M ≫ γ[A, Y]) ≫ γ[A, Y]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ModObj.mul_smul_self]
      simp only [whiskerLeft_comp, Category.assoc]
      have h1 : (ρ_ (A ⊗ A)).inv ≫ (α_ A A (𝟙_ C)).hom = A ◁ (ρ_ A).inv := by monoidal
      rw [associator_naturality_right_assoc, reassoc_of% h1])

private theorem one_comp_localCoeval_hom [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    η[A] ≫ (localCoeval M).hom.hom = localCoevalGen M := by
  let Y := (M.obj ⊗ (localDual M).obj).X
  change η[A] ≫ (ρ_ A).inv ≫ A ◁ localCoevalGen M ≫ γ[A, Y] = localCoevalGen M
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have h1 : (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ localCoevalGen M =
      localCoevalGen M ≫ (λ_ Y).inv := by
    rw [← unitors_inv_equal, leftUnitor_inv_naturality]
  rw [reassoc_of% h1]
  have hone := ModObj.one_smul (M := A) (X := Y)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
  rw [hone, Iso.inv_hom_id, Category.comp_id]

/-- First zig-zag identity for `ExactPairing M (localDual M)`. -/
theorem local_evaluation_coevaluation [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    localCoeval M ▷ M ≫ (α_ M (localDual M) M).hom ≫ M ◁ localEval M =
      (λ_ M).hom ≫ (ρ_ M).inv := by
  rw [← cancel_epi (λ_ M).inv, Iso.inv_hom_id_assoc, ← cancel_mono (ρ_ M).hom,
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id]
  apply ObjectProperty.hom_ext; apply Mod.hom_ext
  change (λ_ M.obj).inv.hom ≫ (localCoeval M ▷ M).hom.hom ≫
      (α_ M.obj (localDual M).obj M.obj).hom.hom ≫ (M ◁ localEval M).hom.hom ≫
      (ρ_ M.obj).hom.hom = 𝟙 M.obj.X
  have h1 : (λ_ M.obj).inv.hom ≫ (localCoeval M ▷ M).hom.hom =
      (λ_ M.obj.X).inv ≫ localCoevalGen M ▷ M.obj.X ≫
        Mod.tensorπ (M.obj ⊗ (localDual M).obj) M.obj := by
    let p : A ⊗ M.obj.X ⟶ (𝟙_ (Mod C A) ⊗ M.obj).X := Mod.tensorπ (𝟙_ (Mod C A)) M.obj
    let cM : A ⟶ (M.obj ⊗ (localDual M).obj).X := (localCoeval M).hom.hom
    have hcM : η[A] ≫ cM = localCoevalGen M := one_comp_localCoeval_hom M
    have hlu : (λ_ M.obj).inv.hom = (λ_ M.obj.X).inv ≫ η[A] ▷ M.obj.X ≫ p :=
      mod_leftUnitor_inv_hom M.obj
    have hpw : p ≫ (localCoeval M ▷ M).hom.hom =
        cM ▷ M.obj.X ≫ Mod.tensorπ (M.obj ⊗ (localDual M).obj) M.obj :=
      Mod.tensorπ_whiskerRight_hom (localCoeval M).hom M.obj
    rw [hlu, Category.assoc, Category.assoc, hpw, ← comp_whiskerRight_assoc, hcM]
  rw [reassoc_of% h1]
  let πMD : M.obj.X ⊗ M.obj.Xᘁ ⟶ (M.obj ⊗ (localDual M).obj).X :=
    Mod.tensorπ M.obj (localDual M).obj
  let πDM : M.obj.Xᘁ ⊗ M.obj.X ⟶ ((localDual M).obj ⊗ M.obj).X :=
    Mod.tensorπ (localDual M).obj M.obj
  let evM : ((localDual M).obj ⊗ M.obj).X ⟶ A := (localEval M).hom.hom
  let πMA : M.obj.X ⊗ A ⟶ (M.obj ⊗ 𝟙_ (Mod C A)).X := Mod.tensorπ M.obj (𝟙_ (Mod C A))
  let s := SpecialFrobeniusAlgebra.specialIso (A := A)
  have hgen : localCoevalGen M = s.inv ≫ η_ M.obj.X M.obj.Xᘁ ≫ πMD := rfl
  have hπa : πMD ▷ M.obj.X ≫ Mod.tensorπ (M.obj ⊗ (localDual M).obj) M.obj ≫
      (α_ M.obj (localDual M).obj M.obj).hom.hom =
      (α_ M.obj.X M.obj.Xᘁ M.obj.X).hom ≫ M.obj.X ◁ πDM ≫
        Mod.tensorπ M.obj ((localDual M).obj ⊗ M.obj) :=
    Mod.tensorπ_associator_hom_hom M.obj (localDual M).obj M.obj
  have hπl : Mod.tensorπ M.obj ((localDual M).obj ⊗ M.obj) ≫ (M ◁ localEval M).hom.hom =
      M.obj.X ◁ evM ≫ πMA :=
    Mod.tensorπ_whiskerLeft_hom M.obj (localEval M).hom
  have hπe : πDM ≫ evM = localEvalRaw M.obj := tensorπ_localEval_hom M
  have hπr : πMA ≫ (ρ_ M.obj).hom.hom = modRightAct M.obj :=
    Mod.tensorπ_rightUnitor_hom_hom M.obj
  rw [hgen, comp_whiskerRight_assoc, comp_whiskerRight_assoc, reassoc_of% hπa,
    reassoc_of% hπl, ← whiskerLeft_comp_assoc, hπe, hπr]
  let X := M.obj.X
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  have hmain : (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫
      X ◁ localEvalRaw M.obj ≫ modRightAct M.obj = (ρ_ X).inv ≫ X ◁ s.hom ≫ (ρ_ X).hom := by
    have hzig : (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫
        X ◁ localEvalRaw M.obj =
        (ρ_ X).inv ≫ X ◁ c ≫ (α_ X A A).inv ≫ modRightAct M.obj ▷ A := by
      have hexp : X ◁ localEvalRaw M.obj =
          X ◁ (ρ_ (Xᘁ ⊗ X)).inv ≫ X ◁ (Xᘁ ⊗ X) ◁ c ≫
          X ◁ (α_ (Xᘁ ⊗ X) A A).inv ≫
          X ◁ ((α_ Xᘁ X A).hom ≫ Xᘁ ◁ modRightAct M.obj ≫ ε_ X Xᘁ) ▷ A ≫
          X ◁ (λ_ A).hom := by
        dsimp only [localEvalRaw]
        rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp]
      rw [hexp]
      have h1 : X ◁ (ρ_ (Xᘁ ⊗ X)).inv ≫ X ◁ (Xᘁ ⊗ X) ◁ c ≫
          X ◁ (α_ (Xᘁ ⊗ X) A A).inv ≫
          X ◁ ((α_ Xᘁ X A).hom ≫ Xᘁ ◁ modRightAct M.obj ≫ ε_ X Xᘁ) ▷ A ≫
          X ◁ (λ_ A).hom =
          (ρ_ (X ⊗ (Xᘁ ⊗ X))).inv ≫ (X ⊗ (Xᘁ ⊗ X)) ◁ c ≫
            (α_ (X ⊗ (Xᘁ ⊗ X)) A A).inv ≫
            ((α_ X Xᘁ X).inv ▷ A ≫ (α_ (X ⊗ Xᘁ) X A).hom ≫
              (X ⊗ Xᘁ) ◁ modRightAct M.obj ≫ (α_ X Xᘁ X).hom ≫
              X ◁ ε_ X Xᘁ) ▷ A ≫ (α_ X (𝟙_ C) A).hom ≫ X ◁ (λ_ A).hom := by
        have hcoh1 : X ◁ (ρ_ (Xᘁ ⊗ X)).inv ≫ X ◁ (Xᘁ ⊗ X) ◁ c ≫
            X ◁ (α_ (Xᘁ ⊗ X) A A).inv =
            (ρ_ (X ⊗ (Xᘁ ⊗ X))).inv ≫ (X ⊗ (Xᘁ ⊗ X)) ◁ c ≫
              (α_ (X ⊗ (Xᘁ ⊗ X)) A A).inv ≫ (α_ X (Xᘁ ⊗ X) A).hom ▷ A ≫
              (α_ X ((Xᘁ ⊗ X) ⊗ A) A).hom := by
          have ha : X ◁ (ρ_ (Xᘁ ⊗ X)).inv =
              (ρ_ (X ⊗ (Xᘁ ⊗ X))).inv ≫ (α_ X (Xᘁ ⊗ X) (𝟙_ C)).hom := by monoidal
          rw [ha, Category.assoc, ← associator_naturality_right_assoc]
          congr 2
          monoidal
        rw [reassoc_of% hcoh1, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc]
        congr 4
        rw [whiskerLeft_comp, whiskerLeft_comp]
        have ha : (α_ X (Xᘁ ⊗ X) A).hom ≫ X ◁ (α_ Xᘁ X A).hom =
            (α_ X Xᘁ X).inv ▷ A ≫ (α_ (X ⊗ Xᘁ) X A).hom ≫
              (α_ X Xᘁ (X ⊗ A)).hom := by
          monoidal
        rw [reassoc_of% ha, ← associator_naturality_right_assoc]
      rw [h1]
      rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
        rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
        associator_inv_naturality_left_assoc, associator_inv_naturality_left_assoc]
      have hinner :
          (λ_ X).inv ▷ A ≫ (η_ X Xᘁ ▷ X) ▷ A ≫ (α_ X Xᘁ X).hom ▷ A ≫
            (α_ X Xᘁ X).inv ▷ A ≫ (α_ (X ⊗ Xᘁ) X A).hom ≫
            (X ⊗ Xᘁ) ◁ modRightAct M.obj ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ =
          modRightAct M.obj ≫ (ρ_ X).inv := by
        rw [← comp_whiskerRight_assoc (α_ X Xᘁ X).hom, Iso.hom_inv_id, id_whiskerRight,
          Category.id_comp, associator_naturality_left_assoc, ← whisker_exchange_assoc,
          ExactPairing.evaluation_coevaluation]
        have hlam : (λ_ X).inv ▷ A ≫ (α_ (𝟙_ C) X A).hom = (λ_ (X ⊗ A)).inv := by
          monoidal
        rw [reassoc_of% hlam, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
      have hpush : (λ_ X).inv ▷ A ▷ A ≫ (η_ X Xᘁ ▷ X) ▷ A ▷ A ≫
          (α_ X Xᘁ X).hom ▷ A ▷ A ≫
          ((α_ X Xᘁ X).inv ▷ A ≫ (α_ (X ⊗ Xᘁ) X A).hom ≫
            (X ⊗ Xᘁ) ◁ modRightAct M.obj ≫ (α_ X Xᘁ X).hom ≫
            X ◁ ε_ X Xᘁ) ▷ A ≫
          (α_ X (𝟙_ C) A).hom ≫ X ◁ (λ_ A).hom = modRightAct M.obj ▷ A := by
        rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
          Category.assoc, Category.assoc, hinner, comp_whiskerRight_assoc]
        have hunit : (ρ_ X).inv ▷ A ≫ (α_ X (𝟙_ C) A).hom ≫ X ◁ (λ_ A).hom =
            𝟙 (X ⊗ A) := by
          monoidal
        rw [hunit, Category.comp_id]
      rw [hpush]
    rw [reassoc_of% hzig, modRightAct_assoc, ← whiskerLeft_comp_assoc,
      SpecialFrobeniusAlgebra.copairing_mul, whiskerLeft_comp_assoc]
    calc (ρ_ X).inv ≫ X ◁ s.hom ≫ X ◁ η[A] ≫ modRightAct M.obj
        = ((ρ_ X).inv ≫ X ◁ s.hom ≫ (ρ_ X).hom) ≫
            ((ρ_ X).inv ≫ X ◁ η[A] ≫ modRightAct M.obj) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (ρ_ X).inv ≫ X ◁ s.hom ≫ (ρ_ X).hom := by
          rw [modRightAct_unit, Category.comp_id]
  calc (λ_ X).inv ≫ s.inv ▷ X ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫
        X ◁ localEvalRaw M.obj ≫ modRightAct M.obj
      = ((λ_ X).inv ≫ s.inv ▷ X ≫ (λ_ X).hom) ≫
          ((λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫
            X ◁ localEvalRaw M.obj ≫ modRightAct M.obj) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = ((λ_ X).inv ≫ s.inv ▷ X ≫ (λ_ X).hom) ≫
          ((λ_ X).inv ≫ s.hom ▷ X ≫ (λ_ X).hom) := by
        rw [hmain, unitEnd_right_eq_left s.hom X]
    _ = (λ_ X).inv ≫ (s.inv ≫ s.hom) ▷ X ≫ (λ_ X).hom := by
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = 𝟙 X := by
        rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- Second zig-zag identity for `ExactPairing M (localDual M)`. -/
theorem local_coevaluation_evaluation [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    localDual M ◁ localCoeval M ≫ (α_ (localDual M) M (localDual M)).inv ≫
        localEval M ▷ localDual M =
      (ρ_ (localDual M)).hom ≫ (λ_ (localDual M)).inv := by
  rw [← cancel_epi (ρ_ (localDual M)).inv, Iso.inv_hom_id_assoc,
    ← cancel_mono (λ_ (localDual M)).hom, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id]
  apply ObjectProperty.hom_ext; apply Mod.hom_ext
  let cMod : 𝟙_ (Mod C A) ⟶ M.obj ⊗ (localDual M).obj := (localCoeval M).hom
  let aM := (α_ (localDual M).obj M.obj (localDual M).obj).inv.hom
  let πDMD : M.obj.Xᘁ ⊗ (M.obj ⊗ (localDual M).obj).X ⟶
      ((localDual M).obj ⊗ M.obj ⊗ (localDual M).obj).X :=
    Mod.tensorπ (localDual M).obj (M.obj ⊗ (localDual M).obj)
  change (ρ_ (localDual M).obj).inv.hom ≫ ((localDual M).obj ◁ cMod).hom ≫
      aM ≫ ((localEval M).hom ▷ (localDual M).obj).hom ≫
      (λ_ (localDual M).obj).hom.hom = 𝟙 M.obj.Xᘁ
  have h1 : (ρ_ (localDual M).obj).inv.hom ≫ ((localDual M).obj ◁ cMod).hom =
      (ρ_ M.obj.Xᘁ).inv ≫ M.obj.Xᘁ ◁ localCoevalGen M ≫ πDMD := by
    let πDA : M.obj.Xᘁ ⊗ A ⟶ ((localDual M).obj ⊗ 𝟙_ (Mod C A)).X :=
      Mod.tensorπ (localDual M).obj (𝟙_ (Mod C A))
    let cH : A ⟶ (M.obj ⊗ (localDual M).obj).X := cMod.hom
    have hpw : πDA ≫ ((localDual M).obj ◁ cMod).hom = M.obj.Xᘁ ◁ cH ≫ πDMD :=
      Mod.tensorπ_whiskerLeft_hom (localDual M).obj cMod
    have hcM : η[A] ≫ cH = localCoevalGen M := one_comp_localCoeval_hom M
    have hru : ((ρ_ (localDual M).obj).inv.hom : M.obj.Xᘁ ⟶ _) =
        (ρ_ M.obj.Xᘁ).inv ≫ M.obj.Xᘁ ◁ η[A] ≫ πDA := mod_rightUnitor_inv_hom (localDual M).obj
    exact (congrArg (· ≫ ((localDual M).obj ◁ cMod).hom) hru).trans
      (by
        change ((ρ_ M.obj.Xᘁ).inv ≫ M.obj.Xᘁ ◁ η[A] ≫ πDA) ≫ ((localDual M).obj ◁ cMod).hom = _
        rw [Category.assoc, Category.assoc, hpw, ← whiskerLeft_comp_assoc, hcM])
  let D := (localDual M).obj
  let πMD : M.obj.X ⊗ M.obj.Xᘁ ⟶ (M.obj ⊗ D).X := Mod.tensorπ M.obj D
  let πDM : M.obj.Xᘁ ⊗ M.obj.X ⟶ (D ⊗ M.obj).X := Mod.tensorπ D M.obj
  let evM : (D ⊗ M.obj).X ⟶ A := (localEval M).hom.hom
  let lamM : (𝟙_ (Mod C A) ⊗ D).X ⟶ M.obj.Xᘁ := (λ_ D).hom.hom
  let πAM : A ⊗ M.obj.Xᘁ ⟶ (𝟙_ (Mod C A) ⊗ D).X := Mod.tensorπ (𝟙_ (Mod C A)) D
  let πDMD2 : (D ⊗ M.obj).X ⊗ M.obj.Xᘁ ⟶ ((D ⊗ M.obj) ⊗ D).X := Mod.tensorπ (D ⊗ M.obj) D
  let s := SpecialFrobeniusAlgebra.specialIso (A := A)
  have hgen : localCoevalGen M = s.inv ≫ η_ M.obj.X M.obj.Xᘁ ≫ πMD := rfl
  have hπa : M.obj.Xᘁ ◁ πMD ≫ πDMD ≫ aM =
      (α_ M.obj.Xᘁ M.obj.X M.obj.Xᘁ).inv ≫ πDM ▷ M.obj.Xᘁ ≫ πDMD2 :=
    Mod.tensorπ_associator_inv_hom (localDual M).obj M.obj (localDual M).obj
  have hπr : πDMD2 ≫ ((localEval M).hom ▷ (localDual M).obj).hom = evM ▷ M.obj.Xᘁ ≫ πAM :=
    Mod.tensorπ_whiskerRight_hom (localEval M).hom (localDual M).obj
  let γD : A ⊗ M.obj.Xᘁ ⟶ M.obj.Xᘁ := γ[A, (localDual M).obj.X]
  have hπe : πDM ≫ evM = localEvalRaw M.obj := tensorπ_localEval_hom M
  have hπl : πAM ≫ lamM = γD := Mod.tensorπ_leftUnitor_hom_hom (localDual M).obj
  rw [reassoc_of% h1]
  change ((ρ_ M.obj.Xᘁ).inv ≫ M.obj.Xᘁ ◁ localCoevalGen M ≫ πDMD) ≫
      aM ≫ ((localEval M).hom ▷ (localDual M).obj).hom ≫ lamM = 𝟙 M.obj.Xᘁ
  rw [hgen, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, reassoc_of% hπa, reassoc_of% hπr,
    ← comp_whiskerRight_assoc, hπe, hπl]
  let X := M.obj.X; let Z := Xᘁ ⊗ X; let W := Xᘁ ⊗ A
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  let ψ : Z ⊗ A ⟶ 𝟙_ C := (α_ Xᘁ X A).hom ≫ Xᘁ ◁ modRightAct M.obj ≫ ε_ X Xᘁ
  have hslide : localEvalRaw M.obj ▷ Xᘁ ≫ (β_ A Xᘁ).hom =
      (ρ_ (Z ⊗ Xᘁ)).inv ≫ (Z ⊗ Xᘁ) ◁ c ≫ (α_ (Z ⊗ Xᘁ) A A).inv ≫
        ((α_ Z Xᘁ A).hom ≫ Z ◁ (β_ A Xᘁ).inv ≫ (α_ Z A Xᘁ).inv ≫ ψ ▷ Xᘁ ≫ (λ_ Xᘁ).hom) ▷ A := by
    have hexp : localEvalRaw M.obj ▷ Xᘁ ≫ (β_ A Xᘁ).hom =
        (ρ_ Z).inv ▷ Xᘁ ≫ (Z ◁ c) ▷ Xᘁ ≫ (α_ Z A A).inv ▷ Xᘁ ≫ (ψ ▷ A) ▷ Xᘁ ≫
        (λ_ A).hom ▷ Xᘁ ≫ (β_ A Xᘁ).hom := by
      dsimp only [localEvalRaw, Z, c, ψ]
      rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        comp_whiskerRight_assoc]
    have hmove : (ψ ▷ A) ▷ Xᘁ ≫ (λ_ A).hom ▷ Xᘁ ≫ (β_ A Xᘁ).hom =
        (α_ (Z ⊗ A) A Xᘁ).hom ≫ (Z ⊗ A) ◁ (β_ A Xᘁ).hom ≫ (α_ (Z ⊗ A) Xᘁ A).inv ≫
          (ψ ▷ Xᘁ) ▷ A ≫ (λ_ Xᘁ).hom ▷ A := by
      have hlam : (λ_ A).hom ▷ Xᘁ ≫ (β_ A Xᘁ).hom =
          (α_ (𝟙_ C) A Xᘁ).hom ≫ (𝟙_ C) ◁ (β_ A Xᘁ).hom ≫ (α_ (𝟙_ C) Xᘁ A).inv ≫
            (λ_ Xᘁ).hom ▷ A := by
        have h1 : (λ_ A).hom ▷ Xᘁ = (α_ (𝟙_ C) A Xᘁ).hom ≫ (λ_ (A ⊗ Xᘁ)).hom := by monoidal
        have h2 : (α_ (𝟙_ C) Xᘁ A).inv ≫ (λ_ Xᘁ).hom ▷ A = (λ_ (Xᘁ ⊗ A)).hom := by monoidal
        rw [h1, Category.assoc, ← leftUnitor_naturality, ← h2]
      rw [hlam, associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc]
    have hcop : (Z ◁ c) ▷ Xᘁ ≫ (α_ Z A A).inv ▷ Xᘁ ≫ (α_ (Z ⊗ A) A Xᘁ).hom ≫
        (Z ⊗ A) ◁ (β_ A Xᘁ).hom = (α_ Z (𝟙_ C) Xᘁ).hom ≫
          Z ◁ (c ▷ Xᘁ ≫ (α_ A A Xᘁ).hom ≫ A ◁ (β_ A Xᘁ).hom) ≫ (α_ Z A (Xᘁ ⊗ A)).inv := by
      rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc]
      have h1 : (α_ Z (A ⊗ A) Xᘁ).hom ≫ Z ◁ (α_ A A Xᘁ).hom =
          (α_ Z A A).inv ▷ Xᘁ ≫ (α_ (Z ⊗ A) A Xᘁ).hom ≫ (α_ Z A (A ⊗ Xᘁ)).hom := by monoidal
      rw [reassoc_of% h1, ← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    have hunit1 : (ρ_ Z).inv ▷ Xᘁ ≫ (α_ Z (𝟙_ C) Xᘁ).hom ≫ Z ◁ (λ_ Xᘁ).hom ≫ Z ◁ (ρ_ Xᘁ).inv =
        (ρ_ (Z ⊗ Xᘁ)).inv ≫ (α_ Z Xᘁ (𝟙_ C)).hom := by monoidal
    have hcoh : (α_ Z Xᘁ (A ⊗ A)).hom ≫ Z ◁ (α_ Xᘁ A A).inv ≫ Z ◁ ((β_ A Xᘁ).inv ▷ A) ≫
        Z ◁ (α_ A Xᘁ A).hom ≫ (α_ Z A (Xᘁ ⊗ A)).inv ≫ (α_ (Z ⊗ A) Xᘁ A).inv ≫
        (ψ ▷ Xᘁ) ▷ A ≫ (λ_ Xᘁ).hom ▷ A = (α_ (Z ⊗ Xᘁ) A A).inv ≫
          ((α_ Z Xᘁ A).hom ≫ Z ◁ (β_ A Xᘁ).inv ≫ (α_ Z A Xᘁ).inv ≫ ψ ▷ Xᘁ ≫ (λ_ Xᘁ).hom) ▷ A := by
      simp only [comp_whiskerRight]
      have h2 : (α_ Z Xᘁ (A ⊗ A)).hom ≫ Z ◁ (α_ Xᘁ A A).inv =
          (α_ (Z ⊗ Xᘁ) A A).inv ≫ (α_ Z Xᘁ A).hom ▷ A ≫ (α_ Z (Xᘁ ⊗ A) A).hom := by monoidal
      have h3 : (α_ Z (A ⊗ Xᘁ) A).hom ≫ Z ◁ (α_ A Xᘁ A).hom ≫ (α_ Z A (Xᘁ ⊗ A)).inv ≫
          (α_ (Z ⊗ A) Xᘁ A).inv = (α_ Z A Xᘁ).inv ▷ A := by monoidal
      rw [reassoc_of% h2, ← associator_naturality_middle_assoc, reassoc_of% h3]
    rw [hexp, hmove, reassoc_of% hcop,
      TauCeti.whiskerRight_comp_whiskerLeft_braiding (Z := Xᘁ) (g := c)]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hunit1, ← associator_naturality_right_assoc, hcoh]
  let g : Xᘁ ⟶ Z ⊗ Xᘁ := (ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv
  have hdual : g ▷ A ≫ (α_ Z Xᘁ A).hom ≫ Z ◁ (β_ A Xᘁ).inv ≫ (α_ Z A Xᘁ).inv ≫
      ψ ▷ Xᘁ ≫ (λ_ Xᘁ).hom = dualActRight M.obj := by
    have hcup : η_ X Xᘁ ▷ A ≫ (α_ X Xᘁ A).hom ≫ X ◁ (β_ A Xᘁ).inv ≫ (α_ X A Xᘁ).inv ≫
        (β_ A X).inv ▷ Xᘁ ≫ (α_ A X Xᘁ).hom = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η_ X Xᘁ := by
      rw [← braiding_inv_tensor_right, braiding_inv_naturality_left]
      have hbr : (β_ A (𝟙_ C)).inv = (λ_ A).hom ≫ (ρ_ A).inv := by
        rw [← cancel_epi (β_ A (𝟙_ C)).hom, Iso.hom_inv_id, braiding_tensorUnit_right]; simp
      rw [hbr, Category.assoc]
    have hsimp : g ▷ A ≫ (α_ Z Xᘁ A).hom ≫ Z ◁ (β_ A Xᘁ).inv ≫ (α_ Z A Xᘁ).inv ≫
        ψ ▷ Xᘁ ≫ (λ_ Xᘁ).hom = (ρ_ W).inv ≫ W ◁ η_ X Xᘁ ≫ (α_ W X Xᘁ).inv ≫
          ((α_ Xᘁ A X).hom ≫ Xᘁ ◁ γ[A, X] ≫ ε_ X Xᘁ) ▷ Xᘁ ≫ (λ_ Xᘁ).hom := by
      dsimp only [g, ψ, modRightAct, Z, W]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      have hstep : (Xᘁ ◁ η_ X Xᘁ) ▷ A ≫ (α_ Xᘁ X Xᘁ).inv ▷ A ≫ (α_ (Xᘁ ⊗ X) Xᘁ A).hom ≫
          (Xᘁ ⊗ X) ◁ (β_ A Xᘁ).inv ≫ (α_ (Xᘁ ⊗ X) A Xᘁ).inv ≫ (α_ Xᘁ X A).hom ▷ Xᘁ ≫
          (Xᘁ ◁ (β_ A X).inv) ▷ Xᘁ = (α_ Xᘁ (𝟙_ C) A).hom ≫
            Xᘁ ◁ (η_ X Xᘁ ▷ A ≫ (α_ X Xᘁ A).hom ≫ X ◁ (β_ A Xᘁ).inv ≫ (α_ X A Xᘁ).inv ≫
              (β_ A X).inv ▷ Xᘁ ≫ (α_ A X Xᘁ).hom) ≫
            (α_ Xᘁ A (X ⊗ Xᘁ)).inv ≫ (α_ (Xᘁ ⊗ A) X Xᘁ).inv ≫ (α_ Xᘁ A X).hom ▷ Xᘁ := by
        simp only [whiskerLeft_comp, Category.assoc]
        have hp1 : (α_ Xᘁ (X ⊗ Xᘁ) A).hom ≫ Xᘁ ◁ (α_ X Xᘁ A).hom =
            (α_ Xᘁ X Xᘁ).inv ▷ A ≫ (α_ (Xᘁ ⊗ X) Xᘁ A).hom ≫ (α_ Xᘁ X (Xᘁ ⊗ A)).hom := by monoidal
        have hp2 : (α_ Xᘁ X (A ⊗ Xᘁ)).hom ≫ Xᘁ ◁ (α_ X A Xᘁ).inv =
            (α_ (Xᘁ ⊗ X) A Xᘁ).inv ≫ (α_ Xᘁ X A).hom ▷ Xᘁ ≫ (α_ Xᘁ (X ⊗ A) Xᘁ).hom := by monoidal
        have hp3 : (α_ Xᘁ (A ⊗ X) Xᘁ).hom ≫ Xᘁ ◁ (α_ A X Xᘁ).hom ≫ (α_ Xᘁ A (X ⊗ Xᘁ)).inv ≫
            (α_ (Xᘁ ⊗ A) X Xᘁ).inv ≫ (α_ Xᘁ A X).hom ▷ Xᘁ = 𝟙 _ := by monoidal
        rw [← associator_naturality_middle_assoc, reassoc_of% hp1,
          ← associator_naturality_right_assoc, reassoc_of% hp2,
          ← associator_naturality_middle_assoc, hp3, Category.comp_id]
      rw [reassoc_of% hstep, hcup]
      simp only [whiskerLeft_comp, Category.assoc]
      have hunit2 : (ρ_ Xᘁ).inv ▷ A ≫ (α_ Xᘁ (𝟙_ C) A).hom ≫ Xᘁ ◁ (λ_ A).hom ≫ Xᘁ ◁ (ρ_ A).inv =
          (ρ_ (Xᘁ ⊗ A)).inv ≫ (α_ Xᘁ A (𝟙_ C)).hom := by monoidal
      rw [reassoc_of% hunit2, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc]
    rw [hsimp]
    apply ExactPairing.rightHom_ext (X := X)
    rw [dualActRight_whiskerRight_eval]
    let k : W ⊗ X ⟶ 𝟙_ C := (α_ Xᘁ A X).hom ≫ Xᘁ ◁ γ[A, X] ≫ ε_ X Xᘁ
    change ((ρ_ W).inv ≫ W ◁ η_ X Xᘁ ≫ (α_ W X Xᘁ).inv ≫ k ▷ Xᘁ ≫ (λ_ Xᘁ).hom) ▷ X ≫ ε_ X Xᘁ = k
    simp only [comp_whiskerRight, Category.assoc]
    have hlam : (λ_ Xᘁ).hom ▷ X ≫ ε_ X Xᘁ =
        (α_ (𝟙_ C) Xᘁ X).hom ≫ 𝟙_ C ◁ ε_ X Xᘁ ≫ (λ_ (𝟙_ C)).hom := by
      rw [leftUnitor_naturality]
      have h1 : (λ_ Xᘁ).hom ▷ X = (α_ (𝟙_ C) Xᘁ X).hom ≫ (λ_ (Xᘁ ⊗ X)).hom := by monoidal
      rw [h1, Category.assoc]
    rw [hlam, associator_naturality_left_assoc, ← whisker_exchange_assoc]
    have hzig2 : (ρ_ W).inv ▷ X ≫ (W ◁ η_ X Xᘁ) ▷ X ≫ (α_ W X Xᘁ).inv ▷ X ≫
        (α_ (W ⊗ X) Xᘁ X).hom ≫ (W ⊗ X) ◁ ε_ X Xᘁ ≫ (ρ_ (W ⊗ X)).hom = 𝟙 (W ⊗ X) := by
      have hcore : (ρ_ W).inv ▷ X ≫ (α_ W (𝟙_ C) X).hom = W ◁ (λ_ X).inv := by monoidal
      calc (ρ_ W).inv ▷ X ≫ (W ◁ η_ X Xᘁ) ▷ X ≫ (α_ W X Xᘁ).inv ▷ X ≫
            (α_ (W ⊗ X) Xᘁ X).hom ≫ (W ⊗ X) ◁ ε_ X Xᘁ ≫ (ρ_ (W ⊗ X)).hom
          = W ◁ ((λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ) ≫
              (α_ W X (𝟙_ C)).inv ≫ (ρ_ (W ⊗ X)).hom := by
            simp only [whiskerLeft_comp, Category.assoc]
            rw [← reassoc_of% hcore, ← associator_naturality_middle_assoc]
            have ha2 : (α_ W (X ⊗ Xᘁ) X).hom ≫ W ◁ (α_ X Xᘁ X).hom =
                (α_ W X Xᘁ).inv ▷ X ≫ (α_ (W ⊗ X) Xᘁ X).hom ≫ (α_ W X (Xᘁ ⊗ X)).hom := by monoidal
            rw [reassoc_of% ha2, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc]
        _ = W ◁ (ρ_ X).inv ≫ (α_ W X (𝟙_ C)).inv ≫ (ρ_ (W ⊗ X)).hom := by
            rw [ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]
        _ = 𝟙 (W ⊗ X) := by monoidal
    have hunit_k : (ρ_ (W ⊗ X)).hom ≫ k = k ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_naturality, unitors_equal]
    rw [← hunit_k, reassoc_of% hzig2]
  have hmain : (ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ localEvalRaw M.obj ▷ Xᘁ ≫ γD =
      (ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.hom ≫ (ρ_ Xᘁ).hom := by
    have hmain' : g ≫ localEvalRaw M.obj ▷ Xᘁ ≫ (β_ A Xᘁ).hom ≫ dualActRight M.obj =
        (ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.hom ≫ (ρ_ Xᘁ).hom := by
      rw [reassoc_of% hslide, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hdual,
        dualActRight_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        SpecialFrobeniusAlgebra.copairing_mul, whiskerLeft_comp_assoc]
      calc (ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.hom ≫ Xᘁ ◁ η[A] ≫ dualActRight M.obj
          = ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.hom ≫ (ρ_ Xᘁ).hom) ≫
              ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ η[A] ≫ dualActRight M.obj) := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = (ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.hom ≫ (ρ_ Xᘁ).hom := by rw [dualActRight_unit, Category.comp_id]
    have hγD : γD = (β_ A Xᘁ).hom ≫ dualActRight M.obj := rfl
    rw [hγD]
    simpa only [g, Category.assoc] using hmain'
  calc (ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫
        localEvalRaw M.obj ▷ Xᘁ ≫ γD
      = ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.inv ≫ (ρ_ Xᘁ).hom) ≫
          ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ localEvalRaw M.obj ▷ Xᘁ ≫ γD) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.inv ≫ (ρ_ Xᘁ).hom) ≫ ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ s.hom ≫ (ρ_ Xᘁ).hom) := by
        rw [hmain]
    _ = (ρ_ Xᘁ).inv ≫ Xᘁ ◁ (s.inv ≫ s.hom) ≫ (ρ_ Xᘁ).hom := by
        simp only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
    _ = 𝟙 Xᘁ := by rw [Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- The exact pairing witnessing `localDual M` as the right dual of `M` in `LocalMod A`. -/
@[instance_reducible]
noncomputable def localExactPairing [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    ExactPairing M (localDual M) where
  coevaluation' := localCoeval M
  evaluation' := localEval M
  coevaluation_evaluation' := local_coevaluation_evaluation M
  evaluation_coevaluation' := local_evaluation_coevaluation M

/-- Right dual of a local module `M` in `LocalMod A`. -/
noncomputable scoped instance localModHasRightDual [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    HasRightDual M := { rightDual := localDual M, exact := localExactPairing M }

/-- Left dual of a local module `M` in `LocalMod A`. -/
noncomputable scoped instance localModHasLeftDual [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    HasLeftDual M :=
  { leftDual := localDual M
    exact := @BraidedCategory.exactPairing_swap (LocalMod A) _ _ _ M _ (localExactPairing M) }

/-- Rigidity of `LocalMod A` when `pivTwist A = 𝟙 A` and `pivTwist` commutes with right duals. -/
noncomputable scoped instance localModRigidCategory [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] :
    RigidCategory (LocalMod A) where

end LocalRigid

/-! ### Balanced, Ribbon, Pivotal, and Spherical Structures on `LocalMod A` -/

section LocalBalanced

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] {A : C} [MonObj A] [IsCommMonObj A]

/-- Lift any balanced structure on `C` with `θ_A = 𝟙 A` to `LocalMod A`. This is intentionally
not an instance so it can be applied both to `balancedOfBraidedPivotal C` (for pivotal/spherical
structure) and to the ambient `[TauCeti.BalancedCategory C]` without typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def liftBalancedLocal [TauCeti.BalancedCategory C]
    (hA : TauCeti.BalancedCategory.twist.hom.app A = 𝟙 A) :
    TauCeti.BalancedCategory (LocalMod A) where
  twist := NatIso.ofComponents
    (fun M ↦
      { hom := ObjectProperty.homMk <| Mod.Hom.mk'
          (TauCeti.BalancedCategory.twist.hom.app M.obj.X)
          ((isLocal_iff_isModHom_twist hA M.obj).mp M.property)
        inv := ObjectProperty.homMk <| Mod.Hom.mk'
          (TauCeti.BalancedCategory.twist.inv.app M.obj.X)
          (by
            have hhom := (isLocal_iff_isModHom_twist hA M.obj).mp M.property
            have h1 := congrArg (fun g ↦ A ◁ TauCeti.BalancedCategory.twist.inv.app M.obj.X ≫
              g ≫ TauCeti.BalancedCategory.twist.inv.app M.obj.X) hhom.symm
            simp only [Category.assoc, ← whiskerLeft_comp_assoc,
              TauCeti.BalancedCategory.twist.inv_hom_id_app,
              TauCeti.BalancedCategory.twist.hom_inv_id_app,
              Functor.id_obj, whiskerLeft_id, Category.id_comp, Category.comp_id] at h1
            exact h1)
        hom_inv_id := by
          apply ObjectProperty.hom_ext; apply Mod.hom_ext
          exact TauCeti.BalancedCategory.twist.hom_inv_id_app M.obj.X
        inv_hom_id := by
          apply ObjectProperty.hom_ext; apply Mod.hom_ext
          exact TauCeti.BalancedCategory.twist.inv_hom_id_app M.obj.X })
    (fun {M N} f ↦ by
      apply ObjectProperty.hom_ext; apply Mod.hom_ext
      exact TauCeti.BalancedCategory.twist.hom.naturality f.hom.hom)
  twist_tensor M N := by
    apply ObjectProperty.hom_ext; apply Mod.hom_ext; apply Mod.tensor_hom_ext
    have hnat := TauCeti.BalancedCategory.twist.hom.naturality (Mod.tensorπ M.obj N.obj)
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    let fM : M.obj ⟶ M.obj := Mod.Hom.mk'
      (TauCeti.BalancedCategory.twist.hom.app M.obj.X)
      ((isLocal_iff_isModHom_twist hA M.obj).mp M.property)
    let fN : N.obj ⟶ N.obj := Mod.Hom.mk'
      (TauCeti.BalancedCategory.twist.hom.app N.obj.X)
      ((isLocal_iff_isModHom_twist hA N.obj).mp N.property)
    change Mod.tensorπ M.obj N.obj ≫ TauCeti.BalancedCategory.twist.hom.app (M.obj ⊗ N.obj).X =
      Mod.tensorπ M.obj N.obj ≫ (fM ⊗ₘ fN).hom ≫
        (β_ M N).hom.hom.hom ≫ (β_ N M).hom.hom.hom
    rw [hnat, TauCeti.BalancedCategory.twist_tensor,
      Mod.tensorπ_tensorHom_hom_assoc, Category.assoc, Category.assoc,
      tensorπ_local_braiding_hom_hom_assoc, tensorπ_local_braiding_hom_hom]
    rfl

/-- Balanced structure on `LocalMod A` lifted from an ambient balanced structure on `C`. -/
noncomputable scoped instance localModBalanced [TauCeti.BalancedCategory C]
    [Fact (TauCeti.BalancedCategory.twist.hom.app A = 𝟙 A)] :
    TauCeti.BalancedCategory (LocalMod A) :=
  liftBalancedLocal Fact.out

@[simp]
theorem localModBalanced_twist_hom_app_hom [TauCeti.BalancedCategory C]
    [Fact (TauCeti.BalancedCategory.twist.hom.app A = 𝟙 A)] (M : LocalMod A) :
    (TauCeti.BalancedCategory.twist.hom.app M).hom.hom =
      TauCeti.BalancedCategory.twist.hom.app M.obj.X := rfl

end LocalBalanced

section LocalPivotalRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] [TauCeti.PivotalCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [SpecialFrobeniusAlgebra A]

/-- Lift any ribbon structure on `C` with `θ_A = 𝟙 A` to `LocalMod A`. -/
theorem liftRibbonLocal [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
    (hA : TauCeti.BalancedCategory.twist.hom.app A = 𝟙 A) :
    @TauCeti.RibbonCategory (LocalMod A) _ _ _ _ (liftBalancedLocal hA) := by
  let _ := liftBalancedLocal hA
  constructor
  intro M
  let tM : M ⟶ M := TauCeti.BalancedCategory.twist.hom.app M
  let tD : Mᘁ ⟶ Mᘁ := TauCeti.BalancedCategory.twist.hom.app Mᘁ
  change tD = tMᘁ
  apply ExactPairing.rightHom_ext (X := M)
  rw [rightAdjointMate_comp_evaluation]
  apply ObjectProperty.hom_ext; apply Mod.hom_ext; apply Mod.tensor_hom_ext
  let tDMod : (localDual M).obj ⟶ (localDual M).obj := tD.hom
  let tDX : M.obj.Xᘁ ⟶ M.obj.Xᘁ := tDMod.hom
  let πDM : M.obj.Xᘁ ⊗ M.obj.X ⟶ ((localDual M).obj ⊗ M.obj).X :=
    Mod.tensorπ (localDual M).obj M.obj
  let evM : ((localDual M).obj ⊗ M.obj).X ⟶ A := (localEval M).hom.hom
  have hπr : πDM ≫ (tDMod ▷ M.obj).hom = tDX ▷ M.obj.X ≫ πDM :=
    Mod.tensorπ_whiskerRight_hom tDMod M.obj
  have hπl : πDM ≫ ((localDual M).obj ◁ tM.hom).hom =
      M.obj.Xᘁ ◁ tM.hom.hom ≫ πDM :=
    Mod.tensorπ_whiskerLeft_hom (localDual M).obj tM.hom
  have hπe : πDM ≫ evM = localEvalRaw M.obj := tensorπ_localEval_hom M
  change πDM ≫ (tDMod ▷ M.obj).hom ≫ evM =
      πDM ≫ ((localDual M).obj ◁ tM.hom).hom ≫ evM
  rw [reassoc_of% hπr, reassoc_of% hπl, hπe]
  let X := M.obj.X
  let c := SpecialFrobeniusAlgebra.copairing (A := A)
  let ψ : (Xᘁ ⊗ X) ⊗ A ⟶ 𝟙_ C :=
    (α_ Xᘁ X A).hom ≫ Xᘁ ◁ modRightAct M.obj ≫ ε_ X Xᘁ
  let θ (Y : C) : Y ⟶ Y := TauCeti.BalancedCategory.twist.hom.app Y
  have hpush (f : Xᘁ ⊗ X ⟶ Xᘁ ⊗ X) :
      f ≫ localEvalRaw M.obj =
        (ρ_ (Xᘁ ⊗ X)).inv ≫ (Xᘁ ⊗ X) ◁ c ≫ (α_ (Xᘁ ⊗ X) A A).inv ≫
          (f ▷ A ≫ ψ) ▷ A ≫ (λ_ A).hom := by
    dsimp only [localEvalRaw]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  change (θ Xᘁ ▷ X) ≫ localEvalRaw M.obj = (Xᘁ ◁ θ X) ≫ localEvalRaw M.obj
  rw [hpush, hpush]
  congr 5
  dsimp only [ψ]
  have hmod : γ[A, X] ≫ θ X = A ◁ θ X ≫ γ[A, X] :=
    (isLocal_iff_isModHom_twist hA M.obj).mp M.property
  have hrmod : modRightAct M.obj ≫ θ X = θ X ▷ A ≫ modRightAct M.obj := by
    dsimp only [modRightAct]
    rw [Category.assoc, hmod, ← braiding_inv_naturality_left_assoc]
  have htd : θ Xᘁ = (θ X)ᘁ := TauCeti.RibbonCategory.twist_rightDual X
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    htd, rightAdjointMate_comp_evaluation,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    hrmod]

/-- The auxiliary balanced structure on `LocalMod A` coming from `pivTwist`. -/
@[instance_reducible]
noncomputable def pivTwistBalancedLocal [Fact (pivTwist A = 𝟙 A)] :
    TauCeti.BalancedCategory (LocalMod A) := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact liftBalancedLocal (A := A) (Fact.out : pivTwist A = 𝟙 A)

/-- `pivTwistBalancedLocal` is a ribbon structure on `LocalMod A`. -/
theorem pivTwistRibbonLocal [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] :
    @TauCeti.RibbonCategory (LocalMod A) _ _ _ _ (pivTwistBalancedLocal (A := A)) := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  have _ : TauCeti.RibbonCategory C := ⟨Fact.out⟩
  exact liftRibbonLocal (A := A) (Fact.out : pivTwist A = 𝟙 A)

/-- Pivotal structure on `LocalMod A` induced by `pivTwistBalancedLocal`. -/
noncomputable scoped instance localModPivotal [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] :
    TauCeti.PivotalCategory (LocalMod A) :=
  @TauCeti.pivotalOfBalanced (LocalMod A) _ _ _ _ (pivTwistBalancedLocal (A := A))

/-- Spherical structure on `LocalMod A` induced by `pivTwistRibbonLocal`. -/
scoped instance localModSpherical [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] :
    TauCeti.SphericalCategory (LocalMod A) :=
  @TauCeti.sphericalCategory_pivotalOfBalanced (LocalMod A) _ _ _ _
    (pivTwistBalancedLocal (A := A)) (pivTwistRibbonLocal (A := A))

/-- Ribbon structure on `LocalMod A` lifted from an ambient ribbon structure on `C`. -/
scoped instance localModRibbon [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] [TauCeti.BalancedCategory C]
    [TauCeti.RibbonCategory C] [Fact (TauCeti.BalancedCategory.twist.hom.app A = 𝟙 A)] :
    TauCeti.RibbonCategory (LocalMod A) :=
  liftRibbonLocal Fact.out

end LocalPivotalRibbon

/-! ### Trace, Quantum Dimension, and Free-Module Hopf Link Formulas -/

section FreeModuleTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] {A : C} [MonObj A] [IsCommMonObj A]

/-- The canonical isomorphism `M.X ⊗ Y ≅ (M ⊗_A F(Y)).X` in `C` for a module `M` and object
`Y`. -/
noncomputable def tensorFreeIso (M : Mod C A) (Y : C) :
    M.X ⊗ Y ≅ (M ⊗ (TauCeti.freeMod A).obj Y).X where
  hom := M.X ◁ TauCeti.freeModι A Y ≫ Mod.tensorπ M ((TauCeti.freeMod A).obj Y)
  inv := Mod.tensorDesc ((α_ M.X A Y).inv ≫ modRightAct M ▷ Y) (by
    change modRightAct M ▷ (A ⊗ Y) ≫ (α_ M.X A Y).inv ≫ modRightAct M ▷ Y =
      (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ ((TauCeti.freeMod A).obj Y).mod.smul ≫
        (α_ M.X A Y).inv ≫ modRightAct M ▷ Y
    rw [TauCeti.freeMod_smul]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, ← modRightAct_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    have hpent : (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ (α_ A A Y).inv ≫
        (α_ M.X (A ⊗ A) Y).inv ≫ (α_ M.X A A).inv ▷ Y = (α_ (M.X ⊗ A) A Y).inv := by
      monoidal
    rw [reassoc_of% hpent])
  hom_inv_id := by
    rw [Category.assoc, Mod.tensorπ_tensorDesc, TauCeti.freeModι_def]
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight]
    have h1 : M.X ◁ (λ_ Y).inv ≫ (α_ M.X (𝟙_ C) Y).inv = (ρ_ M.X).inv ▷ Y := by monoidal
    rw [reassoc_of% h1, ← comp_whiskerRight, modRightAct_unit, id_whiskerRight]
  inv_hom_id := by
    apply Mod.tensor_hom_ext
    rw [Mod.tensorπ_tensorDesc_assoc, Category.comp_id]
    have hcond : modRightAct M ▷ (A ⊗ Y) ≫ Mod.tensorπ M ((TauCeti.freeMod A).obj Y) =
        (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ ((TauCeti.freeMod A).obj Y).mod.smul ≫
          Mod.tensorπ M ((TauCeti.freeMod A).obj Y) :=
      Mod.tensorπ_condition M ((TauCeti.freeMod A).obj Y)
    have hact : M.X ◁ (A ◁ TauCeti.freeModι A Y) ≫
        M.X ◁ ((TauCeti.freeMod A).obj Y).mod.smul = 𝟙 (M.X ⊗ (A ⊗ Y)) := by
      rw [← whiskerLeft_comp]
      have hfree : A ◁ TauCeti.freeModι A Y ≫ ((TauCeti.freeMod A).obj Y).mod.smul =
          𝟙 (A ⊗ Y) := by
        rw [TauCeti.freeModι_def, TauCeti.freeMod_smul]
        rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight]
        have h1 : A ◁ (λ_ Y).inv ≫ (α_ A (𝟙_ C) Y).inv = (ρ_ A).inv ▷ Y := by monoidal
        rw [reassoc_of% h1, ← comp_whiskerRight, MonObj.mul_one, Iso.inv_hom_id, id_whiskerRight]
      rw [hfree, whiskerLeft_id]
    change ((α_ M.X A Y).inv ≫ modRightAct M ▷ Y) ≫
      (M.X ◁ TauCeti.freeModι A Y ≫ Mod.tensorπ M ((TauCeti.freeMod A).obj Y)) = _
    rw [Category.assoc]
    calc (α_ M.X A Y).inv ≫ modRightAct M ▷ Y ≫
          M.X ◁ TauCeti.freeModι A Y ≫ Mod.tensorπ M ((TauCeti.freeMod A).obj Y)
        = (α_ M.X A Y).inv ≫ (M.X ⊗ A) ◁ TauCeti.freeModι A Y ≫
            modRightAct M ▷ (A ⊗ Y) ≫ Mod.tensorπ M ((TauCeti.freeMod A).obj Y) := by
          rw [whisker_exchange_assoc]
      _ = (α_ M.X A Y).inv ≫ (M.X ⊗ A) ◁ TauCeti.freeModι A Y ≫
            (α_ M.X A (A ⊗ Y)).hom ≫ M.X ◁ ((TauCeti.freeMod A).obj Y).mod.smul ≫
            Mod.tensorπ M ((TauCeti.freeMod A).obj Y) := by
          rw [hcond]
      _ = M.X ◁ (A ◁ TauCeti.freeModι A Y) ≫
            M.X ◁ ((TauCeti.freeMod A).obj Y).mod.smul ≫
            Mod.tensorπ M ((TauCeti.freeMod A).obj Y) := by
          rw [← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]
      _ = Mod.tensorπ M ((TauCeti.freeMod A).obj Y) := by
          rw [reassoc_of% hact]

/-- The double braiding of a local module `M` with a local free module `F(Y)` is conjugate under
`tensorFreeIso` to the ambient double braiding `(β_ M.X Y).hom ≫ (β_ Y M.X).hom`. -/
theorem tensorFreeIso_conj_doubleBraiding (M : LocalMod A) (Y : C)
    (hFY : isLocal A ((TauCeti.freeMod A).obj Y)) :
    (tensorFreeIso M.obj Y).hom ≫
      (((β_ M ⟨(TauCeti.freeMod A).obj Y, hFY⟩).hom ≫
        (β_ ⟨(TauCeti.freeMod A).obj Y, hFY⟩ M).hom).hom.hom) ≫
      (tensorFreeIso M.obj Y).inv =
    (β_ M.obj.X Y).hom ≫ (β_ Y M.obj.X).hom := by
  let FY : LocalMod A := ⟨(TauCeti.freeMod A).obj Y, hFY⟩
  simp only [ObjectProperty.FullSubcategory.comp_hom, Mod.comp_hom', Category.assoc]
  have hhom : (tensorFreeIso M.obj Y).hom =
      M.obj.X ◁ TauCeti.freeModι A Y ≫ Mod.tensorπ M.obj FY.obj := rfl
  rw [hhom, Category.assoc, tensorπ_local_braiding_hom_hom_assoc,
    tensorπ_local_braiding_hom_hom_assoc, braiding_naturality_right_assoc,
    braiding_naturality_left_assoc]
  have hback : M.obj.X ◁ TauCeti.freeModι A Y ≫ Mod.tensorπ M.obj FY.obj ≫
      (tensorFreeIso M.obj Y).inv = 𝟙 (M.obj.X ⊗ Y) :=
    (Category.assoc _ _ _).symm.trans (tensorFreeIso M.obj Y).hom_inv_id
  rw [hback, Category.comp_id]

end FreeModuleTensor

section TraceReduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [SpecialFrobeniusAlgebra A]

/-- The categorical trace of an endomorphism in `LocalMod A`, evaluated through `η[A]` and `ε_A`,
equals `specialIso.inv ≫ TauCeti.trace f.hom.hom`. -/
theorem unit_comp_localTrace_comp_counit [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] {M : LocalMod A} (f : M ⟶ M) :
    η[A] ≫ (TauCeti.trace f).hom.hom ≫ SpecialFrobeniusAlgebra.counit (A := A) =
      (SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫ TauCeti.trace f.hom.hom := by
  rw [TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace]
  have htrL : TauCeti.rightTrace f =
      η_ M Mᘁ ≫ f ▷ Mᘁ ≫ (pivTwistBalancedLocal (A := A)).twist.hom.app M ▷ Mᘁ ≫
        (β_ M Mᘁ).hom ≫ ε_ M Mᘁ :=
    @TauCeti.rightTrace_pivotalOfBalanced (LocalMod A) _ _ _ _
      (pivTwistBalancedLocal (A := A)) M f
  have htrC : TauCeti.rightTrace f.hom.hom =
      η_ M.obj.X M.obj.Xᘁ ≫ f.hom.hom ▷ M.obj.Xᘁ ≫ pivTwist M.obj.X ▷ M.obj.Xᘁ ≫
        (β_ M.obj.X M.obj.Xᘁ).hom ≫ ε_ M.obj.X M.obj.Xᘁ := by
    let _ := TauCeti.balancedOfBraidedPivotal C
    have h := TauCeti.rightTrace_pivotalOfBalanced (C := C) f.hom.hom
    rw [TauCeti.pivotalOfBalanced_balancedOfBraidedPivotal] at h
    exact h
  rw [htrL, htrC]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Mod.comp_hom']
  let twM : M ⟶ M := (pivTwistBalancedLocal (A := A)).twist.hom.app M
  have htw : twM.hom.hom = pivTwist M.obj.X := rfl
  let cM : A ⟶ (M.obj ⊗ (localDual M).obj).X := (localCoeval M).hom.hom
  let πMD : M.obj.X ⊗ M.obj.Xᘁ ⟶ (M.obj ⊗ (localDual M).obj).X :=
    Mod.tensorπ M.obj (localDual M).obj
  let bM : (M.obj ⊗ (localDual M).obj).X ⟶ ((localDual M).obj ⊗ M.obj).X :=
    (β_ M (localDual M)).hom.hom.hom
  let evM : ((localDual M).obj ⊗ M.obj).X ⟶ A := (localEval M).hom.hom
  let g1 : (M.obj ⊗ (localDual M).obj).X ⟶ A :=
    (f.hom ▷ (localDual M).obj).hom ≫ (twM.hom ▷ (localDual M).obj).hom ≫ bM ≫ evM
  change η[A] ≫ (cM ≫ g1) ≫ SpecialFrobeniusAlgebra.counit (A := A) = _
  have hcM : η[A] ≫ cM = (SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫
      η_ M.obj.X M.obj.Xᘁ ≫ πMD :=
    one_comp_localCoeval_hom M
  rw [Category.assoc cM, ← Category.assoc η[A], hcM, Category.assoc, Category.assoc]
  have hπg' : Mod.tensorπ M.obj (localDual M).obj ≫ g1 =
      f.hom.hom ▷ (localDual M).obj.X ≫ pivTwist M.obj.X ▷ (localDual M).obj.X ≫
        (β_ M.obj.X (localDual M).obj.X).hom ≫ localEvalRaw M.obj := by
    have hb : Mod.tensorπ M.obj (localDual M).obj ≫ bM =
        (β_ M.obj.X (localDual M).obj.X).hom ≫ Mod.tensorπ (localDual M).obj M.obj :=
      tensorπ_local_braiding_hom_hom M (localDual M)
    have hev : Mod.tensorπ (localDual M).obj M.obj ≫ evM = localEvalRaw M.obj :=
      tensorπ_localEval_hom M
    dsimp only [g1]
    rw [Mod.tensorπ_whiskerRight_hom_assoc, Mod.tensorπ_whiskerRight_hom_assoc,
      reassoc_of% hb, hev, htw]
  have hπg : πMD ≫ g1 =
      f.hom.hom ▷ M.obj.Xᘁ ≫ pivTwist M.obj.X ▷ M.obj.Xᘁ ≫
        (β_ M.obj.X M.obj.Xᘁ).hom ≫ localEvalRaw M.obj := hπg'
  rw [← Category.assoc πMD, hπg, Category.assoc, Category.assoc, Category.assoc,
    localEvalRaw_comp_counit]

/-- `𝕜`-linear scalar form of `unit_comp_localTrace_comp_counit` when `specialIso.hom = β • 𝟙`. -/
theorem unit_comp_localTrace_comp_counit_smul {𝕜 : Type w} [CommSemiring 𝕜]
    [Preadditive C] [Linear 𝕜 C] [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (β : 𝕜ˣ)
    (hβ : (SpecialFrobeniusAlgebra.specialIso (A := A)).hom = (β : 𝕜) • 𝟙 (𝟙_ C))
    {M : LocalMod A} (f : M ⟶ M) :
    η[A] ≫ (TauCeti.trace f).hom.hom ≫ SpecialFrobeniusAlgebra.counit (A := A) =
      (↑β⁻¹ : 𝕜) • TauCeti.trace f.hom.hom := by
  rw [unit_comp_localTrace_comp_counit, specialIso_inv_eq_smul β hβ, Linear.smul_comp,
    Category.id_comp]

/-- The quantum dimension in `LocalMod A` scales the ambient quantum dimension by
`specialIso.inv`. -/
theorem unit_comp_localQuantumDim_comp_counit [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (M : LocalMod A) :
    η[A] ≫ (TauCeti.quantumDim M).hom.hom ≫ SpecialFrobeniusAlgebra.counit (A := A) =
      (SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫ TauCeti.quantumDim M.obj.X := by
  rw [← TauCeti.trace_id, ← TauCeti.trace_id]; exact unit_comp_localTrace_comp_counit (𝟙 M)

/-- `𝕜`-linear scalar form of `unit_comp_localQuantumDim_comp_counit`:
`η[A] ≫ dim_{LocalMod A}(M) ≫ ε_A = β⁻¹ • dim_C(M.X)`. -/
theorem unit_comp_localQuantumDim_comp_counit_smul {𝕜 : Type w} [CommSemiring 𝕜]
    [Preadditive C] [Linear 𝕜 C] [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (β : 𝕜ˣ)
    (hβ : (SpecialFrobeniusAlgebra.specialIso (A := A)).hom = (β : 𝕜) • 𝟙 (𝟙_ C))
    (M : LocalMod A) :
    η[A] ≫ (TauCeti.quantumDim M).hom.hom ≫ SpecialFrobeniusAlgebra.counit (A := A) =
      (↑β⁻¹ : 𝕜) • TauCeti.quantumDim M.obj.X := by
  rw [unit_comp_localQuantumDim_comp_counit, specialIso_inv_eq_smul β hβ, Linear.smul_comp,
    Category.id_comp]

/-- The Hopf link in `LocalMod A` between a local module `M` and a local free module `F(Y)`
reduces to `specialIso.inv` times the ambient Hopf link `hopfLink M.obj.X Y`. -/
theorem unit_comp_hopfLink_freeMod_comp_counit [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
    (M : LocalMod A) (Y : C) (hFY : isLocal A ((TauCeti.freeMod A).obj Y)) :
    η[A] ≫ (hopfLink M ⟨(TauCeti.freeMod A).obj Y, hFY⟩).hom.hom ≫
        SpecialFrobeniusAlgebra.counit (A := A) =
      (SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫ hopfLink M.obj.X Y := by
  rw [hopfLink_def, hopfLink_def, unit_comp_localTrace_comp_counit]; congr 1
  rw [← tensorFreeIso_conj_doubleBraiding M Y hFY]
  exact (TauCeti.trace_conj (tensorFreeIso M.obj Y).symm _).symm

/-- `𝕜`-linear scalar form of `unit_comp_hopfLink_freeMod_comp_counit`:
`η[A] ≫ hopfLink(M, F(Y)) ≫ ε_A = β⁻¹ • hopfLink(M.X, Y)`. -/
theorem unit_comp_hopfLink_freeMod_comp_counit_smul {𝕜 : Type w} [CommSemiring 𝕜]
    [Preadditive C] [Linear 𝕜 C] [Fact (pivTwist A = 𝟙 A)]
    [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)] (β : 𝕜ˣ)
    (hβ : (SpecialFrobeniusAlgebra.specialIso (A := A)).hom = (β : 𝕜) • 𝟙 (𝟙_ C))
    (M : LocalMod A) (Y : C) (hFY : isLocal A ((TauCeti.freeMod A).obj Y)) :
    η[A] ≫ (hopfLink M ⟨(TauCeti.freeMod A).obj Y, hFY⟩).hom.hom ≫
        SpecialFrobeniusAlgebra.counit (A := A) =
      (↑β⁻¹ : 𝕜) • hopfLink M.obj.X Y := by
  rw [unit_comp_hopfLink_freeMod_comp_counit, specialIso_inv_eq_smul β hβ, Linear.smul_comp,
    Category.id_comp]

end TraceReduction

/-! ### Braided Spherical Character Law -/

section CharacterLaw

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RigidCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D]

/-- The endomorphism of `Y` obtained by taking the left partial trace over `X` of the double
braiding `(β_ X Y).hom ≫ (β_ Y X).hom`. -/
noncomputable def doubleBraidEnd (X Y : D) : Y ⟶ Y :=
  (λ_ Y).inv ≫ @ExactPairing.coevaluation D _ _ Xᘁ X (TauCeti.pivotalExactPairing X) ▷ Y ≫
    (α_ Xᘁ X Y).hom ≫ Xᘁ ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
    (α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom

theorem trace_doubleBraidEnd (X Y : D) :
    TauCeti.trace (doubleBraidEnd X Y) = hopfLink X Y := by
  rw [hopfLink_def, TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace]
  exact (TauCeti.leftTrace_tensorObj ((β_ X Y).hom ≫ (β_ Y X).hom)).symm

/-- Over any algebraically closed field `𝕜`, for a simple object `Y` with finite-dimensional
endomorphisms, the double-braiding endomorphism `doubleBraidEnd X Y` is a scalar multiple of
`𝟙 Y`, and consequently `hopfLink (X ⊗ Z) Y` factors through `hopfLink X Y` and `hopfLink Z Y`. -/
theorem hopfLink_tensor_left_mul_qdim (𝕜 : Type w) [Field 𝕜] [IsAlgClosed 𝕜]
    [Preadditive D] [Linear 𝕜 D] [HasKernels D] [MonoidalPreadditive D] [MonoidalLinear 𝕜 D]
    [Simple (𝟙_ D)] [FiniteDimensional 𝕜 (𝟙_ D ⟶ 𝟙_ D)]
    (X Z Y : D) [Simple Y] [FiniteDimensional 𝕜 (Y ⟶ Y)] :
    TauCeti.endAlgEquivOfSimple 𝕜 (𝟙_ D) (End.of (hopfLink (X ⊗ Z) Y)) *
        TauCeti.endAlgEquivOfSimple 𝕜 (𝟙_ D) (End.of (TauCeti.quantumDim Y)) =
      TauCeti.endAlgEquivOfSimple 𝕜 (𝟙_ D) (End.of (hopfLink X Y)) *
        TauCeti.endAlgEquivOfSimple 𝕜 (𝟙_ D) (End.of (hopfLink Z Y)) := by
  let c : 𝕜 := TauCeti.endAlgEquivOfSimple 𝕜 Y (End.of (doubleBraidEnd X Y))
  have hc : doubleBraidEnd X Y = c • 𝟙 Y :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := 𝕜) (End.of (doubleBraidEnd X Y))).symm
  have htr : hopfLink X Y = c • TauCeti.quantumDim Y := by
    rw [← trace_doubleBraidEnd, hc, TauCeti.trace_smul, TauCeti.trace_id]
  have htr_eq : TauCeti.endAlgEquivOfSimple 𝕜 (𝟙_ D) (End.of (hopfLink X Y)) =
      c * TauCeti.endAlgEquivOfSimple 𝕜 (𝟙_ D) (End.of (TauCeti.quantumDim Y)) := by
    rw [htr, End.of_smul, map_smul, smul_eq_mul]
  have hten : hopfLink (X ⊗ Z) Y = c • hopfLink Z Y := by
    rw [hopfLink_def, hopfLink_def, TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace]
    have hconj : (α_ X Z Y).inv ≫ (β_ (X ⊗ Z) Y).hom ≫ (β_ Y (X ⊗ Z)).hom ≫ (α_ X Z Y).hom =
        X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫
          ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom := by
      rw [braiding_tensor_left_hom_assoc, braiding_tensor_right_hom_assoc]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]
    rw [← TauCeti.leftTrace_conj (α_ X Z Y)]; simp only [Category.assoc]
    rw [hconj, TauCeti.leftTrace_tensorObj]
    have hpart : (λ_ (Z ⊗ Y)).inv ≫
        @ExactPairing.coevaluation D _ _ Xᘁ X (TauCeti.pivotalExactPairing X) ▷ (Z ⊗ Y) ≫
        (α_ Xᘁ X (Z ⊗ Y)).hom ≫ Xᘁ ◁ (X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫
          ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom) ≫
        (α_ Xᘁ X (Z ⊗ Y)).inv ≫ ε_ X Xᘁ ▷ (Z ⊗ Y) ≫ (λ_ (Z ⊗ Y)).hom =
        (β_ Z Y).hom ≫ doubleBraidEnd X Y ▷ Z ≫ (β_ Y Z).hom := by
      let co := @ExactPairing.coevaluation D _ _ Xᘁ X (TauCeti.pivotalExactPairing X)
      let db := (β_ X Y).hom ≫ (β_ Y X).hom
      dsimp only [doubleBraidEnd]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      have hleft : (λ_ (Z ⊗ Y)).inv ≫ co ▷ (Z ⊗ Y) ≫ (α_ Xᘁ X (Z ⊗ Y)).hom ≫
          Xᘁ ◁ (X ◁ (β_ Z Y).hom) =
          (β_ Z Y).hom ≫ (λ_ (Y ⊗ Z)).inv ≫ co ▷ (Y ⊗ Z) ≫ (α_ Xᘁ X (Y ⊗ Z)).hom := by
        rw [← associator_naturality_right, ← whisker_exchange_assoc,
          leftUnitor_inv_naturality_assoc]
      have hright : Xᘁ ◁ (X ◁ (β_ Y Z).hom) ≫ (α_ Xᘁ X (Z ⊗ Y)).inv ≫
          ε_ X Xᘁ ▷ (Z ⊗ Y) ≫ (λ_ (Z ⊗ Y)).hom =
          (α_ Xᘁ X (Y ⊗ Z)).inv ≫ ε_ X Xᘁ ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom ≫ (β_ Y Z).hom := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
      rw [reassoc_of% hleft, hright]; congr 1
      have hmid : (λ_ (Y ⊗ Z)).inv ≫ co ▷ (Y ⊗ Z) ≫ (α_ Xᘁ X (Y ⊗ Z)).hom ≫
          Xᘁ ◁ (α_ X Y Z).inv ≫ Xᘁ ◁ (db ▷ Z) ≫ Xᘁ ◁ (α_ X Y Z).hom ≫
          (α_ Xᘁ X (Y ⊗ Z)).inv ≫ ε_ X Xᘁ ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom =
          (λ_ Y).inv ▷ Z ≫ (co ▷ Y) ▷ Z ≫ (α_ Xᘁ X Y).hom ▷ Z ≫ (Xᘁ ◁ db) ▷ Z ≫
            (α_ Xᘁ X Y).inv ▷ Z ≫ (ε_ X Xᘁ ▷ Y) ▷ Z ≫ (λ_ Y).hom ▷ Z := by
        have hp1 : (λ_ (Y ⊗ Z)).inv ≫ co ▷ (Y ⊗ Z) ≫ (α_ Xᘁ X (Y ⊗ Z)).hom ≫
            Xᘁ ◁ (α_ X Y Z).inv = (λ_ Y).inv ▷ Z ≫ (co ▷ Y) ▷ Z ≫
              (α_ Xᘁ X Y).hom ▷ Z ≫ (α_ Xᘁ (X ⊗ Y) Z).hom := by
          have h1 : (λ_ (Y ⊗ Z)).inv = (λ_ Y).inv ▷ Z ≫ (α_ (𝟙_ D) Y Z).hom := by monoidal
          rw [h1, Category.assoc, ← associator_naturality_left_assoc]; congr 2; monoidal
        have hp3 : (α_ Xᘁ (X ⊗ Y) Z).hom ≫ Xᘁ ◁ (α_ X Y Z).hom ≫
            (α_ Xᘁ X (Y ⊗ Z)).inv ≫ ε_ X Xᘁ ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom =
            (α_ Xᘁ X Y).inv ▷ Z ≫ (ε_ X Xᘁ ▷ Y) ▷ Z ≫ (λ_ Y).hom ▷ Z := by
          have h2 : (α_ Xᘁ (X ⊗ Y) Z).hom ≫ Xᘁ ◁ (α_ X Y Z).hom ≫ (α_ Xᘁ X (Y ⊗ Z)).inv =
              (α_ Xᘁ X Y).inv ▷ Z ≫ (α_ (Xᘁ ⊗ X) Y Z).hom := by monoidal
          rw [reassoc_of% h2, ← associator_naturality_left_assoc]; congr 2; monoidal
        rw [reassoc_of% hp1, ← associator_naturality_middle_assoc, hp3]
      simp only [db, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hmid
      rw [reassoc_of% hmid]
    rw [hpart, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, TauCeti.leftTrace_smul]
  rw [hten, End.of_smul, map_smul, smul_eq_mul, htr_eq]; ring

end CharacterLaw

end PaperLib.CategoryTheory.DyslecticCondensation
