/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.BraidedModCategory
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicAlgebra
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicDeEquiv
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicModFree
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicModPivotal
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Cyclic Galois Action, Fourier Decomposition, and Pullback Subcategories

Given `d : CyclicBosonAlgebra C` in a complex braided fusion category `C` with positive spherical
pivotal structure (`leftDim X = FPdim(X) • 𝟙`), this module constructs the cyclic Galois action
on `Mod C d.algebra` via `Mod.comap (d.cyclicAut ζ hζ).hom`, proves the Fourier decomposition
`⨁_{j < d.q} τ_j(M) ≅ freeMod d.algebra M.X`, and shows that any `τ`-invariant fusion
subcategory `E ⊆ Mod C d.algebra` pulls back to a fusion subcategory `pullbackSubcat d E ⊆ C`
of global Frobenius–Perron dimension `d.q * FPdim(E)`.

## Main declarations

* `PaperLib.CategoryTheory.CyclicBosonAlgebra.comapUnitIso`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.comapTensorIso`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.comapDualIso`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.comapSubcat`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.isFusionSubcategory_comapSubcat`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.frobeniusPerronGlobalDim_comapSubcat`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.primRoot`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.primRoot_pow`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.primRoot_pow_q`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.freeModForgetIso`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.pullbackSubcat`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.isFusionSubcategory_pullbackSubcat`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.frobeniusPerronGlobalDim_pullbackSubcat`

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10], §§4.2, 6.2 (DOI `10.1007/s00029-010-0017-z`).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Math. Surveys Monogr. 205,
  AMS (2015)][EGNO15], §§8.23–8.24 (ISBN `978-1-4704-2024-6`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory
open scoped MonObj ModObj
open TauCeti

namespace PaperLib.CategoryTheory.CyclicBosonAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] [RigidCategory C]

/-! ### Part 1: Cyclic Galois action `Mod.comap (d.cyclicAut ζ hζ).hom` -/

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
private lemma cyclicAut_inv_eq (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1) :
    (d.cyclicAut ζ hζ).inv = (d.cyclicAut ζ⁻¹ (by rw [inv_pow, hζ, inv_one])).hom := by
  let _ := Abelian.hasFiniteBiproducts (C := C)
  apply biproduct.hom_ext'
  intro k
  have hinv : ζ ^ (d.q - 1) = ζ⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel d.hq, hζ])).symm
  rw [d.ι_cyclicAut_inv ζ hζ k, d.ι_cyclicAut_hom ζ⁻¹ _ k, hinv]

omit [RigidCategory C] in
/-- The inverse of `d.cyclicAut ζ hζ` is a monoid homomorphism. -/
theorem isMonHom_cyclicAut_inv (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1) :
    let _ := d.monObj
    IsMonHom (d.cyclicAut ζ hζ).inv := by
  dsimp only
  let _ := d.monObj
  rw [d.cyclicAut_inv_eq ζ hζ]
  exact d.isMonHom_cyclicAut ζ⁻¹ (by rw [inv_pow, hζ, inv_one])

/-- Restriction of scalars along a monoid isomorphism preserves the monoidal unit. -/
def comapUnitIso (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := d.isMonHom_cyclicAut ζ hζ
    𝟙_ (Mod C d.algebra) ≅ (Mod.comap (d.cyclicAut ζ hζ).hom).obj (𝟙_ (Mod C d.algebra)) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let α := d.cyclicAut ζ hζ
  { hom := Mod.Hom.mk' (A := d.algebra) (M := 𝟙_ (Mod C d.algebra))
      (N := (Mod.comap α.hom).obj (𝟙_ (Mod C d.algebra))) α.hom (by
        change μ[d.algebra] ≫ α.hom = d.algebra ◁ α.hom ≫ α.hom ▷ d.algebra ≫ μ[d.algebra]
        rw [whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc]
        exact IsMonHom.mul_hom (f := α.hom))
    inv := Mod.Hom.mk' (A := d.algebra) (M := (Mod.comap α.hom).obj (𝟙_ (Mod C d.algebra)))
      (N := 𝟙_ (Mod C d.algebra)) α.inv (by
        change (α.hom ▷ d.algebra ≫ μ[d.algebra]) ≫ α.inv = d.algebra ◁ α.inv ≫ μ[d.algebra]
        rw [← cancel_mono α.hom, Category.assoc, Category.assoc, Category.assoc, α.inv_hom_id,
          Category.comp_id]
        have hm : μ[d.algebra] ≫ α.hom = (α.hom ⊗ₘ α.hom) ≫ μ[d.algebra] :=
          IsMonHom.mul_hom (f := α.hom)
        rw [hm, MonoidalCategory.tensorHom_def_assoc, ← whisker_exchange_assoc,
          ← whiskerLeft_comp_assoc, α.inv_hom_id, MonoidalCategory.whiskerLeft_id,
          Category.id_comp])
    hom_inv_id := by apply Mod.Hom.ext; exact α.hom_inv_id
    inv_hom_id := by apply Mod.Hom.ext; exact α.inv_hom_id }

/-- Restriction of scalars along `cyclicAut ζ hζ` preserves tensor products in `Mod C d.algebra`. -/
def comapTensorIso (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := d.isMonHom_cyclicAut ζ hζ
    ∀ M N : Mod C d.algebra,
      (Mod.comap (d.cyclicAut ζ hζ).hom).obj M ⊗ (Mod.comap (d.cyclicAut ζ hζ).hom).obj N ≅
        (Mod.comap (d.cyclicAut ζ hζ).hom).obj (M ⊗ N) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let α := d.cyclicAut ζ hζ
  fun M N ↦
    let M' := (Mod.comap α.hom).obj M
    let N' := (Mod.comap α.hom).obj N
    have hbal1 : ((β_ d.algebra M'.X).inv ≫ M'.mod.smul) ▷ N'.X ≫ Mod.tensorπ M N =
        (α_ M'.X d.algebra N'.X).hom ≫ M'.X ◁ N'.mod.smul ≫ Mod.tensorπ M N := by
      change ((β_ d.algebra M.X).inv ≫ α.hom ▷ M.X ≫ M.mod.smul) ▷ N.X ≫
          Mod.tensorπ M N =
        (α_ M.X d.algebra N.X).hom ≫ M.X ◁ (α.hom ▷ N.X ≫ N.mod.smul) ≫ Mod.tensorπ M N
      rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc (β_ d.algebra M.X).inv,
        ← BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc (β_ d.algebra M.X).inv, Mod.tensorπ_condition,
        associator_naturality_middle_assoc, whiskerLeft_comp_assoc]
    have hbal2 : ((β_ d.algebra M.X).inv ≫ M.mod.smul) ▷ N.X ≫ Mod.tensorπ M' N' =
        (α_ M.X d.algebra N.X).hom ≫ M.X ◁ N.mod.smul ≫ Mod.tensorπ M' N' := by
      let π' : M.X ⊗ N.X ⟶ (M' ⊗ N').X := Mod.tensorπ M' N'
      have hbal' : ((β_ d.algebra M.X).inv ≫ α.hom ▷ M.X ≫ M.mod.smul) ▷ N.X ≫ π' =
          (α_ M.X d.algebra N.X).hom ≫ M.X ◁ (α.hom ▷ N.X ≫ N.mod.smul) ≫ π' :=
        Mod.tensorπ_condition M' N'
      change ((β_ d.algebra M.X).inv ≫ M.mod.smul) ▷ N.X ≫ π' =
        (α_ M.X d.algebra N.X).hom ≫ M.X ◁ N.mod.smul ≫ π'
      rw [← cancel_epi ((M.X ◁ α.hom) ▷ N.X), ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_inv_naturality_right_assoc, hbal',
        associator_naturality_middle_assoc, whiskerLeft_comp_assoc]
    let d1 : (M' ⊗ N').X ⟶ (M ⊗ N).X :=
      Mod.tensorDesc (M := M') (N := N') (Mod.tensorπ M N) hbal1
    let d2 : (M ⊗ N).X ⟶ (M' ⊗ N').X :=
      Mod.tensorDesc (M := M) (N := N) (Mod.tensorπ M' N') hbal2
    have hd1 : Mod.tensorπ M' N' ≫ d1 = Mod.tensorπ M N :=
      Mod.tensorπ_tensorDesc (M := M') (N := N') (Mod.tensorπ M N) hbal1
    have hd2 : Mod.tensorπ M N ≫ d2 = Mod.tensorπ M' N' :=
      Mod.tensorπ_tensorDesc (M := M) (N := N) (Mod.tensorπ M' N') hbal2
    let fhom : M' ⊗ N' ⟶ (Mod.comap α.hom).obj (M ⊗ N) :=
      Mod.Hom.mk' (A := d.algebra) (M := M' ⊗ N') (N := (Mod.comap α.hom).obj (M ⊗ N)) d1 (by
        let π' : M.X ⊗ N.X ⟶ (M' ⊗ N').X := Mod.tensorπ M' N'
        have : Epi (d.algebra ◁ π') := inferInstanceAs (Epi (d.algebra ◁ Mod.tensorπ M' N'))
        have hd1' : π' ≫ d1 = Mod.tensorπ M N := hd1
        have hsm' : d.algebra ◁ π' ≫ (M' ⊗ N').mod.smul =
            (α_ d.algebra M.X N.X).inv ≫ (α.hom ▷ M.X ≫ M.mod.smul) ▷ N.X ≫ π' :=
          Mod.whiskerLeft_tensorπ_smul M' N'
        change (M' ⊗ N').mod.smul ≫ d1 =
          d.algebra ◁ d1 ≫ (α.hom ▷ (M ⊗ N).X ≫ (M ⊗ N).mod.smul)
        rw [← cancel_epi (d.algebra ◁ π'), reassoc_of% hsm', ← whiskerLeft_comp_assoc, hd1',
          whisker_exchange_assoc, Mod.whiskerLeft_tensorπ_smul,
          associator_inv_naturality_left_assoc, comp_whiskerRight_assoc])
    let finv : (Mod.comap α.hom).obj (M ⊗ N) ⟶ M' ⊗ N' :=
      Mod.Hom.mk' (A := d.algebra) (M := (Mod.comap α.hom).obj (M ⊗ N)) (N := M' ⊗ N') d2 (by
        let π' : M.X ⊗ N.X ⟶ (M' ⊗ N').X := Mod.tensorπ M' N'
        have hd2' : Mod.tensorπ M N ≫ d2 = π' := hd2
        have hsm' : d.algebra ◁ π' ≫ (M' ⊗ N').mod.smul =
            (α_ d.algebra M.X N.X).inv ≫ (α.hom ▷ M.X ≫ M.mod.smul) ▷ N.X ≫ π' :=
          Mod.whiskerLeft_tensorπ_smul M' N'
        change (α.hom ▷ (M ⊗ N).X ≫ (M ⊗ N).mod.smul) ≫ d2 =
          d.algebra ◁ d2 ≫ (M' ⊗ N').mod.smul
        rw [← cancel_epi (d.algebra ◁ Mod.tensorπ M N), Category.assoc,
          whisker_exchange_assoc, Mod.whiskerLeft_tensorπ_smul_assoc,
          ← whiskerLeft_comp_assoc, hd2', hsm',
          associator_inv_naturality_left_assoc, comp_whiskerRight_assoc])
    { hom := fhom
      inv := finv
      hom_inv_id := by
        apply Mod.Hom.ext
        change d1 ≫ d2 = 𝟙 (M' ⊗ N').X
        have h1 : Mod.tensorπ M' N' ≫ d1 ≫ d2 = Mod.tensorπ M' N' := by
          rw [← Category.assoc, hd1]
          exact hd2
        exact (cancel_epi (Mod.tensorπ M' N')).mp (h1.trans (Category.comp_id _).symm)
      inv_hom_id := by
        apply Mod.Hom.ext
        change d2 ≫ d1 = 𝟙 (M ⊗ N).X
        have h1 : Mod.tensorπ M N ≫ d2 ≫ d1 = Mod.tensorπ M N := by
          rw [← Category.assoc, hd2]
          exact hd1
        exact (cancel_epi (Mod.tensorπ M N)).mp (h1.trans (Category.comp_id _).symm) }

/-- Restriction of scalars along `cyclicAut ζ hζ` commutes strictly with `dualMod`. -/
def comapDualIso (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := d.isMonHom_cyclicAut ζ hζ
    ∀ M : Mod C d.algebra,
      (Mod.comap (d.cyclicAut ζ hζ).hom).obj (d.dualMod M) ≅
        d.dualMod ((Mod.comap (d.cyclicAut ζ hζ).hom).obj M) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let α := d.cyclicAut ζ hζ
  fun M ↦
    let M' := (Mod.comap α.hom).obj M
    let sm : d.algebra ⊗ M.Xᘁ ⟶ M.Xᘁ := d.dualSmulHom M
    let sm' : d.algebra ⊗ M.Xᘁ ⟶ M.Xᘁ := d.dualSmulHom M'
    let dM : Mod C d.algebra := d.dualMod M
    let dM' : Mod C d.algebra := d.dualMod M'
    have hact : α.hom ▷ M.Xᘁ ≫ sm = sm' := by
      apply ExactPairing.rightHom_ext (X := M.X) (Y := M.Xᘁ)
      have hev1 : sm ▷ M.X ≫ ε_ M.X M.Xᘁ =
          (β_ d.algebra M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ d.algebra M.X).hom ≫
            M.Xᘁ ◁ M.mod.smul ≫ ε_ M.X M.Xᘁ :=
        d.dualSmulHom_eval M
      have hev2 : sm' ▷ M.X ≫ ε_ M.X M.Xᘁ =
          (β_ d.algebra M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ d.algebra M.X).hom ≫
            M.Xᘁ ◁ (α.hom ▷ M.X ≫ M.mod.smul) ≫ ε_ M.X M.Xᘁ :=
        d.dualSmulHom_eval M'
      rw [comp_whiskerRight_assoc, hev1, hev2,
        ← comp_whiskerRight_assoc (α.hom ▷ M.Xᘁ),
        BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, whiskerLeft_comp_assoc]
    { hom := Mod.Hom.mk' (A := d.algebra)
        (M := (Mod.comap α.hom).obj dM)
        (N := dM') (𝟙 M.Xᘁ) (by
          change (α.hom ▷ M.Xᘁ ≫ sm) ≫ 𝟙 M.Xᘁ = d.algebra ◁ 𝟙 M.Xᘁ ≫ sm'
          rw [hact, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
      inv := Mod.Hom.mk' (A := d.algebra)
        (M := dM')
        (N := (Mod.comap α.hom).obj dM) (𝟙 M.Xᘁ) (by
          change sm' ≫ 𝟙 M.Xᘁ = d.algebra ◁ 𝟙 M.Xᘁ ≫ (α.hom ▷ M.Xᘁ ≫ sm)
          rw [hact, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
      hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
      inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }

/-- The image of a fusion subcategory `E` of `Mod C d.algebra` under `Mod.comap`. -/
def comapSubcat (d : CyclicBosonAlgebra C) [IsFiniteSemisimpleCategory C]
    (ζ : ℂ) (hζ : ζ ^ d.q = 1) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    ObjectProperty (Mod C d.algebra) → ObjectProperty (Mod C d.algebra) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let _ : IsMonHom (d.cyclicAut ζ hζ).inv := d.isMonHom_cyclicAut_inv ζ hζ
  fun E ↦ simpleSetObjProp { M : SimpleClasses (Mod C d.algebra) |
    E ((Mod.comap (d.cyclicAut ζ hζ).inv).obj M.repr) }

/-- `comapSubcat d ζ hζ E` is a fusion subcategory of `Mod C d.algebra` whenever `E` is. -/
theorem isFusionSubcategory_comapSubcat (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1)
    [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modMonoidalPreadditive (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    ∀ (E : ObjectProperty (Mod C d.algebra)) [IsFusionSubcategory E],
      IsFusionSubcategory (d.comapSubcat ζ hζ E) := by
  intro _ _ _ _ _ _ _ _ _ _
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let _ : IsMonHom (d.cyclicAut ζ hζ).inv := d.isMonHom_cyclicAut_inv ζ hζ
  have hζi : ζ⁻¹ ^ d.q = 1 := by rw [inv_pow, hζ, inv_one]
  let _ : IsMonHom (d.cyclicAut ζ⁻¹ hζi).hom := d.isMonHom_cyclicAut ζ⁻¹ hζi
  have hinv_eq : (d.cyclicAut ζ hζ).inv = (d.cyclicAut ζ⁻¹ hζi).hom :=
    d.cyclicAut_inv_eq ζ hζ
  let F : Mod C d.algebra ⥤ Mod C d.algebra := Mod.comap (d.cyclicAut ζ hζ).inv
  let G : Mod C d.algebra ⥤ Mod C d.algebra := Mod.comap (d.cyclicAut ζ⁻¹ hζi).hom
  have hFG : ∀ X : Mod C d.algebra, F.obj X ≅ G.obj X := fun X ↦
    { hom := Mod.Hom.mk' (𝟙 X.X) (by
        change ((d.cyclicAut ζ hζ).inv ▷ X.X ≫ X.mod.smul) ≫ 𝟙 X.X =
          d.algebra ◁ 𝟙 X.X ≫ ((d.cyclicAut ζ⁻¹ hζi).hom ▷ X.X ≫ X.mod.smul)
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, hinv_eq])
      inv := Mod.Hom.mk' (𝟙 X.X) (by
        change ((d.cyclicAut ζ⁻¹ hζi).hom ▷ X.X ≫ X.mod.smul) ≫ 𝟙 X.X =
          d.algebra ◁ 𝟙 X.X ≫ ((d.cyclicAut ζ hζ).inv ▷ X.X ≫ X.mod.smul)
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, hinv_eq])
      hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
      inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }
  intro E hE
  change IsFusionSubcategory (simpleSetObjProp { M : SimpleClasses (Mod C d.algebra) |
    E ((Mod.comap (d.cyclicAut ζ hζ).inv).obj M.repr) })
  rw [isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · change E (F.obj (SimpleClasses.classOf (𝟙_ (Mod C d.algebra))).repr)
    let e1 : (SimpleClasses.classOf (𝟙_ (Mod C d.algebra))).repr ≅ 𝟙_ (Mod C d.algebra) :=
      SimpleClasses.classOfReprIso _
    exact E.prop_of_iso
      ((F.mapIso e1 ≪≫ hFG (𝟙_ (Mod C d.algebra)) ≪≫ (d.comapUnitIso ζ⁻¹ hζi).symm).symm)
      hE.prop_unit
  · intro M hM N hN U hU
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU
    have _ : Mono f := mono_of_ne_zero_from_simple hf
    have _ : Mono (F.map f) :=
      (Mod.comapEquivalence (D := C) (d.cyclicAut ζ hζ)).inverse.map_mono f
    have hmem : E (F.obj (M.repr ⊗ N.repr)) := by
      refine E.prop_of_iso
        ((hFG (M.repr ⊗ N.repr) ≪≫ (d.comapTensorIso ζ⁻¹ hζi M.repr N.repr).symm ≪≫
          ((hFG M.repr).symm ⊗ᵢ (hFG N.repr).symm)).symm) ?_
      exact hE.prop_tensor _ _ hM hN
    exact E.prop_of_mono (F.map f) hmem
  · intro M hM
    let dFM : Mod C d.algebra := d.dualMod (F.obj M.repr)
    let dGM : Mod C d.algebra := d.dualMod (G.obj M.repr)
    let dM : Mod C d.algebra := d.dualMod M.repr
    have hdual : E dFM := hE.prop_rightDual _ hM
    have he1 : M.dual.repr ≅ dM := SimpleClasses.dualReprIso M
    let smF : d.algebra ⊗ M.repr.Xᘁ ⟶ M.repr.Xᘁ := d.dualSmulHom (F.obj M.repr)
    let smG : d.algebra ⊗ M.repr.Xᘁ ⟶ M.repr.Xᘁ := d.dualSmulHom (G.obj M.repr)
    have hsmFG : smG = smF := by
      apply ExactPairing.rightHom_ext (X := M.repr.X) (Y := M.repr.Xᘁ)
      have h1 : smG ▷ M.repr.X ≫ ε_ M.repr.X M.repr.Xᘁ =
          (β_ d.algebra M.repr.Xᘁ).hom ▷ M.repr.X ≫ (α_ M.repr.Xᘁ d.algebra M.repr.X).hom ≫
            M.repr.Xᘁ ◁ ((d.cyclicAut ζ⁻¹ hζi).hom ▷ M.repr.X ≫ M.repr.mod.smul) ≫
            ε_ M.repr.X M.repr.Xᘁ := d.dualSmulHom_eval (G.obj M.repr)
      have h2 : smF ▷ M.repr.X ≫ ε_ M.repr.X M.repr.Xᘁ =
          (β_ d.algebra M.repr.Xᘁ).hom ▷ M.repr.X ≫ (α_ M.repr.Xᘁ d.algebra M.repr.X).hom ≫
            M.repr.Xᘁ ◁ ((d.cyclicAut ζ hζ).inv ▷ M.repr.X ≫ M.repr.mod.smul) ≫
            ε_ M.repr.X M.repr.Xᘁ := d.dualSmulHom_eval (F.obj M.repr)
      rw [h1, h2, hinv_eq]
    have he2 : dGM ≅ dFM :=
      { hom := Mod.Hom.mk' (𝟙 M.repr.Xᘁ) (by
          change smG ≫ 𝟙 M.repr.Xᘁ = d.algebra ◁ 𝟙 M.repr.Xᘁ ≫ smF
          rw [hsmFG, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
        inv := Mod.Hom.mk' (𝟙 M.repr.Xᘁ) (by
          change smF ≫ 𝟙 M.repr.Xᘁ = d.algebra ◁ 𝟙 M.repr.Xᘁ ≫ smG
          rw [hsmFG, Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
        hom_inv_id := by apply Mod.Hom.ext; exact Category.id_comp _
        inv_hom_id := by apply Mod.Hom.ext; exact Category.id_comp _ }
    exact E.prop_of_iso
      ((F.mapIso he1 ≪≫ hFG dM ≪≫ d.comapDualIso ζ⁻¹ hζi M.repr ≪≫ he2).symm)
      hdual

/-- `comapSubcat d ζ hζ E` has the same global Frobenius–Perron dimension as `E`. -/
theorem frobeniusPerronGlobalDim_comapSubcat (d : CyclicBosonAlgebra C) (ζ : ℂ) (hζ : ζ ^ d.q = 1)
    [PivotalCategory C] [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra)
    let _ := modMonoidalPreadditive (A := d.algebra); let _ := modMonoidalLinear (A := d.algebra)
    let _ := modFiniteDimensional (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
    let _ := Fintype.ofFinite (SimpleClasses (Mod C d.algebra))
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
    ∀ (E : ObjectProperty (Mod C d.algebra)) [IsFusionSubcategory E],
      let _ : IsFusionSubcategory (d.comapSubcat ζ hζ E) :=
        d.isFusionSubcategory_comapSubcat ζ hζ hg_ord E
      let _ := fullSubcategoryRigidCategory E
      let _ := fullSubcategoryRigidCategory (d.comapSubcat ζ hζ E)
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (d.comapSubcat ζ hζ E).FullSubcategory =
        TauCeti.frobeniusPerronGlobalDim.{0} ℂ E.FullSubcategory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E hE _ _ _
  let _ : Fintype (SimpleClasses (Mod C d.algebra)) := Fintype.ofFinite _
  let _ : IsMonHom (d.cyclicAut ζ hζ).hom := d.isMonHom_cyclicAut ζ hζ
  let _ : IsMonHom (d.cyclicAut ζ hζ).inv := d.isMonHom_cyclicAut_inv ζ hζ
  let _ : DecidablePred (fun S : SimpleClasses (Mod C d.algebra) ↦ E S.repr) :=
    Classical.decPred _
  let _ : DecidablePred (fun S : SimpleClasses (Mod C d.algebra) ↦ d.comapSubcat ζ hζ E S.repr) :=
    Classical.decPred _
  rw [frobeniusPerronGlobalDim_fullSubcategory (d.comapSubcat ζ hζ E) ℂ,
    frobeniusPerronGlobalDim_fullSubcategory E ℂ]
  let eqv := Mod.comapEquivalence (D := C) (d.cyclicAut ζ hζ)
  have hsimp_of_eqv : ∀ {G : Mod C d.algebra ≌ Mod C d.algebra} (M : Mod C d.algebra),
      Simple M → Simple (G.functor.obj M) := fun {G} M hM ↦
    let _ : Simple ((𝟭 (Mod C d.algebra)).obj M) := hM
    { mono_isIso_iff_nonzero := fun {Y} f hf ↦ by
        have hmono : Mono (G.inverse.map f ≫ (G.unitIso.app M).inv) := mono_comp _ _
        constructor
        · intro h
          have : IsIso (G.inverse.map f ≫ (G.unitIso.app M).inv) := inferInstance
          have hnz :=
            (Simple.mono_isIso_iff_nonzero (G.inverse.map f ≫ (G.unitIso.app M).inv)).mp this
          intro hf0; apply hnz; rw [hf0, Functor.map_zero, zero_comp]
        · intro hnz
          have hnz' : G.inverse.map f ≫ (G.unitIso.app M).inv ≠ 0 := by
            intro h0
            have h1 : G.inverse.map f = 0 :=
              (cancel_mono (G.unitIso.app M).inv).mp (h0.trans zero_comp.symm)
            apply hnz
            exact G.inverse.map_injective
              (h1.trans (G.inverse.map_zero (X := Y) (Y := G.functor.obj M)).symm)
          have hiso : IsIso (G.inverse.map f ≫ (G.unitIso.app M).inv) :=
            (Simple.mono_isIso_iff_nonzero _).mpr hnz'
          have hiso1 : IsIso (G.inverse.map f) := by
            have h2 : G.inverse.map f =
                (G.inverse.map f ≫ (G.unitIso.app M).inv) ≫ (G.unitIso.app M).hom := by
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            rw [h2]; infer_instance
          exact isIso_of_reflects_iso f G.inverse }
  have hsimp_inv : ∀ M : Mod C d.algebra, Simple M → Simple (eqv.inverse.obj M) := fun M hM ↦
    hsimp_of_eqv (G := eqv.symm) M hM
  have hsimp_fun : ∀ M : Mod C d.algebra, Simple M → Simple (eqv.functor.obj M) := fun M hM ↦
    hsimp_of_eqv (G := eqv) M hM
  let σ : SimpleClasses (Mod C d.algebra) ≃ SimpleClasses (Mod C d.algebra) :=
    { toFun := fun M ↦
        let _ : Simple (eqv.inverse.obj M.repr) := hsimp_inv M.repr inferInstance
        SimpleClasses.classOf (eqv.inverse.obj M.repr)
      invFun := fun M ↦
        let _ : Simple (eqv.functor.obj M.repr) := hsimp_fun M.repr inferInstance
        SimpleClasses.classOf (eqv.functor.obj M.repr)
      left_inv := fun M ↦ by
        dsimp only
        let _ : Simple (eqv.inverse.obj M.repr) := hsimp_inv M.repr inferInstance
        let _ : Simple (eqv.functor.obj (SimpleClasses.classOf (eqv.inverse.obj M.repr)).repr) :=
          hsimp_fun _ inferInstance
        refine ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ?_).trans
          (SimpleClasses.classOf_repr M)
        exact ⟨eqv.functor.mapIso (SimpleClasses.classOfReprIso (eqv.inverse.obj M.repr)) ≪≫
          eqv.counitIso.app M.repr⟩
      right_inv := fun M ↦ by
        dsimp only
        let _ : Simple (eqv.functor.obj M.repr) := hsimp_fun M.repr inferInstance
        let _ : Simple (eqv.inverse.obj (SimpleClasses.classOf (eqv.functor.obj M.repr)).repr) :=
          hsimp_inv _ inferInstance
        refine ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ?_).trans
          (SimpleClasses.classOf_repr M)
        exact ⟨eqv.inverse.mapIso (SimpleClasses.classOfReprIso (eqv.functor.obj M.repr)) ≪≫
          (eqv.unitIso.app M.repr).symm⟩ }
  refine Finset.sum_bij (fun M _ ↦ σ M) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    change simpleSetObjProp { M : SimpleClasses (Mod C d.algebra) |
      E ((Mod.comap (d.cyclicAut ζ hζ).inv).obj M.repr) } M.repr at hM
    rw [simpleSetObjProp_repr_iff] at hM
    let _ : Simple (eqv.inverse.obj M.repr) := hsimp_inv M.repr inferInstance
    exact E.prop_of_iso (SimpleClasses.classOfReprIso (eqv.inverse.obj M.repr)).symm hM
  · intro M₁ _ M₂ _ h; exact σ.injective h
  · intro N hN
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN
    refine ⟨σ.symm N, ?_, σ.apply_symm_apply N⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change simpleSetObjProp { M : SimpleClasses (Mod C d.algebra) |
      E ((Mod.comap (d.cyclicAut ζ hζ).inv).obj M.repr) } (σ.symm N).repr
    rw [simpleSetObjProp_repr_iff]
    let _ : Simple (eqv.functor.obj N.repr) := hsimp_fun N.repr inferInstance
    let eiso : eqv.inverse.obj (σ.symm N).repr ≅ N.repr :=
      eqv.inverse.mapIso (SimpleClasses.classOfReprIso (eqv.functor.obj N.repr)) ≪≫
        (eqv.unitIso.app N.repr).symm
    exact E.prop_of_iso eiso.symm hN
  · intro M _
    let _ : Simple (eqv.inverse.obj M.repr) := hsimp_inv M.repr inferInstance
    have h1 : TauCeti.frobeniusPerronDim.{0} ℂ (σ M).repr =
        TauCeti.frobeniusPerronDim.{0} ℂ (eqv.inverse.obj M.repr) :=
      TauCeti.frobeniusPerronDim_eq_of_iso.{0} ℂ
        (SimpleClasses.classOfReprIso (eqv.inverse.obj M.repr))
    rw [h1, d.mod_frobeniusPerronDim hpos hg_ord (eqv.inverse.obj M.repr),
      d.mod_frobeniusPerronDim hpos hg_ord M.repr]
    rfl

/-! ### Part 2: Fourier decomposition and pullback fusion subcategory -/

/-- Canonical primitive `d.q`-th root of unity `exp(2πi / d.q)`. -/
def primRoot (d : CyclicBosonAlgebra C) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d.q : ℂ))

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- `primRoot d` is a `d.q`-th root of unity. -/
@[simp]
theorem primRoot_pow (d : CyclicBosonAlgebra C) : d.primRoot ^ d.q = 1 := by
  rw [primRoot, ← Complex.exp_nat_mul]
  have hq : (d.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
  have hmul : (d.q : ℂ) * (2 * Real.pi * Complex.I / (d.q : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hq]
  rw [hmul, Complex.exp_two_pi_mul_I]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- Every power `(primRoot d) ^ j` is a `d.q`-th root of unity. -/
theorem primRoot_pow_q (d : CyclicBosonAlgebra C) (j : ℕ) : (d.primRoot ^ j) ^ d.q = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, d.primRoot_pow, one_pow]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- No nontrivial power `(primRoot d) ^ m` (`0 < m < d.q`) equals `1`. -/
theorem primRoot_pow_ne_one (d : CyclicBosonAlgebra C) {m : ℕ} (hm0 : m ≠ 0) (hmq : m < d.q) :
    d.primRoot ^ m ≠ 1 := by
  rw [primRoot, ← Complex.exp_nat_mul]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hq : (d.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
  have heq : ((m : ℂ) / (d.q : ℂ)) = (n : ℂ) := by
    have h1 : ((m : ℂ) / (d.q : ℂ) - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      have h2 : (m : ℂ) * (2 * Real.pi * Complex.I / (d.q : ℂ)) =
          ((m : ℂ) / (d.q : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      rw [h2] at hn
      linear_combination hn
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2pi)
  have hmn : (m : ℂ) = (n : ℂ) * (d.q : ℂ) := (div_eq_iff hq).mp heq
  have hmnZ : (m : ℤ) = n * (d.q : ℤ) := by exact_mod_cast hmn
  have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hlt : (m : ℤ) < (d.q : ℤ) := by exact_mod_cast hmq
  have hnpos : 0 < n := by nlinarith
  nlinarith

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
private lemma sum_primRoot_mul_inv (d : CyclicBosonAlgebra C) (j l : Fin d.q) :
    (∑ k : Fin d.q, (d.primRoot ^ l.1 * (d.primRoot ^ j.1)⁻¹) ^ k.1) =
      if j = l then (d.q : ℂ) else 0 := by
  by_cases hjl : j = l
  · subst hjl
    have hne : d.primRoot ^ j.1 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    simp [mul_inv_cancel₀ hne]
  · simp only [hjl, ↓reduceIte]
    let w : ℂ := d.primRoot ^ l.1 * (d.primRoot ^ j.1)⁻¹
    have hwq : w ^ d.q = 1 := by
      dsimp only [w]
      rw [mul_pow, inv_pow, d.primRoot_pow_q, d.primRoot_pow_q, inv_one, mul_one]
    have hw1 : w ≠ 1 := by
      intro h1
      have heq : d.primRoot ^ l.1 = d.primRoot ^ j.1 := by
        have hne : d.primRoot ^ j.1 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
        exact (mul_inv_eq_one₀ hne).mp h1
      rcases lt_trichotomy j.1 l.1 with hlt | he | hgt
      · have hne : d.primRoot ^ j.1 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
        have hd : d.primRoot ^ (l.1 - j.1) = 1 := by
          have : d.primRoot ^ (l.1 - j.1) * d.primRoot ^ j.1 = d.primRoot ^ j.1 := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), heq]
          exact mul_right_cancel₀ hne (this.trans (one_mul _).symm)
        exact d.primRoot_pow_ne_one (Nat.sub_ne_zero_of_lt hlt)
          (lt_of_le_of_lt (Nat.sub_le _ _) l.2) hd
      · exact hjl (Fin.ext he)
      · have hne : d.primRoot ^ l.1 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
        have hd : d.primRoot ^ (j.1 - l.1) = 1 := by
          have : d.primRoot ^ (j.1 - l.1) * d.primRoot ^ l.1 = d.primRoot ^ l.1 := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), heq]
          exact mul_right_cancel₀ hne (this.trans (one_mul _).symm)
        exact d.primRoot_pow_ne_one (Nat.sub_ne_zero_of_lt hgt)
          (lt_of_le_of_lt (Nat.sub_le _ _) j.2) hd
    have hgeom : (∑ k : Fin d.q, w ^ k.1) * (w - 1) = w ^ d.q - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ w ^ k)]
      exact geom_sum_mul w d.q
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw1)

omit [RigidCategory C] in
private lemma sepElem_cyclicAut_mul (d : CyclicBosonAlgebra C) (ζ₁ ζ₂ : ℂ)
    (h₁ : ζ₁ ^ d.q = 1) (h₂ : ζ₂ ^ d.q = 1) :
    let _ := d.monObj
    let _ := d.invertibleOrder ℂ
    d.sepElem ℂ ≫ ((d.cyclicAut ζ₁ h₁).hom ⊗ₘ (d.cyclicAut ζ₂ h₂).hom) ≫ μ[d.algebra] =
      ((d.q : ℂ)⁻¹ * ∑ k : Fin d.q, (ζ₁ * ζ₂⁻¹) ^ k.1) • η[d.algebra] := by
  dsimp only
  let _ := d.monObj
  let _ := d.invertibleOrder ℂ
  let _ := Abelian.hasFiniteBiproducts (C := C)
  rw [d.sepElem_eq ℂ, invOf_eq_inv, Linear.smul_comp, Preadditive.sum_comp,
    ← smul_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, d.ι_cyclicAut_hom ζ₁ h₁ k,
    d.ι_cyclicAut_hom ζ₂ h₂ (d.negFin k), MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← MonoidalCategory.tensorHom_def,
    Linear.smul_comp, Linear.comp_smul]
  have hexp : ζ₁ ^ k.1 * ζ₂ ^ (d.negFin k).1 = (ζ₁ * ζ₂⁻¹) ^ k.1 := by
    rw [mul_pow, inv_pow]
    congr 1
    have hsum_mod : (k.1 + (d.negFin k).1) % d.q = 0 := by
      rw [d.negFin_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' (le_of_lt k.2),
        Nat.mod_self]
    have hmul : ζ₂ ^ k.1 * ζ₂ ^ (d.negFin k).1 = 1 := by
      rw [← pow_add]
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
      rw [ht, pow_mul, h₂, one_pow]
    have hne : ζ₂ ^ k.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
  rw [hexp]
  congr 1
  rw [d.monObj_mul, d.monObj_one, d.ι_tensor_ι_mulHom, d.oneHom_eq]
  exact d.pairIso_inv_comp_mulCompIso_ι k

/-- Fourier decomposition: for every `M : Mod C d.algebra`, the direct sum of its `d.q` Galois
twists `Mod.comap (d.cyclicAut (ζ^j)).hom M` is isomorphic to `(freeMod d.algebra).obj M.X`. -/
def freeModForgetIso (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := Abelian.hasFiniteBiproducts (C := Mod C d.algebra)
    ∀ M : Mod C d.algebra,
      (⨁ fun j : Fin d.q ↦
        let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
        (Mod.comap (d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom).obj M) ≅
        (TauCeti.freeMod d.algebra).obj M.X :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  let _ : Linear ℂ (Mod C d.algebra) := modLinear (A := d.algebra)
  let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (A := d.algebra); let _ := modFiniteDimensional (A := d.algebra)
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : HasFiniteBiproducts (Mod C d.algebra) := Abelian.hasFiniteBiproducts
  fun M ↦
    let Mtw : Fin d.q → Mod C d.algebra := fun j ↦
      let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
      (Mod.comap (d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom).obj M
    let s : ∀ j : Fin d.q, Mtw j ⟶ (TauCeti.freeMod d.algebra).obj M.X := fun j ↦
      (d.maschkeSection ℂ).app (Mtw j)
    let p : ∀ l : Fin d.q, (TauCeti.freeMod d.algebra).obj M.X ⟶ Mtw l := fun l ↦
      TauCeti.freeModDesc d.algebra (Mtw l) (𝟙 M.X)
    let Q : (⨁ Mtw) ⟶ (TauCeti.freeMod d.algebra).obj M.X := biproduct.desc s
    let P : (TauCeti.freeMod d.algebra).obj M.X ⟶ (⨁ Mtw) := biproduct.lift p
    have hQP : Q ≫ P = 𝟙 (⨁ Mtw) := by
      apply biproduct.hom_ext
      intro l
      apply biproduct.hom_ext'
      intro j
      simp only [Q, P, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      rw [biproduct.ι_π]
      split_ifs with hjl
      · subst hjl
        simp only [eqToHom_refl]
        apply Mod.Hom.ext
        let s' : Mtw j ⟶ (Mod.forget d.algebra ⋙ TauCeti.freeMod d.algebra).obj (Mtw j) := s j
        have hcomp :
            s' ≫ (TauCeti.freeModAdjunction d.algebra).counit.app (Mtw j) = 𝟙 (Mtw j) :=
          d.maschkeSection_comp_counit ℂ (Mtw j)
        have hp : (p j).hom =
            ((TauCeti.freeModAdjunction d.algebra).counit.app (Mtw j)).hom := by
          rw [TauCeti.freeModAdjunction_counit_app]
          rfl
        have h1 : (s j ≫ p j).hom =
            (s' ≫ (TauCeti.freeModAdjunction d.algebra).counit.app (Mtw j)).hom := by
          rw [Mod.comp_hom', Mod.comp_hom', hp]
          rfl
        exact h1.trans (congrArg Mod.Hom.hom hcomp)
      · apply Mod.Hom.ext
        let _ := d.invertibleOrder ℂ
        let αj := (d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom
        let αl := (d.cyclicAut (d.primRoot ^ l.1) (d.primRoot_pow_q l.1)).hom
        let sj : M.X ⟶ d.algebra ⊗ M.X := (s j).hom
        let pl : d.algebra ⊗ M.X ⟶ M.X := (p l).hom
        have hsj : sj =
            (λ_ M.X).inv ≫ d.sepElem ℂ ▷ M.X ≫ (α_ d.algebra d.algebra M.X).hom ≫
              d.algebra ◁ (αj ▷ M.X ≫ M.mod.smul) := d.maschkeSection_app_hom ℂ (Mtw j)
        have hpl : pl = αl ▷ M.X ≫ M.mod.smul := by
          have h : pl = d.algebra ◁ 𝟙 M.X ≫ αl ▷ M.X ≫ M.mod.smul :=
            TauCeti.freeModDesc_hom d.algebra (Mtw l) (𝟙 M.X)
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
          exact h
        have hcomp : ((s j ≫ p l).hom : M.X ⟶ M.X) =
            (λ_ M.X).inv ≫ d.sepElem ℂ ▷ M.X ≫
              (α_ d.algebra d.algebra M.X).hom ≫
              d.algebra ◁ (αj ▷ M.X ≫ M.mod.smul) ≫
              αl ▷ M.X ≫ M.mod.smul := by
          have h1 : ((s j ≫ p l).hom : M.X ⟶ M.X) = sj ≫ pl := Mod.comp_hom' (s j) (p l)
          rw [h1, hsj, hpl, Category.assoc, Category.assoc, Category.assoc]
        have hstep : (α_ d.algebra d.algebra M.X).hom ≫
            d.algebra ◁ (αj ▷ M.X ≫ M.mod.smul) ≫ αl ▷ M.X ≫ M.mod.smul =
            (αl ⊗ₘ αj) ▷ M.X ≫ μ[d.algebra] ▷ M.X ≫ M.mod.smul := by
          rw [whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc]
          have hcomm : d.algebra ◁ M.mod.smul ≫ αl ▷ M.X =
              αl ▷ (d.algebra ⊗ M.X) ≫ d.algebra ◁ M.mod.smul :=
            whisker_exchange αl M.mod.smul
          rw [reassoc_of% hcomm, ← associator_naturality_left_assoc,
            ← comp_whiskerRight_assoc, ← MonoidalCategory.tensorHom_def']
          have hmul : (α_ d.algebra d.algebra M.X).hom ≫ d.algebra ◁ M.mod.smul ≫
              M.mod.smul = μ[d.algebra] ▷ M.X ≫ M.mod.smul := by
            have h := M.mod.mul_smul
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
              selfLeftAction_actionAssocIso] at h
            exact h.symm
          rw [hmul]
        have h0 : (λ_ M.X).inv ≫ d.sepElem ℂ ▷ M.X ≫
            (α_ d.algebra d.algebra M.X).hom ≫
            d.algebra ◁ (αj ▷ M.X ≫ M.mod.smul) ≫
            αl ▷ M.X ≫ M.mod.smul = 0 := by
          rw [hstep, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
            d.sepElem_cyclicAut_mul (d.primRoot ^ l.1) (d.primRoot ^ j.1)
              (d.primRoot_pow_q l.1) (d.primRoot_pow_q j.1),
            d.sum_primRoot_mul_inv j l]
          simp only [hjl, ↓reduceIte, mul_zero, zero_smul, MonoidalPreadditive.zero_whiskerRight,
            comp_zero, zero_comp]
        exact hcomp.trans (h0.trans (modPreadditive_zero_hom (M := Mtw j) (N := Mtw l)).symm)
    { hom := Q
      inv := P
      hom_inv_id := hQP
      inv_hom_id := by
        apply comp_eq_id_of_splitMono_of_fpDim_eq Q P hQP
        rw [frobeniusPerronDim_biproduct,
          d.freeMod_frobeniusPerronDim hpos hg_ord M.X]
        have hterm : ∀ j : Fin d.q,
            TauCeti.frobeniusPerronDim.{0} ℂ (Mtw j) =
              TauCeti.frobeniusPerronDim.{0} ℂ M.X / (d.q : ℝ) := fun j ↦
          d.mod_frobeniusPerronDim hpos hg_ord (Mtw j)
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hq : (d.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
        field_simp [hq] }

/-- Pullback of a subcategory `E` of `Mod C d.algebra` along `freeMod d.algebra`. -/
def pullbackSubcat (d : CyclicBosonAlgebra C) [IsFiniteSemisimpleCategory C] :
    let _ := d.monObj
    ObjectProperty (Mod C d.algebra) → ObjectProperty C :=
  let _ := d.monObj
  fun E ↦ simpleSetObjProp { S : SimpleClasses C | E ((TauCeti.freeMod d.algebra).obj S.repr) }

/-- `pullbackSubcat d E` is a fusion subcategory of `C` whenever `E` is a fusion subcategory of
`Mod C d.algebra`. -/
theorem isFusionSubcategory_pullbackSubcat (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := d.invertibleOrder ℂ
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    ∀ (E : ObjectProperty (Mod C d.algebra)) [IsFusionSubcategory E],
      IsFusionSubcategory (d.pullbackSubcat E) := by
  intro _ _ _ _ _ _ _ E hE
  let _ : Linear ℂ (Mod C d.algebra) := modLinear (A := d.algebra)
  let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (A := d.algebra); let _ := modFiniteDimensional (A := d.algebra)
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  rw [pullbackSubcat, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · change E ((TauCeti.freeMod d.algebra).obj (SimpleClasses.classOf (𝟙_ C)).repr)
    exact E.prop_of_iso
      (d.freeModUnitIso ≪≫
        (TauCeti.freeMod d.algebra).mapIso (SimpleClasses.classOfReprIso (𝟙_ C)).symm)
      hE.prop_unit
  · intro S hS T hT U hU
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU
    have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
    have _ : Mono ((TauCeti.freeMod d.algebra).map f) := by
      have _ : IsSplitMono ((TauCeti.freeMod d.algebra).map f) :=
        IsSplitMono.mk' ⟨(TauCeti.freeMod d.algebra).map (retraction f), by
          rw [← CategoryTheory.Functor.map_comp, IsSplitMono.id, CategoryTheory.Functor.map_id]⟩
      infer_instance
    have hST : E ((TauCeti.freeMod d.algebra).obj (S.repr ⊗ T.repr)) :=
      E.prop_of_iso (d.freeModTensorIso hpos hg_ord S.repr T.repr) (hE.prop_tensor _ _ hS hT)
    exact E.prop_of_mono ((TauCeti.freeMod d.algebra).map f) hST
  · intro S hS
    rw [IsFusionSubcategory.eq_simpleSetObjProp E]
    intro M hM
    rw [← SimpleClasses.classOf_repr M, simpleMultiplicities_apply_classOf_ne_zero_iff] at hM
    obtain ⟨f, hf⟩ := hM
    obtain ⟨g, hg⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mp ⟨f, hf⟩
    have hg1 :
        (TauCeti.freeModHomEquiv d.algebra S.dual.repr M.repr g : S.dual.repr ⟶ M.repr.X) ≠ 0 := by
      intro h0
      apply hg
      have hzero : TauCeti.freeModHomEquiv d.algebra S.dual.repr M.repr
          (0 : (TauCeti.freeMod d.algebra).obj S.dual.repr ⟶ M.repr) = 0 := by
        simp [TauCeti.freeModHomEquiv_apply, modPreadditive_zero_hom]
      exact (TauCeti.freeModHomEquiv d.algebra S.dual.repr M.repr).injective (h0.trans hzero.symm)
    let g2 : S.reprᘁ ⟶ M.repr.X := (SimpleClasses.dualReprIso S).inv ≫
      TauCeti.freeModHomEquiv d.algebra S.dual.repr M.repr g
    have hg2 : g2 ≠ 0 := fun h0 ↦
      hg1 ((cancel_epi (SimpleClasses.dualReprIso S).inv).mp (by simpa [g2] using h0))
    have hmate : g2ᘁ ≠ 0 := fun h0 ↦
      hg2 (rightAdjointMate_injective (h0.trans rightAdjointMate_zero.symm))
    let g3 : M.repr.Xᘁ ⟶ S.repr := g2ᘁ ≫ (TauCeti.PivotalCategory.pivotalIso.inv.app S.repr)
    have hg3 : g3 ≠ 0 := fun h0 ↦
      hmate ((cancel_mono (TauCeti.PivotalCategory.pivotalIso.inv.app S.repr)).mp
        (h0.trans (zero_comp).symm))
    obtain ⟨k, hk⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mpr ⟨g3, hg3⟩
    let k' : (TauCeti.freeMod d.algebra).obj S.repr ⟶ M.reprᘁ :=
      (TauCeti.freeModHomEquiv d.algebra S.repr M.reprᘁ).symm k
    have hk' : k' ≠ 0 := by
      intro h0
      apply hk
      have h1 : k = TauCeti.freeModHomEquiv d.algebra S.repr M.reprᘁ
          (0 : (TauCeti.freeMod d.algebra).obj S.repr ⟶ M.reprᘁ) := by
        rw [← h0]
        exact ((TauCeti.freeModHomEquiv d.algebra S.repr M.reprᘁ).apply_symm_apply k).symm
      have hzero : TauCeti.freeModHomEquiv d.algebra S.repr M.reprᘁ
          (0 : (TauCeti.freeMod d.algebra).obj S.repr ⟶ M.reprᘁ) = 0 := by
        simp [TauCeti.freeModHomEquiv_apply, modPreadditive_zero_hom]
      exact h1.trans hzero
    have _ : Simple M.reprᘁ := inferInstance
    obtain ⟨m, hm⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mpr ⟨k', hk'⟩
    have _ : Mono m := mono_of_ne_zero_from_simple hm
    have hMdual : E M.reprᘁ := E.prop_of_mono m hS
    have hMleft : E (@HasLeftDual.leftDual _ _ _ M.reprᘁ
        (LeftRigidCategory.leftDual M.reprᘁ)) := hE.prop_leftDual M.reprᘁ hMdual
    exact E.prop_of_iso
      (leftDualIso
        (inferInstance : ExactPairing
          (@HasLeftDual.leftDual _ _ _ M.reprᘁ (LeftRigidCategory.leftDual M.reprᘁ)) M.reprᘁ)
        (inferInstance : ExactPairing M.repr M.reprᘁ)) hMleft

/-- If `E` is invariant under the cyclic Galois twists `Mod.comap (d.cyclicAut (ζ^j)).hom`, then
`FPdim(pullbackSubcat d E) = d.q * FPdim(E)`. -/
theorem frobeniusPerronGlobalDim_pullbackSubcat (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra)
    let _ := modMonoidalPreadditive (A := d.algebra); let _ := modMonoidalLinear (A := d.algebra)
    let _ := modFiniteDimensional (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
    let _ := Fintype.ofFinite (SimpleClasses (Mod C d.algebra))
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
    let _ := Fintype.ofFinite (SimpleClasses C)
    ∀ (E : ObjectProperty (Mod C d.algebra)) [IsFusionSubcategory E],
      (∀ (j : Fin d.q) (M : Mod C d.algebra), E M →
        let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
        E ((Mod.comap (d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom).obj M)) →
      let _ : IsFusionSubcategory (d.pullbackSubcat E) :=
        d.isFusionSubcategory_pullbackSubcat hpos hg_ord E
      let _ := fullSubcategoryRigidCategory (d.pullbackSubcat E)
      let _ := fullSubcategoryRigidCategory E
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ (d.pullbackSubcat E).FullSubcategory =
        (d.q : ℝ) * TauCeti.frobeniusPerronGlobalDim.{0} ℂ E.FullSubcategory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E hE hinv _ _ _
  let _ : Fintype (SimpleClasses (Mod C d.algebra)) := Fintype.ofFinite _
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  let _ : HasFiniteBiproducts (Mod C d.algebra) := Abelian.hasFiniteBiproducts
  let _ : DecidablePred (fun S : SimpleClasses C ↦ d.pullbackSubcat E S.repr) :=
    Classical.decPred _
  let _ : DecidablePred (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr) :=
    Classical.decPred _
  have hq : (d.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
  have hvan1 : ∀ (M : SimpleClasses (Mod C d.algebra)) (S : SimpleClasses C),
      E M.repr → ¬ d.pullbackSubcat E S.repr → Module.finrank ℂ (S.repr ⟶ M.repr.X) = 0 := by
    intro M S hM hS
    by_contra hne
    have hne' : ∃ f : S.repr ⟶ M.repr.X, f ≠ 0 := by
      by_contra hall; push Not at hall
      let _ : Subsingleton (S.repr ⟶ M.repr.X) := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      exact hne Module.finrank_zero_of_subsingleton
    obtain ⟨f, hf⟩ := hne'
    have hFM : E ((TauCeti.freeMod d.algebra).obj M.repr.X) := by
      let Mtw : Fin d.q → Mod C d.algebra := fun j ↦
        let _ := d.isMonHom_cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)
        (Mod.comap (d.cyclicAut (d.primRoot ^ j.1) (d.primRoot_pow_q j.1)).hom).obj M.repr
      have hbip : E (⨁ Mtw) := by
        rw [IsFusionSubcategory.eq_simpleSetObjProp E]
        intro N hN
        rw [← SimpleClasses.classOf_repr N, simpleMultiplicities_apply_classOf_ne_zero_iff] at hN
        obtain ⟨u, hu⟩ := hN
        have hex : ∃ j : Fin d.q, u ≫ biproduct.π Mtw j ≠ 0 := by
          by_contra hall; push Not at hall
          apply hu
          apply biproduct.hom_ext
          intro j
          rw [hall j, zero_comp]
        obtain ⟨j, hj⟩ := hex
        have _ : Mono (u ≫ biproduct.π Mtw j) := mono_of_ne_zero_from_simple hj
        exact E.prop_of_mono (u ≫ biproduct.π Mtw j) (hinv j M.repr hM)
      exact E.prop_of_iso (d.freeModForgetIso hpos hg_ord M.repr) hbip
    have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
    have _ : Mono ((TauCeti.freeMod d.algebra).map f) := by
      have _ : IsSplitMono ((TauCeti.freeMod d.algebra).map f) :=
        IsSplitMono.mk' ⟨(TauCeti.freeMod d.algebra).map (retraction f), by
          rw [← CategoryTheory.Functor.map_comp, IsSplitMono.id, CategoryTheory.Functor.map_id]⟩
      infer_instance
    have hFS : E ((TauCeti.freeMod d.algebra).obj S.repr) :=
      E.prop_of_mono ((TauCeti.freeMod d.algebra).map f) hFM
    exact hS ((simpleSetObjProp_repr_iff _ S).mpr hFS)
  have hvan2 : ∀ (S : SimpleClasses C) (M : SimpleClasses (Mod C d.algebra)),
      d.pullbackSubcat E S.repr → ¬ E M.repr →
        Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) = 0 := by
    intro S M hS hM
    rw [pullbackSubcat, simpleSetObjProp_repr_iff] at hS
    by_contra hne
    have hne' : ∃ g : (TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr, g ≠ 0 := by
      by_contra hall; push Not at hall
      let _ : Subsingleton ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) :=
        ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      exact hne Module.finrank_zero_of_subsingleton
    obtain ⟨f, hf⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mpr hne'
    have _ : Mono f := mono_of_ne_zero_from_simple hf
    exact hM (E.prop_of_mono f hS)
  rw [frobeniusPerronGlobalDim_fullSubcategory (d.pullbackSubcat E) ℂ,
    frobeniusPerronGlobalDim_fullSubcategory E ℂ, Finset.mul_sum]
  symm
  have h1 : ∀ M : SimpleClasses (Mod C d.algebra),
      (d.q : ℝ) * TauCeti.frobeniusPerronDim.{0} ℂ M.repr ^ 2 =
        TauCeti.frobeniusPerronDim.{0} ℂ M.repr *
          TauCeti.frobeniusPerronDim.{0} ℂ M.repr.X := by
    intro M
    rw [d.mod_frobeniusPerronDim hpos hg_ord M.repr]
    field_simp [hq]
  simp_rw [h1]
  have hM : ∀ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
      TauCeti.frobeniusPerronDim.{0} ℂ M.repr.X =
        ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ d.pullbackSubcat E S.repr),
          (Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
            TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hall : TauCeti.frobeniusPerronDim.{0} ℂ M.repr.X =
        ∑ S : SimpleClasses C,
          (Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
            TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by
      rw [TauCeti.frobeniusPerronDim_eq_sum.{0} ℂ M.repr.X]; simp
    rw [hall, ← Finset.sum_subset
      (Finset.filter_subset (fun S : SimpleClasses C ↦ d.pullbackSubcat E S.repr) Finset.univ)]
    intro S _ hSn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSn
    rw [hvan1 M S hM hSn, Nat.cast_zero, zero_mul]
  calc ∑ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
        TauCeti.frobeniusPerronDim.{0} ℂ M.repr * TauCeti.frobeniusPerronDim.{0} ℂ M.repr.X
      = ∑ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
          ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ d.pullbackSubcat E S.repr),
            TauCeti.frobeniusPerronDim.{0} ℂ M.repr *
              ((Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
                TauCeti.frobeniusPerronDim.{0} ℂ S.repr) := by
        refine Finset.sum_congr rfl fun M hM' ↦ ?_
        rw [hM M hM', Finset.mul_sum]
    _ = ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ d.pullbackSubcat E S.repr),
          ∑ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
            TauCeti.frobeniusPerronDim.{0} ℂ M.repr *
              ((Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
                TauCeti.frobeniusPerronDim.{0} ℂ S.repr) := Finset.sum_comm
    _ = ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ d.pullbackSubcat E S.repr),
          TauCeti.frobeniusPerronDim.{0} ℂ S.repr ^ 2 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hFS : TauCeti.frobeniusPerronDim.{0} ℂ ((TauCeti.freeMod d.algebra).obj S.repr) =
            ∑ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
              (Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) : ℝ) *
                TauCeti.frobeniusPerronDim.{0} ℂ M.repr := by
          have hall : TauCeti.frobeniusPerronDim.{0} ℂ ((TauCeti.freeMod d.algebra).obj S.repr) =
              ∑ M : SimpleClasses (Mod C d.algebra),
                (Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) : ℝ) *
                  TauCeti.frobeniusPerronDim.{0} ℂ M.repr := by
            rw [TauCeti.frobeniusPerronDim_eq_sum.{0} ℂ ((TauCeti.freeMod d.algebra).obj S.repr)]
            simp
          rw [hall, ← Finset.sum_subset
            (Finset.filter_subset (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr) Finset.univ)]
          intro M _ hMn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMn
          rw [hvan2 S M hS hMn, Nat.cast_zero, zero_mul]
        calc ∑ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
              TauCeti.frobeniusPerronDim.{0} ℂ M.repr *
                ((Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
                  TauCeti.frobeniusPerronDim.{0} ℂ S.repr)
            = (∑ M ∈ Finset.univ.filter (fun M : SimpleClasses (Mod C d.algebra) ↦ E M.repr),
                (Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) : ℝ) *
                  TauCeti.frobeniusPerronDim.{0} ℂ M.repr) *
                TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun M _ ↦ ?_
              rw [(d.freeModHomLinearEquiv S.repr M.repr).finrank_eq.symm]; ring
          _ = TauCeti.frobeniusPerronDim.{0} ℂ S.repr ^ 2 := by
              rw [← hFS, d.freeMod_frobeniusPerronDim hpos hg_ord S.repr, sq]

end PaperLib.CategoryTheory.CyclicBosonAlgebra
