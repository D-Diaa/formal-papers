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
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicModPivotal
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Free-Module Functor, Nilpotency Descent, and Fixed-Point Divisibility

Given `d : CyclicBosonAlgebra C` in a complex braided fusion category `C` with positive spherical
pivotal structure (`leftDim X = FPdim(X) • 𝟙`), this module establishes the monoidal structure of
the free-module functor `freeMod d.algebra : C ⥤ Mod C d.algebra`, the global Frobenius–Perron
dimension formula `FPdim(Mod C d.algebra) = FPdim(C) / d.q`, the descent of nilpotency from `C`
to `Mod C d.algebra`, and the fixed-point divisibility theorem: any simple `Z : C` with
`d.g ⊗ Z ≅ Z` in a braided nilpotent fusion category satisfies `d.q ^ 2 ∣ FPdim(Z)^2`.

## Main declarations

* `PaperLib.CategoryTheory.CyclicBosonAlgebra.comp_eq_id_of_splitMono_of_fpDim_eq`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.frobeniusPerronDim_biproduct`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.freeMod_frobeniusPerronDim`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.freeModUnitIso`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.freeModTensorIso`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.freeModHomLinearEquiv`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.mod_frobeniusPerronGlobalDim`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.isNilpotentFusion_mod`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.sq_dvd_of_fixed_by_cyclicBoson`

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

/-! ### Helper lemmas on Frobenius–Perron dimension -/

/-- A split monomorphism between objects of equal Frobenius–Perron dimension is an isomorphism. -/
theorem comp_eq_id_of_splitMono_of_fpDim_eq {D : Type*} [Category D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [Finite (SimpleClasses D)]
    [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{0} D]
    {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X)
    (hdim : TauCeti.frobeniusPerronDim.{0} ℂ X = TauCeti.frobeniusPerronDim.{0} ℂ Y) :
    g ≫ f = 𝟙 Y := by
  let _ : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  let s : cokernel f ⟶ Y :=
    cokernel.desc f (𝟙 Y - g ≫ f) (by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hfg, Category.id_comp,
        sub_self])
  let hYiso : Y ≅ X ⊞ cokernel f :=
    { hom := biprod.lift g (cokernel.π f)
      inv := biprod.desc f s
      hom_inv_id := by
        rw [biprod.lift_desc]
        simp [s]
      inv_hom_id := by
        ext
        · simp [hfg]
        · simp
        · change (cokernel.π f ≫ biprod.inr ≫ biprod.desc f s ≫ biprod.lift g (cokernel.π f)) ≫
              biprod.fst =
            (cokernel.π f ≫ biprod.inr ≫ 𝟙 (X ⊞ cokernel f)) ≫ biprod.fst
          simp [s, Preadditive.sub_comp, hfg]
        · change (cokernel.π f ≫ biprod.inr ≫ biprod.desc f s ≫ biprod.lift g (cokernel.π f)) ≫
              biprod.snd =
            (cokernel.π f ≫ biprod.inr ≫ 𝟙 (X ⊞ cokernel f)) ≫ biprod.snd
          simp [s, Preadditive.sub_comp] }
  have hadd : TauCeti.frobeniusPerronDim.{0} ℂ Y =
      TauCeti.frobeniusPerronDim.{0} ℂ X + TauCeti.frobeniusPerronDim.{0} ℂ (cokernel f) := by
    rw [TauCeti.frobeniusPerronDim_eq_of_iso.{0} ℂ hYiso,
      TauCeti.frobeniusPerronDim_biprod.{0} ℂ]
  have hcok0 : TauCeti.frobeniusPerronDim.{0} ℂ (cokernel f) = 0 := by linarith
  have hzero : IsZero (cokernel f) := by
    by_contra hne
    have h1 := TauCeti.one_le_frobeniusPerronDim.{0} ℂ hne
    linarith
  have _ : Mono f := (IsSplitMono.mk' ⟨g, hfg⟩).mono
  have _ : Epi f := Preadditive.epi_of_cokernel_zero (hzero.eq_of_tgt _ _)
  have _ : IsIso f := isIso_of_mono_of_epi f
  exact (cancel_epi f).mp (by rw [← Category.assoc, hfg, Category.id_comp, Category.comp_id])

/-- Frobenius–Perron dimension is additive over finite biproducts. -/
theorem frobeniusPerronDim_biproduct {D : Type*} [Category D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [Finite (SimpleClasses D)]
    [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{0} D]
    {ι : Type*} [Fintype ι] (F : ι → D) [HasBiproduct F] :
    TauCeti.frobeniusPerronDim.{0} ℂ (⨁ F) =
      ∑ i : ι, TauCeti.frobeniusPerronDim.{0} ℂ (F i) := by
  let _ : Fintype (SimpleClasses D) := Fintype.ofFinite _
  have hhom : ∀ S : SimpleClasses D,
      Module.finrank ℂ (S.repr ⟶ ⨁ F) = ∑ i : ι, Module.finrank ℂ (S.repr ⟶ F i) := by
    intro S
    let e : (S.repr ⟶ ⨁ F) ≃ₗ[ℂ] (∀ i : ι, S.repr ⟶ F i) :=
      { toFun := fun f i ↦ f ≫ biproduct.π F i
        invFun := fun g ↦ biproduct.lift g
        left_inv := fun f ↦ biproduct.hom_ext _ _ (fun i ↦ by simp)
        right_inv := fun g ↦ funext fun i ↦ by simp
        map_add' := fun f₁ f₂ ↦ funext fun i ↦ by simp
        map_smul' := fun c f ↦ funext fun i ↦ by simp }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hX : ∀ X : D, TauCeti.frobeniusPerronDim.{0} ℂ X =
      ∑ S : SimpleClasses D,
        (Module.finrank ℂ (S.repr ⟶ X) : ℝ) * TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by
    intro X
    rw [TauCeti.frobeniusPerronDim_eq_sum.{0} ℂ X]
    simp
  rw [hX (⨁ F)]
  simp_rw [hhom, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (hX (F i)).symm

omit [MonoidalLinear ℂ C] in
private lemma frobeniusPerronDim_algebra (d : CyclicBosonAlgebra C) [IsFiniteSemisimpleCategory C]
    [Finite (SimpleClasses C)] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{0} C] :
    TauCeti.frobeniusPerronDim.{0} ℂ d.algebra = (d.q : ℝ) := by
  let _ := Abelian.hasFiniteBiproducts (C := C)
  have hpow : ∀ n : ℕ, TauCeti.frobeniusPerronDim.{0} ℂ (gPow d.g n) = 1 := by
    intro n
    induction n with
    | zero => exact TauCeti.frobeniusPerronDim_tensorUnit.{0} (C := C) ℂ
    | succ n ih =>
      rw [gPow_succ, TauCeti.frobeniusPerronDim_tensorObj, ih, d.frobeniusPerronDim_g, mul_one]
  change TauCeti.frobeniusPerronDim.{0} ℂ (⨁ fun k : Fin d.q ↦ gPow d.g k.1) = (d.q : ℝ)
  rw [frobeniusPerronDim_biproduct]
  simp only [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The Frobenius–Perron dimension of a free module `freeMod d.algebra X` equals `FPdim_C(X)`. -/
theorem freeMod_frobeniusPerronDim (d : CyclicBosonAlgebra C) [PivotalCategory C]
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
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
    ∀ X : C,
      TauCeti.frobeniusPerronDim.{0} ℂ ((TauCeti.freeMod d.algebra).obj X) =
        TauCeti.frobeniusPerronDim.{0} ℂ X := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X
  rw [d.mod_frobeniusPerronDim hpos hg_ord ((TauCeti.freeMod d.algebra).obj X)]
  change TauCeti.frobeniusPerronDim.{0} ℂ (d.algebra ⊗ X) / (d.q : ℝ) =
    TauCeti.frobeniusPerronDim.{0} ℂ X
  rw [TauCeti.frobeniusPerronDim_tensorObj, frobeniusPerronDim_algebra d]
  have hq : (d.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
  field_simp [hq]

/-! ### Part 1: Monoidal structure on `freeMod d.algebra` and global FP-dimension -/

/-- The unit isomorphism `𝟙_ (Mod C d.algebra) ≅ (freeMod d.algebra).obj (𝟙_ C)`. -/
def freeModUnitIso (d : CyclicBosonAlgebra C) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    𝟙_ (Mod C d.algebra) ≅ (TauCeti.freeMod d.algebra).obj (𝟙_ C) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  { hom := Mod.Hom.mk' (A := d.algebra) (M := 𝟙_ (Mod C d.algebra))
      (N := (TauCeti.freeMod d.algebra).obj (𝟙_ C)) (ρ_ d.algebra).inv (by
        change μ[d.algebra] ≫ (ρ_ d.algebra).inv =
          d.algebra ◁ (ρ_ d.algebra).inv ≫ ((TauCeti.freeMod d.algebra).obj (𝟙_ C)).mod.smul
        rw [TauCeti.freeMod_smul]
        have hcoh : d.algebra ◁ (ρ_ d.algebra).inv ≫ (α_ d.algebra d.algebra (𝟙_ C)).inv =
            (ρ_ (d.algebra ⊗ d.algebra)).inv := by monoidal_coherence
        rw [reassoc_of% hcoh, rightUnitor_inv_naturality])
    inv := Mod.Hom.mk' (A := d.algebra) (M := (TauCeti.freeMod d.algebra).obj (𝟙_ C))
      (N := 𝟙_ (Mod C d.algebra)) (ρ_ d.algebra).hom (by
        change ((TauCeti.freeMod d.algebra).obj (𝟙_ C)).mod.smul ≫ (ρ_ d.algebra).hom =
          d.algebra ◁ (ρ_ d.algebra).hom ≫ μ[d.algebra]
        rw [TauCeti.freeMod_smul]
        have hcoh : (α_ d.algebra d.algebra (𝟙_ C)).inv ≫ (ρ_ (d.algebra ⊗ d.algebra)).hom =
            d.algebra ◁ (ρ_ d.algebra).hom := by monoidal_coherence
        rw [Category.assoc, rightUnitor_naturality, reassoc_of% hcoh])
    hom_inv_id := by apply Mod.Hom.ext; exact Iso.inv_hom_id (ρ_ d.algebra)
    inv_hom_id := by apply Mod.Hom.ext; exact Iso.hom_inv_id (ρ_ d.algebra) }

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- The underlying morphism of `(freeModUnitIso d).hom` is `(ρ_ d.algebra).inv`. -/
@[simp]
lemma freeModUnitIso_hom_hom (d : CyclicBosonAlgebra C) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    (d.freeModUnitIso).hom.hom = (ρ_ d.algebra).inv := by rfl

private def freeModTensorPre (d : CyclicBosonAlgebra C) (X Y : C) :
    let _ := d.monObj
    (d.algebra ⊗ X) ⊗ (d.algebra ⊗ Y) ⟶ d.algebra ⊗ (X ⊗ Y) :=
  let _ := d.monObj
  (α_ d.algebra X (d.algebra ⊗ Y)).hom ≫
    d.algebra ◁ ((α_ X d.algebra Y).inv ≫ (β_ X d.algebra).hom ▷ Y ≫ (α_ d.algebra X Y).hom) ≫
    (α_ d.algebra d.algebra (X ⊗ Y)).inv ≫ μ[d.algebra] ▷ (X ⊗ Y)

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] in
private lemma braiding_inv_eq_symm_of_transparent (d : CyclicBosonAlgebra C) (Z : C) :
    (β_ d.algebra Z).inv = (β_ Z d.algebra).hom := by
  rw [← Category.id_comp (β_ Z d.algebra).hom, ← Iso.inv_hom_id (β_ d.algebra Z),
    Category.assoc, d.transparent Z, Category.comp_id]

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
private lemma freeModTensorPre_balanced (d : CyclicBosonAlgebra C) (X Y : C) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    ((β_ d.algebra ((TauCeti.freeMod d.algebra).obj X).X).inv ≫
        ((TauCeti.freeMod d.algebra).obj X).mod.smul) ▷
        ((TauCeti.freeMod d.algebra).obj Y).X ≫
        d.freeModTensorPre X Y =
      (α_ ((TauCeti.freeMod d.algebra).obj X).X d.algebra
        ((TauCeti.freeMod d.algebra).obj Y).X).hom ≫
        ((TauCeti.freeMod d.algebra).obj X).X ◁
          ((TauCeti.freeMod d.algebra).obj Y).mod.smul ≫
        d.freeModTensorPre X Y := by
  dsimp only
  let _ := d.monObj
  let _ : IsCommMonObj d.algebra := d.isCommMonObj
  rw [TauCeti.freeMod_smul, TauCeti.freeMod_smul]
  dsimp only [freeModTensorPre]
  let A := d.algebra
  have htr : (β_ A (A ⊗ X)).inv = (β_ (A ⊗ X) A).hom :=
    braiding_inv_eq_symm_of_transparent d (A ⊗ X)
  change ((β_ A (A ⊗ X)).inv ≫ (α_ A A X).inv ≫ μ[A] ▷ X) ▷ (A ⊗ Y) ≫
      (α_ A X (A ⊗ Y)).hom ≫
      A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
      (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
    (α_ (A ⊗ X) A (A ⊗ Y)).hom ≫
      (A ⊗ X) ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y) ≫
      (α_ A X (A ⊗ Y)).hom ≫
      A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
      (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y)
  rw [htr, braiding_tensor_left_hom]
  have hcomm : (β_ A A).hom ≫ μ[A] = μ[A] := IsCommMonObj.mul_comm (X := A)
  have hLHS : (((α_ A X A).hom ≫ A ◁ (β_ X A).hom ≫ (α_ A A X).inv ≫
      (β_ A A).hom ▷ X ≫ (α_ A A X).hom) ≫ (α_ A A X).inv ≫ μ[A] ▷ X) ▷ (A ⊗ Y) ≫
      (α_ A X (A ⊗ Y)).hom ≫
      A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
      (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
    (α_ (A ⊗ X) A (A ⊗ Y)).hom ≫
      (α_ A X (A ⊗ (A ⊗ Y))).hom ≫
      A ◁ ((α_ X A (A ⊗ Y)).inv ≫ (β_ X A).hom ▷ (A ⊗ Y) ≫
        (α_ A X (A ⊗ Y)).hom ≫ A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
        (α_ A A (X ⊗ Y)).inv) ≫
      (α_ A (A ⊗ A) (X ⊗ Y)).inv ≫
      ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) ▷ (X ⊗ Y) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hcomm' : (β_ A A).hom ▷ X ≫ μ[A] ▷ X = μ[A] ▷ X := by
      rw [← comp_whiskerRight, hcomm]
    rw [hcomm']
    simp only [comp_whiskerRight, Category.assoc]
    have h1 : (μ[A] ▷ X) ▷ (A ⊗ Y) ≫ (α_ A X (A ⊗ Y)).hom =
        (α_ (A ⊗ A) X (A ⊗ Y)).hom ≫ μ[A] ▷ (X ⊗ (A ⊗ Y)) :=
      associator_naturality_left μ[A] X (A ⊗ Y)
    rw [reassoc_of% h1, ← whisker_exchange_assoc]
    have h2 : μ[A] ▷ (A ⊗ (X ⊗ Y)) ≫ (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
        (α_ (A ⊗ A) A (X ⊗ Y)).inv ≫ (μ[A] ▷ A ≫ μ[A]) ▷ (X ⊗ Y) := by
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight]
    rw [h2]
    have h3 : (α_ A A X).inv ▷ (A ⊗ Y) ≫ (α_ (A ⊗ A) X (A ⊗ Y)).hom =
        (α_ A (A ⊗ X) (A ⊗ Y)).hom ≫ A ◁ (α_ A X (A ⊗ Y)).hom ≫
          (α_ A A (X ⊗ (A ⊗ Y))).inv := by monoidal_coherence
    rw [reassoc_of% h3]
    have h4 : (α_ A A (X ⊗ (A ⊗ Y))).inv ≫ (A ⊗ A) ◁ ((α_ X A Y).inv ≫
          (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫ (α_ (A ⊗ A) A (X ⊗ Y)).inv =
        A ◁ (A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
          (α_ A A (X ⊗ Y)).inv) ≫ (α_ A (A ⊗ A) (X ⊗ Y)).inv ≫
          (α_ A A A).inv ▷ (X ⊗ Y) := by
      rw [← associator_inv_naturality_right_assoc]
      have hp : (α_ A A (A ⊗ (X ⊗ Y))).inv ≫ (α_ (A ⊗ A) A (X ⊗ Y)).inv =
          A ◁ (α_ A A (X ⊗ Y)).inv ≫ (α_ A (A ⊗ A) (X ⊗ Y)).inv ≫
            (α_ A A A).inv ▷ (X ⊗ Y) := by monoidal_coherence
      rw [hp, ← whiskerLeft_comp_assoc]
    rw [reassoc_of% h4]
    have hfront : (α_ A X A).hom ▷ (A ⊗ Y) ≫ (A ◁ (β_ X A).hom) ▷ (A ⊗ Y) ≫
        (α_ A (A ⊗ X) (A ⊗ Y)).hom ≫ A ◁ (α_ A X (A ⊗ Y)).hom =
        (α_ (A ⊗ X) A (A ⊗ Y)).hom ≫ (α_ A X (A ⊗ (A ⊗ Y))).hom ≫
        A ◁ ((α_ X A (A ⊗ Y)).inv ≫ (β_ X A).hom ▷ (A ⊗ Y) ≫ (α_ A X (A ⊗ Y)).hom) := by
      rw [associator_naturality_middle_assoc]
      have ha : (α_ A X A).hom ▷ (A ⊗ Y) ≫ (α_ A (X ⊗ A) (A ⊗ Y)).hom =
          (α_ (A ⊗ X) A (A ⊗ Y)).hom ≫ (α_ A X (A ⊗ (A ⊗ Y))).hom ≫
            A ◁ (α_ X A (A ⊗ Y)).inv := by monoidal_coherence
      rw [reassoc_of% ha, ← whiskerLeft_comp, ← whiskerLeft_comp]
    rw [reassoc_of% hfront, ← whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
      comp_whiskerRight]
  rw [hLHS]
  have hRHS : (α_ (A ⊗ X) A (A ⊗ Y)).hom ≫
      (A ⊗ X) ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y) ≫
      (α_ A X (A ⊗ Y)).hom ≫
      A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
      (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
    (α_ (A ⊗ X) A (A ⊗ Y)).hom ≫
      (α_ A X (A ⊗ (A ⊗ Y))).hom ≫
      A ◁ ((α_ X A (A ⊗ Y)).inv ≫ (β_ X A).hom ▷ (A ⊗ Y) ≫
        (α_ A X (A ⊗ Y)).hom ≫ A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
        (α_ A A (X ⊗ Y)).inv) ≫
      (α_ A (A ⊗ A) (X ⊗ Y)).inv ≫
      (A ◁ μ[A] ≫ μ[A]) ▷ (X ⊗ Y) := by
    rw [associator_naturality_right_assoc]
    congr 1; congr 1
    rw [← whiskerLeft_comp_assoc]
    have hmid : X ◁ ((α_ A A Y).inv ≫ μ[A] ▷ Y) ≫
        (α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom =
      (α_ X A (A ⊗ Y)).inv ≫ (β_ X A).hom ▷ (A ⊗ Y) ≫
        (α_ A X (A ⊗ Y)).hom ≫ A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
        (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) := by
      have hnat1 : X ◁ (μ[A] ▷ Y) ≫ (α_ X A Y).inv ≫ (β_ X A).hom ▷ Y =
          (α_ X (A ⊗ A) Y).inv ≫ (X ◁ μ[A] ≫ (β_ X A).hom) ▷ Y := by
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
      have hnat2 : (X ◁ μ[A] ≫ (β_ X A).hom) ▷ Y =
          ((β_ X (A ⊗ A)).hom ≫ μ[A] ▷ X) ▷ Y := by
        rw [BraidedCategory.braiding_naturality_right]
      have hnat3 : ((β_ X (A ⊗ A)).hom ≫ μ[A] ▷ X) ▷ Y ≫ (α_ A X Y).hom =
          (β_ X (A ⊗ A)).hom ▷ Y ≫ (α_ (A ⊗ A) X Y).hom ≫ μ[A] ▷ (X ⊗ Y) := by
        rw [comp_whiskerRight_assoc, associator_naturality_left]
      rw [whiskerLeft_comp_assoc, reassoc_of% hnat1, hnat2, hnat3, braiding_tensor_right_hom]
      have hc1 : X ◁ (α_ A A Y).inv ≫ (α_ X (A ⊗ A) Y).inv ≫
          ((α_ X A A).inv ≫ (β_ X A).hom ▷ A ≫ (α_ A X A).hom ≫
            A ◁ (β_ X A).hom ≫ (α_ A A X).inv) ▷ Y ≫ (α_ (A ⊗ A) X Y).hom =
          (α_ X A (A ⊗ Y)).inv ≫ (β_ X A).hom ▷ (A ⊗ Y) ≫
            (α_ A X (A ⊗ Y)).hom ≫ A ◁ ((α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom) ≫
            (α_ A A (X ⊗ Y)).inv := by
        simp only [comp_whiskerRight, Category.assoc]
        have ha1 : X ◁ (α_ A A Y).inv ≫ (α_ X (A ⊗ A) Y).inv ≫ (α_ X A A).inv ▷ Y =
            (α_ X A (A ⊗ Y)).inv ≫ (α_ (X ⊗ A) A Y).inv := by monoidal_coherence
        rw [reassoc_of% ha1, ← associator_inv_naturality_left_assoc]
        have ha2 : (α_ (A ⊗ X) A Y).inv ≫ (α_ A X A).hom ▷ Y =
            (α_ A X (A ⊗ Y)).hom ≫ A ◁ (α_ X A Y).inv ≫ (α_ A (X ⊗ A) Y).inv := by
          monoidal_coherence
        rw [reassoc_of% ha2]
        slice_lhs 5 6 => rw [← associator_inv_naturality_middle]
        simp only [Category.assoc]
        have ha3 : (α_ A (A ⊗ X) Y).inv ≫ (α_ A A X).inv ▷ Y ≫ (α_ (A ⊗ A) X Y).hom =
            A ◁ (α_ A X Y).hom ≫ (α_ A A (X ⊗ Y)).inv := by monoidal_coherence
        rw [ha3, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
      rw [reassoc_of% hc1]
    rw [hmid, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight]
    simp only [whiskerLeft_comp, Category.assoc]
  rw [hRHS]
  have hass : (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] = A ◁ μ[A] ≫ μ[A] := by
    rw [MonObj.mul_assoc]; simp only [Iso.inv_hom_id_assoc]
  rw [hass]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] in
private lemma freeModTensorPre_smul (d : CyclicBosonAlgebra C) (X Y : C) :
    let _ := d.monObj
    (α_ d.algebra (d.algebra ⊗ X) (d.algebra ⊗ Y)).inv ≫
        ((α_ d.algebra d.algebra X).inv ≫ μ[d.algebra] ▷ X) ▷ (d.algebra ⊗ Y) ≫
        d.freeModTensorPre X Y =
      d.algebra ◁ d.freeModTensorPre X Y ≫
        (α_ d.algebra d.algebra (X ⊗ Y)).inv ≫ μ[d.algebra] ▷ (X ⊗ Y) := by
  dsimp only
  let _ := d.monObj
  let A := d.algebra
  dsimp only [freeModTensorPre]
  let σ : X ⊗ (A ⊗ Y) ⟶ A ⊗ (X ⊗ Y) :=
    (α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫ (α_ A X Y).hom
  change (α_ A (A ⊗ X) (A ⊗ Y)).inv ≫
      ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ (A ⊗ Y) ≫
      (α_ A X (A ⊗ Y)).hom ≫ A ◁ σ ≫ (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
    A ◁ ((α_ A X (A ⊗ Y)).hom ≫ A ◁ σ ≫ (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y)) ≫
      (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y)
  rw [comp_whiskerRight_assoc, associator_naturality_left_assoc]
  slice_lhs 4 5 => rw [← whisker_exchange]
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight]
  have h1 : (α_ A (A ⊗ X) (A ⊗ Y)).inv ≫ (α_ A A X).inv ▷ (A ⊗ Y) ≫
      (α_ (A ⊗ A) X (A ⊗ Y)).hom =
      A ◁ (α_ A X (A ⊗ Y)).hom ≫ (α_ A A (X ⊗ (A ⊗ Y))).inv := by monoidal_coherence
  rw [reassoc_of% h1, ← associator_inv_naturality_right_assoc]
  have h2 : (α_ A A (A ⊗ (X ⊗ Y))).inv ≫ (α_ (A ⊗ A) A (X ⊗ Y)).inv =
      A ◁ (α_ A A (X ⊗ Y)).inv ≫ (α_ A (A ⊗ A) (X ⊗ Y)).inv ≫
        (α_ A A A).inv ▷ (X ⊗ Y) := by monoidal_coherence
  rw [reassoc_of% h2]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  have hass : (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] = A ◁ μ[A] ≫ μ[A] := by
    rw [MonObj.mul_assoc]; simp only [Iso.inv_hom_id_assoc]
  rw [hass]

/-- The strong monoidal tensor isomorphism
`freeMod d.algebra X ⊗ freeMod d.algebra Y ≅ freeMod d.algebra (X ⊗ Y)`. -/
def freeModTensorIso (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) (X Y : C) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    (TauCeti.freeMod d.algebra).obj X ⊗ (TauCeti.freeMod d.algebra).obj Y ≅
      (TauCeti.freeMod d.algebra).obj (X ⊗ Y) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z) := preservesColimits_tensorLeft
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight Z) :=
    preservesColimits_tensorRight
  let _ : Abelian (Mod C d.algebra) := modAbelian; let _ : Linear ℂ (Mod C d.algebra) := modLinear
  let _ := modMonoidalPreadditive (A := d.algebra); let _ := modMonoidalLinear (A := d.algebra)
  let _ := modFiniteDimensional (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let FX := (TauCeti.freeMod d.algebra).obj X
  let FY := (TauCeti.freeMod d.algebra).obj Y
  let FXY := (TauCeti.freeMod d.algebra).obj (X ⊗ Y)
  let hhom : FX ⊗ FY ⟶ FXY :=
    Mod.Hom.mk' (A := d.algebra) (M := FX ⊗ FY) (N := FXY)
      (Mod.tensorDesc (M := FX) (N := FY) (d.freeModTensorPre X Y)
        (d.freeModTensorPre_balanced X Y))
      (by
        change (FX ⊗ FY).mod.smul ≫
            Mod.tensorDesc (M := FX) (N := FY) (d.freeModTensorPre X Y)
              (d.freeModTensorPre_balanced X Y) =
          d.algebra ◁ Mod.tensorDesc (M := FX) (N := FY) (d.freeModTensorPre X Y)
              (d.freeModTensorPre_balanced X Y) ≫ FXY.mod.smul
        rw [← cancel_epi (d.algebra ◁ Mod.tensorπ FX FY),
          Mod.whiskerLeft_tensorπ_smul_assoc, ← whiskerLeft_comp_assoc,
          Mod.tensorπ_tensorDesc]
        dsimp only [FX, FY, FXY]
        rw [TauCeti.freeMod_smul, TauCeti.freeMod_smul]
        exact d.freeModTensorPre_smul X Y)
  let hinv : FXY ⟶ FX ⊗ FY :=
    TauCeti.freeModDesc d.algebra (FX ⊗ FY)
      ((TauCeti.freeModι d.algebra X ⊗ₘ TauCeti.freeModι d.algebra Y) ≫ Mod.tensorπ FX FY)
  have hinv_hom : hinv ≫ hhom = 𝟙 FXY := by
    apply TauCeti.freeMod_hom_ext
    rw [Mod.comp_hom', Mod.id_hom', Category.comp_id, ← Category.assoc]
    have hdesc : TauCeti.freeModι d.algebra (X ⊗ Y) ≫ hinv.hom =
        (TauCeti.freeModι d.algebra X ⊗ₘ TauCeti.freeModι d.algebra Y) ≫ Mod.tensorπ FX FY :=
      TauCeti.freeModι_desc d.algebra (FX ⊗ FY) _
    have hhom_eq : hhom.hom =
        Mod.tensorDesc (M := FX) (N := FY) (d.freeModTensorPre X Y)
          (d.freeModTensorPre_balanced X Y) := rfl
    rw [hdesc, Category.assoc, hhom_eq, Mod.tensorπ_tensorDesc]
    dsimp only [freeModTensorPre]
    rw [TauCeti.freeModι_def, TauCeti.freeModι_def, TauCeti.freeModι_def,
      MonoidalCategory.tensorHom_def_assoc, comp_whiskerRight_assoc, whiskerLeft_comp_assoc]
    have h2 : (η[d.algebra] ▷ X) ▷ (d.algebra ⊗ Y) ≫
        (α_ d.algebra X (d.algebra ⊗ Y)).hom =
        (α_ (𝟙_ C) X (d.algebra ⊗ Y)).hom ≫ η[d.algebra] ▷ (X ⊗ (d.algebra ⊗ Y)) :=
      associator_naturality_left η[d.algebra] X (d.algebra ⊗ Y)
    have h3 : (𝟙_ C ⊗ X) ◁ (η[d.algebra] ▷ Y) ≫
        (α_ (𝟙_ C) X (d.algebra ⊗ Y)).hom =
        (α_ (𝟙_ C) X (𝟙_ C ⊗ Y)).hom ≫ 𝟙_ C ◁ (X ◁ (η[d.algebra] ▷ Y)) :=
      associator_naturality_right (𝟙_ C) X (η[d.algebra] ▷ Y)
    slice_lhs 2 4 =>
      rw [← whisker_exchange]
    simp only [Category.assoc]
    have hswap : (η[d.algebra] ▷ X) ▷ (𝟙_ C ⊗ Y) ≫ (d.algebra ⊗ X) ◁ (η[d.algebra] ▷ Y) =
        (𝟙_ C ⊗ X) ◁ (η[d.algebra] ▷ Y) ≫ (η[d.algebra] ▷ X) ▷ (d.algebra ⊗ Y) :=
      (whisker_exchange (η[d.algebra] ▷ X) (η[d.algebra] ▷ Y)).symm
    have hswap2 : η[d.algebra] ▷ (X ⊗ (d.algebra ⊗ Y)) ≫
        d.algebra ◁ ((α_ X d.algebra Y).inv ≫ (β_ X d.algebra).hom ▷ Y ≫ (α_ d.algebra X Y).hom) =
        𝟙_ C ◁ ((α_ X d.algebra Y).inv ≫ (β_ X d.algebra).hom ▷ Y ≫ (α_ d.algebra X Y).hom) ≫
        η[d.algebra] ▷ (d.algebra ⊗ (X ⊗ Y)) :=
      (whisker_exchange _ _).symm
    rw [reassoc_of% hswap, reassoc_of% h2, reassoc_of% h3, reassoc_of% hswap2]
    have h4 : X ◁ (η[d.algebra] ▷ Y) ≫ (α_ X d.algebra Y).inv ≫
        (β_ X d.algebra).hom ▷ Y ≫ (α_ d.algebra X Y).hom =
        (α_ X (𝟙_ C) Y).inv ≫ (β_ X (𝟙_ C)).hom ▷ Y ≫ (α_ (𝟙_ C) X Y).hom ≫
          η[d.algebra] ▷ (X ⊗ Y) := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
        associator_naturality_left]
    rw [← whiskerLeft_comp_assoc, h4, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc]
    have hswap3 : 𝟙_ C ◁ (η[d.algebra] ▷ (X ⊗ Y)) ≫ η[d.algebra] ▷ (d.algebra ⊗ (X ⊗ Y)) =
        η[d.algebra] ▷ (𝟙_ C ⊗ (X ⊗ Y)) ≫ d.algebra ◁ (η[d.algebra] ▷ (X ⊗ Y)) :=
      whisker_exchange _ _
    rw [reassoc_of% hswap3, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
    have hημ : η[d.algebra] ▷ 𝟙_ C ≫ d.algebra ◁ η[d.algebra] ≫ μ[d.algebra] =
        (λ_ (𝟙_ C)).hom ≫ η[d.algebra] := by
      rw [MonObj.mul_one, rightUnitor_naturality]
      have hlr : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by monoidal_coherence
      rw [hlr]
    rw [hημ, comp_whiskerRight]
    have hcoh : (λ_ X).inv ▷ Y ≫ (𝟙_ C ⊗ X) ◁ (λ_ Y).inv ≫
        (α_ (𝟙_ C) X (𝟙_ C ⊗ Y)).hom ≫
        𝟙_ C ◁ ((α_ X (𝟙_ C) Y).inv ≫ (β_ X (𝟙_ C)).hom ▷ Y ≫ (α_ (𝟙_ C) X Y).hom) ≫
        (α_ (𝟙_ C) (𝟙_ C) (X ⊗ Y)).inv ≫ (λ_ (𝟙_ C)).hom ▷ (X ⊗ Y) =
        (λ_ (X ⊗ Y)).inv := by
      have hbr : (β_ X (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
        rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hbr]
      monoidal_coherence
    have hunit : (λ_ X).inv ▷ Y ≫ (𝟙_ C ⊗ X) ◁ (λ_ Y).inv ≫
        (α_ (𝟙_ C) X (𝟙_ C ⊗ Y)).hom ≫
        𝟙_ C ◁ (α_ X (𝟙_ C) Y).inv ≫ 𝟙_ C ◁ ((β_ X (𝟙_ C)).hom ▷ Y) ≫
        𝟙_ C ◁ (α_ (𝟙_ C) X Y).hom ≫ (α_ (𝟙_ C) (𝟙_ C) (X ⊗ Y)).inv ≫
        (λ_ (𝟙_ C)).hom ▷ (X ⊗ Y) = (λ_ (X ⊗ Y)).inv := by
      simpa only [whiskerLeft_comp, Category.assoc] using hcoh
    rw [reassoc_of% hunit]
  { hom := hhom
    inv := hinv
    inv_hom_id := hinv_hom
    hom_inv_id := by
      apply comp_eq_id_of_splitMono_of_fpDim_eq hinv hhom hinv_hom
      rw [TauCeti.frobeniusPerronDim_tensorObj,
        d.freeMod_frobeniusPerronDim hpos hg_ord (X ⊗ Y),
        d.freeMod_frobeniusPerronDim hpos hg_ord X,
        d.freeMod_frobeniusPerronDim hpos hg_ord Y,
        TauCeti.frobeniusPerronDim_tensorObj] }

/-- The `ℂ`-linear equivalence `((freeMod d.algebra).obj X ⟶ M) ≃ₗ[ℂ] (X ⟶ M.X)`. -/
def freeModHomLinearEquiv (d : CyclicBosonAlgebra C) (X : C) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra)
    ∀ M : Mod C d.algebra,
      ((TauCeti.freeMod d.algebra).obj X ⟶ M) ≃ₗ[ℂ] (X ⟶ M.X) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z) := preservesColimits_tensorLeft
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight Z) :=
    preservesColimits_tensorRight
  let _ : Abelian (Mod C d.algebra) := modAbelian; let _ : Linear ℂ (Mod C d.algebra) := modLinear
  fun M ↦
    { toEquiv := TauCeti.freeModHomEquiv d.algebra X M
      map_add' := fun f g ↦ by
        simp only [Equiv.toFun_as_coe, TauCeti.freeModHomEquiv_apply, modPreadditive_add_hom,
          Preadditive.comp_add]
      map_smul' := fun c f ↦ by
        simp only [Equiv.toFun_as_coe, TauCeti.freeModHomEquiv_apply, modLinear_smul_hom,
          Linear.comp_smul, RingHom.id_apply] }

/-- Global Frobenius–Perron dimension of `Mod C d.algebra` is `FPdim(C) / d.q`. -/
theorem mod_frobeniusPerronGlobalDim (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]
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
    TauCeti.frobeniusPerronGlobalDim.{0} ℂ (Mod C d.algebra) =
      TauCeti.frobeniusPerronGlobalDim.{0} ℂ C / (d.q : ℝ) := by
  dsimp only
  let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
  let _ := modLinear (A := d.algebra); let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (A := d.algebra); let _ := modFiniteDimensional (A := d.algebra)
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Fintype (SimpleClasses (Mod C d.algebra)) := Fintype.ofFinite _
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  have hq : (d.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
  have hgl : TauCeti.frobeniusPerronGlobalDim.{0} ℂ (Mod C d.algebra) =
      ∑ S : SimpleClasses (Mod C d.algebra), TauCeti.frobeniusPerronDim.{0} ℂ S.repr ^ 2 :=
    TauCeti.frobeniusPerronGlobalDim_def (C := Mod C d.algebra) ℂ
  rw [eq_div_iff hq, mul_comm]
  change (d.q : ℝ) * TauCeti.frobeniusPerronGlobalDim.{0} ℂ (Mod C d.algebra) =
    TauCeti.frobeniusPerronGlobalDim.{0} ℂ C
  rw [hgl, TauCeti.frobeniusPerronGlobalDim_def ℂ, Finset.mul_sum]
  have h1 : ∀ M : SimpleClasses (Mod C d.algebra),
      (d.q : ℝ) * TauCeti.frobeniusPerronDim.{0} ℂ M.repr ^ 2 =
        TauCeti.frobeniusPerronDim.{0} ℂ M.repr *
          TauCeti.frobeniusPerronDim.{0} ℂ M.repr.X := by
    intro M
    rw [d.mod_frobeniusPerronDim hpos hg_ord M.repr]
    field_simp [hq]
  simp_rw [h1]
  have hM : ∀ M : SimpleClasses (Mod C d.algebra),
      TauCeti.frobeniusPerronDim.{0} ℂ M.repr.X =
        ∑ S : SimpleClasses C,
          (Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
            TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by
    intro M
    simp [TauCeti.frobeniusPerronDim_eq_sum.{0} ℂ M.repr.X]
  simp_rw [hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hadj : ∀ M : SimpleClasses (Mod C d.algebra),
      Module.finrank ℂ (S.repr ⟶ M.repr.X) =
        Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) := fun M ↦
    (d.freeModHomLinearEquiv S.repr M.repr).finrank_eq.symm
  have hFS : TauCeti.frobeniusPerronDim.{0} ℂ ((TauCeti.freeMod d.algebra).obj S.repr) =
      ∑ M : SimpleClasses (Mod C d.algebra),
        (Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) : ℝ) *
          TauCeti.frobeniusPerronDim.{0} ℂ M.repr := by
    simp [TauCeti.frobeniusPerronDim_eq_sum.{0} ℂ ((TauCeti.freeMod d.algebra).obj S.repr)]
  calc ∑ M : SimpleClasses (Mod C d.algebra),
        TauCeti.frobeniusPerronDim.{0} ℂ M.repr *
          ((Module.finrank ℂ (S.repr ⟶ M.repr.X) : ℝ) *
            TauCeti.frobeniusPerronDim.{0} ℂ S.repr)
      = (∑ M : SimpleClasses (Mod C d.algebra),
          (Module.finrank ℂ ((TauCeti.freeMod d.algebra).obj S.repr ⟶ M.repr) : ℝ) *
            TauCeti.frobeniusPerronDim.{0} ℂ M.repr) *
          TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [hadj M]; ring
    _ = TauCeti.frobeniusPerronDim.{0} ℂ ((TauCeti.freeMod d.algebra).obj S.repr) *
          TauCeti.frobeniusPerronDim.{0} ℂ S.repr := by rw [← hFS]
    _ = TauCeti.frobeniusPerronDim.{0} ℂ S.repr ^ 2 := by
        rw [d.freeMod_frobeniusPerronDim hpos hg_ord S.repr, sq]

/-! ### Part 2: Nilpotency descent to `Mod C d.algebra` -/

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
private lemma exists_simple_hom_freeMod_of_nonzero (d : CyclicBosonAlgebra C)
    [IsFiniteSemisimpleCategory C] :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    ∀ {M : Mod C d.algebra} [Simple M] {X : C}
      (f : M ⟶ (TauCeti.freeMod d.algebra).obj X), f ≠ 0 →
      ∃ S : SimpleClasses C,
        (∃ g : S.repr ⟶ X, g ≠ 0) ∧
          (∃ h : M ⟶ (TauCeti.freeMod d.algebra).obj S.repr, h ≠ 0) := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z) := preservesColimits_tensorLeft
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight Z) :=
    preservesColimits_tensorRight
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  intro M _ X f hf
  obtain ⟨ι, hι, s, hs, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hs; let _ := hbf
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : ∑ i : ι, (e.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ e.inv) = 𝟙 X := by
    have hb : ∑ i : ι, biproduct.π s i ≫ biproduct.ι s i = 𝟙 (⨁ s) := biproduct.total
    calc ∑ i : ι, (e.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ e.inv)
        = e.hom ≫ ∑ i : ι, ((biproduct.π s i ≫ biproduct.ι s i) ≫ e.inv) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Category.assoc]
      _ = e.hom ≫ (∑ i : ι, biproduct.π s i ≫ biproduct.ι s i) ≫ e.inv := by
          rw [Preadditive.sum_comp]
      _ = e.hom ≫ 𝟙 (⨁ s) ≫ e.inv := by rw [hb]
      _ = 𝟙 X := by rw [Category.id_comp, e.hom_inv_id]
  have hex : ∃ i : ι, f ≫ (TauCeti.freeMod d.algebra).map (e.hom ≫ biproduct.π s i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    apply Mod.Hom.ext
    rw [modPreadditive_zero_hom]
    have hcomp : f.hom = f.hom ≫ d.algebra ◁ (𝟙 X) := by
      rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [hcomp, ← hsum, whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrArg Mod.Hom.hom (hall i)
    rw [Mod.comp_hom', modPreadditive_zero_hom] at hi
    change f.hom ≫ d.algebra ◁ (e.hom ≫ biproduct.π s i) = 0 at hi
    have hsplit : d.algebra ◁ (e.hom ≫ biproduct.π s i ≫ biproduct.ι s i ≫ e.inv) =
        d.algebra ◁ (e.hom ≫ biproduct.π s i) ≫ d.algebra ◁ (biproduct.ι s i ≫ e.inv) := by
      rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hsplit, ← Category.assoc, hi, zero_comp]
  obtain ⟨i, hi⟩ := hex
  let S : SimpleClasses C := SimpleClasses.classOf (s i)
  have eS : s i ≅ S.repr := (SimpleClasses.classOfReprIso (s i)).symm
  refine ⟨S, ⟨eS.inv ≫ biproduct.ι s i ≫ e.inv, ?_⟩,
    ⟨f ≫ (TauCeti.freeMod d.algebra).map (e.hom ≫ biproduct.π s i ≫ eS.hom), ?_⟩⟩
  · intro h0
    have h2 : (eS.inv ≫ biproduct.ι s i ≫ e.inv) ≫ (e.hom ≫ biproduct.π s i) = 0 := by
      rw [h0, zero_comp]
    simp only [Category.assoc] at h2
    rw [Iso.inv_hom_id_assoc, biproduct.ι_π_self, Category.comp_id] at h2
    exact (Simple.not_isZero S.repr)
      ((Limits.IsZero.iff_id_eq_zero _).mpr (by rw [← eS.inv_hom_id, h2, zero_comp]))
  · intro h0
    apply hi
    have h1 : f ≫ (TauCeti.freeMod d.algebra).map (e.hom ≫ biproduct.π s i) =
        (f ≫ (TauCeti.freeMod d.algebra).map (e.hom ≫ biproduct.π s i ≫ eS.hom)) ≫
          (TauCeti.freeMod d.algebra).map eS.inv := by
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc, eS.hom_inv_id,
        Category.comp_id]
    rw [h1, h0, zero_comp]

private lemma exists_nonzero_hom_dual_freeMod (d : CyclicBosonAlgebra C)
    [IsFiniteSemisimpleCategory C] :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    ∀ {M : Mod C d.algebra} [Simple M] {S : C} [Simple S],
      (∃ f : M ⟶ (TauCeti.freeMod d.algebra).obj S, f ≠ 0) →
        ∃ h : Mᘁ ⟶ (TauCeti.freeMod d.algebra).obj Sᘁ, h ≠ 0 := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z) := preservesColimits_tensorLeft
  let _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight Z) :=
    preservesColimits_tensorRight
  let _ : Abelian (Mod C d.algebra) := modAbelian (C := C) (A := d.algebra)
  let _ : MonoidalPreadditive (Mod C d.algebra) := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  rintro M _ S _ ⟨f, hf⟩
  obtain ⟨g, hg⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mp ⟨f, hf⟩
  have hg' : (TauCeti.freeModHomEquiv d.algebra S M g : S ⟶ M.X) ≠ 0 := by
    intro h0
    apply hg
    have hzero :
        TauCeti.freeModHomEquiv d.algebra S M (0 : (TauCeti.freeMod d.algebra).obj S ⟶ M) = 0 := by
      simp [TauCeti.freeModHomEquiv_apply, modPreadditive_zero_hom]
    exact (TauCeti.freeModHomEquiv d.algebra S M).injective (h0.trans hzero.symm)
  have hmate : (TauCeti.freeModHomEquiv d.algebra S M g)ᘁ ≠ 0 := by
    intro h0
    exact hg' (rightAdjointMate_injective (h0.trans rightAdjointMate_zero.symm))
  have _ : Simple Sᘁ := inferInstance
  obtain ⟨k, hk⟩ := (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mpr ⟨_, hmate⟩
  let k' : (TauCeti.freeMod d.algebra).obj Sᘁ ⟶ Mᘁ :=
    (TauCeti.freeModHomEquiv d.algebra Sᘁ Mᘁ).symm k
  have hk' : k' ≠ 0 := by
    intro h0
    apply hk
    have h1 : k = TauCeti.freeModHomEquiv d.algebra Sᘁ Mᘁ
        (0 : (TauCeti.freeMod d.algebra).obj Sᘁ ⟶ Mᘁ) := by
      rw [← h0]
      exact ((TauCeti.freeModHomEquiv d.algebra Sᘁ Mᘁ).apply_symm_apply k).symm
    exact h1.trans
      (by rw [TauCeti.freeModHomEquiv_apply, modPreadditive_zero_hom, comp_zero]; rfl)
  have _ : Simple Mᘁ := inferInstance
  exact (exists_nonzero_from_simple_iff_exists_nonzero_to_simple).mpr ⟨k', hk'⟩

/-- Nilpotency descends along cyclic de-equivariantization: if `C` is nilpotent, so is
`Mod C d.algebra`. -/
theorem isNilpotentFusion_mod (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C))
    (hnilp : IsNilpotentFusion C) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := d.invertibleOrder ℂ
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    IsNilpotentFusion (Mod C d.algebra) := by
  intro _ _ _ _ _ _ _ _
  let _ : Linear ℂ (Mod C d.algebra) := modLinear (A := d.algebra)
  let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (A := d.algebra); let _ := modFiniteDimensional (A := d.algebra)
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  have htensor_mono : ∀ {A B P Q : Mod C d.algebra} [Simple A] [Simple B]
      (f : A ⟶ P) (g : B ⟶ Q), f ≠ 0 → g ≠ 0 → Mono (f ⊗ₘ g) := by
    intro A B P Q _ _ f g hf hg
    have _ : IsSplitMono f := isSplitMono_of_nonzero_from_simple hf
    have _ : IsSplitMono g := isSplitMono_of_nonzero_from_simple hg
    have _ : IsSplitMono (f ⊗ₘ g) := IsSplitMono.mk'
      ⟨retraction f ⊗ₘ retraction g, by
        rw [tensorHom_comp_tensorHom, IsSplitMono.id, IsSplitMono.id, tensorHom_id,
          id_whiskerRight]⟩
    infer_instance
  have hstep : ∀ n : ℕ, ∀ M ∈ upperCentralSeriesSimpleSet (Mod C d.algebra) n,
      ∃ S ∈ upperCentralSeriesSimpleSet C n,
        ∃ f : M.repr ⟶ (TauCeti.freeMod d.algebra).obj S.repr, f ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro M _
      let sec : M.repr ⟶ (TauCeti.freeMod d.algebra).obj M.repr.X :=
        (d.maschkeSection ℂ).app M.repr
      have hsec : sec ≠ 0 := by
        intro h0
        have h1 : sec ≫ (TauCeti.freeModAdjunction d.algebra).counit.app M.repr = 𝟙 M.repr :=
          d.maschkeSection_comp_counit ℂ M.repr
        have h1' : (𝟙 M.repr : M.repr ⟶ M.repr) = 0 := calc
          𝟙 M.repr = sec ≫ (TauCeti.freeModAdjunction d.algebra).counit.app M.repr := h1.symm
          _ = (0 : M.repr ⟶ (TauCeti.freeMod d.algebra).obj M.repr.X) ≫
              (TauCeti.freeModAdjunction d.algebra).counit.app M.repr := by rw [h0]
          _ = 0 := Limits.zero_comp
        exact (Simple.not_isZero M.repr) ((Limits.IsZero.iff_id_eq_zero _).mpr h1')
      obtain ⟨S, _, h, hh⟩ := exists_simple_hom_freeMod_of_nonzero d sec hsec
      exact ⟨S, Set.mem_univ S, h, hh⟩
    | succ n ih =>
      intro U hU
      rw [upperCentralSeriesSimpleSet_succ, mem_adjointSimpleClosure_iff] at hU
      induction hU with
      | of_tensor_rightDual M U hM g hg =>
        obtain ⟨S, hS, f, hf⟩ := ih M hM
        obtain ⟨fd, hfd⟩ := exists_nonzero_hom_dual_freeMod d ⟨f, hf⟩
        let ι : M.repr ⊗ M.reprᘁ ⟶ (TauCeti.freeMod d.algebra).obj (S.repr ⊗ S.reprᘁ) :=
          (f ⊗ₘ fd) ≫ (d.freeModTensorIso hpos hg_ord S.repr S.reprᘁ).hom
        have _ : Mono (f ⊗ₘ fd) := htensor_mono f fd hf hfd
        have _ : Mono ι := mono_comp _ _
        have hgι : g ≫ ι ≠ 0 := fun h0 ↦ hg ((cancel_mono ι).mp (by simpa using h0))
        obtain ⟨T, ⟨k, hk⟩, ⟨h, hh⟩⟩ := exists_simple_hom_freeMod_of_nonzero d (g ≫ ι) hgι
        exact ⟨T, AdjointSimpleClosurePred.of_tensor_rightDual S T hS k hk, h, hh⟩
      | of_tensor A B U g _ _ hg ihA ihB =>
        obtain ⟨SA, hSA, fA, hfA⟩ := ihA
        obtain ⟨SB, hSB, fB, hfB⟩ := ihB
        let ι : A.repr ⊗ B.repr ⟶ (TauCeti.freeMod d.algebra).obj (SA.repr ⊗ SB.repr) :=
          (fA ⊗ₘ fB) ≫ (d.freeModTensorIso hpos hg_ord SA.repr SB.repr).hom
        have _ : Mono (fA ⊗ₘ fB) := htensor_mono fA fB hfA hfB
        have _ : Mono ι := mono_comp _ _
        have hgι : g ≫ ι ≠ 0 := fun h0 ↦ hg ((cancel_mono ι).mp (by simpa using h0))
        obtain ⟨T, ⟨k, hk⟩, ⟨h, hh⟩⟩ := exists_simple_hom_freeMod_of_nonzero d (g ≫ ι) hgι
        exact ⟨T, AdjointSimpleClosurePred.of_tensor SA SB T k hSA hSB hk, h, hh⟩
  have hunit_mem : ∀ n : ℕ,
      SimpleClasses.classOf (𝟙_ (Mod C d.algebra)) ∈
        upperCentralSeriesSimpleSet (Mod C d.algebra) n := by
    intro n
    induction n with
    | zero => exact Set.mem_univ _
    | succ n ih =>
      rw [upperCentralSeriesSimpleSet_succ, mem_adjointSimpleClosure_iff]
      let U1 := SimpleClasses.classOf (𝟙_ (Mod C d.algebra))
      let e1 : U1.repr ≅ 𝟙_ (Mod C d.algebra) := SimpleClasses.classOfReprIso (𝟙_ (Mod C d.algebra))
      let f : U1.repr ⟶ U1.repr ⊗ U1.reprᘁ := e1.hom ≫ η_ U1.repr U1.reprᘁ
      have hf : f ≠ 0 := by
        intro h0
        have hcoev : η_ U1.repr U1.reprᘁ = 0 :=
          (cancel_epi e1.hom).mp (by simpa [f] using h0)
        exact TauCeti.coevaluation_ne_zero (Simple.not_isZero U1.repr) hcoev
      exact AdjointSimpleClosurePred.of_tensor_rightDual U1 U1 ih f hf
  obtain ⟨n, hn⟩ := hnilp
  refine ⟨n, Set.ext fun M ↦ ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩⟩
  · obtain ⟨S, hS, f, hf⟩ := hstep n M hM
    rw [hn, Set.mem_singleton_iff] at hS
    have eS : S.repr ≅ 𝟙_ C := by
      rw [hS]; exact SimpleClasses.classOfReprIso (𝟙_ C)
    let eF : (TauCeti.freeMod d.algebra).obj S.repr ≅ 𝟙_ (Mod C d.algebra) :=
      (TauCeti.freeMod d.algebra).mapIso eS ≪≫ d.freeModUnitIso.symm
    have hf' : f ≫ eF.hom ≠ 0 := fun h0 ↦ hf ((cancel_mono eF.hom).mp (by simpa using h0))
    have hcl : SimpleClasses.classOf M.repr = SimpleClasses.classOf (𝟙_ (Mod C d.algebra)) :=
      (SimpleClasses.classOf_eq_iff_exists_ne_zero).mpr ⟨f ≫ eF.hom, hf'⟩
    rw [SimpleClasses.classOf_repr] at hcl
    exact Set.mem_singleton_iff.mpr hcl
  · rw [Set.mem_singleton_iff.mp hM]
    exact hunit_mem n

/-! ### Part 3: Fixed-point divisibility for simple objects fixed by `d.g` -/

private def actPow (g Z : C) (ψ : g ⊗ Z ≅ Z) : ∀ n : ℕ, gPow g n ⊗ Z ≅ Z
  | 0 => λ_ Z
  | n + 1 => α_ (gPow g n) g Z ≪≫ (Iso.refl (gPow g n) ⊗ᵢ ψ) ≪≫ actPow g Z ψ n

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] [RigidCategory C] in
private lemma actPow_add (g Z : C) (ψ : g ⊗ Z ≅ Z) (a b : ℕ) :
    (gPowAddIso g a b).hom ▷ Z ≫ (actPow g Z ψ (a + b)).hom =
      (α_ (gPow g a) (gPow g b) Z).hom ≫ gPow g a ◁ (actPow g Z ψ b).hom ≫
        (actPow g Z ψ a).hom := by
  induction b with
  | zero =>
    dsimp only [Nat.add_zero, actPow]
    rw [gPowAddIso_zero_right]
    have htri : (ρ_ (gPow g a)).hom ▷ Z =
        (α_ (gPow g a) (𝟙_ C) Z).hom ≫ gPow g a ◁ (λ_ Z).hom := by monoidal_coherence
    rw [htri, Category.assoc]
  | succ b ih =>
    dsimp only [Nat.add_succ, actPow, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    rw [id_tensorHom, id_tensorHom, gPowAddIso_succ_right, Iso.trans_hom, Iso.symm_hom,
      tensorIso_hom, Iso.refl_hom, comp_whiskerRight_assoc]
    have h1 : ((gPowAddIso g a b).hom ⊗ₘ 𝟙 g) ▷ Z ≫ (α_ (gPow g (a + b)) g Z).hom ≫
        gPow g (a + b) ◁ ψ.hom =
        (α_ (gPow g a ⊗ gPow g b) g Z).hom ≫ (gPow g a ⊗ gPow g b) ◁ ψ.hom ≫
          (gPowAddIso g a b).hom ▷ Z := by
      rw [tensorHom_id, associator_naturality_left_assoc, ← whisker_exchange]
    rw [reassoc_of% h1, ih]
    have hp : (α_ (gPow g a) (gPow g b) g).inv ▷ Z ≫ (α_ (gPow g a ⊗ gPow g b) g Z).hom =
        (α_ (gPow g a) (gPow g b ⊗ g) Z).hom ≫ gPow g a ◁ (α_ (gPow g b) g Z).hom ≫
          (α_ (gPow g a) (gPow g b) (g ⊗ Z)).inv := by monoidal_coherence
    rw [reassoc_of% hp]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] [RigidCategory C] in
private lemma actPow_smul (g Z : C) (ψ : g ⊗ Z ≅ Z) (r : ℂ) (hr : r ≠ 0) :
    let ψ' : g ⊗ Z ≅ Z :=
      { hom := r • ψ.hom
        inv := r⁻¹ • ψ.inv
        hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr,
          one_smul, ψ.hom_inv_id]
        inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr,
          one_smul, ψ.inv_hom_id] }
    ∀ n : ℕ, (actPow g Z ψ' n).hom = (r ^ n) • (actPow g Z ψ n).hom := by
  intro ψ' n
  induction n with
  | zero => simp [actPow]
  | succ n ih =>
    dsimp only [actPow, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    have hψ' : ψ'.hom = r • ψ.hom := rfl
    rw [id_tensorHom, id_tensorHom, hψ', MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, ih, Linear.comp_smul, Linear.comp_smul, smul_smul, pow_succ']

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
private lemma actPow_gPowRed (d : CyclicBosonAlgebra C) (Z : C) (ψ' : d.g ⊗ Z ≅ Z)
    (hφ : (actPow d.g Z ψ' d.q).hom = d.φ.hom ▷ Z ≫ (λ_ Z).hom) :
    ∀ n : ℕ, (gPowRed d.g d.hq d.φ n).hom ▷ Z ≫ (actPow d.g Z ψ' (n % d.q)).hom =
      (actPow d.g Z ψ' n).hom := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < d.q
    · have hmod : n % d.q = n := Nat.mod_eq_of_lt hlt
      have h1 : (gPowRed d.g d.hq d.φ n).hom =
          eqToHom (congrArg (gPow d.g) hmod.symm) := by
        rw [gPowRed_of_lt d.g d.hq d.φ hlt]; rfl
      rw [h1]
      clear h1 hlt ih
      generalize_proofs hp
      revert hp
      rw [hmod]
      intro _
      simp
    · have hge : d.q ≤ n := le_of_not_gt hlt
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, d.q + m = n := ⟨n - d.q, Nat.add_sub_cancel' hge⟩
      have hih := ih m (Nat.lt_add_of_pos_left d.hq)
      have hstep := gPowRed_add_q_left d.g d.hq d.φ m
      have hmod : (d.q + m) % d.q = m % d.q := Nat.add_mod_left d.q m
      have hred : (gPowRed d.g d.hq d.φ (d.q + m)).hom ▷ Z ≫
            (actPow d.g Z ψ' ((d.q + m) % d.q)).hom =
          ((gPowAddIso d.g d.q m).inv ≫ d.φ.hom ▷ gPow d.g m ≫
            (λ_ (gPow d.g m)).hom ≫ (gPowRed d.g d.hq d.φ m).hom) ▷ Z ≫
          (actPow d.g Z ψ' (m % d.q)).hom := by
        have hstep' : (gPowRed d.g d.hq d.φ (d.q + m)).hom =
            (gPowAddIso d.g d.q m).inv ≫ d.φ.hom ▷ gPow d.g m ≫
            (λ_ (gPow d.g m)).hom ≫ (gPowRed d.g d.hq d.φ m).hom ≫
            eqToHom (congrArg (gPow d.g) hmod.symm) := by
          have h := congrArg (· ≫ eqToHom (congrArg (gPow d.g) hmod.symm)) hstep
          simpa [Category.assoc] using h.symm
        rw [hstep']
        simp only [comp_whiskerRight, Category.assoc]
        congr 1; congr 1; congr 1; congr 1
        have heq : ∀ (a b : ℕ) (hab : a = b),
            (eqToHom (congrArg (gPow d.g) hab)) ▷ Z ≫ (actPow d.g Z ψ' b).hom =
              (actPow d.g Z ψ' a).hom := by
          rintro a _ rfl; simp
        exact heq (m % d.q) ((d.q + m) % d.q) hmod.symm
      rw [hred, comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hih]
      have h2 : (d.φ.hom ▷ gPow d.g m) ▷ Z ≫ (λ_ (gPow d.g m)).hom ▷ Z ≫
          (actPow d.g Z ψ' m).hom =
          (α_ (gPow d.g d.q) (gPow d.g m) Z).hom ≫
          gPow d.g d.q ◁ (actPow d.g Z ψ' m).hom ≫ (actPow d.g Z ψ' d.q).hom := by
        rw [hφ, whisker_exchange_assoc, ← associator_naturality_left_assoc]
        congr 1
        rw [leftUnitor_naturality, ← Category.assoc]
        congr 1
        monoidal_coherence
      rw [h2, ← actPow_add d.g Z ψ' d.q m, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]

/-- If `Z` is a simple object of a braided nilpotent fusion category `C` fixed by `d.g`
(`Nonempty (d.g ⊗ Z ≅ Z)`), then `d.q ^ 2` divides the integer `FPdim(Z)^2`. -/
theorem sq_dvd_of_fixed_by_cyclicBoson (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C))
    (hnilp : IsNilpotentFusion C) (Z : C) [Simple Z] (hfix : Nonempty (d.g ⊗ Z ≅ Z))
    (m : ℕ) (hm : (m : ℝ) = TauCeti.frobeniusPerronDim.{0} ℂ Z ^ 2) :
    d.q ^ 2 ∣ m := by
  let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
  let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
  let _ := modLinear (A := d.algebra); let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (A := d.algebra); let _ := modFiniteDimensional (A := d.algebra)
  let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Fintype (SimpleClasses (Mod C d.algebra)) := Fintype.ofFinite _
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨ψ⟩ := hfix
  let e : Z ⟶ Z := (actPow d.g Z ψ d.q).inv ≫ d.φ.hom ▷ Z ≫ (λ_ Z).hom
  let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ Z (End.of e)
  have he : e = c • 𝟙 Z := (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of e)).symm
  have hc0 : c ≠ 0 := by
    intro h0
    have he0 : e = 0 := by rw [he, h0, zero_smul]
    have _ : IsIso e := by dsimp only [e]; infer_instance
    have h0' : (0 : Z ⟶ Z) ≫ inv e = 𝟙 Z := by
      simpa only [← he0] using IsIso.hom_inv_id e
    rw [zero_comp] at h0'
    exact (Simple.not_isZero Z) ((Limits.IsZero.iff_id_eq_zero _).mpr h0'.symm)
  let r : ℂ := Complex.exp (Complex.log c / (d.q : ℂ))
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hrq : r ^ d.q = c := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    have hq : (d.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hq.ne'
    have hmul : (d.q : ℂ) * (Complex.log c / (d.q : ℂ)) = Complex.log c := by field_simp [hq]
    rw [hmul, Complex.exp_log hc0]
  let ψ' : d.g ⊗ Z ≅ Z :=
    { hom := r • ψ.hom
      inv := r⁻¹ • ψ.inv
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr0, one_smul,
          ψ.hom_inv_id]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul,
          ψ.inv_hom_id] }
  have hφ : (actPow d.g Z ψ' d.q).hom = d.φ.hom ▷ Z ≫ (λ_ Z).hom := by
    rw [actPow_smul d.g Z ψ r hr0 d.q, hrq]
    calc c • (actPow d.g Z ψ d.q).hom
        = (actPow d.g Z ψ d.q).hom ≫ (c • 𝟙 Z) := by rw [Linear.comp_smul, Category.comp_id]
      _ = (actPow d.g Z ψ d.q).hom ≫ e := by rw [← he]
      _ = d.φ.hom ▷ Z ≫ (λ_ Z).hom := by dsimp only [e]; rw [Iso.hom_inv_id_assoc]
  let γZ : d.algebra ⊗ Z ⟶ Z :=
    ∑ k : Fin d.q, biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Z ≫ (actPow d.g Z ψ' k.1).hom
  have hι_γZ : ∀ k : Fin d.q,
      biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Z ≫ γZ = (actPow d.g Z ψ' k.1).hom := by
    intro k
    dsimp only [γZ]
    rw [Preadditive.comp_sum, Finset.sum_eq_single k]
    · rw [← comp_whiskerRight_assoc, biproduct.ι_π_self, id_whiskerRight, Category.id_comp]
    · intro j _ hjk
      rw [← comp_whiskerRight_assoc, biproduct.ι_π_ne _ (Ne.symm hjk),
        MonoidalPreadditive.zero_whiskerRight, zero_comp]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  let modZ : ModObj d.algebra Z :=
    { smul := γZ
      one_smul := by
        simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
        rw [d.monObj_one, d.oneHom_eq, hι_γZ ⟨0, d.hq⟩]; rfl
      mul_smul := by
        simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso]
        have htot : ∑ i : Fin d.q,
            biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) i ≫
              biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i = 𝟙 d.algebra :=
          biproduct.total
        have htot2 : ∑ i : Fin d.q, ∑ j : Fin d.q,
            ((biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) i ≫
              biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i) ⊗ₘ
              (biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) j ≫
                biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j)) ▷ Z =
            𝟙 ((d.algebra ⊗ d.algebra) ⊗ Z) := by
          simp_rw [← sum_whiskerRight, ← tensor_sum, ← sum_tensor, htot, tensorHom_id,
            id_whiskerRight]
        rw [← Category.id_comp (μ[d.algebra] ▷ Z ≫ γZ), ← htot2,
          ← Category.id_comp ((α_ d.algebra d.algebra Z).hom ≫ d.algebra ◁ γZ ≫ γZ), ← htot2,
          Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← tensorHom_comp_tensorHom, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
        congr 1
        have hL : (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
            biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j) ▷ Z ≫ μ[d.algebra] ▷ Z ≫ γZ =
            (gPowAddIso d.g i.1 j.1).hom ▷ Z ≫ (actPow d.g Z ψ' (i.1 + j.1)).hom := by
          rw [← comp_whiskerRight_assoc, d.monObj_mul, d.ι_tensor_ι_mulHom,
            comp_whiskerRight_assoc, hι_γZ, d.mulCompIso_hom, comp_whiskerRight_assoc,
            actPow_gPowRed d Z ψ' hφ (i.1 + j.1)]
        have hR : (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
            biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j) ▷ Z ≫
            (α_ d.algebra d.algebra Z).hom ≫ d.algebra ◁ γZ ≫ γZ =
            (α_ (gPow d.g i.1) (gPow d.g j.1) Z).hom ≫
            gPow d.g i.1 ◁ (actPow d.g Z ψ' j.1).hom ≫ (actPow d.g Z ψ' i.1).hom := by
          rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, associator_naturality_left_assoc,
            ← whiskerLeft_comp_assoc, hι_γZ j]
          slice_lhs 2 3 => rw [← whisker_exchange]
          simp only [Category.assoc, hι_γZ i]
        rw [hL, hR, actPow_add] }
  let MZ : Mod C d.algebra := let _ := modZ; CategoryTheory.Mod.mk Z
  have hMZ_simple : Simple MZ := by
    refine ⟨fun {N} f _ ↦ ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩⟩
    · have h1 : (inv f).hom ≫ (0 : N ⟶ MZ).hom = 𝟙 Z := by
        simpa only [← h0, Mod.comp_hom', Mod.id_hom'] using
          congrArg Mod.Hom.hom (IsIso.inv_hom_id f)
      rw [modPreadditive_zero_hom, comp_zero] at h1
      exact Simple.not_isZero Z ((Limits.IsZero.iff_id_eq_zero _).mpr h1.symm)
    · have hmono : Mono f.hom := by
        refine ⟨fun {W} g₁ g₂ h ↦ ?_⟩
        apply (TauCeti.freeModHomEquiv d.algebra W N).symm.injective
        apply (cancel_mono f).mp
        apply TauCeti.freeMod_hom_ext
        rw [Mod.comp_hom', Mod.comp_hom', ← Category.assoc, ← Category.assoc,
          ← TauCeti.freeModHomEquiv_apply, ← TauCeti.freeModHomEquiv_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
      have hf0 : f.hom ≠ 0 := fun h0 ↦ hne (Mod.Hom.ext (h0.trans modPreadditive_zero_hom.symm))
      have _ : IsIso f.hom := (Simple.mono_isIso_iff_nonzero f.hom).mpr hf0
      let finv : MZ ⟶ N := Mod.Hom.mk' (A := d.algebra) (M := MZ) (N := N) (inv f.hom) (by
        change MZ.mod.smul ≫ inv f.hom = d.algebra ◁ inv f.hom ≫ N.mod.smul
        rw [← cancel_epi (d.algebra ◁ f.hom), ← cancel_mono f.hom]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← whiskerLeft_comp_assoc,
          IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
        exact f.isModHom.smul_hom.symm)
      exact ⟨⟨finv, Mod.Hom.ext (IsIso.hom_inv_id f.hom), Mod.Hom.ext (IsIso.inv_hom_id f.hom)⟩⟩
  have hnilpM : IsNilpotentFusion (Mod C d.algebra) := d.isNilpotentFusion_mod hpos hg_ord hnilp
  have hWIM : IsWeaklyIntegral.{0} ℂ (Mod C d.algebra) :=
    isWeaklyIntegral_of_isNilpotentFusion (k := ℂ) hnilpM
  obtain ⟨k, _, hk⟩ := exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral.{0} (k := ℂ) hWIM
    (SimpleClasses.classOf MZ)
  have hdimMZ : TauCeti.frobeniusPerronDim.{0} ℂ (SimpleClasses.classOf MZ).repr =
      TauCeti.frobeniusPerronDim.{0} ℂ Z / (d.q : ℝ) := by
    rw [TauCeti.frobeniusPerronDim_eq_of_iso.{0} ℂ (SimpleClasses.classOfReprIso MZ),
      d.mod_frobeniusPerronDim hpos hg_ord MZ]
  rw [hdimMZ, div_pow, ← hm] at hk
  have hq2 : ((d.q : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr d.hq.ne')
  have hmk : (m : ℝ) = ((d.q ^ 2 * k : ℕ) : ℝ) := by
    push_cast
    have h1 := (div_eq_iff hq2).mp hk
    linarith
  exact ⟨k, by exact_mod_cast hmk⟩

end PaperLib.CategoryTheory.CyclicBosonAlgebra
