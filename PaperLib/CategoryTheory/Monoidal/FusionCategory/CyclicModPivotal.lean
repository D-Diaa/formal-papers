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
public import TauCeti.CategoryTheory.Monoidal.Pivotal.OfBalanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

import PaperLib.CategoryTheory.Monoidal.FusionCategory.TransparentBosons
import TauCeti.CategoryTheory.Monoidal.Pivotal.Character
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Semisimple.GrothendieckRing

/-!
# Positive Spherical Pivotal Structure on the Cyclic De-Equivariantization

Given `d : CyclicBosonAlgebra C` in a complex braided fusion category `C` equipped with its
canonical positive spherical pivotal structure (`leftDim X = FPdim(X) • 𝟙`), this module shows that:

1. The ribbon twist `θ` of `C` acts as the identity on `d.algebra = ⨁_{k < q} g^⊗k`, and hence
   descends to a balanced structure `modBalancedCategory` on `Mod C d.algebra`.
2. The induced pivotal structure `modPivotalCategory := TauCeti.pivotalOfBalanced (Mod C d.algebra)`
   satisfies `rightDim M = (FPdim_C(M.X) / q) • 𝟙` for every `M : Mod C d.algebra`.
3. By uniqueness of the positive Frobenius–Perron character on `SplitK0 (Mod C d.algebra)`,
   `frobeniusPerronDim ℂ M = frobeniusPerronDim ℂ M.X / d.q`, the left categorical dimensions match
   the Frobenius–Perron dimensions (`leftDim M = FPdim(M) • 𝟙`), and `modPivotalCategory` is
   spherical (`modSphericalCategory`).

## Main declarations

* `PaperLib.CategoryTheory.CyclicBosonAlgebra.twist_hom_app_algebra`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.modBalancedCategory`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.modPivotalCategory`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.mod_rightDim_eq`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.mod_frobeniusPerronDim`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.mod_leftDim_eq_frobeniusPerronDim`
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.modSphericalCategory`

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10], §4.2 (DOI `10.1007/s00029-010-0017-z`).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Math. Surveys Monogr. 205,
  AMS (2015)][EGNO15], §8.23 (ISBN `978-1-4704-2024-6`).
* [A. Kirillov Jr., V. Ostrik, *On a $q$-analogue of the McKay correspondence and the ADE
  classification of $\mathfrak{sl}_2$ conformal field theories*, Adv. Math. 171 (2002),
  183–227][KO02] (DOI `10.1006/aima.2002.2072`).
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

/-! ### Part 1: Triviality of the ribbon twist on `d.algebra` and `BalancedCategory` -/

omit [BraidedCategory C] [MonoidalLinear ℂ C] in
private lemma frobeniusPerronDim_gPow [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (g : C) (n : ℕ) :
    TauCeti.frobeniusPerronDim.{0} ℂ (gPow g n) = (TauCeti.frobeniusPerronDim.{0} ℂ g) ^ n := by
  induction n with
  | zero =>
    rw [gPow_zero, TauCeti.frobeniusPerronDim_tensorUnit.{0} (C := C) ℂ, pow_zero]
  | succ n ih =>
    rw [gPow_succ, TauCeti.frobeniusPerronDim_tensorObj, ih, pow_succ]

omit [MonoidalLinear ℂ C] in
/-- The Frobenius–Perron dimension of the cyclic generator `d.g` is `1`. -/
theorem frobeniusPerronDim_g (d : CyclicBosonAlgebra C) [IsFiniteSemisimpleCategory C]
    [Finite (SimpleClasses C)] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{0} C] :
    TauCeti.frobeniusPerronDim.{0} ℂ d.g = 1 := by
  have hpow : (TauCeti.frobeniusPerronDim.{0} ℂ d.g) ^ d.q = 1 := by
    rw [← frobeniusPerronDim_gPow d.g d.q,
      TauCeti.frobeniusPerronDim_eq_of_iso.{0} ℂ d.φ,
      TauCeti.frobeniusPerronDim_tensorUnit.{0} (C := C) ℂ]
  have hnn : 0 ≤ TauCeti.frobeniusPerronDim.{0} ℂ d.g :=
    TauCeti.frobeniusPerronDim_nonneg.{0} ℂ d.g
  exact (pow_eq_one_iff_of_nonneg hnn d.hq.ne').mp hpow

/-- The ribbon twist of `C` acts as the identity on `d.g`. -/
theorem twist_hom_app_g (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    (TauCeti.balancedOfBraidedPivotal C).twist.hom.app d.g = 𝟙 d.g := by
  let _ : Simple d.g := by
    by_cases hq1 : d.q = 1
    · exact Simple.of_iso ((λ_ d.g).symm ≪≫ eqToIso (congrArg (gPow d.g) hq1.symm) ≪≫ d.φ)
    · have _ : Simple (gPow d.g 1) :=
        d.gPow_simple ⟨1, Nat.lt_of_le_of_ne d.hq (Ne.symm hq1)⟩
      exact Simple.of_iso (λ_ d.g).symm
  have h := PaperLib.CategoryTheory.twist_hom_eq_selfBraiding_of_invertible
    hpos d.g (d.frobeniusPerronDim_g) (c := 1) (by simpa using d.hg_boson)
  simpa using h

/-- The ribbon twist of `C` acts as the identity on every tensor power `gPow d.g n`. -/
theorem twist_hom_app_gPow (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    ∀ n : ℕ, (TauCeti.balancedOfBraidedPivotal C).twist.hom.app (gPow d.g n) = 𝟙 (gPow d.g n) := by
  intro n
  let B := TauCeti.balancedOfBraidedPivotal C
  induction n with
  | zero =>
    exact @BalancedCategory.twist_hom_app_unit C _ _ _ B
  | succ n ih =>
    have hbal := B.twist_tensor (gPow d.g n) d.g
    change B.twist.hom.app (gPow d.g n ⊗ d.g) =
      (B.twist.hom.app (gPow d.g n) ⊗ₘ B.twist.hom.app d.g) ≫
        (β_ (gPow d.g n) d.g).hom ≫ (β_ d.g (gPow d.g n)).hom at hbal
    have htr : (β_ (gPow d.g n) d.g).hom ≫ (β_ d.g (gPow d.g n)).hom =
        𝟙 (gPow d.g n ⊗ d.g) := by
      have h := d.hg_trans (gPow d.g n)
      calc (β_ (gPow d.g n) d.g).hom ≫ (β_ d.g (gPow d.g n)).hom
          = (β_ (gPow d.g n) d.g).hom ≫
              ((β_ d.g (gPow d.g n)).hom ≫ (β_ (gPow d.g n) d.g).hom) ≫
              (β_ (gPow d.g n) d.g).inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = (β_ (gPow d.g n) d.g).hom ≫ (β_ (gPow d.g n) d.g).inv := by
            rw [h, Category.id_comp]
        _ = 𝟙 _ := Iso.hom_inv_id _
    rw [ih, d.twist_hom_app_g hpos, MonoidalCategory.tensorHom_def] at hbal
    dsimp only [Functor.id_obj] at hbal
    rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, htr] at hbal
    exact hbal

/-- The ribbon twist of `C` acts as the identity on the cyclic algebra `d.algebra`. -/
theorem twist_hom_app_algebra (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    (TauCeti.balancedOfBraidedPivotal C).twist.hom.app d.algebra = 𝟙 d.algebra := by
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let B := TauCeti.balancedOfBraidedPivotal C
  apply biproduct.hom_ext'
  intro k
  have hnat := B.twist.hom.naturality (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  rw [hnat, d.twist_hom_app_gPow hpos k.1, Category.id_comp, Category.comp_id]

/-- The braided twist of `C` commutes with the `d.algebra`-action on any module. -/
lemma twist_hom_smul (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    let _ := d.monObj
    ∀ M : Mod C d.algebra,
      γ[d.algebra, M.X] ≫ (TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X =
        d.algebra ◁ (TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ≫
          γ[d.algebra, M.X] := by
  dsimp only
  let _ := d.monObj
  intro M
  let B := TauCeti.balancedOfBraidedPivotal C
  have hnat : γ[d.algebra, M.X] ≫ B.twist.hom.app M.X =
      B.twist.hom.app (d.algebra ⊗ M.X) ≫ γ[d.algebra, M.X] := by
    have h := B.twist.hom.naturality γ[d.algebra, M.X]
    dsimp only [Functor.id_obj, Functor.id_map] at h
    exact h
  have hbal : B.twist.hom.app (d.algebra ⊗ M.X) =
      (B.twist.hom.app d.algebra ⊗ₘ B.twist.hom.app M.X) ≫
        (β_ d.algebra M.X).hom ≫ (β_ M.X d.algebra).hom :=
    B.twist_tensor d.algebra M.X
  have htA : B.twist.hom.app d.algebra = 𝟙 d.algebra := d.twist_hom_app_algebra hpos
  let f : M.X ⟶ M.X := B.twist.hom.app M.X
  have hbal' : B.twist.hom.app (d.algebra ⊗ M.X) = d.algebra ◁ f := by
    calc B.twist.hom.app (d.algebra ⊗ M.X)
        = (𝟙 d.algebra ⊗ₘ f) ≫ ((β_ d.algebra M.X).hom ≫ (β_ M.X d.algebra).hom) := by
          rw [← htA]; exact hbal
      _ = (𝟙 d.algebra ⊗ₘ f) ≫ 𝟙 (d.algebra ⊗ M.X) := by rw [d.transparent M.X]
      _ = d.algebra ◁ f := by rw [Category.comp_id, id_tensorHom]
  rw [hnat, hbal']

/-- The inverse braided twist of `C` commutes with the `d.algebra`-action on any module. -/
lemma twist_inv_smul (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    let _ := d.monObj
    ∀ M : Mod C d.algebra,
      γ[d.algebra, M.X] ≫ (TauCeti.balancedOfBraidedPivotal C).twist.inv.app M.X =
        d.algebra ◁ (TauCeti.balancedOfBraidedPivotal C).twist.inv.app M.X ≫
          γ[d.algebra, M.X] := by
  dsimp only
  let _ := d.monObj
  intro M
  let B := TauCeti.balancedOfBraidedPivotal C
  let f : M.X ⟶ M.X := B.twist.hom.app M.X
  let fi : M.X ⟶ M.X := B.twist.inv.app M.X
  have hhom : γ[d.algebra, M.X] ≫ f = d.algebra ◁ f ≫ γ[d.algebra, M.X] :=
    twist_hom_smul d hpos M
  have hlr : fi ≫ f = 𝟙 M.X := by
    change B.twist.inv.app M.X ≫ B.twist.hom.app M.X = 𝟙 M.X
    rw [← NatTrans.comp_app, B.twist.inv_hom_id, NatTrans.id_app]; rfl
  have hrl : f ≫ fi = 𝟙 M.X := by
    change B.twist.hom.app M.X ≫ B.twist.inv.app M.X = 𝟙 M.X
    rw [← NatTrans.comp_app, B.twist.hom_inv_id, NatTrans.id_app]; rfl
  change γ[d.algebra, M.X] ≫ fi = d.algebra ◁ fi ≫ γ[d.algebra, M.X]
  calc γ[d.algebra, M.X] ≫ fi
      = d.algebra ◁ (fi ≫ f) ≫ γ[d.algebra, M.X] ≫ fi := by
        rw [hlr, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = d.algebra ◁ fi ≫ (d.algebra ◁ f ≫ γ[d.algebra, M.X]) ≫ fi := by
        simp only [whiskerLeft_comp, Category.assoc]
    _ = d.algebra ◁ fi ≫ γ[d.algebra, M.X] ≫ (f ≫ fi) := by
        rw [← hhom, Category.assoc]
    _ = d.algebra ◁ fi ≫ γ[d.algebra, M.X] := by
        rw [hrl, Category.comp_id]

/-- Descended balanced structure on `Mod C d.algebra` whose twist at `M` has underlying morphism
`(balancedOfBraidedPivotal C).twist.hom.app M.X`. -/
@[expose, instance_reducible] def modBalancedCategory (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C)
    let _ := modBraidedCategory (C := C) (A := d.algebra) d.transparent
    TauCeti.BalancedCategory (Mod C d.algebra) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : BraidedCategory (Mod C d.algebra) :=
    modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let B := TauCeti.balancedOfBraidedPivotal C
  { twist := NatIso.ofComponents
      (fun M ↦
        { hom := Mod.Hom.mk' (B.twist.hom.app M.X) (twist_hom_smul d hpos M)
          inv := Mod.Hom.mk' (B.twist.inv.app M.X) (twist_inv_smul d hpos M)
          hom_inv_id := by
            apply Mod.Hom.ext
            rw [Mod.comp_hom', Mod.id_hom']
            exact congrFun (congrArg NatTrans.app B.twist.hom_inv_id) M.X
          inv_hom_id := by
            apply Mod.Hom.ext
            rw [Mod.comp_hom', Mod.id_hom']
            exact congrFun (congrArg NatTrans.app B.twist.inv_hom_id) M.X })
      (fun f ↦ by
        apply Mod.Hom.ext
        rw [Mod.comp_hom', Mod.comp_hom']
        exact B.twist.hom.naturality f.hom)
    twist_tensor := fun M N ↦ by
      apply Mod.Hom.ext
      rw [← cancel_epi (Mod.tensorπ M N), Mod.comp_hom', Mod.comp_hom',
        Mod.tensorπ_tensorHom_hom_assoc]
      dsimp only [Functor.id_obj, NatIso.ofComponents_hom_app]
      rw [modBraiding_tensorπ_hom_assoc, modBraiding_tensorπ_hom]
      have hnat := B.twist.hom.naturality (Mod.tensorπ M N)
      dsimp only [Functor.id_obj, Functor.id_map] at hnat
      have hbal := B.twist_tensor M.X N.X
      change B.twist.hom.app (M.X ⊗ N.X) =
        (B.twist.hom.app M.X ⊗ₘ B.twist.hom.app N.X) ≫
          (β_ M.X N.X).hom ≫ (β_ N.X M.X).hom at hbal
      simp only [Mod.Hom.mk'_hom]
      rw [hnat, hbal]
      simp only [Category.assoc] }

/-- Pivotal structure on `Mod C d.algebra` induced by `modBalancedCategory`. -/
@[expose, instance_reducible] def modPivotalCategory (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := d.invertibleOrder ℂ
    let _ := modBraidedCategory (C := C) (A := d.algebra) d.transparent
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    TauCeti.PivotalCategory (Mod C d.algebra) :=
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ := d.invertibleOrder ℂ
  let _ : BraidedCategory (Mod C d.algebra) :=
    modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : TauCeti.BalancedCategory (Mod C d.algebra) := modBalancedCategory d hpos
  TauCeti.pivotalOfBalanced (Mod C d.algebra)

/-! ### Part 2: Right dimension, Frobenius–Perron dimension, and positivity -/

private lemma evalPreHom_comp_π_zero (d : CyclicBosonAlgebra C) :
    let _ := d.monObj
    let _ := Abelian.hasFiniteBiproducts (C := C)
    let _ := d.invertibleOrder ℂ
    ∀ M : Mod C d.algebra,
      d.evalPreHom ℂ M ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ =
        (d.q : ℂ)⁻¹ • ε_ M.X M.Xᘁ := by
  dsimp only
  let _ := d.monObj
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := d.invertibleOrder ℂ
  intro M
  let π0 : d.algebra ⟶ 𝟙_ C := biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩
  let dsm : d.algebra ⊗ M.Xᘁ ⟶ M.Xᘁ := d.dualSmulHom M
  let E : d.algebra ⊗ (M.Xᘁ ⊗ M.X) ⟶ 𝟙_ C :=
    (α_ d.algebra M.Xᘁ M.X).inv ≫ dsm ▷ M.X ≫ ε_ M.X M.Xᘁ
  change ((λ_ (M.Xᘁ ⊗ M.X)).inv ≫ d.sepElem ℂ ▷ (M.Xᘁ ⊗ M.X) ≫
    (α_ d.algebra d.algebra (M.Xᘁ ⊗ M.X)).hom ≫ d.algebra ◁ E ≫ (ρ_ d.algebra).hom) ≫ π0 =
    (d.q : ℂ)⁻¹ • ε_ M.X M.Xᘁ
  simp only [Category.assoc]
  rw [← rightUnitor_naturality]
  slice_lhs 4 5 => rw [whisker_exchange]
  simp only [Category.assoc]
  rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, d.sepElem_proj_zero ℂ,
    invOf_eq_inv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  have h1 : (λ_ (M.Xᘁ ⊗ M.X)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (M.Xᘁ ⊗ M.X) ≫
      (𝟙_ C ◁ η[d.algebra]) ▷ (M.Xᘁ ⊗ M.X) ≫
      (α_ (𝟙_ C) d.algebra (M.Xᘁ ⊗ M.X)).hom =
      (λ_ (M.Xᘁ ⊗ M.X)).inv ≫ (λ_ (𝟙_ C ⊗ (M.Xᘁ ⊗ M.X))).inv ≫
        𝟙_ C ◁ (η[d.algebra] ▷ (M.Xᘁ ⊗ M.X)) := by
    have h0 : (λ_ (𝟙_ C)).inv ▷ (M.Xᘁ ⊗ M.X) ≫ (α_ (𝟙_ C) (𝟙_ C) (M.Xᘁ ⊗ M.X)).hom =
        (λ_ (𝟙_ C ⊗ (M.Xᘁ ⊗ M.X))).inv := by monoidal_coherence
    rw [associator_naturality_middle, reassoc_of% h0]
  rw [reassoc_of% h1, ← whiskerLeft_comp_assoc]
  have hE : η[d.algebra] ▷ (M.Xᘁ ⊗ M.X) ≫ E = (λ_ (M.Xᘁ ⊗ M.X)).hom ≫ ε_ M.X M.Xᘁ := by
    dsimp only [E]
    have hone : η[d.algebra] ▷ M.Xᘁ ≫ dsm = (λ_ M.Xᘁ).hom :=
      d.dualSmulHom_one_smul M
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hone]
    have hlu : (α_ (𝟙_ C) M.Xᘁ M.X).inv ≫ (λ_ M.Xᘁ).hom ▷ M.X = (λ_ (M.Xᘁ ⊗ M.X)).hom := by
      monoidal_coherence
    rw [reassoc_of% hlu]
  rw [hE, whiskerLeft_comp_assoc, ← leftUnitor_inv_naturality_assoc,
    ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  have hunit : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by monoidal_coherence
  rw [hunit, Category.comp_id]

private lemma mod_unitEnd_eq_smul_of_proj (d : CyclicBosonAlgebra C)
    [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra); let _ := Abelian.hasFiniteBiproducts (C := C)
    ∀ (f : 𝟙_ (Mod C d.algebra) ⟶ 𝟙_ (Mod C d.algebra)) (r : ℂ),
      η[d.algebra] ≫ f.hom ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ =
        r • 𝟙 (𝟙_ C) →
      f = r • 𝟙 (𝟙_ (Mod C d.algebra)) := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : Abelian (Mod C d.algebra) := modAbelian; let _ : Linear ℂ (Mod C d.algebra) := modLinear
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := d.invertibleOrder ℂ
  let _ : ∀ M N : Mod C d.algebra, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  intro f r hr
  let c : ℂ := endAlgEquivOfSimple ℂ (𝟙_ (Mod C d.algebra)) (End.of f)
  have hf : f = c • 𝟙 (𝟙_ (Mod C d.algebra)) :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f)).symm
  have h1 : η[d.algebra] ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ =
      𝟙 (𝟙_ C) := by
    rw [d.monObj_one, d.oneHom_eq]
    exact biproduct.ι_π_self (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩
  have hcr : c • 𝟙 (𝟙_ C) = r • 𝟙 (𝟙_ C) := by
    rw [hf, modLinear_smul_hom, Mod.id_hom'] at hr
    change η[d.algebra] ≫ (c • 𝟙 d.algebra) ≫
        biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ = r • 𝟙 (𝟙_ C) at hr
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, h1] at hr
    exact hr
  have hc : c = r := by
    have hne : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := by
      intro h0
      exact (Simple.not_isZero (𝟙_ C)) ((Limits.IsZero.iff_id_eq_zero _).mpr h0)
    have hsub : (c - r) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
      rw [sub_smul, hcr, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  rw [hf, hc]

/-- For every `M : Mod C d.algebra`, the right categorical dimension of `M` under
`modPivotalCategory` is `(FPdim_C(M.X) / d.q) • 𝟙`. -/
theorem mod_rightDim_eq (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ := modBraidedCategory (C := C) (A := d.algebra) d.transparent
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ := d.modPivotalCategory hpos
    ∀ M : Mod C d.algebra,
      TauCeti.rightDim M =
        ((TauCeti.frobeniusPerronDim.{0} ℂ M.X / (d.q : ℝ) : ℝ) : ℂ) •
          𝟙 (𝟙_ (Mod C d.algebra)) := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : Abelian (Mod C d.algebra) := modAbelian; let _ : Linear ℂ (Mod C d.algebra) := modLinear
  let _ := d.invertibleOrder ℂ
  let _ : BraidedCategory (Mod C d.algebra) :=
    modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : TauCeti.BalancedCategory (Mod C d.algebra) := modBalancedCategory d hpos
  let _ : TauCeti.PivotalCategory (Mod C d.algebra) := modPivotalCategory d hpos
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ : TauCeti.SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun Y _ ↦ hpos Y)
  intro M
  let Mdual : Mod C d.algebra := d.dualMod M
  let hcoev : 𝟙_ (Mod C d.algebra) ⟶ M ⊗ Mdual := d.coevMod M
  let heval : Mdual ⊗ M ⟶ 𝟙_ (Mod C d.algebra) := d.evalMod ℂ M
  let hevalPre : M.Xᘁ ⊗ M.X ⟶ d.algebra := d.evalPreHom ℂ M
  apply mod_unitEnd_eq_smul_of_proj d hg_ord
  have hrM : TauCeti.rightDim M =
      hcoev ≫
        (TauCeti.BalancedCategory.twist.hom.app M ▷ Mdual) ≫
        (β_ M Mdual).hom ≫ heval := by
    rw [← TauCeti.rightTrace_id, TauCeti.rightTrace_eq_pivotalIsoApp, id_whiskerRight,
      Category.id_comp, TauCeti.pivotalOfBalanced_pivotalIsoApp_hom, comp_whiskerRight_assoc]
    congr 2
    exact TauCeti.drinfeldIso_hom_comp_evaluation M
  rw [hrM, Mod.comp_hom', Mod.comp_hom', Mod.comp_hom']
  have h1 : η[d.algebra] ≫ hcoev.hom =
      η_ M.X M.Xᘁ ≫ Mod.tensorπ M Mdual := d.one_comp_coevMod_hom M
  have h2 : Mod.tensorπ M Mdual ≫
      (TauCeti.BalancedCategory.twist.hom.app M ▷ Mdual).hom =
      ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ) ≫
        Mod.tensorπ M Mdual := by
    have ht : (TauCeti.BalancedCategory.twist.hom.app M).hom =
        (TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X := rfl
    have h2' := Mod.tensorπ_whiskerRight_hom (TauCeti.BalancedCategory.twist.hom.app M) Mdual
    change Mod.tensorπ M Mdual ≫
        (TauCeti.BalancedCategory.twist.hom.app M ▷ Mdual).hom =
        ((TauCeti.BalancedCategory.twist.hom.app M).hom ▷ Mdual.X) ≫
          Mod.tensorπ M Mdual at h2'
    rw [ht] at h2'
    exact h2'
  have h3 : Mod.tensorπ M Mdual ≫ (β_ M Mdual).hom.hom =
      (β_ M.X M.Xᘁ).hom ≫ Mod.tensorπ Mdual M :=
    modBraiding_tensorπ_hom d.transparent M Mdual
  have h4 : Mod.tensorπ Mdual M ≫ heval.hom = hevalPre :=
    d.tensorπ_evalMod_hom ℂ M
  have hstep : η[d.algebra] ≫
      (hcoev.hom ≫
        (TauCeti.BalancedCategory.twist.hom.app M ▷ Mdual).hom ≫
        (β_ M Mdual).hom.hom ≫ heval.hom) ≫
      biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ =
      η_ M.X M.Xᘁ ≫
        (TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ ≫
        (β_ M.X M.Xᘁ).hom ≫ (hevalPre ≫
        biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩) := by
    let π0 : d.algebra ⟶ 𝟙_ C := biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩
    let tM : (M ⊗ Mdual).X ⟶ (M ⊗ Mdual).X :=
      (TauCeti.BalancedCategory.twist.hom.app M ▷ Mdual).hom
    let bM : (M ⊗ Mdual).X ⟶ (Mdual ⊗ M).X := (β_ M Mdual).hom.hom
    let eM : (Mdual ⊗ M).X ⟶ d.algebra := heval.hom
    let cM : d.algebra ⟶ (M ⊗ Mdual).X := hcoev.hom
    let p1 : M.X ⊗ M.Xᘁ ⟶ (M ⊗ Mdual).X := Mod.tensorπ M Mdual
    let p2 : M.Xᘁ ⊗ M.X ⟶ (Mdual ⊗ M).X := Mod.tensorπ Mdual M
    have h1' : η[d.algebra] ≫ cM = η_ M.X M.Xᘁ ≫ p1 := h1
    have h2' : p1 ≫ tM =
        ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ) ≫ p1 := h2
    have h3' : p1 ≫ bM = (β_ M.X M.Xᘁ).hom ≫ p2 := h3
    have h4' : p2 ≫ eM = hevalPre := h4
    change η[d.algebra] ≫ (cM ≫ tM ≫ bM ≫ eM) ≫ π0 = _
    calc η[d.algebra] ≫ (cM ≫ tM ≫ bM ≫ eM) ≫ π0
        = (η[d.algebra] ≫ cM) ≫ (tM ≫ bM ≫ eM ≫ π0) := by simp only [Category.assoc]
      _ = (η_ M.X M.Xᘁ ≫ p1) ≫ (tM ≫ bM ≫ eM ≫ π0) := by rw [h1']
      _ = η_ M.X M.Xᘁ ≫ (p1 ≫ tM) ≫ bM ≫ eM ≫ π0 := by simp only [Category.assoc]
      _ = η_ M.X M.Xᘁ ≫
            ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ) ≫
            (p1 ≫ bM) ≫ eM ≫ π0 := by rw [h2', Category.assoc, Category.assoc]
      _ = η_ M.X M.Xᘁ ≫
            ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ) ≫
            (β_ M.X M.Xᘁ).hom ≫ (p2 ≫ eM) ≫ π0 := by
          rw [h3', Category.assoc, Category.assoc]
      _ = η_ M.X M.Xᘁ ≫
            ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ) ≫
            (β_ M.X M.Xᘁ).hom ≫ (hevalPre ≫ π0) := by rw [h4']
  calc η[d.algebra] ≫
        (hcoev.hom ≫
          (TauCeti.BalancedCategory.twist.hom.app M ▷ Mdual).hom ≫
          (β_ M Mdual).hom.hom ≫ heval.hom) ≫
        biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩
      = η_ M.X M.Xᘁ ≫
          (TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ ≫
          (β_ M.X M.Xᘁ).hom ≫ (hevalPre ≫
          biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩) := hstep
    _ = (d.q : ℂ)⁻¹ • (η_ M.X M.Xᘁ ≫
          (TauCeti.balancedOfBraidedPivotal C).twist.hom.app M.X ▷ M.Xᘁ ≫
          (β_ M.X M.Xᘁ).hom ≫ ε_ M.X M.Xᘁ) := by
        have hev0 : hevalPre ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ =
            (d.q : ℂ)⁻¹ • ε_ M.X M.Xᘁ := evalPreHom_comp_π_zero d M
        rw [hev0, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
    _ = (d.q : ℂ)⁻¹ • TauCeti.rightDim M.X := by
        congr 1
        rw [← TauCeti.rightTrace_id, TauCeti.rightTrace_eq_pivotalIsoApp, id_whiskerRight,
          Category.id_comp, ← TauCeti.drinfeldIso_hom_comp_evaluation,
          ← comp_whiskerRight_assoc, TauCeti.balancedOfBraidedPivotal_twist_hom_app,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (d.q : ℂ)⁻¹ • TauCeti.leftDim M.X := by
        rw [TauCeti.leftDim_eq_rightDim]
    _ = ((TauCeti.frobeniusPerronDim.{0} ℂ M.X / (d.q : ℝ) : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
        rw [hpos M.X, smul_smul, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]

/-- The Frobenius–Perron dimension in `Mod C d.algebra` is `FPdim_C(M.X) / d.q`. -/
theorem mod_frobeniusPerronDim (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra)
    let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
    let _ := modMonoidalLinear (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
    let _ := modFiniteDimensional (C := C) (A := d.algebra)
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    ∀ M : Mod C d.algebra,
      TauCeti.frobeniusPerronDim.{0} ℂ M =
        TauCeti.frobeniusPerronDim.{0} ℂ M.X / (d.q : ℝ) := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : Abelian (Mod C d.algebra) := modAbelian; let _ : Linear ℂ (Mod C d.algebra) := modLinear
  let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  let _ : ∀ M N : Mod C d.algebra, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ : BraidedCategory (Mod C d.algebra) :=
    modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : TauCeti.PivotalCategory (Mod C d.algebra) := d.modPivotalCategory hpos
  have hright : ∀ M : Mod C d.algebra,
      TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of M) =
        ((TauCeti.frobeniusPerronDim.{0} ℂ M.X / (d.q : ℝ) : ℝ) : ℂ) := by
    intro M
    rw [TauCeti.SplitK0.rightDimChar_of, endAlgEquivOfSimple_apply_eq_iff]
    exact d.mod_rightDim_eq hpos hg_ord M
  have hreal : ∀ x : TauCeti.SplitK0 (Mod C d.algebra),
      ((TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) x).re : ℂ) =
        TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) x := by
    let φ₁ : TauCeti.SplitK0 (Mod C d.algebra) →+ ℂ :=
      (Complex.ofRealHom.toAddMonoidHom.comp Complex.reAddGroupHom).comp
        (TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra)).toAddMonoidHom
    let φ₂ : TauCeti.SplitK0 (Mod C d.algebra) →+ ℂ :=
      (TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra)).toAddMonoidHom
    have hEq : φ₁ = φ₂ := TauCeti.SplitK0.hom_ext fun M ↦ by
      change ((TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of M)).re : ℂ) =
        TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of M)
      rw [hright M, Complex.ofReal_re]
    exact fun x ↦ DFunLike.congr_fun hEq x
  let χ : TauCeti.SplitK0 (Mod C d.algebra) →+* ℝ :=
    { toFun := fun x ↦ (TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) x).re
      map_one' := by simp
      map_mul' := fun x y ↦ Complex.ofReal_injective (by
        rw [hreal (x * y), Complex.ofReal_mul, hreal x, hreal y, map_mul])
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have hχ_nonneg : ∀ S : SimpleClasses (Mod C d.algebra),
      0 ≤ χ (TauCeti.SplitK0.simpleBasis (Mod C d.algebra) S) := by
    intro S
    rw [TauCeti.SplitK0.simpleBasis_apply]
    change 0 ≤ (TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of S.repr)).re
    rw [hright S.repr, Complex.ofReal_re]
    exact div_nonneg (TauCeti.frobeniusPerronDim_nonneg.{0} ℂ S.repr.X) (Nat.cast_nonneg d.q)
  have hχ_eq : χ = TauCeti.SplitK0.frobeniusPerronChar.{0} ℂ (Mod C d.algebra) :=
    TauCeti.SplitK0.eq_frobeniusPerronChar ℂ hχ_nonneg
  intro M
  have hM := DFunLike.congr_fun hχ_eq (TauCeti.SplitK0.of M)
  rw [TauCeti.SplitK0.frobeniusPerronChar_of] at hM
  rw [← hM]
  change (TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of M)).re = _
  rw [hright M, Complex.ofReal_re]

/-- Under `modPivotalCategory`, every object `M : Mod C d.algebra` has left categorical dimension
equal to its Frobenius–Perron dimension. -/
theorem mod_leftDim_eq_frobeniusPerronDim (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := modAbelian (C := C) (A := d.algebra)
    let _ := modLinear (C := C) (A := d.algebra)
    let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
    let _ := modMonoidalLinear (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
    let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
    let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
    let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
    let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
    let _ := modFiniteDimensional (C := C) (A := d.algebra)
    let _ := modBraidedCategory (C := C) (A := d.algebra) d.transparent
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ := d.modPivotalCategory hpos
    ∀ M : Mod C d.algebra,
      TauCeti.leftDim M =
        (TauCeti.frobeniusPerronDim.{0} ℂ M : ℂ) • 𝟙 (𝟙_ (Mod C d.algebra)) := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ : Abelian (Mod C d.algebra) := modAbelian; let _ : Linear ℂ (Mod C d.algebra) := modLinear
  let _ := modMonoidalPreadditive (C := C) (A := d.algebra)
  let _ := modMonoidalLinear (C := C) (A := d.algebra); let _ := d.invertibleOrder ℂ
  let _ : IsFiniteSemisimpleCategory (Mod C d.algebra) := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses (Mod C d.algebra)) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ (Mod C d.algebra)) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} (Mod C d.algebra) := d.modEssentiallySmall ℂ
  let _ : ∀ M N : Mod C d.algebra, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ : BraidedCategory (Mod C d.algebra) :=
    modBraidedCategory (C := C) (A := d.algebra) d.transparent
  let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
  let _ : TauCeti.PivotalCategory (Mod C d.algebra) := d.modPivotalCategory hpos
  intro M
  have hright : TauCeti.SplitK0.rightDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of M) =
      (TauCeti.frobeniusPerronDim.{0} ℂ M : ℂ) := by
    rw [TauCeti.SplitK0.rightDimChar_of, endAlgEquivOfSimple_apply_eq_iff,
      d.mod_frobeniusPerronDim hpos hg_ord M]
    exact d.mod_rightDim_eq hpos hg_ord M
  have hleft : TauCeti.SplitK0.leftDimChar ℂ (Mod C d.algebra) (TauCeti.SplitK0.of M) =
      (TauCeti.frobeniusPerronDim.{0} ℂ M : ℂ) := by
    have hconj := TauCeti.SplitK0.rightDimChar_apply_eq_conj (C := Mod C d.algebra)
      (TauCeti.SplitK0.of M)
    rw [hright] at hconj
    have h := congrArg (starRingEnd ℂ) hconj
    simpa only [Complex.conj_ofReal, starRingEnd_self_apply] using h.symm
  rw [← TauCeti.SplitK0.leftDimChar_of_smul_id ℂ M, hleft]

/-- The induced positive pivotal structure on `Mod C d.algebra` is spherical. -/
theorem modSphericalCategory (d : CyclicBosonAlgebra C) [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{0} C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hg_ord : ∀ (k : Fin d.q), k.1 ≠ 0 → IsEmpty (gPow d.g k.1 ≅ 𝟙_ C)) :
    let _ := d.monObj; let _ := d.isCommMonObj; let _ := preservesColimits_tensorLeft (C := C)
    let _ := preservesColimits_tensorRight (C := C); let _ := d.invertibleOrder ℂ
    let _ := modBraidedCategory (C := C) (A := d.algebra) d.transparent
    let _ : RigidCategory (Mod C d.algebra) := d.modRigidCategory ℂ
    let _ := d.modPivotalCategory hpos
    TauCeti.SphericalCategory (Mod C d.algebra) := by
  dsimp only
  let _ := d.monObj; let _ : IsCommMonObj d.algebra := d.isCommMonObj
  let _ := preservesColimits_tensorLeft (C := C); let _ := preservesColimits_tensorRight (C := C)
  let _ := d.invertibleOrder ℂ
  let E := Mod C d.algebra
  let _ : Abelian E := modAbelian; let _ : Linear ℂ E := modLinear
  let _ : MonoidalPreadditive E := modMonoidalPreadditive
  let _ : MonoidalLinear ℂ E := modMonoidalLinear
  let _ : IsFiniteSemisimpleCategory E := d.modIsFiniteSemisimpleCategory ℂ
  let _ : Finite (SimpleClasses E) := d.modFiniteSimpleClasses ℂ
  let _ : Simple (𝟙_ E) := d.modSimpleUnit ℂ hg_ord
  let _ : EssentiallySmall.{0} E := d.modEssentiallySmall ℂ
  let _ : ∀ M N : E, FiniteDimensional ℂ (M ⟶ N) := modFiniteDimensional
  let _ : BraidedCategory E := modBraidedCategory d.transparent
  let _ : RigidCategory E := d.modRigidCategory ℂ
  let _ : TauCeti.PivotalCategory E := d.modPivotalCategory hpos
  exact TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim
    (fun M _ ↦ d.mod_leftDim_eq_frobeniusPerronDim hpos hg_ord M)

end PaperLib.CategoryTheory.CyclicBosonAlgebra
