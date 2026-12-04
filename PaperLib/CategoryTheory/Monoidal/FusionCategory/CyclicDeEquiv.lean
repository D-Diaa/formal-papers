/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import PaperLib.CategoryTheory.Monoidal.ConnectedAlgebra
public import PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Rigidity
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.BraidedModCategory
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CyclicAlgebra
public import PaperLib.CategoryTheory.Monoidal.PicardGroup
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.CategoryTheory.Semisimple.Finite
import TauCeti.CategoryTheory.Semisimple.Finrank

/-!
# Simplicity of Invertibles and Fusion Structure on Cyclic De-Equivariantization

This module establishes:

1. **Simplicity of tensor-invertible objects (`PaperLib.CategoryTheory.simple_of_isInvertible`,
   `PaperLib.CategoryTheory.simple_of_tensor_iso_unit_right`,
   `PaperLib.CategoryTheory.simple_of_tensor_iso_unit_left`)**: any tensor-invertible object
   `X` (`X ⊗ Y ≅ 𝟙_ C` and `Y ⊗ X ≅ 𝟙_ C`) in a monoidal category with zero morphisms and zero
   objects is simple whenever `𝟙_ C` is simple.
2. **Canonical instances and specialization to `CyclicBosonAlgebra`
   (`PaperLib.CategoryTheory.CyclicBosonAlgebra`)**: equipping `d.carrier` (`d.algebra`) with
   canonical `MonObj`, `IsCommMonObj`, `IsTransparent`, `CasimirElement`, `IsSeparableMonObj`,
   `IsEtaleMonObj`, and `IsConnectedMonObj` structures over any commutative ring `R` (or field
   `k`) in which `(d.q : R)` is invertible, and specializing the general étale module-category
   results from `PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Rigidity`, `SeparableAlgebra`,
   and `ModuleCategory` to `Mod C d.carrier`.

## Main declarations

* `PaperLib.CategoryTheory.simple_of_isInvertible`,
  `PaperLib.CategoryTheory.simple_of_tensor_iso_unit_right`,
  `PaperLib.CategoryTheory.simple_of_tensor_iso_unit_left`.
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.carrier`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.casimirElement`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.isSeparableMonObj_carrier`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.isEtaleMonObj_carrier`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.isConnectedMonObj_carrier`.
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.maschkeSection`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modIsFiniteSemisimpleCategory`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modFiniteSimpleClasses`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modEssentiallySmall`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.gPow_simple`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modSimpleUnit`.
* `PaperLib.CategoryTheory.CyclicBosonAlgebra.dualSmulHom`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.dualMod`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.coevMod`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.evalMod`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modExactPairing`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modRightRigidCategory`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.modRigidCategory`.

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
open CategoryTheory.BraidedCategory CategoryTheory.MonObj TauCeti
open scoped MonObj ModObj ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

universe w v u

namespace PaperLib.CategoryTheory

/-! ### 1. Simplicity of Tensor-Invertible Objects -/

section InvertibleSimple

private lemma tensorRight_faithful_of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : C} (eL : Y ⊗ X ≅ 𝟙_ C) :
    (MonoidalCategory.tensorRight Y).Faithful :=
  ⟨fun {W₁ W₂} {f g} hfg ↦ by
    let u₁ : W₁ ≅ (W₁ ⊗ Y) ⊗ X :=
      (ρ_ W₁).symm ≪≫ whiskerLeftIso W₁ eL.symm ≪≫ (α_ W₁ Y X).symm
    let u₂ : W₂ ≅ (W₂ ⊗ Y) ⊗ X :=
      (ρ_ W₂).symm ≪≫ whiskerLeftIso W₂ eL.symm ≪≫ (α_ W₂ Y X).symm
    have hnat (h : W₁ ⟶ W₂) : h ≫ u₂.hom = u₁.hom ≫ (h ▷ Y) ▷ X := by
      simp only [u₁, u₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
    rw [← cancel_mono u₂.hom, hnat f, hnat g]
    exact congrArg (fun k ↦ u₁.hom ≫ k ▷ X) hfg⟩

/-- Any tensor-invertible object `X` (`MonoidalCategory.IsInvertible X`) in a monoidal category
with zero morphisms and zero objects is simple whenever the monoidal unit `𝟙_ C` is simple. -/
theorem simple_of_isInvertible {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasZeroMorphisms C] [HasZeroObject C] [Simple (𝟙_ C)] {X : C}
    (hX : MonoidalCategory.IsInvertible X) :
    Simple X := by
  obtain ⟨Y, ⟨eR⟩, ⟨eL⟩⟩ := hX
  have : (MonoidalCategory.tensorRight Y).Faithful := tensorRight_faithful_of_iso eL
  have : (MonoidalCategory.tensorRight X).Faithful := tensorRight_faithful_of_iso eR
  have hS : Simple (X ⊗ Y) := Simple.of_iso eR
  refine ⟨fun {Z} f _ ↦ ?_⟩
  have hmono_Y : Mono (f ▷ Y) := ⟨fun {W} h₁ h₂ hEq ↦ by
    let uZ : Z ≅ (Z ⊗ Y) ⊗ X :=
      (ρ_ Z).symm ≪≫ whiskerLeftIso Z eL.symm ≪≫ (α_ Z Y X).symm
    let uX : X ≅ (X ⊗ Y) ⊗ X :=
      (ρ_ X).symm ≪≫ whiskerLeftIso X eL.symm ≪≫ (α_ X Y X).symm
    have hnat : f ≫ uX.hom = uZ.hom ≫ (f ▷ Y) ▷ X := by
      simp only [uZ, uX, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
    have hfYX : Mono ((f ▷ Y) ▷ X) := by
      rw [show (f ▷ Y) ▷ X = uZ.inv ≫ f ≫ uX.hom from by rw [hnat, Iso.inv_hom_id_assoc]]
      infer_instance
    have hEqX : h₁ ▷ X ≫ (f ▷ Y) ▷ X = h₂ ▷ X ≫ (f ▷ Y) ▷ X := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, hEq]
    exact (MonoidalCategory.tensorRight X).map_injective
      ((cancel_mono ((f ▷ Y) ▷ X)).mp hEqX)⟩
  have hzObj : IsZero ((0 : C) ⊗ Y) := by
    have hzYX : IsZero (((0 : C) ⊗ Y) ⊗ X) :=
      (Limits.isZero_zero C).of_iso ((α_ (0 : C) Y X) ≪≫
        whiskerLeftIso (0 : C) eL ≪≫ ρ_ (0 : C))
    have hid : 𝟙 ((0 : C) ⊗ Y) = 0 := by
      apply (MonoidalCategory.tensorRight X).map_injective
      exact hzYX.eq_of_src _ _
    exact ⟨fun W ↦ ⟨Unique.mk ⟨0⟩ (fun g ↦ by rw [← Category.id_comp g, hid, zero_comp]; rfl)⟩,
           fun W ↦ ⟨Unique.mk ⟨0⟩ (fun g ↦ by rw [← Category.comp_id g, hid, comp_zero]; rfl)⟩⟩
  have hzero_map : (0 : Z ⟶ X) ▷ Y = 0 := by
    have hfac : (0 : Z ⟶ X) = (0 : Z ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ X) := by simp
    rw [hfac, comp_whiskerRight, hzObj.eq_of_src ((0 : (0 : C) ⟶ X) ▷ Y) 0, comp_zero]
  have hne : f ▷ Y ≫ eR.hom ≠ 0 ↔ f ≠ 0 := by
    constructor
    · intro h h0
      apply h
      rw [h0, hzero_map, zero_comp]
    · intro h h0
      apply h
      apply (MonoidalCategory.tensorRight Y).map_injective
      change f ▷ Y = (0 : Z ⟶ X) ▷ Y
      rw [hzero_map, ← cancel_mono eR.hom, zero_comp]
      exact h0
  have hiso : IsIso (f ▷ Y ≫ eR.hom) ↔ IsIso f := by
    constructor
    · intro _
      have : IsIso (f ▷ Y) := by
        rw [show f ▷ Y = (f ▷ Y ≫ eR.hom) ≫ eR.inv by simp]
        infer_instance
      let uZ : Z ≅ (Z ⊗ Y) ⊗ X :=
        (ρ_ Z).symm ≪≫ whiskerLeftIso Z eL.symm ≪≫ (α_ Z Y X).symm
      let uX : X ≅ (X ⊗ Y) ⊗ X :=
        (ρ_ X).symm ≪≫ whiskerLeftIso X eL.symm ≪≫ (α_ X Y X).symm
      have hnat : f ≫ uX.hom = uZ.hom ≫ (f ▷ Y) ▷ X := by
        simp only [uZ, uX, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left]
      have hf_eq : f = uZ.hom ≫ (f ▷ Y) ▷ X ≫ uX.inv := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hf_eq]
      infer_instance
    · intro _
      infer_instance
  have : Mono (f ▷ Y ≫ eR.hom) := mono_comp _ _
  rw [← hiso, ← hne]
  exact Simple.mono_isIso_iff_nonzero (f ▷ Y ≫ eR.hom)

/-- In a braided monoidal category with zero morphisms and zero objects and simple unit `𝟙_ C`,
any object `X` admitting a right tensor inverse `X ⊗ Y ≅ 𝟙_ C` is simple. -/
theorem simple_of_tensor_iso_unit_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [HasZeroMorphisms C] [HasZeroObject C] [Simple (𝟙_ C)] {X Y : C}
    (e : X ⊗ Y ≅ 𝟙_ C) :
    Simple X :=
  simple_of_isInvertible ((MonoidalCategory.isInvertible_iff_exists_right_iso X).mpr ⟨Y, ⟨e⟩⟩)

/-- In a braided monoidal category with zero morphisms and zero objects and simple unit `𝟙_ C`,
any object `X` admitting a left tensor inverse `Y ⊗ X ≅ 𝟙_ C` is simple. -/
theorem simple_of_tensor_iso_unit_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [HasZeroMorphisms C] [HasZeroObject C] [Simple (𝟙_ C)] {X Y : C}
    (e : Y ⊗ X ≅ 𝟙_ C) :
    Simple X :=
  simple_of_isInvertible ((MonoidalCategory.isInvertible_iff_exists_left_iso X).mpr ⟨Y, ⟨e⟩⟩)

end InvertibleSimple

/-! ### 2. Canonical Instances and Specialization to `CyclicBosonAlgebra` -/

namespace CyclicBosonAlgebra

section Instances

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- Semireducible alias of `d.algebra` used to synthesize canonical `MonObj`, `IsCommMonObj`, and
`IsTransparent` instances on `Mod C d.carrier` without `let` bindings in public signatures. -/
@[expose]
def carrier (d : CyclicBosonAlgebra C) : C := d.algebra

/-- Canonical internal monoid instance on `d.carrier`. -/
@[instance_reducible]
scoped instance instMonObjCarrier (d : CyclicBosonAlgebra C) : MonObj d.carrier := d.monObj

/-- Canonical commutative internal monoid instance on `d.carrier`. -/
scoped instance instIsCommMonObjCarrier (d : CyclicBosonAlgebra C) : IsCommMonObj d.carrier :=
  d.isCommMonObj

/-- Canonical transparency instance on `d.carrier`. -/
scoped instance instIsTransparentCarrier (d : CyclicBosonAlgebra C) : IsTransparent d.carrier where
  centralizes_all Y := d.transparent Y

/-- The Casimir element of `d.carrier` built from `d.sepElem R` over any commutative ring `R` in
which `(d.q : R)` is invertible. -/
@[expose]
def casimirElement (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    CasimirElement d.carrier where
  casimir := d.sepElem R
  casimir_mul := d.sepElem_mul R
  comm := (d.sepElem_casimir R).symm

/-- `d.carrier` is separable whenever `(d.q : R)` is invertible in `R`. -/
theorem isSeparableMonObj_carrier (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    IsSeparableMonObj d.carrier :=
  isSeparableMonObj_iff_nonempty_casimirElement.mpr ⟨d.casimirElement R⟩

/-- `d.carrier` is étale whenever `(d.q : R)` is invertible in `R`. -/
theorem isEtaleMonObj_carrier (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    IsEtaleMonObj d.carrier where
  toIsCommMonObj := d.isCommMonObj
  toIsSeparableMonObj := d.isSeparableMonObj_carrier R

end Instances

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Underlying morphism `M.X ⟶ d.carrier ⊗ M.X` of the Maschke section over `R`. -/
@[expose]
def maschkeSectionHom (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] (M : Mod C d.carrier) :
    M.X ⟶ d.carrier ⊗ M.X :=
  ((d.casimirElement R).modSection M).hom

/-- The Maschke section `M ⟶ freeMod d.carrier M.X` splitting the action counit over `R`. -/
@[expose]
def maschkeSection (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    𝟭 (Mod C d.carrier) ⟶ Mod.forget d.carrier ⋙ TauCeti.freeMod d.carrier :=
  (d.casimirElement R).unitToForgetFree

/-- The underlying morphism of `(d.maschkeSection R).app M` is `d.maschkeSectionHom R M`. -/
lemma maschkeSection_app_hom (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] (M : Mod C d.carrier) :
    ((d.maschkeSection R).app M).hom = d.maschkeSectionHom R M :=
  rfl

/-- The Maschke section splits the counit of the free–forgetful adjunction. -/
lemma maschkeSection_comp_counit (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] (M : Mod C d.carrier) :
    (d.maschkeSection R).app M ≫ (TauCeti.freeModAdjunction d.carrier).counit.app M = 𝟙 M :=
  (d.casimirElement R).modSection_counit_app M

/-- `Mod C d.carrier` is finite semisimple by Maschke's criterion whenever `(d.q : R)` is
invertible in `R`. -/
theorem modIsFiniteSemisimpleCategory (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [IsFiniteSemisimpleCategory C]
    [PreservesFiniteColimits (MonoidalLeftAction.actionLeft C d.carrier)] :
    IsFiniteSemisimpleCategory (Mod C d.carrier) := by
  have _ : IsSeparableMonObj d.carrier := d.isSeparableMonObj_carrier R
  exact PaperLib.CategoryTheory.Mod.isFiniteSemisimpleCategory

/-- `Mod C d.carrier` has finitely many simple isomorphism classes whenever `(d.q : R)` is
invertible in `R`. -/
theorem modFiniteSimpleClasses (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [IsFiniteSemisimpleCategory C]
    [Finite (SimpleClasses C)]
    [PreservesFiniteColimits (MonoidalLeftAction.actionLeft C d.carrier)] :
    Finite (SimpleClasses (Mod C d.carrier)) := by
  have _ : IsSeparableMonObj d.carrier := d.isSeparableMonObj_carrier R
  exact PaperLib.CategoryTheory.Mod.finite_simpleClasses d.carrier

/-- Over an arbitrary field `k : Type w` in which `(d.q : k)` is invertible, `Mod C d.carrier` is
essentially `w`-small. -/
theorem modEssentiallySmall (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : k)] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Finite (SimpleClasses C)]
    [PreservesFiniteColimits (MonoidalLeftAction.actionLeft C d.carrier)] :
    EssentiallySmall.{w} (Mod C d.carrier) := by
  have _ : IsSeparableMonObj d.carrier := d.isSeparableMonObj_carrier k
  exact PaperLib.CategoryTheory.Mod.essentiallySmall k d.carrier

omit [MonoidalPreadditive C] in
/-- Each `gPow d.g k.1` (`k : Fin d.q`) is simple whenever `𝟙_ C` is simple. -/
theorem gPow_simple (d : CyclicBosonAlgebra C) [Simple (𝟙_ C)] (k : Fin d.q) :
    Simple (gPow d.g k.1) :=
  simple_of_tensor_iso_unit_right (d.pairIso k)

/-- If `g^k ≇ 𝟙_ C` for `0 < k < q` and `𝟙_ C` is connected over `k`, then `d.carrier` is a
connected monoid object over `k`. -/
theorem isConnectedMonObj_carrier (k : Type w) [Field k] [Linear k C]
    (d : CyclicBosonAlgebra C)
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [IsConnectedMonObj k (𝟙_ C)]
    (hg_nontriv : ∀ j : Fin d.q, j.1 ≠ 0 → IsEmpty (gPow d.g j.1 ≅ 𝟙_ C)) :
    IsConnectedMonObj k d.carrier := by
  rw [isConnectedMonObj_iff_finrank_eq_one k d.carrier]
  let π0 : d.carrier ⟶ 𝟙_ C := biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩
  let Φ : (𝟙_ C ⟶ d.carrier) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
    { toFun := fun f ↦ f ≫ π0
      map_add' := fun f g ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r f ↦ Linear.smul_comp _ _ _ _ _ _ }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    change f = (0 : 𝟙_ C ⟶ d.algebra)
    apply biproduct.hom_ext
    intro j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, d.hq⟩ := Fin.ext hj
      subst hj0
      rw [zero_comp]
      exact hf
    · have _ : Simple (gPow d.g j.1) := d.gPow_simple j
      by_contra hne
      rw [zero_comp] at hne
      have _ : Epi (f ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) j) :=
        epi_of_ne_zero_to_simple hne
      have _ : IsIso (f ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) j) :=
        isIso_of_epi_of_ne_zero hne
      exact (hg_nontriv j hj).elim
        (asIso (f ≫ biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) j)).symm
  have hfin1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
    IsConnectedMonObj.finrank_hom_unit_eq_one k (𝟙_ C)
  have hle : Module.finrank k (𝟙_ C ⟶ d.carrier) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans_eq hfin1
  have hne : (η[d.carrier] : 𝟙_ C ⟶ d.carrier) ≠ 0 := by
    intro h0
    apply CategoryTheory.id_ne_zero (𝟙_ C)
    calc 𝟙 (𝟙_ C) = η[d.carrier] ≫ π0 := by
          rw [show (η[d.carrier] : 𝟙_ C ⟶ d.carrier) = d.oneHom from d.monObj_one, d.oneHom_eq]
          exact (biproduct.ι_π_self (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩).symm
      _ = 0 := by rw [h0, zero_comp]
  have hpos : 0 < Module.finrank k (𝟙_ C ⟶ d.carrier) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨η[d.carrier], hne⟩
  exact Nat.le_antisymm hle hpos

/-- Over an arbitrary field `k` in which `(d.q : k)` is invertible and `𝟙_ C` is connected, if
`g^k ≇ 𝟙_ C` for `0 < k < q`, then `𝟙_ (Mod C d.carrier)` is simple. -/
theorem modSimpleUnit (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : k)] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [IsConnectedMonObj k (𝟙_ C)]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (hg_nontriv : ∀ j : Fin d.q, j.1 ≠ 0 → IsEmpty (gPow d.g j.1 ≅ 𝟙_ C)) :
    Simple (𝟙_ (Mod C d.carrier)) := by
  have _ : IsSeparableMonObj d.carrier := d.isSeparableMonObj_carrier k
  have _ : IsConnectedMonObj k d.carrier := d.isConnectedMonObj_carrier k hg_nontriv
  exact PaperLib.CategoryTheory.Mod.simple_tensorUnit_of_isConnectedMonObj k d.carrier

end Semisimple

/-! ### 3. Rigidity Specialization to `Mod C d.carrier` -/

section Rigidity

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- Dual left `d.carrier`-action on `M.Xᘁ`. -/
@[expose]
def dualSmulHom (d : CyclicBosonAlgebra C) (M : Mod C d.carrier) [HasRightDual M.X] :
    d.carrier ⊗ M.Xᘁ ⟶ M.Xᘁ :=
  PaperLib.CategoryTheory.Mod.dualSmulHom M

/-- Evaluation identity characterizing `dualSmulHom`. -/
lemma dualSmulHom_eval (d : CyclicBosonAlgebra C) (M : Mod C d.carrier) [HasRightDual M.X] :
    d.dualSmulHom M ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (β_ d.carrier M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ d.carrier M.X).hom ≫
        M.Xᘁ ◁ γ[d.carrier, M.X] ≫ ε_ M.X M.Xᘁ :=
  PaperLib.CategoryTheory.Mod.dualSmulHom_eval M

/-- The unit of `d.carrier` acts trivially under `dualSmulHom`. -/
lemma dualSmulHom_one_smul (d : CyclicBosonAlgebra C) (M : Mod C d.carrier) [HasRightDual M.X] :
    η[d.carrier] ▷ M.Xᘁ ≫ d.dualSmulHom M = (λ_ M.Xᘁ).hom :=
  PaperLib.CategoryTheory.Mod.dualSmulHom_one_smul M

/-- The dual `d.carrier`-module `d.dualMod M` with underlying object `M.Xᘁ`. -/
@[expose]
def dualMod (d : CyclicBosonAlgebra C) (M : Mod C d.carrier) [HasRightDual M.X] :
    Mod C d.carrier :=
  PaperLib.CategoryTheory.Mod.dualMod M

/-- The underlying object of `d.dualMod M` is `M.Xᘁ`. -/
@[simp]
lemma dualMod_X (d : CyclicBosonAlgebra C) (M : Mod C d.carrier) [HasRightDual M.X] :
    (d.dualMod M).X = M.Xᘁ :=
  rfl

/-- The algebra unit `η[d.carrier]` typed with codomain `(𝟙_ (Mod C d.carrier)).X`. -/
@[expose]
def modUnitHom (d : CyclicBosonAlgebra C) [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)] :
    𝟙_ C ⟶ (𝟙_ (Mod C d.carrier)).X :=
  PaperLib.CategoryTheory.Mod.unitHom d.carrier

/-- Coevaluation `η_ M.X M.Xᘁ` typed with codomain `M.X ⊗ (d.dualMod M).X`. -/
@[expose]
def modCoevPre (d : CyclicBosonAlgebra C) (M : Mod C d.carrier) [HasRightDual M.X] :
    𝟙_ C ⟶ M.X ⊗ (d.dualMod M).X :=
  PaperLib.CategoryTheory.Mod.coevPre M

/-- Coevaluation `𝟙_ (Mod C d.carrier) ⟶ M ⊗ d.dualMod M`. -/
@[expose]
def coevMod (d : CyclicBosonAlgebra C) [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (M : Mod C d.carrier) [HasRightDual M.X] :
    𝟙_ (Mod C d.carrier) ⟶ M ⊗ d.dualMod M :=
  PaperLib.CategoryTheory.Mod.coevMod M

/-- Composing `coevMod` with `modUnitHom` recovers `modCoevPre ≫ Mod.tensorπ`. -/
lemma one_comp_coevMod_hom (d : CyclicBosonAlgebra C) [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (M : Mod C d.carrier) [HasRightDual M.X] :
    d.modUnitHom ≫ (d.coevMod M).hom =
      d.modCoevPre M ≫ CategoryTheory.Mod.tensorπ M (d.dualMod M) :=
  PaperLib.CategoryTheory.Mod.one_comp_coevMod_hom M

/-- Pre-descended evaluation `M.Xᘁ ⊗ M.X ⟶ d.carrier` over `R`. -/
@[expose]
def evalPreHom (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] (M : Mod C d.carrier) [HasRightDual M.X] :
    M.Xᘁ ⊗ M.X ⟶ d.carrier :=
  (d.casimirElement R).evalPreHom M

/-- Pre-descended evaluation `evalPreHom` typed between `(d.dualMod M).X ⊗ M.X` and
`(𝟙_ (Mod C d.carrier)).X`. -/
@[expose]
def modEvalPre (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (M : Mod C d.carrier) [HasRightDual M.X] :
    (d.dualMod M).X ⊗ M.X ⟶ (𝟙_ (Mod C d.carrier)).X :=
  (d.casimirElement R).modEvalPre M

/-- Evaluation `d.dualMod M ⊗ M ⟶ 𝟙_ (Mod C d.carrier)` over `R`. -/
@[expose]
def evalMod (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (M : Mod C d.carrier) [HasRightDual M.X] :
    d.dualMod M ⊗ M ⟶ 𝟙_ (Mod C d.carrier) :=
  (d.casimirElement R).evalMod M

/-- Precomposing `evalMod` with `Mod.tensorπ` recovers `modEvalPre`. -/
lemma tensorπ_evalMod_hom (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (M : Mod C d.carrier) [HasRightDual M.X] :
    CategoryTheory.Mod.tensorπ (d.dualMod M) M ≫ (d.evalMod R M).hom = d.modEvalPre R M :=
  (d.casimirElement R).tensorπ_evalMod_hom M

/-- Exact pairing `(M, d.dualMod M)` in `Mod C d.carrier`. -/
@[expose, instance_reducible]
def modExactPairing (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    (M : Mod C d.carrier) [HasRightDual M.X] :
    ExactPairing M (d.dualMod M) :=
  (d.casimirElement R).exactPairing M

/-- Right rigidity of `Mod C d.carrier` over any commutative ring `R` in which `(d.q : R)` is
invertible. -/
@[expose, instance_reducible]
def modRightRigidCategory (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [RightRigidCategory C]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)] :
    RightRigidCategory (Mod C d.carrier) :=
  (d.casimirElement R).rightRigidCategory

/-- Rigidity of `Mod C d.carrier` over any commutative ring `R` in which `(d.q : R)` is
invertible, obtaining left duals from right duals via the canonical transparent braiding. -/
@[expose, instance_reducible]
def modRigidCategory (R : Type w) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] [RightRigidCategory C]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)] :
    RigidCategory (Mod C d.carrier) :=
  (d.casimirElement R).rigidCategory

end Rigidity

end CyclicBosonAlgebra

end PaperLib.CategoryTheory
