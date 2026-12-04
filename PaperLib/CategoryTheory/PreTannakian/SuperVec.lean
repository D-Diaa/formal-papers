/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.PreTannakian.Basic
public import PaperLib.CategoryTheory.PreTannakian.ExteriorPower
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.ZMod.Basic

/-!
# Super-Vector Spaces as a Pre-Tannakian Sharpness Witness

Over a field `k` in which `2` is invertible (in particular, any field of characteristic zero),
the category `SuperVecCat k` of finite-dimensional `ℤ/2ℤ`-graded vector spaces with the Koszul
signed symmetric braiding is realized canonically by wrapping finite-dimensional representations
`FDRep k (Multiplicative (ZMod 2))` and twisting the symmetric braiding by the central parity
involution `Multiplicative.ofAdd (1 : ZMod 2)`.

This file verifies that `SuperVecCat k` is a pre-Tannakian category over `k`, constructs the
odd one-dimensional super-line `SuperVecCat.oddLine k`, computes its scalar categorical dimension
`-1`, shows that every normalized antisymmetrizer on `(oddLine k)^{\otimes N}` equals the
identity morphism so that every categorical exterior power `exteriorPowerObj k (oddLine k) N` is
nonzero, and deduces unconditionally that `oddLine k` admits no `k`-linear braided strong monoidal
realization from `TauCeti.FGComoduleCat k H` for any commutative Hopf `k`-algebra `H`. This
demonstrates the sharpness of the exterior-power vanishing hypothesis in Deligne's Tannakian
reconstruction theorem.

## Main declarations

* `CategoryTheory.SuperVecCat`: canonical category of finite-dimensional super-vector spaces over
  `k`, wrapping `FDRep k (Multiplicative (ZMod 2))` with the Koszul signed symmetric braiding.
* `CategoryTheory.SuperVecCat.instIsPreTannakian`: pre-Tannakian structure on `SuperVecCat k`
  whenever `Invertible (2 : k)`.
* `CategoryTheory.SuperVecCat.oddLine`: the odd one-dimensional super-line `k^{0|1}` in
  `SuperVecCat k`.
* `CategoryTheory.SuperVecCat.braiding_oddLine_eq_neg_id`,
  `CategoryTheory.SuperVecCat.quantumDim_oddLine`,
  `CategoryTheory.SuperVecCat.scalarDim_oddLine`: Koszul braiding `-𝟙`, quantum dimension
  `(-1 : k) • 𝟙`, and scalar dimension `-1` of `oddLine k`.
* `CategoryTheory.SuperVecCat.tensorPowPerm_oddLine`,
  `CategoryTheory.SuperVecCat.antisymmetrizerLinear_oddLine`,
  `CategoryTheory.SuperVecCat.not_isZero_exteriorPowerObj_oddLine`: every permutation acts on
  `(oddLine k)^{\otimes N}` by its sign, every antisymmetrizer is the identity, and no exterior
  power of `oddLine k` vanishes.
* `CategoryTheory.SuperVecCat.scalarDim_oddLine_ne_natCast`,
  `CategoryTheory.SuperVecCat.not_exists_comodule_realization_oddLine`: in characteristic zero,
  `oddLine k` has scalar dimension outside `ℕ` and cannot be realized via any `k`-linear braided
  strong monoidal functor `TauCeti.FGComoduleCat k H ⥤ SuperVecCat k`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open scoped ZeroObject TensorProduct PaperLib.CategoryTheory

universe u v

namespace CategoryTheory

/-- The canonical category of finite-dimensional super-vector spaces over a field `k`, realized
as `FDRep k (Multiplicative (ZMod 2))` equipped with the Koszul signed symmetric braiding. -/
@[ext]
structure SuperVecCat (k : Type u) [Field k] where
  /-- The underlying finite-dimensional representation of `Multiplicative (ZMod 2)`. -/
  rep : FDRep.{u} k (Multiplicative (ZMod 2))

namespace SuperVecCat

/-! ### 1. Koszul Braiding on `FDRep k (Multiplicative (ZMod 2))` -/

section KoszulBraiding

variable {k : Type u} [Field k]

private abbrev parityUnit : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (1 : ZMod 2)

private theorem parityUnit_mul_self : parityUnit * parityUnit = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
  decide

private theorem whiskerLeft_neg_hom {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ (-f) = -(X ◁ f) :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel, MonoidalPreadditive.whiskerLeft_zero]

private theorem neg_whiskerRight_hom {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {X Y : C} (f : X ⟶ Y) (Z : C) :
    (-f) ▷ Z = -(f ▷ Z) :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← MonoidalPreadditive.add_whiskerRight, neg_add_cancel,
      MonoidalPreadditive.zero_whiskerRight]

private theorem whiskerLeft_sub_hom (X : FDRep.{u} k (Multiplicative (ZMod 2)))
    {Y Z : FDRep.{u} k (Multiplicative (ZMod 2))} (f g : Y ⟶ Z) :
    X ◁ (f - g) = X ◁ f - X ◁ g := by
  rw [sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add, whiskerLeft_neg_hom, ← sub_eq_add_neg]

private theorem sub_whiskerRight_hom {X Y : FDRep.{u} k (Multiplicative (ZMod 2))}
    (f g : X ⟶ Y) (Z : FDRep.{u} k (Multiplicative (ZMod 2))) :
    (f - g) ▷ Z = f ▷ Z - g ▷ Z := by
  rw [sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, neg_whiskerRight_hom, ← sub_eq_add_neg]

/-- Action of the central parity involution `u = ofAdd 1` on `V : FDRep k (Z/2Z)`. -/
private noncomputable def uAction (V : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⟶ V where
  hom := (Action.ρ V parityUnit).asHom
  comm g := by
    change (Action.ρ V g).asHom ≫ (Action.ρ V parityUnit).asHom =
      (Action.ρ V parityUnit).asHom ≫ (Action.ρ V g).asHom
    rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm]

private theorem uAction_comp_self (V : FDRep.{u} k (Multiplicative (ZMod 2))) :
    uAction V ≫ uAction V = 𝟙 V := by
  ext1
  change (Action.ρ V parityUnit).asHom ≫ (Action.ρ V parityUnit).asHom = 𝟙 V.V
  rw [← End.mul_asHom, ← map_mul, parityUnit_mul_self, map_one]
  rfl

private theorem uAction_naturality {V W : FDRep.{u} k (Multiplicative (ZMod 2))} (f : V ⟶ W) :
    f ≫ uAction W = uAction V ≫ f := by
  ext1
  exact (f.comm parityUnit).symm

private theorem uAction_tensorUnit :
    uAction (𝟙_ (FDRep.{u} k (Multiplicative (ZMod 2)))) =
      𝟙 (𝟙_ (FDRep.{u} k (Multiplicative (ZMod 2)))) := by
  ext1
  apply FGModuleCat.hom_ext
  rfl

private theorem uAction_tensorObj (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    uAction (V ⊗ W) = uAction V ⊗ₘ uAction W := by
  ext1
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v w
  rfl

variable [Invertible (2 : k)]

/-- The odd eigenspace projection `⅟2 • (𝟙 V - uAction V)` in `FDRep k (Z/2Z)`. -/
private noncomputable def oddProjHom (V : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⟶ V :=
  ⅟(2 : k) • (𝟙 V - uAction V)

private theorem oddProjHom_def (V : FDRep.{u} k (Multiplicative (ZMod 2))) :
    oddProjHom V = ⅟(2 : k) • (𝟙 V - uAction V) :=
  rfl

private theorem uAction_eq_id_sub_two_smul_oddProjHom
    (V : FDRep.{u} k (Multiplicative (ZMod 2))) :
    uAction V = 𝟙 V - (2 : k) • oddProjHom V := by
  rw [oddProjHom_def, smul_smul, mul_invOf_self, one_smul, sub_sub_cancel]

private theorem oddProjHom_comp_self (V : FDRep.{u} k (Multiplicative (ZMod 2))) :
    oddProjHom V ≫ oddProjHom V = oddProjHom V := by
  rw [oddProjHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    uAction_comp_self]
  have h : 𝟙 V - uAction V - (uAction V - 𝟙 V) = (2 : k) • (𝟙 V - uAction V) := by
    rw [two_smul]
    abel
  rw [h, smul_smul, mul_assoc, invOf_mul_self, mul_one]

private theorem oddProjHom_naturality {V W : FDRep.{u} k (Multiplicative (ZMod 2))} (f : V ⟶ W) :
    f ≫ oddProjHom W = oddProjHom V ≫ f := by
  simp only [oddProjHom_def, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.comp_id, Category.id_comp, uAction_naturality]

private theorem oddProjHom_tensorObj (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    oddProjHom (V ⊗ W) =
      oddProjHom V ▷ W + V ◁ oddProjHom W - (2 : k) • (oddProjHom V ⊗ₘ oddProjHom W) := by
  have h4 : (2 : k) * 2 = 4 := by norm_num
  have hu : uAction (V ⊗ W) =
      𝟙 (V ⊗ W) - (2 : k) • (oddProjHom V ▷ W) - (2 : k) • (V ◁ oddProjHom W) +
        (4 : k) • (oddProjHom V ⊗ₘ oddProjHom W) := by
    rw [uAction_tensorObj, uAction_eq_id_sub_two_smul_oddProjHom V,
      uAction_eq_id_sub_two_smul_oddProjHom W, tensorHom_def, sub_whiskerRight_hom,
      whiskerLeft_sub_hom]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, ← tensorHom_def,
      smul_sub, smul_smul, h4]
    abel
  rw [oddProjHom_def, hu]
  have hsub : 𝟙 (V ⊗ W) -
      (𝟙 (V ⊗ W) - (2 : k) • (oddProjHom V ▷ W) - (2 : k) • (V ◁ oddProjHom W) +
        (4 : k) • (oddProjHom V ⊗ₘ oddProjHom W)) =
      (2 : k) • (oddProjHom V ▷ W + V ◁ oddProjHom W -
        (2 : k) • (oddProjHom V ⊗ₘ oddProjHom W)) := by
    simp only [smul_sub, smul_add, smul_smul, h4]
    abel
  rw [hsub, smul_smul, invOf_mul_self, one_smul]

/-- The Koszul sign-twist automorphism `𝟙 (V ⊗ W) - 2 • (oddProjHom V ⊗ₘ oddProjHom W)`. -/
private noncomputable def superTwistHom
    (V W : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⊗ W ⟶ V ⊗ W :=
  𝟙 (V ⊗ W) - (2 : k) • (oddProjHom V ⊗ₘ oddProjHom W)

private theorem superTwistHom_def (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    superTwistHom V W = 𝟙 (V ⊗ W) - (2 : k) • (oddProjHom V ⊗ₘ oddProjHom W) :=
  rfl

private theorem superTwistHom_comp_self (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    superTwistHom V W ≫ superTwistHom V W = 𝟙 (V ⊗ W) := by
  rw [superTwistHom_def]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    Linear.smul_comp, Linear.comp_smul, tensorHom_comp_tensorHom, oddProjHom_comp_self,
    smul_sub, smul_smul]
  have h4 : (2 : k) * 2 = 4 := by norm_num
  have h22 : (2 : k) • (oddProjHom V ⊗ₘ oddProjHom W) +
      (2 : k) • (oddProjHom V ⊗ₘ oddProjHom W) =
      (4 : k) • (oddProjHom V ⊗ₘ oddProjHom W) := by
    rw [← add_smul]
    norm_num
  rw [h4, ← h22]
  abel

private theorem superTwistHom_naturality
    {V V' W W' : FDRep.{u} k (Multiplicative (ZMod 2))} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ superTwistHom V' W' = superTwistHom V W ≫ (f ⊗ₘ g) := by
  simp only [superTwistHom_def, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp, Linear.comp_smul, Linear.smul_comp, tensorHom_comp_tensorHom,
    oddProjHom_naturality]

/-- The Koszul-twisted symmetric braiding morphism `V ⊗ W ⟶ W ⊗ V` in `FDRep k (Z/2Z)`. -/
private noncomputable def superBraidingHom
    (V W : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⊗ W ⟶ W ⊗ V :=
  superTwistHom V W ≫ (β_ V W).hom

private theorem superBraidingHom_def (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    superBraidingHom V W = superTwistHom V W ≫ (β_ V W).hom :=
  rfl

private theorem superBraidingHom_eq_braiding_comp_superTwist
    (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    superBraidingHom V W = (β_ V W).hom ≫ superTwistHom W V := by
  simp only [superBraidingHom_def, superTwistHom_def, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul, braiding_naturality]

private theorem superBraidingHom_comp_self (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    superBraidingHom V W ≫ superBraidingHom W V = 𝟙 (V ⊗ W) := by
  rw [superBraidingHom_def, superBraidingHom_eq_braiding_comp_superTwist, Category.assoc,
    SymmetricCategory.symmetry_assoc, superTwistHom_comp_self]

private theorem superBraidingHom_naturality_left
    {V V' : FDRep.{u} k (Multiplicative (ZMod 2))} (f : V ⟶ V')
    (W : FDRep.{u} k (Multiplicative (ZMod 2))) :
    f ▷ W ≫ superBraidingHom V' W = superBraidingHom V W ≫ W ◁ f := by
  rw [superBraidingHom_def, superBraidingHom_def, ← tensorHom_id, ← Category.assoc,
    superTwistHom_naturality, Category.assoc, tensorHom_id, braiding_naturality_left,
    Category.assoc]

private theorem superBraidingHom_naturality_right
    (V : FDRep.{u} k (Multiplicative (ZMod 2)))
    {W W' : FDRep.{u} k (Multiplicative (ZMod 2))} (g : W ⟶ W') :
    V ◁ g ≫ superBraidingHom V W' = superBraidingHom V W ≫ g ▷ V := by
  rw [superBraidingHom_def, superBraidingHom_def, ← id_tensorHom, ← Category.assoc,
    superTwistHom_naturality, Category.assoc, id_tensorHom, braiding_naturality_right,
    Category.assoc]

private theorem superTwistHom_tensor_right
    (X Y Z : FDRep.{u} k (Multiplicative (ZMod 2))) :
    (α_ X Y Z).hom ≫ superTwistHom X (Y ⊗ Z) =
      (superTwistHom X Y ▷ Z) ≫ (α_ X Y Z).hom ≫
        (𝟙 (X ⊗ (Y ⊗ Z)) - (2 : k) • (oddProjHom X ⊗ₘ (Y ◁ oddProjHom Z))) := by
  rw [superTwistHom_def, superTwistHom_def, oddProjHom_tensorObj, sub_whiskerRight_hom]
  simp only [MonoidalLinear.smul_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub,
    Linear.smul_comp, Linear.comp_smul, id_whiskerRight, Category.id_comp, Category.comp_id]
  have h1 : (oddProjHom X ⊗ₘ (oddProjHom Y ▷ Z + Y ◁ oddProjHom Z -
      (2 : k) • (oddProjHom Y ⊗ₘ oddProjHom Z))) =
      oddProjHom X ⊗ₘ (oddProjHom Y ▷ Z) + oddProjHom X ⊗ₘ (Y ◁ oddProjHom Z) -
      (2 : k) • (oddProjHom X ⊗ₘ (oddProjHom Y ⊗ₘ oddProjHom Z)) := by
    simp only [tensorHom_def, whiskerLeft_sub_hom, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sub, Preadditive.comp_add, Linear.comp_smul]
  have ha1 : (α_ X Y Z).hom ≫ (oddProjHom X ⊗ₘ (oddProjHom Y ▷ Z)) =
      ((oddProjHom X ⊗ₘ oddProjHom Y) ▷ Z) ≫ (α_ X Y Z).hom := by
    symm
    rw [← tensorHom_id, ← tensorHom_id, associator_naturality, tensorHom_id]
  have ha2 : ((oddProjHom X ⊗ₘ oddProjHom Y) ▷ Z) ≫ (α_ X Y Z).hom ≫
      (oddProjHom X ⊗ₘ (Y ◁ oddProjHom Z)) =
      (α_ X Y Z).hom ≫ (oddProjHom X ⊗ₘ (oddProjHom Y ⊗ₘ oddProjHom Z)) := by
    rw [← Category.assoc, ← ha1, Category.assoc, tensorHom_comp_tensorHom, oddProjHom_comp_self,
      ← tensorHom_def]
  rw [h1]
  simp only [Preadditive.comp_sub, Preadditive.comp_add, Linear.comp_smul, smul_sub, smul_add,
    smul_smul, ha1, ha2]
  abel

private theorem superBraidingHom_hexagon_forward
    (X Y Z : FDRep.{u} k (Multiplicative (ZMod 2))) :
    (α_ X Y Z).hom ≫ superBraidingHom X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      superBraidingHom X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superBraidingHom X Z := by
  have hmove : (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superTwistHom X Z =
      (α_ X Y Z).hom ≫
        (𝟙 (X ⊗ (Y ⊗ Z)) - (2 : k) • (oddProjHom X ⊗ₘ (Y ◁ oddProjHom Z))) ≫
        (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
    simp only [superTwistHom_def, whiskerLeft_sub_hom, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc]
    congr 2
    calc (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (oddProjHom X ⊗ₘ oddProjHom Z)
        = (β_ X Y).hom ▷ Z ≫ ((Y ◁ oddProjHom X) ⊗ₘ oddProjHom Z) ≫ (α_ Y X Z).hom := by
            rw [← id_tensorHom (X := Y), ← id_tensorHom (X := Y), ← associator_naturality]
      _ = ((oddProjHom X ▷ Y) ⊗ₘ oddProjHom Z) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
            rw [← tensorHom_id (f := (β_ X Y).hom), tensorHom_comp_tensorHom_assoc,
              ← braiding_naturality_left, Category.id_comp, ← Category.comp_id (oddProjHom Z),
              ← tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_id]
      _ = (α_ X Y Z).hom ≫ (oddProjHom X ⊗ₘ (Y ◁ oddProjHom Z)) ≫
            (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
            symm
            rw [← tensorHom_id (f := oddProjHom X), ← id_tensorHom (X := Y),
              ← associator_naturality_assoc, Iso.hom_inv_id_assoc]
  calc (α_ X Y Z).hom ≫ superBraidingHom X (Y ⊗ Z) ≫ (α_ Y Z X).hom
      = ((α_ X Y Z).hom ≫ superTwistHom X (Y ⊗ Z)) ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
          simp only [superBraidingHom_def, Category.assoc]
    _ = (superTwistHom X Y ▷ Z) ≫ (α_ X Y Z).hom ≫
          (𝟙 (X ⊗ (Y ⊗ Z)) - (2 : k) • (oddProjHom X ⊗ₘ (Y ◁ oddProjHom Z))) ≫
          (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) := by
          rw [superTwistHom_tensor_right, ← hexagon_forward]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (superTwistHom X Y ▷ Z) ≫ ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
          Y ◁ superTwistHom X Z) ≫ Y ◁ (β_ X Z).hom := by
          simp only [← Category.assoc]
          congr 1
          simp only [Category.assoc, hmove]
    _ = superBraidingHom X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superBraidingHom X Z := by
          simp only [superBraidingHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

private noncomputable def superBraidingIso
    (V W : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⊗ W ≅ W ⊗ V where
  hom := superBraidingHom V W
  inv := superBraidingHom W V
  hom_inv_id := superBraidingHom_comp_self V W
  inv_hom_id := superBraidingHom_comp_self W V

private theorem superBraidingHom_hexagon_reverse
    (X Y Z : FDRep.{u} k (Multiplicative (ZMod 2))) :
    (α_ X Y Z).inv ≫ superBraidingHom (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ superBraidingHom Y Z ≫ (α_ X Z Y).inv ≫ superBraidingHom X Z ▷ Y := by
  let eL : (Z ⊗ X) ⊗ Y ≅ X ⊗ (Y ⊗ Z) := α_ Z X Y ≪≫ superBraidingIso Z (X ⊗ Y) ≪≫ α_ X Y Z
  let eR : (Z ⊗ X) ⊗ Y ≅ X ⊗ (Y ⊗ Z) :=
    whiskerRightIso (superBraidingIso Z X) Y ≪≫ α_ X Z Y ≪≫
      whiskerLeftIso X (superBraidingIso Z Y)
  have hEq : eL = eR := Iso.ext (superBraidingHom_hexagon_forward Z X Y)
  simpa [eL, eR, superBraidingIso, Category.assoc] using congrArg Iso.inv hEq

end KoszulBraiding

/-! ### 2. Category, Abelian, `k`-Linear, Monoidal, Rigid, and Symmetric Structure -/

section Structure

variable {k : Type u} [Field k]

/-- Morphisms in `SuperVecCat k` are morphisms of the underlying `Multiplicative (ZMod 2)`
representations. -/
@[ext]
structure Hom (V W : SuperVecCat k) where
  /-- The underlying morphism in `FDRep k (Multiplicative (ZMod 2))`. -/
  hom : V.rep ⟶ W.rep

/-- Category structure on `SuperVecCat k`, induced from `FDRep k (Multiplicative (ZMod 2))`. -/
instance instCategory : Category (SuperVecCat k) where
  Hom V W := Hom V W
  id V := ⟨𝟙 V.rep⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

variable (k) in
private def forget : SuperVecCat k ⥤ FDRep.{u} k (Multiplicative (ZMod 2)) where
  obj V := V.rep
  map f := f.hom

variable (k) in
private def ofFunctor : FDRep.{u} k (Multiplicative (ZMod 2)) ⥤ SuperVecCat k where
  obj V := ⟨V⟩
  map f := ⟨f⟩

variable (k) in
private def forgetEquiv : SuperVecCat k ≌ FDRep.{u} k (Multiplicative (ZMod 2)) where
  functor := forget k
  inverse := ofFunctor k
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private instance instIsEquivalenceForget : (forget k).IsEquivalence :=
  (forgetEquiv k).isEquivalence_functor

/-- Abelian (and preadditive) structure on `SuperVecCat k`, transferred along the equivalence
with `FDRep k (Multiplicative (ZMod 2))`. -/
noncomputable instance instAbelian : Abelian (SuperVecCat k) :=
  let _ : Preadditive (SuperVecCat k) :=
    { homGroup := fun V W ↦
        let _ : Add (V ⟶ W) := ⟨fun f g ↦ ⟨f.hom + g.hom⟩⟩
        let _ : Zero (V ⟶ W) := ⟨⟨0⟩⟩
        let _ : Neg (V ⟶ W) := ⟨fun f ↦ ⟨-f.hom⟩⟩
        let _ : Sub (V ⟶ W) := ⟨fun f g ↦ ⟨f.hom - g.hom⟩⟩
        let _ : SMul ℕ (V ⟶ W) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩
        let _ : SMul ℤ (V ⟶ W) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩
        Function.Injective.addCommGroup Hom.hom (fun _ _ h ↦ Hom.ext h) rfl (fun _ _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      add_comp := fun _ _ _ _ _ _ ↦ Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
      comp_add := fun _ _ _ _ _ _ ↦ Hom.ext (Preadditive.comp_add _ _ _ _ _ _) }
  let e : SuperVecCat k ≌ FDRep.{u} k (Multiplicative (ZMod 2)) :=
    { functor := { obj := SuperVecCat.rep, map := Hom.hom }
      inverse := { obj := SuperVecCat.mk, map := Hom.mk }
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }
  let _ : e.functor.IsEquivalence := e.isEquivalence_functor
  let _ : HasFiniteProducts (SuperVecCat k) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  abelianOfEquivalence e.functor

/-- `k`-linear structure on `SuperVecCat k`, induced from `FDRep k (Multiplicative (ZMod 2))`. -/
noncomputable instance instLinear : Linear k (SuperVecCat k) where
  homModule V W :=
    let _ : SMul k (V ⟶ W) := ⟨fun c f ↦ ⟨c • f.hom⟩⟩
    Function.Injective.module k
      { toFun := Hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      (fun _ _ h ↦ Hom.ext h) (fun _ _ ↦ rfl)
  smul_comp _ _ _ _ _ _ := Hom.ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (Linear.comp_smul _ _ _ _ _ _)

/-- Monoidal category structure on `SuperVecCat k`, induced from
`FDRep k (Multiplicative (ZMod 2))`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (SuperVecCat k) :=
  let iso {V W : SuperVecCat k} (e : V.rep ≅ W.rep) : V ≅ W :=
    { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩
      hom_inv_id := Hom.ext e.hom_inv_id, inv_hom_id := Hom.ext e.inv_hom_id }
  let _ : MonoidalCategoryStruct (SuperVecCat k) :=
    { tensorObj := fun V W ↦ ⟨V.rep ⊗ W.rep⟩
      tensorUnit := ⟨𝟙_ (FDRep.{u} k (Multiplicative (ZMod 2)))⟩
      whiskerLeft := fun V _ _ f ↦ ⟨V.rep ◁ f.hom⟩
      whiskerRight := fun f W ↦ ⟨f.hom ▷ W.rep⟩
      tensorHom := fun f g ↦ ⟨f.hom ⊗ₘ g.hom⟩
      associator := fun X Y Z ↦ iso (α_ X.rep Y.rep Z.rep)
      leftUnitor := fun X ↦ iso (λ_ X.rep)
      rightUnitor := fun X ↦ iso (ρ_ X.rep) }
  { tensorHom_def := fun f g ↦ Hom.ext (MonoidalCategory.tensorHom_def f.hom g.hom)
    id_tensorHom_id := fun X Y ↦ Hom.ext (MonoidalCategory.id_tensorHom_id X.rep Y.rep)
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      Hom.ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
    whiskerLeft_id := fun X Y ↦ Hom.ext (MonoidalCategory.whiskerLeft_id X.rep Y.rep)
    id_whiskerRight := fun X Y ↦ Hom.ext (MonoidalCategory.id_whiskerRight X.rep Y.rep)
    associator_naturality := fun f₁ f₂ f₃ ↦
      Hom.ext (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
    leftUnitor_naturality := fun f ↦ Hom.ext (MonoidalCategory.leftUnitor_naturality f.hom)
    rightUnitor_naturality := fun f ↦ Hom.ext (MonoidalCategory.rightUnitor_naturality f.hom)
    pentagon := fun W X Y Z ↦ Hom.ext (MonoidalCategory.pentagon W.rep X.rep Y.rep Z.rep)
    triangle := fun X Y ↦ Hom.ext (MonoidalCategory.triangle X.rep Y.rep) }

/-- Additive tensor product on `SuperVecCat k`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (SuperVecCat k) where
  whiskerLeft_zero := Hom.ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Hom.ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := Hom.ext (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := Hom.ext (MonoidalPreadditive.add_whiskerRight _ _)

/-- `k`-bilinear tensor product on `SuperVecCat k`. -/
instance instMonoidalLinear : MonoidalLinear k (SuperVecCat k) where
  whiskerLeft_smul := fun W {_ _} r f ↦ Hom.ext (MonoidalLinear.whiskerLeft_smul W.rep r f.hom)
  smul_whiskerRight := fun r {_ _} f W ↦ Hom.ext (MonoidalLinear.smul_whiskerRight r f.hom W.rep)

/-- Rigid structure on `SuperVecCat k`, with duals, evaluations, and coevaluations transferred
from `FDRep k (Multiplicative (ZMod 2))`. -/
noncomputable instance instRigidCategory : RigidCategory (SuperVecCat k) where
  rightDual V :=
    { rightDual := ⟨V.repᘁ⟩
      exact :=
        { evaluation' := ⟨ε_ V.rep V.repᘁ⟩
          coevaluation' := ⟨η_ V.rep V.repᘁ⟩
          evaluation_coevaluation' := Hom.ext (evaluation_coevaluation V.rep V.repᘁ)
          coevaluation_evaluation' := Hom.ext (coevaluation_evaluation V.rep V.repᘁ) } }
  leftDual V :=
    { leftDual := ⟨ᘁV.rep⟩
      exact :=
        { evaluation' := ⟨ε_ (ᘁV.rep) V.rep⟩
          coevaluation' := ⟨η_ (ᘁV.rep) V.rep⟩
          evaluation_coevaluation' := Hom.ext (evaluation_coevaluation (ᘁV.rep) V.rep)
          coevaluation_evaluation' := Hom.ext (coevaluation_evaluation (ᘁV.rep) V.rep) } }

/-- Koszul signed symmetric braiding on `SuperVecCat k` whenever `2` is invertible in `k`. -/
noncomputable instance instSymmetricCategory [Invertible (2 : k)] :
    SymmetricCategory (SuperVecCat k) :=
  let uAct (V : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⟶ V :=
    { hom := (Action.ρ V (Multiplicative.ofAdd (1 : ZMod 2))).asHom
      comm := fun g ↦ by
        change (Action.ρ V g).asHom ≫
            (Action.ρ V (Multiplicative.ofAdd (1 : ZMod 2))).asHom =
          (Action.ρ V (Multiplicative.ofAdd (1 : ZMod 2))).asHom ≫ (Action.ρ V g).asHom
        rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm] }
  let oddP (V : FDRep.{u} k (Multiplicative (ZMod 2))) : V ⟶ V :=
    ⅟(2 : k) • (𝟙 V - uAct V)
  let sBr (V W : FDRep.{u} k (Multiplicative (ZMod 2))) :
      MonoidalCategoryStruct.tensorObj V W ⟶ MonoidalCategoryStruct.tensorObj W V :=
    (𝟙 (MonoidalCategoryStruct.tensorObj V W) - (2 : k) • (oddP V ⊗ₘ oddP W)) ≫ (β_ V W).hom
  let _ : BraidedCategory (SuperVecCat k) :=
    { braiding := fun V W ↦
        { hom := ⟨sBr V.rep W.rep⟩
          inv := ⟨sBr W.rep V.rep⟩
          hom_inv_id := by exact Hom.ext (superBraidingHom_comp_self V.rep W.rep)
          inv_hom_id := by exact Hom.ext (superBraidingHom_comp_self W.rep V.rep) }
      braiding_naturality_left := fun f W ↦ by
        exact Hom.ext (superBraidingHom_naturality_left f.hom W.rep)
      braiding_naturality_right := fun V _ _ g ↦ by
        exact Hom.ext (superBraidingHom_naturality_right V.rep g.hom)
      hexagon_forward := fun X Y Z ↦ by
        exact Hom.ext (superBraidingHom_hexagon_forward X.rep Y.rep Z.rep)
      hexagon_reverse := fun X Y Z ↦ by
        exact Hom.ext (superBraidingHom_hexagon_reverse X.rep Y.rep Z.rep) }
  { symmetry := fun V W ↦ by exact Hom.ext (superBraidingHom_comp_self V.rep W.rep) }

end Structure

section PreTannakian

variable (k : Type u) [Field k]

/-- Every object of `SuperVecCat k` is Artinian, descended along the equivalence with
`FDRep k (Multiplicative (ZMod 2))`. -/
instance instIsArtinianObject (V : SuperVecCat k) : IsArtinianObject V :=
  isArtinianObject_of_faithful_of_preservesFiniteLimits (forget k) V

/-- Every object of `SuperVecCat k` is Noetherian, descended along the equivalence with
`FDRep k (Multiplicative (ZMod 2))`. -/
instance instIsNoetherianObject (V : SuperVecCat k) : IsNoetherianObject V :=
  isNoetherianObject_of_faithful_of_preservesFiniteLimits (forget k) V

/-- The canonical `k`-algebra map `k → End (𝟙_ (SuperVecCat k))` is bijective. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (SuperVecCat k)))) := by
  have hbij :=
    (FDRep.instIsPreTannakian k (Multiplicative (ZMod 2))).bijective_algebraMap_end_unit
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩
  · have h := congrArg (fun g : End (𝟙_ (SuperVecCat k)) ↦ g.asHom.hom) hab
    apply hbij.injective
    apply End.ext
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h ⊢
    exact h
  · obtain ⟨c, hc⟩ := hbij.surjective (End.of f.asHom.hom)
    refine ⟨c, End.ext (Hom.ext ?_)⟩
    have hc' := congrArg End.asHom hc
    rw [Algebra.algebraMap_eq_smul_one] at hc' ⊢
    exact hc'

/-- Whenever `2` is invertible in `k`, `SuperVecCat k` is a pre-Tannakian category over `k`. -/
noncomputable instance instIsPreTannakian [Invertible (2 : k)] :
    IsPreTannakian k (SuperVecCat k) where
  bijective_algebraMap_end_unit := bijective_algebraMap_end_unit k
  isArtinian := instIsArtinianObject k
  isNoetherian := instIsNoetherianObject k

end PreTannakian

/-! ### 3. The Odd Super-Line and Sharpness Obstructions -/

section OddLine

variable (k : Type u) [Field k]

private theorem zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨n, hn⟩
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private def signRepresentation : Representation k (Multiplicative (ZMod 2)) k where
  toFun g := ((-1 : k) ^ (Multiplicative.toAdd g).val) • LinearMap.id
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    change ((-1 : k) ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val) • x =
      ((-1 : k) ^ (Multiplicative.toAdd g).val) •
        (((-1 : k) ^ (Multiplicative.toAdd h).val) • x)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd g) with ha | ha <;>
      rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd h) with hb | hb <;>
      simp [ha, hb, h11, hv1]

private noncomputable def signRep : FDRep.{u} k (Multiplicative (ZMod 2)) :=
  FDRep.of (signRepresentation k)

private def signRepEquiv : signRep k ≃ₗ[k] k :=
  LinearEquiv.refl k k

private theorem signRep_rho_parityUnit :
    (signRep k).ρ parityUnit = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  change ((-1 : k) ^ (1 : ZMod 2).val) • x = -x
  simp [hv1]

private theorem braiding_signRep_eq_id :
    (β_ (signRep k) (signRep k)).hom = 𝟙 (signRep k ⊗ signRep k) := by
  ext1
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change y ⊗ₜ[k] x = x ⊗ₜ[k] y
  let e := signRepEquiv k
  have hx : x = e x • e.symm 1 := e.injective (by simp)
  have hy : y = e y • e.symm 1 := e.injective (by simp)
  calc y ⊗ₜ[k] x = (e y • e.symm 1) ⊗ₜ[k] (e x • e.symm 1) := congrArg₂ (· ⊗ₜ[k] ·) hy hx
    _ = (e y * e x) • (e.symm 1 ⊗ₜ[k] e.symm 1) := by
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    _ = (e x * e y) • (e.symm 1 ⊗ₜ[k] e.symm 1) := by rw [mul_comm]
    _ = (e x • e.symm 1) ⊗ₜ[k] (e y • e.symm 1) := by
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    _ = x ⊗ₜ[k] y := congrArg₂ (· ⊗ₜ[k] ·) hx.symm hy.symm

/-- The odd one-dimensional super-line `k^{0|1}` in `SuperVecCat k`, whose underlying
`Multiplicative (ZMod 2)`-representation is the one-dimensional sign representation. -/
noncomputable def oddLine : SuperVecCat k :=
  ⟨signRep k⟩

/-- The parity involution `u = ofAdd 1` acts as `-𝟙` on `signRep k`. -/
private theorem uAction_signRep : uAction (signRep k) = -𝟙 (signRep k) := by
  apply Action.hom_ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (signRep k).ρ parityUnit x = -x
  rw [signRep_rho_parityUnit]
  simp

/-- The parity involution `u = ofAdd 1` acts as `-𝟙` on the right dual `(signRep k)ᘁ`. -/
private theorem uAction_rightDual_signRep :
    uAction (signRep k)ᘁ = -𝟙 (signRep k)ᘁ := by
  let V := signRep k
  have h1 : (uAction Vᘁ ▷ V) ≫ ε_ V Vᘁ = ((-𝟙 Vᘁ) ▷ V) ≫ ε_ V Vᘁ := by
    have hnat := uAction_naturality (ε_ V Vᘁ)
    rw [uAction_tensorUnit, uAction_tensorObj, Category.comp_id,
      uAction_signRep, MonoidalCategory.tensorHom_def, Category.assoc] at hnat
    have hneg : Vᘁ ◁ (-𝟙 V) = -𝟙 (Vᘁ ⊗ V) := by
      rw [whiskerLeft_neg_hom, MonoidalCategory.whiskerLeft_id]
    rw [hneg, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg] at hnat
    have hneg' : (-𝟙 Vᘁ) ▷ V = -𝟙 (Vᘁ ⊗ V) := by
      rw [neg_whiskerRight_hom, MonoidalCategory.id_whiskerRight]
    rw [hneg', Preadditive.neg_comp, Category.id_comp]
    exact neg_injective (by simpa [neg_neg] using hnat.symm)
  exact ExactPairing.rightHom_ext (X := V) h1

/-- The odd eigenspace projection on `signRep k` is the identity. -/
private theorem oddProjHom_signRep [Invertible (2 : k)] :
    oddProjHom (signRep k) = 𝟙 (signRep k) := by
  rw [oddProjHom_def, uAction_signRep, sub_neg_eq_add, ← two_smul k, smul_smul,
    invOf_mul_self, one_smul]

/-- The odd eigenspace projection on `(signRep k)ᘁ` is the identity. -/
private theorem oddProjHom_rightDual_signRep [Invertible (2 : k)] :
    oddProjHom (signRep k)ᘁ = 𝟙 (signRep k)ᘁ := by
  rw [oddProjHom_def, uAction_rightDual_signRep, sub_neg_eq_add, ← two_smul k,
    smul_smul, invOf_mul_self, one_smul]

/-- The Koszul braiding on `oddLine k ⊗ oddLine k` equals `-𝟙 (oddLine k ⊗ oddLine k)`. -/
@[simp]
theorem braiding_oddLine_eq_neg_id [Invertible (2 : k)] :
    (β_ (oddLine k) (oddLine k)).hom = -𝟙 (oddLine k ⊗ oddLine k) := by
  apply Hom.ext
  change superBraidingHom (signRep k) (signRep k) = -𝟙 (signRep k ⊗ signRep k)
  rw [superBraidingHom_def, superTwistHom_def, oddProjHom_signRep, id_tensorHom_id,
    Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, two_smul, braiding_signRep_eq_id]
  abel

/-- The Koszul braiding `oddLine k ⊗ (oddLine k)ᘁ ⟶ (oddLine k)ᘁ ⊗ oddLine k` is minus the
ordinary symmetric braiding in `FDRep`. -/
private theorem braiding_oddLine_rightDual_hom [Invertible (2 : k)] :
    (β_ (oddLine k) (oddLine k)ᘁ).hom.hom = -(β_ (signRep k) (signRep k)ᘁ).hom := by
  change superBraidingHom (signRep k) (signRep k)ᘁ = _
  rw [superBraidingHom_def, superTwistHom_def, oddProjHom_signRep,
    oddProjHom_rightDual_signRep, id_tensorHom_id, Preadditive.sub_comp,
    Linear.smul_comp, Category.id_comp, two_smul]
  abel

/-- The quantum dimension of `oddLine k` in `SuperVecCat k` is `(-1 : k) • 𝟙 (𝟙_ (SuperVecCat k))`.
-/
@[simp]
theorem quantumDim_oddLine [Invertible (2 : k)] :
    TauCeti.quantumDim (oddLine k) = (-1 : k) • 𝟙 (𝟙_ (SuperVecCat k)) := by
  apply Hom.ext
  have hq : (TauCeti.quantumDim (oddLine k)).hom = -TauCeti.quantumDim (signRep k) := by
    rw [← TauCeti.trace_id, ← TauCeti.trace_id, TauCeti.trace_eq_braiding,
      TauCeti.trace_eq_braiding, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.id_comp]
    have hbr : (β_ (oddLine k) (oddLine k)ᘁ).hom.hom = -(β_ (signRep k) (signRep k)ᘁ).hom :=
      braiding_oddLine_rightDual_hom k
    change η_ (signRep k) (signRep k)ᘁ ≫ (β_ (oddLine k) (oddLine k)ᘁ).hom.hom ≫
        ε_ (signRep k) (signRep k)ᘁ = _
    rw [hbr]
    change η_ (signRep k) (signRep k)ᘁ ≫ (-(β_ (signRep k) (signRep k)ᘁ).hom) ≫
        ε_ (signRep k) (signRep k)ᘁ = _
    simp [Preadditive.neg_comp, Preadditive.comp_neg]
  rw [hq, FDRep.quantumDim_eq_smul]
  have hdim : Module.finrank k (signRep k) = 1 := by
    rw [(signRepEquiv k).finrank_eq, Module.finrank_self]
  rw [hdim, Nat.cast_one, one_smul]
  change -𝟙 (𝟙_ (FDRep.{u} k (Multiplicative (ZMod 2)))) =
    (-1 : k) • 𝟙 (𝟙_ (FDRep.{u} k (Multiplicative (ZMod 2))))
  simp

/-- The scalar categorical dimension of the odd super-line `oddLine k` is `-1 : k`. -/
@[simp]
theorem scalarDim_oddLine [Invertible (2 : k)] :
    IsPreTannakian.scalarDim k (SuperVecCat k) (oddLine k) = -1 := by
  rw [IsPreTannakian.scalarDim_def, quantumDim_oddLine,
    IsPreTannakian.unitEndAlgEquiv_symm_of_smul_id]

/-- In characteristic zero, the scalar dimension `-1` of `oddLine k` is not the cast of any
natural number. -/
theorem scalarDim_oddLine_ne_natCast [CharZero k] (d : ℕ) :
    IsPreTannakian.scalarDim k (SuperVecCat k) (oddLine k) ≠ (d : k) := by
  rw [scalarDim_oddLine]
  intro h
  have hzero : ((d + 1 : ℕ) : k) = 0 := by
    push_cast
    rw [← h]
    ring
  exact Nat.succ_ne_zero d (Nat.cast_eq_zero.mp hzero)

/-- Every adjacent braided swap on `TauCeti.tensorPow (oddLine k) n` equals `-𝟙`. -/
private theorem adjBraidingSwapHom_oddLine [Invertible (2 : k)] :
    ∀ (n : ℕ) (i : Fin (n - 1)),
      TauCeti.adjBraidingSwapHom (oddLine k) n i = -𝟙 (TauCeti.tensorPow (oddLine k) n)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => Fin.cases
      (by
        rw [TauCeti.adjBraidingSwapHom_zero, braiding_oddLine_eq_neg_id, neg_whiskerRight_hom,
          MonoidalCategory.id_whiskerRight, Preadditive.neg_comp, Preadditive.comp_neg,
          Category.id_comp, Iso.inv_hom_id])
      (fun j ↦ by
        rw [TauCeti.adjBraidingSwapHom_succ, adjBraidingSwapHom_oddLine (m + 1) j,
          whiskerLeft_neg_hom, MonoidalCategory.whiskerLeft_id]) i

/-- Every permutation `σ ∈ S_N` acts on `(oddLine k)^{\otimes N}` by `sgn(σ) • 𝟙`. -/
@[simp]
theorem tensorPowPerm_oddLine [Invertible (2 : k)] (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    TauCeti.tensorPowPerm (oddLine k) N σ =
      (Equiv.Perm.sign σ : ℤ) • 𝟙 (TauCeti.tensorPow (oddLine k) N) := by
  refine (TauCeti.permCoxeterSystem N).simple_induction (p := fun τ ↦
    TauCeti.tensorPowPerm (oddLine k) N τ =
      (Equiv.Perm.sign τ : ℤ) • 𝟙 (TauCeti.tensorPow (oddLine k) N)) σ
    (fun i ↦ ?_) (by simp) (fun τ₁ τ₂ h₁ h₂ ↦ ?_)
  · cases N with
    | zero => exact i.elim0
    | succ m =>
      rw [TauCeti.permCoxeterSystem_simple, TauCeti.tensorPowPerm_transposition,
        adjBraidingSwapHom_oddLine, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ,
        Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
      simp
  · rw [TauCeti.tensorPowPerm_mul, h₁, h₂, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, smul_smul, map_mul, Units.val_mul, mul_comm]

/-- In characteristic zero, the normalized antisymmetrizer on `(oddLine k)^{\otimes N}` is the
identity morphism for every `N : ℕ`. -/
@[simp]
theorem antisymmetrizerLinear_oddLine [CharZero k] (N : ℕ) :
    antisymmetrizerLinear k (oddLine k) N = 𝟙 (TauCeti.tensorPow (oddLine k) N) := by
  rw [antisymmetrizerLinear_def]
  have hsum : ∑ σ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm (oddLine k) N σ =
      (Fintype.card (Equiv.Perm (Fin N)) : ℕ) • 𝟙 (TauCeti.tensorPow (oddLine k) N) := by
    calc
      ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℤ) • TauCeti.tensorPowPerm (oddLine k) N σ
        = ∑ _σ : Equiv.Perm (Fin N), 𝟙 (TauCeti.tensorPow (oddLine k) N) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [tensorPowPerm_oddLine, smul_smul, ← Units.val_mul, Int.units_mul_self,
              Units.val_one, one_zsmul]
      _ = (Fintype.card (Equiv.Perm (Fin N)) : ℕ) • 𝟙 (TauCeti.tensorPow (oddLine k) N) := by
            rw [Finset.sum_const, Finset.card_univ]
  rw [hsum, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero), one_smul]

/-- The underlying vector space of `(oddLine k)^{\otimes N}` has dimension `1`. -/
private theorem finrank_tensorPow_oddLine :
    ∀ N : ℕ, Module.finrank k (TauCeti.tensorPow (oddLine k) N).rep = 1
  | 0 => by
      change Module.finrank k k = 1
      exact Module.finrank_self k
  | n + 1 => by
      change Module.finrank k
        (signRep k ⊗[k] (TauCeti.tensorPow (oddLine k) n).rep) = 1
      rw [Module.finrank_tensorProduct, (signRepEquiv k).finrank_eq,
        Module.finrank_self, finrank_tensorPow_oddLine n, mul_one]

/-- Every tensor power `(oddLine k)^{\otimes N}` is a nonzero object in `SuperVecCat k`. -/
theorem not_isZero_tensorPow_oddLine (N : ℕ) : ¬ IsZero (TauCeti.tensorPow (oddLine k) N) := by
  intro hz
  have hid : (𝟙 (TauCeti.tensorPow (oddLine k) N) : _ ⟶ _) = 0 := hz.eq_of_src _ _
  have hrep : (𝟙 (TauCeti.tensorPow (oddLine k) N).rep : _ ⟶ _) = 0 :=
    congrArg Hom.hom hid
  have hsub : Subsingleton (TauCeti.tensorPow (oddLine k) N).rep :=
    ⟨fun x y ↦ by
      have hx : x = 0 := congrArg (fun f : (TauCeti.tensorPow (oddLine k) N).rep ⟶ _ ↦
        f.hom.hom.hom x) hrep
      have hy : y = 0 := congrArg (fun f : (TauCeti.tensorPow (oddLine k) N).rep ⟶ _ ↦
        f.hom.hom.hom y) hrep
      exact hx.trans hy.symm⟩
  have h0 : Module.finrank k (TauCeti.tensorPow (oddLine k) N).rep = 0 :=
    Module.finrank_zero_of_subsingleton
  have h1 := finrank_tensorPow_oddLine k N
  omega

/-- In characteristic zero, no categorical exterior power of `oddLine k` vanishes. -/
theorem not_isZero_exteriorPowerObj_oddLine [CharZero k] (N : ℕ) :
    ¬ IsZero (exteriorPowerObj k (oddLine k) N) := by
  rw [isZero_exteriorPowerObj_iff, antisymmetrizerLinear_oddLine]
  intro hid
  exact not_isZero_tensorPow_oddLine k N ((Limits.IsZero.iff_id_eq_zero _).mpr hid)

/-- Sharpness of Deligne's exterior-power Tannakian reconstruction theorem: over any field `k` of
characteristic zero, there do not exist a commutative Hopf `k`-algebra `H`, a finite-dimensional
right `H`-comodule `M`, and a `k`-linear braided strong monoidal functor
`Φ : TauCeti.FGComoduleCat k H ⥤ SuperVecCat k` with `Φ.obj M ≅ oddLine k`. -/
theorem not_exists_comodule_realization_oddLine [CharZero k] :
    ¬ ∃ (H : Type v) (_ : CommRing H) (_ : HopfAlgebra k H)
      (M : TauCeti.FGComoduleCat.{u, v, u} k H)
      (Φ : TauCeti.FGComoduleCat.{u, v, u} k H ⥤ SuperVecCat k)
      (_ : Φ.Linear k) (_ : Φ.Braided),
      Nonempty (Φ.obj M ≅ oddLine k) := by
  rintro ⟨H, _, _, M, Φ, _, _, ⟨e⟩⟩
  have hdim : IsPreTannakian.scalarDim k (SuperVecCat k) (oddLine k) =
      (Module.finrank k M : k) := by
    calc
      IsPreTannakian.scalarDim k (SuperVecCat k) (oddLine k)
        = IsPreTannakian.scalarDim k (SuperVecCat k) (Φ.obj M) :=
            IsPreTannakian.scalarDim_eq_of_iso k (SuperVecCat k) e.symm
      _ = IsPreTannakian.scalarDim k (TauCeti.FGComoduleCat.{u, v, u} k H) M :=
            IsPreTannakian.map_scalarDim k (TauCeti.FGComoduleCat.{u, v, u} k H) Φ M
      _ = (Module.finrank k M : k) := TauCeti.FGComoduleCat.scalarDim_eq_finrank M
  exact scalarDim_oddLine_ne_natCast k (Module.finrank k M) hdim

end OddLine

end SuperVecCat

end CategoryTheory
