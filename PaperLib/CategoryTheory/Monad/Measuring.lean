/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.Coalgebra.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Measurings of Endofunctor Algebras by Endofunctor Coalgebras

This module develops the elementary categorical theory of measurings of endofunctor algebras by
endofunctor coalgebras for a lax monoidal endofunctor `F : C ⥤ C` on a monoidal category `C`,
extending `Mathlib.CategoryTheory.Endofunctor.Algebra` and
`PaperLib.CategoryTheory.Monad.Coalgebra.Basic`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and are universe-polymorphic in
`C : Type u` with `Category.{v} C`.

## Main definitions

* `CategoryTheory.Endofunctor.laxClosed`: the canonical lax closed comparison morphism
  `F.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (F.obj Y)`.
* `CategoryTheory.Endofunctor.convAlgebra`, `CategoryTheory.Endofunctor.convAlgebraMap`,
  `CategoryTheory.Endofunctor.convAlgebraFunctor`, `CategoryTheory.Endofunctor.dualAlgebraOf`,
  `CategoryTheory.Endofunctor.dualAlgebra`: the convolution `F`-algebra `[D, B]`, its
  bifunctoriality, and dual `F`-algebras.
* `CategoryTheory.Endofunctor.coalgUnit`, `CategoryTheory.Endofunctor.coalgTensor`,
  `CategoryTheory.Endofunctor.coalgTensorHom`: the unit and tensor product of `F`-coalgebras.
* `CategoryTheory.Endofunctor.Measuring`, `CategoryTheory.Endofunctor.measuringFunctor`,
  `CategoryTheory.Endofunctor.measuringEquivConvHom`: measurings `D ⊗ A ⟶ B`, identity and
  composition, trifunctoriality, and the convolution adjunction bijection.
* `CategoryTheory.Endofunctor.PartialHom`,
  `CategoryTheory.Endofunctor.measuringEquivPartialHom`: partial algebra homomorphisms
  `D ⟶ [A, B]` and their equivalence with measurings for lax braided endofunctors on symmetric
  monoidal closed categories.
* `CategoryTheory.Endofunctor.MeasuringCat`, `CategoryTheory.Endofunctor.IsUniversalMeasuring`,
  `CategoryTheory.Endofunctor.HasUniversalMeasuring`,
  `CategoryTheory.Endofunctor.MeasuringTensorCat`, `CategoryTheory.Endofunctor.IsMeasuringTensor`,
  `CategoryTheory.Endofunctor.HasMeasuringTensor`: universal measurings and measuring tensors.
* `CategoryTheory.Endofunctor.IsPreinitialOf`, `CategoryTheory.Endofunctor.IsPreinitial`,
  `CategoryTheory.Endofunctor.IsSubterminalOf`, `CategoryTheory.Endofunctor.IsSubterminal`,
  `CategoryTheory.Endofunctor.IsCInitial`, `CategoryTheory.Endofunctor.IsTerminalCInitial`,
  `CategoryTheory.Endofunctor.Index`, `CategoryTheory.Endofunctor.IndexedPointedCoalgebra`,
  `CategoryTheory.Endofunctor.IsGeneratedByPoint`, `CategoryTheory.Endofunctor.IsWellEquipped`:
  preinitiality, subterminality, `C`-initiality, indices, indexed pointed coalgebras, and
  well-equipped endofunctors, followed by concrete witnesses on `Type u` for `F = 𝟭 (Type u)`.

## Main results

* `CategoryTheory.Endofunctor.laxClosed_natural_right`,
  `CategoryTheory.Endofunctor.laxClosed_natural_left`: naturality of `laxClosed` in both
  arguments.
* `CategoryTheory.Endofunctor.measuringEquivConvHom_whiskerCoalg`,
  `CategoryTheory.Endofunctor.measuringEquivConvHom_precompAlg`,
  `CategoryTheory.Endofunctor.measuringEquivConvHom_postcompAlg`: naturality of the
  convolution adjunction bijection `Measuring F D A B ≃ (A ⟶ convAlgebra F D B)`.
* `CategoryTheory.Endofunctor.IsUniversalMeasuring.homEquiv`,
  `CategoryTheory.Endofunctor.IsMeasuringTensor.homEquiv`: representability equivalences for
  universal measurings and measuring tensors.
* `CategoryTheory.Endofunctor.IsCInitial.unique_hom_convAlgebra`,
  `CategoryTheory.Endofunctor.isCInitial_iff_unique_hom_convAlgebra`: characterization of
  `D`-initiality via unique homomorphisms into convolution algebras.
* `CategoryTheory.Endofunctor.natAddIdMeasuring`,
  `CategoryTheory.Endofunctor.isCInitial_emptyIdAlgebra`,
  `CategoryTheory.Endofunctor.isTerminalCInitial_emptyIdAlgebra`: concrete non-vacuity
  witnesses on `Type u` for `F = 𝟭 (Type u)`.

## References

* M. Hyland, I. López Franco, and C. Vasilakopoulou, *Hopf measuring comonoids and enrichment*,
  Proceedings of the London Mathematical Society **115** (2017), 1118–1148,
  `doi:10.1112/plms.12064`.
* M. Batchelor, *Difference operators, measuring coalgebras, and quantum group-like objects*,
  Advances in Mathematics **105** (1994), 190–218, `doi:10.1006/aima.1994.1044`.
* T. Brzeziński and R. Wisbauer, *Corings and Comodules*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546495`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Cambridge University Press, 1994.

## Tags

measuring, endofunctor algebra, endofunctor coalgebra, convolution algebra, universal measuring,
measuring tensor
-/

public section

universe u v

namespace CategoryTheory.Endofunctor

open CategoryTheory MonoidalCategory Limits

section LaxClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The canonical lax closed comparison morphism
`F.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (F.obj Y)` of a lax monoidal endofunctor `F`. -/
@[expose]
noncomputable def laxClosed (F : C ⥤ C) [F.LaxMonoidal] (X Y : C) :
    F.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (F.obj Y) :=
  MonoidalClosed.curry (Functor.LaxMonoidal.μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y))

/-- Definitional unfolding of `laxClosed`. -/
theorem laxClosed_def (F : C ⥤ C) [F.LaxMonoidal] (X Y : C) :
    laxClosed F X Y =
      MonoidalClosed.curry
        (Functor.LaxMonoidal.μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y)) := rfl

/-- Uncurrying `laxClosed F X Y` recovers `μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y)`. -/
@[simp]
theorem uncurry_laxClosed (F : C ⥤ C) [F.LaxMonoidal] (X Y : C) :
    MonoidalClosed.uncurry (laxClosed F X Y) =
      Functor.LaxMonoidal.μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y) :=
  MonoidalClosed.uncurry_curry _

/-- Covariant naturality of `laxClosed F` in the second variable. -/
@[reassoc (attr := simp)]
theorem laxClosed_natural_right (F : C ⥤ C) [F.LaxMonoidal] (X : C) {Y Z : C} (g : Y ⟶ Z) :
    F.map ((ihom X).map g) ≫ laxClosed F X Z =
      laxClosed F X Y ≫ (ihom (F.obj X)).map (F.map g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    uncurry_laxClosed, uncurry_laxClosed, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← F.map_comp, ihom.ev_naturality, F.map_comp, Category.assoc]

/-- Contravariant naturality of `laxClosed F` in the first variable. -/
@[reassoc (attr := simp)]
theorem laxClosed_natural_left (F : C ⥤ C) [F.LaxMonoidal] {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map ((MonoidalClosed.pre f).app Z) ≫ laxClosed F X Z =
      laxClosed F Y Z ≫ (MonoidalClosed.pre (F.map f)).app (F.obj Z) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app,
    uncurry_laxClosed, uncurry_laxClosed, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
    MonoidalClosed.id_tensor_pre_app_comp_ev, F.map_comp]

end LaxClosed

section ConvAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The convolution `F`-algebra on `(ihom D.V).obj B.a` formed from an `F`-coalgebra `D` and an
`F`-algebra `B`. -/
@[expose]
noncomputable def convAlgebra (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (B : Algebra F) :
    Algebra F where
  a := (ihom D.V).obj B.a
  str := laxClosed F D.V B.a ≫ (ihom (F.obj D.V)).map B.str ≫ (MonoidalClosed.pre D.str).app B.a

/-- The carrier of `convAlgebra F D B` is `(ihom D.V).obj B.a`. -/
@[simp]
theorem convAlgebra_a (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (B : Algebra F) :
    (convAlgebra F D B).a = (ihom D.V).obj B.a := rfl

/-- The structure morphism of `convAlgebra F D B`. -/
@[simp]
theorem convAlgebra_str (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (B : Algebra F) :
    (convAlgebra F D B).str =
      laxClosed F D.V B.a ≫ (ihom (F.obj D.V)).map B.str ≫
        (MonoidalClosed.pre D.str).app B.a := rfl

/-- The morphism of convolution `F`-algebras induced by `c : D₁ ⟶ D₂` and `b : B₁ ⟶ B₂`. -/
@[expose]
noncomputable def convAlgebraMap {F : C ⥤ C} [F.LaxMonoidal]
    {D₁ D₂ : Coalgebra F} (c : D₁ ⟶ D₂) {B₁ B₂ : Algebra F} (b : B₁ ⟶ B₂) :
    convAlgebra F D₂ B₁ ⟶ convAlgebra F D₁ B₂ where
  f := (MonoidalClosed.pre c.f).app B₁.a ≫ (ihom D₁.V).map b.f
  h := by
    dsimp [convAlgebra]
    rw [F.map_comp, Category.assoc, laxClosed_natural_right_assoc,
      laxClosed_natural_left_assoc, ← Category.assoc ((ihom (F.obj D₁.V)).map (F.map b.f)),
      ← Functor.map_comp, b.h, Functor.map_comp]
    slice_lhs 2 3 =>
      rw [MonoidalClosed.pre_comm_ihom_map (F.map c.f) B₁.str]
    slice_lhs 4 5 =>
      rw [← MonoidalClosed.pre_comm_ihom_map D₁.str b.f]
    simp only [Category.assoc]
    congr 2
    rw [← Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, c.h,
      MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]

/-- The underlying morphism of `convAlgebraMap c b`. -/
@[simp]
theorem convAlgebraMap_f {F : C ⥤ C} [F.LaxMonoidal]
    {D₁ D₂ : Coalgebra F} (c : D₁ ⟶ D₂) {B₁ B₂ : Algebra F} (b : B₁ ⟶ B₂) :
    (convAlgebraMap c b).f = (MonoidalClosed.pre c.f).app B₁.a ≫ (ihom D₁.V).map b.f := rfl

/-- `convAlgebraMap` sends identities to the identity algebra homomorphism. -/
@[simp]
theorem convAlgebraMap_id (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (B : Algebra F) :
    convAlgebraMap (𝟙 D) (𝟙 B) = 𝟙 (convAlgebra F D B) := by
  ext; simp [MonoidalClosed.pre_id]

/-- `convAlgebraMap` preserves composition contravariantly in `D` and covariantly in `B`. -/
@[simp]
theorem convAlgebraMap_comp {F : C ⥤ C} [F.LaxMonoidal]
    {D₁ D₂ D₃ : Coalgebra F} (c₁ : D₁ ⟶ D₂) (c₂ : D₂ ⟶ D₃)
    {B₁ B₂ B₃ : Algebra F} (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) :
    convAlgebraMap c₂ b₁ ≫ convAlgebraMap c₁ b₂ = convAlgebraMap (c₁ ≫ c₂) (b₁ ≫ b₂) := by
  ext
  change ((MonoidalClosed.pre c₂.f).app B₁.a ≫ (ihom D₂.V).map b₁.f) ≫
      ((MonoidalClosed.pre c₁.f).app B₂.a ≫ (ihom D₁.V).map b₂.f) =
    (MonoidalClosed.pre (c₁.f ≫ c₂.f)).app B₁.a ≫ (ihom D₁.V).map (b₁.f ≫ b₂.f)
  simp only [MonoidalClosed.pre_map, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  slice_lhs 2 3 => rw [← MonoidalClosed.pre_comm_ihom_map]
  simp only [Category.assoc]

/-- The convolution `F`-algebra as a bifunctor `(Coalgebra F)ᵒᵖ ⥤ Algebra F ⥤ Algebra F`. -/
@[expose]
noncomputable def convAlgebraFunctor (F : C ⥤ C) [F.LaxMonoidal] :
    (Coalgebra F)ᵒᵖ ⥤ Algebra F ⥤ Algebra F where
  obj D :=
    { obj := fun B ↦ convAlgebra F D.unop B
      map := fun b ↦ convAlgebraMap (𝟙 D.unop) b
      map_id := fun B ↦ convAlgebraMap_id F D.unop B
      map_comp := fun _ _ ↦ by rw [convAlgebraMap_comp, Category.id_comp] }
  map c :=
    { app := fun B ↦ convAlgebraMap c.unop (𝟙 B)
      naturality := fun _ _ _ ↦ by
        dsimp
        rw [convAlgebraMap_comp, convAlgebraMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id D := by ext B : 2; exact convAlgebraMap_id F D.unop B
  map_comp _ _ := by ext B : 2; dsimp; rw [convAlgebraMap_comp, Category.id_comp]

/-- Action of `convAlgebraFunctor` on objects. -/
@[simp]
theorem convAlgebraFunctor_obj_obj (F : C ⥤ C) [F.LaxMonoidal]
    (D : (Coalgebra F)ᵒᵖ) (B : Algebra F) :
    ((convAlgebraFunctor F).obj D).obj B = convAlgebra F D.unop B := rfl

/-- Action of `convAlgebraFunctor` on algebra morphisms. -/
@[simp]
theorem convAlgebraFunctor_obj_map (F : C ⥤ C) [F.LaxMonoidal]
    (D : (Coalgebra F)ᵒᵖ) {B₁ B₂ : Algebra F} (b : B₁ ⟶ B₂) :
    ((convAlgebraFunctor F).obj D).map b = convAlgebraMap (𝟙 D.unop) b := rfl

/-- Action of `convAlgebraFunctor` on coalgebra morphisms. -/
@[simp]
theorem convAlgebraFunctor_map_app (F : C ⥤ C) [F.LaxMonoidal]
    {D₁ D₂ : (Coalgebra F)ᵒᵖ} (c : D₁ ⟶ D₂) (B : Algebra F) :
    ((convAlgebraFunctor F).map c).app B = convAlgebraMap c.unop (𝟙 B) := rfl

/-- The dual `F`-algebra of an `F`-coalgebra `D` with respect to an `F`-algebra `N`, defined as
the convolution algebra `convAlgebra F D N`. -/
@[expose]
noncomputable def dualAlgebraOf (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (N : Algebra F) :
    Algebra F :=
  convAlgebra F D N

/-- Definitional unfolding of `dualAlgebraOf` as a convolution algebra. -/
@[simp]
theorem dualAlgebraOf_def (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (N : Algebra F) :
    dualAlgebraOf F D N = convAlgebra F D N := rfl

/-- The dual `F`-algebra of an `F`-coalgebra `D` with respect to an initial `F`-algebra, defined
as `convAlgebra F D (⊥_ Algebra F)`. -/
@[expose]
noncomputable def dualAlgebra (F : C ⥤ C) [F.LaxMonoidal] [Limits.HasInitial (Algebra F)]
    (D : Coalgebra F) : Algebra F :=
  convAlgebra F D (⊥_ Algebra F)

/-- Definitional unfolding of `dualAlgebra` as a convolution algebra into the initial
`F`-algebra. -/
@[simp]
theorem dualAlgebra_def (F : C ⥤ C) [F.LaxMonoidal] [Limits.HasInitial (Algebra F)]
    (D : Coalgebra F) :
    dualAlgebra F D = convAlgebra F D (⊥_ Algebra F) := rfl

end ConvAlgebra

section CoalgMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit `F`-coalgebra on the tensor unit `𝟙_ C` with structure map `ε F`. -/
@[expose]
def coalgUnit (F : C ⥤ C) [F.LaxMonoidal] : Coalgebra F where
  V := 𝟙_ C
  str := Functor.LaxMonoidal.ε F

/-- The underlying object of `coalgUnit F` is `𝟙_ C`. -/
@[simp]
theorem coalgUnit_V (F : C ⥤ C) [F.LaxMonoidal] : (coalgUnit F).V = 𝟙_ C := rfl

/-- The structure morphism of `coalgUnit F` is `Functor.LaxMonoidal.ε F`. -/
@[simp]
theorem coalgUnit_str (F : C ⥤ C) [F.LaxMonoidal] :
    (coalgUnit F).str = Functor.LaxMonoidal.ε F := rfl

/-- The tensor product of two `F`-coalgebras for a lax monoidal endofunctor `F`. -/
@[expose]
def coalgTensor (F : C ⥤ C) [F.LaxMonoidal] (D₁ D₂ : Coalgebra F) : Coalgebra F where
  V := D₁.V ⊗ D₂.V
  str := (D₁.str ⊗ₘ D₂.str) ≫ Functor.LaxMonoidal.μ F D₁.V D₂.V

/-- The underlying object of `coalgTensor F D₁ D₂` is `D₁.V ⊗ D₂.V`. -/
@[simp]
theorem coalgTensor_V (F : C ⥤ C) [F.LaxMonoidal] (D₁ D₂ : Coalgebra F) :
    (coalgTensor F D₁ D₂).V = D₁.V ⊗ D₂.V := rfl

/-- The structure morphism of `coalgTensor F D₁ D₂`. -/
@[simp]
theorem coalgTensor_str (F : C ⥤ C) [F.LaxMonoidal] (D₁ D₂ : Coalgebra F) :
    (coalgTensor F D₁ D₂).str = (D₁.str ⊗ₘ D₂.str) ≫ Functor.LaxMonoidal.μ F D₁.V D₂.V := rfl

/-- The tensor product of two `F`-coalgebra homomorphisms. -/
@[expose]
def coalgTensorHom {F : C ⥤ C} [F.LaxMonoidal]
    {D₁ D₁' D₂ D₂' : Coalgebra F} (f : D₁ ⟶ D₁') (g : D₂ ⟶ D₂') :
    coalgTensor F D₁ D₂ ⟶ coalgTensor F D₁' D₂' where
  f := f.f ⊗ₘ g.f
  h := by
    dsimp [coalgTensor]
    rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural, ← Category.assoc,
      tensorHom_comp_tensorHom, f.h, g.h, ← tensorHom_comp_tensorHom, Category.assoc]

/-- The underlying morphism of `coalgTensorHom f g` is `f.f ⊗ₘ g.f`. -/
@[simp]
theorem coalgTensorHom_f {F : C ⥤ C} [F.LaxMonoidal]
    {D₁ D₁' D₂ D₂' : Coalgebra F} (f : D₁ ⟶ D₁') (g : D₂ ⟶ D₂') :
    (coalgTensorHom f g).f = f.f ⊗ₘ g.f := rfl

/-- `coalgTensorHom` preserves identities. -/
@[simp]
theorem coalgTensorHom_id (F : C ⥤ C) [F.LaxMonoidal] (D₁ D₂ : Coalgebra F) :
    coalgTensorHom (𝟙 D₁) (𝟙 D₂) = 𝟙 (coalgTensor F D₁ D₂) := by
  ext; simp

/-- `coalgTensorHom` preserves composition. -/
@[simp]
theorem coalgTensorHom_comp {F : C ⥤ C} [F.LaxMonoidal]
    {D₁ D₁' D₁'' D₂ D₂' D₂'' : Coalgebra F}
    (f₁ : D₁ ⟶ D₁') (f₂ : D₁' ⟶ D₁'') (g₁ : D₂ ⟶ D₂') (g₂ : D₂' ⟶ D₂'') :
    coalgTensorHom f₁ g₁ ≫ coalgTensorHom f₂ g₂ = coalgTensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  ext; simp [tensorHom_comp_tensorHom]

end CoalgMonoidal

section Measuring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A measuring of `F`-algebras from `A` to `B` by an `F`-coalgebra `D` consists of a morphism
`toHom : D.V ⊗ A.a ⟶ B.a` compatible with the coalgebra and algebra structures via `μ F`. -/
@[ext]
structure Measuring (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (A B : Algebra F) where
  /-- The underlying morphism `D.V ⊗ A.a ⟶ B.a`. -/
  toHom : D.V ⊗ A.a ⟶ B.a
  /-- Compatibility with `D.str`, `A.str`, `B.str`, and `μ F`. -/
  comm :
    (D.str ▷ F.obj A.a) ≫ Functor.LaxMonoidal.μ F D.V A.a ≫ F.map toHom ≫ B.str =
      (D.V ◁ A.str) ≫ toHom := by
    cat_disch

attribute [reassoc] Measuring.comm

section MeasuringOps

variable {F : C ⥤ C} [F.LaxMonoidal]

/-- Reindex a measuring along a coalgebra homomorphism `c : D' ⟶ D`. -/
@[expose]
def Measuring.whiskerCoalg {D' D : Coalgebra F} (c : D' ⟶ D) {A B : Algebra F}
    (φ : Measuring F D A B) : Measuring F D' A B where
  toHom := (c.f ▷ A.a) ≫ φ.toHom
  comm := by
    rw [F.map_comp, Category.assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← comp_whiskerRight_assoc, c.h, comp_whiskerRight_assoc, φ.comm, whisker_exchange_assoc]

/-- The underlying morphism of `φ.whiskerCoalg c`. -/
@[simp]
theorem Measuring.whiskerCoalg_toHom {D' D : Coalgebra F} (c : D' ⟶ D) {A B : Algebra F}
    (φ : Measuring F D A B) : (φ.whiskerCoalg c).toHom = (c.f ▷ A.a) ≫ φ.toHom := rfl

/-- Whiskering a measuring by the identity coalgebra morphism is the identity. -/
@[simp]
theorem Measuring.whiskerCoalg_id {D : Coalgebra F} {A B : Algebra F} (φ : Measuring F D A B) :
    φ.whiskerCoalg (𝟙 D) = φ := by
  ext; simp

/-- Whiskering a measuring is contravariantly functorial in the coalgebra. -/
@[simp]
theorem Measuring.whiskerCoalg_comp {D₁ D₂ D₃ : Coalgebra F} (c₁ : D₁ ⟶ D₂) (c₂ : D₂ ⟶ D₃)
    {A B : Algebra F} (φ : Measuring F D₃ A B) :
    (φ.whiskerCoalg c₂).whiskerCoalg c₁ = φ.whiskerCoalg (c₁ ≫ c₂) := by
  ext; simp

/-- Precompose a measuring with an algebra homomorphism `a : A' ⟶ A`. -/
@[expose]
def Measuring.precompAlg {D : Coalgebra F} {A' A B : Algebra F} (a : A' ⟶ A)
    (φ : Measuring F D A B) : Measuring F D A' B where
  toHom := (D.V ◁ a.f) ≫ φ.toHom
  comm := by
    rw [F.map_comp, Category.assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
      ← whisker_exchange_assoc, φ.comm, ← whiskerLeft_comp_assoc, a.h, whiskerLeft_comp_assoc]

/-- The underlying morphism of `φ.precompAlg a`. -/
@[simp]
theorem Measuring.precompAlg_toHom {D : Coalgebra F} {A' A B : Algebra F} (a : A' ⟶ A)
    (φ : Measuring F D A B) : (φ.precompAlg a).toHom = (D.V ◁ a.f) ≫ φ.toHom := rfl

/-- Precomposing a measuring with the identity algebra morphism is the identity. -/
@[simp]
theorem Measuring.precompAlg_id {D : Coalgebra F} {A B : Algebra F} (φ : Measuring F D A B) :
    φ.precompAlg (𝟙 A) = φ := by
  ext; simp

/-- Precomposing a measuring is contravariantly functorial in the source algebra. -/
@[simp]
theorem Measuring.precompAlg_comp {D : Coalgebra F} {A₁ A₂ A₃ B : Algebra F}
    (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (φ : Measuring F D A₃ B) :
    (φ.precompAlg a₂).precompAlg a₁ = φ.precompAlg (a₁ ≫ a₂) := by
  ext; simp

/-- Postcompose a measuring with an algebra homomorphism `b : B ⟶ B'`. -/
@[expose]
def Measuring.postcompAlg {D : Coalgebra F} {A B B' : Algebra F} (b : B ⟶ B')
    (φ : Measuring F D A B) : Measuring F D A B' where
  toHom := φ.toHom ≫ b.f
  comm := by
    rw [F.map_comp, Category.assoc, b.h, φ.comm_assoc]

/-- The underlying morphism of `φ.postcompAlg b`. -/
@[simp]
theorem Measuring.postcompAlg_toHom {D : Coalgebra F} {A B B' : Algebra F} (b : B ⟶ B')
    (φ : Measuring F D A B) : (φ.postcompAlg b).toHom = φ.toHom ≫ b.f := rfl

/-- Postcomposing a measuring with the identity algebra morphism is the identity. -/
@[simp]
theorem Measuring.postcompAlg_id {D : Coalgebra F} {A B : Algebra F} (φ : Measuring F D A B) :
    φ.postcompAlg (𝟙 B) = φ := by
  ext; simp

/-- Postcomposing a measuring is covariantly functorial in the target algebra. -/
@[simp]
theorem Measuring.postcompAlg_comp {D : Coalgebra F} {A B₁ B₂ B₃ : Algebra F}
    (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) (φ : Measuring F D A B₁) :
    (φ.postcompAlg b₁).postcompAlg b₂ = φ.postcompAlg (b₁ ≫ b₂) := by
  ext; simp

/-- The identity measuring of an `F`-algebra `A` by the unit coalgebra `coalgUnit F`. -/
@[expose]
def Measuring.id (A : Algebra F) : Measuring F (coalgUnit F) A A where
  toHom := (λ_ A.a).hom
  comm := by
    dsimp [coalgUnit]
    rw [← Category.assoc (Functor.LaxMonoidal.μ F (𝟙_ C) A.a),
      ← Category.assoc (Functor.LaxMonoidal.ε F ▷ F.obj A.a),
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]

/-- The underlying morphism of `Measuring.id A` is `(λ_ A.a).hom`. -/
@[simp]
theorem Measuring.id_toHom (A : Algebra F) : (Measuring.id A).toHom = (λ_ A.a).hom := rfl

/-- Composition of measurings `ψ : Measuring F D₂ A₂ A₃` and `φ : Measuring F D₁ A₁ A₂` into a
measuring by `coalgTensor F D₂ D₁`. -/
@[expose]
def Measuring.comp {D₁ D₂ : Coalgebra F} {A₁ A₂ A₃ : Algebra F}
    (ψ : Measuring F D₂ A₂ A₃) (φ : Measuring F D₁ A₁ A₂) :
    Measuring F (coalgTensor F D₂ D₁) A₁ A₃ where
  toHom := (α_ D₂.V D₁.V A₁.a).hom ≫ (D₂.V ◁ φ.toHom) ≫ ψ.toHom
  comm := by
    dsimp [coalgTensor]
    rw [comp_whiskerRight_assoc, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
      Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]
    have h₁ :
        (D₂.str ⊗ₘ D₁.str) ▷ F.obj A₁.a ≫ (α_ (F.obj D₂.V) (F.obj D₁.V) (F.obj A₁.a)).hom =
          (α_ D₂.V D₁.V (F.obj A₁.a)).hom ≫
            (D₂.V ◁ (D₁.str ▷ F.obj A₁.a)) ≫
            (D₂.str ▷ (F.obj D₁.V ⊗ F.obj A₁.a)) := by
      rw [tensorHom_def', comp_whiskerRight_assoc, associator_naturality_left,
        associator_naturality_middle_assoc]
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
    slice_lhs 3 5 =>
      rw [← whisker_exchange_assoc, ← whisker_exchange]
    simp only [Category.assoc]
    rw [ψ.comm, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    have h₂ :
        (D₁.str ▷ F.obj A₁.a) ≫ Functor.LaxMonoidal.μ F D₁.V A₁.a ≫ F.map φ.toHom ≫ A₂.str =
          (D₁.V ◁ A₁.str) ≫ φ.toHom := φ.comm
    rw [Category.assoc, Category.assoc, h₂, whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]

/-- The underlying morphism of `Measuring.comp ψ φ`. -/
@[simp]
theorem Measuring.comp_toHom {D₁ D₂ : Coalgebra F} {A₁ A₂ A₃ : Algebra F}
    (ψ : Measuring F D₂ A₂ A₃) (φ : Measuring F D₁ A₁ A₂) :
    (Measuring.comp ψ φ).toHom = (α_ D₂.V D₁.V A₁.a).hom ≫ (D₂.V ◁ φ.toHom) ≫ ψ.toHom := rfl

end MeasuringOps

/-- Measurings organized as a trifunctor `(Coalgebra F)ᵒᵖ ⥤ (Algebra F)ᵒᵖ ⥤ Algebra F ⥤ Type v`. -/
@[expose]
def measuringFunctor (F : C ⥤ C) [F.LaxMonoidal] :
    (Coalgebra F)ᵒᵖ ⥤ (Algebra F)ᵒᵖ ⥤ Algebra F ⥤ Type v where
  obj D :=
    { obj := fun A ↦
        { obj := fun B ↦ Measuring F D.unop A.unop B
          map := fun b ↦ TypeCat.ofHom fun φ ↦ φ.postcompAlg b
          map_id := fun _ ↦ by ext φ; simp
          map_comp := fun _ _ ↦ by ext φ; simp }
      map := fun a ↦
        { app := fun _ ↦ TypeCat.ofHom fun φ ↦ φ.precompAlg a.unop
          naturality := fun _ _ _ ↦ by ext φ; simp }
      map_id := fun _ ↦ by ext _ φ; simp
      map_comp := fun _ _ ↦ by ext _ φ; simp }
  map c :=
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun φ ↦ φ.whiskerCoalg c.unop
          naturality := fun _ _ _ ↦ by ext φ; simp }
      naturality := fun _ _ _ ↦ by
        ext _ φ
        simp [whisker_exchange_assoc] }
  map_id _ := by ext _ _ φ; simp
  map_comp _ _ := by ext _ _ φ; simp

/-- Action of `measuringFunctor` on objects. -/
@[simp]
theorem measuringFunctor_obj_obj_obj (F : C ⥤ C) [F.LaxMonoidal]
    (D : (Coalgebra F)ᵒᵖ) (A : (Algebra F)ᵒᵖ) (B : Algebra F) :
    (((measuringFunctor F).obj D).obj A).obj B = Measuring F D.unop A.unop B := rfl

/-- Action of `measuringFunctor` on target algebra morphisms. -/
@[simp]
theorem measuringFunctor_obj_obj_map (F : C ⥤ C) [F.LaxMonoidal]
    (D : (Coalgebra F)ᵒᵖ) (A : (Algebra F)ᵒᵖ) {B₁ B₂ : Algebra F} (b : B₁ ⟶ B₂)
    (φ : Measuring F D.unop A.unop B₁) :
    (dsimp% (((measuringFunctor F).obj D).obj A).map b φ) = φ.postcompAlg b := rfl

/-- Action of `measuringFunctor` on source algebra morphisms. -/
@[simp]
theorem measuringFunctor_obj_map_app (F : C ⥤ C) [F.LaxMonoidal]
    (D : (Coalgebra F)ᵒᵖ) {A₁ A₂ : (Algebra F)ᵒᵖ} (a : A₁ ⟶ A₂) (B : Algebra F)
    (φ : Measuring F D.unop A₁.unop B) :
    (dsimp% (((measuringFunctor F).obj D).map a).app B φ) = φ.precompAlg a.unop := rfl

/-- Action of `measuringFunctor` on coalgebra morphisms. -/
@[simp]
theorem measuringFunctor_map_app_app (F : C ⥤ C) [F.LaxMonoidal]
    {D₁ D₂ : (Coalgebra F)ᵒᵖ} (c : D₁ ⟶ D₂) (A : (Algebra F)ᵒᵖ) (B : Algebra F)
    (φ : Measuring F D₁.unop A.unop B) :
    (dsimp% (((measuringFunctor F).map c).app A).app B φ) = φ.whiskerCoalg c.unop := rfl

section Closed

variable [MonoidalClosed C]

/-- In a monoidal closed category, measurings `Measuring F D A B` are in canonical bijection with
`F`-algebra homomorphisms `A ⟶ convAlgebra F D B`. -/
@[expose]
noncomputable def measuringEquivConvHom (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A B : Algebra F) :
    Measuring F D A B ≃ (A ⟶ convAlgebra F D B) where
  toFun φ :=
    { f := MonoidalClosed.curry φ.toHom
      h := by
        apply MonoidalClosed.uncurry_injective
        dsimp [convAlgebra]
        rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
          MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
          uncurry_laxClosed, Category.assoc, Category.assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry, φ.comm] }
  invFun g :=
    { toHom := MonoidalClosed.uncurry g.f
      comm := by
        have hg := congrArg MonoidalClosed.uncurry g.h
        dsimp [convAlgebra] at hg
        rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
          MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
          uncurry_laxClosed, Category.assoc, Category.assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_natural_left] at hg
        exact hg }
  left_inv φ := by ext; exact MonoidalClosed.uncurry_curry φ.toHom
  right_inv g := by ext; exact MonoidalClosed.curry_uncurry g.f

/-- Underlying morphism of `measuringEquivConvHom F D A B φ`. -/
@[simp]
theorem measuringEquivConvHom_apply_f (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A B : Algebra F) (φ : Measuring F D A B) :
    (measuringEquivConvHom F D A B φ).f = MonoidalClosed.curry φ.toHom := rfl

/-- Underlying morphism of `(measuringEquivConvHom F D A B).symm g`. -/
@[simp]
theorem measuringEquivConvHom_symm_apply_toHom (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A B : Algebra F) (g : A ⟶ convAlgebra F D B) :
    ((measuringEquivConvHom F D A B).symm g).toHom = MonoidalClosed.uncurry g.f := rfl

/-- Naturality of `measuringEquivConvHom` in the coalgebra `D`. -/
theorem measuringEquivConvHom_whiskerCoalg (F : C ⥤ C) [F.LaxMonoidal]
    {D' D : Coalgebra F} (c : D' ⟶ D) (A B : Algebra F) (φ : Measuring F D A B) :
    measuringEquivConvHom F D' A B (φ.whiskerCoalg c) =
      measuringEquivConvHom F D A B φ ≫ convAlgebraMap c (𝟙 B) := by
  ext; simp [MonoidalClosed.curry_pre_app]

/-- Naturality of `measuringEquivConvHom` in the source algebra `A`. -/
theorem measuringEquivConvHom_precompAlg (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) {A' A : Algebra F} (a : A' ⟶ A) (B : Algebra F) (φ : Measuring F D A B) :
    measuringEquivConvHom F D A' B (φ.precompAlg a) =
      a ≫ measuringEquivConvHom F D A B φ := by
  ext; simp [MonoidalClosed.curry_natural_left]

/-- Naturality of `measuringEquivConvHom` in the target algebra `B`. -/
theorem measuringEquivConvHom_postcompAlg (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A : Algebra F) {B B' : Algebra F} (b : B ⟶ B') (φ : Measuring F D A B) :
    measuringEquivConvHom F D A B' (φ.postcompAlg b) =
      measuringEquivConvHom F D A B φ ≫ convAlgebraMap (𝟙 D) b := by
  ext; simp [MonoidalClosed.curry_natural_right, MonoidalClosed.pre_id]

end Closed

end Measuring

section PartialHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- A partial `F`-algebra homomorphism from `A` to `B` parametrized by an `F`-coalgebra `D` is a
morphism `toHom : D.V ⟶ (ihom A.a).obj B.a` compatible with `D.str`, `A.str`, `B.str`, and
`laxClosed`. -/
@[ext]
structure PartialHom (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (A B : Algebra F) where
  /-- The underlying morphism `D.V ⟶ (ihom A.a).obj B.a`. -/
  toHom : D.V ⟶ (ihom A.a).obj B.a
  /-- Compatibility of `toHom` with `D.str`, `A.str`, `B.str`, and `laxClosed`. -/
  comm :
    D.str ≫ F.map toHom ≫ laxClosed F A.a B.a ≫ (ihom (F.obj A.a)).map B.str =
      toHom ≫ (MonoidalClosed.pre A.str).app B.a := by
    cat_disch

attribute [reassoc] PartialHom.comm

/-- For a lax braided endofunctor `F` on a symmetric monoidal closed category, measurings
`Measuring F D A B` are in canonical bijection with partial algebra homomorphisms
`PartialHom F D A B`. -/
@[expose]
noncomputable def measuringEquivPartialHom [SymmetricCategory C]
    (F : C ⥤ C) [F.LaxBraided] (D : Coalgebra F) (A B : Algebra F) :
    Measuring F D A B ≃ PartialHom F D A B where
  toFun φ :=
    { toHom := MonoidalClosed.curry ((β_ A.a D.V).hom ≫ φ.toHom)
      comm := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_natural_right, uncurry_laxClosed, Category.assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, F.map_comp_assoc,
          Functor.LaxBraided.braided_assoc,
          BraidedCategory.braiding_naturality_right_assoc, φ.comm,
          ← BraidedCategory.braiding_naturality_left_assoc] }
  invFun ψ :=
    { toHom := (β_ D.V A.a).hom ≫ MonoidalClosed.uncurry ψ.toHom
      comm := by
        have hψ := congrArg MonoidalClosed.uncurry ψ.comm
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
          uncurry_laxClosed, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
          ← F.map_comp_assoc, ← MonoidalClosed.uncurry_eq] at hψ
        rw [F.map_comp_assoc, Functor.LaxBraided.braided_assoc,
          BraidedCategory.braiding_naturality_left_assoc, hψ,
          ← BraidedCategory.braiding_naturality_right_assoc] }
  left_inv φ := by ext; simp [SymmetricCategory.symmetry_assoc]
  right_inv ψ := by ext; simp [SymmetricCategory.symmetry_assoc]

/-- Underlying morphism of `measuringEquivPartialHom F D A B φ`. -/
@[simp]
theorem measuringEquivPartialHom_apply_toHom [SymmetricCategory C]
    (F : C ⥤ C) [F.LaxBraided] (D : Coalgebra F) (A B : Algebra F) (φ : Measuring F D A B) :
    (measuringEquivPartialHom F D A B φ).toHom =
      MonoidalClosed.curry ((β_ A.a D.V).hom ≫ φ.toHom) := rfl

/-- Underlying morphism of `(measuringEquivPartialHom F D A B).symm ψ`. -/
@[simp]
theorem measuringEquivPartialHom_symm_apply_toHom [SymmetricCategory C]
    (F : C ⥤ C) [F.LaxBraided] (D : Coalgebra F) (A B : Algebra F) (ψ : PartialHom F D A B) :
    ((measuringEquivPartialHom F D A B).symm ψ).toHom =
      (β_ D.V A.a).hom ≫ MonoidalClosed.uncurry ψ.toHom := rfl

end PartialHom

section UniversalMeasurings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The category of measurings from `A` to `B`: objects are pairs `(coalg, measuring)` where
`coalg` is an `F`-coalgebra and `measuring : Measuring F coalg A B`. -/
structure MeasuringCat (F : C ⥤ C) [F.LaxMonoidal] (A B : Algebra F) where
  /-- The measuring `F`-coalgebra. -/
  coalg : Coalgebra F
  /-- The measuring from `A` to `B` by `coalg`. -/
  measuring : Measuring F coalg A B

/-- Morphisms in `MeasuringCat F A B` are coalgebra homomorphisms compatible with measurings. -/
@[ext]
structure MeasuringCat.Hom {F : C ⥤ C} [F.LaxMonoidal] {A B : Algebra F}
    (X Y : MeasuringCat F A B) where
  /-- The underlying `F`-coalgebra homomorphism. -/
  f : X.coalg ⟶ Y.coalg
  /-- Compatibility with the measurings. -/
  comm : (f.f ▷ A.a) ≫ Y.measuring.toHom = X.measuring.toHom := by cat_disch

instance {F : C ⥤ C} [F.LaxMonoidal] (A B : Algebra F) : Category (MeasuringCat F A B) where
  Hom := MeasuringCat.Hom
  id X := ⟨𝟙 X.coalg, by simp⟩
  comp g h := ⟨g.f ≫ h.f, by rw [Coalgebra.comp_f, comp_whiskerRight_assoc, h.comm, g.comm]⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

section MeasuringCatAPI

variable {F : C ⥤ C} [F.LaxMonoidal] {A B : Algebra F}

/-- Extensionality for morphisms in `MeasuringCat F A B`. -/
@[ext]
theorem MeasuringCat.hom_ext {X Y : MeasuringCat F A B} {g h : X ⟶ Y} (w : g.f = h.f) : g = h :=
  MeasuringCat.Hom.ext w

/-- The underlying coalgebra homomorphism of the identity in `MeasuringCat F A B`. -/
@[simp]
theorem MeasuringCat.id_f (X : MeasuringCat F A B) : (𝟙 X : X ⟶ X).f = 𝟙 X.coalg := rfl

/-- The underlying coalgebra homomorphism of a composite in `MeasuringCat F A B`. -/
@[simp]
theorem MeasuringCat.comp_f {X Y Z : MeasuringCat F A B} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (g ≫ h).f = g.f ≫ h.f := rfl

/-- A measuring `M : MeasuringCat F A B` is universal if it is terminal in `MeasuringCat F A B`. -/
abbrev IsUniversalMeasuring (M : MeasuringCat F A B) := Limits.IsTerminal M

/-- The universal property of a universal measuring `M`: measurings from `A` to `B` by `D` are in
canonical bijection with coalgebra homomorphisms `D ⟶ M.coalg`. -/
@[expose]
noncomputable def IsUniversalMeasuring.homEquiv {M : MeasuringCat F A B}
    (hM : IsUniversalMeasuring M) (D : Coalgebra F) :
    Measuring F D A B ≃ (D ⟶ M.coalg) where
  toFun φ := (hM.from ⟨D, φ⟩).f
  invFun c := M.measuring.whiskerCoalg c
  left_inv φ := by ext; exact (hM.from ⟨D, φ⟩).comm
  right_inv c := congrArg MeasuringCat.Hom.f (hM.hom_ext (hM.from ⟨D, _⟩) ⟨c, rfl⟩)

/-- Reindexing the universal measuring along `c : D ⟶ M.coalg` is the inverse of `homEquiv`. -/
@[simp]
theorem IsUniversalMeasuring.homEquiv_symm_apply {M : MeasuringCat F A B}
    (hM : IsUniversalMeasuring M) (D : Coalgebra F) (c : D ⟶ M.coalg) :
    (hM.homEquiv D).symm c = M.measuring.whiskerCoalg c := rfl

/-- Factorization identity for `IsUniversalMeasuring.homEquiv`. -/
@[simp]
theorem IsUniversalMeasuring.homEquiv_apply_comm {M : MeasuringCat F A B}
    (hM : IsUniversalMeasuring M) (D : Coalgebra F) (φ : Measuring F D A B) :
    ((hM.homEquiv D φ).f ▷ A.a) ≫ M.measuring.toHom = φ.toHom :=
  (hM.from ⟨D, φ⟩).comm

end MeasuringCatAPI

/-- Existence of a universal measuring from `A` to `B`. -/
abbrev HasUniversalMeasuring (F : C ⥤ C) [F.LaxMonoidal] (A B : Algebra F) :=
  Limits.HasTerminal (MeasuringCat F A B)

/-- The category of measurings from `A` by `D` with varying target algebra: objects are pairs
`(alg, measuring)` where `alg` is an `F`-algebra and `measuring : Measuring F D A alg`. -/
structure MeasuringTensorCat (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (A : Algebra F) where
  /-- The target `F`-algebra. -/
  alg : Algebra F
  /-- The measuring from `A` to `alg` by `D`. -/
  measuring : Measuring F D A alg

/-- Morphisms in `MeasuringTensorCat F D A` are algebra homomorphisms compatible with measurings. -/
@[ext]
structure MeasuringTensorCat.Hom {F : C ⥤ C} [F.LaxMonoidal] {D : Coalgebra F} {A : Algebra F}
    (X Y : MeasuringTensorCat F D A) where
  /-- The underlying `F`-algebra homomorphism. -/
  f : X.alg ⟶ Y.alg
  /-- Compatibility with the measurings. -/
  comm : X.measuring.toHom ≫ f.f = Y.measuring.toHom := by cat_disch

instance {F : C ⥤ C} [F.LaxMonoidal] (D : Coalgebra F) (A : Algebra F) :
    Category (MeasuringTensorCat F D A) where
  Hom := MeasuringTensorCat.Hom
  id X := ⟨𝟙 X.alg, by simp⟩
  comp g h := ⟨g.f ≫ h.f, by rw [Algebra.comp_f, ← Category.assoc, g.comm, h.comm]⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

section MeasuringTensorCatAPI

variable {F : C ⥤ C} [F.LaxMonoidal] {D : Coalgebra F} {A : Algebra F}

/-- Extensionality for morphisms in `MeasuringTensorCat F D A`. -/
@[ext]
theorem MeasuringTensorCat.hom_ext {X Y : MeasuringTensorCat F D A} {g h : X ⟶ Y}
    (w : g.f = h.f) : g = h :=
  MeasuringTensorCat.Hom.ext w

/-- The underlying algebra homomorphism of the identity in `MeasuringTensorCat F D A`. -/
@[simp]
theorem MeasuringTensorCat.id_f (X : MeasuringTensorCat F D A) : (𝟙 X : X ⟶ X).f = 𝟙 X.alg := rfl

/-- The underlying algebra homomorphism of a composite in `MeasuringTensorCat F D A`. -/
@[simp]
theorem MeasuringTensorCat.comp_f {X Y Z : MeasuringTensorCat F D A} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (g ≫ h).f = g.f ≫ h.f := rfl

/-- An object `T : MeasuringTensorCat F D A` is a measuring tensor (Sweedler tensor product
`D ▷ A`) if it is initial in `MeasuringTensorCat F D A`. -/
abbrev IsMeasuringTensor (T : MeasuringTensorCat F D A) := Limits.IsInitial T

/-- The universal property of a measuring tensor `T`: measurings from `A` to `B` by `D` are in
canonical bijection with algebra homomorphisms `T.alg ⟶ B`. -/
@[expose]
noncomputable def IsMeasuringTensor.homEquiv {T : MeasuringTensorCat F D A}
    (hT : IsMeasuringTensor T) (B : Algebra F) :
    Measuring F D A B ≃ (T.alg ⟶ B) where
  toFun φ := (hT.to ⟨B, φ⟩).f
  invFun b := T.measuring.postcompAlg b
  left_inv φ := by ext; exact (hT.to ⟨B, φ⟩).comm
  right_inv b := congrArg MeasuringTensorCat.Hom.f (hT.hom_ext (hT.to ⟨B, _⟩) ⟨b, rfl⟩)

/-- Postcomposing the universal measuring with `b : T.alg ⟶ B` is the inverse of `homEquiv`. -/
@[simp]
theorem IsMeasuringTensor.homEquiv_symm_apply {T : MeasuringTensorCat F D A}
    (hT : IsMeasuringTensor T) (B : Algebra F) (b : T.alg ⟶ B) :
    (hT.homEquiv B).symm b = T.measuring.postcompAlg b := rfl

/-- Factorization identity for `IsMeasuringTensor.homEquiv`. -/
@[simp]
theorem IsMeasuringTensor.homEquiv_apply_comm {T : MeasuringTensorCat F D A}
    (hT : IsMeasuringTensor T) (B : Algebra F) (φ : Measuring F D A B) :
    T.measuring.toHom ≫ (hT.homEquiv B φ).f = φ.toHom :=
  (hT.to ⟨B, φ⟩).comm

end MeasuringTensorCatAPI

/-- Existence of a measuring tensor of `D` and `A`. -/
abbrev HasMeasuringTensor (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (A : Algebra F) :=
  Limits.HasInitial (MeasuringTensorCat F D A)

end UniversalMeasurings

section InitialityAndWellEquipped

variable {C : Type u} [Category.{v} C]

/-- An `F`-algebra `A` is preinitial relative to an initial `F`-algebra `I` if `hI.to A` is an
epimorphism. -/
@[expose]
def IsPreinitialOf {F : C ⥤ C} {I : Algebra F} (hI : Limits.IsInitial I) (A : Algebra F) : Prop :=
  Epi (hI.to A)

/-- Characterization of `IsPreinitialOf`. -/
@[simp]
theorem isPreinitialOf_iff {F : C ⥤ C} {I : Algebra F} (hI : Limits.IsInitial I) (A : Algebra F) :
    IsPreinitialOf hI A ↔ Epi (hI.to A) := Iff.rfl

/-- An `F`-algebra `A` is preinitial if `Limits.initial.to A` is an epimorphism. -/
@[expose]
def IsPreinitial (F : C ⥤ C) [Limits.HasInitial (Algebra F)] (A : Algebra F) : Prop :=
  Epi (Limits.initial.to A)

/-- Characterization of `IsPreinitial`. -/
@[simp]
theorem isPreinitial_iff (F : C ⥤ C) [Limits.HasInitial (Algebra F)] (A : Algebra F) :
    IsPreinitial F A ↔ Epi (Limits.initial.to A) := Iff.rfl

/-- An `F`-coalgebra `D` is subterminal relative to a terminal `F`-coalgebra `T` if `hT.from D`
is a monomorphism. -/
@[expose]
def IsSubterminalOf {F : C ⥤ C} {T : Coalgebra F} (hT : Limits.IsTerminal T)
    (D : Coalgebra F) : Prop :=
  Mono (hT.from D)

/-- Characterization of `IsSubterminalOf`. -/
@[simp]
theorem isSubterminalOf_iff {F : C ⥤ C} {T : Coalgebra F} (hT : Limits.IsTerminal T)
    (D : Coalgebra F) : IsSubterminalOf hT D ↔ Mono (hT.from D) := Iff.rfl

/-- An `F`-coalgebra `D` is subterminal if `Limits.terminal.from D` is a monomorphism. -/
@[expose]
def IsSubterminal (F : C ⥤ C) [Limits.HasTerminal (Coalgebra F)] (D : Coalgebra F) : Prop :=
  Mono (Limits.terminal.from D)

/-- Characterization of `IsSubterminal`. -/
@[simp]
theorem isSubterminal_iff (F : C ⥤ C) [Limits.HasTerminal (Coalgebra F)] (D : Coalgebra F) :
    IsSubterminal F D ↔ Mono (Limits.terminal.from D) := Iff.rfl

/-- An `F`-algebra `A` is `D`-initial if for every `F`-algebra `X` there is a unique measuring
`Measuring F D A X`. -/
@[expose]
def IsCInitial [MonoidalCategory C] (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A : Algebra F) : Prop :=
  ∀ X : Algebra F, Nonempty (Unique (Measuring F D A X))

/-- Characterization of `IsCInitial`. -/
@[simp]
theorem isCInitial_iff [MonoidalCategory C] (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A : Algebra F) :
    IsCInitial F D A ↔ ∀ X : Algebra F, Nonempty (Unique (Measuring F D A X)) := Iff.rfl

/-- In a monoidal closed category, a `D`-initial algebra `A` admits a unique `F`-algebra
homomorphism into every convolution algebra `convAlgebra F D X`. -/
theorem IsCInitial.unique_hom_convAlgebra [MonoidalCategory C] [MonoidalClosed C]
    {F : C ⥤ C} [F.LaxMonoidal] {D : Coalgebra F} {A : Algebra F}
    (h : IsCInitial F D A) (X : Algebra F) :
    Nonempty (Unique (A ⟶ convAlgebra F D X)) :=
  let ⟨_⟩ := h X
  ⟨(measuringEquivConvHom F D A X).symm.unique⟩

/-- In a monoidal closed category, `IsCInitial F D A` is equivalent to having a unique `F`-algebra
homomorphism from `A` to `convAlgebra F D X` for every `X`. -/
theorem isCInitial_iff_unique_hom_convAlgebra [MonoidalCategory C] [MonoidalClosed C]
    (F : C ⥤ C) [F.LaxMonoidal] (D : Coalgebra F) (A : Algebra F) :
    IsCInitial F D A ↔ ∀ X : Algebra F, Nonempty (Unique (A ⟶ convAlgebra F D X)) := by
  refine ⟨fun h X ↦ h.unique_hom_convAlgebra X, fun h X ↦ ?_⟩
  let ⟨_⟩ := h X
  exact ⟨(measuringEquivConvHom F D A X).unique⟩

/-- An `F`-algebra `A` is terminal `D`-initial if it is `D`-initial and admits a unique algebra
homomorphism from every `D`-initial algebra `B`. -/
@[expose]
def IsTerminalCInitial [MonoidalCategory C] (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A : Algebra F) : Prop :=
  IsCInitial F D A ∧ ∀ B : Algebra F, IsCInitial F D B → Nonempty (Unique (B ⟶ A))

/-- Characterization of `IsTerminalCInitial`. -/
@[simp]
theorem isTerminalCInitial_iff [MonoidalCategory C] (F : C ⥤ C) [F.LaxMonoidal]
    (D : Coalgebra F) (A : Algebra F) :
    IsTerminalCInitial F D A ↔
      IsCInitial F D A ∧ ∀ B : Algebra F, IsCInitial F D B → Nonempty (Unique (B ⟶ A)) := Iff.rfl

/-- An index of a terminal `F`-coalgebra `T` is a global element `⊤_ C ⟶ T.V`. -/
abbrev Index (F : C ⥤ C) [Limits.HasTerminal C] (T : Coalgebra F) := (⊤_ C ⟶ T.V)

/-- A pointed `F`-coalgebra of index `n : Index F T` is a `(⊤_ C)`-pointed `F`-coalgebra whose
distinguished global element `point : ⊤_ C ⟶ V` maps to `n` under `hT.from toCoalgebra`. -/
@[ext]
structure IndexedPointedCoalgebra (F : C ⥤ C) [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) (n : Index F T)
    extends PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra F (⊤_ C) where
  /-- Compatibility with the index `n`. -/
  index_eq : point ≫ (hT.from toCoalgebra).f = n

/-- Morphisms of indexed pointed `F`-coalgebras of index `n` are morphisms of the underlying
`(⊤_ C)`-pointed `F`-coalgebras. -/
@[ext]
structure IndexedPointedCoalgebra.Hom {F : C ⥤ C} [Limits.HasTerminal C] {T : Coalgebra F}
    {hT : Limits.IsTerminal T} {n : Index F T}
    (X Y : IndexedPointedCoalgebra F hT n) extends
    toPointedHom : PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.Hom
      X.toPointedCoalgebra Y.toPointedCoalgebra

noncomputable instance {F : C ⥤ C} [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) (n : Index F T) :
    CategoryStruct (IndexedPointedCoalgebra F hT n) where
  Hom := IndexedPointedCoalgebra.Hom
  id X := { toPointedHom :=
    PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.Hom.id X.toPointedCoalgebra }
  comp g h := { toPointedHom :=
    PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.Hom.comp g.toPointedHom h.toPointedHom }

/-- Extensionality for morphisms in `IndexedPointedCoalgebra F hT n`. -/
@[ext]
theorem IndexedPointedCoalgebra.hom_ext {F : C ⥤ C} [Limits.HasTerminal C] {T : Coalgebra F}
    {hT : Limits.IsTerminal T} {n : Index F T}
    {X Y : IndexedPointedCoalgebra F hT n} {g h : X ⟶ Y} (w : g.f = h.f) : g = h :=
  IndexedPointedCoalgebra.Hom.ext w

/-- The underlying morphism of the identity in `IndexedPointedCoalgebra F hT n`. -/
@[simp]
theorem IndexedPointedCoalgebra.id_f {F : C ⥤ C} [Limits.HasTerminal C] {T : Coalgebra F}
    {hT : Limits.IsTerminal T} {n : Index F T} (X : IndexedPointedCoalgebra F hT n) :
    (𝟙 X : X ⟶ X).f = 𝟙 X.V := rfl

/-- The underlying morphism of a composite in `IndexedPointedCoalgebra F hT n`. -/
@[simp]
theorem IndexedPointedCoalgebra.comp_f {F : C ⥤ C} [Limits.HasTerminal C] {T : Coalgebra F}
    {hT : Limits.IsTerminal T} {n : Index F T}
    {X Y Z : IndexedPointedCoalgebra F hT n} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (g ≫ h).f = g.f ≫ h.f := rfl

noncomputable instance {F : C ⥤ C} [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) (n : Index F T) :
    Category (IndexedPointedCoalgebra F hT n) where
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- An indexed pointed coalgebra `I` of index `n` is generated by its point if it is the vertex
of a cone over the identity functor on `IndexedPointedCoalgebra F hT n`. -/
@[expose]
def IsGeneratedByPoint (F : C ⥤ C) [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) (n : Index F T) (I : IndexedPointedCoalgebra F hT n) : Prop :=
  ∃ π : ∀ X : IndexedPointedCoalgebra F hT n, I ⟶ X,
    ∀ {X Y : IndexedPointedCoalgebra F hT n} (f : X ⟶ Y), π X ≫ f = π Y

/-- Characterization of `IsGeneratedByPoint`. -/
@[simp]
theorem isGeneratedByPoint_iff (F : C ⥤ C) [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) (n : Index F T) (I : IndexedPointedCoalgebra F hT n) :
    IsGeneratedByPoint F hT n I ↔
      ∃ π : ∀ X : IndexedPointedCoalgebra F hT n, I ⟶ X,
        ∀ {X Y : IndexedPointedCoalgebra F hT n} (f : X ⟶ Y), π X ≫ f = π Y := Iff.rfl

/-- An endofunctor `F` (with terminal coalgebra `T`) is well-equipped if `C` is well-pointed and
every index `n : Index F T` admits an indexed pointed coalgebra generated by its point. -/
@[expose]
def IsWellEquipped (F : C ⥤ C) [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) : Prop :=
  (∀ {X Y : C} (f g : X ⟶ Y), (∀ x : ⊤_ C ⟶ X, x ≫ f = x ≫ g) → f = g) ∧
    ∀ n : Index F T, ∃ I : IndexedPointedCoalgebra F hT n, IsGeneratedByPoint F hT n I

/-- Characterization of `IsWellEquipped`. -/
@[simp]
theorem isWellEquipped_iff (F : C ⥤ C) [Limits.HasTerminal C] {T : Coalgebra F}
    (hT : Limits.IsTerminal T) :
    IsWellEquipped F hT ↔
      (∀ {X Y : C} (f g : X ⟶ Y), (∀ x : ⊤_ C ⟶ X, x ≫ f = x ≫ g) → f = g) ∧
        ∀ n : Index F T,
          ∃ I : IndexedPointedCoalgebra F hT n, IsGeneratedByPoint F hT n I := Iff.rfl

end InitialityAndWellEquipped

section ConcreteWitness

/-- A concrete nontrivial `𝟭 (Type u)`-coalgebra on `ULift ℕ` with successor structure map. -/
@[expose]
def natSuccIdCoalgebra : Coalgebra (𝟭 (Type u)) where
  V := ULift.{u} ℕ
  str := TypeCat.ofHom fun n ↦ ULift.up (n.down + 1)

/-- A concrete nontrivial `𝟭 (Type u)`-algebra on `ULift ℕ` with `+ 2` structure map. -/
@[expose]
def natAddTwoIdAlgebra : Algebra (𝟭 (Type u)) where
  a := ULift.{u} ℕ
  str := TypeCat.ofHom fun n ↦ ULift.up (n.down + 2)

/-- A concrete nontrivial `𝟭 (Type u)`-algebra on `ULift ℕ` with `+ 1` structure map. -/
@[expose]
def natSuccIdAlgebra : Algebra (𝟭 (Type u)) where
  a := ULift.{u} ℕ
  str := TypeCat.ofHom fun n ↦ ULift.up (n.down + 1)

/-- Addition defines a nontrivial measuring from `natAddTwoIdAlgebra` to `natSuccIdAlgebra` by
`natSuccIdCoalgebra` for `F = 𝟭 (Type u)`. -/
@[expose]
def natAddIdMeasuring :
    Measuring (𝟭 (Type u)) natSuccIdCoalgebra natAddTwoIdAlgebra natSuccIdAlgebra where
  toHom := TypeCat.ofHom fun p ↦ ULift.up (p.1.down + p.2.down)
  comm := by
    ext ⟨d, a⟩
    change ULift.up ((d.down + 1) + a.down + 1) = ULift.up (d.down + (a.down + 2))
    congr 1
    omega

/-- Evaluation of `natAddIdMeasuring` on concrete inputs. -/
@[simp]
theorem natAddIdMeasuring_toHom_apply (d a : ℕ) :
    natAddIdMeasuring.toHom (ULift.up.{u} d, ULift.up.{u} a) = ULift.up.{u} (d + a) := rfl

/-- Evaluation of the convolution homomorphism associated to `natAddIdMeasuring` via
`measuringEquivConvHom`. -/
theorem natAddIdMeasuring_convHom_apply (d a : ℕ) :
    ((measuringEquivConvHom (𝟭 (Type u)) natSuccIdCoalgebra natAddTwoIdAlgebra
      natSuccIdAlgebra natAddIdMeasuring).f (ULift.up a) : ULift.{u} ℕ ⟶ ULift.{u} ℕ).hom
      (ULift.up d) = ULift.up (d + a) := rfl

/-- Evaluation of the partial homomorphism associated to `natAddIdMeasuring` via
`measuringEquivPartialHom`. -/
theorem natAddIdMeasuring_partialHom_apply (d a : ℕ) :
    ((measuringEquivPartialHom (𝟭 (Type u)) natSuccIdCoalgebra natAddTwoIdAlgebra
      natSuccIdAlgebra natAddIdMeasuring).toHom (ULift.up d) : ULift.{u} ℕ ⟶ ULift.{u} ℕ).hom
      (ULift.up a) = ULift.up (d + a) := rfl

/-- The empty `𝟭 (Type u)`-algebra on `PEmpty`. -/
@[expose]
def emptyIdAlgebra : Algebra (𝟭 (Type u)) where
  a := PEmpty.{u + 1}
  str := TypeCat.ofHom PEmpty.elim

/-- The empty `𝟭 (Type u)`-algebra is `D`-initial for every `𝟭 (Type u)`-coalgebra `D`. -/
theorem isCInitial_emptyIdAlgebra (D : Coalgebra (𝟭 (Type u))) :
    IsCInitial (𝟭 (Type u)) D emptyIdAlgebra := by
  intro X
  refine ⟨⟨⟨⟨TypeCat.ofHom fun p ↦ p.2.elim, ?_⟩⟩, fun φ ↦ ?_⟩⟩
  · ext ⟨_, a⟩; exact a.elim
  · ext ⟨_, a⟩; exact a.elim

/-- The empty `𝟭 (Type u)`-algebra is a terminal `coalgUnit`-initial algebra. -/
theorem isTerminalCInitial_emptyIdAlgebra :
    IsTerminalCInitial (𝟭 (Type u)) (coalgUnit (𝟭 (Type u))) emptyIdAlgebra := by
  refine ⟨isCInitial_emptyIdAlgebra _, fun B hB ↦ ?_⟩
  have hEmpty : IsEmpty B.a := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    let ⟨b₀⟩ := hne
    let boolAlg : Algebra (𝟭 (Type u)) := ⟨ULift.{u} Bool, 𝟙 _⟩
    let φ₁ : Measuring (𝟭 (Type u)) (coalgUnit (𝟭 (Type u))) B boolAlg :=
      ⟨TypeCat.ofHom fun _ ↦ ULift.up true, by ext ⟨_, _⟩; rfl⟩
    let φ₂ : Measuring (𝟭 (Type u)) (coalgUnit (𝟭 (Type u))) B boolAlg :=
      ⟨TypeCat.ofHom fun _ ↦ ULift.up false, by ext ⟨_, _⟩; rfl⟩
    let ⟨u⟩ := hB boolAlg
    have heq : φ₁ = φ₂ := u.uniq φ₁ ▸ (u.uniq φ₂).symm
    exact Bool.noConfusion (congrArg (fun φ ↦ (φ.toHom (PUnit.unit, b₀)).down) heq)
  refine ⟨⟨⟨⟨TypeCat.ofHom fun b ↦ (hEmpty.false b).elim, ?_⟩⟩, fun g ↦ ?_⟩⟩
  · ext b; exact (hEmpty.false b).elim
  · ext b; exact (hEmpty.false b).elim

end ConcreteWitness

end CategoryTheory.Endofunctor
