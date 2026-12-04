/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Center.Simple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
public import TauCeti.CategoryTheory.Semisimple.Biproduct
public import TauCeti.CategoryTheory.Semisimple.Finite
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.CategoryTheory.Semisimple.Split

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Right Adjunction and Maschke Semisimplicity of the Drinfeld Center

Let `C` be a fusion category over an algebraically closed field `k`, with Drinfeld center
`Center C`, monoidal forgetful functor `Center.forget C : Center C ⥤ C`, and central induction
functor `Center.induction k C : C ⥤ Center C` sending `V` to `⨁ S, S ⊗ V ⊗ Sᘁ` equipped with
its dual-basis half-braiding.

This file constructs the right adjunction `forget C ⊣ induction k C` with explicit unit, counit,
`k`-linear hom-equivalence, induced lax monoidal structure, additivity and `k`-linearity of
`induction k C`, and the Frobenius–Perron dimension formula
`FPdim (F (R V)) = FPdim C * FPdim V`.

When `C` is pivotal with nonzero global dimension `globalDim C ≠ 0`, we construct an explicit
Maschke retraction `maschkeRetraction k Z : (induction k C).obj Z.1 ⟶ Z` splitting the adjunction
unit in `Center C`. Applying `TauCeti.IsFiniteSemisimpleCategory.of_natTrans` and
`CategoryTheory.Functor.finite_simpleClasses_of_faithful_leftAdjoint` establishes that `Center C`
is finite semisimple with finitely many simple isomorphism classes, is essentially small whenever
`C` is locally small, and satisfies `FPdim Z = FPdim Z.1` for every `Z : Center C`. We also record
that any complex pivotal pseudo-unitary fusion category has nonzero global dimension.

## Main declarations

* `CategoryTheory.Center.inductionUnit`: the unit `𝟭 (Center C) ⟶ forget C ⋙ induction k C`.
* `CategoryTheory.Center.inductionCounit`: the counit `induction k C ⋙ forget C ⟶ 𝟭 C`.
* `CategoryTheory.Center.forgetInductionAdj`: the adjunction `forget C ⊣ induction k C`.
* `CategoryTheory.Center.forgetInductionHomLinearEquiv`: the `k`-linear equivalence
  `(Z ⟶ (induction k C).obj V) ≃ₗ[k] (Z.1 ⟶ V)`.
* `CategoryTheory.Center.instLaxMonoidalInduction`, `CategoryTheory.Center.instAdditiveInduction`,
  `CategoryTheory.Center.instLinearInduction`: lax monoidal, additive, and `k`-linear instances
  for `induction k C`.
* `CategoryTheory.Center.frobeniusPerronDim_forget_induction`:
  `FPdim (F (R V)) = FPdim C * FPdim V`.
* `CategoryTheory.Center.globalDimScalar`: the scalar of `TauCeti.globalDim C` in `k`.
* `CategoryTheory.Center.maschkeRetractionAux` and `CategoryTheory.Center.maschkeRetraction`:
  the Maschke averaging retraction splitting the adjunction unit when `globalDim C ≠ 0`.
* `CategoryTheory.Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero`: finite semisimplicity
  of `Center C`.
* `CategoryTheory.Center.finite_simpleClasses_of_globalDim_ne_zero`: finiteness of
  `SimpleClasses (Center C)`.
* `CategoryTheory.Center.essentiallySmall_center_of_globalDim_ne_zero`: essential smallness of
  `Center C`.
* `CategoryTheory.Center.frobeniusPerronDim_center_eq_forget`: `FPdim Z = FPdim Z.1` for
  `Z : Center C`.
* `CategoryTheory.Center.globalDim_ne_zero_of_isPseudoUnitary`: nonvanishing of `globalDim C` for
  pseudo-unitary pivotal fusion categories over `ℂ`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti

universe w w' v u

namespace CategoryTheory.Center

/-! ### Unit of the adjunction `forget C ⊣ induction k C` -/

section UnitComponent

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The component `Z.1 ⟶ S.repr ⊗ Z.1 ⊗ S.reprᘁ` of the adjunction unit at a simple class `S`. -/
def inductionUnitComponent (Z : Center C) (S : SimpleClasses C) :
    Z.1 ⟶ S.repr ⊗ Z.1 ⊗ S.reprᘁ :=
  (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
    (Z.2.β S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr Z.1 S.reprᘁ).hom

/-- Defining formula for `inductionUnitComponent`. -/
theorem inductionUnitComponent_def (Z : Center C) (S : SimpleClasses C) :
    inductionUnitComponent Z S =
      (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
        (Z.2.β S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr Z.1 S.reprᘁ).hom :=
  (rfl)

/-- Naturality of `inductionUnitComponent` with respect to morphisms in `Center C`. -/
theorem comp_inductionUnitComponent {Z Z' : Center C} (f : Z ⟶ Z') (S : SimpleClasses C) :
    f.f ≫ inductionUnitComponent Z' S =
      inductionUnitComponent Z S ≫ S.repr ◁ f.f ▷ S.reprᘁ := by
  rw [inductionUnitComponent_def, inductionUnitComponent_def]
  calc
    _ = 𝟙 _ ⊗≫ (f.f ▷ 𝟙_ C ≫ Z'.1 ◁ η_ S.repr S.reprᘁ) ⊗≫ (Z'.2.β S.repr).hom ▷ S.reprᘁ ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ S.repr S.reprᘁ ⊗≫ (f.f ▷ S.repr ≫ (Z'.2.β S.repr).hom) ▷ S.reprᘁ ⊗≫
          𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ S.repr S.reprᘁ ⊗≫ ((Z.2.β S.repr).hom ≫ S.repr ◁ f.f) ▷ S.reprᘁ ⊗≫
          𝟙 _ := by rw [f.comm]
    _ = _ := by monoidal

/-- At `𝟙_ (Center C)`, `inductionUnitComponent` is the coevaluation of `S.repr` up to the
left unitor. -/
@[simp]
theorem inductionUnitComponent_tensorUnit (S : SimpleClasses C) :
    inductionUnitComponent (𝟙_ (Center C)) S = η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv := by
  rw [inductionUnitComponent_def]
  simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

end UnitComponent

section UnitTerm

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

private theorem coevaluation_whiskerRight_comp_whiskerLeft_inductionMate {Y S T : C}
    (g : Y ⊗ T ⟶ S) :
    (λ_ Y).inv ≫ η_ S Sᘁ ▷ Y ≫ (α_ S Sᘁ Y).hom ≫ S ◁ inductionMate k Y g =
      (ρ_ Y).inv ≫ Y ◁ η_ T Tᘁ ≫ (α_ Y T Tᘁ).inv ≫ g ▷ Tᘁ := by
  rw [inductionMate_apply]
  calc
    _ = 𝟙 Y ⊗≫ (η_ S Sᘁ ▷ Y ≫ (S ⊗ Sᘁ) ◁ ((ρ_ Y).inv ≫ Y ◁ η_ T Tᘁ ≫ (α_ Y T Tᘁ).inv ≫ g ▷ Tᘁ)) ⊗≫
          S ◁ ε_ S Sᘁ ▷ Tᘁ ⊗≫ 𝟙 (S ⊗ Tᘁ) := by monoidal
    _ = 𝟙 Y ⊗≫ Y ◁ η_ T Tᘁ ⊗≫ g ▷ Tᘁ ⊗≫
          (η_ S Sᘁ ▷ S ⊗≫ S ◁ ε_ S Sᘁ) ▷ Tᘁ ⊗≫ 𝟙 (S ⊗ Tᘁ) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

private theorem inductionUnitComponent_comp_inductionTerm (Z : Center C) (Y : C)
    (S T : SimpleClasses C) (g : Y ⊗ T.repr ⟶ S.repr) (f : S.repr ⟶ Y ⊗ T.repr) :
    inductionUnitComponent Z S ▷ Y ≫ inductionTerm k Z.1 g f =
      𝟙 _ ⊗≫ Z.1 ◁ Y ◁ η_ T.repr T.reprᘁ ⊗≫ (Z.2.β (Y ⊗ T.repr)).hom ▷ T.reprᘁ ⊗≫
        (g ≫ f) ▷ Z.1 ▷ T.reprᘁ ⊗≫ 𝟙 _ := by
  rw [inductionUnitComponent_def, inductionTerm_apply]
  have hmate := coevaluation_whiskerRight_comp_whiskerLeft_inductionMate k g
  calc
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ S.repr S.reprᘁ ▷ Y ⊗≫
          (((Z.2.β S.repr).hom ≫ f ▷ Z.1) ▷ (S.reprᘁ ⊗ Y) ≫
            ((Y ⊗ T.repr) ⊗ Z.1) ◁ inductionMate k Y g) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ ((λ_ Y).inv ≫ η_ S.repr S.reprᘁ ▷ Y ≫ (α_ S.repr S.reprᘁ Y).hom ≫
          S.repr ◁ inductionMate k Y g) ⊗≫ ((Z.2.β S.repr).hom ≫ f ▷ Z.1) ▷ T.reprᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ Y ◁ η_ T.repr T.reprᘁ ⊗≫
          (Z.1 ◁ g ≫ (Z.2.β S.repr).hom) ▷ T.reprᘁ ⊗≫ f ▷ Z.1 ▷ T.reprᘁ ⊗≫ 𝟙 _ := by
      rw [hmate]; monoidal
    _ = _ := by rw [Z.2.naturality g]; monoidal

end UnitTerm

section UnitHom

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [Fintype (SimpleClasses C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The underlying morphism `Z.1 ⟶ inductionObj Z.1` of the adjunction unit. -/
def inductionUnitHom (Z : Center C) : Z.1 ⟶ inductionObj Z.1 :=
  biproduct.lift fun S ↦ inductionUnitComponent Z S

/-- Projecting `inductionUnitHom Z` onto summand `S` recovers `inductionUnitComponent Z S`. -/
@[reassoc (attr := simp)]
theorem inductionUnitHom_comp_π (Z : Center C) (S : SimpleClasses C) :
    inductionUnitHom Z ≫ biproduct.π (inductionSummand Z.1) S = inductionUnitComponent Z S :=
  biproduct.lift_π _ S

end UnitHom

section UnitTrans

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `inductionUnitHom Z` commutes with half-braidings. -/
theorem inductionUnitHom_comm (Z : Center C) (Y : C) :
    inductionUnitHom Z ▷ Y ≫ inductionβHom k Z.1 Y =
      (Z.2.β Y).hom ≫ Y ◁ inductionUnitHom Z := by
  have ext_right {f g : Z.1 ⊗ Y ⟶ Y ⊗ inductionObj Z.1}
      (h : ∀ T, f ≫ Y ◁ biproduct.π (inductionSummand Z.1) T =
        g ≫ Y ◁ biproduct.π (inductionSummand Z.1) T) : f = g := by
    have key (φ : Z.1 ⊗ Y ⟶ Y ⊗ inductionObj Z.1) :
        φ = ∑ T, (φ ≫ Y ◁ biproduct.π (inductionSummand Z.1) T) ≫
          Y ◁ biproduct.ι (inductionSummand Z.1) T := by
      calc φ = φ ≫ Y ◁ ∑ T, biproduct.π (inductionSummand Z.1) T ≫
              biproduct.ι (inductionSummand Z.1) T := by
            simp only [biproduct.total, whiskerLeft_id, Category.comp_id]
        _ = _ := by
            simp only [whiskerLeft_sum, Preadditive.comp_sum, whiskerLeft_comp, Category.assoc]
    rw [key f, key g]; simp only [h]
  refine ext_right fun T ↦ ?_
  have htot : inductionUnitHom Z = ∑ S, inductionUnitComponent Z S ≫
      biproduct.ι (inductionSummand Z.1) S := by
    calc inductionUnitHom Z = inductionUnitHom Z ≫
            ∑ S, biproduct.π (inductionSummand Z.1) S ≫ biproduct.ι (inductionSummand Z.1) S := by
          simp only [biproduct.total, Category.comp_id]
      _ = _ := by simp only [Preadditive.comp_sum, inductionUnitHom_comp_π_assoc]
  rw [htot]
  conv_lhs => rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
  have hcomp (S : SimpleClasses C) :
      (inductionUnitComponent Z S ≫ biproduct.ι (inductionSummand Z.1) S) ▷ Y ≫
          inductionβHom k Z.1 Y ≫ Y ◁ biproduct.π (inductionSummand Z.1) T =
        ∑ i, inductionUnitComponent Z S ▷ Y ≫
          inductionTerm k Z.1 ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i)
            (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i) := by
    rw [comp_whiskerRight_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
      inductionβComponent_eq k Z.1 Y S T (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)),
      Preadditive.comp_sum]
  conv_lhs => simp only [Category.assoc, hcomp, inductionUnitComponent_comp_inductionTerm]
  rw [← htot]
  have hid : ∑ S : SimpleClasses C, ∑ i,
      ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i ≫
        Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i) = 𝟙 (Y ⊗ T.repr) :=
    sum_sum_homDual_comp_eq_id (Y ⊗ T.repr) (fun S ↦ Module.finBasis k (S.repr ⟶ Y ⊗ T.repr))
  calc
    _ = 𝟙 _ ⊗≫ Z.1 ◁ Y ◁ η_ T.repr T.reprᘁ ⊗≫ (Z.2.β (Y ⊗ T.repr)).hom ▷ T.reprᘁ ⊗≫
          (∑ S : SimpleClasses C, ∑ i,
            ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i ≫
              Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i)) ▷ Z.1 ▷ T.reprᘁ ⊗≫ 𝟙 _ := by
      simp only [monoidalComp, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 (Z.1 ⊗ Y) ⊗≫ Z.1 ◁ Y ◁ η_ T.repr T.reprᘁ ⊗≫ (Z.2.β (Y ⊗ T.repr)).hom ▷ T.reprᘁ ⊗≫
          𝟙 (Y ⊗ T.repr ⊗ Z.1 ⊗ T.reprᘁ) := by rw [hid]; monoidal
    _ = 𝟙 (Z.1 ⊗ Y) ⊗≫ ((Z.1 ⊗ Y) ◁ η_ T.repr T.reprᘁ ≫ (Z.2.β Y).hom ▷ (T.repr ⊗ T.reprᘁ)) ⊗≫
          Y ◁ (Z.2.β T.repr).hom ▷ T.reprᘁ ⊗≫ 𝟙 (Y ⊗ T.repr ⊗ Z.1 ⊗ T.reprᘁ) := by
      rw [Z.2.monoidal Y T.repr]; monoidal
    _ = 𝟙 (Z.1 ⊗ Y) ⊗≫ (Z.2.β Y).hom ⊗≫
          Y ◁ (Z.1 ◁ η_ T.repr T.reprᘁ ⊗≫ (Z.2.β T.repr).hom ▷ T.reprᘁ) ⊗≫
          𝟙 (Y ⊗ T.repr ⊗ Z.1 ⊗ T.reprᘁ) := by rw [whisker_exchange]; monoidal
    _ = ((Z.2.β Y).hom ≫ Y ◁ inductionUnitHom Z) ≫ Y ◁ biproduct.π (inductionSummand Z.1) T := by
      rw [Category.assoc, ← whiskerLeft_comp, inductionUnitHom_comp_π, inductionUnitComponent_def]
      monoidal

variable [LeftRigidCategory C]

/-- The adjunction unit component `Z ⟶ (induction k C).obj Z.1` in `Center C`. -/
def inductionUnitApp (Z : Center C) : Z ⟶ (induction k C).obj Z.1 where
  f := inductionUnitHom Z
  comm Y := by simpa using inductionUnitHom_comm k Z Y

/-- The underlying morphism of `inductionUnitApp k Z` is `inductionUnitHom Z`. -/
@[simp]
theorem inductionUnitApp_f (Z : Center C) : (inductionUnitApp k Z).f = inductionUnitHom Z :=
  (rfl)

variable (C) in
/-- The unit natural transformation `𝟭 (Center C) ⟶ forget C ⋙ induction k C`. -/
def inductionUnit : 𝟭 (Center C) ⟶ forget C ⋙ induction k C where
  app Z := inductionUnitApp k Z
  naturality Z Z' f := by
    apply Center.ext
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    change (f.f ≫ inductionUnitHom Z') ≫ biproduct.π (inductionSummand Z'.1) S =
      (inductionUnitHom Z ≫ inductionMap f.f) ≫ biproduct.π (inductionSummand Z'.1) S
    rw [Category.assoc, Category.assoc, biproduct.map_π, inductionUnitHom_comp_π,
      inductionUnitHom_comp_π_assoc]
    exact comp_inductionUnitComponent f S

/-- The underlying morphism of `(inductionUnit k C).app Z` is `inductionUnitHom Z`. -/
@[simp]
theorem inductionUnit_app_f (Z : Center C) : ((inductionUnit k C).app Z).f = inductionUnitHom Z :=
  (rfl)

end UnitTrans

/-! ### Counit of the adjunction `forget C ⊣ induction k C` -/

section CounitIso

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [Simple (𝟙_ C)]

/-- The canonical isomorphism `(classOf (𝟙_ C)).reprᘁ ≅ 𝟙_ C`. -/
def unitClassReprRightDualIso : (SimpleClasses.classOf (𝟙_ C)).reprᘁ ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (SimpleClasses.classOf (𝟙_ C)).repr).exact
    (exactPairingCongrLeft (Y := 𝟙_ C) (SimpleClasses.classOfReprIso (𝟙_ C)))

private theorem coevaluation_unitClass_comp :
    η_ (SimpleClasses.classOf (𝟙_ C)).repr (SimpleClasses.classOf (𝟙_ C)).reprᘁ ≫
        ((SimpleClasses.classOfReprIso (𝟙_ C)).hom ⊗ₘ unitClassReprRightDualIso.hom) =
      (ρ_ (𝟙_ C)).inv := by
  let S₀ := (SimpleClasses.classOf (𝟙_ C)).repr
  have h := ExactPairing.coevaluation_comp_rightMate
    (exactPairingCongrLeft (Y := 𝟙_ C) (SimpleClasses.classOfReprIso (𝟙_ C)))
    (RightRigidCategory.rightDual S₀).exact (𝟙 S₀)
  rw [← ExactPairing.rightDualIso_hom] at h
  change η_ S₀ S₀ᘁ ≫ S₀ ◁ unitClassReprRightDualIso.hom =
    @ExactPairing.coevaluation C _ _ S₀ (𝟙_ C)
      (exactPairingCongrLeft (Y := 𝟙_ C) (SimpleClasses.classOfReprIso (𝟙_ C))) ≫
      𝟙 S₀ ▷ 𝟙_ C at h
  rw [exactPairingCongrLeft_coevaluation, ExactPairing.unit_coevaluation, id_whiskerRight,
    Category.comp_id] at h
  rw [tensorHom_def', ← Category.assoc, h, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

/-- The canonical isomorphism `(classOf (𝟙_ C)).repr ⊗ V ⊗ (classOf (𝟙_ C)).reprᘁ ≅ V`. -/
def inductionUnitSummandIso (V : C) :
    (SimpleClasses.classOf (𝟙_ C)).repr ⊗ V ⊗ (SimpleClasses.classOf (𝟙_ C)).reprᘁ ≅ V :=
  (tensorIso (SimpleClasses.classOfReprIso (𝟙_ C))
    (tensorIso (Iso.refl V) unitClassReprRightDualIso)) ≪≫
    (λ_ (V ⊗ 𝟙_ C)) ≪≫ (ρ_ V)

private theorem inductionUnitSummandIso_naturality {V W : C} (f : V ⟶ W) :
    ((SimpleClasses.classOf (𝟙_ C)).repr ◁ f ▷ (SimpleClasses.classOf (𝟙_ C)).reprᘁ) ≫
      (inductionUnitSummandIso W).hom = (inductionUnitSummandIso V).hom ≫ f := by
  let S₀ := (SimpleClasses.classOf (𝟙_ C)).repr
  let e₀ := SimpleClasses.classOfReprIso (𝟙_ C)
  change S₀ ◁ f ▷ S₀ᘁ ≫
      (e₀.hom ⊗ₘ (𝟙 W ⊗ₘ unitClassReprRightDualIso.hom)) ≫ (λ_ (W ⊗ 𝟙_ C)).hom ≫ (ρ_ W).hom =
    ((e₀.hom ⊗ₘ (𝟙 V ⊗ₘ unitClassReprRightDualIso.hom)) ≫ (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom) ≫ f
  rw [tensorHom_def, tensorHom_def, tensorHom_def, tensorHom_def]
  simp only [id_whiskerRight, Category.id_comp, Category.assoc]
  calc
    _ = (S₀ ◁ f ▷ S₀ᘁ ≫ e₀.hom ▷ (W ⊗ S₀ᘁ)) ≫ 𝟙_ C ◁ W ◁ unitClassReprRightDualIso.hom ≫
          (λ_ (W ⊗ 𝟙_ C)).hom ≫ (ρ_ W).hom := by simp only [Category.assoc]
    _ = e₀.hom ▷ (V ⊗ S₀ᘁ) ≫ (𝟙_ C ◁ (f ▷ S₀ᘁ ≫ W ◁ unitClassReprRightDualIso.hom)) ≫
          (λ_ (W ⊗ 𝟙_ C)).hom ≫ (ρ_ W).hom := by
      rw [whisker_exchange]; simp only [whiskerLeft_comp, Category.assoc]
    _ = e₀.hom ▷ (V ⊗ S₀ᘁ) ≫ 𝟙_ C ◁ V ◁ unitClassReprRightDualIso.hom ≫
          (𝟙_ C ◁ (f ▷ 𝟙_ C) ≫ (λ_ (W ⊗ 𝟙_ C)).hom) ≫ (ρ_ W).hom := by
      rw [← whisker_exchange]; simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [leftUnitor_naturality, Category.assoc, rightUnitor_naturality]

end CounitIso

section CounitApp

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The counit component `inductionObj V ⟶ V`, projecting onto the tensor unit class. -/
def inductionCounitApp (V : C) : inductionObj V ⟶ V :=
  biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ≫
    (inductionUnitSummandIso V).hom

/-- Defining formula for `inductionCounitApp`. -/
theorem inductionCounitApp_def (V : C) :
    inductionCounitApp V =
      biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ≫
        (inductionUnitSummandIso V).hom :=
  (rfl)

end CounitApp

section CounitTrans

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)]

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Simple (𝟙_ C)]

variable (C) in
/-- The counit natural transformation `induction k C ⋙ forget C ⟶ 𝟭 C`. -/
def inductionCounit : induction k C ⋙ forget C ⟶ 𝟭 C where
  app V := inductionCounitApp V
  naturality V W f := by
    change inductionMap f ≫ inductionCounitApp W = inductionCounitApp V ≫ f
    rw [inductionCounitApp_def, inductionCounitApp_def, biproduct.map_π_assoc, Category.assoc]
    exact congrArg (biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ≫ ·)
      (inductionUnitSummandIso_naturality f)

/-- The component of `inductionCounit k C` at `V` is `inductionCounitApp V`. -/
@[simp]
theorem inductionCounit_app (V : C) : (inductionCounit k C).app V = inductionCounitApp V :=
  (rfl)

end CounitTrans

/-! ### Triangle identities and the adjunction `forget C ⊣ induction k C` -/

section MateUnit

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [Simple (𝟙_ C)]

private theorem inductionMate_unitClass_comp (S : SimpleClasses C) :
    inductionMate k S.repr
        (S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).hom ≫ (ρ_ S.repr).hom) ≫
      unitClassReprRightDualIso.hom = ε_ S.repr S.reprᘁ := by
  rw [inductionMate_apply]
  let S₀ := (SimpleClasses.classOf (𝟙_ C)).repr
  let e₀ := SimpleClasses.classOfReprIso (𝟙_ C)
  have h1 : ε_ S.repr S.reprᘁ ▷ S₀ᘁ ≫ (λ_ S₀ᘁ).hom ≫ unitClassReprRightDualIso.hom =
      ((S.reprᘁ : C) ⊗ S.repr) ◁ unitClassReprRightDualIso.hom ≫ ε_ S.repr S.reprᘁ ▷ 𝟙_ C ≫
        (λ_ (𝟙_ C)).hom := by
    rw [← leftUnitor_naturality, whisker_exchange_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (S.reprᘁ : C) ◁ S.repr ◁ η_ S₀ S₀ᘁ ⊗≫
          (S.reprᘁ : C) ◁ (S.repr ◁ e₀.hom) ▷ S₀ᘁ ⊗≫
          (S.reprᘁ : C) ◁ (ρ_ S.repr).hom ▷ S₀ᘁ ⊗≫
          (ε_ S.repr S.reprᘁ ▷ S₀ᘁ ≫ (λ_ S₀ᘁ).hom ≫ unitClassReprRightDualIso.hom) := by monoidal
    _ = 𝟙 _ ⊗≫ (S.reprᘁ : C) ◁ S.repr ◁ η_ S₀ S₀ᘁ ⊗≫
          (S.reprᘁ : C) ◁ (S.repr ◁ e₀.hom) ▷ S₀ᘁ ⊗≫
          (S.reprᘁ : C) ◁ ((ρ_ S.repr).hom ▷ S₀ᘁ ≫ S.repr ◁ unitClassReprRightDualIso.hom) ⊗≫
          ε_ S.repr S.reprᘁ ⊗≫ 𝟙 _ := by rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ (S.reprᘁ : C) ◁ S.repr ◁ η_ S₀ S₀ᘁ ⊗≫
          (S.reprᘁ : C) ◁ (S.repr ◁ e₀.hom) ▷ S₀ᘁ ⊗≫
          (S.reprᘁ : C) ◁ (S.repr ⊗ 𝟙_ C) ◁ unitClassReprRightDualIso.hom ⊗≫
          (S.reprᘁ : C) ◁ (ρ_ S.repr).hom ▷ 𝟙_ C ⊗≫ ε_ S.repr S.reprᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (S.reprᘁ : C) ◁ S.repr ◁ (η_ S₀ S₀ᘁ ≫
          (e₀.hom ⊗ₘ unitClassReprRightDualIso.hom)) ⊗≫ ε_ S.repr S.reprᘁ ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (S.reprᘁ : C) ◁ S.repr ◁ (ρ_ (𝟙_ C)).inv ⊗≫ ε_ S.repr S.reprᘁ ⊗≫ 𝟙 _ := by
      rw [coevaluation_unitClass_comp]
    _ = ε_ S.repr S.reprᘁ := by monoidal

end MateUnit

section Adjunction

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] in
private theorem left_triangle_component (Z : Center C) :
    inductionUnitHom Z ≫ inductionCounitApp Z.1 = 𝟙 Z.1 := by
  let S₀ := (SimpleClasses.classOf (𝟙_ C)).repr
  let e₀ := SimpleClasses.classOfReprIso (𝟙_ C)
  rw [inductionCounitApp_def, inductionUnitHom_comp_π_assoc, inductionUnitComponent_def]
  simp only [inductionUnitSummandIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Category.assoc]
  have hnat := Z.2.naturality e₀.hom
  rw [HalfBraiding.β_tensorUnit_hom] at hnat
  calc
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ S₀ S₀ᘁ ⊗≫ ((Z.2.β S₀).hom ≫ e₀.hom ▷ Z.1) ▷ S₀ᘁ ⊗≫
          𝟙_ C ◁ Z.1 ◁ unitClassReprRightDualIso.hom ⊗≫ 𝟙 _ := by
      rw [tensorHom_def, tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ S₀ S₀ᘁ ⊗≫
          (Z.1 ◁ e₀.hom ≫ (ρ_ Z.1).hom ≫ (λ_ Z.1).inv) ▷ S₀ᘁ ⊗≫
          𝟙_ C ◁ Z.1 ◁ unitClassReprRightDualIso.hom ⊗≫ 𝟙 _ := by rw [← hnat]
    _ = 𝟙 _ ⊗≫ Z.1 ◁ (η_ S₀ S₀ᘁ ≫ (e₀.hom ⊗ₘ unitClassReprRightDualIso.hom)) ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 Z.1 := by rw [coevaluation_unitClass_comp]; monoidal

private theorem right_triangle_component (V : C) :
    inductionUnitHom (inductionCenterObj k V) ≫ inductionMap (inductionCounitApp V) =
      𝟙 (inductionObj V) := by
  classical
  refine biproduct.hom_ext' _ _ fun S ↦ biproduct.hom_ext _ _ fun T ↦ ?_
  rw [Category.comp_id]
  have h1 :
      (biproduct.ι (inductionSummand V) S ≫
          inductionUnitHom (inductionCenterObj k V) ≫ inductionMap (inductionCounitApp V)) ≫
          biproduct.π (inductionSummand V) T =
        biproduct.ι (inductionSummand V) S ≫
          inductionUnitComponent (inductionCenterObj k V) T ≫
          T.repr ◁ inductionCounitApp V ▷ T.reprᘁ := by
    calc
      _ = biproduct.ι (inductionSummand V) S ≫ inductionUnitHom (inductionCenterObj k V) ≫
            (inductionMap (inductionCounitApp V) ≫ biproduct.π (inductionSummand V) T) :=
          (Category.assoc _ _ _).trans
            (congrArg (biproduct.ι (inductionSummand V) S ≫ ·) (Category.assoc _ _ _))
      _ = biproduct.ι (inductionSummand V) S ≫
            (inductionUnitHom (inductionCenterObj k V) ≫
              biproduct.π (inductionSummand (inductionObj V)) T) ≫
            T.repr ◁ inductionCounitApp V ▷ T.reprᘁ :=
          congrArg (biproduct.ι (inductionSummand V) S ≫ ·)
            ((congrArg (inductionUnitHom (inductionCenterObj k V) ≫ ·)
              (biproduct.map_π _ T)).trans (Category.assoc _ _ _).symm)
      _ = _ := congrArg (biproduct.ι (inductionSummand V) S ≫ ·)
            (congrArg (· ≫ T.repr ◁ inductionCounitApp V ▷ T.reprᘁ)
              (inductionUnitHom_comp_π (inductionCenterObj k V) T))
  refine h1.trans ?_
  rw [inductionUnitComponent_def, inductionCounitApp_def]
  simp only [inductionCenterObj_fst, inductionCenterObj_snd, inductionHalfBraiding_β_hom,
    Category.assoc]
  have hcomp :
      biproduct.ι (inductionSummand V) S ≫
        (ρ_ (inductionObj V)).inv ≫ inductionObj V ◁ η_ T.repr T.reprᘁ ≫
          (α_ (inductionObj V) T.repr T.reprᘁ).inv ≫ inductionβHom k V T.repr ▷ T.reprᘁ ≫
          (α_ T.repr (inductionObj V) T.reprᘁ).hom ≫
          T.repr ◁ (biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ≫
            (inductionUnitSummandIso V).hom) ▷ T.reprᘁ =
      (ρ_ (inductionSummand V S)).inv ≫ inductionSummand V S ◁ η_ T.repr T.reprᘁ ≫
        (α_ (inductionSummand V S) T.repr T.reprᘁ).inv ≫
        (inductionβComponent k V T.repr S (SimpleClasses.classOf (𝟙_ C))) ▷ T.reprᘁ ≫
        (α_ T.repr (inductionSummand V (SimpleClasses.classOf (𝟙_ C))) T.reprᘁ).hom ≫
        T.repr ◁ (inductionUnitSummandIso V).hom ▷ T.reprᘁ := by
    rw [← ι_whiskerRight_inductionβHom_whiskerLeft_π k V T.repr S (SimpleClasses.classOf (𝟙_ C))]
    calc
      _ = 𝟙 _ ⊗≫ (biproduct.ι (inductionSummand V) S ▷ 𝟙_ C ≫
            inductionObj V ◁ η_ T.repr T.reprᘁ) ⊗≫ inductionβHom k V T.repr ▷ T.reprᘁ ⊗≫
            T.repr ◁ biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ▷ T.reprᘁ ⊗≫
            T.repr ◁ (inductionUnitSummandIso V).hom ▷ T.reprᘁ ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [hcomp]
  by_cases hST : S = T
  · subst hST
    rw [biproduct.ι_π_self]
    let e₀ := SimpleClasses.classOfReprIso (𝟙_ C)
    let u : S.repr ≅ S.repr ⊗ (SimpleClasses.classOf (𝟙_ C)).repr :=
      (ρ_ S.repr).symm ≪≫ whiskerLeftIso S.repr e₀.symm
    have hv : u.hom ≠ 0 := fun h ↦
      CategoryTheory.id_ne_zero S.repr (by simpa [h] using u.hom_inv_id.symm)
    let b : Basis (Fin 1) k (S.repr ⟶ S.repr ⊗ (SimpleClasses.classOf (𝟙_ C)).repr) :=
      Basis.mk (v := fun _ ↦ u.hom) (linearIndependent_unique_iff.2 hv) <| by
        rintro f -
        obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (f ≫ u.inv)
        rw [Set.range_const, Submodule.mem_span_singleton]
        exact ⟨c, by simpa using hc =≫ u.hom⟩
    have hd : b.homDual 0 = u.inv :=
      ((b.eq_homDual_iff _ 0).2 fun i ↦ by simp [b, Fin.fin_one_eq_zero i]).symm
    rw [inductionβComponent_eq k V S.repr S (SimpleClasses.classOf (𝟙_ C)) b,
      Fin.sum_univ_one, hd, Basis.mk_apply, inductionTerm_apply]
    have hu_hom : u.hom = (ρ_ S.repr).inv ≫ S.repr ◁ e₀.inv := rfl
    have hu_inv : u.inv = S.repr ◁ e₀.hom ≫ (ρ_ S.repr).hom := rfl
    have hmate := inductionMate_unitClass_comp k S
    rw [hu_hom, hu_inv]
    simp only [inductionUnitSummandIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_def, id_whiskerRight, Category.id_comp, e₀]
    set m := inductionMate k S.repr
      (S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).hom ≫ (ρ_ S.repr).hom)
    have hex : (SimpleClasses.classOf (𝟙_ C)).repr ◁ V ◁ m ≫
          (SimpleClasses.classOfReprIso (𝟙_ C)).hom ▷ (V ⊗ (SimpleClasses.classOf (𝟙_ C)).reprᘁ) =
        (SimpleClasses.classOfReprIso (𝟙_ C)).hom ▷ (V ⊗ S.reprᘁ ⊗ S.repr) ≫ 𝟙_ C ◁ V ◁ m := by
      rw [← whisker_exchange]
    calc
      _ = 𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) ⊗≫ (S.repr ⊗ V ⊗ S.reprᘁ) ◁ η_ S.repr S.reprᘁ ⊗≫
            ((ρ_ S.repr).inv ≫ S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).inv) ▷
              V ▷ S.reprᘁ ▷ S.repr ▷ S.reprᘁ ⊗≫
            S.repr ◁ ((SimpleClasses.classOf (𝟙_ C)).repr ◁ V ◁ m ≫
              (SimpleClasses.classOfReprIso (𝟙_ C)).hom ▷
                (V ⊗ (SimpleClasses.classOf (𝟙_ C)).reprᘁ)) ▷ S.reprᘁ ⊗≫
            S.repr ◁ 𝟙_ C ◁ V ◁ unitClassReprRightDualIso.hom ▷ S.reprᘁ ⊗≫
            𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) := by monoidal
      _ = 𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) ⊗≫ (S.repr ⊗ V ⊗ S.reprᘁ) ◁ η_ S.repr S.reprᘁ ⊗≫
            (((ρ_ S.repr).inv ≫ S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).inv) ≫
              S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).hom) ▷
              V ▷ S.reprᘁ ▷ S.repr ▷ S.reprᘁ ⊗≫
            S.repr ◁ 𝟙_ C ◁ V ◁ (m ≫ unitClassReprRightDualIso.hom) ▷ S.reprᘁ ⊗≫
            𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) := by rw [hex]; monoidal
      _ = 𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) ⊗≫ S.repr ◁ V ◁ ((S.reprᘁ : C) ◁ η_ S.repr S.reprᘁ ⊗≫
            ε_ S.repr S.reprᘁ ▷ S.reprᘁ) ⊗≫ 𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) := by
        rw [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id,
          hmate]; monoidal
      _ = 𝟙 (S.repr ⊗ V ⊗ S.reprᘁ) := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · rw [biproduct.ι_π_ne _ hST]
    have horth := SimpleClasses.homOrthogonal_repr (D := C) hST
    have hzero : inductionβComponent k V T.repr S (SimpleClasses.classOf (𝟙_ C)) = 0 := by
      rw [inductionβComponent_eq k V T.repr S (SimpleClasses.classOf (𝟙_ C))
        (Module.finBasis k (S.repr ⟶ T.repr ⊗ (SimpleClasses.classOf (𝟙_ C)).repr))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      let eT : T.repr ⊗ (SimpleClasses.classOf (𝟙_ C)).repr ≅ T.repr :=
        whiskerLeftIso T.repr (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫ ρ_ T.repr
      rw [← Category.comp_id (Module.finBasis k _ i), ← eT.hom_inv_id, ← Category.assoc,
        Subsingleton.elim (_ ≫ eT.hom) 0, zero_comp, map_zero]
    rw [hzero, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero, comp_zero]

variable (C) in
/-- **Right adjunction to the forgetful functor** (`forget C ⊣ induction k C`): central induction
`V ↦ ⨁ S, S ⊗ V ⊗ Sᘁ` is right adjoint to the forgetful functor `Center C ⥤ C`. -/
def forgetInductionAdj : forget C ⊣ induction k C :=
  Adjunction.mkOfUnitCounit
    { unit := inductionUnit k C
      counit := inductionCounit k C
      left_triangle := by
        ext Z
        change inductionUnitHom Z ≫ 𝟙 (inductionObj Z.1) ≫ inductionCounitApp Z.1 = 𝟙 Z.1
        rw [Category.id_comp]; exact left_triangle_component Z
      right_triangle := by
        ext V
        change inductionUnitHom (inductionCenterObj k V) ≫ 𝟙 (inductionObj (inductionObj V)) ≫
          inductionMap (inductionCounitApp V) = 𝟙 (inductionObj V)
        exact (congrArg (inductionUnitHom (inductionCenterObj k V) ≫ ·)
          (Category.id_comp _)).trans (right_triangle_component k V) }

/-- The underlying morphism of the unit of `forgetInductionAdj k C` is `inductionUnitHom`. -/
@[simp]
theorem forgetInductionAdj_unit_app_f (Z : Center C) :
    ((forgetInductionAdj k C).unit.app Z).f = inductionUnitHom Z :=
  (rfl)

/-- The counit of `forgetInductionAdj k C` is `inductionCounitApp`. -/
@[simp]
theorem forgetInductionAdj_counit_app (V : C) :
    (forgetInductionAdj k C).counit.app V = inductionCounitApp V :=
  (rfl)

/-- The forward hom-equivalence of `forgetInductionAdj k C`. -/
theorem forgetInductionAdj_homEquiv_apply (Z : Center C) (V : C) (f : Z.1 ⟶ V) :
    (forgetInductionAdj k C).homEquiv Z V f = inductionUnitApp k Z ≫ (induction k C).map f :=
  (rfl)

/-- The inverse hom-equivalence of `forgetInductionAdj k C`. -/
theorem forgetInductionAdj_homEquiv_symm_apply (Z : Center C) (V : C)
    (g : Z ⟶ (induction k C).obj V) :
    ((forgetInductionAdj k C).homEquiv Z V).symm g = g.f ≫ inductionCounitApp V :=
  (rfl)

/-- The `k`-linear hom-space equivalence `(Z ⟶ (induction k C).obj V) ≃ₗ[k] (Z.1 ⟶ V)` induced
by the adjunction `forget C ⊣ induction k C`. -/
def forgetInductionHomLinearEquiv (Z : Center C) (V : C) :
    (Z ⟶ (induction k C).obj V) ≃ₗ[k] (Z.1 ⟶ V) where
  __ := ((forgetInductionAdj k C).homEquiv Z V).symm
  map_add' g₁ g₂ := by
    change (g₁.f + g₂.f) ≫ inductionCounitApp V =
      g₁.f ≫ inductionCounitApp V + g₂.f ≫ inductionCounitApp V
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r g := by
    change (r • g.f) ≫ inductionCounitApp V = r • (g.f ≫ inductionCounitApp V)
    exact Linear.smul_comp _ _ _ _ _ _

/-- Evaluating `forgetInductionHomLinearEquiv` composes the underlying morphism with the counit. -/
theorem forgetInductionHomLinearEquiv_apply (Z : Center C) (V : C)
    (g : Z ⟶ (induction k C).obj V) :
    forgetInductionHomLinearEquiv k Z V g = g.f ≫ inductionCounitApp V :=
  (rfl)

/-- The inverse of `forgetInductionHomLinearEquiv` composes the unit with `(induction k C).map`. -/
theorem forgetInductionHomLinearEquiv_symm_apply (Z : Center C) (V : C) (f : Z.1 ⟶ V) :
    (forgetInductionHomLinearEquiv k Z V).symm f =
      inductionUnitApp k Z ≫ (induction k C).map f :=
  (rfl)

/-- The canonical lax monoidal structure on `induction k C`, induced from the strong monoidal
structure on its left adjoint `forget C`. -/
instance instLaxMonoidalInduction : (induction k C).LaxMonoidal :=
  (forgetInductionAdj k C).rightAdjointLaxMonoidal

/-- The unit comparison `ε (induction k C)` has underlying morphism
`inductionUnitHom (𝟙_ (Center C))`. -/
@[simp]
theorem induction_ε_f :
    (Functor.LaxMonoidal.ε (induction k C)).f = inductionUnitHom (𝟙_ (Center C)) := by
  change inductionUnitHom (𝟙_ (Center C)) ≫ inductionMap (𝟙 (𝟙_ C)) = _
  have hid : inductionMap (𝟙 (𝟙_ C)) = 𝟙 (inductionObj (𝟙_ C)) :=
    biproduct.hom_ext _ _ fun S ↦ by simp
  exact (congrArg (inductionUnitHom (𝟙_ (Center C)) ≫ ·) hid).trans (Category.comp_id _)

/-- On each simple summand `S`, the unit comparison `ε (induction k C)` is the coevaluation of
`S.repr` followed by the inverse left unitor. -/
theorem induction_ε_f_comp_π (S : SimpleClasses C) :
    (Functor.LaxMonoidal.ε (induction k C)).f ≫ biproduct.π (inductionSummand (𝟙_ C)) S =
      η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv := by
  rw [induction_ε_f]
  exact (inductionUnitHom_comp_π (𝟙_ (Center C)) S).trans (inductionUnitComponent_tensorUnit S)

/-- The tensor comparison `μ (induction k C) X Y` has underlying morphism built from the unit and
counit. -/
@[simp]
theorem induction_μ_f (X Y : C) :
    (Functor.LaxMonoidal.μ (induction k C) X Y).f =
      inductionUnitHom ((induction k C).obj X ⊗ (induction k C).obj Y) ≫
        inductionMap (inductionCounitApp X ⊗ₘ inductionCounitApp Y) := by
  change inductionUnitHom ((induction k C).obj X ⊗ (induction k C).obj Y) ≫
    inductionMap (𝟙 _ ≫ (inductionCounitApp X ⊗ₘ inductionCounitApp Y)) = _
  exact congrArg (inductionUnitHom ((induction k C).obj X ⊗ (induction k C).obj Y) ≫
    inductionMap ·) (Category.id_comp _)

/-- On each simple summand `S`, the tensor comparison `μ (induction k C) X Y` is the unit
component followed by the tensor product of the counit components. -/
theorem induction_μ_f_comp_π (X Y : C) (S : SimpleClasses C) :
    (Functor.LaxMonoidal.μ (induction k C) X Y).f ≫ biproduct.π (inductionSummand (X ⊗ Y)) S =
      inductionUnitComponent ((induction k C).obj X ⊗ (induction k C).obj Y) S ≫
        S.repr ◁ (inductionCounitApp X ⊗ₘ inductionCounitApp Y) ▷ S.reprᘁ := by
  rw [induction_μ_f]
  have h := inductionUnitHom_comp_π ((induction k C).obj X ⊗ (induction k C).obj Y) S
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (inductionUnitHom ((induction k C).obj X ⊗ (induction k C).obj Y) ≫ ·)
    (biproduct.map_π _ S)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ S.repr ◁ (inductionCounitApp X ⊗ₘ inductionCounitApp Y) ▷ S.reprᘁ) h)

/-- The Frobenius–Perron dimension of the underlying object of `(induction k C).obj V` equals
`FPdim C * FPdim V`. -/
theorem frobeniusPerronDim_forget_induction [EssentiallySmall.{w'} C] (V : C) :
    TauCeti.frobeniusPerronDim.{w'} k ((forget C).obj ((induction k C).obj V)) =
      TauCeti.frobeniusPerronGlobalDim.{w'} k C * TauCeti.frobeniusPerronDim.{w'} k V := by
  change TauCeti.frobeniusPerronDim.{w'} k (⨁ inductionSummand V) = _
  rw [TauCeti.frobeniusPerronDim_eq_sum.{w'} k, TauCeti.simpleMultiplicities_biproduct]
  simp only [Finsupp.finsetSum_apply, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (S : SimpleClasses C) :
      ∑ T : SimpleClasses C,
          (TauCeti.simpleMultiplicities (inductionSummand V S) T : ℝ) *
            TauCeti.frobeniusPerronDim.{w'} k T.repr =
        TauCeti.frobeniusPerronDim.{w'} k S.repr ^ 2 * TauCeti.frobeniusPerronDim.{w'} k V := by
    rw [← TauCeti.frobeniusPerronDim_eq_sum.{w'} k (inductionSummand V S)]
    change TauCeti.frobeniusPerronDim.{w'} k (S.repr ⊗ V ⊗ S.reprᘁ) = _
    rw [TauCeti.frobeniusPerronDim_tensorObj, TauCeti.frobeniusPerronDim_tensorObj,
      TauCeti.frobeniusPerronDim_rightDual]; ring
  simp_rw [hterm, ← Finset.sum_mul, TauCeti.frobeniusPerronGlobalDim_def]

end Adjunction

/-! ### Maschke splitting retraction and finite semisimplicity of `Center C` -/

section GlobalDimScalar

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [Preadditive C] [Linear k C] [HasKernels C] [Fintype (SimpleClasses C)]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The global dimension of `C` read as an element of `k` via Schur's lemma on `𝟙_ C`. -/
def globalDimScalar : k :=
  endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.globalDim C))

/-- Defining formula for `globalDimScalar`. -/
theorem globalDimScalar_def :
    globalDimScalar k C = endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.globalDim C)) :=
  (rfl)

/-- Scaling `𝟙 (𝟙_ C)` by `globalDimScalar k C` recovers `TauCeti.globalDim C`. -/
@[simp]
theorem globalDimScalar_smul_id : globalDimScalar k C • 𝟙 (𝟙_ C) = TauCeti.globalDim C :=
  endAlgEquivOfSimple_smul_id (End.of (TauCeti.globalDim C))

/-- `globalDimScalar k C` is nonzero if and only if `TauCeti.globalDim C` is nonzero. -/
theorem globalDimScalar_ne_zero_iff : globalDimScalar k C ≠ 0 ↔ TauCeti.globalDim C ≠ 0 :=
  ⟨fun h hz ↦ h (by rw [globalDimScalar_def, hz, End.of_zero, map_zero]),
   fun h hz ↦ h (by rw [← globalDimScalar_smul_id k C, hz, zero_smul])⟩

end GlobalDimScalar

section MaschkeComponent

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategory C] [Simple (𝟙_ C)]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The component `(S.repr ⊗ Z.1 ⊗ S.reprᘁ) ⟶ Z.1` of the unnormalized Maschke retraction. -/
def maschkeRetractionComponent (Z : Center C) (S : SimpleClasses C) :
    S.repr ⊗ Z.1 ⊗ S.reprᘁ ⟶ Z.1 :=
  endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) •
    ((α_ S.repr Z.1 S.reprᘁ).inv ≫ (Z.2.β S.repr).inv ▷ S.reprᘁ ≫
      (α_ Z.1 S.repr S.reprᘁ).hom ≫
      Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ≫
      (ρ_ Z.1).hom)

/-- Defining formula for `maschkeRetractionComponent`. -/
theorem maschkeRetractionComponent_def (Z : Center C) (S : SimpleClasses C) :
    maschkeRetractionComponent k Z S =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) •
        ((α_ S.repr Z.1 S.reprᘁ).inv ≫ (Z.2.β S.repr).inv ▷ S.reprᘁ ≫
          (α_ Z.1 S.repr S.reprᘁ).hom ≫
          Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ≫
          (ρ_ Z.1).hom) :=
  (rfl)

/-- The underlying morphism `inductionObj Z.1 ⟶ Z.1` of the unnormalized Maschke retraction. -/
def maschkeRetractionAuxHom [Fintype (SimpleClasses C)] (Z : Center C) :
    inductionObj Z.1 ⟶ Z.1 :=
  biproduct.desc fun S ↦ maschkeRetractionComponent k Z S

/-- Precomposing `maschkeRetractionAuxHom k Z` with summand inclusion `S` recovers
`maschkeRetractionComponent k Z S`. -/
@[reassoc (attr := simp)]
theorem ι_comp_maschkeRetractionAuxHom [Fintype (SimpleClasses C)] (Z : Center C)
    (S : SimpleClasses C) :
    biproduct.ι (inductionSummand Z.1) S ≫ maschkeRetractionAuxHom k Z =
      maschkeRetractionComponent k Z S :=
  biproduct.ι_desc _ S

end MaschkeComponent

section MaschkeMates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

private theorem rightTrace_rightDual_eq {T : C} (h : Tᘁ ⟶ Tᘁ) :
    TauCeti.rightTrace h =
      @ExactPairing.coevaluation C _ _ Tᘁ T (pivotalExactPairing T) ≫ h ▷ T ≫ ε_ T Tᘁ := by
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, pivotalExactPairing_coevaluation]
  calc
    _ = η_ (Tᘁ : C) ((Tᘁ : C)ᘁ : C) ≫
          Tᘁ ◁ ((pivotalIsoApp T).inv ≫ (pivotalIsoApp T).hom) ≫ h ▷ ((Tᘁ : C)ᘁ : C) ≫
          (pivotalIsoApp Tᘁ).hom ▷ ((Tᘁ : C)ᘁ : C) ≫
          ε_ ((Tᘁ : C)ᘁ : C) (((Tᘁ : C)ᘁ : C)ᘁ : C) := by
      simp only [Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    _ = η_ (Tᘁ : C) ((Tᘁ : C)ᘁ : C) ≫ Tᘁ ◁ (pivotalIsoApp T).inv ≫
          (Tᘁ ◁ (pivotalIsoApp T).hom ≫ (h ≫ (pivotalIsoApp Tᘁ).hom) ▷ ((Tᘁ : C)ᘁ : C)) ≫
          ε_ ((Tᘁ : C)ᘁ : C) (((Tᘁ : C)ᘁ : C)ᘁ : C) := by
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = η_ (Tᘁ : C) ((Tᘁ : C)ᘁ : C) ≫ Tᘁ ◁ (pivotalIsoApp T).inv ≫
          (h ≫ (pivotalIsoApp Tᘁ).hom) ▷ T ≫ (((Tᘁ : C)ᘁ : C)ᘁ : C) ◁ (pivotalIsoApp T).hom ≫
          ε_ ((Tᘁ : C)ᘁ : C) (((Tᘁ : C)ᘁ : C)ᘁ : C) := by
      rw [whisker_exchange]; simp only [Category.assoc]
    _ = η_ (Tᘁ : C) ((Tᘁ : C)ᘁ : C) ≫ Tᘁ ◁ (pivotalIsoApp T).inv ≫
          h ▷ T ≫ ((pivotalIsoApp Tᘁ).hom ⊗ₘ (pivotalIsoApp T).hom) ≫
          ε_ ((Tᘁ : C)ᘁ : C) (((Tᘁ : C)ᘁ : C)ᘁ : C) := by
      rw [tensorHom_def, comp_whiskerRight_assoc, Category.assoc]
    _ = _ := by rw [pivotalIsoApp_tensorHom_comp_evaluation]; simp only [Category.assoc]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

private def maschkeDualMate (Y S T : C) : (S ⟶ Y ⊗ T) ≃ₗ[k] (Tᘁ ⟶ Sᘁ ⊗ Y) :=
  let _ : ExactPairing Tᘁ T := pivotalExactPairing T
  let _ : ExactPairing Sᘁ S := pivotalExactPairing S
  (tensorRightHomLinearEquiv k S Tᘁ T Y).symm.trans (tensorLeftHomLinearEquiv k Tᘁ Sᘁ S Y)

private theorem whiskerLeft_maschkeDualMate_comp_pivotalEvaluation (Y S T : C) (f : S ⟶ Y ⊗ T) :
    S ◁ maschkeDualMate k Y S T f ≫ (α_ S Sᘁ Y).inv ≫
        @ExactPairing.evaluation C _ _ Sᘁ S (pivotalExactPairing S) ▷ Y ≫ (λ_ Y).hom =
      f ▷ Tᘁ ≫ (α_ Y T Tᘁ).hom ≫
        Y ◁ @ExactPairing.evaluation C _ _ Tᘁ T (pivotalExactPairing T) ≫ (ρ_ Y).hom := by
  let _ : ExactPairing Tᘁ T := pivotalExactPairing T
  let _ : ExactPairing Sᘁ S := pivotalExactPairing S
  have h := (tensorLeftHomLinearEquiv k Tᘁ Sᘁ S Y).symm_apply_apply
    ((tensorRightHomLinearEquiv k S Tᘁ T Y).symm f)
  simpa only [maschkeDualMate, LinearEquiv.trans_apply, tensorLeftHomLinearEquiv_symm_apply,
    tensorRightHomLinearEquiv_symm_apply, tensorLeftHomEquiv, tensorRightHomEquiv,
    Equiv.coe_fn_symm_mk] using h

@[reassoc]
private theorem pivotalCoevaluation_comp_maschkeDualMate (Y S T : C) (f : S ⟶ Y ⊗ T) :
    @ExactPairing.coevaluation C _ _ Tᘁ T (pivotalExactPairing T) ≫
        maschkeDualMate k Y S T f ▷ T =
      @ExactPairing.coevaluation C _ _ Sᘁ S (pivotalExactPairing S) ≫
        Sᘁ ◁ f ≫ (α_ Sᘁ Y T).inv := by
  let _ : ExactPairing Tᘁ T := pivotalExactPairing T
  let _ : ExactPairing Sᘁ S := pivotalExactPairing S
  simp only [maschkeDualMate, LinearEquiv.trans_apply, tensorLeftHomLinearEquiv_apply,
    tensorRightHomLinearEquiv_symm_apply, tensorLeftHomEquiv, tensorRightHomEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Tᘁ T ≫ ((η_ Sᘁ S ≫ Sᘁ ◁ f) ▷ (Tᘁ ⊗ T))) ⊗≫
          Sᘁ ◁ Y ◁ ε_ Tᘁ T ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ Sᘁ S ≫ Sᘁ ◁ f) ⊗≫
          Sᘁ ◁ Y ◁ (T ◁ η_ Tᘁ T ⊗≫ ε_ Tᘁ T ▷ T) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

private theorem rightTrace_maschkeDualMate_comp_inductionMate (Y S T : C)
    (f : S ⟶ Y ⊗ T) (g : Y ⊗ T ⟶ S) :
    TauCeti.rightTrace (maschkeDualMate k Y S T f ≫ inductionMate k Y g) =
      TauCeti.leftTrace (f ≫ g) := by
  rw [rightTrace_rightDual_eq, comp_whiskerRight_assoc,
    pivotalCoevaluation_comp_maschkeDualMate_assoc,
    inductionMate_whiskerRight_evaluation, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, TauCeti.leftTrace_def]

private theorem inductionTerm_comp_rawMaschke (Z : Center C) (Y : C) (S T : SimpleClasses C)
    (g : Y ⊗ T.repr ⟶ S.repr) (f : S.repr ⟶ Y ⊗ T.repr) :
    inductionTerm k Z.1 g f ≫
        Y ◁ ((α_ T.repr Z.1 T.reprᘁ).inv ≫ (Z.2.β T.repr).inv ▷ T.reprᘁ ≫
          (α_ Z.1 T.repr T.reprᘁ).hom ≫
          Z.1 ◁ @ExactPairing.evaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ≫
          (ρ_ Z.1).hom) =
      𝟙 _ ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫
        Z.1 ◁ S.repr ◁ (inductionMate k Y g ≫ maschkeDualMate k Y S.repr T.repr f) ⊗≫
        Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ▷ Y ⊗≫
        (Z.2.β Y).hom ⊗≫ 𝟙 _ := by
  rw [inductionTerm_apply]
  have hβ : Y ◁ (Z.2.β T.repr).inv =
      (α_ Y T.repr Z.1).inv ≫ (Z.2.β (Y ⊗ T.repr)).inv ≫ (α_ Z.1 Y T.repr).inv ≫
        (Z.2.β Y).hom ▷ T.repr ≫ (α_ Y Z.1 T.repr).hom := by
    rw [Z.2.monoidal_inv Y T.repr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      Category.comp_id]
  have hnat : f ▷ Z.1 ≫ (Z.2.β (Y ⊗ T.repr)).inv = (Z.2.β S.repr).inv ≫ Z.1 ◁ f :=
    Z.2.naturality_inv f
  have hmate := whiskerLeft_maschkeDualMate_comp_pivotalEvaluation k Y S.repr T.repr f
  calc
    _ = 𝟙 _ ⊗≫ f ▷ Z.1 ▷ S.reprᘁ ▷ Y ⊗≫ (Y ⊗ T.repr ⊗ Z.1) ◁ inductionMate k Y g ⊗≫
          (Y ◁ (Z.2.β T.repr).inv) ▷ T.reprᘁ ⊗≫
          Y ◁ Z.1 ◁ @ExactPairing.evaluation C _ _ T.reprᘁ T.repr
            (pivotalExactPairing T.repr) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ Z.1 ≫ (Z.2.β (Y ⊗ T.repr)).inv) ▷ (S.reprᘁ ⊗ Y) ⊗≫
          (Z.1 ⊗ Y ⊗ T.repr) ◁ inductionMate k Y g ⊗≫
          ((Z.2.β Y).hom ▷ (T.repr ⊗ T.reprᘁ) ≫
            (Y ⊗ Z.1) ◁ @ExactPairing.evaluation C _ _ T.reprᘁ T.repr
              (pivotalExactPairing T.repr)) ⊗≫ 𝟙 _ := by
      rw [hβ]
      calc _ = 𝟙 _ ⊗≫ f ▷ Z.1 ▷ (S.reprᘁ ⊗ Y) ⊗≫
              (((Y ⊗ T.repr) ⊗ Z.1) ◁ inductionMate k Y g ≫ (Z.2.β (Y ⊗ T.repr)).inv ▷ T.reprᘁ) ⊗≫
              (Z.2.β Y).hom ▷ (T.repr ⊗ T.reprᘁ) ⊗≫
              (Y ⊗ Z.1) ◁ @ExactPairing.evaluation C _ _ T.reprᘁ T.repr
                (pivotalExactPairing T.repr) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫
          Z.1 ◁ (f ▷ (S.reprᘁ ⊗ Y) ≫ (Y ⊗ T.repr) ◁ inductionMate k Y g) ⊗≫
          Z.1 ◁ Y ◁ @ExactPairing.evaluation C _ _ T.reprᘁ T.repr
            (pivotalExactPairing T.repr) ⊗≫ (Z.2.β Y).hom ⊗≫ 𝟙 _ := by
      rw [hnat, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫ Z.1 ◁ S.repr ◁ inductionMate k Y g ⊗≫
          Z.1 ◁ (f ▷ T.reprᘁ ≫ (α_ Y T.repr T.reprᘁ).hom ≫
            Y ◁ @ExactPairing.evaluation C _ _ T.reprᘁ T.repr (pivotalExactPairing T.repr) ≫
            (ρ_ Y).hom) ⊗≫ (Z.2.β Y).hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← hmate]; monoidal

end MaschkeMates

section MaschkeHelpers

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)]

private def simpleClassesRightDualEquiv : SimpleClasses C ≃ SimpleClasses C where
  toFun S := SimpleClasses.classOf S.reprᘁ
  invFun S := SimpleClasses.classOf S.reprᘁ
  left_inv S := (SimpleClasses.eq_iff_nonempty_iso _ _).2
    ⟨SimpleClasses.classOfReprIso (SimpleClasses.classOf S.reprᘁ).reprᘁ ≪≫
      rightDualIso (RightRigidCategory.rightDual _).exact
        (exactPairingCongrLeft (SimpleClasses.classOfReprIso S.reprᘁ)) ≪≫
      (pivotalIsoApp S.repr).symm⟩
  right_inv S := (SimpleClasses.eq_iff_nonempty_iso _ _).2
    ⟨SimpleClasses.classOfReprIso (SimpleClasses.classOf S.reprᘁ).reprᘁ ≪≫
      rightDualIso (RightRigidCategory.rightDual _).exact
        (exactPairingCongrLeft (SimpleClasses.classOfReprIso S.reprᘁ)) ≪≫
      (pivotalIsoApp S.repr).symm⟩

variable [Fintype (SimpleClasses C)]

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem sum_leftDim_inductionMate_comp_maschkeDualMate (Y : C) (S : SimpleClasses C) :
    ∑ T : SimpleClasses C,
        endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim T.repr)) •
          ∑ i, inductionMate k Y ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i) ≫
            maschkeDualMate k Y S.repr T.repr (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i) =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) • 𝟙 (S.reprᘁ ⊗ Y) := by
  classical
  let dL (X : C) : k := endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim X))
  have hdL_ne (X : C) [Simple X] : dL X ≠ 0 := fun h ↦ by
    have h1 : dL X • 𝟙 (𝟙_ C) = TauCeti.leftDim X :=
      endAlgEquivOfSimple_smul_id (k := k) (End.of (TauCeti.leftDim X))
    rw [h, zero_smul] at h1
    exact TauCeti.leftDim_ne_zero_of_simple k X h1.symm
  let φ := simpleClassesRightDualEquiv (C := C)
  have hiso (R : SimpleClasses C) : R.repr ≅ (φ R).reprᘁ :=
    (eqToIso (congrArg SimpleClasses.repr (φ.right_inv R))).symm ≪≫
      SimpleClasses.classOfReprIso (φ R).reprᘁ
  let c (R : SimpleClasses C) :=
    (Module.finBasis k (S.repr ⟶ Y ⊗ (φ R).repr)).map
      ((maschkeDualMate k Y S.repr (φ R).repr).trans
        (Linear.homCongr k (hiso R).symm (Iso.refl (S.reprᘁ ⊗ Y))))
  have hc_apply (R : SimpleClasses C) (i) : c R i = (hiso R).hom ≫
      maschkeDualMate k Y S.repr (φ R).repr (Module.finBasis k (S.repr ⟶ Y ⊗ (φ R).repr) i) := by
    simp [c, Linear.homCongr_apply]
  have hc_dual (R : SimpleClasses C) (j) :
      (c R).homDual j = (dL (φ R).repr * (dL S.repr)⁻¹) •
        (inductionMate k Y ((Module.finBasis k (S.repr ⟶ Y ⊗ (φ R).repr)).homDual j) ≫
          (hiso R).inv) := by
    symm; rw [(c R).eq_homDual_iff]; intro i
    rw [hc_apply, Linear.comp_smul, Category.assoc]
    let b := Module.finBasis k (S.repr ⟶ Y ⊗ (φ R).repr)
    have htr := rightTrace_maschkeDualMate_comp_inductionMate k Y S.repr (φ R).repr
      (b i) (b.homDual j)
    rw [Basis.apply_comp_homDual] at htr
    obtain ⟨α, hα⟩ := endomorphism_simple_eq_smul_id k
      (maschkeDualMate k Y S.repr (φ R).repr (b i) ≫ inductionMate k Y (b.homDual j))
    rw [← hα, TauCeti.rightTrace_smul, TauCeti.rightTrace_id, TauCeti.rightDim_rightDual] at htr
    have hα_val : α * dL (φ R).repr = (if i = j then 1 else 0) * dL S.repr := by
      have h1 := congrArg (fun m ↦ endAlgEquivOfSimple k (𝟙_ C) (End.of m)) htr
      split_ifs at h1 ⊢ <;> simpa [dL] using h1
    have hα_eq : α = (if i = j then 1 else 0) * dL S.repr * (dL (φ R).repr)⁻¹ := by
      rw [← hα_val, mul_assoc, mul_inv_cancel₀ (hdL_ne _), mul_one]
    have hscalar : (dL (φ R).repr * (dL S.repr)⁻¹) * α = if i = j then 1 else 0 := by
      rw [hα_eq]
      have h1 : dL (φ R).repr ≠ 0 := hdL_ne _
      have h2 : dL S.repr ≠ 0 := hdL_ne _
      field_simp
    calc
      (dL (φ R).repr * (dL S.repr)⁻¹) • ((hiso R).hom ≫
            maschkeDualMate k Y S.repr (φ R).repr (b i) ≫
            inductionMate k Y (b.homDual j) ≫ (hiso R).inv)
        = (dL (φ R).repr * (dL S.repr)⁻¹) • ((hiso R).hom ≫ (α • 𝟙 _) ≫ (hiso R).inv) := by
          rw [← Category.assoc (maschkeDualMate k Y S.repr (φ R).repr (b i)), ← hα]
      _ = ((dL (φ R).repr * (dL S.repr)⁻¹) * α) • 𝟙 R.repr := by
          simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
      _ = if i = j then 𝟙 R.repr else 0 := by rw [hscalar]; split_ifs <;> simp
  have hcomp := sum_sum_homDual_comp_eq_id (S.reprᘁ ⊗ Y) c
  have hrew : ∑ R : SimpleClasses C, ∑ i, (c R).homDual i ≫ c R i =
      (dL S.repr)⁻¹ • ∑ T : SimpleClasses C, dL T.repr •
        ∑ i, inductionMate k Y ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i) ≫
          maschkeDualMate k Y S.repr T.repr (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i) := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv φ _ _ fun R ↦ ?_
    rw [smul_smul, mul_comm (dL S.repr)⁻¹, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc_dual, hc_apply, Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hrew] at hcomp
  have hmul := congrArg (dL S.repr • ·) hcomp
  rw [smul_smul, mul_inv_cancel₀ (hdL_ne S.repr), one_smul] at hmul
  exact hmul

/-- `maschkeRetractionAuxHom k Z` commutes with the half-braidings. -/
theorem maschkeRetractionAuxHom_comm (Z : Center C) (Y : C) :
    maschkeRetractionAuxHom k Z ▷ Y ≫ (Z.2.β Y).hom =
      inductionβHom k Z.1 Y ≫ Y ◁ maschkeRetractionAuxHom k Z := by
  have ext_left {f g : inductionObj Z.1 ⊗ Y ⟶ Y ⊗ Z.1}
      (h : ∀ S, biproduct.ι (inductionSummand Z.1) S ▷ Y ≫ f =
        biproduct.ι (inductionSummand Z.1) S ▷ Y ≫ g) : f = g := by
    have key (φ : inductionObj Z.1 ⊗ Y ⟶ Y ⊗ Z.1) :
        φ = ∑ S, biproduct.π (inductionSummand Z.1) S ▷ Y ≫
          (biproduct.ι (inductionSummand Z.1) S ▷ Y ≫ φ) := by
      calc φ = (∑ S, biproduct.π (inductionSummand Z.1) S ≫
              biproduct.ι (inductionSummand Z.1) S) ▷ Y ≫ φ := by
            simp only [biproduct.total, id_whiskerRight, Category.id_comp]
        _ = _ := by
            simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, Category.assoc]
    rw [key f, key g]; simp only [h]
  refine ext_left fun S ↦ ?_
  rw [← comp_whiskerRight_assoc, ι_comp_maschkeRetractionAuxHom]
  have htot : maschkeRetractionAuxHom k Z =
      ∑ T : SimpleClasses C, biproduct.π (inductionSummand Z.1) T ≫
        maschkeRetractionComponent k Z T := by
    calc maschkeRetractionAuxHom k Z =
            (∑ T, biproduct.π (inductionSummand Z.1) T ≫ biproduct.ι (inductionSummand Z.1) T) ≫
              maschkeRetractionAuxHom k Z := by simp only [biproduct.total, Category.id_comp]
      _ = _ := by simp only [Preadditive.sum_comp, Category.assoc, ι_comp_maschkeRetractionAuxHom]
  rw [htot, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  have hterm (T : SimpleClasses C) :
      biproduct.ι (inductionSummand Z.1) S ▷ Y ≫ inductionβHom k Z.1 Y ≫
          Y ◁ (biproduct.π (inductionSummand Z.1) T ≫ maschkeRetractionComponent k Z T) =
        endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim T.repr)) •
          ∑ i, (𝟙 _ ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫
            Z.1 ◁ S.repr ◁ (inductionMate k Y
              ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i) ≫
              maschkeDualMate k Y S.repr T.repr (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i)) ⊗≫
            Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ▷ Y ⊗≫
            (Z.2.β Y).hom ⊗≫ 𝟙 _) := by
    rw [whiskerLeft_comp, ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc k Z.1 Y S T,
      inductionβComponent_eq k Z.1 Y S T (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)),
      maschkeRetractionComponent_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Preadditive.sum_comp]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ inductionTerm_comp_rawMaschke k Z Y S T _ _
  simp_rw [hterm]
  have hcollapse :
      ∑ T : SimpleClasses C,
          endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim T.repr)) •
            ∑ i, (𝟙 (inductionSummand Z.1 S ⊗ Y) ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫
              Z.1 ◁ S.repr ◁ (inductionMate k Y
                ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i) ≫
                maschkeDualMate k Y S.repr T.repr (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i)) ⊗≫
              Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr
                (pivotalExactPairing S.repr) ▷ Y ⊗≫ (Z.2.β Y).hom ⊗≫ 𝟙 (Y ⊗ Z.1)) =
        𝟙 (inductionSummand Z.1 S ⊗ Y) ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫
          Z.1 ◁ S.repr ◁ (∑ T : SimpleClasses C,
            endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim T.repr)) •
              ∑ i, inductionMate k Y ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i) ≫
                maschkeDualMate k Y S.repr T.repr (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i)) ⊗≫
          Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ▷ Y ⊗≫
          (Z.2.β Y).hom ⊗≫ 𝟙 (Y ⊗ Z.1) := by
    simp only [monoidalComp, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  rw [hcollapse, sum_leftDim_inductionMate_comp_maschkeDualMate, maschkeRetractionComponent_def]
  simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul, Linear.smul_comp]
  congr 1
  change ((α_ S.repr Z.1 S.reprᘁ).inv ≫ (Z.2.β S.repr).inv ▷ S.reprᘁ ≫
      (α_ Z.1 S.repr S.reprᘁ).hom ≫
      Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ≫
      (ρ_ Z.1).hom) ▷ Y ≫ (Z.2.β Y).hom =
    𝟙 (inductionSummand Z.1 S ⊗ Y) ⊗≫ (Z.2.β S.repr).inv ▷ (S.reprᘁ ⊗ Y) ⊗≫
      Z.1 ◁ S.repr ◁ 𝟙 (S.reprᘁ ⊗ Y) ⊗≫
      Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ▷ Y ⊗≫
      (Z.2.β Y).hom ⊗≫ 𝟙 (Y ⊗ Z.1)
  monoidal

/-- The unnormalized Maschke retraction `(induction k C).obj Z.1 ⟶ Z` in `Center C`. -/
def maschkeRetractionAux (Z : Center C) : (induction k C).obj Z.1 ⟶ Z where
  f := maschkeRetractionAuxHom k Z
  comm Y := by simpa using maschkeRetractionAuxHom_comm k Z Y

/-- The underlying morphism of `maschkeRetractionAux k Z` is `maschkeRetractionAuxHom k Z`. -/
@[simp]
theorem maschkeRetractionAux_f (Z : Center C) :
    (maschkeRetractionAux k Z).f = maschkeRetractionAuxHom k Z :=
  (rfl)

/-- Composing the adjunction unit with `maschkeRetractionAux k Z` scales `𝟙 Z` by
`globalDimScalar k C`. -/
theorem unit_comp_maschkeRetractionAux (Z : Center C) :
    (forgetInductionAdj k C).unit.app Z ≫ maschkeRetractionAux k Z =
      globalDimScalar k C • 𝟙 Z := by
  apply Center.ext
  change inductionUnitHom Z ≫ maschkeRetractionAuxHom k Z = globalDimScalar k C • 𝟙 Z.1
  have htot : inductionUnitHom Z ≫ maschkeRetractionAuxHom k Z =
      ∑ S : SimpleClasses C, inductionUnitComponent Z S ≫ maschkeRetractionComponent k Z S := by
    calc inductionUnitHom Z ≫ maschkeRetractionAuxHom k Z
        = inductionUnitHom Z ≫ (∑ S, biproduct.π (inductionSummand Z.1) S ≫
            biproduct.ι (inductionSummand Z.1) S) ≫ maschkeRetractionAuxHom k Z := by
          simp only [biproduct.total, Category.id_comp]
      _ = ∑ S, inductionUnitHom Z ≫
            (biproduct.π (inductionSummand Z.1) S ≫ biproduct.ι (inductionSummand Z.1) S) ≫
            maschkeRetractionAuxHom k Z := by simp only [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = _ := Finset.sum_congr rfl fun S _ ↦ by
          rw [Category.assoc, ι_comp_maschkeRetractionAuxHom, ← Category.assoc,
            inductionUnitHom_comp_π]
  rw [htot]
  have hterm (S : SimpleClasses C) :
      inductionUnitComponent Z S ≫ maschkeRetractionComponent k Z S =
        (endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) *
          endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr))) • 𝟙 Z.1 := by
    rw [inductionUnitComponent_def, maschkeRetractionComponent_def, Linear.comp_smul]
    have hloop :
        (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
          (Z.2.β S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr Z.1 S.reprᘁ).hom ≫
          (α_ S.repr Z.1 S.reprᘁ).inv ≫ (Z.2.β S.repr).inv ▷ S.reprᘁ ≫
          (α_ Z.1 S.repr S.reprᘁ).hom ≫
          Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ≫
          (ρ_ Z.1).hom =
        endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr)) • 𝟙 Z.1 := by
      have hr : η_ S.repr S.reprᘁ ≫
          @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) =
          endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr)) • 𝟙 (𝟙_ C) := by
        rw [endAlgEquivOfSimple_smul_id, ← TauCeti.rightTrace_id, TauCeti.rightTrace_def,
          id_whiskerRight, Category.id_comp]
      calc _ = (ρ_ Z.1).inv ≫ Z.1 ◁ (η_ S.repr S.reprᘁ ≫
              @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)) ≫
              (ρ_ Z.1).hom := by
            simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
              id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
        _ = _ := by
            rw [hr, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
              whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hloop, smul_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  have hgd : TauCeti.globalDim C =
      (∑ S : SimpleClasses C,
        endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) *
          endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr))) • 𝟙 (𝟙_ C) := by
    rw [TauCeti.globalDim_eq_sum_leftDim_comp_rightDim, Finset.sum_smul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hL : endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) • 𝟙 (𝟙_ C) =
        TauCeti.leftDim S.repr := endAlgEquivOfSimple_smul_id (End.of (TauCeti.leftDim S.repr))
    have hR : endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr)) • 𝟙 (𝟙_ C) =
        TauCeti.rightDim S.repr := endAlgEquivOfSimple_smul_id (End.of (TauCeti.rightDim S.repr))
    calc TauCeti.leftDim S.repr ≫ TauCeti.rightDim S.repr
        = (endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) • 𝟙 (𝟙_ C)) ≫
            (endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr)) • 𝟙 (𝟙_ C)) := by
          rw [hL, hR]
      _ = _ := by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [globalDimScalar_def, (endAlgEquivOfSimple_apply_eq_iff _ _).2 hgd]

/-- The normalized Maschke retraction `(induction k C).obj Z.1 ⟶ Z`: `maschkeRetractionAux k Z`
scaled by `(globalDimScalar k C)⁻¹`. When `TauCeti.globalDim C ≠ 0`, this splits the adjunction
unit (`unit_comp_maschkeRetraction`). -/
def maschkeRetraction (Z : Center C) : (induction k C).obj Z.1 ⟶ Z :=
  (globalDimScalar k C)⁻¹ • maschkeRetractionAux k Z

/-- The underlying morphism of `maschkeRetraction k Z`. -/
@[simp]
theorem maschkeRetraction_f (Z : Center C) :
    (maschkeRetraction k Z).f = (globalDimScalar k C)⁻¹ • maschkeRetractionAuxHom k Z :=
  (rfl)

/-- **Maschke splitting**: when `globalDim C ≠ 0`, `maschkeRetraction` is a left inverse to the
adjunction unit `forgetInductionAdj.unit.app Z` in `Center C`. -/
theorem unit_comp_maschkeRetraction (hdim : TauCeti.globalDim C ≠ 0) (Z : Center C) :
    (forgetInductionAdj k C).unit.app Z ≫ maschkeRetraction k Z = 𝟙 Z := by
  have hne : globalDimScalar k C ≠ 0 := (globalDimScalar_ne_zero_iff k C).2 hdim
  apply Center.ext
  have haux : inductionUnitHom Z ≫ maschkeRetractionAuxHom k Z = globalDimScalar k C • 𝟙 Z.1 :=
    congrArg Hom.f (unit_comp_maschkeRetractionAux k Z)
  change inductionUnitHom Z ≫ ((globalDimScalar k C)⁻¹ • maschkeRetractionAuxHom k Z) = 𝟙 Z.1
  rw [Linear.comp_smul, haux, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- When `globalDim C ≠ 0`, every component of the adjunction unit is a split monomorphism in
`Center C`. -/
theorem isSplitMono_inductionUnit_app (hdim : TauCeti.globalDim C ≠ 0) (Z : Center C) :
    IsSplitMono ((forgetInductionAdj k C).unit.app Z) :=
  IsSplitMono.mk' ⟨maschkeRetraction k Z, unit_comp_maschkeRetraction k hdim Z⟩

include k in
/-- **Maschke finite semisimplicity of the Drinfeld center**: if `C` is a pivotal fusion category
over an algebraically closed field `k` with `TauCeti.globalDim C ≠ 0`, then `Center C` is finite
semisimple. -/
theorem isFiniteSemisimpleCategory_of_globalDim_ne_zero (hdim : TauCeti.globalDim C ≠ 0) :
    TauCeti.IsFiniteSemisimpleCategory (Center C) := by
  have _ : ∀ Z : Center C, IsSplitMono ((forgetInductionAdj k C).unit.app Z) :=
    isSplitMono_inductionUnit_app k hdim
  exact TauCeti.IsFiniteSemisimpleCategory.of_natTrans (forget C) (induction k C)
    (forgetInductionAdj k C).unit

include k in
/-- If `C` is a pivotal fusion category over an algebraically closed field `k` with
`TauCeti.globalDim C ≠ 0`, then `Center C` has finitely many simple isomorphism classes. -/
theorem finite_simpleClasses_of_globalDim_ne_zero (hdim : TauCeti.globalDim C ≠ 0) :
    Finite (TauCeti.SimpleClasses (Center C)) := by
  have _ : TauCeti.IsFiniteSemisimpleCategory (Center C) :=
    isFiniteSemisimpleCategory_of_globalDim_ne_zero k hdim
  exact CategoryTheory.Functor.finite_simpleClasses_of_faithful_leftAdjoint (forget C)
    (forgetInductionAdj k C)

include k in
/-- If `C` is a `w'`-locally small pivotal fusion category over an algebraically closed field `k`
with `TauCeti.globalDim C ≠ 0`, then `Center C` is `w'`-essentially small. -/
theorem essentiallySmall_center_of_globalDim_ne_zero [LocallySmall.{w'} C]
    (hdim : TauCeti.globalDim C ≠ 0) :
    EssentiallySmall.{w'} (Center C) := by
  have _ : TauCeti.IsFiniteSemisimpleCategory (Center C) :=
    isFiniteSemisimpleCategory_of_globalDim_ne_zero k hdim
  have _ : Finite (TauCeti.SimpleClasses (Center C)) :=
    finite_simpleClasses_of_globalDim_ne_zero k hdim
  have _ : LocallySmall.{w'} (Center C) := locallySmall_of_faithful (forget C)
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hinj : Function.Injective
      (fun X : Skeleton (Center C) ↦ TauCeti.simpleMultiplicities X.out) := by
    intro X Y hXY
    rw [← Quotient.out_eq X, ← Quotient.out_eq Y]
    exact Quotient.sound ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq X.out Y.out).2 hXY)
  classical
  let _ : Fintype (TauCeti.SimpleClasses (Center C)) := Fintype.ofFinite _
  obtain ⟨e⟩ := Fintype.truncEquivFin (TauCeti.SimpleClasses (Center C))
  have _ : Small.{w'} (TauCeti.SimpleClasses (Center C) →₀ ℕ) :=
    small_of_injective (f := fun m : TauCeti.SimpleClasses (Center C) →₀ ℕ ↦
      fun i : Fin (Fintype.card (TauCeti.SimpleClasses (Center C))) ↦ m (e.symm i)) fun m₁ m₂ h ↦ by
        ext S; simpa using congrFun h (e S)
  exact small_of_injective hinj

end MaschkeHelpers

/-! ### Frobenius–Perron dimensions in `Center C` and pseudo-unitary nonvanishing -/

section CenterFrobeniusPerron

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)]
  [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
  [EssentiallySmall.{w'} (Center C)]

/-- The Frobenius–Perron dimension of an object `Z : Center C` agrees with the Frobenius–Perron
dimension of its underlying object `Z.1` in `C`. -/
theorem frobeniusPerronDim_center_eq_forget (Z : Center C) :
    TauCeti.frobeniusPerronDim.{w'} k Z = TauCeti.frobeniusPerronDim.{w'} k Z.1 := by
  let χ : TauCeti.SplitK0.{w'} (Center C) →+* ℝ :=
    (TauCeti.SplitK0.frobeniusPerronChar.{w'} k C).comp
      (TauCeti.SplitK0.mapRingHom (forget C))
  have hχ : χ = TauCeti.SplitK0.frobeniusPerronChar.{w'} k (Center C) :=
    TauCeti.SplitK0.eq_frobeniusPerronChar.{w'} k fun S ↦ by
      simp only [χ, RingHom.coe_comp, Function.comp_apply, TauCeti.SplitK0.simpleBasis_apply,
        TauCeti.SplitK0.mapRingHom_of, forget_obj, TauCeti.SplitK0.frobeniusPerronChar_of]
      exact TauCeti.frobeniusPerronDim_nonneg.{w'} k S.repr.1
  have hZ := DFunLike.congr_fun hχ (TauCeti.SplitK0.of Z)
  simpa only [χ, RingHom.coe_comp, Function.comp_apply, TauCeti.SplitK0.mapRingHom_of,
    forget_obj, TauCeti.SplitK0.frobeniusPerronChar_of] using hZ.symm

end CenterFrobeniusPerron

section PseudoUnitary

/-- Any complex pivotal pseudo-unitary fusion category has nonzero global dimension, since its
global dimension equals `FPdim C • 𝟙 (𝟙_ C)` with `FPdim C ≥ 1`. -/
theorem globalDim_ne_zero_of_isPseudoUnitary {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]
    [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)] [TauCeti.IsPseudoUnitary.{w'} C] :
    TauCeti.globalDim C ≠ 0 := by
  rw [TauCeti.IsPseudoUnitary.globalDim_eq.{w'}]
  have hpos : (0 : ℝ) < TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    lt_of_lt_of_le zero_lt_one (TauCeti.one_le_frobeniusPerronGlobalDim.{w'} ℂ)
  exact smul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (CategoryTheory.id_ne_zero (𝟙_ C))

end PseudoUnitary

end CategoryTheory.Center
