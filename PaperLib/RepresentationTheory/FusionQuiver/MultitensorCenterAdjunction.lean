module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
import PaperLib.CategoryTheory.Semisimple.Permanence.Prod
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import TauCeti.Algebra.Category.FGModuleCat.Rigid
import TauCeti.Algebra.Category.FGModuleCat.Semisimple

/-!
# Drinfeld Center Induction Adjunction for Multitensor Categories

For any finite semisimple rigid `k`-linear multitensor category `C` over an algebraically closed
field `k` with finitely many simple isomorphism classes (without assuming simplicity of the
monoidal unit `𝟙_ C`), this module constructs the explicit dual-basis counit components
`CategoryTheory.Center.forgetInductionCounitComp` and biproduct counit
`CategoryTheory.Center.forgetInductionCounit` of the right adjunction
`CategoryTheory.Center.forgetInductionAdjunction k C : Center.forget C ⊣ Center.induction k C`
from `TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction`.

We prove that the counit `(forgetInductionAdjunction k C).counit` agrees with the explicit
dual-basis biproduct counit `forgetInductionCounit k C`
(`forgetInductionAdjunction_counit_eq`, `forgetInductionAdjunction_ι_counit_app`), prove that it
collapses to the single unit-class summand whenever `[Simple (𝟙_ C)]` holds
(`forgetInductionCounitComp_eq_zero_of_ne`, `forgetInductionAdjunction_counit_app_eq_of_simple`),
and exhibit a concrete non-simple-unit multitensor witness on
`FGModuleCat.{0} ℂ × FGModuleCat.{0} ℂ`.

## Main declarations

* `CategoryTheory.Center.forgetInductionCounitComp`,
  `CategoryTheory.Center.forgetInductionCounitApp`,
  `CategoryTheory.Center.ι_forgetInductionCounitApp`,
  `CategoryTheory.Center.forgetInductionCounit`,
  `CategoryTheory.Center.forgetInductionCounit_app`: explicit dual-basis simple-summand and
  biproduct counit of `Center.forget C ⊣ Center.induction k C` without assuming `[Simple (𝟙_ C)]`.
* `CategoryTheory.Center.forgetInductionAdjunction_ι_counit_app`,
  `CategoryTheory.Center.forgetInductionAdjunction_counit_app_eq`,
  `CategoryTheory.Center.forgetInductionAdjunction_counit_eq`: identification of the counit of
  `CategoryTheory.Center.forgetInductionAdjunction` with the dual-basis biproduct counit.
* `CategoryTheory.Center.forgetInductionCounitComp_eq_zero_of_ne`,
  `CategoryTheory.Center.forgetInductionAdjunction_counit_app_eq_of_simple`: collapse of the
  multitensor counit to the tensor-unit summand in the fusion case `[Simple (𝟙_ C)]`.
* `CategoryTheory.Center.exists_nonSimpleUnit_multitensor_forgetInductionAdjunction`: concrete
  multitensor witness on `FGModuleCat.{0} ℂ × FGModuleCat.{0} ℂ` with non-simple monoidal unit.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti

universe w v u

namespace CategoryTheory.Center

/-! ## Section 1: Explicit Dual-Basis Counit for the Multitensor Center Adjunction -/

section ForgetInductionAdjunction

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
private lemma rightAdjointMate_comp_rightDualUnitIso_hom {A : C} (g : 𝟙_ C ⟶ A) :
    @rightAdjointMate C _ _ (𝟙_ C) A (RightRigidCategory.rightDual (𝟙_ C)) _ g ≫
        (rightDualUnitIso C).hom =
      (ρ_ Aᘁ).inv ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ := by
  let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  dsimp only [rightAdjointMate]
  have hcoev :
      @ExactPairing.coevaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
        𝟙_ C ◁ (rightDualUnitIso C).hom = (ρ_ (𝟙_ C)).inv :=
    coevaluation_comp_whiskerLeft_rightDualUnitIso_hom C
  have hexch :
      ((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) ▷ (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≫
        𝟙_ C ◁ (rightDualUnitIso C).hom =
      (Aᘁ ⊗ 𝟙_ C) ◁ (rightDualUnitIso C).hom ≫ ((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) ▷ 𝟙_ C :=
    (whisker_exchange ((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) (rightDualUnitIso C).hom).symm
  calc
    _ = (ρ_ Aᘁ).inv ≫
          (Aᘁ : C) ◁ (@ExactPairing.coevaluation C _ _ (𝟙_ C) _
            (RightRigidCategory.rightDual (𝟙_ C)).exact) ≫
          (α_ Aᘁ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual).inv ≫
          (((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) ▷ (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≫
            𝟙_ C ◁ (rightDualUnitIso C).hom) ≫
          (λ_ (𝟙_ C)).hom := by
        simp only [comp_whiskerRight, Category.assoc, leftUnitor_naturality,
          associator_inv_naturality_middle_assoc]
    _ = (ρ_ Aᘁ).inv ≫
          (Aᘁ : C) ◁ (@ExactPairing.coevaluation C _ _ (𝟙_ C) _
            (RightRigidCategory.rightDual (𝟙_ C)).exact ≫ 𝟙_ C ◁ (rightDualUnitIso C).hom) ≫
          (α_ Aᘁ (𝟙_ C) (𝟙_ C)).inv ≫
          ((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) ▷ 𝟙_ C ≫
          (λ_ (𝟙_ C)).hom := by
        rw [hexch]
        simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
    _ = (ρ_ Aᘁ).inv ≫ (Aᘁ : C) ◁ (ρ_ (𝟙_ C)).inv ≫ (α_ Aᘁ (𝟙_ C) (𝟙_ C)).inv ≫
          ((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
        rw [hcoev]
    _ = _ := by
        simp only [comp_whiskerRight, Category.assoc]
        monoidal

section WithFintype

variable [LeftRigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- The `S`-summand component `S.repr ⊗ X ⊗ S.reprᘁ ⟶ X` of the counit of
`Center.forget C ⊣ Center.induction k C` in a multitensor category, defined by summing over a dual
basis of `S.repr ⟶ 𝟙_ C`. -/
def forgetInductionCounitComp (X : C) (S : SimpleClasses C) :
    S.repr ⊗ X ⊗ S.reprᘁ ⟶ X :=
  let _ := Classical.decEq (Basis.ofVectorSpaceIndex k (S.repr ⟶ 𝟙_ C))
  let b := Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)
  ∑ i, (b i ▷ (X ⊗ S.reprᘁ)) ≫ (λ_ (X ⊗ S.reprᘁ)).hom ≫
    X ◁ ((ρ_ S.reprᘁ).inv ≫ (S.reprᘁ : C) ◁ b.homDual i ≫ ε_ S.repr S.reprᘁ) ≫ (ρ_ X).hom

omit [LeftRigidCategory C] in
private lemma forgetInductionCounitComp_eq (X : C) (S : SimpleClasses C)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k (S.repr ⟶ 𝟙_ C)) :
    forgetInductionCounitComp k X S =
      ∑ i, (b i ▷ (X ⊗ S.reprᘁ)) ≫ (λ_ (X ⊗ S.reprᘁ)).hom ≫
        X ◁ ((ρ_ S.reprᘁ).inv ≫ (S.reprᘁ : C) ◁ b.homDual i ≫ ε_ S.repr S.reprᘁ) ≫
          (ρ_ X).hom := by
  let β : (𝟙_ C ⟶ S.repr) →ₗ[k] (S.repr ⟶ 𝟙_ C) →ₗ[k] (S.repr ⊗ X ⊗ S.reprᘁ ⟶ X) :=
    LinearMap.mk₂ k (fun g f ↦
      (f ▷ (X ⊗ S.reprᘁ)) ≫ (λ_ (X ⊗ S.reprᘁ)).hom ≫
        X ◁ ((ρ_ S.reprᘁ).inv ≫ (S.reprᘁ : C) ◁ g ≫ ε_ S.repr S.reprᘁ) ≫ (ρ_ X).hom)
      (fun g₁ g₂ f ↦ by simp [Preadditive.add_comp, Preadditive.comp_add])
      (fun c g f ↦ by simp)
      (fun g f₁ f₂ ↦ by simp [Preadditive.add_comp, Preadditive.comp_add])
      (fun c g f ↦ by simp)
  let _ := Classical.decEq (Basis.ofVectorSpaceIndex k (S.repr ⟶ 𝟙_ C))
  exact Module.Basis.sum_homDual_eq (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)) b β

omit [LeftRigidCategory C] in
/-- When `𝟙_ C` is simple, every non-unit summand component of `forgetInductionCounitComp`
vanishes by Schur orthogonality. -/
theorem forgetInductionCounitComp_eq_zero_of_ne [Simple (𝟙_ C)] (X : C) {S : SimpleClasses C}
    (hS : S ≠ SimpleClasses.classOf (𝟙_ C)) :
    forgetInductionCounitComp k X S = 0 := by
  classical
  rw [forgetInductionCounitComp_eq k X S (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C) i = 0 := by
    by_contra hne
    exact hS ((SimpleClasses.classOf_repr S).symm.trans
      (SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨_, hne⟩))
  simp [h0]

variable [Fintype (SimpleClasses C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The counit morphism `inductionObj X ⟶ X` of `Center.forget C ⊣ Center.induction k C` in a
multitensor category. -/
def forgetInductionCounitApp (X : C) : inductionObj X ⟶ X :=
  biproduct.desc fun S ↦ forgetInductionCounitComp k X S

omit [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C] in
/-- Precomposing `forgetInductionCounitApp` with the `S`-summand inclusion recovers
`forgetInductionCounitComp`. -/
@[simp]
theorem ι_forgetInductionCounitApp (X : C) (S : SimpleClasses C) :
    biproduct.ι (inductionSummand X) S ≫ forgetInductionCounitApp k X =
      forgetInductionCounitComp k X S := by
  rw [forgetInductionCounitApp, biproduct.ι_desc]

variable (C) in
/-- The counit natural transformation `induction k C ⋙ forget C ⟶ 𝟭 C` in a multitensor
category. -/
def forgetInductionCounit : induction k C ⋙ forget C ⟶ 𝟭 C where
  app X := forgetInductionCounitApp k X
  naturality X X' f := by
    classical
    refine biproduct.hom_ext' _ _ fun S ↦ ?_
    change biproduct.ι (inductionSummand X) S ≫
        biproduct.map (fun U ↦ U.repr ◁ f ▷ U.reprᘁ) ≫
        (biproduct.desc fun U ↦ forgetInductionCounitComp k X' U) =
      biproduct.ι (inductionSummand X) S ≫
        (biproduct.desc fun U ↦ forgetInductionCounitComp k X U) ≫ f
    simp only [biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc]
    rw [forgetInductionCounitComp_eq k X' S (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)),
      forgetInductionCounitComp_eq k X S (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)),
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw1 := whisker_exchange (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C) i) (f ▷ S.reprᘁ)
    have hw2 := whisker_exchange f ((ρ_ S.reprᘁ).inv ≫
      (S.reprᘁ : C) ◁ (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)).homDual i ≫
      ε_ S.repr S.reprᘁ)
    calc
      _ = 𝟙 _ ⊗≫ (S.repr ◁ (f ▷ S.reprᘁ) ≫
            Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C) i ▷ (X' ⊗ S.reprᘁ)) ⊗≫
            X' ◁ ((ρ_ S.reprᘁ).inv ≫
              (S.reprᘁ : C) ◁ (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)).homDual i ≫
              ε_ S.repr S.reprᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C) i ▷ (X ⊗ S.reprᘁ) ⊗≫
            (f ▷ S.reprᘁ ≫ X' ◁ ((ρ_ S.reprᘁ).inv ≫
              (S.reprᘁ : C) ◁ (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)).homDual i ≫
              ε_ S.repr S.reprᘁ)) ⊗≫ 𝟙 _ := by rw [hw1]; monoidal
      _ = _ := by rw [← hw2]; monoidal

/-- Component of `forgetInductionCounit` at `X`. -/
@[simp]
theorem forgetInductionCounit_app (X : C) :
    (forgetInductionCounit k C).app X = forgetInductionCounitApp k X := by
  rw [forgetInductionCounit]

/-- Injection of the `S`-summand into the counit of `forgetInductionAdjunction` recovers the
explicit dual-basis component `forgetInductionCounitComp`. -/
theorem forgetInductionAdjunction_ι_counit_app (X : C) (S : SimpleClasses C) :
    biproduct.ι (inductionSummand X) S ≫
      (forgetInductionAdjunction k C).counit.app X = forgetInductionCounitComp k X S := by
  classical
  rw [forgetInductionAdjunction_counit_app,
    ι_comp_inductionEndπ_assoc k X (𝟙_ C) S (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)),
    forgetInductionCounitComp_eq k X S (Basis.ofVectorSpace k (S.repr ⟶ 𝟙_ C)),
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Category.assoc]
  rw [leftUnitor_naturality_assoc, ← whiskerLeft_comp_assoc,
    rightAdjointMate_comp_rightDualUnitIso_hom]

/-- Componentwise agreement between the counit of `forgetInductionAdjunction` and the explicit
dual-basis biproduct counit `forgetInductionCounitApp`. -/
theorem forgetInductionAdjunction_counit_app_eq (X : C) :
    (forgetInductionAdjunction k C).counit.app X = forgetInductionCounitApp k X := by
  refine biproduct.hom_ext' _ _ fun S ↦ ?_
  exact (forgetInductionAdjunction_ι_counit_app k X S).trans
    (ι_forgetInductionCounitApp k X S).symm

/-- The counit natural transformation of `forgetInductionAdjunction` agrees with the explicit
dual-basis biproduct counit `forgetInductionCounit`. -/
theorem forgetInductionAdjunction_counit_eq :
    (forgetInductionAdjunction k C).counit = forgetInductionCounit k C := by
  ext X
  exact forgetInductionAdjunction_counit_app_eq k X

/-- When `𝟙_ C` is simple (the fusion case), the counit of `forgetInductionAdjunction` collapses to
the projection onto the tensor-unit simple class followed by its dual-basis component. -/
theorem forgetInductionAdjunction_counit_app_eq_of_simple [Simple (𝟙_ C)] (X : C) :
    (forgetInductionAdjunction k C).counit.app X =
      biproduct.π (inductionSummand X) (SimpleClasses.classOf (𝟙_ C)) ≫
        forgetInductionCounitComp k X (SimpleClasses.classOf (𝟙_ C)) := by
  refine biproduct.hom_ext' _ _ fun S ↦ ?_
  rw [forgetInductionAdjunction_ι_counit_app]
  by_cases hS : S = SimpleClasses.classOf (𝟙_ C)
  · subst hS
    rw [biproduct.ι_π_self_assoc]
  · rw [biproduct.ι_π_ne_assoc _ hS, zero_comp, forgetInductionCounitComp_eq_zero_of_ne k X hS]

end WithFintype

end ForgetInductionAdjunction

/-! ## Section 2: Concrete Non-Simple-Unit Multitensor Witness -/

section NonSimpleUnitWitness

private abbrev FinModPair := FGModuleCat.{0} ℂ × FGModuleCat.{0} ℂ

/-- Concrete multitensor witness: on `C = FGModuleCat.{0} ℂ × FGModuleCat.{0} ℂ`, the monoidal
unit `(ℂ, ℂ)` is not simple, yet `Center.forget C ⊣ Center.induction ℂ C` exists via
`forgetInductionAdjunction ℂ C`. -/
theorem exists_nonSimpleUnit_multitensor_forgetInductionAdjunction :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
      (_ : RigidCategory C) (_ : IsFiniteSemisimpleCategory C)
      (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
      (_ : Fintype (SimpleClasses C)),
      ¬ Simple (𝟙_ C) ∧ Nonempty (Center.forget C ⊣ Center.induction ℂ C) := by
  let _ : MonoidalCategoryStruct FinModPair :=
    { tensorObj := fun X Y ↦ (X.1 ⊗ Y.1, X.2 ⊗ Y.2)
      whiskerLeft := fun X {_ _} f ↦ (X.1 ◁ f.1, X.2 ◁ f.2)
      whiskerRight := fun f Y ↦ (f.1 ▷ Y.1, f.2 ▷ Y.2)
      tensorHom := fun f g ↦ (f.1 ⊗ₘ g.1, f.2 ⊗ₘ g.2)
      tensorUnit := (𝟙_ (FGModuleCat.{0} ℂ), 𝟙_ (FGModuleCat.{0} ℂ))
      associator := fun X Y Z ↦ Iso.prod (α_ X.1 Y.1 Z.1) (α_ X.2 Y.2 Z.2)
      leftUnitor := fun X ↦ Iso.prod (λ_ X.1) (λ_ X.2)
      rightUnitor := fun X ↦ Iso.prod (ρ_ X.1) (ρ_ X.2) }
  let _ : MonoidalCategory FinModPair :=
    { tensorHom_def := fun f g ↦ Prod.hom_ext (tensorHom_def f.1 g.1) (tensorHom_def f.2 g.2)
      id_tensorHom_id := fun X Y ↦ Prod.hom_ext (id_tensorHom_id X.1 Y.1) (id_tensorHom_id X.2 Y.2)
      tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
        Prod.hom_ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
          (tensorHom_comp_tensorHom f₁.2 f₂.2 g₁.2 g₂.2)
      whiskerLeft_id := fun X Y ↦ Prod.hom_ext (whiskerLeft_id X.1 Y.1) (whiskerLeft_id X.2 Y.2)
      id_whiskerRight := fun X Y ↦ Prod.hom_ext (id_whiskerRight X.1 Y.1) (id_whiskerRight X.2 Y.2)
      associator_naturality := fun f₁ f₂ f₃ ↦
        Prod.hom_ext (associator_naturality f₁.1 f₂.1 f₃.1)
          (associator_naturality f₁.2 f₂.2 f₃.2)
      leftUnitor_naturality := fun f ↦
        Prod.hom_ext (leftUnitor_naturality f.1) (leftUnitor_naturality f.2)
      rightUnitor_naturality := fun f ↦
        Prod.hom_ext (rightUnitor_naturality f.1) (rightUnitor_naturality f.2)
      pentagon := fun W X Y Z ↦
        Prod.hom_ext (pentagon W.1 X.1 Y.1 Z.1) (pentagon W.2 X.2 Y.2 Z.2)
      triangle := fun X Y ↦ Prod.hom_ext (triangle X.1 Y.1) (triangle X.2 Y.2) }
  let _ : Linear ℂ FinModPair :=
    { homModule := fun X Y ↦
        { smul := fun r f ↦ (r • f.1, r • f.2)
          one_smul := fun f ↦ Prod.hom_ext (one_smul ℂ f.1) (one_smul ℂ f.2)
          mul_smul := fun r s f ↦ Prod.hom_ext (mul_smul r s f.1) (mul_smul r s f.2)
          smul_zero := fun r ↦ Prod.hom_ext (smul_zero r) (smul_zero r)
          smul_add := fun r f g ↦ Prod.hom_ext (smul_add r f.1 g.1) (smul_add r f.2 g.2)
          add_smul := fun r s f ↦ Prod.hom_ext (add_smul r s f.1) (add_smul r s f.2)
          zero_smul := fun f ↦ Prod.hom_ext (zero_smul ℂ f.1) (zero_smul ℂ f.2) }
      smul_comp := fun X Y Z r f g ↦
        Prod.hom_ext (Linear.smul_comp X.1 Y.1 Z.1 r f.1 g.1)
          (Linear.smul_comp X.2 Y.2 Z.2 r f.2 g.2)
      comp_smul := fun X Y Z f r g ↦
        Prod.hom_ext (Linear.comp_smul X.1 Y.1 Z.1 f.1 r g.1)
          (Linear.comp_smul X.2 Y.2 Z.2 f.2 r g.2) }
  let _ : MonoidalPreadditive FinModPair :=
    { whiskerLeft_zero := fun {X Y Z} ↦
        Prod.hom_ext (MonoidalPreadditive.whiskerLeft_zero (X := X.1) (Y := Y.1) (Z := Z.1))
          (MonoidalPreadditive.whiskerLeft_zero (X := X.2) (Y := Y.2) (Z := Z.2))
      zero_whiskerRight := fun {X Y Z} ↦
        Prod.hom_ext (MonoidalPreadditive.zero_whiskerRight (X := X.1) (Y := Y.1) (Z := Z.1))
          (MonoidalPreadditive.zero_whiskerRight (X := X.2) (Y := Y.2) (Z := Z.2))
      whiskerLeft_add := fun {X Y Z} f g ↦
        Prod.hom_ext
          (MonoidalPreadditive.whiskerLeft_add (X := X.1) (Y := Y.1) (Z := Z.1) f.1 g.1)
          (MonoidalPreadditive.whiskerLeft_add (X := X.2) (Y := Y.2) (Z := Z.2) f.2 g.2)
      add_whiskerRight := fun {X Y Z} f g ↦
        Prod.hom_ext
          (MonoidalPreadditive.add_whiskerRight (X := X.1) (Y := Y.1) (Z := Z.1) f.1 g.1)
          (MonoidalPreadditive.add_whiskerRight (X := X.2) (Y := Y.2) (Z := Z.2) f.2 g.2) }
  let _ : MonoidalLinear ℂ FinModPair :=
    { whiskerLeft_smul := fun X {Y Z} r f ↦
        Prod.hom_ext (MonoidalLinear.whiskerLeft_smul X.1 r f.1)
          (MonoidalLinear.whiskerLeft_smul X.2 r f.2)
      smul_whiskerRight := fun r {Y Z} f X ↦
        Prod.hom_ext (MonoidalLinear.smul_whiskerRight r f.1 X.1)
          (MonoidalLinear.smul_whiskerRight r f.2 X.2) }
  let _ : RightRigidCategory FinModPair :=
    { rightDual := fun X ↦
        { rightDual := (X.1ᘁ, X.2ᘁ)
          exact :=
            { coevaluation' := (η_ X.1 X.1ᘁ, η_ X.2 X.2ᘁ)
              evaluation' := (ε_ X.1 X.1ᘁ, ε_ X.2 X.2ᘁ)
              coevaluation_evaluation' := Prod.hom_ext
                (ExactPairing.coevaluation_evaluation (X := X.1) (Y := X.1ᘁ))
                (ExactPairing.coevaluation_evaluation (X := X.2) (Y := X.2ᘁ))
              evaluation_coevaluation' := Prod.hom_ext
                (ExactPairing.evaluation_coevaluation (X := X.1) (Y := X.1ᘁ))
                (ExactPairing.evaluation_coevaluation (X := X.2) (Y := X.2ᘁ)) } } }
  let _ : LeftRigidCategory FinModPair :=
    { leftDual := fun Y ↦
        { leftDual := (ᘁY.1, ᘁY.2)
          exact :=
            { coevaluation' := (η_ (ᘁY.1) Y.1, η_ (ᘁY.2) Y.2)
              evaluation' := (ε_ (ᘁY.1) Y.1, ε_ (ᘁY.2) Y.2)
              coevaluation_evaluation' := Prod.hom_ext
                (ExactPairing.coevaluation_evaluation (X := ᘁY.1) (Y := Y.1))
                (ExactPairing.coevaluation_evaluation (X := ᘁY.2) (Y := Y.2))
              evaluation_coevaluation' := Prod.hom_ext
                (ExactPairing.evaluation_coevaluation (X := ᘁY.1) (Y := Y.1))
                (ExactPairing.evaluation_coevaluation (X := ᘁY.2) (Y := Y.2)) } } }
  let _ : RigidCategory FinModPair := {}
  let _ : ∀ X Y : FinModPair, FiniteDimensional ℂ (X ⟶ Y) := fun X Y ↦
    inferInstanceAs (FiniteDimensional ℂ ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  let _ : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := by
    let F := forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)
    let _ : Simple (F.obj (𝟙_ (FGModuleCat.{0} ℂ))) := simple_of_isSimpleModule (R := ℂ) (M := ℂ)
    exact F.simple_of_simple_obj (𝟙_ (FGModuleCat.{0} ℂ))
  let _ : Fintype (SimpleClasses (FGModuleCat.{0} ℂ)) :=
    ⟨{TauCeti.SimpleClasses.classOf (𝟙_ (FGModuleCat.{0} ℂ))}, fun S ↦ by
      simp only [Finset.mem_singleton]
      obtain ⟨v, hv⟩ : ∃ v : S.repr, v ≠ 0 := by
        by_contra! hall; apply Simple.not_isZero S.repr
        rw [IsZero.iff_id_eq_zero]; ext x; exact hall x
      let f : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ S.repr :=
        ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ S.repr v))
      have hf : f ≠ 0 := fun h0 ↦ hv (by
        have h1 := congrArg (fun g : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ S.repr ↦ g.hom.hom (1 : ℂ)) h0
        change (1 : ℂ) • v = 0 at h1; simpa using h1)
      exact (TauCeti.SimpleClasses.classOf_repr S).symm.trans
        (TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨f, hf⟩).symm⟩
  have _ : HasFiniteBiproducts (FGModuleCat.{0} ℂ) := Abelian.hasFiniteBiproducts
  let _ : Fintype (SimpleClasses FinModPair) :=
    Fintype.ofEquiv _ (TauCeti.SimpleClasses.prodEquiv (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ))
  have hnotSimple : ¬ Simple (𝟙_ FinModPair) := by
    intro h
    rcases (simple_prod_iff (𝟙_ FinModPair)).mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
    · exact Simple.not_isZero (𝟙_ (FGModuleCat.{0} ℂ)) h₂
    · exact Simple.not_isZero (𝟙_ (FGModuleCat.{0} ℂ)) h₁
  exact ⟨FinModPair, inferInstance, inferInstance, ‹Linear ℂ FinModPair›,
    ‹MonoidalCategory FinModPair›, ‹MonoidalPreadditive FinModPair›,
    ‹MonoidalLinear ℂ FinModPair›, ‹RigidCategory FinModPair›, inferInstance,
    ‹∀ X Y : FinModPair, FiniteDimensional ℂ (X ⟶ Y)›,
    ‹Fintype (SimpleClasses FinModPair)›,
    hnotSimple, ⟨forgetInductionAdjunction ℂ FinModPair⟩⟩

end NonSimpleUnitWitness

end CategoryTheory.Center
