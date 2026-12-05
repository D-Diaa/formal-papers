/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.CenterAdjunction
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Character
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Shimizu's Adjoint Algebra, Class Functions, Central Elements, and Categorical Fourier Transform

For a pivotal fusion category `C` over an algebraically closed field `k` with forgetful functor
`Center.forget C : Center C ⥤ C` and right adjoint `Center.induction k C : C ⥤ Center C`,
evaluating `Center.induction k C` at `𝟙_ C` produces the central object `adjointCenterObj k C`
whose underlying object `adjointObj C = ⨁ S, S.repr ⊗ 𝟙_ C ⊗ S.reprᘁ` carries Shimizu's adjoint
algebra structure via the lax monoidal structure of `Center.induction k C`.

This module develops scalar pivotal dimensions (`leftDimScalar`, `rightDimScalar`), the
class-function algebra `ClassFunctions k C` (`classFunctionsAlgEquivEnd`, `irredChar`,
`irredCharBasis`, `irredChar_mul`, `splitK0ScalarAlgEquiv`), the commutative central-element
algebra `CentralElements k C` (`centralIdempotent`, `centralIdempotentBasis`,
`idempotentIntegral`, `scaledIntegral`, `centralElementChar`), and the canonical pairing,
augmentation character, two-sided cointegral, module action, antipode, and Shimizu Fourier
transform (`canonicalPairing`, `augmentationChar`, `normalizedCointegral`, `cfRightAction`,
`centralAntipode`, `shimizuFourier`).

## Main declarations

* `CategoryTheory.leftDimScalar`, `CategoryTheory.rightDimScalar`
* `CategoryTheory.adjointObj`, `CategoryTheory.adjointCenterObj`
* `CategoryTheory.ClassFunctions`, `CategoryTheory.classFunctionsAlgEquivEnd`,
  `CategoryTheory.irredChar`, `CategoryTheory.irredCharBasis`,
  `CategoryTheory.splitK0ScalarAlgEquiv`
* `CategoryTheory.CentralElements`, `CategoryTheory.centralIdempotent`,
  `CategoryTheory.centralIdempotentBasis`, `CategoryTheory.idempotentIntegral`,
  `CategoryTheory.scaledIntegral`, `CategoryTheory.centralElementChar`
* `CategoryTheory.canonicalPairing`, `CategoryTheory.augmentationChar`,
  `CategoryTheory.normalizedCointegral`, `CategoryTheory.cfRightAction`,
  `CategoryTheory.centralAntipode`, `CategoryTheory.shimizuFourier`
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti

universe w w' v u

namespace CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### Scalar left and right pivotal dimensions -/

section DimScalars
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] [Preadditive C] [Linear k C]
  [HasKernels C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The left pivotal dimension of `X : C` read as a scalar in `k` via Schur's lemma on `𝟙_ C`. -/
def leftDimScalar (X : C) : k := endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim X))

/-- Defining formula for `leftDimScalar`. -/
theorem leftDimScalar_def (X : C) :
    leftDimScalar k X = endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim X)) := (rfl)

@[simp] theorem leftDimScalar_smul_id (X : C) : leftDimScalar k X • 𝟙 (𝟙_ C) = TauCeti.leftDim X :=
  endAlgEquivOfSimple_smul_id (End.of (TauCeti.leftDim X))

/-- The right pivotal dimension of `X : C` read as a scalar in `k` via Schur's lemma on `𝟙_ C`. -/
def rightDimScalar (X : C) : k := endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim X))

/-- Defining formula for `rightDimScalar`. -/
theorem rightDimScalar_def (X : C) :
    rightDimScalar k X = endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim X)) := (rfl)

@[simp] theorem rightDimScalar_smul_id (X : C) :
    rightDimScalar k X • 𝟙 (𝟙_ C) = TauCeti.rightDim X :=
  endAlgEquivOfSimple_smul_id (End.of (TauCeti.rightDim X))

@[simp] theorem leftDimScalar_unit : leftDimScalar k (𝟙_ C) = 1 := by
  rw [leftDimScalar_def, TauCeti.leftDim_unit, End.of_id, map_one]

@[simp] theorem rightDimScalar_unit : rightDimScalar k (𝟙_ C) = 1 := by
  rw [rightDimScalar_def, TauCeti.rightDim_unit, End.of_id, map_one]

/-- Isomorphic objects have equal left scalar dimensions. -/
theorem leftDimScalar_congr {X Y : C} (e : X ≅ Y) : leftDimScalar k X = leftDimScalar k Y := by
  rw [leftDimScalar_def, leftDimScalar_def, TauCeti.leftDim_congr e]

/-- Isomorphic objects have equal right scalar dimensions. -/
theorem rightDimScalar_congr {X Y : C} (e : X ≅ Y) : rightDimScalar k X = rightDimScalar k Y := by
  rw [rightDimScalar_def, rightDimScalar_def, TauCeti.rightDim_congr e]

@[simp] theorem leftDimScalar_rightDual (X : C) : leftDimScalar k Xᘁ = rightDimScalar k X := by
  rw [leftDimScalar_def, rightDimScalar_def, TauCeti.leftDim_rightDual]

@[simp] theorem rightDimScalar_rightDual (X : C) : rightDimScalar k Xᘁ = leftDimScalar k X := by
  rw [rightDimScalar_def, leftDimScalar_def, TauCeti.rightDim_rightDual]

/-- In a spherical category, `leftDimScalar` and `rightDimScalar` agree. -/
theorem leftDimScalar_eq_rightDimScalar [SphericalCategory C] (X : C) :
    leftDimScalar k X = rightDimScalar k X := by
  rw [leftDimScalar_def, rightDimScalar_def, TauCeti.leftDim_eq_rightDim]

/-- `Center.globalDimScalar` equals `∑ S, leftDimScalar k S.repr * rightDimScalar k S.repr`. -/
theorem globalDimScalar_eq_sum [Fintype (SimpleClasses C)] :
    Center.globalDimScalar k C =
      ∑ S : SimpleClasses C, leftDimScalar k S.repr * rightDimScalar k S.repr := by
  rw [Center.globalDimScalar_def]; refine (endAlgEquivOfSimple_apply_eq_iff _ _).2 ?_
  change TauCeti.globalDim C = _
  rw [TauCeti.globalDim_eq_sum_leftDim_comp_rightDim, Finset.sum_smul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← leftDimScalar_smul_id k S.repr, ← rightDimScalar_smul_id k S.repr,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
end DimScalars

section DualClassDims
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
/-- The left scalar dimension of a simple object is nonzero. -/
theorem leftDimScalar_ne_zero_of_simple [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
    (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] : leftDimScalar k X ≠ 0 := fun h ↦
  TauCeti.leftDim_ne_zero_of_simple (k := k) X (by rw [← leftDimScalar_smul_id k X, h, zero_smul])

/-- The right scalar dimension of a simple object is nonzero. -/
theorem rightDimScalar_ne_zero_of_simple [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
    (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] : rightDimScalar k X ≠ 0 := fun h ↦
  TauCeti.rightDim_ne_zero_of_simple (k := k) X
    (by rw [← rightDimScalar_smul_id k X, h, zero_smul])

@[simp] theorem leftDimScalar_dual_repr (S : SimpleClasses C) :
    leftDimScalar k S.dual.repr = rightDimScalar k S.repr :=
  (leftDimScalar_congr k (SimpleClasses.dualReprIso S)).trans (leftDimScalar_rightDual k S.repr)

@[simp] theorem rightDimScalar_dual_repr (S : SimpleClasses C) :
    rightDimScalar k S.dual.repr = leftDimScalar k S.repr :=
  (rightDimScalar_congr k (SimpleClasses.dualReprIso S)).trans (rightDimScalar_rightDual k S.repr)
end DualClassDims

/-! ### Adjoint object, class functions, and central elements -/

/-- The underlying object `A = ⨁ S, S.repr ⊗ 𝟙_ C ⊗ S.reprᘁ` of Shimizu's adjoint algebra. -/
abbrev adjointObj (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [RightRigidCategory C] [Fintype (SimpleClasses C)] : C := Center.inductionObj (𝟙_ C)

/-- Defining formula for `adjointObj`. -/
theorem adjointObj_def (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [RightRigidCategory C] [Fintype (SimpleClasses C)] :
    adjointObj C = Center.inductionObj (𝟙_ C) := (rfl)

section CenterObj
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [LeftRigidCategory C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]
/-- The central adjoint object `R(𝟙_ C) = (Center.induction k C).obj (𝟙_ C)` in `Center C`. -/
abbrev adjointCenterObj : Center C := (Center.induction k C).obj (𝟙_ C)

/-- Defining formula for `adjointCenterObj`. -/
theorem adjointCenterObj_def : adjointCenterObj k C = (Center.induction k C).obj (𝟙_ C) := (rfl)

/-- The underlying object in `C` of `adjointCenterObj k C` is `adjointObj C`. -/
theorem adjointCenterObj_fst : (adjointCenterObj k C).1 = adjointObj C := (rfl)

private theorem adjointCenterObj_β_hom (Y : C) :
    ((adjointCenterObj k C).2.β Y).hom = Center.inductionβHom k (𝟙_ C) Y :=
  Center.inductionHalfBraiding_β_hom k (𝟙_ C) Y
end CenterObj

/-- **Class functions** `CF(C) = Hom_C(adjointObj C, 𝟙_ C)` on a fusion category `C` over `k`. -/
@[ext] structure ClassFunctions (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [Fintype (SimpleClasses C)] :
    Type v where
  /-- The underlying morphism `adjointObj C ⟶ 𝟙_ C` in `C`. -/
  hom : adjointObj C ⟶ 𝟙_ C

/-- **Central elements** `CE(C) = Hom_C(𝟙_ C, adjointObj C)` of a fusion category `C` over `k`. -/
@[ext] structure CentralElements (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [Fintype (SimpleClasses C)] :
    Type v where
  /-- The underlying morphism `𝟙_ C ⟶ adjointObj C` in `C`. -/
  hom : 𝟙_ C ⟶ adjointObj C

section LinearStructure
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [Fintype (SimpleClasses C)]

instance instZeroClassFunctions : Zero (ClassFunctions k C) := ⟨⟨0⟩⟩

instance instAddClassFunctions : Add (ClassFunctions k C) := ⟨fun f g ↦ ⟨f.hom + g.hom⟩⟩

instance instNegClassFunctions : Neg (ClassFunctions k C) := ⟨fun f ↦ ⟨-f.hom⟩⟩

instance instSubClassFunctions : Sub (ClassFunctions k C) := ⟨fun f g ↦ ⟨f.hom - g.hom⟩⟩

instance instSMulNatClassFunctions : SMul ℕ (ClassFunctions k C) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩

instance instSMulIntClassFunctions : SMul ℤ (ClassFunctions k C) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩

instance instSMulClassFunctions : SMul k (ClassFunctions k C) := ⟨fun r f ↦ ⟨r • f.hom⟩⟩

@[simp] theorem ClassFunctions.zero_hom : (0 : ClassFunctions k C).hom = 0 := (rfl)

@[simp] theorem ClassFunctions.add_hom (f g : ClassFunctions k C) :
    (f + g).hom = f.hom + g.hom := (rfl)

@[simp] theorem ClassFunctions.neg_hom (f : ClassFunctions k C) : (-f).hom = -f.hom := (rfl)

@[simp] theorem ClassFunctions.sub_hom (f g : ClassFunctions k C) :
    (f - g).hom = f.hom - g.hom := (rfl)

@[simp] theorem ClassFunctions.smul_hom (r : k) (f : ClassFunctions k C) :
    (r • f).hom = r • f.hom := (rfl)

instance instAddCommGroupClassFunctions : AddCommGroup (ClassFunctions k C) :=
  Function.Injective.addCommGroup ClassFunctions.hom (fun _ _ ↦ ClassFunctions.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleClassFunctions : Module k (ClassFunctions k C) :=
  Function.Injective.module k ⟨⟨ClassFunctions.hom, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ ClassFunctions.ext) (fun _ _ ↦ rfl)

/-- The tautological `k`-linear equivalence `ClassFunctions k C ≃ₗ[k] (adjointObj C ⟶ 𝟙_ C)`. -/
def classFunctionsLinearEquiv : ClassFunctions k C ≃ₗ[k] (adjointObj C ⟶ 𝟙_ C) :=
  { toFun := ClassFunctions.hom, invFun := ClassFunctions.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem classFunctionsLinearEquiv_apply (f : ClassFunctions k C) :
    classFunctionsLinearEquiv k C f = f.hom := (rfl)

@[simp] theorem classFunctionsLinearEquiv_symm_apply (h : adjointObj C ⟶ 𝟙_ C) :
    (classFunctionsLinearEquiv k C).symm h = ⟨h⟩ := (rfl)

@[simp] theorem ClassFunctions.sum_hom {ι : Type*} (s : Finset ι) (f : ι → ClassFunctions k C) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := map_sum (classFunctionsLinearEquiv k C) f s

instance instZeroCentralElements : Zero (CentralElements k C) := ⟨⟨0⟩⟩

instance instAddCentralElements : Add (CentralElements k C) := ⟨fun a b ↦ ⟨a.hom + b.hom⟩⟩

instance instNegCentralElements : Neg (CentralElements k C) := ⟨fun a ↦ ⟨-a.hom⟩⟩

instance instSubCentralElements : Sub (CentralElements k C) := ⟨fun a b ↦ ⟨a.hom - b.hom⟩⟩

instance instSMulNatCentralElements : SMul ℕ (CentralElements k C) := ⟨fun n a ↦ ⟨n • a.hom⟩⟩

instance instSMulIntCentralElements : SMul ℤ (CentralElements k C) := ⟨fun n a ↦ ⟨n • a.hom⟩⟩

instance instSMulCentralElements : SMul k (CentralElements k C) := ⟨fun r a ↦ ⟨r • a.hom⟩⟩

@[simp] theorem CentralElements.zero_hom : (0 : CentralElements k C).hom = 0 := (rfl)

@[simp] theorem CentralElements.add_hom (a b : CentralElements k C) :
    (a + b).hom = a.hom + b.hom := (rfl)

@[simp] theorem CentralElements.neg_hom (a : CentralElements k C) : (-a).hom = -a.hom := (rfl)

@[simp] theorem CentralElements.sub_hom (a b : CentralElements k C) :
    (a - b).hom = a.hom - b.hom := (rfl)

@[simp] theorem CentralElements.smul_hom (r : k) (a : CentralElements k C) :
    (r • a).hom = r • a.hom := (rfl)

instance instAddCommGroupCentralElements : AddCommGroup (CentralElements k C) :=
  Function.Injective.addCommGroup CentralElements.hom (fun _ _ ↦ CentralElements.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleCentralElements : Module k (CentralElements k C) :=
  Function.Injective.module k ⟨⟨CentralElements.hom, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CentralElements.ext) (fun _ _ ↦ rfl)

/-- The tautological `k`-linear equivalence `CentralElements k C ≃ₗ[k] (𝟙_ C ⟶ adjointObj C)`. -/
def centralElementsLinearEquiv : CentralElements k C ≃ₗ[k] (𝟙_ C ⟶ adjointObj C) :=
  { toFun := CentralElements.hom, invFun := CentralElements.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem centralElementsLinearEquiv_apply (a : CentralElements k C) :
    centralElementsLinearEquiv k C a = a.hom := (rfl)

@[simp] theorem centralElementsLinearEquiv_symm_apply (h : 𝟙_ C ⟶ adjointObj C) :
    (centralElementsLinearEquiv k C).symm h = ⟨h⟩ := (rfl)

@[simp] theorem CentralElements.sum_hom {ι : Type*} (s : Finset ι) (a : ι → CentralElements k C) :
    (∑ i ∈ s, a i).hom = ∑ i ∈ s, (a i).hom := map_sum (centralElementsLinearEquiv k C) a s
end LinearStructure

/-! ### Unital `k`-algebra structure on `ClassFunctions k C` via `End (adjointCenterObj k C)` -/

section ClassFunctionsAlgebra
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

/-- The `k`-linear equivalence `ClassFunctions k C ≃ₗ[k] End (adjointCenterObj k C)` induced by
`Center.forget C ⊣ Center.induction k C`. -/
def classFunctionsLinearEquivEnd : ClassFunctions k C ≃ₗ[k] End (adjointCenterObj k C) where
  toFun f := End.of
    ((Center.forgetInductionHomLinearEquiv k (adjointCenterObj k C) (𝟙_ C)).symm f.hom)
  invFun φ := ⟨Center.forgetInductionHomLinearEquiv k (adjointCenterObj k C) (𝟙_ C) φ.asHom⟩
  left_inv f := ClassFunctions.ext ((Center.forgetInductionHomLinearEquiv k
    (adjointCenterObj k C) (𝟙_ C)).apply_symm_apply f.hom)
  right_inv φ := End.ext ((Center.forgetInductionHomLinearEquiv k
    (adjointCenterObj k C) (𝟙_ C)).symm_apply_apply φ.asHom)
  map_add' f g := End.ext (map_add (Center.forgetInductionHomLinearEquiv k
    (adjointCenterObj k C) (𝟙_ C)).symm f.hom g.hom)
  map_smul' r f := End.ext (map_smul (Center.forgetInductionHomLinearEquiv k
    (adjointCenterObj k C) (𝟙_ C)).symm r f.hom)

/-- Evaluating `classFunctionsLinearEquivEnd` sends `f` to `η_{R(𝟙)} ≫ R(f.hom)`. -/
theorem classFunctionsLinearEquivEnd_apply_asHom (f : ClassFunctions k C) :
    (classFunctionsLinearEquivEnd k C f).asHom =
      Center.inductionUnitApp k (adjointCenterObj k C) ≫ (Center.induction k C).map f.hom :=
  Center.forgetInductionHomLinearEquiv_symm_apply k (adjointCenterObj k C) (𝟙_ C) f.hom

/-- Evaluating `(classFunctionsLinearEquivEnd k C).symm` postcomposes with `ε_{𝟙}`. -/
theorem classFunctionsLinearEquivEnd_symm_hom (φ : End (adjointCenterObj k C)) :
    ((classFunctionsLinearEquivEnd k C).symm φ).hom =
      φ.asHom.f ≫ Center.inductionCounitApp (𝟙_ C) :=
  Center.forgetInductionHomLinearEquiv_apply k (adjointCenterObj k C) (𝟙_ C) φ.asHom

instance instOneClassFunctions : One (ClassFunctions k C) :=
  ⟨(classFunctionsLinearEquivEnd k C).symm 1⟩

instance instMulClassFunctions : Mul (ClassFunctions k C) :=
  ⟨fun f g ↦ (classFunctionsLinearEquivEnd k C).symm
    (classFunctionsLinearEquivEnd k C f * classFunctionsLinearEquivEnd k C g)⟩

instance instPowNatClassFunctions : Pow (ClassFunctions k C) ℕ :=
  ⟨fun f n ↦ (classFunctionsLinearEquivEnd k C).symm (classFunctionsLinearEquivEnd k C f ^ n)⟩

instance instNatCastClassFunctions : NatCast (ClassFunctions k C) :=
  ⟨fun n ↦ (classFunctionsLinearEquivEnd k C).symm n⟩

instance instIntCastClassFunctions : IntCast (ClassFunctions k C) :=
  ⟨fun n ↦ (classFunctionsLinearEquivEnd k C).symm n⟩

private theorem classFunctionsLinearEquivEnd_one : classFunctionsLinearEquivEnd k C 1 = 1 :=
  (classFunctionsLinearEquivEnd k C).apply_symm_apply 1

private theorem classFunctionsLinearEquivEnd_mul (f g : ClassFunctions k C) :
    classFunctionsLinearEquivEnd k C (f * g) =
      classFunctionsLinearEquivEnd k C f * classFunctionsLinearEquivEnd k C g :=
  (classFunctionsLinearEquivEnd k C).apply_symm_apply _

@[simp] theorem ClassFunctions.one_hom :
    (1 : ClassFunctions k C).hom = Center.inductionCounitApp (𝟙_ C) :=
  (classFunctionsLinearEquivEnd_symm_hom k C 1).trans (Category.id_comp _)

/-- Convolution multiplication in `ClassFunctions k C` on underlying morphisms. -/
theorem ClassFunctions.mul_hom (f g : ClassFunctions k C) :
    (f * g).hom =
      Center.inductionUnitHom (adjointCenterObj k C) ≫ Center.inductionMap g.hom ≫ f.hom := by
  let e := classFunctionsLinearEquivEnd k C
  have hf := (classFunctionsLinearEquivEnd_symm_hom k C (e f)).symm.trans
    (congrArg ClassFunctions.hom (e.symm_apply_apply f))
  have hg := (congrArg Center.Hom.f (classFunctionsLinearEquivEnd_apply_asHom k C g)).trans
    (congrArg (· ≫ Center.inductionMap g.hom) (Center.inductionUnitApp_f k (adjointCenterObj k C)))
  exact (classFunctionsLinearEquivEnd_symm_hom k C (e f * e g)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans
      ((congrArg (· ≫ f.hom) hg).trans (Category.assoc _ _ _))))

instance instRingClassFunctions : Ring (ClassFunctions k C) :=
  Function.Injective.ring (classFunctionsLinearEquivEnd k C)
    (classFunctionsLinearEquivEnd k C).injective (map_zero _)
    (by exact classFunctionsLinearEquivEnd_one k C) (map_add _)
    (by exact classFunctionsLinearEquivEnd_mul k C) (map_neg _) (map_sub _)
    (fun n f ↦ map_nsmul _ n f) (fun n f ↦ map_zsmul _ n f)
    (fun _ _ ↦ (classFunctionsLinearEquivEnd k C).apply_symm_apply _)
    (fun _ ↦ (classFunctionsLinearEquivEnd k C).apply_symm_apply _)
    (fun _ ↦ (classFunctionsLinearEquivEnd k C).apply_symm_apply _)

instance instAlgebraClassFunctions : Algebra k (ClassFunctions k C) :=
  Algebra.ofModule
    (fun r f g ↦ (classFunctionsLinearEquivEnd k C).injective <| by
      simp only [classFunctionsLinearEquivEnd_mul, map_smul, smul_mul_assoc])
    (fun r f g ↦ (classFunctionsLinearEquivEnd k C).injective <| by
      simp only [classFunctionsLinearEquivEnd_mul, map_smul, mul_smul_comm])

/-- The canonical `k`-algebra isomorphism `ClassFunctions k C ≃ₐ[k] End (adjointCenterObj k C)`. -/
def classFunctionsAlgEquivEnd : ClassFunctions k C ≃ₐ[k] End (adjointCenterObj k C) :=
  AlgEquiv.ofLinearEquiv (classFunctionsLinearEquivEnd k C)
    (by exact classFunctionsLinearEquivEnd_one k C) (by exact classFunctionsLinearEquivEnd_mul k C)

@[simp] theorem classFunctionsAlgEquivEnd_toLinearEquiv :
    (classFunctionsAlgEquivEnd k C).toLinearEquiv = classFunctionsLinearEquivEnd k C := (rfl)
end ClassFunctionsAlgebra

/-! ### Irreducible characters and isomorphism with the scalar-extended Grothendieck ring -/

section IrredCharTrace
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

private theorem coevaluation_whiskerRight_comp_inductionMate {X Y Z : C} (g : X ⊗ Y ⟶ Z) :
    (λ_ X).inv ≫ η_ Z Zᘁ ▷ X ≫ (α_ Z Zᘁ X).hom ≫ Z ◁ Center.inductionMate k X g =
      (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ g ▷ Yᘁ := by
  rw [Center.inductionMate_apply]
  calc _ = 𝟙 X ⊗≫ (η_ Z Zᘁ ▷ X ≫ (Z ⊗ Zᘁ) ◁ ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫
            (α_ X Y Yᘁ).inv ≫ g ▷ Yᘁ)) ⊗≫ Z ◁ ε_ Z Zᘁ ▷ Yᘁ ⊗≫ 𝟙 (Z ⊗ Yᘁ) := by monoidal
    _ = 𝟙 X ⊗≫ X ◁ η_ Y Yᘁ ⊗≫ g ▷ Yᘁ ⊗≫ (η_ Z Zᘁ ▷ Z ⊗≫ Z ◁ ε_ Z Zᘁ) ▷ Yᘁ ⊗≫ 𝟙 (Z ⊗ Yᘁ) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

private theorem unit_comp_inductionTerm_trace [PivotalCategory C] {X Y Z : C}
    (g : X ⊗ Y ⟶ Z) (f : Z ⟶ X ⊗ Y) :
    (η_ Z Zᘁ ≫ Z ◁ (λ_ Zᘁ).inv) ≫ (ρ_ (Z ⊗ 𝟙_ C ⊗ Zᘁ)).inv ≫ (Z ⊗ 𝟙_ C ⊗ Zᘁ) ◁ η_ X Xᘁ ≫
        (α_ (Z ⊗ 𝟙_ C ⊗ Zᘁ) X Xᘁ).inv ≫ (Center.inductionTerm k (𝟙_ C) g f) ▷ Xᘁ ≫
        (α_ X (Y ⊗ 𝟙_ C ⊗ Yᘁ) Xᘁ).hom ≫
        X ◁ (Y ◁ (λ_ Yᘁ).hom ≫ @ExactPairing.evaluation C _ _ Yᘁ Y (pivotalExactPairing Y)) ▷ Xᘁ ≫
        X ◁ (λ_ Xᘁ).hom ≫ @ExactPairing.evaluation C _ _ Xᘁ X (pivotalExactPairing X) =
      TauCeti.rightTrace (f ≫ g) := by
  let evP (W : C) := @ExactPairing.evaluation C _ _ Wᘁ W (pivotalExactPairing W)
  refine Eq.trans ?_ ((TauCeti.rightTrace_def ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
    (g ≫ f) ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫ X ◁ evP Y ≫ (ρ_ X).hom)).symm.trans
    ((TauCeti.rightTrace_tensorObj (g ≫ f)).symm.trans (TauCeti.rightTrace_comm g f)))
  rw [Center.inductionTerm_apply]
  calc _ = 𝟙 (𝟙_ C) ⊗≫ (η_ Z Zᘁ ▷ 𝟙_ C ≫ (Z ⊗ Zᘁ) ◁ η_ X Xᘁ) ⊗≫
            (f ▷ (Zᘁ ⊗ X) ≫ (X ⊗ Y) ◁ Center.inductionMate k X g) ▷ Xᘁ ⊗≫
            X ◁ evP Y ▷ Xᘁ ⊗≫ evP X := by monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ η_ X Xᘁ ⊗≫ ((λ_ X).inv ≫ η_ Z Zᘁ ▷ X ≫ (α_ Z Zᘁ X).hom ≫
          Z ◁ Center.inductionMate k X g) ▷ Xᘁ ⊗≫ f ▷ Yᘁ ▷ Xᘁ ⊗≫ X ◁ evP Y ▷ Xᘁ ⊗≫ evP X := by
      rw [← whisker_exchange (η_ Z Zᘁ) (η_ X Xᘁ),
        ← whisker_exchange f (Center.inductionMate k X g)]; monoidal
    _ = _ := by rw [coevaluation_whiskerRight_comp_inductionMate k g]; monoidal
end IrredCharTrace

section IrredCharDefs
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] [Fintype (SimpleClasses C)]
private def irredCharComponent (S : SimpleClasses C) : Center.inductionSummand (𝟙_ C) S ⟶ 𝟙_ C :=
  S.repr ◁ (λ_ S.reprᘁ).hom ≫
    @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)

/-- The **irreducible character** `χ_S : ClassFunctions k C` of a simple isomorphism class `S`. -/
def irredChar (S : SimpleClasses C) : ClassFunctions k C where
  hom := biproduct.π (Center.inductionSummand (𝟙_ C)) S ≫ S.repr ◁ (λ_ S.reprᘁ).hom ≫
    @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)

/-- Defining formula for `(irredChar k S).hom`. -/
theorem irredChar_hom (S : SimpleClasses C) :
    (irredChar k S).hom = biproduct.π (Center.inductionSummand (𝟙_ C)) S ≫
      S.repr ◁ (λ_ S.reprᘁ).hom ≫
        @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := (rfl)

private theorem irredChar_hom_eq (S : SimpleClasses C) :
    (irredChar k S).hom =
      biproduct.π (Center.inductionSummand (𝟙_ C)) S ≫ irredCharComponent S := (rfl)
end IrredCharDefs

private abbrev unitSummandHom {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [RightRigidCategory C] (S : SimpleClasses C) : 𝟙_ C ⟶ Center.inductionSummand (𝟙_ C) S :=
  η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv

section IrredChars
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] in
private theorem unitSummandHom_comp_irredCharComponent (S : SimpleClasses C) :
    unitSummandHom S ≫ irredCharComponent S = rightDimScalar k S.repr • 𝟙 (𝟙_ C) := by
  rw [unitSummandHom, irredCharComponent, Category.assoc, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, rightDimScalar_smul_id,
    ← TauCeti.rightTrace_id, TauCeti.rightTrace_def, id_whiskerRight, Category.id_comp]

omit [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] in
private theorem exists_eq_smul_irredCharComponent (S : SimpleClasses C)
    (g : Center.inductionSummand (𝟙_ C) S ⟶ 𝟙_ C) : ∃ c : k, g = c • irredCharComponent S := by
  let _ : ExactPairing S.reprᘁ S.repr := pivotalExactPairing S.repr
  obtain ⟨c, hc⟩ := TauCeti.hom_tensorUnit_eq_smul_evaluation_of_simple_right k
    (S.repr ◁ (λ_ S.reprᘁ).inv ≫ g)
  exact ⟨c, by
    simpa only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      Linear.comp_smul, irredCharComponent] using congrArg (S.repr ◁ (λ_ S.reprᘁ).hom ≫ ·) hc⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] in
private theorem unit_ι_comp_irredChar_hom (S T : SimpleClasses C) [DecidableEq (SimpleClasses C)] :
    unitSummandHom T ≫ biproduct.ι (Center.inductionSummand (𝟙_ C)) T ≫ (irredChar k S).hom =
      if T = S then rightDimScalar k T.repr • 𝟙 (𝟙_ C) else 0 := by
  by_cases h : T = S
  · subst h; simp only [↓reduceIte, irredChar_hom_eq, biproduct.ι_π_self_assoc]
    exact unitSummandHom_comp_irredCharComponent k T
  · simp only [h, ↓reduceIte, irredChar_hom_eq, biproduct.ι_π_ne_assoc _ h, zero_comp, comp_zero]

private theorem classFunctions_eq_of_forall_unit_ι {f g : ClassFunctions k C}
    (h : ∀ T : SimpleClasses C,
      unitSummandHom T ≫ biproduct.ι (Center.inductionSummand (𝟙_ C)) T ≫ f.hom =
        unitSummandHom T ≫ biproduct.ι (Center.inductionSummand (𝟙_ C)) T ≫ g.hom) : f = g := by
  ext : 1; refine biproduct.hom_ext' _ _ fun T ↦ ?_
  obtain ⟨cf, hcf⟩ := exists_eq_smul_irredCharComponent k T (biproduct.ι _ T ≫ f.hom)
  obtain ⟨cg, hcg⟩ := exists_eq_smul_irredCharComponent k T (biproduct.ι _ T ≫ g.hom)
  have hT := h T
  rw [hcf, hcg, Linear.comp_smul, Linear.comp_smul, unitSummandHom_comp_irredCharComponent k,
    smul_smul, smul_smul] at hT
  have hsub : (cf * rightDimScalar k T.repr - cg * rightDimScalar k T.repr) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, hT, sub_self]
  rw [hcf, hcg, mul_right_cancel₀ (rightDimScalar_ne_zero_of_simple k T.repr)
    (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right (CategoryTheory.id_ne_zero (𝟙_ C))))]

variable (C) in
/-- The irreducible characters `irredChar k S` form a `k`-basis of `ClassFunctions k C`. -/
def irredCharBasis : Module.Basis (SimpleClasses C) k (ClassFunctions k C) :=
  Basis.mk (v := irredChar k)
    (by
      classical
      rw [Fintype.linearIndependent_iff]; intro c hc T
      have hT := congrArg (fun f : ClassFunctions k C ↦
        unitSummandHom T ≫ biproduct.ι (Center.inductionSummand (𝟙_ C)) T ≫ f.hom) hc
      simp only [ClassFunctions.sum_hom, ClassFunctions.smul_hom, ClassFunctions.zero_hom,
        Preadditive.comp_sum, Linear.comp_smul, comp_zero, unit_ι_comp_irredChar_hom,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul] at hT
      exact (mul_eq_zero.1 ((smul_eq_zero.1 hT).resolve_right
        (CategoryTheory.id_ne_zero (𝟙_ C)))).resolve_right (rightDimScalar_ne_zero_of_simple k _))
    (by
      rintro f -; classical
      choose c hc using fun S ↦ exists_eq_smul_irredCharComponent k S (biproduct.ι _ S ≫ f.hom)
      have hf : f = ∑ S : SimpleClasses C, c S • irredChar k S := by
        ext : 1; refine biproduct.hom_ext' _ _ fun T ↦ ?_
        rw [ClassFunctions.sum_hom, Preadditive.comp_sum, Finset.sum_eq_single T]
        · simp only [ClassFunctions.smul_hom, Linear.comp_smul, irredChar_hom_eq,
            biproduct.ι_π_self_assoc, hc T]
        · intro S _ hST; simp only [ClassFunctions.smul_hom, Linear.comp_smul, irredChar_hom_eq,
            biproduct.ι_π_ne_assoc _ (Ne.symm hST), zero_comp, smul_zero]
        · simp
      exact hf ▸ Submodule.sum_mem _ fun S _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩))

@[simp] theorem irredCharBasis_apply (S : SimpleClasses C) :
    irredCharBasis k C S = irredChar k S := by unfold irredCharBasis; apply Basis.mk_apply

/-- The irreducible character of `[𝟙_ C]` is `1 : ClassFunctions k C`. -/
@[simp] theorem irredChar_unit : irredChar k (SimpleClasses.classOf (𝟙_ C)) = 1 := by
  classical
  refine classFunctions_eq_of_forall_unit_ι k fun T ↦ ?_
  rw [unit_ι_comp_irredChar_hom, ClassFunctions.one_hom, Center.inductionCounitApp_def]
  by_cases h : T = SimpleClasses.classOf (𝟙_ C)
  · subst h; simp only [↓reduceIte, biproduct.ι_π_self_assoc,
      (rightDimScalar_congr k (SimpleClasses.classOfReprIso (𝟙_ C))).trans (rightDimScalar_unit k),
      one_smul]
    have htri := (congrArg (Center.inductionUnitHom (𝟙_ (Center C)) ≫ ·)
      (Center.inductionCounitApp_def (𝟙_ C))).symm.trans
      ((congrArg (· ≫ _) (Center.forgetInductionAdj_unit_app_f k (𝟙_ (Center C)))).symm.trans
        ((congrArg (_ ≫ ·) (Center.forgetInductionAdj_counit_app k (𝟙_ C))).symm.trans
          ((Center.forgetInductionAdj k C).left_triangle_components (𝟙_ (Center C)))))
    have hunit := (Center.inductionUnitHom_comp_π (𝟙_ (Center C))
      (SimpleClasses.classOf (𝟙_ C))).trans (Center.inductionUnitComponent_tensorUnit _)
    exact ((congrArg (· ≫ (Center.inductionUnitSummandIso (𝟙_ C)).hom) hunit).symm.trans
      ((Category.assoc _ _ _).trans htri)).symm
  · simp only [h, ↓reduceIte, biproduct.ι_π_ne_assoc _ h, zero_comp, comp_zero]

/-- **Fusion product of irreducible characters**: `χ_S * χ_T = ∑ U, fusionCoeff k S T U • χ_U`. -/
theorem irredChar_mul (S T : SimpleClasses C) :
    irredChar k S * irredChar k T =
      ∑ U : SimpleClasses C, (TauCeti.fusionCoeff k S T U : k) • irredChar k U := by
  classical
  let S₁ := Center.inductionSummand (𝟙_ C); let A := adjointObj C
  let uS := (ρ_ A).inv ≫ A ◁ η_ S.repr S.reprᘁ ≫ (α_ A S.repr S.reprᘁ).inv ≫
    Center.inductionβHom k (𝟙_ C) S.repr ▷ S.reprᘁ ≫ (α_ S.repr A S.reprᘁ).hom
  refine classFunctions_eq_of_forall_unit_ι k fun U ↦ ?_
  simp only [ClassFunctions.sum_hom, ClassFunctions.smul_hom, Preadditive.comp_sum,
    Linear.comp_smul, unit_ι_comp_irredChar_hom, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, smul_smul]
  have hunitS : Center.inductionUnitComponent (adjointCenterObj k C) S = uS :=
    (Center.inductionUnitComponent_def (adjointCenterObj k C) S).trans
      (congrArg (fun f : A ⊗ S.repr ⟶ S.repr ⊗ A ↦ (ρ_ A).inv ≫ A ◁ η_ S.repr S.reprᘁ ≫
        (α_ A S.repr S.reprᘁ).inv ≫ f ▷ S.reprᘁ ≫ (α_ S.repr A S.reprᘁ).hom)
          (adjointCenterObj_β_hom k C S.repr))
  have h1 : (irredChar k S * irredChar k T).hom =
      (uS ≫ (S.repr ◁ (biproduct.π S₁ T ≫ irredCharComponent T) ▷ S.reprᘁ)) ≫
        irredCharComponent S := by
    rw [ClassFunctions.mul_hom, irredChar_hom_eq k S, irredChar_hom_eq k T, biproduct.map_π_assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (S.repr ◁ _ ▷ S.reprᘁ) ≫ _)
      ((Center.inductionUnitHom_comp_π (adjointCenterObj k C) S).trans hunitS)).trans
        (Category.assoc _ _ _).symm)
  have hpinch : biproduct.ι S₁ U ≫ uS ≫
        (S.repr ◁ (biproduct.π S₁ T ≫ irredCharComponent T) ▷ S.reprᘁ) =
      (ρ_ (S₁ U)).inv ≫ S₁ U ◁ η_ S.repr S.reprᘁ ≫ (α_ (S₁ U) S.repr S.reprᘁ).inv ≫
        (Center.inductionβComponent k (𝟙_ C) S.repr U T) ▷ S.reprᘁ ≫
        (α_ S.repr (S₁ T) S.reprᘁ).hom ≫ (S.repr ◁ irredCharComponent T ▷ S.reprᘁ) := by
    dsimp only [uS]; rw [← Center.ι_whiskerRight_inductionβHom_whiskerLeft_π k (𝟙_ C) S.repr U T]
    calc _ = 𝟙 _ ⊗≫ (biproduct.ι S₁ U ▷ 𝟙_ C ≫ A ◁ η_ S.repr S.reprᘁ) ⊗≫
            Center.inductionβHom k (𝟙_ C) S.repr ▷ S.reprᘁ ⊗≫ S.repr ◁ biproduct.π S₁ T ▷ S.reprᘁ ⊗≫
            S.repr ◁ irredCharComponent T ▷ S.reprᘁ ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hprod := (congrArg (biproduct.ι S₁ U ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ irredCharComponent S) hpinch))
  let b := Module.finBasis k (U.repr ⟶ S.repr ⊗ T.repr)
  rw [hprod, Center.inductionβComponent_eq k (𝟙_ C) S.repr U T b]
  simp only [unitSummandHom, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
    Category.assoc]
  have hterm (i : Fin (Module.finrank k (U.repr ⟶ S.repr ⊗ T.repr))) :
      η_ U.repr U.reprᘁ ≫ U.repr ◁ (λ_ U.reprᘁ).inv ≫ (ρ_ (S₁ U)).inv ≫ S₁ U ◁ η_ S.repr S.reprᘁ ≫
        (α_ (S₁ U) S.repr S.reprᘁ).inv ≫ (Center.inductionTerm k (𝟙_ C) (b.homDual i) (b i)) ▷
          S.reprᘁ ≫ (α_ S.repr (S₁ T) S.reprᘁ).hom ≫
        S.repr ◁ irredCharComponent T ▷ S.reprᘁ ≫ irredCharComponent S =
      rightDimScalar k U.repr • 𝟙 (𝟙_ C) := by
    have htr := unit_comp_inductionTerm_trace k (b.homDual i) (b i)
    simp only [S₁, irredCharComponent, Category.assoc] at htr ⊢
    rw [htr, Basis.apply_comp_homDual]
    simp only [↓reduceIte, TauCeti.rightTrace_id, ← rightDimScalar_smul_id k]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, TauCeti.fusionCoeff_eq_finrank_hom k S T U]
end IrredChars

section SplitK0Equiv
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

/-- **Grothendieck ring isomorphism**: extending scalars of `SplitK0 C` from `ℤ` to `k` yields a
`k`-algebra isomorphic to `ClassFunctions k C` via `1 ⊗ₜ [S] ↦ irredChar k S`. -/
def splitK0ScalarAlgEquiv : TensorProduct ℤ k (SplitK0.{w'} C) ≃ₐ[k] ClassFunctions k C :=
  AlgEquiv.ofLinearEquiv
    (((TauCeti.SplitK0.simpleBasis.{w'} C).baseChange k).equiv
      (irredCharBasis k C) (Equiv.refl (SimpleClasses C)))
    (by
      let bK0 := (TauCeti.SplitK0.simpleBasis.{w'} C).baseChange k
      have h1 : (1 : TensorProduct ℤ k (SplitK0.{w'} C)) = bK0 (SimpleClasses.classOf (𝟙_ C)) := by
        rw [Algebra.TensorProduct.one_def, TauCeti.SplitK0.one_eq_simpleBasis]
        exact (Module.Basis.baseChange_apply _ _ _).symm
      rw [h1, Module.Basis.equiv_apply, Equiv.refl_apply, irredCharBasis_apply, irredChar_unit])
    (by
      let b0 := TauCeti.SplitK0.simpleBasis.{w'} C; let bK0 := b0.baseChange k
      let e := bK0.equiv (irredCharBasis k C) (Equiv.refl (SimpleClasses C))
      have hbilin : LinearMap.compr₂ (LinearMap.mul k (TensorProduct ℤ k (SplitK0.{w'} C)))
            e.toLinearMap =
          LinearMap.compl₁₂ (LinearMap.mul k (ClassFunctions k C)) e.toLinearMap e.toLinearMap := by
        refine bK0.ext fun S ↦ bK0.ext fun T ↦ ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearEquiv.coe_coe, e, Module.Basis.equiv_apply, Equiv.refl_apply, irredCharBasis_apply]
        rw [b0.baseChange_apply k S, b0.baseChange_apply k T, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, TauCeti.SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k S T,
          TensorProduct.tmul_sum, map_sum, irredChar_mul]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        have hsmul (n : ℕ) : (1 : k) ⊗ₜ[ℤ] ((n : ℤ) • b0 U) = (n : k) • bK0 U := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, TensorProduct.tmul_add, ih,
              Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            exact congrArg (_ + ·) (b0.baseChange_apply k U).symm
        rw [hsmul, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply, irredCharBasis_apply]
      exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y)

@[simp] theorem splitK0ScalarAlgEquiv_tmul_of_repr (S : SimpleClasses C) :
    (splitK0ScalarAlgEquiv k C : TensorProduct ℤ k (SplitK0.{w'} C) ≃ₐ[k] ClassFunctions k C)
      (1 ⊗ₜ[ℤ] TauCeti.SplitK0.of S.repr) = irredChar k S := by
  change (((TauCeti.SplitK0.simpleBasis.{w'} C).baseChange k).equiv
    (irredCharBasis k C) (Equiv.refl (SimpleClasses C)))
    (1 ⊗ₜ[ℤ] TauCeti.SplitK0.of S.repr) = irredChar k S
  have hb : (1 : k) ⊗ₜ[ℤ] TauCeti.SplitK0.of S.repr =
      (TauCeti.SplitK0.simpleBasis.{w'} C).baseChange k S := by
    rw [Module.Basis.baseChange_apply, TauCeti.SplitK0.simpleBasis_apply]
  rw [hb, Module.Basis.equiv_apply, Equiv.refl_apply, irredCharBasis_apply]

/-- Whenever `SplitK0 C` is commutative, multiplication in `ClassFunctions k C` is commutative. -/
theorem mul_comm_of_comm_splitK0 (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x)
    (f g : ClassFunctions k C) : f * g = g * f := by
  let e : TensorProduct ℤ k (SplitK0.{w'} C) ≃ₐ[k] ClassFunctions k C := splitK0ScalarAlgEquiv k C
  obtain ⟨x, rfl⟩ := e.surjective f; obtain ⟨y, rfl⟩ := e.surjective g
  rw [← map_mul, ← map_mul]; congr 1
  have hmul : LinearMap.mul k (TensorProduct ℤ k (SplitK0.{w'} C)) =
      (LinearMap.mul k (TensorProduct ℤ k (SplitK0.{w'} C))).flip := by
    let bK0 := (TauCeti.SplitK0.simpleBasis.{w'} C).baseChange k
    refine bK0.ext fun S ↦ bK0.ext fun T ↦ ?_
    simp only [LinearMap.mul_apply', LinearMap.flip_apply, bK0, Module.Basis.baseChange_apply,
      Algebra.TensorProduct.tmul_mul_tmul, hcomm]
  exact LinearMap.congr_fun (LinearMap.congr_fun hmul x) y

/-- Commutative ring structure on `ClassFunctions k C` when `SplitK0 C` is commutative. -/
@[instance_reducible]
def commRingClassFunctionsOfCommSplitK0 (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x) :
    CommRing (ClassFunctions k C) :=
  { instRingClassFunctions k C with mul_comm := mul_comm_of_comm_splitK0 k C hcomm }

/-- Commutative ring structure on `End (adjointCenterObj k C)` when `SplitK0 C` is commutative. -/
@[instance_reducible]
def commRingEndAdjointCenterObjOfCommSplitK0 (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x) :
    CommRing (End (adjointCenterObj k C)) :=
  { (inferInstance : Ring (End (adjointCenterObj k C))) with
    mul_comm := fun φ ψ ↦ by
      obtain ⟨f, rfl⟩ := (classFunctionsAlgEquivEnd k C).surjective φ
      obtain ⟨g, rfl⟩ := (classFunctionsAlgEquivEnd k C).surjective ψ
      rw [← map_mul, ← map_mul, mul_comm_of_comm_splitK0 k C hcomm] }
end SplitK0Equiv

/-! ### Central elements, primitive central idempotents, and categorical integrals -/

section CentralIdempotentDefs
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [Fintype (SimpleClasses C)]
/-- The **primitive central idempotent** `E_S : CentralElements k C` associated to `S`. -/
def centralIdempotent (S : SimpleClasses C) : CentralElements k C where
  hom := Center.inductionUnitComponent (𝟙_ (Center C)) S ≫
    biproduct.ι (Center.inductionSummand (𝟙_ C)) S

/-- Defining formula for `(centralIdempotent k S).hom`. -/
theorem centralIdempotent_hom (S : SimpleClasses C) :
    (centralIdempotent k S).hom = Center.inductionUnitComponent (𝟙_ (Center C)) S ≫
      biproduct.ι (Center.inductionSummand (𝟙_ C)) S := (rfl)

variable (C) in
/-- The **idempotent integral** `Λ_C = E_{[𝟙_ C]} : CentralElements k C` of `C`. -/
def idempotentIntegral [Simple (𝟙_ C)] : CentralElements k C :=
  centralIdempotent k (SimpleClasses.classOf (𝟙_ C))

variable (C) in
/-- Defining formula for `idempotentIntegral`. -/
theorem idempotentIntegral_def [Simple (𝟙_ C)] :
    idempotentIntegral k C = centralIdempotent k (SimpleClasses.classOf (𝟙_ C)) := (rfl)
end CentralIdempotentDefs

section ScaledIntegralDef
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
/-- The **scaled integral** `Λ̂_C = globalDimScalar k C • Λ_C` of a pivotal fusion category `C`. -/
def scaledIntegral : CentralElements k C := Center.globalDimScalar k C • idempotentIntegral k C

/-- Defining formula for `scaledIntegral`. -/
theorem scaledIntegral_def :
    scaledIntegral k C = Center.globalDimScalar k C • idempotentIntegral k C := (rfl)
end ScaledIntegralDef

section CentralElementsAlgebra
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] in
private theorem centralIdempotent_hom_eq_unitSummandHom (S : SimpleClasses C) :
    (centralIdempotent k S).hom =
      unitSummandHom S ≫ biproduct.ι (Center.inductionSummand (𝟙_ C)) S := by
  rw [centralIdempotent_hom, Center.inductionUnitComponent_tensorUnit]; rfl

omit [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] in
private theorem exists_eq_smul_unitSummandHom (S : SimpleClasses C)
    (g : 𝟙_ C ⟶ Center.inductionSummand (𝟙_ C) S) : ∃ c : k, g = c • unitSummandHom S := by
  let e : (S.repr ⟶ S.repr) ≃ₗ[k] (𝟙_ C ⟶ S.repr ⊗ S.reprᘁ) :=
    (Linear.homCongr k (λ_ S.repr).symm (Iso.refl S.repr)).trans
      (TauCeti.tensorRightHomLinearEquiv k (𝟙_ C) S.repr S.reprᘁ S.repr)
  have he_id : e (𝟙 S.repr) = η_ S.repr S.reprᘁ := by
    simp only [e, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      TauCeti.tensorRightHomLinearEquiv_apply, tensorRightHomEquiv, Equiv.coe_fn_mk]; monoidal
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (e.symm (g ≫ S.repr ◁ (λ_ S.reprᘁ).hom))
  have hg : g ≫ S.repr ◁ (λ_ S.reprᘁ).hom = c • η_ S.repr S.reprᘁ :=
    (e.apply_symm_apply _).symm.trans (by rw [← hc, map_smul, he_id])
  exact ⟨c, by
    simpa only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id, Linear.smul_comp, unitSummandHom] using
      congrArg (· ≫ S.repr ◁ (λ_ S.reprᘁ).inv) hg⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] in
private theorem unitSummandHom_ne_zero (S : SimpleClasses C) : unitSummandHom S ≠ 0 := fun h ↦
  TauCeti.coevaluation_ne_zero (Simple.not_isZero S.repr) <| by
    simpa only [unitSummandHom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id, zero_comp] using congrArg (· ≫ S.repr ◁ (λ_ S.reprᘁ).hom) h

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
variable (C) in
/-- The primitive central idempotents `centralIdempotent k S` form a `k`-basis of
`CentralElements k C`. -/
def centralIdempotentBasis : Module.Basis (SimpleClasses C) k (CentralElements k C) :=
  Basis.mk (v := centralIdempotent k)
    (by
      classical
      rw [Fintype.linearIndependent_iff]; intro c hc T
      have hT := congrArg (fun a : CentralElements k C ↦
        a.hom ≫ biproduct.π (Center.inductionSummand (𝟙_ C)) T) hc
      simp only [CentralElements.sum_hom, CentralElements.smul_hom, CentralElements.zero_hom,
        Preadditive.sum_comp, Linear.smul_comp, zero_comp] at hT
      rw [Finset.sum_eq_single T] at hT
      · rw [centralIdempotent_hom_eq_unitSummandHom, Category.assoc, biproduct.ι_π_self,
          Category.comp_id] at hT
        exact (smul_eq_zero.1 hT).resolve_right (unitSummandHom_ne_zero T)
      · intro S _ hST; simp only [centralIdempotent_hom_eq_unitSummandHom, Category.assoc,
          biproduct.ι_π_ne _ hST, comp_zero, smul_zero]
      · simp)
    (by
      rintro a -; classical
      choose c hc using fun S ↦ exists_eq_smul_unitSummandHom k S (a.hom ≫ biproduct.π _ S)
      have ha : a = ∑ S : SimpleClasses C, c S • centralIdempotent k S := by
        ext : 1; refine biproduct.hom_ext _ _ fun T ↦ ?_
        rw [CentralElements.sum_hom, Preadditive.sum_comp, Finset.sum_eq_single T]
        · simp only [CentralElements.smul_hom, Linear.smul_comp,
            centralIdempotent_hom_eq_unitSummandHom, Category.assoc, biproduct.ι_π_self,
            Category.comp_id, hc T]
        · intro S _ hST; simp only [CentralElements.smul_hom, Linear.smul_comp,
            centralIdempotent_hom_eq_unitSummandHom, Category.assoc, biproduct.ι_π_ne _ hST,
            comp_zero, smul_zero]
        · simp
      exact ha ▸ Submodule.sum_mem _ fun S _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩))

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
@[simp] theorem centralIdempotentBasis_apply (S : SimpleClasses C) :
    centralIdempotentBasis k C S = centralIdempotent k S := by
  unfold centralIdempotentBasis; apply Basis.mk_apply

variable (C) in
/-- Multiplication morphism `adjointObj C ⊗ adjointObj C ⟶ adjointObj C` of Shimizu's adjoint
algebra, induced by the lax monoidal structure of `Center.induction k C`. -/
def adjointMul : adjointObj C ⊗ adjointObj C ⟶ adjointObj C :=
  (Functor.LaxMonoidal.μ (Center.induction k C) (𝟙_ C) (𝟙_ C)).f ≫
    Center.inductionMap (λ_ (𝟙_ C)).hom

variable (C) in
/-- Defining formula for `adjointMul`. -/
theorem adjointMul_def :
    adjointMul k C = (Functor.LaxMonoidal.μ (Center.induction k C) (𝟙_ C) (𝟙_ C)).f ≫
      Center.inductionMap (λ_ (𝟙_ C)).hom := (rfl)

variable (C) in
private def adjointLeftMul (a : CentralElements k C) : adjointObj C ⟶ adjointObj C :=
  (λ_ (adjointObj C)).inv ≫ a.hom ▷ adjointObj C ≫ adjointMul k C

private theorem adjointLeftMul_sum {ι : Type*} (s : Finset ι) (a : ι → CentralElements k C) :
    adjointLeftMul k C (∑ i ∈ s, a i) = ∑ i ∈ s, adjointLeftMul k C (a i) :=
  map_sum ({ toFun := adjointLeftMul k C
             map_zero' := by simp only [adjointLeftMul, CentralElements.zero_hom,
               MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
             map_add' := fun x y ↦ by simp only [adjointLeftMul, CentralElements.add_hom,
               MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add] } :
    CentralElements k C →+ (adjointObj C ⟶ adjointObj C)) a s

variable (C) in
instance instOneCentralElements : One (CentralElements k C) :=
  ⟨⟨(Functor.LaxMonoidal.ε (Center.induction k C)).f⟩⟩

variable (C) in
instance instMulCentralElements : Mul (CentralElements k C) :=
  ⟨fun a b ↦ ⟨(λ_ (𝟙_ C)).inv ≫ (a.hom ⊗ₘ b.hom) ≫ adjointMul k C⟩⟩

@[simp] theorem CentralElements.one_hom :
    (1 : CentralElements k C).hom = Center.inductionUnitHom (𝟙_ (Center C)) :=
  Center.induction_ε_f k

/-- Convolution multiplication in `CentralElements k C` on underlying morphisms. -/
theorem CentralElements.mul_hom (a b : CentralElements k C) :
    (a * b).hom = (λ_ (𝟙_ C)).inv ≫ (a.hom ⊗ₘ b.hom) ≫ adjointMul k C := (rfl)

private theorem CentralElements.mul_hom_eq_adjointLeftMul (a b : CentralElements k C) :
    (a * b).hom = b.hom ≫ adjointLeftMul k C a := by
  rw [CentralElements.mul_hom, adjointLeftMul, tensorHom_def']; monoidal

/-- The primitive central idempotents sum to `1` in `CentralElements k C`. -/
theorem sum_centralIdempotent : ∑ S : SimpleClasses C, centralIdempotent k S = 1 := by
  ext : 1; refine biproduct.hom_ext _ _ fun T ↦ ?_; classical
  rw [CentralElements.sum_hom, Preadditive.sum_comp, Finset.sum_eq_single T]
  · rw [centralIdempotent_hom_eq_unitSummandHom, Category.assoc, biproduct.ι_π_self,
      Category.comp_id, CentralElements.one_hom]
    exact ((Center.inductionUnitHom_comp_π (𝟙_ (Center C)) T).trans
      (Center.inductionUnitComponent_tensorUnit T)).symm
  · intro S _ hST
    rw [centralIdempotent_hom_eq_unitSummandHom, Category.assoc, biproduct.ι_π_ne _ hST, comp_zero]
  · simp

private theorem adjointLeftMul_one : adjointLeftMul k C 1 = 𝟙 (adjointObj C) := by
  have hun : (λ_ (adjointObj C)).inv ≫ (1 : CentralElements k C).hom ▷ adjointObj C ≫
      (Functor.LaxMonoidal.μ (Center.induction k C) (𝟙_ C) (𝟙_ C)).f =
      Center.inductionMap (λ_ (𝟙_ C)).inv :=
    (congrArg (· ≫ _) (Center.leftUnitor_inv_f (adjointCenterObj k C)).symm).trans
      ((congrArg Center.Hom.f
        (Functor.LaxMonoidal.left_unitality_inv (Center.induction k C) (𝟙_ C))).trans
        (Center.induction_map_f k (𝟙_ C) (λ_ (𝟙_ C)).inv))
  have hcomp : (Center.induction k C).map (λ_ (𝟙_ C)).inv ≫
      (Center.induction k C).map (λ_ (𝟙_ C)).hom = 𝟙 (adjointCenterObj k C) := by
    rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
  have hmap : Center.inductionMap (λ_ (𝟙_ C)).inv ≫ Center.inductionMap (λ_ (𝟙_ C)).hom =
      𝟙 (adjointObj C) :=
    (congrArg₂ CategoryStruct.comp (Center.induction_map_f k (𝟙_ C) (λ_ (𝟙_ C)).inv).symm
      (Center.induction_map_f k (𝟙_ C ⊗ 𝟙_ C) (λ_ (𝟙_ C)).hom).symm).trans
        (congrArg Center.Hom.f hcomp)
  exact (congrArg ((λ_ (adjointObj C)).inv ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Center.inductionMap (λ_ (𝟙_ C)).hom) hun).trans hmap))

private theorem adjointLeftMul_centralIdempotent_comp_π_of_ne {S U : SimpleClasses C}
    (hSU : S ≠ U) :
    adjointLeftMul k C (centralIdempotent k S) ≫
      biproduct.π (Center.inductionSummand (𝟙_ C)) U = 0 := by
  let S₀ := SimpleClasses.classOf (𝟙_ C); let S₁ := Center.inductionSummand (𝟙_ C)
  let A := adjointObj C; let β₁ := Center.inductionβHom k (𝟙_ C) U.repr
  let β₂ := (α_ A A U.repr).hom ≫ A ◁ β₁ ≫ (α_ A U.repr A).inv ≫ β₁ ▷ A ≫ (α_ U.repr A A).hom
  let Rmid := (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η_ U.repr U.reprᘁ ≫ (α_ (A ⊗ A) U.repr U.reprᘁ).inv ≫
    β₂ ▷ U.reprᘁ ≫ (α_ U.repr (A ⊗ A) U.reprᘁ).hom
  have hβten : ((adjointCenterObj k C ⊗ adjointCenterObj k C).2.β U.repr).hom = β₂ :=
    (congrArg Iso.hom (Center.tensor_β (adjointCenterObj k C) (adjointCenterObj k C) U.repr)).trans
      (congrArg (fun g : A ⊗ U.repr ⟶ U.repr ⊗ A ↦ (α_ A A U.repr).hom ≫ A ◁ g ≫
        ((α_ A U.repr A).inv ≫ (g ▷ A ≫ (α_ U.repr A A).hom))) (adjointCenterObj_β_hom k C U.repr))
  have hunit : Center.inductionUnitComponent (adjointCenterObj k C ⊗ adjointCenterObj k C) U =
      Rmid := (Center.inductionUnitComponent_def _ U).trans
    (congrArg (fun g : (A ⊗ A) ⊗ U.repr ⟶ U.repr ⊗ (A ⊗ A) ↦ (ρ_ (A ⊗ A)).inv ≫
      (A ⊗ A) ◁ η_ U.repr U.reprᘁ ≫ (α_ (A ⊗ A) U.repr U.reprᘁ).inv ≫ g ▷ U.reprᘁ ≫
      (α_ U.repr (A ⊗ A) U.reprᘁ).hom) hβten)
  have hμ : adjointMul k C ≫ biproduct.π S₁ U =
      Rmid ≫ U.repr ◁ (Center.inductionCounitApp (𝟙_ C) ⊗ₘ Center.inductionCounitApp (𝟙_ C)) ▷
        U.reprᘁ ≫ U.repr ◁ (λ_ (𝟙_ C)).hom ▷ U.reprᘁ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (biproduct.map_π _ U)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.repr ◁ (λ_ (𝟙_ C)).hom ▷ U.reprᘁ)
        ((Center.induction_μ_f_comp_π k (𝟙_ C) (𝟙_ C) U).trans (congrArg (· ≫ _) hunit))).trans
          (Category.assoc _ _ _))))
  clear hβten hunit
  have hzero : Center.inductionβComponent k (𝟙_ C) U.repr S S₀ = 0 := by
    rw [Center.inductionβComponent_eq k (𝟙_ C) U.repr S S₀
      (Module.finBasis k (S.repr ⟶ U.repr ⊗ S₀.repr))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have horth := SimpleClasses.homOrthogonal_repr (D := C) hSU
    let eU := whiskerLeftIso U.repr (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫ ρ_ U.repr
    rw [← Category.comp_id (Module.finBasis k _ i), ← eU.hom_inv_id, ← Category.assoc,
      Subsingleton.elim (_ ≫ eU.hom) 0, zero_comp, map_zero]
  set π₀ := biproduct.π S₁ S₀; set u₀ := (Center.inductionUnitSummandIso (𝟙_ C)).hom
  have hpinch : biproduct.ι S₁ S ▷ U.repr ≫ β₁ ≫ U.repr ◁ π₀ = 0 := by
    rw [Center.ι_whiskerRight_inductionβHom_whiskerLeft_π, hzero]
  have hβ : biproduct.ι S₁ S ▷ A ≫ Rmid ≫
      U.repr ◁ (Center.inductionCounitApp (𝟙_ C) ⊗ₘ Center.inductionCounitApp (𝟙_ C)) ▷ U.reprᘁ =
      0 := by
    dsimp only [Rmid, β₂]; rw [Center.inductionCounitApp_def, tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ ((biproduct.ι S₁ S ▷ A) ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η_ U.repr U.reprᘁ) ⊗≫
              (A ◁ β₁) ▷ U.reprᘁ ⊗≫ (β₁ ▷ A) ▷ U.reprᘁ ⊗≫ U.repr ◁ ((π₀ ≫ u₀) ▷ A) ▷ U.reprᘁ ⊗≫
              U.repr ◁ (𝟙_ C ◁ (π₀ ≫ u₀)) ▷ U.reprᘁ ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (S₁ S ⊗ A) ◁ η_ U.repr U.reprᘁ ⊗≫ (biproduct.ι S₁ S ▷ (A ⊗ U.repr) ≫ A ◁ β₁) ▷
            U.reprᘁ ⊗≫ (β₁ ▷ A) ▷ U.reprᘁ ⊗≫ (U.repr ◁ π₀ ▷ A) ▷ U.reprᘁ ⊗≫
            (U.repr ◁ u₀ ▷ A) ▷ U.reprᘁ ⊗≫ U.repr ◁ (𝟙_ C ◁ (π₀ ≫ u₀)) ▷ U.reprᘁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (biproduct.ι S₁ S ▷ A) (η_ U.repr U.reprᘁ)]; monoidal
      _ = 𝟙 _ ⊗≫ (S₁ S ⊗ A) ◁ η_ U.repr U.reprᘁ ⊗≫ (S₁ S ◁ β₁) ▷ U.reprᘁ ⊗≫
            (biproduct.ι S₁ S ▷ U.repr ≫ β₁ ≫ U.repr ◁ π₀) ▷ A ▷ U.reprᘁ ⊗≫
            (U.repr ◁ u₀ ▷ A) ▷ U.reprᘁ ⊗≫ U.repr ◁ (𝟙_ C ◁ (π₀ ≫ u₀)) ▷ U.reprᘁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (biproduct.ι S₁ S) β₁]; monoidal
      _ = 0 := by
        rw [hpinch]; simp only [monoidalComp, MonoidalPreadditive.zero_whiskerRight,
          zero_comp, comp_zero]
  rw [adjointLeftMul, centralIdempotent_hom_eq_unitSummandHom, comp_whiskerRight, Category.assoc,
    Category.assoc, Category.assoc, hμ]
  have hassoc : biproduct.ι S₁ S ▷ A ≫ (Rmid ≫ U.repr ◁ (Center.inductionCounitApp (𝟙_ C) ⊗ₘ
      Center.inductionCounitApp (𝟙_ C)) ▷ U.reprᘁ ≫ U.repr ◁ (λ_ (𝟙_ C)).hom ▷ U.reprᘁ) = 0 :=
    (congrArg (biproduct.ι S₁ S ▷ A ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc (biproduct.ι S₁ S ▷ A) _ _).symm.trans
        ((congrArg (· ≫ _) hβ).trans zero_comp))
  rw [hassoc, comp_zero, comp_zero]

/-- Left multiplication by `centralIdempotent k S` on `adjointObj C` is the `S`-summand projector
`π_S ≫ ι_S`. -/
theorem centralIdempotent_whiskerRight_adjointMul (S : SimpleClasses C) :
    (λ_ (adjointObj C)).inv ≫ (centralIdempotent k S).hom ▷ adjointObj C ≫ adjointMul k C =
      biproduct.π (Center.inductionSummand (𝟙_ C)) S ≫
        biproduct.ι (Center.inductionSummand (𝟙_ C)) S := by
  classical
  change adjointLeftMul k C (centralIdempotent k S) = _
  have hsum : ∑ T : SimpleClasses C, adjointLeftMul k C (centralIdempotent k T) =
      𝟙 (adjointObj C) := by rw [← adjointLeftMul_sum, sum_centralIdempotent, adjointLeftMul_one]
  have hπ : adjointLeftMul k C (centralIdempotent k S) ≫
      biproduct.π (Center.inductionSummand (𝟙_ C)) S = biproduct.π _ S := by
    have h1 := congrArg (· ≫ biproduct.π (Center.inductionSummand (𝟙_ C)) S) hsum
    rw [Category.id_comp, Preadditive.sum_comp, Finset.sum_eq_single S] at h1
    · exact h1
    · intro T _ hTS; exact adjointLeftMul_centralIdempotent_comp_π_of_ne k hTS
    · simp
  calc adjointLeftMul k C (centralIdempotent k S)
      = adjointLeftMul k C (centralIdempotent k S) ≫ ∑ U : SimpleClasses C,
          biproduct.π (Center.inductionSummand (𝟙_ C)) U ≫ biproduct.ι _ U := by
        simp only [biproduct.total, Category.comp_id]
    _ = ∑ U : SimpleClasses C, (adjointLeftMul k C (centralIdempotent k S) ≫ biproduct.π _ U) ≫
          biproduct.ι _ U := by simp only [Preadditive.comp_sum, Category.assoc]
    _ = _ := by
        rw [Finset.sum_eq_single S]; · rw [hπ]
        · intro U _ hUS
          rw [adjointLeftMul_centralIdempotent_comp_π_of_ne k (Ne.symm hUS), zero_comp]
        · simp

/-- **Orthogonality of primitive central idempotents**: `E_S * E_T = δ_{S, T} E_S`. -/
theorem centralIdempotent_mul [DecidableEq (SimpleClasses C)] (S T : SimpleClasses C) :
    centralIdempotent k S * centralIdempotent k T =
      if S = T then centralIdempotent k S else 0 := by
  ext : 1; rw [CentralElements.mul_hom_eq_adjointLeftMul, adjointLeftMul,
    centralIdempotent_whiskerRight_adjointMul, centralIdempotent_hom_eq_unitSummandHom]
  by_cases h : S = T
  · subst h; simp only [↓reduceIte, centralIdempotent_hom_eq_unitSummandHom, Category.assoc,
      biproduct.ι_π_self_assoc]
  · simp only [h, ↓reduceIte, CentralElements.zero_hom, Category.assoc,
      biproduct.ι_π_ne_assoc _ (Ne.symm h), zero_comp, comp_zero]

private theorem centralElements_smul_mul (r : k) (a b : CentralElements k C) :
    (r • a) * b = r • (a * b) := by
  ext : 1; simp only [CentralElements.mul_hom, CentralElements.smul_hom, tensorHom_def,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

private theorem centralElements_mul_smul (r : k) (a b : CentralElements k C) :
    a * (r • b) = r • (a * b) := by
  ext : 1; simp only [CentralElements.mul_hom, CentralElements.smul_hom, tensorHom_def,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

private def centralMulBilin :
    CentralElements k C →ₗ[k] CentralElements k C →ₗ[k] CentralElements k C :=
  LinearMap.mk₂ k (· * ·)
    (fun a b c ↦ by ext : 1; simp only [CentralElements.mul_hom, CentralElements.add_hom,
      tensorHom_def, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]) (fun r a b ↦ centralElements_smul_mul k r a b)
    (fun a b c ↦ by ext : 1; simp only [CentralElements.mul_hom, CentralElements.add_hom,
      tensorHom_def, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]) (fun r a b ↦ centralElements_mul_smul k r a b)

private theorem centralIdempotentBasis_equivFun_one :
    (centralIdempotentBasis k C).equivFun 1 = 1 := by
  classical
  ext S
  have h1 : (1 : CentralElements k C) = ∑ T : SimpleClasses C, centralIdempotentBasis k C T := by
    simp only [centralIdempotentBasis_apply, sum_centralIdempotent]
  rw [h1, map_sum, Finset.sum_apply, Finset.sum_eq_single S]
  · simp only [Module.Basis.equivFun_self, ↓reduceIte, Pi.one_apply]
  · intro T _ hTS; simp only [Module.Basis.equivFun_self, hTS, ↓reduceIte]
  · simp

private theorem centralIdempotentBasis_equivFun_mul (a b : CentralElements k C) :
    (centralIdempotentBasis k C).equivFun (a * b) =
      (centralIdempotentBasis k C).equivFun a * (centralIdempotentBasis k C).equivFun b := by
  classical
  let bCE := centralIdempotentBasis k C; let e := bCE.equivFun.toLinearMap
  have hbilin : LinearMap.compr₂ (centralMulBilin k) e =
      LinearMap.compl₁₂ (LinearMap.mul k (SimpleClasses C → k)) e e := by
    refine bCE.ext fun S ↦ bCE.ext fun T ↦ ?_; ext U
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    simp only [e, LinearEquiv.coe_coe, Module.Basis.equivFun_self, Pi.mul_apply,
      centralMulBilin, LinearMap.mk₂_apply]
    rw [centralIdempotentBasis_apply, centralIdempotentBasis_apply, centralIdempotent_mul]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte, ← centralIdempotentBasis_apply k S, bCE, Module.Basis.equivFun_self]
      split_ifs <;> simp
    · simp only [hST, ↓reduceIte, map_zero, Pi.zero_apply]
      split_ifs with h1 h2
      · exact False.elim (hST (h1.trans h2.symm))
      · exact (mul_zero _).symm
      · exact (zero_mul _).symm
      · exact (zero_mul _).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun hbilin a) b

variable (C) in
instance instPowNatCentralElements : Pow (CentralElements k C) ℕ :=
  ⟨fun a n ↦ (centralIdempotentBasis k C).equivFun.symm
    ((centralIdempotentBasis k C).equivFun a ^ n)⟩

variable (C) in
instance instNatCastCentralElements : NatCast (CentralElements k C) :=
  ⟨fun n ↦ (centralIdempotentBasis k C).equivFun.symm n⟩

variable (C) in
instance instIntCastCentralElements : IntCast (CentralElements k C) :=
  ⟨fun n ↦ (centralIdempotentBasis k C).equivFun.symm n⟩

variable (C) in
instance instCommRingCentralElements : CommRing (CentralElements k C) :=
  Function.Injective.commRing (centralIdempotentBasis k C).equivFun
    (centralIdempotentBasis k C).equivFun.injective (map_zero _)
    (by exact centralIdempotentBasis_equivFun_one k) (map_add _)
    (by exact centralIdempotentBasis_equivFun_mul k) (map_neg _) (map_sub _)
    (fun n a ↦ map_nsmul _ n a) (fun n a ↦ map_zsmul _ n a)
    (fun _ _ ↦ (centralIdempotentBasis k C).equivFun.apply_symm_apply _)
    (fun _ ↦ (centralIdempotentBasis k C).equivFun.apply_symm_apply _)
    (fun _ ↦ (centralIdempotentBasis k C).equivFun.apply_symm_apply _)

variable (C) in
instance instAlgebraCentralElements : Algebra k (CentralElements k C) :=
  Algebra.ofModule (by exact centralElements_smul_mul k) (by exact centralElements_mul_smul k)

variable (C) in
/-- Coordinate `k`-algebra isomorphism `CentralElements k C ≃ₐ[k] (SimpleClasses C → k)`. -/
def centralElementsAlgEquivPi : CentralElements k C ≃ₐ[k] (SimpleClasses C → k) :=
  AlgEquiv.ofLinearEquiv (centralIdempotentBasis k C).equivFun
    (by exact centralIdempotentBasis_equivFun_one k)
    (by exact centralIdempotentBasis_equivFun_mul k)

/-- The `S`-th **central character** `ω_S : CentralElements k C →ₐ[k] k`. -/
def centralElementChar (S : SimpleClasses C) : CentralElements k C →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : SimpleClasses C ↦ k) S).comp (centralElementsAlgEquivPi k C).toAlgHom

@[simp] theorem centralElementChar_centralIdempotent [DecidableEq (SimpleClasses C)]
    (S T : SimpleClasses C) :
    centralElementChar k S (centralIdempotent k T) = if T = S then 1 else 0 := by
  change (centralIdempotentBasis k C).equivFun (centralIdempotent k T) S = _
  rw [← centralIdempotentBasis_apply k T, Module.Basis.equivFun_self]

/-- Expansion of `a : CentralElements k C` along `centralIdempotent k S`. -/
theorem eq_sum_centralElementChar_smul (a : CentralElements k C) :
    a = ∑ S : SimpleClasses C, centralElementChar k S a • centralIdempotent k S := by
  simpa [centralElementChar, centralElementsAlgEquivPi] using
    ((centralIdempotentBasis k C).sum_equivFun a).symm

/-- Multiplying `a` by `centralIdempotent k S` scales `centralIdempotent k S` by `ω_S(a)`. -/
theorem mul_centralIdempotent (a : CentralElements k C) (S : SimpleClasses C) :
    a * centralIdempotent k S = centralElementChar k S a • centralIdempotent k S := by
  classical
  conv_lhs => rw [eq_sum_centralElementChar_smul k a]
  rw [Finset.sum_mul, Finset.sum_eq_single S]
  · rw [smul_mul_assoc, centralIdempotent_mul]; simp only [↓reduceIte]
  · intro T _ hTS
    rw [smul_mul_assoc, centralIdempotent_mul]; simp only [hTS, ↓reduceIte, smul_zero]
  · simp

@[simp] theorem idempotentIntegral_mul_self :
    idempotentIntegral k C * idempotentIntegral k C = idempotentIntegral k C := by
  classical
  rw [idempotentIntegral_def, centralIdempotent_mul]; simp only [↓reduceIte]

/-- **Integral absorption**: `a * Λ_C = ω_{[𝟙_ C]}(a) • Λ_C`. -/
theorem mul_idempotentIntegral (a : CentralElements k C) :
    a * idempotentIntegral k C =
      centralElementChar k (SimpleClasses.classOf (𝟙_ C)) a • idempotentIntegral k C :=
  mul_centralIdempotent k a (SimpleClasses.classOf (𝟙_ C))
end CentralElementsAlgebra

/-! ### Canonical pairing, cointegral, module action, antipode, and Shimizu Fourier transform -/

section CanonicalPairing
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [Fintype (SimpleClasses C)]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
/-- The **canonical `k`-bilinear pairing** `⟨f, a⟩ = scalar(a.hom ≫ f.hom)` between
`ClassFunctions k C` and `CentralElements k C`. -/
def canonicalPairing : ClassFunctions k C →ₗ[k] CentralElements k C →ₗ[k] k :=
  LinearMap.mk₂ k (fun f a ↦ endAlgEquivOfSimple k (𝟙_ C) (End.of (a.hom ≫ f.hom)))
    (fun f g a ↦ by
      rw [ClassFunctions.add_hom, Preadditive.comp_add]; exact map_add
        (endAlgEquivOfSimple k (𝟙_ C)) (End.of (a.hom ≫ f.hom)) (End.of (a.hom ≫ g.hom)))
    (fun r f a ↦ by
      rw [ClassFunctions.smul_hom, Linear.comp_smul]
      exact map_smul (endAlgEquivOfSimple k (𝟙_ C)) r (End.of (a.hom ≫ f.hom)))
    (fun f a b ↦ by
      rw [CentralElements.add_hom, Preadditive.add_comp]; exact map_add
        (endAlgEquivOfSimple k (𝟙_ C)) (End.of (a.hom ≫ f.hom)) (End.of (b.hom ≫ f.hom)))
    (fun r f a ↦ by
      rw [CentralElements.smul_hom, Linear.smul_comp]
      exact map_smul (endAlgEquivOfSimple k (𝟙_ C)) r (End.of (a.hom ≫ f.hom)))

@[simp] theorem canonicalPairing_apply (f : ClassFunctions k C) (a : CentralElements k C) :
    canonicalPairing k C f a = endAlgEquivOfSimple k (𝟙_ C) (End.of (a.hom ≫ f.hom)) := (rfl)
end CanonicalPairing

section PairingCointegralFourier
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] in
/-- **Orthogonality of characters and central idempotents**: `⟨χ_S, E_T⟩ = δ_{S, T} d_R(S)`. -/
theorem canonicalPairing_irredChar_centralIdempotent [DecidableEq (SimpleClasses C)]
    (S T : SimpleClasses C) :
    canonicalPairing k C (irredChar k S) (centralIdempotent k T) =
      if S = T then rightDimScalar k S.repr else 0 := by
  rw [canonicalPairing_apply]; refine (endAlgEquivOfSimple_apply_eq_iff _ _).2 ?_
  change (centralIdempotent k T).hom ≫ (irredChar k S).hom = _
  rw [centralIdempotent_hom_eq_unitSummandHom, Category.assoc, unit_ι_comp_irredChar_hom k]
  by_cases h : S = T
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte, zero_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] in
/-- In a spherical category, `⟨χ_S, E_T⟩ = δ_{S, T} d_L(S)`. -/
theorem canonicalPairing_irredChar_centralIdempotent_of_spherical [SphericalCategory C]
    [DecidableEq (SimpleClasses C)] (S T : SimpleClasses C) :
    canonicalPairing k C (irredChar k S) (centralIdempotent k T) =
      if S = T then leftDimScalar k S.repr else 0 := by
  rw [canonicalPairing_irredChar_centralIdempotent, leftDimScalar_eq_rightDimScalar]

omit [PivotalCategory C] in
/-- The **augmentation character** `ε_C = 1 : ClassFunctions k C` of `C`. -/
def augmentationChar : ClassFunctions k C := 1

omit [PivotalCategory C] in
/-- Defining formula for `augmentationChar`. -/
theorem augmentationChar_def : augmentationChar k C = 1 := (rfl)

/-- Pairing with `augmentationChar k C` recovers `centralElementChar k [𝟙_ C]`. -/
theorem canonicalPairing_augmentationChar (a : CentralElements k C) :
    canonicalPairing k C (augmentationChar k C) a =
      centralElementChar k (SimpleClasses.classOf (𝟙_ C)) a := by
  classical
  conv_lhs => rw [eq_sum_centralElementChar_smul k a]
  rw [augmentationChar_def, ← irredChar_unit k, map_sum,
    Finset.sum_eq_single (SimpleClasses.classOf (𝟙_ C))]
  · rw [map_smul, canonicalPairing_irredChar_centralIdempotent]
    simp only [↓reduceIte, (rightDimScalar_congr k (SimpleClasses.classOfReprIso (𝟙_ C))).trans
      (rightDimScalar_unit k), smul_eq_mul, mul_one]
  · intro T _ hT; rw [map_smul, canonicalPairing_irredChar_centralIdempotent]
    simp only [Ne.symm hT, ↓reduceIte, smul_zero]
  · simp

/-- Multiplying `a` by `idempotentIntegral k C` scales by `⟨augmentationChar k C, a⟩`. -/
theorem mul_idempotentIntegral_eq_augmentationChar (a : CentralElements k C) :
    a * idempotentIntegral k C =
      canonicalPairing k C (augmentationChar k C) a • idempotentIntegral k C := by
  rw [canonicalPairing_augmentationChar, mul_idempotentIntegral]

/-- The **normalized two-sided cointegral**
`λ_C = (globalDimScalar k C)⁻¹ • ∑ S, leftDimScalar k S.repr • irredChar k S`. -/
def normalizedCointegral : ClassFunctions k C :=
  (Center.globalDimScalar k C)⁻¹ • ∑ S : SimpleClasses C, leftDimScalar k S.repr • irredChar k S

/-- Defining formula for `normalizedCointegral`. -/
theorem normalizedCointegral_def :
    normalizedCointegral k C = (Center.globalDimScalar k C)⁻¹ •
      ∑ S : SimpleClasses C, leftDimScalar k S.repr • irredChar k S := (rfl)

/-- `(normalizedCointegral k C).hom` coincides with
`(Center.maschkeRetraction k (𝟙_ (Center C))).f`. -/
theorem normalizedCointegral_hom_eq_maschkeRetraction_f :
    (normalizedCointegral k C).hom = (Center.maschkeRetraction k (𝟙_ (Center C))).f := by
  rw [normalizedCointegral_def, ClassFunctions.smul_hom, Center.maschkeRetraction_f]
  congr 1; refine biproduct.hom_ext' _ _ fun S ↦ ?_
  have hlhs : biproduct.ι (Center.inductionSummand (𝟙_ C)) S ≫
      (∑ T : SimpleClasses C, leftDimScalar k T.repr • irredChar k T).hom =
      leftDimScalar k S.repr • irredCharComponent S := by
    classical
    rw [ClassFunctions.sum_hom, Preadditive.comp_sum, Finset.sum_eq_single S]
    · simp only [ClassFunctions.smul_hom, Linear.comp_smul, irredChar_hom_eq,
        biproduct.ι_π_self_assoc]
    · intro T _ hTS; simp only [ClassFunctions.smul_hom, Linear.comp_smul, irredChar_hom_eq,
        biproduct.ι_π_ne_assoc _ (Ne.symm hTS), zero_comp, smul_zero]
    · simp
  have hcomp : Center.maschkeRetractionComponent k (𝟙_ (Center C)) S =
      leftDimScalar k S.repr • irredCharComponent S :=
    (Center.maschkeRetractionComponent_def k (𝟙_ (Center C)) S).trans <| by
      rw [← leftDimScalar_def]; refine congrArg (leftDimScalar k S.repr • ·) ?_
      change (α_ S.repr (𝟙_ C) S.reprᘁ).inv ≫ ((ρ_ S.repr).hom ≫ (λ_ S.repr).inv) ▷ S.reprᘁ ≫
        (α_ (𝟙_ C) S.repr S.reprᘁ).hom ≫
        𝟙_ C ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ≫
        (ρ_ (𝟙_ C)).hom = irredCharComponent S
      rw [irredCharComponent]; monoidal
  exact hlhs.trans
    (hcomp.symm.trans (Center.ι_comp_maschkeRetractionAuxHom k (𝟙_ (Center C)) S).symm)

/-- Pairing `normalizedCointegral k C` against `1` gives `1` when `globalDim C ≠ 0`. -/
theorem canonicalPairing_normalizedCointegral_one (hdim : TauCeti.globalDim C ≠ 0) :
    canonicalPairing k C (normalizedCointegral k C) 1 = 1 := by
  rw [canonicalPairing_apply]; refine (endAlgEquivOfSimple_apply_eq_iff _ 1).2 ?_
  rw [one_smul]; change (1 : CentralElements k C).hom ≫ (normalizedCointegral k C).hom = 𝟙 (𝟙_ C)
  rw [CentralElements.one_hom, normalizedCointegral_hom_eq_maschkeRetraction_f]
  exact (congrArg (· ≫ _) (Center.forgetInductionAdj_unit_app_f k (𝟙_ (Center C)))).symm.trans
    (congrArg Center.Hom.f (Center.unit_comp_maschkeRetraction k hdim (𝟙_ (Center C))))

/-- **Idempotence of the normalized cointegral**: when `globalDim C ≠ 0`, `λ_C * λ_C = λ_C`. -/
theorem normalizedCointegral_mul_self (hdim : TauCeti.globalDim C ≠ 0) :
    normalizedCointegral k C * normalizedCointegral k C = normalizedCointegral k C := by
  let r : adjointCenterObj k C ⟶ 𝟙_ (Center C) := Center.maschkeRetraction k (𝟙_ (Center C))
  let η₁ : 𝟙_ (Center C) ⟶ adjointCenterObj k C :=
    (Center.forgetInductionAdj k C).unit.app (𝟙_ (Center C))
  let e := Center.forgetInductionHomLinearEquiv k (adjointCenterObj k C) (𝟙_ C)
  have htri : η₁.f ≫ Center.inductionCounitApp (𝟙_ C) = 𝟙 (𝟙_ C) :=
    (congrArg (η₁.f ≫ ·) (Center.forgetInductionAdj_counit_app k (𝟙_ C))).symm.trans
      ((Center.forgetInductionAdj k C).left_triangle_components (𝟙_ (Center C)))
  have hr : (classFunctionsAlgEquivEnd k C (normalizedCointegral k C)).asHom = r ≫ η₁ :=
    e.injective <| ((e.apply_symm_apply _).trans
      (normalizedCointegral_hom_eq_maschkeRetraction_f k C)).trans
      ((Center.forgetInductionHomLinearEquiv_apply k (adjointCenterObj k C) (𝟙_ C) (r ≫ η₁)).trans
        ((Category.assoc r.f η₁.f _).trans ((congrArg (r.f ≫ ·) htri).trans (Category.comp_id _)))
          ).symm
  have hsplit : η₁ ≫ r = 𝟙 (𝟙_ (Center C)) :=
    Center.unit_comp_maschkeRetraction k hdim (𝟙_ (Center C))
  refine (classFunctionsAlgEquivEnd k C).injective ?_; rw [map_mul]; ext : 1
  change (classFunctionsAlgEquivEnd k C (normalizedCointegral k C)).asHom ≫
      (classFunctionsAlgEquivEnd k C (normalizedCointegral k C)).asHom =
    (classFunctionsAlgEquivEnd k C (normalizedCointegral k C)).asHom
  rw [hr, Category.assoc, ← Category.assoc η₁ r η₁, hsplit, Category.id_comp]

omit [PivotalCategory C] in
/-- The **categorical right module action** `f leftharpoonup a` of `CentralElements k C` on
`ClassFunctions k C` via Shimizu's adjoint multiplication. -/
def cfRightAction : ClassFunctions k C →ₗ[k] CentralElements k C →ₗ[k] ClassFunctions k C :=
  LinearMap.mk₂ k
    (fun f a ↦ ⟨(λ_ (adjointObj C)).inv ≫ a.hom ▷ adjointObj C ≫ adjointMul k C ≫ f.hom⟩)
    (fun f g a ↦ by ext : 1; simp only [ClassFunctions.add_hom, Preadditive.comp_add])
    (fun r f a ↦ by ext : 1; simp only [ClassFunctions.smul_hom, Linear.comp_smul])
    (fun f a b ↦ by ext : 1; simp only [CentralElements.add_hom, ClassFunctions.add_hom,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add])
    (fun r f a ↦ by ext : 1; simp only [CentralElements.smul_hom, ClassFunctions.smul_hom,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul])

omit [PivotalCategory C] in
@[simp] theorem cfRightAction_apply_hom (f : ClassFunctions k C) (a : CentralElements k C) :
    (cfRightAction k C f a).hom =
      (λ_ (adjointObj C)).inv ≫ a.hom ▷ adjointObj C ≫ adjointMul k C ≫ f.hom := (rfl)

omit [PivotalCategory C] in
@[simp] theorem cfRightAction_one (f : ClassFunctions k C) : cfRightAction k C f 1 = f := by
  ext : 1; rw [cfRightAction_apply_hom, ← Category.assoc _ (adjointMul k C), ← Category.assoc]
  exact (congrArg (· ≫ f.hom) (adjointLeftMul_one k)).trans (Category.id_comp f.hom)

@[simp] theorem cfRightAction_irredChar_centralIdempotent [DecidableEq (SimpleClasses C)]
    (T S : SimpleClasses C) :
    cfRightAction k C (irredChar k T) (centralIdempotent k S) =
      if S = T then irredChar k S else 0 := by
  ext : 1; rw [cfRightAction_apply_hom, ← Category.assoc _ (adjointMul k C), ← Category.assoc,
    centralIdempotent_whiskerRight_adjointMul, irredChar_hom_eq]
  by_cases h : S = T
  · subst h; simp only [↓reduceIte, irredChar_hom_eq, Category.assoc, biproduct.ι_π_self_assoc]
  · simp only [h, ↓reduceIte, ClassFunctions.zero_hom, Category.assoc,
      biproduct.ι_π_ne_assoc _ h, zero_comp, comp_zero]

/-- Acting on `normalizedCointegral k C` by `centralIdempotent k S` yields
`(leftDimScalar k S.repr / globalDimScalar k C) • irredChar k S`. -/
theorem cfRightAction_normalizedCointegral_centralIdempotent (S : SimpleClasses C) :
    cfRightAction k C (normalizedCointegral k C) (centralIdempotent k S) =
      (leftDimScalar k S.repr / Center.globalDimScalar k C) • irredChar k S := by
  classical
  let actS := (cfRightAction k C).flip (centralIdempotent k S)
  change actS (normalizedCointegral k C) = _
  rw [normalizedCointegral_def, map_smul, map_sum, Finset.sum_eq_single S]
  · simp only [actS, LinearMap.flip_apply, map_smul, cfRightAction_irredChar_centralIdempotent,
      ↓reduceIte, smul_smul, div_eq_mul_inv, mul_comm]
  · intro T _ hTS; simp only [actS, LinearMap.flip_apply, map_smul,
      cfRightAction_irredChar_centralIdempotent, Ne.symm hTS, ↓reduceIte, smul_zero]
  · simp

omit [PivotalCategory C] in
private def dualPiAlgEquiv : (SimpleClasses C → k) ≃ₐ[k] (SimpleClasses C → k) where
  toFun φ S := φ S.dual
  invFun φ S := φ S.dual
  left_inv φ := funext fun S ↦ by dsimp; rw [SimpleClasses.dual_dual]
  right_inv φ := funext fun S ↦ by dsimp; rw [SimpleClasses.dual_dual]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [PivotalCategory C] in
/-- The involutive **categorical antipode** `centralAntipode k C` on `CentralElements k C`. -/
def centralAntipode : CentralElements k C ≃ₐ[k] CentralElements k C :=
  (centralElementsAlgEquivPi k C).trans
    ((dualPiAlgEquiv k C).trans (centralElementsAlgEquivPi k C).symm)

omit [PivotalCategory C] in
@[simp] theorem centralAntipode_centralIdempotent (S : SimpleClasses C) :
    centralAntipode k C (centralIdempotent k S) = centralIdempotent k S.dual := by
  classical
  apply (centralElementsAlgEquivPi k C).injective; ext T
  have hlhs : centralElementsAlgEquivPi k C (centralAntipode k C (centralIdempotent k S)) T =
      (centralIdempotentBasis k C).equivFun (centralIdempotent k S) T.dual := by
    simp only [centralAntipode, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]; rfl
  have hrhs : centralElementsAlgEquivPi k C (centralIdempotent k S.dual) T =
      (centralIdempotentBasis k C).equivFun (centralIdempotent k S.dual) T := rfl
  rw [hlhs, hrhs, ← centralIdempotentBasis_apply k S, ← centralIdempotentBasis_apply k S.dual,
    Module.Basis.equivFun_self, Module.Basis.equivFun_self]
  have hiff : (S = T.dual) ↔ (S.dual = T) :=
    ⟨fun h ↦ by rw [h, SimpleClasses.dual_dual], fun h ↦ by rw [← h, SimpleClasses.dual_dual]⟩
  simp only [hiff]

omit [PivotalCategory C] in
@[simp] theorem centralAntipode_symm : (centralAntipode k C).symm = centralAntipode k C :=
  AlgEquiv.ext fun _ ↦ rfl

omit [PivotalCategory C] in
@[simp] theorem centralAntipode_apply_apply (a : CentralElements k C) :
    centralAntipode k C (centralAntipode k C a) = a := by
  simpa only [centralAntipode_symm] using (centralAntipode k C).symm_apply_apply a

/-- **Shimizu's Fourier map** `F_C(a) = λ_C leftharpoonup S(a)`. -/
def shimizuFourierMap : CentralElements k C →ₗ[k] ClassFunctions k C :=
  (cfRightAction k C (normalizedCointegral k C)).comp (centralAntipode k C).toLinearMap

@[simp] theorem shimizuFourierMap_apply (a : CentralElements k C) :
    shimizuFourierMap k C a =
      cfRightAction k C (normalizedCointegral k C) (centralAntipode k C a) := (rfl)

/-- Action of `shimizuFourierMap` on `centralIdempotent k S`. -/
theorem shimizuFourierMap_centralIdempotent (S : SimpleClasses C) :
    shimizuFourierMap k C (centralIdempotent k S) =
      (rightDimScalar k S.repr / Center.globalDimScalar k C) • irredChar k S.dual := by
  rw [shimizuFourierMap_apply, centralAntipode_centralIdempotent,
    cfRightAction_normalizedCointegral_centralIdempotent, leftDimScalar_dual_repr]

/-- Action of `shimizuFourierMap` on `centralIdempotent k S.dual`. -/
theorem shimizuFourierMap_centralIdempotent_dual (S : SimpleClasses C) :
    shimizuFourierMap k C (centralIdempotent k S.dual) =
      (leftDimScalar k S.repr / Center.globalDimScalar k C) • irredChar k S := by
  rw [shimizuFourierMap_apply, centralAntipode_centralIdempotent, SimpleClasses.dual_dual,
    cfRightAction_normalizedCointegral_centralIdempotent]

private def shimizuFourierInvMap : ClassFunctions k C →ₗ[k] CentralElements k C :=
  (irredCharBasis k C).constr k fun S ↦
    (Center.globalDimScalar k C / leftDimScalar k S.repr) • centralIdempotent k S.dual

/-- **Shimizu's categorical Fourier transform**: when `globalDim C ≠ 0`, `shimizuFourierMap k C` is
a `k`-linear isomorphism `CentralElements k C ≃ₗ[k] ClassFunctions k C`. -/
def shimizuFourier (hdim : TauCeti.globalDim C ≠ 0) :
    CentralElements k C ≃ₗ[k] ClassFunctions k C :=
  LinearEquiv.ofLinearMap (shimizuFourierMap k C) (shimizuFourierInvMap k C)
    (by
      have hgd := (Center.globalDimScalar_ne_zero_iff k C).2 hdim
      refine (irredCharBasis k C).ext fun S ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, shimizuFourierInvMap,
        Module.Basis.constr_basis, map_smul, shimizuFourierMap_centralIdempotent_dual,
        irredCharBasis_apply, smul_smul,
        div_mul_div_cancel₀ (leftDimScalar_ne_zero_of_simple k S.repr), div_self hgd, one_smul])
    (by
      have hgd := (Center.globalDimScalar_ne_zero_iff k C).2 hdim
      refine (centralIdempotentBasis k C).ext fun S ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, centralIdempotentBasis_apply,
        shimizuFourierMap_centralIdempotent, map_smul, shimizuFourierInvMap,
        ← irredCharBasis_apply k S.dual, Module.Basis.constr_basis, leftDimScalar_dual_repr,
        SimpleClasses.dual_dual, smul_smul, div_mul_div_cancel₀ hgd,
        div_self (rightDimScalar_ne_zero_of_simple k S.repr), one_smul])

@[simp] theorem shimizuFourier_apply (hdim : TauCeti.globalDim C ≠ 0) (a : CentralElements k C) :
    shimizuFourier k C hdim a = shimizuFourierMap k C a := (rfl)

/-- Inverse of `shimizuFourier` on irreducible characters `irredChar k S`. -/
@[simp] theorem shimizuFourier_symm_irredChar (hdim : TauCeti.globalDim C ≠ 0)
    (S : SimpleClasses C) :
    (shimizuFourier k C hdim).symm (irredChar k S) =
      (Center.globalDimScalar k C / leftDimScalar k S.repr) • centralIdempotent k S.dual := by
  apply (shimizuFourier k C hdim).injective
  rw [(shimizuFourier k C hdim).apply_symm_apply, shimizuFourier_apply, map_smul,
    shimizuFourierMap_centralIdempotent_dual, smul_smul,
    div_mul_div_cancel₀ (leftDimScalar_ne_zero_of_simple k S.repr),
    div_self ((Center.globalDimScalar_ne_zero_iff k C).2 hdim), one_smul]

/-- `shimizuFourier` sends the scaled integral `scaledIntegral k C` to `1 : ClassFunctions k C`. -/
theorem shimizuFourier_scaledIntegral (hdim : TauCeti.globalDim C ≠ 0) :
    shimizuFourier k C hdim (scaledIntegral k C) = 1 := by
  have hdual : (SimpleClasses.classOf (𝟙_ C)).dual = SimpleClasses.classOf (𝟙_ C) :=
    (SimpleClasses.eq_iff_nonempty_iso _ _).2 ⟨SimpleClasses.dualReprIso _ ≪≫
      Center.unitClassReprRightDualIso ≪≫ (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
  have hd := (rightDimScalar_congr k (SimpleClasses.classOfReprIso (𝟙_ C))).trans
    (rightDimScalar_unit k)
  rw [shimizuFourier_apply, scaledIntegral_def, idempotentIntegral_def, map_smul,
    shimizuFourierMap_centralIdempotent, hdual, hd, irredChar_unit, smul_smul,
    mul_one_div_cancel ((Center.globalDimScalar_ne_zero_iff k C).2 hdim), one_smul]
end PairingCointegralFourier

end CategoryTheory
