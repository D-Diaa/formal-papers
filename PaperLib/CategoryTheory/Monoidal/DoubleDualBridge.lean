module

public import PaperLib.CategoryTheory.Monoidal.DualCategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Autoequivalence
public import TauCeti.RingTheory.GrothendieckRing

import PaperLib.CategoryTheory.Monoidal.FreeSumCategory
import PaperLib.CategoryTheory.Monoidal.RigMatrix
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.Algebra.Category.FGModuleCat.Rigid
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.Opposite
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.OfBalanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.LeftDualFunctor
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Double Dual Autoequivalence, Braided Pivotal Interop, and Rig Derivation Transport

Bridges rigid duality functors, braided/balanced/pivotal/ribbon coherence, and derivations on
monoidal categories with sums and their Grothendieck scalar rings under standard Lean axioms:

1. Right-dual hom transposition, endomorphism anti-equivalences,
   `rightDualFunctorCoreMonoidal`, and scalar conjugation along `TauCeti.rightDualUnitIso` and
   `ε (TauCeti.doubleRightDualFunctor C)`.
2. Braided, balanced, pivotal, and ribbon double-dual coherence and
   `Functor.mapDoubleRightDualNatIso`.
3. Scalar commutative rigs, dual-category sections, Grothendieck extensions, and transport of
   `RigDerivation` and `CatDerivation` across `TauCeti.doubleRightDualEquivalence`.
4. Non-vacuity witnesses in `Polynomial ℕ`, `DualCategory (RigMat ℚ)`,
   `DualCategory (FreeSumCategory (RigMat ℕ))`, `FGModuleCat ℚ`, and `DualCategory (FGModuleCat ℚ)`.
-/

public section

namespace PaperLib.CategoryTheory.RigidDualClosedInterop

open _root_.CategoryTheory MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Right-Dual Hom Transposition and Endomorphism Equivalences -/

section HomTransposition
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Transposition `(X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ)` from `TauCeti.rightDualFunctorFullyFaithful`. -/
noncomputable def rightDualHomEquiv {X Y : C} : (X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ) where
  toFun f := ((TauCeti.rightDualFunctorFullyFaithful C).homEquiv f).unmop.unop
  invFun g := (TauCeti.rightDualFunctorFullyFaithful C).homEquiv.symm g.op.mop
  left_inv f := (TauCeti.rightDualFunctorFullyFaithful C).homEquiv.left_inv f
  right_inv g := congrArg (fun k ↦ k.unmop.unop)
    ((TauCeti.rightDualFunctorFullyFaithful C).homEquiv.right_inv g.op.mop)

@[simp] theorem rightDualHomEquiv_apply {X Y : C} (f : X ⟶ Y) : rightDualHomEquiv f = fᘁ := (rfl)

@[simp] theorem rightDualHomEquiv_symm_apply {X Y : C} (g : Yᘁ ⟶ Xᘁ) :
    rightDualHomEquiv.symm g = leftAdjointMate g :=
  (Functor.FullyFaithful.homEquiv_symm_apply (TauCeti.rightDualFunctorFullyFaithful C)
    (g.op.mop : (rightDualFunctor C).obj X ⟶ (rightDualFunctor C).obj Y)).trans
    (TauCeti.rightDualFunctorFullyFaithful_preimage C g.op.mop)

theorem rightDualHomEquiv_id (X : C) : rightDualHomEquiv (𝟙 X) = 𝟙 (Xᘁ : C) := by
  simp [rightAdjointMate_id]

theorem rightDualHomEquiv_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightDualHomEquiv (f ≫ g) = rightDualHomEquiv g ≫ rightDualHomEquiv f := by
  simp [comp_rightAdjointMate]

theorem rightDualHomEquiv_symm_id (X : C) :
    rightDualHomEquiv.symm (𝟙 (Xᘁ : C)) = 𝟙 X := by simp [leftAdjointMate_id]

theorem rightDualHomEquiv_symm_comp {X Y Z : C} (f : Zᘁ ⟶ Yᘁ) (g : Yᘁ ⟶ Xᘁ) :
    rightDualHomEquiv.symm (f ≫ g) = rightDualHomEquiv.symm g ≫ rightDualHomEquiv.symm f := by
  simp [comp_leftAdjointMate]

theorem rightDualHomEquiv_symm_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    rightDualHomEquiv.symm (fᘁ) = f :=
  (rightDualHomEquiv_symm_apply (fᘁ)).trans (leftAdjointMate_rightAdjointMate f)

theorem rightDualHomEquiv_leftAdjointMate {X Y : C} (g : Yᘁ ⟶ Xᘁ) :
    rightDualHomEquiv (leftAdjointMate g) = g :=
  (rightDualHomEquiv_apply _).trans (rightAdjointMate_leftAdjointMate g)

/-- Exact hom-transposition theorem relating `(TauCeti.rightDualFunctorFullyFaithful C).homEquiv`,
`rightDualHomEquiv`, `rightAdjointMate`, and `leftAdjointMate`. -/
theorem rightDualFullyFaithful_homTransposition {X Y : C} (f : X ⟶ Y) (g : Yᘁ ⟶ Xᘁ) :
    (((TauCeti.rightDualFunctorFullyFaithful C).homEquiv f).unmop.unop = rightDualHomEquiv f ∧
      rightDualHomEquiv f = fᘁ) ∧
    ((TauCeti.rightDualFunctorFullyFaithful C).homEquiv.symm g.op.mop =
        rightDualHomEquiv.symm g ∧ rightDualHomEquiv.symm g = leftAdjointMate g) ∧
    (leftAdjointMate (fᘁ) = f ∧ (leftAdjointMate g)ᘁ = g) ∧
    ((rightDualHomEquiv f ▷ X ≫ ε_ X Xᘁ = Yᘁ ◁ f ≫ ε_ Y Yᘁ) ∧
      (η_ Y Yᘁ ≫ Y ◁ rightDualHomEquiv f = η_ X Xᘁ ≫ f ▷ Xᘁ)) :=
  ⟨⟨(rfl), (rfl)⟩, ⟨(rfl), rightDualHomEquiv_symm_apply g⟩,
    ⟨leftAdjointMate_rightAdjointMate f, rightAdjointMate_leftAdjointMate g⟩,
    ⟨rightAdjointMate_comp_evaluation f, coevaluation_comp_rightAdjointMate f⟩⟩

theorem rightDualFunctorCoreMonoidal_ε :
    ε (rightDualFunctor C) = (TauCeti.rightDualUnitIso C).hom.op.mop := by
  rw [TauCeti.rightDualFunctor_ε, TauCeti.rightDualUnitIso_hom]

theorem rightDualFunctorCoreMonoidal_η :
    η (rightDualFunctor C) = (TauCeti.rightDualUnitIso C).inv.op.mop := by
  rw [TauCeti.rightDualFunctor_η, TauCeti.rightDualUnitIso_inv]

theorem rightDualFunctorCoreMonoidal_μ (X Y : C) :
    μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop :=
  TauCeti.rightDualFunctor_μ C X Y

theorem rightDualFunctorCoreMonoidal_δ (X Y : C) :
    δ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).inv.op.mop :=
  TauCeti.rightDualFunctor_δ C X Y

@[reassoc] theorem rightDualHomEquiv_tensorHom {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    rightDualHomEquiv (f ⊗ₘ g) ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X' Y').hom ≫ (rightDualHomEquiv g ⊗ₘ rightDualHomEquiv f) :=
  TauCeti.rightDualTensorIso_hom_naturality f g

@[reassoc] theorem rightDualHomEquiv_whiskerLeft (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    rightDualHomEquiv (X ◁ f) ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X Y').hom ≫ (rightDualHomEquiv f ▷ Xᘁ) := by
  simpa using rightDualHomEquiv_tensorHom (𝟙 X) f

@[reassoc] theorem rightDualHomEquiv_whiskerRight {X X' : C} (f : X ⟶ X') (Y : C) :
    rightDualHomEquiv (f ▷ Y) ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X' Y).hom ≫ (Yᘁ ◁ rightDualHomEquiv f) := by
  simpa using rightDualHomEquiv_tensorHom f (𝟙 Y)

theorem rightDualHomEquiv_double {X Y : C} (f : X ⟶ Y) :
    rightDualHomEquiv (rightDualHomEquiv f) = (TauCeti.doubleRightDualFunctor C).map f := (rfl)

/-- Explicit `FullyFaithful` structure on `TauCeti.doubleRightDualFunctor C`. -/
noncomputable def doubleRightDualFunctorFullyFaithful :
    (TauCeti.doubleRightDualFunctor C).FullyFaithful where
  preimage {X Y} g :=
    rightDualHomEquiv.symm (rightDualHomEquiv.symm (g : ((Xᘁ : C)ᘁ : C) ⟶ ((Yᘁ : C)ᘁ : C)))
  map_preimage {X Y} g := by
    rw [TauCeti.doubleRightDualFunctor_map, ← rightDualHomEquiv_apply, ← rightDualHomEquiv_apply,
      Equiv.apply_symm_apply]
    exact rightDualHomEquiv.apply_symm_apply (g : ((Xᘁ : C)ᘁ : C) ⟶ ((Yᘁ : C)ᘁ : C))
  preimage_map {X Y} f := by
    rw [TauCeti.doubleRightDualFunctor_map, ← rightDualHomEquiv_apply, ← rightDualHomEquiv_apply,
      Equiv.symm_apply_apply]
    exact rightDualHomEquiv.symm_apply_apply f

@[simp] theorem doubleRightDualFunctorFullyFaithful_preimage {X Y : C}
    (g : ((Xᘁ : C)ᘁ : C) ⟶ ((Yᘁ : C)ᘁ : C)) :
    (doubleRightDualFunctorFullyFaithful (C := C)).preimage g =
      leftAdjointMate (Y := Xᘁ) (X := Yᘁ) (leftAdjointMate g) := by
  change (@rightDualHomEquiv C _ _ _ X Y).symm ((@rightDualHomEquiv C _ _ _ Yᘁ Xᘁ).symm g) = _
  rw [rightDualHomEquiv_symm_apply (X := Yᘁ) (Y := Xᘁ) g, rightDualHomEquiv_symm_apply]

/-- Multiplicative anti-isomorphism `End X ≃* (End Xᘁ)ᵐᵒᵖ` induced by right-dual transposition. -/
noncomputable def rightDualEndAntiEquiv (X : C) : End X ≃* (End (Xᘁ : C))ᵐᵒᵖ where
  toFun f := MulOpposite.op (End.of (rightDualHomEquiv f.asHom))
  invFun g := End.of (rightDualHomEquiv.symm g.unop.asHom)
  left_inv f := End.ext (rightDualHomEquiv.left_inv f.asHom)
  right_inv g := MulOpposite.unop_injective (End.ext (rightDualHomEquiv.right_inv g.unop.asHom))
  map_mul' f g := by
    apply MulOpposite.unop_injective; ext; simp [End.mul_asHom, comp_rightAdjointMate]

@[simp] theorem rightDualEndAntiEquiv_apply_unop_asHom (X : C) (f : End X) :
    (rightDualEndAntiEquiv X f).unop.asHom = f.asHomᘁ := (rfl)

@[simp] theorem rightDualEndAntiEquiv_symm_apply_asHom (X : C) (g : (End (Xᘁ : C))ᵐᵒᵖ) :
    ((rightDualEndAntiEquiv X).symm g).asHom = leftAdjointMate g.unop.asHom :=
  rightDualHomEquiv_symm_apply g.unop.asHom

/-- Multiplicative isomorphism `End X ≃* End ((doubleRightDualFunctor C).obj X)`. -/
noncomputable def doubleRightDualEndEquiv (X : C) :
    End X ≃* End ((TauCeti.doubleRightDualFunctor C).obj X) where
  toFun f := End.of ((TauCeti.doubleRightDualFunctor C).map f.asHom)
  invFun g := End.of ((doubleRightDualFunctorFullyFaithful (C := C)).preimage g.asHom)
  left_inv f := End.ext ((doubleRightDualFunctorFullyFaithful (C := C)).preimage_map f.asHom)
  right_inv g := End.ext ((doubleRightDualFunctorFullyFaithful (C := C)).map_preimage g.asHom)
  map_mul' f g := by ext; simp only [End.mul_asHom, Functor.map_comp]

@[simp] theorem doubleRightDualEndEquiv_apply_asHom (X : C) (f : End X) :
    (doubleRightDualEndEquiv X f).asHom = f.asHomᘁᘁ := (rfl)

@[simp] theorem doubleRightDualEndEquiv_symm_apply_asHom (X : C) (g : End ((Xᘁ : C)ᘁ : C)) :
    ((doubleRightDualEndEquiv X).symm g).asHom =
      leftAdjointMate (Y := Xᘁ) (X := Xᘁ) (leftAdjointMate g.asHom) :=
  doubleRightDualFunctorFullyFaithful_preimage g.asHom

theorem doubleRightDualEndEquiv_eq_rightDualEndAntiEquiv (X : C) (f : End X) :
    (doubleRightDualEndEquiv X f).asHom =
      (rightDualEndAntiEquiv (Xᘁ : C) (rightDualEndAntiEquiv X f).unop).unop.asHom := (rfl)

/-- Unit scalar conjugation: `(rightDualUnitIso C).hom ≫ a ≫ (rightDualUnitIso C).inv = aᘁ`
for `RightRigidCategory.rightDual (𝟙_ C)`. -/
theorem rightDualUnitIso_conj_scalar (a : 𝟙_ C ⟶ 𝟙_ C) :
    (TauCeti.rightDualUnitIso C).hom ≫ a ≫ (TauCeti.rightDualUnitIso C).inv =
      @rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
        (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual (𝟙_ C)) a := by
  let p := (RightRigidCategory.rightDual (𝟙_ C)).exact
  have ha : ExactPairing.rightMate exactPairingUnit exactPairingUnit a = a :=
    ExactPairing.rightHom_ext (X := 𝟙_ C) (by
      rw [ExactPairing.rightMate_comp_evaluation]
      simp only [TauCeti.ExactPairing.unit_evaluation, TauCeti.whiskerLeft_scalar_comp,
        rightUnitor_naturality])
  calc (TauCeti.rightDualUnitIso C).hom ≫ a ≫ (TauCeti.rightDualUnitIso C).inv
      = rightMate exactPairingUnit p (𝟙 (𝟙_ C)) ≫ rightMate exactPairingUnit exactPairingUnit a ≫
          rightMate p exactPairingUnit (𝟙 (𝟙_ C)) := by
          rw [TauCeti.rightDualUnitIso_hom, TauCeti.rightDualUnitIso_inv,
            ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_inv, ha]
    _ = rightMate p p a := by rw [← comp_rightMate, ← comp_rightMate]; simp
    _ = _ := (@TauCeti.rightAdjointMate_eq_rightMate C _ _ (𝟙_ C) (𝟙_ C)
          (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual (𝟙_ C)) a).symm

theorem rightDualUnitIso_conj_scalar_eq_rightDualFunctor_map (a : 𝟙_ C ⟶ 𝟙_ C) :
    (TauCeti.rightDualUnitIso C).hom ≫ a ≫ (TauCeti.rightDualUnitIso C).inv =
      ((rightDualFunctor C).map a).unmop.unop := rightDualUnitIso_conj_scalar a

/-- Unit scalar conjugation along `ε (doubleRightDualFunctor C)`. -/
@[reassoc] theorem scalar_comp_doubleRightDual_ε (a : 𝟙_ C ⟶ 𝟙_ C) :
    a ≫ ε (TauCeti.doubleRightDualFunctor C) =
      ε (TauCeti.doubleRightDualFunctor C) ≫ (TauCeti.doubleRightDualFunctor C).map a := by
  let p := (RightRigidCategory.rightDual (𝟙_ C)).exact
  let U₁ : C := (RightRigidCategory.rightDual (𝟙_ C)).rightDual
  let p₁ := (RightRigidCategory.rightDual U₁).exact
  let u := TauCeti.rightDualUnitIso C; let a₁ : U₁ ⟶ U₁ := u.hom ≫ a ≫ u.inv
  have ha₁ : a₁ = rightMate p p a := (rightDualUnitIso_conj_scalar a).trans
    (@TauCeti.rightAdjointMate_eq_rightMate C _ _ (𝟙_ C) (𝟙_ C)
      (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual (𝟙_ C)) a)
  have hmate : rightMate p p a ≫ rightMate p₁ p u.hom =
      rightMate p₁ p u.hom ≫ rightMate p₁ p₁ a₁ := by
    rw [← comp_rightMate p₁ p p u.hom a, ← comp_rightMate p₁ p₁ p a₁ u.hom]
    exact congrArg (rightMate p₁ p) (by simp [a₁])
  have hmap : (TauCeti.doubleRightDualFunctor C).map a = p₁.rightMate p₁ a₁ := by
    rw [TauCeti.doubleRightDualFunctor_map, ← rightDualUnitIso_conj_scalar a]
    exact @TauCeti.rightAdjointMate_eq_rightMate C _ _ U₁ U₁
      (RightRigidCategory.rightDual U₁) (RightRigidCategory.rightDual U₁) a₁
  rw [TauCeti.doubleRightDualFunctor_ε, ← TauCeti.rightDualUnitIso_hom,
    ← TauCeti.rightDualUnitIso_inv, hmap]
  change a ≫ u.inv ≫ p₁.rightMate p u.hom = (u.inv ≫ p₁.rightMate p u.hom) ≫ p₁.rightMate p₁ a₁
  rw [← Category.assoc, (by simp [a₁] : a ≫ u.inv = u.inv ≫ a₁), Category.assoc, ha₁, hmate,
    ← Category.assoc, ← ha₁]

theorem ε_comp_doubleRightDual_map_comp_η (a : 𝟙_ C ⟶ 𝟙_ C) :
    ε (TauCeti.doubleRightDualFunctor C) ≫ (TauCeti.doubleRightDualFunctor C).map a ≫
        η (TauCeti.doubleRightDualFunctor C) = a := by
  rw [← scalar_comp_doubleRightDual_ε_assoc, Functor.Monoidal.ε_η, Category.comp_id]

end HomTransposition

section SumEndSemiring
section AddEnd
variable {C : Type u} [Category.{v} C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)]

/-- Additive commutative monoid on `End X` from `[∀ A B : C, AddCommMonoid (A ⟶ B)]`. -/
@[expose, implicit_reducible]
def endAddCommMonoid (X : C) : AddCommMonoid (End X) where
  zero := .of 0; add f g := .of (f.asHom + g.asHom); nsmul n f := .of (n • f.asHom)
  zero_add f := End.ext (zero_add f.asHom); add_zero f := End.ext (add_zero f.asHom)
  add_assoc f g h := End.ext (add_assoc f.asHom g.asHom h.asHom)
  add_comm f g := End.ext (add_comm f.asHom g.asHom)
  nsmul_zero f := End.ext (zero_nsmul f.asHom); nsmul_succ n f := End.ext (succ_nsmul f.asHom n)

variable [SumCategory C]

/-- Semiring structure on `End X` in a `SumCategory`. -/
@[expose, implicit_reducible]
def endSemiring (X : C) : Semiring (End X) :=
  { End.monoid, endAddCommMonoid X with
    zero_mul f := End.ext (SumCategory.comp_zero f.asHom)
    mul_zero f := End.ext (SumCategory.zero_comp f.asHom)
    left_distrib f g h := End.ext (SumCategory.add_comp g.asHom h.asHom f.asHom)
    right_distrib f g h := End.ext (SumCategory.comp_add h.asHom f.asHom g.asHom) }

theorem endSemiring_zero_asHom (X : C) : let _ := endSemiring X; (0 : End X).asHom = 0 := (rfl)

theorem endSemiring_add_asHom (X : C) (f g : End X) :
    let _ := endSemiring X; (f + g).asHom = f.asHom + g.asHom := (rfl)

theorem endSemiring_nsmul_asHom (X : C) (n : ℕ) (f : End X) :
    let _ := endSemiring X; (n • f).asHom = n • f.asHom := (rfl)

variable [MonoidalCategory C] [MonoidalSumCategory C]

@[simp] theorem rightAdjointMate_zero (X Y : C) [HasRightDual X] [HasRightDual Y] :
    ((0 : X ⟶ Y)ᘁ) = 0 := ExactPairing.rightHom_ext (X := X) (by
  rw [rightAdjointMate_comp_evaluation, MonoidalSumCategory.whiskerLeft_zero,
    MonoidalSumCategory.zero_whiskerRight, SumCategory.zero_comp, SumCategory.zero_comp])

@[simp] theorem rightAdjointMate_add {X Y : C} [HasRightDual X] [HasRightDual Y] (f g : X ⟶ Y) :
    ((f + g)ᘁ) = fᘁ + gᘁ := ExactPairing.rightHom_ext (X := X) (by
  rw [rightAdjointMate_comp_evaluation, MonoidalSumCategory.whiskerLeft_add, SumCategory.add_comp,
    ← rightAdjointMate_comp_evaluation, ← rightAdjointMate_comp_evaluation, ← SumCategory.add_comp,
    ← MonoidalSumCategory.add_whiskerRight])

@[simp] theorem leftAdjointMate_zero (X Y : C) [HasLeftDual X] [HasLeftDual Y] :
    (ᘁ(0 : X ⟶ Y)) = 0 := ExactPairing.leftDualHom_ext (Y := X) (by
  rw [leftAdjointMate_comp_evaluation, MonoidalSumCategory.whiskerLeft_zero,
    MonoidalSumCategory.zero_whiskerRight, SumCategory.zero_comp, SumCategory.zero_comp])

@[simp] theorem leftAdjointMate_add {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f g : X ⟶ Y) :
    (ᘁ(f + g)) = (ᘁf : (ᘁY : C) ⟶ ᘁX) + (ᘁg : (ᘁY : C) ⟶ ᘁX) :=
  ExactPairing.leftDualHom_ext (Y := X) (by
    rw [leftAdjointMate_comp_evaluation, MonoidalSumCategory.add_whiskerRight, SumCategory.add_comp,
      ← leftAdjointMate_comp_evaluation, ← leftAdjointMate_comp_evaluation, ← SumCategory.add_comp,
      ← MonoidalSumCategory.whiskerLeft_add])
end AddEnd

private lemma doubleRightDualFunctor_map_add {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C]
    [MonoidalSumCategory C] {X Y : C} (f g : X ⟶ Y) :
    (TauCeti.doubleRightDualFunctor C).map (f + g) =
      (TauCeti.doubleRightDualFunctor C).map f + (TauCeti.doubleRightDualFunctor C).map g := by
  change (f + g)ᘁᘁ = fᘁᘁ + gᘁᘁ; rw [rightAdjointMate_add, rightAdjointMate_add]

section RigidSumEnd
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]

/-- Additive equivalence `(X ⟶ Y) ≃+ (Yᘁ ⟶ Xᘁ)`. -/
noncomputable def rightDualHomAddEquiv {X Y : C} : (X ⟶ Y) ≃+ (Yᘁ ⟶ Xᘁ) where
  toEquiv := rightDualHomEquiv; map_add' f g := rightAdjointMate_add f g

@[simp] theorem rightDualHomAddEquiv_apply {X Y : C} (f : X ⟶ Y) :
    rightDualHomAddEquiv f = fᘁ := (rfl)

@[simp] theorem rightDualHomAddEquiv_symm_apply {X Y : C} (g : Yᘁ ⟶ Xᘁ) :
    rightDualHomAddEquiv.symm g = leftAdjointMate g := rightDualHomEquiv_symm_apply g

/-- Semiring anti-isomorphism `End X ≃+* (End Xᘁ)ᵐᵒᵖ`. -/
noncomputable def rightDualEndAntiRingEquiv (X : C) :
    let _ := endSemiring X; let _ := endSemiring (Xᘁ : C)
    End X ≃+* (End (Xᘁ : C))ᵐᵒᵖ :=
  let _ := endSemiring X; let _ := endSemiring (Xᘁ : C)
  { rightDualEndAntiEquiv X with
    map_add' f g := by
      apply MulOpposite.unop_injective; ext; exact rightAdjointMate_add f.asHom g.asHom }

/-- Semiring isomorphism `End X ≃+* End ((doubleRightDualFunctor C).obj X)`. -/
noncomputable def doubleRightDualEndRingEquiv (X : C) :
    let _ := endSemiring X; let _ := endSemiring ((TauCeti.doubleRightDualFunctor C).obj X)
    End X ≃+* End ((TauCeti.doubleRightDualFunctor C).obj X) :=
  let _ := endSemiring X; let _ := endSemiring ((TauCeti.doubleRightDualFunctor C).obj X)
  { doubleRightDualEndEquiv X with
    map_add' f g := by ext; exact doubleRightDualFunctor_map_add f.asHom g.asHom }

theorem doubleRightDualEndRingEquiv_apply_asHom (X : C) (f : End X) :
    let _ := endSemiring X; let _ := endSemiring ((TauCeti.doubleRightDualFunctor C).obj X)
    (doubleRightDualEndRingEquiv X f).asHom = f.asHomᘁᘁ := (rfl)

theorem doubleRightDualEndRingEquiv_symm_apply_asHom (X : C) (g : End ((Xᘁ : C)ᘁ : C)) :
    let _ := endSemiring X; let _ := endSemiring ((TauCeti.doubleRightDualFunctor C).obj X)
    ((doubleRightDualEndRingEquiv X).symm g).asHom =
      leftAdjointMate (Y := Xᘁ) (X := Xᘁ) (leftAdjointMate g.asHom) :=
  doubleRightDualEndEquiv_symm_apply_asHom X g
end RigidSumEnd
end SumEndSemiring

/-! ### 2. Braided, Balanced, Pivotal, and Ribbon Double-Dual Interop -/

section BraidedPivotalInterop

@[reassoc]
private lemma drinfeldNatIso_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (X Y : C) :
    ((TauCeti.drinfeldNatIso (C := C)).hom.app X ⊗ₘ
        (TauCeti.drinfeldNatIso (C := C)).hom.app Y) ≫
        μ (TauCeti.doubleRightDualFunctor C) X Y =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (TauCeti.drinfeldNatIso (C := C)).hom.app (X ⊗ Y) := by
  simp only [TauCeti.drinfeldNatIso_hom_app]
  exact (TauCeti.braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom X Y).symm

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- In any braided right rigid monoidal category, `TauCeti.doubleRightDualFunctor C` is a braided
strong monoidal functor. -/
noncomputable scoped instance instBraidedDoubleRightDualFunctor :
    (TauCeti.doubleRightDualFunctor C).Braided where
  braided X Y := by
    rw [← cancel_epi ((TauCeti.drinfeldNatIso (C := C)).hom.app X ⊗ₘ
        (TauCeti.drinfeldNatIso (C := C)).hom.app Y), ← Category.assoc,
      drinfeldNatIso_braiding X Y, Category.assoc, Category.assoc]
    have hnat := ((TauCeti.drinfeldNatIso (C := C)).hom.naturality (β_ X Y).hom).symm
    dsimp only [Functor.id_map] at hnat
    rw [hnat, ← drinfeldNatIso_braiding Y X, ← Category.assoc,
      ← BraidedCategory.braiding_naturality, Category.assoc]

theorem doubleRightDualFunctor_braided_tensor (X Y : C) :
    μ (TauCeti.doubleRightDualFunctor C) X Y ≫
        (TauCeti.doubleRightDualFunctor C).map (β_ X Y).hom =
      (β_ ((TauCeti.doubleRightDualFunctor C).obj X)
        ((TauCeti.doubleRightDualFunctor C).obj Y)).hom ≫
          μ (TauCeti.doubleRightDualFunctor C) Y X := Functor.LaxBraided.braided X Y

/-- `drinfeldNatIso` form of `doubleRightDual_monoidalNatIso_braided`. -/
theorem doubleRightDual_monoidalNatIso_braided_iff_drinfeldNatIso
    (φ : 𝟭 C ≅ TauCeti.doubleRightDualFunctor C) :
    NatTrans.IsMonoidal φ.hom ↔
      (φ.hom.app (𝟙_ C) ≫ (TauCeti.drinfeldNatIso (C := C)).inv.app (𝟙_ C) = 𝟙 (𝟙_ C) ∧
        ∀ X Y : C, φ.hom.app (X ⊗ Y) ≫ (TauCeti.drinfeldNatIso (C := C)).inv.app (X ⊗ Y) =
          ((φ.hom.app X ≫ (TauCeti.drinfeldNatIso (C := C)).inv.app X) ⊗ₘ
            (φ.hom.app Y ≫ (TauCeti.drinfeldNatIso (C := C)).inv.app Y)) ≫
            (β_ X Y).hom ≫ (β_ Y X).hom) := by
  let D := TauCeti.drinfeldNatIso (C := C)
  have hu' : D.hom.app (𝟙_ C) = ε (TauCeti.doubleRightDualFunctor C) :=
    (TauCeti.drinfeldNatIso_hom_app (𝟙_ C)).trans TauCeti.drinfeldIso_unit_hom
  have hid (Z : C) : (φ.hom.app Z ≫ D.inv.app Z) ≫ D.hom.app Z = φ.hom.app Z := by
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  refine ⟨fun _ ↦ ⟨?_, fun X Y ↦ ?_⟩, fun ⟨hunit, htensor⟩ ↦ ⟨?_, fun X Y ↦ ?_⟩⟩
  · have hu : φ.hom.app (𝟙_ C) = ε (TauCeti.doubleRightDualFunctor C) := by
      simpa [Functor.LaxMonoidal.id_ε] using NatTrans.IsMonoidal.unit (τ := φ.hom)
    rw [hu, ← hu']; exact Iso.hom_inv_id_app D (𝟙_ C)
  · have hten : φ.hom.app (X ⊗ Y) =
        (φ.hom.app X ⊗ₘ φ.hom.app Y) ≫ μ (TauCeti.doubleRightDualFunctor C) X Y := by
      simpa [Functor.LaxMonoidal.id_μ] using NatTrans.IsMonoidal.tensor (τ := φ.hom) X Y
    rw [← cancel_mono (D.hom.app (X ⊗ Y)), hid (X ⊗ Y), hten, Category.assoc, Category.assoc,
      ← drinfeldNatIso_braiding X Y, ← Category.assoc, tensorHom_comp_tensorHom, hid X, hid Y]
  · have hu : φ.hom.app (𝟙_ C) = D.hom.app (𝟙_ C) := by
      rw [← cancel_mono (D.inv.app (𝟙_ C)), hunit, Iso.hom_inv_id_app]; rfl
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp, hu, hu']
  · have hten' : φ.hom.app (X ⊗ Y) = ((φ.hom.app X ≫ D.inv.app X) ⊗ₘ
        (φ.hom.app Y ≫ D.inv.app Y)) ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ D.hom.app (X ⊗ Y) := by
      rw [← cancel_mono (D.inv.app (X ⊗ Y))]; dsimp only [D]
      rw [htensor X Y, Category.assoc, Category.assoc, Category.assoc,
        congrArg ((β_ Y X).hom ≫ ·) (Iso.hom_inv_id_app D (X ⊗ Y))]
      simp only [Functor.id_obj, Category.comp_id]
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, hten', ← drinfeldNatIso_braiding X Y,
      ← Category.assoc, tensorHom_comp_tensorHom, hid X, hid Y]

/-- Characterization of monoidal natural isomorphisms `φ : 𝟭 C ≅ doubleRightDualFunctor C` via
`TauCeti.drinfeldIso` and the double braiding. -/
theorem doubleRightDual_monoidalNatIso_braided (φ : 𝟭 C ≅ TauCeti.doubleRightDualFunctor C) :
    NatTrans.IsMonoidal φ.hom ↔
      (φ.hom.app (𝟙_ C) ≫ (@TauCeti.drinfeldIso C _ _ _ (𝟙_ C)
          (RightRigidCategory.rightDual _) _).inv = 𝟙 (𝟙_ C) ∧
        ∀ X Y : C, φ.hom.app (X ⊗ Y) ≫ (TauCeti.drinfeldIso (X ⊗ Y)).inv =
          ((φ.hom.app X ≫ (TauCeti.drinfeldIso X).inv) ⊗ₘ
            (φ.hom.app Y ≫ (TauCeti.drinfeldIso Y).inv)) ≫
            (β_ X Y).hom ≫ (β_ Y X).hom) := by
  rw [doubleRightDual_monoidalNatIso_braided_iff_drinfeldNatIso]
  simp only [TauCeti.drinfeldNatIso_inv_app]

end Braided

section Symmetric
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- Symmetric specialization: `doubleRightDual_monoidalNatIso_braided` recovers
`NatTrans.IsMonoidal drinfeldNatIso.hom`. -/
theorem drinfeldNatIso_isMonoidal_of_doubleRightDual :
    NatTrans.IsMonoidal (TauCeti.drinfeldNatIso (C := C)).hom := by
  rw [doubleRightDual_monoidalNatIso_braided_iff_drinfeldNatIso]
  refine ⟨Iso.hom_inv_id_app (TauCeti.drinfeldNatIso (C := C)) (𝟙_ C), fun X Y ↦ ?_⟩
  simp only [Iso.hom_inv_id_app, Functor.id_obj, id_tensorHom_id, Category.id_comp,
    SymmetricCategory.symmetry]

end Symmetric

section BalancedPivotalRibbon
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- In any braided rigid balanced category, `(θ_X)ᘁᘁ = θ_{Xᘁᘁ}`. -/
theorem balancedTwist_doubleRightDualMate (X : C) [TauCeti.BalancedCategory C] :
    (TauCeti.BalancedCategory.twist.hom.app X)ᘁᘁ =
      TauCeti.BalancedCategory.twist.hom.app ((Xᘁ : C)ᘁ : C) := by
  rw [← cancel_epi (TauCeti.drinfeldIso X).hom, ← TauCeti.drinfeldIso_hom_naturality]
  simpa only [Functor.id_obj, Functor.id_map] using
    (TauCeti.BalancedCategory.twist.hom.naturality (TauCeti.drinfeldIso X).hom).symm

@[simp] theorem balancedTwist_inv_doubleRightDualMate (X : C) [TauCeti.BalancedCategory C] :
    (TauCeti.BalancedCategory.twist.inv.app X)ᘁᘁ =
      TauCeti.BalancedCategory.twist.inv.app ((Xᘁ : C)ᘁ : C) := by
  rw [← cancel_epi (TauCeti.drinfeldIso X).hom, ← TauCeti.drinfeldIso_hom_naturality]
  simpa only [Functor.id_obj, Functor.id_map] using
    (TauCeti.BalancedCategory.twist.inv.naturality (TauCeti.drinfeldIso X).hom).symm

/-- For a braided pivotal category, `(balancedOfBraidedPivotal C).twist` satisfies
`(θ_X)ᘁᘁ = θ_{Xᘁᘁ}`. -/
theorem pivotalBalancedTwist_doubleRightDualMate [TauCeti.PivotalCategory C] (X : C) :
    ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app X)ᘁᘁ =
      (TauCeti.balancedOfBraidedPivotal C).twist.hom.app ((Xᘁ : C)ᘁ : C) :=
  @balancedTwist_doubleRightDualMate C _ _ _ _ X (TauCeti.balancedOfBraidedPivotal C)

/-- Twist formula of `TauCeti.pivotalBalancedEquiv`. -/
theorem pivotalBalancedEquiv_twist_eq_iff [TauCeti.PivotalCategory C] (X : C) :
    (TauCeti.pivotalBalancedEquiv C inferInstance).twist.hom.app X =
      (TauCeti.pivotalIsoApp X).hom ≫ (TauCeti.drinfeldIso X).inv := by
  rw [TauCeti.pivotalBalancedEquiv_apply, TauCeti.balancedOfBraidedPivotal_twist_hom_app]

/-- Ribbon–Drinfeld identity under `pivotalOfBalanced`: `(θ_X)ᘁᘁ = θ_{Xᘁᘁ}` and
`((θ_X ≫ θ_X)ᘁ) ≫ (drinfeldIso Xᘁ).hom = ((drinfeldIso X).inv)ᘁ`. -/
theorem ribbonTwist_doubleRightDualMate (X : C) [TauCeti.BalancedCategory C]
    [TauCeti.RibbonCategory C] :
    (TauCeti.BalancedCategory.twist.hom.app X)ᘁᘁ =
        TauCeti.BalancedCategory.twist.hom.app ((Xᘁ : C)ᘁ : C) ∧
      (TauCeti.BalancedCategory.twist.hom.app X ≫ TauCeti.BalancedCategory.twist.hom.app X)ᘁ ≫
        (TauCeti.drinfeldIso (Xᘁ : C)).hom = ((TauCeti.drinfeldIso X).inv)ᘁ := by
  refine ⟨balancedTwist_doubleRightDualMate X, ?_⟩
  have hfy := @TauCeti.pivotalIsoApp_rightDual C _ _ _ (TauCeti.pivotalOfBalanced C) X
  rw [TauCeti.pivotalOfBalanced_pivotalIsoApp_hom, TauCeti.pivotalOfBalanced_pivotalIsoApp_inv,
    comp_rightAdjointMate] at hfy
  have hfy' := congrArg (TauCeti.BalancedCategory.twist.hom.app Xᘁ ≫ ·) hfy
  have htw : TauCeti.BalancedCategory.twist.hom.app Xᘁ ≫
      (TauCeti.BalancedCategory.twist.inv.app X)ᘁ = 𝟙 Xᘁ := by
    rw [TauCeti.RibbonCategory.twist_rightDual, ← comp_rightAdjointMate]
    simp [Iso.inv_hom_id_app, rightAdjointMate_id]
  simp only [← Category.assoc] at hfy'; rw [htw] at hfy'; dsimp only [Functor.id_obj] at hfy'
  rw [Category.id_comp, TauCeti.RibbonCategory.twist_rightDual, ← comp_rightAdjointMate] at hfy'
  exact hfy'

end BalancedPivotalRibbon

section SymmetricBalanced
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]

/-- Symmetric specialization: the induced twist on a symmetric rigid category is `Iso.refl`. -/
theorem balancedOfBraidedPivotal_twist_eq_refl_of_symmetric :
    (TauCeti.balancedOfBraidedPivotal C).twist = Iso.refl (𝟭 C) :=
  TauCeti.balancedOfBraidedPivotal_twist_eq_refl C

end SymmetricBalanced

section BraidedFunctorCompat
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

@[reassoc] theorem mapDoubleRightDualNatIso_comm_drinfeldNatIso
    [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D]
    (F : C ⥤ D) [F.Braided] (X : C) :
    F.map ((TauCeti.drinfeldNatIso (C := C)).hom.app X) ≫
        F.mapDoubleRightDualNatIso.hom.app X =
      (TauCeti.drinfeldNatIso (C := D)).hom.app (F.obj X) := by
  rw [TauCeti.drinfeldNatIso_hom_app, Functor.mapDoubleRightDualNatIso_hom_app,
    TauCeti.drinfeldNatIso_hom_app]
  exact F.map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom X

/-- For any braided functor `F : C ⥤ D` between braided right rigid categories,
`F.mapDoubleRightDualNatIso` is a monoidal natural isomorphism. -/
theorem mapDoubleRightDualNatIso_isMonoidal_of_braided
    [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D]
    (F : C ⥤ D) [F.Braided] :
    NatTrans.IsMonoidal F.mapDoubleRightDualNatIso.hom where
  unit := by
    simp only [Functor.comp_obj, Functor.LaxMonoidal.comp_ε, Category.assoc]
    have h1 : ε (TauCeti.doubleRightDualFunctor C) =
        (TauCeti.drinfeldNatIso (C := C)).hom.app (𝟙_ C) :=
      ((TauCeti.drinfeldNatIso_hom_app (𝟙_ C)).trans TauCeti.drinfeldIso_unit_hom).symm
    have h2 : (TauCeti.drinfeldNatIso (C := D)).hom.app (𝟙_ D) =
        ε (TauCeti.doubleRightDualFunctor D) :=
      (TauCeti.drinfeldNatIso_hom_app (𝟙_ D)).trans TauCeti.drinfeldIso_unit_hom
    have hnat := ((TauCeti.drinfeldNatIso (C := D)).hom.naturality (ε F)).symm
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    rw [h1, mapDoubleRightDualNatIso_comm_drinfeldNatIso, ← hnat, h2]
  tensor X Y := by
    simp only [Functor.comp_obj, Functor.LaxMonoidal.comp_μ, Category.assoc]
    rw [← cancel_epi (F.map ((TauCeti.drinfeldNatIso (C := C)).hom.app X) ⊗ₘ
        F.map ((TauCeti.drinfeldNatIso (C := C)).hom.app Y))]
    have hL : F.map (((TauCeti.drinfeldNatIso (C := C)).hom.app X ⊗ₘ
            (TauCeti.drinfeldNatIso (C := C)).hom.app Y) ≫
          μ (TauCeti.doubleRightDualFunctor C) X Y) ≫
        F.mapDoubleRightDualNatIso.hom.app (X ⊗ Y) =
        F.map ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
          (TauCeti.drinfeldNatIso (C := D)).hom.app (F.obj (X ⊗ Y)) := by
      rw [drinfeldNatIso_braiding]
      simp only [Functor.map_comp, Category.assoc, mapDoubleRightDualNatIso_comm_drinfeldNatIso]
    have hnat := ((TauCeti.drinfeldNatIso (C := D)).hom.naturality (μ F X Y)).symm
    dsimp only [Functor.id_map] at hnat
    rw [Functor.LaxMonoidal.μ_natural_assoc]; dsimp only [Functor.id_obj]
    rw [← Functor.map_comp_assoc, hL, Functor.map_comp, ← Category.assoc (μ F X Y),
      Functor.LaxBraided.braided_assoc, Category.assoc, Category.assoc,
      Functor.LaxBraided.braided_assoc, ← hnat, ← drinfeldNatIso_braiding_assoc (F.obj X) (F.obj Y),
      ← mapDoubleRightDualNatIso_comm_drinfeldNatIso F X,
      ← mapDoubleRightDualNatIso_comm_drinfeldNatIso F Y, tensorHom_comp_tensorHom_assoc]

/-- Between braided pivotal categories, a braided functor `F : C ⥤ D` is pivotal iff it
preserves the induced twists `balancedOfBraidedPivotal`. -/
theorem isPivotal_iff_map_balancedTwist
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D]
    (F : C ⥤ D) [F.Braided] :
    F.IsPivotal ↔ ∀ X : C,
      F.map ((TauCeti.balancedOfBraidedPivotal C).twist.hom.app X) =
        (TauCeti.balancedOfBraidedPivotal D).twist.hom.app (F.obj X) := by
  rw [Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  refine forall_congr' fun X ↦ ?_
  rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    TauCeti.balancedOfBraidedPivotal_twist_hom_app, F.map_comp, F.map_drinfeldIso_inv X,
    ← Category.assoc]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by rwa [← cancel_mono (TauCeti.drinfeldIso (F.obj X)).inv]⟩

/-- Twist compatibility of `F.mapDoubleRightDualNatIso` between balanced rigid categories. -/
theorem mapDoubleRightDualNatIso_twist_compat
    [BraidedCategory C] [RigidCategory C] [BraidedCategory D] [RigidCategory D]
    (F : C ⥤ D) [F.Braided] [hBC : TauCeti.BalancedCategory C]
    [hBD : TauCeti.BalancedCategory D]
    (hθ : ∀ X : C, F.map (TauCeti.BalancedCategory.twist.hom.app X) =
      TauCeti.BalancedCategory.twist.hom.app (F.obj X)) :
    let _ := TauCeti.pivotalOfBalanced C; let _ := TauCeti.pivotalOfBalanced D
    F.IsPivotal ∧ ∀ X : C,
      F.map (@TauCeti.pivotalIsoApp C _ _ _ (TauCeti.pivotalOfBalanced C) X).hom ≫
          F.mapDoubleRightDualNatIso.hom.app X =
        (@TauCeti.pivotalIsoApp D _ _ _ (TauCeti.pivotalOfBalanced D) (F.obj X)).hom := by
  let _ := TauCeti.pivotalOfBalanced C; let _ := TauCeti.pivotalOfBalanced D
  have hp : F.IsPivotal := by
    rw [isPivotal_iff_map_balancedTwist]; intro X
    rw [TauCeti.balancedOfBraidedPivotal_pivotalOfBalanced hBC,
      TauCeti.balancedOfBraidedPivotal_pivotalOfBalanced hBD]
    exact hθ X
  refine ⟨hp, fun X ↦ ?_⟩; rw [Functor.mapDoubleRightDualNatIso_hom_app]
  exact (@Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom
    C _ _ D _ _ _ (TauCeti.pivotalOfBalanced C) _ (TauCeti.pivotalOfBalanced D) F _).mp hp X

end BraidedFunctorCompat
end BraidedPivotalInterop

/-! ### 3. Scalar Commutative Rigs, Dual Category Sections, Grothendieck Rings, and Transport -/

section RigDerivationTransport
section ScalarDualSection
section Explicit
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)]
  [SumCategory C] [MonoidalSumCategory C]

/-- Commutative semiring structure on `End (𝟙_ C)` when `C` is a `MonoidalSumCategory`.
Scoped to avoid typeclass diamonds with `Preadditive`. -/
@[implicit_reducible]
scoped instance scalarCommSemiring : CommSemiring (End (𝟙_ C)) :=
  { endSemiring (𝟙_ C) with mul_comm a b := End.ext (TauCeti.scalar_comm b.asHom a.asHom) }

/-- Scalar projection ring homomorphism `End (𝟙_ (DualCategory C)) →+* End (𝟙_ C)`. -/
noncomputable def fstEndRingHom : End (𝟙_ (DualCategory C)) →+* End (𝟙_ C) where
  toFun f := End.of f.asHom.fst
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

/-- Ring equivalence `End (𝟙_ (DualCategory C)) ≃+* DualNumber (End (𝟙_ C))`. -/
noncomputable def dualEndRingEquiv :
    End (𝟙_ (DualCategory C)) ≃+* DualNumber (End (𝟙_ C)) :=
  @RingEquiv.mk (End (𝟙_ (DualCategory C))) (DualNumber (End (𝟙_ C)))
    (scalarCommSemiring (DualCategory C)).toMul _ (scalarCommSemiring (DualCategory C)).toAdd _
    { toFun := fun f ↦ (End.of f.asHom.fst, End.of f.asHom.snd)
      invFun := fun d ↦ End.of ⟨d.fst.asHom, d.snd.asHom⟩
      left_inv := fun f ↦ End.ext (by ext <;> rfl)
      right_inv := fun d ↦ by ext <;> rfl }
    (fun _ _ ↦ TrivSqZeroExt.ext (End.ext rfl) (End.ext (add_comm _ _)))
    (fun _ _ ↦ by ext <;> rfl)

@[simp] theorem dualEndRingEquiv_eps :
    dualEndRingEquiv C (End.of (DualCategory.eps C)) = DualNumber.eps := by ext <;> rfl

theorem fstHom_comp_dualEndRingEquiv :
    (TrivSqZeroExt.fstHom (End (𝟙_ C)) (End (𝟙_ C)) (End (𝟙_ C))).toRingHom.comp
        (dualEndRingEquiv C).toRingHom = fstEndRingHom C := by ext f; rfl

theorem fstEndRingHom_comp_dualEndRingEquiv_symm :
    (fstEndRingHom C).comp (dualEndRingEquiv C).symm.toRingHom =
      (TrivSqZeroExt.fstHom (End (𝟙_ C)) (End (𝟙_ C)) (End (𝟙_ C))).toRingHom := by ext d <;> rfl

/-- Exact equivalence between `RigDerivation (End (𝟙_ C))` and rig sections
`End (𝟙_ C) →+* End (𝟙_ (DualCategory C))` splitting `fstEndRingHom C`. -/
noncomputable def rigDerivationDualSectionEquiv :
    RigDerivation (End (𝟙_ C)) ≃
      { φ : End (𝟙_ C) →+* End (𝟙_ (DualCategory C)) // (fstEndRingHom C).comp φ = RingHom.id _ } :=
  (RigDerivation.equivDualSection (S := End (𝟙_ C))).trans
    { toFun := fun p ↦ ⟨(dualEndRingEquiv C).symm.toRingHom.comp p.1,
        RingHom.ext fun a ↦ End.ext (congrArg End.asHom (DFunLike.congr_fun p.2 a))⟩
      invFun := fun q ↦
        ⟨(dualEndRingEquiv C).toRingHom.comp q.1, RingHom.ext fun a ↦ DFunLike.congr_fun q.2 a⟩
      left_inv := fun p ↦ Subtype.ext (RingHom.ext fun a ↦ (dualEndRingEquiv C).right_inv (p.1 a))
      right_inv := fun q ↦ Subtype.ext (RingHom.ext fun a ↦ (dualEndRingEquiv C).left_inv (q.1 a)) }

end Explicit

section Implicit
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)]
  [SumCategory C] [MonoidalSumCategory C]

@[simp] theorem fstEndRingHom_apply_asHom (f : End (𝟙_ (DualCategory C))) :
    (fstEndRingHom C f).asHom = (DualCategory.fstFunctor C).map f.asHom := (rfl)

@[simp] theorem dualEndRingEquiv_apply_fst (f : End (𝟙_ (DualCategory C))) :
    (dualEndRingEquiv C f).fst = End.of f.asHom.fst := (rfl)

@[simp] theorem dualEndRingEquiv_apply_snd (f : End (𝟙_ (DualCategory C))) :
    (dualEndRingEquiv C f).snd = End.of f.asHom.snd := (rfl)

@[simp] theorem dualEndRingEquiv_symm_apply_asHom (d : DualNumber (End (𝟙_ C))) :
    ((dualEndRingEquiv C).symm d).asHom = ⟨d.fst.asHom, d.snd.asHom⟩ := (rfl)

/-- Restriction of `CatDerivation C` to `RigDerivation (End (𝟙_ C))`. -/
def catDerivationToScalarRigDerivation (D : CatDerivation C) : RigDerivation (End (𝟙_ C)) where
  toFun a := End.of (D.deriv a.asHom)
  map_add' a b := End.ext (D.map_add a.asHom b.asHom)
  map_one' := End.ext (D.map_id (𝟙_ C))
  leibniz' a b := by
    ext; change D.deriv (b.asHom ≫ a.asHom) = D.deriv b.asHom ≫ a.asHom + b.asHom ≫ D.deriv a.asHom
    rw [D.map_comp, add_comm]

@[simp] theorem catDerivationToScalarRigDerivation_apply_asHom (D : CatDerivation C)
    (a : End (𝟙_ C)) : (catDerivationToScalarRigDerivation D a).asHom = D.deriv a.asHom := (rfl)

@[simp] theorem rigDerivation_dualSection_equiv_apply_asHom (d : RigDerivation (End (𝟙_ C)))
    (a : End (𝟙_ C)) :
    ((rigDerivationDualSectionEquiv C d).1 a).asHom =
      ⟨(d.toDualRingHom a).fst.asHom, (d.toDualRingHom a).snd.asHom⟩ := by
  dsimp only [rigDerivationDualSectionEquiv, Equiv.trans_apply,
    RigDerivation.equivDualSection_apply]; rfl

@[simp] theorem rigDerivation_dualSection_equiv_symm_apply
    (q : { φ : End (𝟙_ C) →+* End (𝟙_ (DualCategory C)) //
        (fstEndRingHom C).comp φ = RingHom.id _ }) (a : End (𝟙_ C)) :
    ((rigDerivationDualSectionEquiv C).symm q a) = End.of (q.1 a).asHom.snd :=
  (RigDerivation.equivDualSection_symm_apply (S := End (𝟙_ C)) _ a).trans rfl

theorem rigDerivation_dualSection_equiv_catDerivation (D : CatDerivation C) (a : End (𝟙_ C)) :
    ((rigDerivationDualSectionEquiv C (catDerivationToScalarRigDerivation D)).1 a).asHom =
      (CatDerivation.equivDualFunctor D).mapHom a.asHom := by ext <;> simp

end Implicit
end ScalarDualSection

section RingGrothendieck
variable {S T : Type*} [CommSemiring S] [CommSemiring T]

/-- Transport of rig derivations along a semiring isomorphism `e : S ≃+* T`. -/
def rigDerivationEquivOfRingEquiv (e : S ≃+* T) : RigDerivation S ≃ RigDerivation T where
  toFun d :=
    { toFun := fun t ↦ e (d (e.symm t)), map_add' := fun _ _ ↦ by simp [RigDerivation.map_add]
      map_one' := by simp, leibniz' := fun _ _ ↦ by simp [RigDerivation.map_mul] }
  invFun d :=
    { toFun := fun s ↦ e.symm (d (e s)), map_add' := fun _ _ ↦ by simp [RigDerivation.map_add]
      map_one' := by simp, leibniz' := fun _ _ ↦ by simp [RigDerivation.map_mul] }
  left_inv d := by ext s; change e.symm (e (d (e.symm (e s)))) = d s; simp
  right_inv d := by ext t; change e (e.symm (d (e (e.symm t)))) = d t; simp

@[simp] theorem rigDerivationEquivOfRingEquiv_apply (e : S ≃+* T) (d : RigDerivation S) (t : T) :
    rigDerivationEquivOfRingEquiv e d t = e (d (e.symm t)) := (rfl)

@[simp] theorem rigDerivationEquivOfRingEquiv_symm_apply (e : S ≃+* T) (d : RigDerivation T)
    (s : S) : (rigDerivationEquivOfRingEquiv e).symm d s = e.symm (d (e s)) := (rfl)

/-- Ring homomorphism `DualNumber S →+* DualNumber T` induced by `f : S →+* T`. -/
noncomputable def dualNumberMapRingHom (f : S →+* T) : DualNumber S →+* DualNumber T where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' _ _ := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' _ _ := by apply TrivSqZeroExt.ext <;> simp

@[simp] theorem dualNumberMapRingHom_fst (f : S →+* T) (x : DualNumber S) :
    (dualNumberMapRingHom f x).fst = f x.fst := by simp [dualNumberMapRingHom]

@[simp] theorem dualNumberMapRingHom_snd (f : S →+* T) (x : DualNumber S) :
    (dualNumberMapRingHom f x).snd = f x.snd := by simp [dualNumberMapRingHom]

@[simp] theorem rigDerivation_map_neg {R : Type*} [CommRing R] (d : RigDerivation R) (a : R) :
    d (-a) = -d a := eq_neg_of_add_eq_zero_left (by rw [← d.map_add, neg_add_cancel, d.map_zero])

@[simp] theorem rigDerivation_map_sub {R : Type*} [CommRing R] (d : RigDerivation R) (a b : R) :
    d (a - b) = d a - d b := by
  rw [sub_eq_add_neg, d.map_add, rigDerivation_map_neg, ← sub_eq_add_neg]

theorem grothendieck_dualSection_fst (φ : S →+* DualNumber S)
    (hφ : (TrivSqZeroExt.fstHom S S S : DualNumber S →+* S).comp φ = RingHom.id S) :
    (TrivSqZeroExt.fstHom (Algebra.GrothendieckAddGroup S) (Algebra.GrothendieckAddGroup S)
        (Algebra.GrothendieckAddGroup S) :
        DualNumber (Algebra.GrothendieckAddGroup S) →+* Algebra.GrothendieckAddGroup S).comp
      (Algebra.GrothendieckAddGroup.liftRingHom
        ((dualNumberMapRingHom Algebra.GrothendieckAddGroup.ofRingHom).comp φ)) =
      RingHom.id (Algebra.GrothendieckAddGroup S) := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext; intro a
  have hfa : (φ a).fst = a := DFunLike.congr_fun hφ a
  change TrivSqZeroExt.fst (Algebra.GrothendieckAddGroup.liftRingHom
      ((dualNumberMapRingHom Algebra.GrothendieckAddGroup.ofRingHom).comp φ)
      (Algebra.GrothendieckAddGroup.of a)) = _
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply,
    dualNumberMapRingHom_fst, Algebra.GrothendieckAddGroup.ofRingHom_apply, hfa]; rfl

/-- Unique extension of `d : RigDerivation S` to `Algebra.GrothendieckAddGroup S`. -/
noncomputable def rigDerivationToGrothendieck (d : RigDerivation S) :
    RigDerivation (Algebra.GrothendieckAddGroup S) :=
  RigDerivation.ofDualSection (Algebra.GrothendieckAddGroup.liftRingHom
    ((dualNumberMapRingHom Algebra.GrothendieckAddGroup.ofRingHom).comp d.toDualRingHom))
    (grothendieck_dualSection_fst d.toDualRingHom
      (RingHom.ext fun a ↦ RigDerivation.fst_toDualRingHom d a))

theorem rigDerivationToGrothendieck_apply_of (d : RigDerivation S) (a : S) :
    rigDerivationToGrothendieck d (Algebra.GrothendieckAddGroup.of a) =
      Algebra.GrothendieckAddGroup.of (d a) := by
  rw [rigDerivationToGrothendieck, RigDerivation.ofDualSection_apply,
    Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply,
    dualNumberMapRingHom_snd, Algebra.GrothendieckAddGroup.ofRingHom_apply,
    RigDerivation.snd_toDualRingHom]

theorem rigDerivationToGrothendieck_apply_sub (d : RigDerivation S) (a b : S) :
    rigDerivationToGrothendieck d
        (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b) =
      Algebra.GrothendieckAddGroup.of (d a) - Algebra.GrothendieckAddGroup.of (d b) := by
  rw [rigDerivation_map_sub, rigDerivationToGrothendieck_apply_of,
    rigDerivationToGrothendieck_apply_of]

theorem rigDerivationToGrothendieck_toDualRingHom (d : RigDerivation S) :
    (rigDerivationToGrothendieck d).toDualRingHom =
      Algebra.GrothendieckAddGroup.liftRingHom
        ((dualNumberMapRingHom Algebra.GrothendieckAddGroup.ofRingHom).comp d.toDualRingHom) := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext; intro a
  change (rigDerivationToGrothendieck d).toDualRingHom (Algebra.GrothendieckAddGroup.of a) =
    Algebra.GrothendieckAddGroup.liftRingHom _ (Algebra.GrothendieckAddGroup.of a)
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply]
  apply TrivSqZeroExt.ext
  · simp [Algebra.GrothendieckAddGroup.ofRingHom_apply]
  · rw [RigDerivation.snd_toDualRingHom, rigDerivationToGrothendieck_apply_of,
      dualNumberMapRingHom_snd, Algebra.GrothendieckAddGroup.ofRingHom_apply,
      RigDerivation.snd_toDualRingHom]

/-- Uniqueness of `rigDerivationToGrothendieck` along `Algebra.GrothendieckAddGroup.of`. -/
theorem rigDerivationToGrothendieck_unique (d : RigDerivation S)
    (D : RigDerivation (Algebra.GrothendieckAddGroup S))
    (hD : ∀ a : S, D (Algebra.GrothendieckAddGroup.of a) = Algebra.GrothendieckAddGroup.of (d a)) :
    D = rigDerivationToGrothendieck d := by
  ext x; obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  rw [rigDerivation_map_sub, rigDerivationToGrothendieck_apply_sub, hD, hD]

theorem rigDerivationToGrothendieck_ofDualSection (φ : S →+* DualNumber S)
    (hφ : (TrivSqZeroExt.fstHom S S S : DualNumber S →+* S).comp φ = RingHom.id S) :
    rigDerivationToGrothendieck (RigDerivation.ofDualSection φ hφ) =
      RigDerivation.ofDualSection (Algebra.GrothendieckAddGroup.liftRingHom
          ((dualNumberMapRingHom Algebra.GrothendieckAddGroup.ofRingHom).comp φ))
        (grothendieck_dualSection_fst φ hφ) := by
  refine (rigDerivationToGrothendieck_unique
    (RigDerivation.ofDualSection φ hφ) _ fun a ↦ ?_).symm
  simp only [RigDerivation.ofDualSection_apply, Algebra.GrothendieckAddGroup.liftRingHom_apply_of,
    RingHom.comp_apply, dualNumberMapRingHom_snd, Algebra.GrothendieckAddGroup.ofRingHom_apply]

private lemma grothendieck_lift_comp_of {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (g : B →+* A) (hfg : ∀ a : A, g (f a) = a) (x : Algebra.GrothendieckAddGroup A) :
    Algebra.GrothendieckAddGroup.liftRingHom (Algebra.GrothendieckAddGroup.ofRingHom.comp g)
      (Algebra.GrothendieckAddGroup.liftRingHom (Algebra.GrothendieckAddGroup.ofRingHom.comp f) x) =
      x := by
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  simp only [map_sub, Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply,
    Algebra.GrothendieckAddGroup.ofRingHom_apply, hfg]

/-- Ring isomorphism between Grothendieck rings induced by `e : S ≃+* T`. -/
noncomputable def grothendieckRingEquivOfRingEquiv (e : S ≃+* T) :
    Algebra.GrothendieckAddGroup S ≃+* Algebra.GrothendieckAddGroup T :=
  let toHom := Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp e.toRingHom)
  let invHom := Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp e.symm.toRingHom)
  { toFun := toHom, invFun := invHom
    left_inv := grothendieck_lift_comp_of e.toRingHom e.symm.toRingHom e.symm_apply_apply
    right_inv := grothendieck_lift_comp_of e.symm.toRingHom e.toRingHom e.apply_symm_apply
    map_mul' := toHom.map_mul, map_add' := toHom.map_add }

theorem grothendieckRingEquivOfRingEquiv_of (e : S ≃+* T) (a : S) :
    grothendieckRingEquivOfRingEquiv e (Algebra.GrothendieckAddGroup.of a) =
      Algebra.GrothendieckAddGroup.of (e a) := by
  change Algebra.GrothendieckAddGroup.liftRingHom _ (Algebra.GrothendieckAddGroup.of a) = _
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply,
    Algebra.GrothendieckAddGroup.ofRingHom_apply]; rfl

theorem grothendieckRingEquivOfRingEquiv_symm_of (e : S ≃+* T) (b : T) :
    (grothendieckRingEquivOfRingEquiv e).symm (Algebra.GrothendieckAddGroup.of b) =
      Algebra.GrothendieckAddGroup.of (e.symm b) := by
  change Algebra.GrothendieckAddGroup.liftRingHom _ (Algebra.GrothendieckAddGroup.of b) = _
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply,
    Algebra.GrothendieckAddGroup.ofRingHom_apply]; rfl

theorem rigDerivationToGrothendieck_natural (e : S ≃+* T) (d : RigDerivation S) :
    rigDerivationEquivOfRingEquiv (grothendieckRingEquivOfRingEquiv e)
        (rigDerivationToGrothendieck d) =
      rigDerivationToGrothendieck (rigDerivationEquivOfRingEquiv e d) :=
  rigDerivationToGrothendieck_unique (rigDerivationEquivOfRingEquiv e d) _ fun b ↦ by
    rw [rigDerivationEquivOfRingEquiv_apply, grothendieckRingEquivOfRingEquiv_symm_of,
      rigDerivationToGrothendieck_apply_of, grothendieckRingEquivOfRingEquiv_of,
      rigDerivationEquivOfRingEquiv_apply]

end RingGrothendieck

section DoubleDualTransport
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]

/-- Commutative semiring on `End ((doubleRightDualFunctor C).obj (𝟙_ C))`. -/
@[implicit_reducible]
noncomputable scoped instance doubleRightDualScalarCommSemiring :
    CommSemiring (End ((TauCeti.doubleRightDualFunctor C).obj (𝟙_ C))) :=
  { endSemiring ((TauCeti.doubleRightDualFunctor C).obj (𝟙_ C)) with
    mul_comm a b := by
      have ha := (doubleRightDualFunctorFullyFaithful (C := C)).map_preimage a.asHom
      have hb := (doubleRightDualFunctorFullyFaithful (C := C)).map_preimage b.asHom
      ext; change b.asHom ≫ a.asHom = a.asHom ≫ b.asHom
      rw [← ha, ← hb, ← Functor.map_comp, ← Functor.map_comp, TauCeti.scalar_comm] }

/-- Ring isomorphism `End (𝟙_ C) ≃+* End ((doubleRightDualFunctor C).obj (𝟙_ C))`. -/
noncomputable def doubleRightDualScalarRingEquiv :
    End (𝟙_ C) ≃+* End ((TauCeti.doubleRightDualFunctor C).obj (𝟙_ C)) :=
  { doubleRightDualEndEquiv (𝟙_ C) with
    map_add' f g := by ext; exact doubleRightDualFunctor_map_add f.asHom g.asHom }

@[simp] theorem doubleRightDualScalarRingEquiv_apply_asHom (a : End (𝟙_ C)) :
    (doubleRightDualScalarRingEquiv C a).asHom =
      (TauCeti.doubleRightDualFunctor C).map a.asHom := (rfl)

theorem doubleRightDualScalarRingEquiv_conj_ε (a : End (𝟙_ C)) :
    ε (TauCeti.doubleRightDualFunctor C) ≫ (doubleRightDualScalarRingEquiv C a).asHom ≫
        η (TauCeti.doubleRightDualFunctor C) = a.asHom :=
  ε_comp_doubleRightDual_map_comp_η a.asHom

/-- Transport of scalar `RigDerivation`s across `doubleRightDualScalarRingEquiv C`. -/
noncomputable def doubleRightDualRigDerivationTransport :
    RigDerivation (End (𝟙_ C)) ≃
      RigDerivation (End ((TauCeti.doubleRightDualFunctor C).obj (𝟙_ C))) :=
  rigDerivationEquivOfRingEquiv (doubleRightDualScalarRingEquiv C)

/-- Transport of Grothendieck-ring `RigDerivation`s across `doubleRightDualScalarRingEquiv C`. -/
noncomputable def doubleRightDualGrothendieckRigDerivationTransport :
    RigDerivation (Algebra.GrothendieckAddGroup (End (𝟙_ C))) ≃
      RigDerivation (Algebra.GrothendieckAddGroup
        (End ((TauCeti.doubleRightDualFunctor C).obj (𝟙_ C)))) :=
  rigDerivationEquivOfRingEquiv
    (grothendieckRingEquivOfRingEquiv (doubleRightDualScalarRingEquiv C))

theorem doubleRightDual_grothendieck_comm (d : RigDerivation (End (𝟙_ C))) :
    doubleRightDualGrothendieckRigDerivationTransport C (rigDerivationToGrothendieck d) =
      rigDerivationToGrothendieck (doubleRightDualRigDerivationTransport C d) :=
  rigDerivationToGrothendieck_natural (doubleRightDualScalarRingEquiv C) d

end DoubleDualTransport

section CatDerivationEquivTransport

/-- Conjugation by `ε` and `η` of `doubleLeftDualFunctor C` is the identity on scalars. -/
theorem ε_comp_doubleLeftDual_map_comp_η {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (a : 𝟙_ C ⟶ 𝟙_ C) :
    ε (TauCeti.doubleLeftDualFunctor C) ≫ (TauCeti.doubleLeftDualFunctor C).map a ≫
        η (TauCeti.doubleLeftDualFunctor C) = a := by
  let E := TauCeti.doubleRightDualEquivalence C
  have hu : E.unitIso.hom.app (𝟙_ C) ≫ E.inverse.map (η E.functor) = ε E.inverse :=
    Equivalence.unitIso_hom_app_comp_inverse_map_η_functor E
  have hu' : E.inverse.map (ε E.functor) ≫ E.unitIso.inv.app (𝟙_ C) = η E.inverse := by
    rw [← cancel_epi (ε E.inverse), Functor.Monoidal.ε_η, ← hu]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Functor.Monoidal.η_ε,
      _root_.CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]; rfl
  have hs : a ≫ ε E.functor = ε E.functor ≫ E.functor.map a := scalar_comp_doubleRightDual_ε a
  have hlhs : ε (TauCeti.doubleLeftDualFunctor C) ≫ (TauCeti.doubleLeftDualFunctor C).map a ≫
      η (TauCeti.doubleLeftDualFunctor C) = ε E.inverse ≫ E.inverse.map a ≫ η E.inverse := rfl
  rw [hlhs, ← hu, ← hu']
  simp only [Category.assoc, ← Functor.map_comp_assoc, hs, Functor.Monoidal.η_ε_assoc]
  have hnat := E.unitIso.hom.naturality a
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
  simp only [Functor.id_obj, Category.comp_id]

@[reassoc]
private lemma monoidalEquiv_conj_right {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]
    (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] (X Y : D) :
    μ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫ e.functor.map (μ e.inverse X Y) ≫
        e.counitIso.hom.app (X ⊗ Y) = e.counitIso.hom.app X ⊗ₘ e.counitIso.hom.app Y := by
  rw [Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Functor.Monoidal.μ_δ_assoc]

@[reassoc]
private lemma monoidalEquiv_conj_left {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]
    (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] (X Y : D) :
    e.counitIso.inv.app (X ⊗ Y) ≫ e.functor.map (δ e.inverse X Y) ≫
        δ e.functor (e.inverse.obj X) (e.inverse.obj Y) =
      e.counitIso.inv.app X ⊗ₘ e.counitIso.inv.app Y := by
  rw [← cancel_mono (e.counitIso.hom.app X ⊗ₘ e.counitIso.hom.app Y),
    tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app, id_tensorHom_id,
    ← monoidalEquiv_conj_right, ← cancel_epi (e.counitIso.hom.app (X ⊗ Y))]
  simp only [Category.assoc, Functor.id_obj, Iso.hom_inv_id_app_assoc, Functor.Monoidal.δ_μ_assoc,
    ← Functor.map_comp_assoc, Functor.Monoidal.δ_μ, _root_.CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

section MonoidalEquivTransport

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [∀ X Y : D, AddCommMonoid (X ⟶ Y)]
  [SumCategory C] [MonoidalSumCategory C] [SumCategory D] [MonoidalSumCategory D]

/-- Transport a `CatDerivation C` along any monoidal equivalence `e : C ≌ D`. -/
noncomputable def catDerivationMonoidalEquivTransport
    (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (hF0 : ∀ {X Y : C}, e.functor.map (0 : X ⟶ Y) = 0)
    (hFadd : ∀ {X Y : C} (f g : X ⟶ Y),
      e.functor.map (f + g) = e.functor.map f + e.functor.map g)
    (hG0 : ∀ {X Y : D}, e.inverse.map (0 : X ⟶ Y) = 0)
    (hGadd : ∀ {X Y : D} (f g : X ⟶ Y),
      e.inverse.map (f + g) = e.inverse.map f + e.inverse.map g)
    (Δ : CatDerivation C) (hε : Δ.deriv (ε e.inverse) = 0)
    (hμ : ∀ X Y : D, Δ.deriv (μ e.inverse X Y) = 0) :
    CatDerivation D :=
  let hδ (A B : D) : Δ.deriv (δ e.inverse A B) = 0 := by
    simpa [Functor.Monoidal.μIso_inv] using
      Δ.map_iso_inv_eq_zero (Functor.Monoidal.μIso e.inverse A B) (hμ A B)
  let hη : Δ.deriv (η e.inverse) = 0 := by
    simpa [Functor.Monoidal.εIso_inv] using
      Δ.map_iso_inv_eq_zero (Functor.Monoidal.εIso e.inverse) hε
  { deriv := fun {X Y} f ↦ e.counitIso.inv.app X ≫
      e.functor.map (Δ.deriv (e.inverse.map f)) ≫ e.counitIso.hom.app Y
    map_zero' := fun {_ _} ↦ by
      rw [hG0, Δ.map_zero, hF0, SumCategory.zero_comp, SumCategory.comp_zero]
    map_add' := fun f g ↦ by
      rw [hGadd, Δ.map_add, hFadd, SumCategory.add_comp, SumCategory.comp_add]
    map_id' := fun _ ↦ by
      rw [e.inverse.map_id, Δ.map_id, hF0, SumCategory.zero_comp, SumCategory.comp_zero]
    map_comp' := fun f g ↦ by
      rw [e.inverse.map_comp, Δ.map_comp, hFadd, SumCategory.add_comp, SumCategory.comp_add]
      simp only [Functor.map_comp, Category.assoc]
      have hL := e.counitIso.inv.naturality f; have hR := e.counitIso.hom.naturality g
      dsimp only [Functor.comp_map, Functor.id_map] at hL hR
      congr 1; · rw [← Category.assoc (e.counitIso.inv.app _), ← hL, Category.assoc]
      · rw [hR]
    map_whiskerLeft' := fun X {Y Z} f ↦ by
      have hGX : Δ.deriv (e.inverse.map (X ◁ f)) =
          δ e.inverse X Y ≫ e.inverse.obj X ◁ Δ.deriv (e.inverse.map f) ≫ μ e.inverse X Z := by
        rw [Functor.Monoidal.map_whiskerLeft]
        simp only [Δ.map_comp, hδ, hμ, CatDerivation.map_whiskerLeft, SumCategory.zero_comp,
          SumCategory.comp_zero, add_zero, zero_add]
      rw [hGX, Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
      simp only [Category.assoc]
      rw [monoidalEquiv_conj_left_assoc e X Y, monoidalEquiv_conj_right e X Z,
        ← id_tensorHom (e.functor.obj (e.inverse.obj X)), tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom, Category.comp_id, Iso.inv_hom_id_app]
      dsimp only [Functor.id_obj]; rw [id_tensorHom]; simp only [Category.assoc]
    map_whiskerRight' := fun {X Y} f Z ↦ by
      have hGf : Δ.deriv (e.inverse.map (f ▷ Z)) =
          δ e.inverse X Z ≫ Δ.deriv (e.inverse.map f) ▷ e.inverse.obj Z ≫ μ e.inverse Y Z := by
        rw [Functor.Monoidal.map_whiskerRight]
        simp only [Δ.map_comp, hδ, hμ, CatDerivation.map_whiskerRight, SumCategory.zero_comp,
          SumCategory.comp_zero, add_zero, zero_add]
      rw [hGf, Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerRight]
      simp only [Category.assoc]
      rw [monoidalEquiv_conj_left_assoc e X Z, monoidalEquiv_conj_right e Y Z,
        ← tensorHom_id _ (e.functor.obj (e.inverse.obj Z)), tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom, Category.comp_id, Iso.inv_hom_id_app]
      dsimp only [Functor.id_obj]; rw [tensorHom_id]; simp only [Category.assoc]
    map_associator_hom' := fun X Y Z ↦ by
      rw [Functor.Monoidal.map_associator]
      simp only [Δ.map_comp, hδ, hμ, CatDerivation.map_whiskerRight, CatDerivation.map_whiskerLeft,
        CatDerivation.map_associator_hom, MonoidalSumCategory.zero_whiskerRight,
        MonoidalSumCategory.whiskerLeft_zero, SumCategory.zero_comp, SumCategory.comp_zero,
        add_zero, hF0]
    map_leftUnitor_hom' := fun X ↦ by
      rw [Functor.Monoidal.map_leftUnitor]
      simp only [Δ.map_comp, hδ, hη, CatDerivation.map_whiskerRight,
        CatDerivation.map_leftUnitor_hom, MonoidalSumCategory.zero_whiskerRight,
        SumCategory.zero_comp, SumCategory.comp_zero, add_zero, hF0]
    map_rightUnitor_hom' := fun X ↦ by
      rw [Functor.Monoidal.map_rightUnitor]
      simp only [Δ.map_comp, hδ, hη, CatDerivation.map_whiskerLeft,
        CatDerivation.map_rightUnitor_hom, MonoidalSumCategory.whiskerLeft_zero,
        SumCategory.zero_comp, SumCategory.comp_zero, add_zero, hF0] }

@[simp] theorem catDerivationMonoidalEquivTransport_deriv
    (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (hF0 : ∀ {X Y : C}, e.functor.map (0 : X ⟶ Y) = 0)
    (hFadd : ∀ {X Y : C} (f g : X ⟶ Y),
      e.functor.map (f + g) = e.functor.map f + e.functor.map g)
    (hG0 : ∀ {X Y : D}, e.inverse.map (0 : X ⟶ Y) = 0)
    (hGadd : ∀ {X Y : D} (f g : X ⟶ Y),
      e.inverse.map (f + g) = e.inverse.map f + e.inverse.map g)
    (Δ : CatDerivation C) (hε : Δ.deriv (ε e.inverse) = 0)
    (hμ : ∀ X Y : D, Δ.deriv (μ e.inverse X Y) = 0) {X Y : D} (f : X ⟶ Y) :
    (catDerivationMonoidalEquivTransport e hF0 hFadd hG0 hGadd Δ hε hμ).deriv f =
      e.counitIso.inv.app X ≫ e.functor.map (Δ.deriv (e.inverse.map f)) ≫
        e.counitIso.hom.app Y := (rfl)

end MonoidalEquivTransport

section RigidCatDerivation
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]

private lemma doubleRightDualFunctor_map_zero {X Y : C} :
    (TauCeti.doubleRightDualFunctor C).map (0 : X ⟶ Y) = 0 := by
  change (0 : X ⟶ Y)ᘁᘁ = 0; rw [rightAdjointMate_zero, rightAdjointMate_zero]

private lemma doubleLeftDualFunctor_map_zero {X Y : C} :
    (TauCeti.doubleLeftDualFunctor C).map (0 : X ⟶ Y) = 0 := by
  change (ᘁ(ᘁ(0 : X ⟶ Y))) = 0; rw [leftAdjointMate_zero, leftAdjointMate_zero]

private lemma doubleLeftDualFunctor_map_add {X Y : C} (f g : X ⟶ Y) :
    (TauCeti.doubleLeftDualFunctor C).map (f + g) =
      (TauCeti.doubleLeftDualFunctor C).map f + (TauCeti.doubleLeftDualFunctor C).map g := by
  change (ᘁ(ᘁ(f + g))) = (ᘁ(ᘁf : (ᘁY : C) ⟶ ᘁX)) + (ᘁ(ᘁg : (ᘁY : C) ⟶ ᘁX))
  rw [leftAdjointMate_add, leftAdjointMate_add]

/-- Transport of `CatDerivation` across `TauCeti.doubleRightDualEquivalence C`. -/
noncomputable def catDerivationDoubleRightDualTransport (Δ : CatDerivation C)
    (hε : Δ.deriv (ε (TauCeti.doubleLeftDualFunctor C)) = 0)
    (hμ : ∀ X Y : C, Δ.deriv (μ (TauCeti.doubleLeftDualFunctor C) X Y) = 0) :
    CatDerivation C :=
  catDerivationMonoidalEquivTransport (TauCeti.doubleRightDualEquivalence C)
    doubleRightDualFunctor_map_zero doubleRightDualFunctor_map_add
    doubleLeftDualFunctor_map_zero doubleLeftDualFunctor_map_add Δ hε hμ

@[simp] theorem catDerivationDoubleRightDualTransport_deriv (Δ : CatDerivation C)
    (hε : Δ.deriv (ε (TauCeti.doubleLeftDualFunctor C)) = 0)
    (hμ : ∀ X Y : C, Δ.deriv (μ (TauCeti.doubleLeftDualFunctor C) X Y) = 0)
    {X Y : C} (f : X ⟶ Y) :
    (catDerivationDoubleRightDualTransport Δ hε hμ).deriv f =
      (TauCeti.doubleRightDualEquivalence C).counitIso.inv.app X ≫
        (TauCeti.doubleRightDualFunctor C).map (Δ.deriv ((TauCeti.doubleLeftDualFunctor C).map f)) ≫
        (TauCeti.doubleRightDualEquivalence C).counitIso.hom.app Y := (rfl)

/-- Any `CatDerivation` annihilating left coevaluation and evaluation morphisms annihilates
`ε (doubleLeftDualFunctor C)` and `μ (doubleLeftDualFunctor C)`. -/
theorem deriv_doubleLeftDual_comparisons_eq_zero (Δ : CatDerivation C)
    (hηL : ∀ X : C, Δ.deriv (η_ (ᘁX) X) = 0) (hεL : ∀ X : C, Δ.deriv (ε_ (ᘁX) X) = 0) :
    Δ.deriv (ε (TauCeti.doubleLeftDualFunctor C)) = 0 ∧
      ∀ X Y : C, Δ.deriv (μ (TauCeti.doubleLeftDualFunctor C) X Y) = 0 := by
  have hleftMate_zero : ∀ {X X' Y Y' : C} (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
      (_ : Δ.deriv (@ExactPairing.coevaluation C _ _ X' X pX) = 0)
      (_ : Δ.deriv (@ExactPairing.evaluation C _ _ Y' Y pY) = 0)
      (f : X ⟶ Y) (_ : Δ.deriv f = 0), Δ.deriv (ExactPairing.leftMate pX pY f) = 0 := by
    intro X X' Y Y' pX pY hη hε f hf
    have heq : ExactPairing.leftMate pX pY f = @leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f :=
      ExactPairing.leftHom_ext ((ExactPairing.coevaluation_comp_leftMate pX pY f).trans
        (@coevaluation_comp_leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f).symm)
    rw [heq]; dsimp [leftAdjointMate]
    simp only [Δ.map_comp, Δ.map_leftUnitor_inv, Δ.map_whiskerRight, hη,
      MonoidalSumCategory.zero_whiskerRight, Δ.map_whiskerLeft, hf,
      MonoidalSumCategory.whiskerLeft_zero, Δ.map_associator_hom, hε, Δ.map_rightUnitor_hom,
      SumCategory.zero_comp, SumCategory.comp_zero, add_zero]
  have hLunit_hom : Δ.deriv (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact
      exactPairingUnit).hom = 0 := by
    rw [ExactPairing.leftDualIso_hom]
    exact hleftMate_zero exactPairingUnit (LeftRigidCategory.leftDual (𝟙_ C)).exact
      (Δ.map_rightUnitor_inv _) (hεL (𝟙_ C)) (𝟙 (𝟙_ C)) (Δ.map_id _)
  have hLtensor_hom : ∀ X Y : C, Δ.deriv (leftDualTensorIso X Y).hom = 0 := by
    intro X Y; rw [leftDualTensorIso, ExactPairing.leftDualIso_hom]
    refine hleftMate_zero ExactPairing.tensor (LeftRigidCategory.leftDual (X ⊗ Y)).exact ?_
      (hεL (X ⊗ Y)) (𝟙 (X ⊗ Y)) (Δ.map_id _)
    dsimp [ExactPairing.tensor_coevaluation, monoidalComp]
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Δ.map_comp, Δ.map_id, Δ.map_associator_hom, Δ.map_associator_inv, Δ.map_rightUnitor_inv,
      Δ.map_whiskerLeft, Δ.map_whiskerRight, hηL, MonoidalSumCategory.whiskerLeft_zero,
      MonoidalSumCategory.zero_whiskerRight, SumCategory.zero_comp, SumCategory.comp_zero, add_zero]
  refine ⟨?_, fun X Y ↦ ?_⟩
  · have h1 := hleftMate_zero HasLeftDual.exact (LeftRigidCategory.leftDual (𝟙_ C)).exact
      (hηL _) (hεL _) _ hLunit_hom
    have h2 : Δ.deriv ((leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact
        exactPairingUnit).inv ≫ ExactPairing.leftMate HasLeftDual.exact
        (LeftRigidCategory.leftDual (𝟙_ C)).exact (leftDualIso
        (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit).hom) = 0 := by
      rw [Δ.map_comp, Δ.map_iso_inv_eq_zero _ hLunit_hom, h1, SumCategory.zero_comp,
        SumCategory.comp_zero, add_zero]
    exact (congrArg Δ.deriv (TauCeti.doubleLeftDualFunctor_ε C)).trans h2
  · have h1 := hleftMate_zero HasLeftDual.exact HasLeftDual.exact (hηL _) (hεL _) _
      (hLtensor_hom X Y)
    have h2 : Δ.deriv ((leftDualTensorIso (ᘁY) (ᘁX)).inv ≫
        ExactPairing.leftMate HasLeftDual.exact HasLeftDual.exact
          (leftDualTensorIso X Y).hom) = 0 := by
      rw [Δ.map_comp, Δ.map_iso_inv_eq_zero (leftDualTensorIso (ᘁY) (ᘁX))
        (hLtensor_hom (ᘁY) (ᘁX)), h1, SumCategory.zero_comp, SumCategory.comp_zero, add_zero]
    have hμeq : μ (TauCeti.doubleLeftDualFunctor C) X Y = (leftDualTensorIso (ᘁY) (ᘁX)).inv ≫
        ExactPairing.leftMate HasLeftDual.exact HasLeftDual.exact (leftDualTensorIso X Y).hom := by
      rw [TauCeti.doubleLeftDualFunctor_μ, TauCeti.leftAdjointMate_eq_leftMate]
    exact (congrArg Δ.deriv hμeq).trans h2

/-- Scalar and Grothendieck compatibility of `catDerivationDoubleRightDualTransport`. -/
theorem catDerivation_doubleRightDual_transport_scalar_and_grothendieck (Δ : CatDerivation C)
    (hε : Δ.deriv (ε (TauCeti.doubleLeftDualFunctor C)) = 0)
    (hμ : ∀ X Y : C, Δ.deriv (μ (TauCeti.doubleLeftDualFunctor C) X Y) = 0) :
    let Δ' := catDerivationDoubleRightDualTransport Δ hε hμ
    (∀ a : End (𝟙_ C),
      doubleRightDualScalarRingEquiv C (catDerivationToScalarRigDerivation Δ' a) =
        doubleRightDualRigDerivationTransport C (catDerivationToScalarRigDerivation Δ)
          (doubleRightDualScalarRingEquiv C a)) ∧
      (∀ x : Algebra.GrothendieckAddGroup (End (𝟙_ C)),
        grothendieckRingEquivOfRingEquiv (doubleRightDualScalarRingEquiv C)
          (rigDerivationToGrothendieck (catDerivationToScalarRigDerivation Δ') x) =
          doubleRightDualGrothendieckRigDerivationTransport C
            (rigDerivationToGrothendieck (catDerivationToScalarRigDerivation Δ))
            (grothendieckRingEquivOfRingEquiv (doubleRightDualScalarRingEquiv C) x)) := by
  let Δ' := catDerivationDoubleRightDualTransport Δ hε hμ
  have hscalar : ∀ a : End (𝟙_ C),
      doubleRightDualScalarRingEquiv C (catDerivationToScalarRigDerivation Δ' a) =
        doubleRightDualRigDerivationTransport C (catDerivationToScalarRigDerivation Δ)
          (doubleRightDualScalarRingEquiv C a) := by
    intro a; ext
    rw [doubleRightDualScalarRingEquiv_apply_asHom, catDerivationToScalarRigDerivation_apply_asHom,
      doubleRightDualRigDerivationTransport, rigDerivationEquivOfRingEquiv_apply,
      RingEquiv.symm_apply_apply, doubleRightDualScalarRingEquiv_apply_asHom,
      catDerivationToScalarRigDerivation_apply_asHom, catDerivationDoubleRightDualTransport_deriv]
    let E := TauCeti.doubleRightDualEquivalence C
    have hεE : Δ.deriv (ε E.inverse) = 0 := hε
    have hηL : Δ.deriv (η E.inverse) = 0 := by
      simpa [Functor.Monoidal.εIso_inv] using
        Δ.map_iso_inv_eq_zero (Functor.Monoidal.εIso E.inverse) hεE
    have hinv : E.counitIso.inv.app (𝟙_ C) ≫ E.counitIso.hom.app (𝟙_ C) = 𝟙 _ := by simp
    have hl : ε E.functor ≫ E.functor.map (ε E.inverse) = E.counitIso.inv.app (𝟙_ C) := by
      rw [← cancel_mono (E.counitIso.hom.app (𝟙_ C)), hinv, Category.assoc,
        Equivalence.functor_map_ε_inverse_comp_counitIso_hom_app E, Functor.Monoidal.ε_η]; rfl
    have hr : E.functor.map (η E.inverse) ≫ η E.functor = E.counitIso.hom.app (𝟙_ C) := by
      rw [← cancel_epi (E.counitIso.inv.app (𝟙_ C)), hinv, ← hl, Category.assoc,
        ← Category.assoc (E.functor.map _), ← Functor.map_comp, Functor.Monoidal.ε_η,
        _root_.CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.ε_η]; rfl
    have hderiv : Δ.deriv (ε E.inverse ≫ E.inverse.map a.asHom ≫ η E.inverse) =
        ε E.inverse ≫ Δ.deriv (E.inverse.map a.asHom) ≫ η E.inverse := by
      simp only [Δ.map_comp, hεE, hηL, SumCategory.zero_comp, SumCategory.comp_zero,
        add_zero, zero_add]
    have hEinv : ε E.inverse ≫ E.inverse.map a.asHom ≫ η E.inverse = a.asHom :=
      ε_comp_doubleLeftDual_map_comp_η a.asHom
    have hc' : E.counitIso.inv.app (𝟙_ C) ≫ E.functor.map (Δ.deriv (E.inverse.map a.asHom)) ≫
        E.counitIso.hom.app (𝟙_ C) = Δ.deriv a.asHom := by
      rw [← hl, ← hr]; simp only [Category.assoc, ← Functor.map_comp_assoc]
      rw [← hderiv, hEinv]; exact ε_comp_doubleRightDual_map_comp_η (Δ.deriv a.asHom)
    exact congrArg (TauCeti.doubleRightDualFunctor C).map hc'
  refine ⟨hscalar, fun x ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  dsimp only [doubleRightDualGrothendieckRigDerivationTransport]
  simp only [rigDerivation_map_sub, rigDerivationToGrothendieck_apply_of, map_sub,
    grothendieckRingEquivOfRingEquiv_of]
  rw [hscalar a, hscalar b]
  dsimp only [doubleRightDualRigDerivationTransport]
  simp only [rigDerivationEquivOfRingEquiv_apply, grothendieckRingEquivOfRingEquiv_symm_of,
    rigDerivationToGrothendieck_apply_of, grothendieckRingEquivOfRingEquiv_of,
    RingEquiv.symm_apply_apply]

end RigidCatDerivation

/-- Right rigid structure on `DualCategory C` via `DualCategory.inlFunctor C`. -/
@[instance_reducible]
noncomputable def dualRightRigidCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C]
    [MonoidalSumCategory C] : RightRigidCategory (DualCategory C) where
  rightDual X :=
    { rightDual := ⟨X.asᘁ⟩, exact := (DualCategory.inlFunctor C).mapExactPairing X.as (X.asᘁ) }

/-- Rigid structure on `DualCategory C` via `DualCategory.inlFunctor C`. -/
@[instance_reducible]
noncomputable def dualRigidCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C]
    [MonoidalSumCategory C] : RigidCategory (DualCategory C) where
  toRightRigidCategory := dualRightRigidCategory C
  leftDual Y :=
    { leftDual := ⟨ᘁY.as⟩, exact := (DualCategory.inlFunctor C).mapExactPairing (ᘁY.as) Y.as }

end CatDerivationEquivTransport
end RigDerivationTransport

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def evalZeroPolyNatToInt : Polynomial ℕ →+* ℤ :=
  (Nat.castRingHom ℤ).comp (Polynomial.evalRingHom 0)

/-- Non-zero witness for `rigDerivationToGrothendieck (RigDerivation.polynomialDerivative ℕ)`. -/
theorem polynomialDerivative_grothendieck_ne_zero :
    rigDerivationToGrothendieck (RigDerivation.polynomialDerivative ℕ) ≠ 0 := by
  intro h
  have hx := DFunLike.congr_fun h (Algebra.GrothendieckAddGroup.of (Polynomial.X : Polynomial ℕ))
  rw [rigDerivationToGrothendieck_apply_of, RigDerivation.polynomialDerivative_X,
    RigDerivation.zero_apply] at hx
  have h1z := congrArg (Algebra.GrothendieckAddGroup.liftRingHom evalZeroPolyNatToInt)
    (by simpa [Algebra.GrothendieckAddGroup.one_def] using hx :
      (1 : Algebra.GrothendieckAddGroup (Polynomial ℕ)) = 0)
  rw [map_one, map_zero] at h1z; exact one_ne_zero h1z

private lemma eulerDerivation_scalar_ne_zero {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, AddCommMonoid (X ⟶ Y)] [SumCategory C] [MonoidalSumCategory C]
    (h1ne0 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) :
    catDerivationToScalarRigDerivation (DualCategory.eulerDerivation C) ≠ 0 := fun hd0 ↦ by
  have _ : Nontrivial (𝟙_ C ⟶ 𝟙_ C) := ⟨⟨𝟙 _, 0, h1ne0⟩⟩
  have h0 := congrArg End.asHom (DFunLike.congr_fun hd0 (End.of (DualCategory.eps C)))
  rw [catDerivationToScalarRigDerivation_apply_asHom, DualCategory.eulerDerivation_eps,
    RigDerivation.zero_apply, endSemiring_zero_asHom] at h0
  exact h1ne0 (congrArg DualCategory.Hom.snd h0)

/-- Non-zero witness via `DualCategory.eulerDerivation` on `DualCategory (RigMat ℚ)`. -/
private theorem dualCategory_rigMat_derivation_witness :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C)
      (_ : ∀ X Y : C, AddCommMonoid (X ⟶ Y)) (_ : SumCategory C) (_ : MonoidalSumCategory C)
      (D : CatDerivation (DualCategory C)) (d : RigDerivation (End (𝟙_ (DualCategory C)))),
      D ≠ 0 ∧ d ≠ 0 ∧ rigDerivationToGrothendieck d ≠ 0 := by
  let D := DualCategory.eulerDerivation (RigMat ℚ); let d := catDerivationToScalarRigDerivation D
  have h1ne0 : (𝟙 (𝟙_ (RigMat ℚ)) : 𝟙_ (RigMat ℚ) ⟶ 𝟙_ (RigMat ℚ)) ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun f : (⟨1⟩ : RigMat ℚ) ⟶ ⟨1⟩ ↦ f 0 0) h
    simp only [RigMat.id_apply, ↓reduceIte, RigMat.zero_apply] at h00; exact one_ne_zero h00
  have _ : Nontrivial (𝟙_ (RigMat ℚ) ⟶ 𝟙_ (RigMat ℚ)) := ⟨⟨𝟙 _, 0, h1ne0⟩⟩
  have hg : rigDerivationToGrothendieck d ≠ 0 := fun hg0 ↦ by
    let epsEnd : End (𝟙_ (DualCategory (RigMat ℚ))) := End.of (DualCategory.eps (RigMat ℚ))
    have h0 := DFunLike.congr_fun hg0 (Algebra.GrothendieckAddGroup.of epsEnd)
    rw [rigDerivationToGrothendieck_apply_of, (by ext <;> rfl : d epsEnd = epsEnd),
      RigDerivation.zero_apply] at h0
    let proj : End (𝟙_ (DualCategory (RigMat ℚ))) →+ ℚ :=
      { toFun := fun f ↦ f.asHom.snd 0 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hp := congrArg (Algebra.GrothendieckAddGroup.lift proj) h0
    rw [Algebra.GrothendieckAddGroup.lift_apply_of, map_zero] at hp
    change (𝟙 (𝟙_ (RigMat ℚ)) : (⟨1⟩ : RigMat ℚ) ⟶ ⟨1⟩) 0 0 = 0 at hp
    simp only [RigMat.id_apply, ↓reduceIte] at hp; exact one_ne_zero hp
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D, d,
    DualCategory.eulerDerivation_ne_zero _, eulerDerivation_scalar_ne_zero h1ne0, hg⟩

/-- Non-preadditive witness using `FreeSumCategory (RigMat ℕ)` and
`rigDerivationDualSectionEquiv`. -/
private theorem dualCategory_freeSum_derivation_witness :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C)
      (_ : ∀ X Y : C, AddCommMonoid (X ⟶ Y)) (_ : SumCategory C) (_ : MonoidalSumCategory C)
      (D : CatDerivation (DualCategory C)),
      D ≠ 0 ∧ catDerivationToScalarRigDerivation D ≠ 0 ∧
      ∃ a : End (𝟙_ (DualCategory C)),
        ((rigDerivationDualSectionEquiv (DualCategory C)
          (catDerivationToScalarRigDerivation D)).1 a).asHom.snd ≠ 0 := by
  let C0 := FreeSumCategory (RigMat ℕ); let D := DualCategory.eulerDerivation C0
  have h1ne0 : (𝟙 (𝟙_ C0) : 𝟙_ C0 ⟶ 𝟙_ C0) ≠ 0 := fun h ↦
    Multiset.singleton_ne_zero _ (congrArg FreeSumCategory.Hom.bag h)
  have _ : Nontrivial (𝟙_ C0 ⟶ 𝟙_ C0) := ⟨⟨𝟙 _, 0, h1ne0⟩⟩
  refine ⟨C0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D,
    DualCategory.eulerDerivation_ne_zero C0, eulerDerivation_scalar_ne_zero h1ne0,
    End.of (DualCategory.eps C0), fun h ↦ ?_⟩
  have hsnd' := congrArg DualCategory.Hom.snd h
  simp only [rigDerivation_dualSection_equiv_apply_asHom, RigDerivation.snd_toDualRingHom,
    catDerivationToScalarRigDerivation_apply_asHom, DualCategory.zero_snd] at hsnd'
  exact h1ne0 hsnd'

/-- Non-trivial action of `doubleRightDualFunctor`, `rightDualHomEquiv`, `doubleRightDualEndEquiv`,
and `drinfeldIso` on `FGModuleCat ℚ`. -/
private theorem fgModule_doubleRightDual_action_witness :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : SymmetricCategory C) (_ : RigidCategory C) (X : C) (f g : X ⟶ X),
      f ≫ g ≠ g ≫ f ∧
      rightDualHomEquiv (f ≫ g) = rightDualHomEquiv g ≫ rightDualHomEquiv f ∧
      rightDualHomEquiv (f ≫ g) ≠ rightDualHomEquiv (g ≫ f) ∧
      (TauCeti.doubleRightDualFunctor C).map (f ≫ g) ≠
        (TauCeti.doubleRightDualFunctor C).map (g ≫ f) ∧
      doubleRightDualEndEquiv X (End.of f * End.of g) =
        doubleRightDualEndEquiv X (End.of f) * doubleRightDualEndEquiv X (End.of g) ∧
      f ≫ (TauCeti.drinfeldIso X).hom =
        (TauCeti.drinfeldIso X).hom ≫ (TauCeti.doubleRightDualFunctor C).map f := by
  let V : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
  let mkLin (k : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x i ↦ if i = k then x (1 - k) else 0
      map_add' := fun _ _ ↦ by ext i; by_cases h : i = k <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i; by_cases h : i = k <;> simp [h] }
  let f : V ⟶ V := FGModuleCat.ofHom (mkLin 0); let g : V ⟶ V := FGModuleCat.ofHom (mkLin 1)
  have hfg_ne : f ≫ g ≠ g ≫ f := fun h ↦ by
    have heval := congrArg (fun m : V ⟶ V ↦ m.hom.hom (fun i ↦ if i = 0 then 1 else 0) 0) h
    simp [f, g, mkLin] at heval
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, V, f, g,
    hfg_ne, rightDualHomEquiv_comp f g, fun h ↦ hfg_ne (rightDualHomEquiv.injective h),
    fun h ↦ hfg_ne ((doubleRightDualFunctorFullyFaithful
      (C := FGModuleCat.{0} ℚ)).map_injective h),
    (doubleRightDualEndEquiv V).map_mul _ _, TauCeti.drinfeldIso_hom_naturality f⟩

/-- Non-vacuous transport of a non-zero `CatDerivation` across `doubleRightDualEquivalence` on
`DualCategory (FGModuleCat.{0} ℚ)`. -/
private theorem dualFGModule_doubleRightDual_catDerivation_witness :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : RigidCategory C)
      (_ : ∀ X Y : C, AddCommMonoid (X ⟶ Y)) (_ : SumCategory C) (_ : MonoidalSumCategory C)
      (D : CatDerivation C), D ≠ 0 ∧
      ∃ (hε : D.deriv (ε (TauCeti.doubleLeftDualFunctor C)) = 0)
        (hμ : ∀ X Y : C, D.deriv (μ (TauCeti.doubleLeftDualFunctor C) X Y) = 0),
        catDerivationDoubleRightDualTransport D hε hμ ≠ 0 := by
  let C := DualCategory (FGModuleCat.{0} ℚ)
  let _ : RigidCategory C := dualRigidCategory (FGModuleCat.{0} ℚ)
  let D := DualCategory.eulerDerivation (FGModuleCat.{0} ℚ)
  have h1ne0 : (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) ≠
      0 := fun h ↦ by
    have h1 := congrArg (fun k : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) ↦
      k.hom.hom (1 : ℚ)) h
    simp only [FGModuleCat.hom_hom_id, LinearMap.id_coe, id_eq] at h1; exact one_ne_zero (α := ℚ) h1
  have _ : Nontrivial (𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) := ⟨⟨𝟙 _, 0, h1ne0⟩⟩
  have hCompSnd : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), f.snd = 0 → g.snd = 0 →
      (f ≫ g).snd = 0 := fun f g hf hg ↦ by
    rw [DualCategory.snd_comp, hf, hg, SumCategory.comp_zero, SumCategory.zero_comp, add_zero]
  have hε_snd : (ε (DualCategory.inlFunctor (FGModuleCat.{0} ℚ))).snd = 0 := rfl
  have hμ_snd (X Y : FGModuleCat.{0} ℚ) :
      (μ (DualCategory.inlFunctor (FGModuleCat.{0} ℚ)) X Y).snd = 0 := rfl
  have hη_snd : (η (DualCategory.inlFunctor (FGModuleCat.{0} ℚ))).snd = 0 := by
    have h := congrArg DualCategory.Hom.snd
      (Functor.Monoidal.ε_η (DualCategory.inlFunctor (FGModuleCat.{0} ℚ)))
    rw [DualCategory.inlFunctor_ε] at h; erw [Category.id_comp, DualCategory.snd_id] at h; exact h
  have hδ_snd (X Y : FGModuleCat.{0} ℚ) :
      (δ (DualCategory.inlFunctor (FGModuleCat.{0} ℚ)) X Y).snd = 0 := by
    have h := congrArg DualCategory.Hom.snd
      (Functor.Monoidal.μ_δ (DualCategory.inlFunctor (FGModuleCat.{0} ℚ)) X Y)
    rw [DualCategory.inlFunctor_μ] at h; erw [Category.id_comp, DualCategory.snd_id] at h; exact h
  have mkZero : ∀ {A B : FGModuleCat.{0} ℚ} (m : (⟨A⟩ : C) ⟶ ⟨B⟩), m.snd = 0 → D.deriv m = 0 :=
    fun m hs ↦ DualCategory.hom_ext
      ((DualCategory.fst_eulerDerivation _ _).trans DualCategory.zero_fst.symm)
      ((DualCategory.snd_eulerDerivation _ _).trans (hs.trans DualCategory.zero_snd.symm))
  have hInlCoev : ∀ {A B : FGModuleCat.{0} ℚ} [ExactPairing A B],
      D.deriv (@ExactPairing.coevaluation C _ _ ⟨A⟩ ⟨B⟩
        ((DualCategory.inlFunctor _).mapExactPairing A B)) = 0 := fun {A B} _ ↦ mkZero _ <|
    (congrArg DualCategory.Hom.snd
      ((DualCategory.inlFunctor (FGModuleCat.{0} ℚ)).mapExactPairing_coevaluation A B)).trans <|
      hCompSnd _ _ hε_snd (hCompSnd _ _ (DualCategory.snd_inlFunctor_map _) (hδ_snd A B))
  have hInlEval : ∀ {A B : FGModuleCat.{0} ℚ} [ExactPairing A B],
      D.deriv (@ExactPairing.evaluation C _ _ ⟨A⟩ ⟨B⟩
        ((DualCategory.inlFunctor _).mapExactPairing A B)) = 0 := fun {A B} _ ↦ mkZero _ <|
    (congrArg DualCategory.Hom.snd
      ((DualCategory.inlFunctor (FGModuleCat.{0} ℚ)).mapExactPairing_evaluation A B)).trans <|
      hCompSnd _ _ (hμ_snd B A) (hCompSnd _ _ (DualCategory.snd_inlFunctor_map _) hη_snd)
  have hcmp := deriv_doubleLeftDual_comparisons_eq_zero D
    (fun X ↦ hInlCoev (A := ᘁX.as) (B := X.as)) (fun X ↦ hInlEval (A := ᘁX.as) (B := X.as))
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, D, DualCategory.eulerDerivation_ne_zero _, hcmp.1, hcmp.2, fun h0 ↦ ?_⟩
  let epsEnd : End (𝟙_ C) := End.of (DualCategory.eps (FGModuleCat.{0} ℚ))
  have hsc := (catDerivation_doubleRightDual_transport_scalar_and_grothendieck D
    hcmp.1 hcmp.2).1 epsEnd
  have hzero : catDerivationToScalarRigDerivation
      (catDerivationDoubleRightDualTransport D hcmp.1 hcmp.2) epsEnd = 0 := End.ext (by
    rw [catDerivationToScalarRigDerivation_apply_asHom, h0, CatDerivation.zero_deriv,
      endSemiring_zero_asHom])
  rw [hzero, map_zero] at hsc
  have harg := congrArg (fun k ↦ (doubleRightDualScalarRingEquiv C).symm k) hsc
  dsimp only [doubleRightDualRigDerivationTransport] at harg
  rw [rigDerivationEquivOfRingEquiv_apply, RingEquiv.symm_apply_apply, map_zero,
    RingEquiv.symm_apply_apply] at harg
  have hsnd := congrArg (fun k : End (𝟙_ C) ↦ k.asHom.snd) harg
  simp only [catDerivationToScalarRigDerivation_apply_asHom, endSemiring_zero_asHom,
    DualCategory.zero_snd] at hsnd
  exact h1ne0 hsnd.symm

end NonVacuityWitnesses
end PaperLib.CategoryTheory.RigidDualClosedInterop
