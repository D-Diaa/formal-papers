module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.Bialgebra.ModuleCoalgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Primitive

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Right Adjoint Action of Hopf Algebras on Module Coalgebras

This module develops the right adjoint action `ad_y(x) = ∑ y_{(1)}, S(y_{(1)}) * x * y_{(2)}` of
a Hopf algebra `H` over a commutative semiring `R` on itself, the dedicated carrier wrapper
`PaperLib.HopfAlgebra.RightAdjoint R H`, its unconditional right `H`-module and counit
compatibility laws, its right `H`-module coalgebra structure when `H` is cocommutative, and
non-trivial positive and sharpness witnesses.

## Main definitions

- `PaperLib.HopfAlgebra.rightAdjointAux`, `PaperLib.HopfAlgebra.rightAdjointMap`: basis-free
  construction of the right adjoint action `ad_y(x) = ∑ y_{(1)}, S(y_{(1)}) * x * y_{(2)}` via
  `TensorProduct.lift` and `CoalgebraStruct.comul`.
- `PaperLib.HopfAlgebra.RightAdjoint`, `PaperLib.HopfAlgebra.RightAdjoint.equiv`,
  `PaperLib.HopfAlgebra.RightAdjoint.linearEquiv`,
  `PaperLib.HopfAlgebra.RightAdjoint.coalgEquiv`: dedicated carrier wrapper carrying the
  transferred `R`-coalgebra structure and right adjoint `H`-module action.
- `PaperLib.HopfAlgebra.RightAdjoint.instModuleOp`,
  `PaperLib.HopfAlgebra.RightAdjoint.instIsScalarTowerOp`: right `H`-module structure and scalar
  tower compatibility on `PaperLib.HopfAlgebra.RightAdjoint R H`.

## Main results

- `PaperLib.HopfAlgebra.rightAdjointMap_apply_sum`, `PaperLib.HopfAlgebra.rightAdjointMap_one`,
  `PaperLib.HopfAlgebra.rightAdjointMap_apply_one`, `PaperLib.HopfAlgebra.rightAdjointMap_mul`:
  Sweedler sum expansion and right-action laws for `PaperLib.HopfAlgebra.rightAdjointMap`.
- `PaperLib.HopfAlgebra.rightAdjointMap_groupLike`,
  `PaperLib.HopfAlgebra.rightAdjointMap_primitive`: specializations to group-like elements
  (conjugation) and primitive elements (commutator).
- `PaperLib.HopfAlgebra.counit_rightAdjointMap`,
  `PaperLib.HopfAlgebra.RightAdjoint.counit_op_smul`: unconditional counit compatibility.
- `PaperLib.HopfAlgebra.RightAdjoint.instIsActionComulCompatible`,
  `PaperLib.HopfAlgebra.RightAdjoint.instIsRightModuleCoalgebra`,
  `PaperLib.HopfAlgebra.comul_rightAdjointMap`: right `H`-module coalgebra structure and Sweedler
  coproduct expansion when `H` is cocommutative.
- `PaperLib.HopfAlgebra.RightAdjoint.isRightModuleCoalgebra_permFinThree`,
  `PaperLib.HopfAlgebra.RightAdjoint.not_isActionComulCompatible_sweedlerFour`: positive witness
  over `ℚ[S₃]` and sharpness witness over `_root_.HopfAlgebra.SweedlerFour ℚ`.

## References

* [S. Montgomery, *Hopf algebras and their actions on rings*][Montgomery1993] (1993),
  CBMS Regional Conf. Ser. in Math. 82, AMS, doi:10.1090/cbms/082.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Springer-Verlag, New York,
  doi:10.1007/978-1-4612-0783-2.
* J. W. Milnor, J. C. Moore, *On the structure of Hopf algebras*, Ann. of Math. (2) 81 (1965),
  211–264, doi:10.2307/1970615.
* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math. 72
  (1990), 167–195, doi:10.1007/bf02764619.
* S. Dăscălescu, C. Năstăsescu, Ș. Raianu, *Hopf Algebras: An Introduction*, Marcel Dekker, 2001.
-/

public section

open scoped TensorProduct Coalgebra

namespace PaperLib.HopfAlgebra

/-! ### 1. Right adjoint map `PaperLib.HopfAlgebra.rightAdjointMap` -/

section RightAdjointMap

section Semiring

variable (R H : Type*) [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]

/-- Auxiliary `R`-linear contraction `(H ⊗[R] H) →ₗ[R] (H →ₗ[R] H)` sending `y₁ ⊗ₜ y₂` to
`x ↦ antipode R y₁ * x * y₂`. -/
@[expose]
noncomputable def rightAdjointAux : (H ⊗[R] H) →ₗ[R] (H →ₗ[R] H) :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun y₁ y₂ ↦ LinearMap.mulRight R y₂ ∘ₗ LinearMap.mulLeft R (HopfAlgebraStruct.antipode R y₁))
    (fun y₁ y₁' y₂ ↦ by ext x; simp [add_mul])
    (fun r y₁ y₂ ↦ by ext x; simp)
    (fun y₁ y₂ y₂' ↦ by ext x; simp [mul_add])
    (fun r y₁ y₂ ↦ by ext x; simp)

/-- Right adjoint action map `H →ₗ[R] H →ₗ[R] H` sending `(y, x)` to
`∑ y_{(1)}, S(y_{(1)}) * x * y_{(2)}`. -/
@[expose]
noncomputable def rightAdjointMap : H →ₗ[R] H →ₗ[R] H :=
  rightAdjointAux R H ∘ₗ CoalgebraStruct.comul (R := R)

variable {R H}

/-- Definitional equation for `PaperLib.HopfAlgebra.rightAdjointAux`. -/
theorem rightAdjointAux_def :
    rightAdjointAux R H =
      _root_.TensorProduct.lift (LinearMap.mk₂ R
        (fun y₁ y₂ ↦
          LinearMap.mulRight R y₂ ∘ₗ LinearMap.mulLeft R (HopfAlgebraStruct.antipode R y₁))
        (fun y₁ y₁' y₂ ↦ by ext x; simp [add_mul])
        (fun r y₁ y₂ ↦ by ext x; simp)
        (fun y₁ y₂ y₂' ↦ by ext x; simp [mul_add])
        (fun r y₁ y₂ ↦ by ext x; simp)) := rfl

/-- Evaluation of `PaperLib.HopfAlgebra.rightAdjointAux` on a pure tensor `y₁ ⊗ₜ y₂`. -/
@[simp, grind =]
theorem rightAdjointAux_tmul (y₁ y₂ x : H) :
    rightAdjointAux R H (y₁ ⊗ₜ[R] y₂) x = HopfAlgebraStruct.antipode R y₁ * x * y₂ := rfl

/-- Definitional equation for `PaperLib.HopfAlgebra.rightAdjointMap`. -/
theorem rightAdjointMap_def :
    rightAdjointMap R H = rightAdjointAux R H ∘ₗ CoalgebraStruct.comul (R := R) := rfl

/-- Sweedler sum expansion of `PaperLib.HopfAlgebra.rightAdjointMap R H y x` along any coalgebra
representation `r` of `y`. -/
theorem rightAdjointMap_apply_sum {y : H} {ι : Type*} (r : _root_.Coalgebra.Repr R y ι) (x : H) :
    rightAdjointMap R H y x =
      ∑ i ∈ r.index, HopfAlgebraStruct.antipode R (r.left i) * x * r.right i := by
  rw [rightAdjointMap_def, LinearMap.comp_apply, ← r.eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact rightAdjointAux_tmul (r.left i) (r.right i) x

/-- Right adjoint action by `1 : H` is the identity. -/
@[simp, grind =]
theorem rightAdjointMap_one (x : H) : rightAdjointMap R H 1 x = x := by
  rw [rightAdjointMap_def, LinearMap.comp_apply, _root_.Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, rightAdjointAux_tmul, _root_.HopfAlgebra.antipode_one,
    one_mul, mul_one]

/-- Right adjoint action on `1 : H` scales `1` by the counit `CoalgebraStruct.counit y`. -/
theorem rightAdjointMap_apply_one (y : H) :
    rightAdjointMap R H y 1 = CoalgebraStruct.counit (R := R) y • (1 : H) := by
  rw [rightAdjointMap_apply_sum (ℛ R y) 1]
  simp only [mul_one, _root_.HopfAlgebra.sum_antipode_mul_eq_smul]

private lemma rightAdjointAux_mul (w₁ w₂ : H ⊗[R] H) (x : H) :
    rightAdjointAux R H (w₁ * w₂) x = rightAdjointAux R H w₂ (rightAdjointAux R H w₁ x) := by
  induction w₁ using _root_.TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [add_mul, map_add, LinearMap.add_apply] at hu hv ⊢
    rw [hu, hv]
  | tmul g₁ g₂ =>
    induction w₂ using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [mul_add, map_add, LinearMap.add_apply] at hu hv ⊢
      rw [hu, hv]
    | tmul h₁ h₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, rightAdjointAux_tmul,
        _root_.HopfAlgebra.antipode_mul_antidistrib, mul_assoc]

/-- Right-action multiplicativity: `ad_{g * h}(x) = ad_h(ad_g(x))`. -/
theorem rightAdjointMap_mul (g h x : H) :
    rightAdjointMap R H (g * h) x = rightAdjointMap R H h (rightAdjointMap R H g x) := by
  rw [rightAdjointMap_def, LinearMap.comp_apply, _root_.Bialgebra.comul_mul, rightAdjointAux_mul]
  rfl

/-- Right adjoint action by a group-like element `g` is conjugation `antipode R g * x * g`. -/
theorem rightAdjointMap_groupLike {g : H} (hg : IsGroupLikeElem R g) (x : H) :
    rightAdjointMap R H g x = HopfAlgebraStruct.antipode R g * x * g := by
  rw [rightAdjointMap_def, LinearMap.comp_apply, hg.comul_eq_tmul_self, rightAdjointAux_tmul]

/-- Counit compatibility of `PaperLib.HopfAlgebra.rightAdjointMap` holds unconditionally for every
Hopf algebra `H`. -/
theorem counit_rightAdjointMap (g x : H) :
    CoalgebraStruct.counit (R := R) (rightAdjointMap R H g x) =
      CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) g := by
  rw [rightAdjointMap_apply_sum (ℛ R g) x, map_sum]
  have hc := congrArg (CoalgebraStruct.counit (R := R))
    (_root_.HopfAlgebra.sum_antipode_mul_eq_smul (ℛ R g))
  simp only [map_sum, _root_.Bialgebra.counit_mul, _root_.HopfAlgebra.counit_antipode, map_smul,
    _root_.Bialgebra.counit_one, smul_eq_mul, mul_one] at hc
  calc ∑ i ∈ (ℛ R g).index,
        CoalgebraStruct.counit (R := R)
          (HopfAlgebraStruct.antipode R ((ℛ R g).left i) * x * (ℛ R g).right i)
    _ = ∑ i ∈ (ℛ R g).index, CoalgebraStruct.counit (R := R) x *
          (CoalgebraStruct.counit (R := R) ((ℛ R g).left i) *
            CoalgebraStruct.counit (R := R) ((ℛ R g).right i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [_root_.Bialgebra.counit_mul, _root_.HopfAlgebra.counit_antipode]
      ring
    _ = CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) g := by
      rw [← Finset.mul_sum, hc]

end Semiring

section Ring

variable {R H : Type*} [CommSemiring R] [Ring H] [_root_.HopfAlgebra R H]

/-- Right adjoint action by a primitive element `y` is the commutator `x * y - y * x`. -/
theorem rightAdjointMap_primitive {y : H} (hy : _root_.Bialgebra.IsPrimitiveElem R y) (x : H) :
    rightAdjointMap R H y x = x * y - y * x := by
  rw [rightAdjointMap_def, LinearMap.comp_apply, hy.comul_eq_tmul_add_tmul, map_add,
    LinearMap.add_apply, rightAdjointAux_tmul, rightAdjointAux_tmul,
    _root_.HopfAlgebra.antipode_one, hy.antipode_eq_neg, one_mul, mul_one, neg_mul,
    ← sub_eq_add_neg]

end Ring

end RightAdjointMap

/-! ### 2. Dedicated carrier wrapper `PaperLib.HopfAlgebra.RightAdjoint` -/

/-- Dedicated carrier wrapping an `R`-Hopf algebra `H` with its right adjoint `H`-module action
`MulOpposite.op g • x = ofVal (rightAdjointMap R H g x.val)`. -/
@[ext]
structure RightAdjoint (R H : Type*) where ofVal ::
  /-- Underlying element in `H`. -/
  val : H

namespace RightAdjoint

section Basic

variable (R H : Type*)

/-- Canonical equivalence `RightAdjoint R H ≃ H`. -/
@[expose]
def equiv : RightAdjoint R H ≃ H where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `RightAdjoint.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : RightAdjoint R H) : equiv R H x = x.val := rfl

/-- Inverse evaluation of `RightAdjoint.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (h : H) : (equiv R H).symm h = ofVal h := rfl

/-- `RightAdjoint R H` inherits nontriviality from `H`. -/
instance instNontrivial [Nontrivial H] : Nontrivial (RightAdjoint R H) :=
  (equiv R H).symm.injective.nontrivial

end Basic

section AddCommMonoid

variable {R H : Type*} [AddCommMonoid H]

/-- Additive commutative monoid structure on `RightAdjoint R H` inherited from `H`. -/
instance instAddCommMonoid : AddCommMonoid (RightAdjoint R H) where
  zero := ofVal 0
  add x y := ofVal (x.val + y.val)
  nsmul n x := ofVal (n • x.val)
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_smul ℕ _
  nsmul_succ n a := by ext; exact succ_nsmul _ n
  add_comm a b := by ext; exact add_comm _ _

/-- `val` of `0` in `RightAdjoint`. -/
@[simp, grind =] theorem val_zero : (0 : RightAdjoint R H).val = 0 := rfl

/-- `val` of `x + y` in `RightAdjoint`. -/
@[simp, grind =] theorem val_add (x y : RightAdjoint R H) :
    (x + y).val = x.val + y.val := rfl

/-- `val` of `n • x` in `RightAdjoint`. -/
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : RightAdjoint R H) :
    (n • x).val = n • x.val := rfl

end AddCommMonoid

section ModuleAndCoalgebra

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]

/-- `R`-module structure on `RightAdjoint R H` inherited from `H`. -/
instance instModule : Module R (RightAdjoint R H) where
  smul r x := ofVal (r • x.val)
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

/-- `val` of `r • x` in `RightAdjoint`. -/
@[simp, grind =] theorem val_smul (r : R) (x : RightAdjoint R H) : (r • x).val = r • x.val := rfl

variable (R H) in
/-- `R`-linear equivalence `RightAdjoint R H ≃ₗ[R] H`. -/
@[expose]
def linearEquiv : RightAdjoint R H ≃ₗ[R] H where
  toFun := val
  invFun := ofVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `RightAdjoint.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (x : RightAdjoint R H) :
    linearEquiv R H x = x.val := rfl

/-- Inverse evaluation of `RightAdjoint.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply (h : H) :
    (linearEquiv R H).symm h = ofVal h := rfl

section CoalgebraInst

variable [_root_.Coalgebra R H]

/-- Coalgebra structure on `RightAdjoint R H` transferred from `H`. -/
noncomputable instance instCoalgebra : _root_.Coalgebra R (RightAdjoint R H) :=
  (linearEquiv R H).coalgebra R

variable (R H) in
/-- `R`-coalgebra equivalence `RightAdjoint R H ≃ₗc[R] H`. -/
@[expose]
noncomputable def coalgEquiv : RightAdjoint R H ≃ₗc[R] H where
  toLinearEquiv := linearEquiv R H
  counit_comp := by ext; rfl
  map_comp_comul := by
    ext x
    change _root_.TensorProduct.map (linearEquiv R H).toLinearMap
        (linearEquiv R H).toLinearMap
        (_root_.TensorProduct.map (linearEquiv R H).symm.toLinearMap
          (linearEquiv R H).symm.toLinearMap (CoalgebraStruct.comul x.val)) =
      CoalgebraStruct.comul x.val
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
    simp

/-- Forward evaluation of `RightAdjoint.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_apply (x : RightAdjoint R H) :
    coalgEquiv R H x = x.val := rfl

/-- Inverse evaluation of `RightAdjoint.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_symm_apply (h : H) :
    (coalgEquiv R H).symm h = ofVal h := rfl

/-- Comultiplication on `RightAdjoint R H` matches `H`. -/
@[simp, grind =] theorem comul_ofVal (h : H) :
    CoalgebraStruct.comul (R := R) (ofVal h : RightAdjoint R H) =
      _root_.TensorProduct.map (linearEquiv R H).symm.toLinearMap
        (linearEquiv R H).symm.toLinearMap (CoalgebraStruct.comul (R := R) h) := rfl

/-- Counit on `RightAdjoint R H` matches `H`. -/
@[simp, grind =] theorem counit_ofVal (h : H) :
    CoalgebraStruct.counit (R := R) (ofVal h : RightAdjoint R H) =
      CoalgebraStruct.counit (R := R) h := rfl

end CoalgebraInst

end ModuleAndCoalgebra

section RightAction

variable {R H : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]

/-- Right `H`-module structure on `RightAdjoint R H` via the right adjoint action
`MulOpposite.op g • x = ofVal (rightAdjointMap R H g x.val)`. -/
noncomputable instance instModuleOp : Module Hᵐᵒᵖ (RightAdjoint R H) where
  smul c x := ofVal (rightAdjointMap R H c.unop x.val)
  one_smul x := by ext; exact rightAdjointMap_one x.val
  mul_smul a b x := by
    ext
    change rightAdjointMap R H (b.unop * a.unop) x.val =
      rightAdjointMap R H a.unop (rightAdjointMap R H b.unop x.val)
    exact rightAdjointMap_mul b.unop a.unop x.val
  smul_zero a := by ext; exact map_zero (rightAdjointMap R H a.unop)
  smul_add a x y := by ext; exact map_add (rightAdjointMap R H a.unop) x.val y.val
  add_smul a b x := by
    ext
    change rightAdjointMap R H (a.unop + b.unop) x.val =
      rightAdjointMap R H a.unop x.val + rightAdjointMap R H b.unop x.val
    rw [map_add, LinearMap.add_apply]
  zero_smul x := by
    ext
    change rightAdjointMap R H 0 x.val = 0
    simp

/-- Evaluation of the right adjoint `H`-action on `RightAdjoint R H`. -/
@[simp, grind =]
theorem op_smul_apply (g : H) (x : RightAdjoint R H) :
    MulOpposite.op g • x = ofVal (rightAdjointMap R H g x.val) := rfl

/-- Compatibility of the `R`-module and right adjoint `H`-module actions on `RightAdjoint R H`. -/
instance instIsScalarTowerOp : IsScalarTower R Hᵐᵒᵖ (RightAdjoint R H) :=
  ⟨fun r c x ↦ by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective c
    rw [← MulOpposite.op_smul, op_smul_apply, op_smul_apply]
    ext
    change rightAdjointMap R H (r • g) x.val = r • rightAdjointMap R H g x.val
    rw [map_smul, LinearMap.smul_apply]⟩

/-- Counit compatibility of `RightAdjoint R H` holds unconditionally (without cocommutativity of
`H`). -/
theorem counit_op_smul (x : RightAdjoint R H) (g : H) :
    CoalgebraStruct.counit (R := R) (MulOpposite.op g • x) =
      CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) g := by
  rw [op_smul_apply, counit_ofVal]
  exact counit_rightAdjointMap g x.val

variable (R H) in
private noncomputable def adQuadAux :
    ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) →ₗ[R] (H ⊗[R] H) →ₗ[R] (H ⊗[R] H) :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun w₁ w₂ ↦ LinearMap.mulRight R w₂ ∘ₗ
      LinearMap.mulLeft R (_root_.TensorProduct.map
        (HopfAlgebraStruct.antipode R) (HopfAlgebraStruct.antipode R) w₁))
    (fun _ _ _ ↦ by ext z; simp [add_mul])
    (fun _ _ _ ↦ by ext z; simp)
    (fun _ _ _ ↦ by ext z; simp [mul_add])
    (fun _ _ _ ↦ by ext z; simp)

@[simp]
private lemma adQuadAux_tmul (w₁ w₂ z : H ⊗[R] H) :
    adQuadAux R H (w₁ ⊗ₜ[R] w₂) z =
      _root_.TensorProduct.map
        (HopfAlgebraStruct.antipode R) (HopfAlgebraStruct.antipode R) w₁ * z * w₂ := rfl

private lemma comul_rightAdjointAux [_root_.Coalgebra.IsCocomm R H] (w : H ⊗[R] H) (x : H) :
    CoalgebraStruct.comul (R := R) (rightAdjointAux R H w x) =
      adQuadAux R H
        (_root_.TensorProduct.map
          (CoalgebraStruct.comul (R := R)) (CoalgebraStruct.comul (R := R)) w)
        (CoalgebraStruct.comul (R := R) x) := by
  induction w using _root_.TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply] at hu hv ⊢
    rw [hu, hv]
  | tmul a b =>
    simp only [rightAdjointAux_tmul, _root_.Bialgebra.comul_mul, _root_.TensorProduct.map_tmul,
      adQuadAux_tmul]
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := R) a,
      _root_.Coalgebra.comm_comul]

private lemma adQuadAux_tensorTensorTensorComm_tmul (w₁ w₂ : H ⊗[R] H) (x₁ x₂ : H) :
    adQuadAux R H
        (_root_.TensorProduct.tensorTensorTensorComm R H H H H (w₁ ⊗ₜ[R] w₂))
        (x₁ ⊗ₜ[R] x₂) =
      rightAdjointAux R H w₁ x₁ ⊗ₜ[R] rightAdjointAux R H w₂ x₂ := by
  induction w₁ using _root_.TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply] at hu hv ⊢
    rw [hu, hv]
  | tmul a b =>
    induction w₂ using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply] at hu hv ⊢
      rw [hu, hv]
    | tmul c d =>
      simp only [_root_.TensorProduct.tensorTensorTensorComm_tmul, adQuadAux_tmul,
        _root_.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, rightAdjointAux_tmul]

/-- Over any cocommutative Hopf algebra `H`, `PaperLib.HopfAlgebra.RightAdjoint R H` satisfies
`PaperLib.Bialgebra.IsActionComulCompatible`. -/
noncomputable instance instIsActionComulCompatible [_root_.Coalgebra.IsCocomm R H] :
    PaperLib.Bialgebra.IsActionComulCompatible R H (RightAdjoint R H) where
  comul_op_smul x h := by
    let e : RightAdjoint R H ≃ₗ[R] H := linearEquiv R H
    apply (_root_.TensorProduct.congr e e).injective
    have hL : (_root_.TensorProduct.congr e e)
        (CoalgebraStruct.comul (R := R) (MulOpposite.op h • x)) =
        adQuadAux R H
          (_root_.TensorProduct.map
            (CoalgebraStruct.comul (R := R)) (CoalgebraStruct.comul (R := R))
            (CoalgebraStruct.comul (R := R) h))
          (CoalgebraStruct.comul (R := R) x.val) := by
      rw [op_smul_apply, comul_ofVal]
      change _root_.TensorProduct.map e.toLinearMap e.toLinearMap
          (_root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
            (CoalgebraStruct.comul (R := R) (rightAdjointMap R H h x.val))) = _
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
      simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        _root_.TensorProduct.map_id, LinearMap.id_apply]
      rw [rightAdjointMap_def, LinearMap.comp_apply, comul_rightAdjointAux]
    have h4 :
        (_root_.TensorProduct.tensorTensorTensorComm R H H H H)
            (_root_.TensorProduct.map
              (CoalgebraStruct.comul (R := R)) (CoalgebraStruct.comul (R := R))
              (CoalgebraStruct.comul (R := R) h)) =
          _root_.TensorProduct.map
            (CoalgebraStruct.comul (R := R)) (CoalgebraStruct.comul (R := R))
            (CoalgebraStruct.comul (R := R) h) := by
      have hlin : (_root_.TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
          _root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
            (CoalgebraStruct.comul (R := R) (A := H)) ∘ₗ
            CoalgebraStruct.comul (R := R) (A := H) =
          _root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
            (CoalgebraStruct.comul (R := R) (A := H)) ∘ₗ
            CoalgebraStruct.comul (R := R) (A := H) := by
        simp [coassoc_simps]
      exact LinearMap.congr_fun hlin h
    have hR : (_root_.TensorProduct.congr e e)
        (PaperLib.Bialgebra.pairRightAction R H (RightAdjoint R H) (RightAdjoint R H)
          (CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)) =
        adQuadAux R H
          ((_root_.TensorProduct.tensorTensorTensorComm R H H H H)
            (_root_.TensorProduct.map
              (CoalgebraStruct.comul (R := R)) (CoalgebraStruct.comul (R := R))
              (CoalgebraStruct.comul (R := R) h)))
          (CoalgebraStruct.comul (R := R) x.val) := by
      have hx : CoalgebraStruct.comul (R := R) x =
          _root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
            (CoalgebraStruct.comul (R := R) x.val) := rfl
      rw [hx]
      induction CoalgebraStruct.comul (R := R) x.val using _root_.TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [map_add, _root_.TensorProduct.add_tmul] at hu hv ⊢
        rw [hu, hv]
      | tmul x₁ x₂ =>
        induction CoalgebraStruct.comul (R := R) h using _root_.TensorProduct.inductionOn with
        | add a b ha hb =>
          simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply] at ha hb ⊢
          rw [ha, hb]
        | tmul h₁ h₂ =>
          simp only [_root_.TensorProduct.map_tmul, PaperLib.Bialgebra.pairRightAction_tmul,
            _root_.TensorProduct.congr_tmul, LinearEquiv.coe_coe, op_smul_apply,
            adQuadAux_tensorTensorTensorComm_tmul]
          rfl
    rw [hL, hR, h4]

/-- Over any cocommutative Hopf algebra `H`, `PaperLib.HopfAlgebra.RightAdjoint R H` is a right
`H`-module coalgebra. -/
noncomputable instance instIsRightModuleCoalgebra [_root_.Coalgebra.IsCocomm R H] :
    PaperLib.Bialgebra.IsRightModuleCoalgebra R H (RightAdjoint R H) where
  counit_op_smul := counit_op_smul

end RightAction

end RightAdjoint

section ComulRightAdjoint

variable {R H : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H]
  [_root_.Coalgebra.IsCocomm R H]

/-- Sweedler sum expansion for the comultiplication of
`PaperLib.HopfAlgebra.rightAdjointMap R H h x` over a cocommutative Hopf algebra `H`. -/
theorem comul_rightAdjointMap {x h : H} {ι κ : Type*} (rx : _root_.Coalgebra.Repr R x ι)
    (rh : _root_.Coalgebra.Repr R h κ) :
    CoalgebraStruct.comul (R := R) (rightAdjointMap R H h x) =
      ∑ i ∈ rx.index, ∑ j ∈ rh.index,
        rightAdjointMap R H (rh.left j) (rx.left i) ⊗ₜ[R]
          rightAdjointMap R H (rh.right j) (rx.right i) := by
  let e : RightAdjoint R H ≃ₗ[R] H := RightAdjoint.linearEquiv R H
  have h1 := congrArg (_root_.TensorProduct.congr e e)
    (PaperLib.Bialgebra.IsActionComulCompatible.comul_op_smul_sum (R := R) (H := H)
      (X := RightAdjoint R H) (x := RightAdjoint.ofVal x) (h := h)
      ⟨rx.index, fun i ↦ RightAdjoint.ofVal (rx.left i),
        fun i ↦ RightAdjoint.ofVal (rx.right i),
        by rw [RightAdjoint.comul_ofVal, ← rx.eq, map_sum]; rfl⟩
      rh)
  have hL : (_root_.TensorProduct.congr e e)
      (CoalgebraStruct.comul (R := R)
        (MulOpposite.op h • (RightAdjoint.ofVal x : RightAdjoint R H))) =
      CoalgebraStruct.comul (R := R) (rightAdjointMap R H h x) := by
    rw [RightAdjoint.op_smul_apply, RightAdjoint.comul_ofVal]
    change _root_.TensorProduct.map e.toLinearMap e.toLinearMap
        (_root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
          (CoalgebraStruct.comul (R := R) (rightAdjointMap R H h x))) = _
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
    simp
  rw [hL, map_sum] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_sum]
  rfl

end ComulRightAdjoint

/-! ### 3. Non-trivial positive and sharpness witnesses -/

section Witnesses

/-- Positive non-abelian group-algebra witness: `PaperLib.HopfAlgebra.RightAdjoint ℚ ℚ[S₃]` is a
nontrivial right `ℚ[S₃]`-module coalgebra (`S₃ = Equiv.Perm (Fin 3)`) whose right adjoint action
is non-trivial. -/
theorem RightAdjoint.isRightModuleCoalgebra_permFinThree :
    Nontrivial (RightAdjoint ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) ∧
      PaperLib.Bialgebra.IsRightModuleCoalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
        (RightAdjoint ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) ∧
      MulOpposite.op (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) •
          (RightAdjoint.ofVal (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ)) :
            RightAdjoint ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) ≠
        CoalgebraStruct.counit (R := ℚ)
            (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ)) •
          (RightAdjoint.ofVal (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ)) :
            RightAdjoint ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) := by
  let G := Equiv.Perm (Fin 3)
  let H := MonoidAlgebra ℚ G
  have hcoc : _root_.Coalgebra.IsCocomm ℚ H := by
    constructor
    refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
    simp
  let σ : G := Equiv.swap 0 1
  let τ : G := Equiv.swap 1 2
  have hne :
      MulOpposite.op (MonoidAlgebra.single σ (1 : ℚ)) •
          (RightAdjoint.ofVal (MonoidAlgebra.single τ (1 : ℚ)) : RightAdjoint ℚ H) ≠
        CoalgebraStruct.counit (R := ℚ) (MonoidAlgebra.single σ (1 : ℚ)) •
          (RightAdjoint.ofVal (MonoidAlgebra.single τ (1 : ℚ)) : RightAdjoint ℚ H) := by
    intro heq
    have hval := congrArg RightAdjoint.val heq
    rw [RightAdjoint.op_smul_apply, RightAdjoint.val_smul,
      rightAdjointMap_groupLike (MonoidAlgebra.isGroupLikeElem_single_one σ),
      MonoidAlgebra.antipode_single, _root_.HopfAlgebra.antipode_one,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one, one_smul] at hval
    simp only [mul_one] at hval
    have hperm : σ⁻¹ * τ * σ = τ := MonoidAlgebra.single_left_injective (R := ℚ) one_ne_zero hval
    have hbad : σ⁻¹ * τ * σ ≠ τ := by decide
    exact hbad hperm
  exact ⟨inferInstance, RightAdjoint.instIsRightModuleCoalgebra, hne⟩

private noncomputable def evalTensorPair {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (a b : A →ₗ[R] R) : (A ⊗[R] A) →ₗ[R] R :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R (fun u v ↦ a u * b v)
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm])

@[simp]
private lemma evalTensorPair_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (a b : A →ₗ[R] R) (u v : A) :
    evalTensorPair a b (u ⊗ₜ[R] v) = a u * b v := rfl

/-- Sharpness witness: cocommutativity of `H` is sharp for
`PaperLib.HopfAlgebra.RightAdjoint.instIsActionComulCompatible`. Over the non-cocommutative
Sweedler Hopf algebra `_root_.HopfAlgebra.SweedlerFour ℚ`,
`PaperLib.HopfAlgebra.RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)` fails
`PaperLib.Bialgebra.IsActionComulCompatible` (and hence fails
`PaperLib.Bialgebra.IsRightModuleCoalgebra`). -/
theorem RightAdjoint.not_isActionComulCompatible_sweedlerFour :
    ¬ PaperLib.Bialgebra.IsActionComulCompatible ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
        (RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)) := by
  intro hcompat
  let e : RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ) ≃ₗ[ℚ]
      _root_.HopfAlgebra.SweedlerFour ℚ :=
    RightAdjoint.linearEquiv ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
  let e2 : RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ) ⊗[ℚ]
        RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ) ≃ₗ[ℚ]
      _root_.HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] _root_.HopfAlgebra.SweedlerFour ℚ :=
    _root_.TensorProduct.congr e e
  let xg : RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ) :=
    RightAdjoint.ofVal (_root_.HopfAlgebra.SweedlerFour.g : _root_.HopfAlgebra.SweedlerFour ℚ)
  have heq := congrArg e2 (PaperLib.Bialgebra.IsActionComulCompatible.comul_op_smul (R := ℚ)
    (H := _root_.HopfAlgebra.SweedlerFour ℚ)
    (X := RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ))
    xg (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ))
  let φ : (_root_.HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] _root_.HopfAlgebra.SweedlerFour ℚ) →ₗ[ℚ] ℚ :=
    evalTensorPair _root_.HopfAlgebra.SweedlerFour.cxHom _root_.HopfAlgebra.SweedlerFour.c1Hom
  have hφ := congrArg φ heq
  have had_xg : rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
      _root_.HopfAlgebra.SweedlerFour.x _root_.HopfAlgebra.SweedlerFour.g =
      (2 : ℚ) • (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ) := by
    rw [rightAdjointMap_def, LinearMap.comp_apply, _root_.HopfAlgebra.SweedlerFour.comul_x,
      map_add, LinearMap.add_apply, rightAdjointAux_tmul, rightAdjointAux_tmul,
      _root_.HopfAlgebra.SweedlerFour.antipode_g, _root_.HopfAlgebra.SweedlerFour.antipode_x,
      _root_.HopfAlgebra.SweedlerFour.g_mul_g, one_mul, mul_one, neg_mul,
      _root_.HopfAlgebra.SweedlerFour.gx_mul_g, neg_neg, two_smul]
  have had_gg : rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
      _root_.HopfAlgebra.SweedlerFour.g _root_.HopfAlgebra.SweedlerFour.g =
      (_root_.HopfAlgebra.SweedlerFour.g : _root_.HopfAlgebra.SweedlerFour ℚ) := by
    rw [rightAdjointMap_groupLike _root_.HopfAlgebra.SweedlerFour.isGroupLikeElem_g,
      _root_.HopfAlgebra.SweedlerFour.antipode_g, _root_.HopfAlgebra.SweedlerFour.g_mul_g, one_mul]
  have hL : e2 (CoalgebraStruct.comul (R := ℚ)
        (MulOpposite.op
          (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ) • xg)) =
      (2 : ℚ) • ((_root_.HopfAlgebra.SweedlerFour.g : _root_.HopfAlgebra.SweedlerFour ℚ) ⊗ₜ[ℚ]
          (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ) +
        (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ) ⊗ₜ[ℚ]
          (1 : _root_.HopfAlgebra.SweedlerFour ℚ)) := by
    rw [RightAdjoint.op_smul_apply, RightAdjoint.comul_ofVal]
    change _root_.TensorProduct.map e.toLinearMap e.toLinearMap
        (_root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
          (CoalgebraStruct.comul (R := ℚ)
            (rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
              _root_.HopfAlgebra.SweedlerFour.x _root_.HopfAlgebra.SweedlerFour.g))) = _
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
    simp only [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      _root_.TensorProduct.map_id, LinearMap.id_apply, had_xg, map_smul,
      _root_.HopfAlgebra.SweedlerFour.comul_x]
  have hR : e2 (PaperLib.Bialgebra.pairRightAction ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
          (RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ))
          (RightAdjoint ℚ (_root_.HopfAlgebra.SweedlerFour ℚ))
        (CoalgebraStruct.comul (R := ℚ) xg ⊗ₜ[ℚ]
          CoalgebraStruct.comul (R := ℚ)
            (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ))) =
      (_root_.HopfAlgebra.SweedlerFour.g : _root_.HopfAlgebra.SweedlerFour ℚ) ⊗ₜ[ℚ]
          ((2 : ℚ) • (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ)) +
        ((2 : ℚ) • (_root_.HopfAlgebra.SweedlerFour.x : _root_.HopfAlgebra.SweedlerFour ℚ)) ⊗ₜ[ℚ]
          (_root_.HopfAlgebra.SweedlerFour.g : _root_.HopfAlgebra.SweedlerFour ℚ) := by
    have hxg_comul : CoalgebraStruct.comul (R := ℚ) xg = xg ⊗ₜ[ℚ] xg := by
      rw [RightAdjoint.comul_ofVal, _root_.HopfAlgebra.SweedlerFour.comul_g]
      rfl
    rw [hxg_comul, _root_.HopfAlgebra.SweedlerFour.comul_x, _root_.TensorProduct.tmul_add, map_add,
      PaperLib.Bialgebra.pairRightAction_tmul, PaperLib.Bialgebra.pairRightAction_tmul, map_add]
    change rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
            _root_.HopfAlgebra.SweedlerFour.g _root_.HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ]
          rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
            _root_.HopfAlgebra.SweedlerFour.x _root_.HopfAlgebra.SweedlerFour.g +
        rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
            _root_.HopfAlgebra.SweedlerFour.x _root_.HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ]
          rightAdjointMap ℚ (_root_.HopfAlgebra.SweedlerFour ℚ)
            1 _root_.HopfAlgebra.SweedlerFour.g = _
    rw [had_gg, had_xg, rightAdjointMap_one]
  rw [hL, hR] at hφ
  simp only [φ, map_smul, map_add, evalTensorPair_tmul,
    _root_.HopfAlgebra.SweedlerFour.cxHom_apply, _root_.HopfAlgebra.SweedlerFour.c1Hom_apply,
    _root_.HopfAlgebra.SweedlerFour.g_cx, _root_.HopfAlgebra.SweedlerFour.x_c1,
    _root_.HopfAlgebra.SweedlerFour.x_cx, _root_.HopfAlgebra.SweedlerFour.one_c1,
    _root_.HopfAlgebra.SweedlerFour.g_c1, _root_.TensorProduct.tmul_smul,
    _root_.TensorProduct.smul_tmul] at hφ
  norm_num at hφ

end Witnesses

end PaperLib.HopfAlgebra
