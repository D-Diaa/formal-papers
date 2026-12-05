module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
public import TauCeti.Algebra.HopfAlgebra.Frobenius

import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Right Hopf Modules, the Fundamental Theorem, and the Larson–Sweedler Theorem

Right Hopf modules over bialgebras and Hopf algebras, the Fundamental Theorem of Hopf modules over
a commutative semiring, and the unconditional Larson–Sweedler theorem on one-dimensionality of
integrals and cointegrals, Frobenius functionals, and antipode bijectivity over a field.

## Main declarations

- `Bialgebra.diagRightAction`, `Bialgebra.IsRightHopfModule`, `Bialgebra.RightHopfModuleHom`,
  `Bialgebra.RightHopfModuleEquiv`, `Bialgebra.cofreeRightModule`,
  `Bialgebra.cofreeIsRightHopfModule`, `Bialgebra.instIsRightHopfModuleSelf`.
- `HopfAlgebra.coinvariantProj`, `HopfAlgebra.coinvariantProjToFixed`,
  `HopfAlgebra.fundamentalHopfModuleEquiv`, `HopfAlgebra.cofreeFixedEquiv`.
- `HopfAlgebra.DualRightHopfModule`, `HopfAlgebra.dualCoinvariantsEquivRightCointegrals`,
  `HopfAlgebra.finrank_rightCointegrals`, `HopfAlgebra.exists_ne_zero_isRightInvariantIntegral`,
  `HopfAlgebra.exists_isFrobeniusFunctional`, `HopfAlgebra.finrank_leftIntegral`,
  `HopfAlgebra.finrank_rightIntegral`, `HopfAlgebra.bijective_antipode_of_finiteDimensional`,
  `HopfAlgebra.finrank_leftCointegrals`, `HopfAlgebra.exists_ne_zero_isLeftInvariantIntegral`.
-/

@[expose] public section
open scoped TensorProduct Coalgebra
open WithConv

namespace Bialgebra
section DiagRightAction
variable (R B M : Type*) [CommSemiring R] [Semiring B] [Algebra R B]
  [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
/-- Contraction `M ⊗[R] B →ₗ[R] M` sending `m ⊗ₜ b` to `MulOpposite.op b • m`. -/
noncomputable def rightActionMap : M ⊗[R] B →ₗ[R] M :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun m b ↦ MulOpposite.op b • m)
    (fun _ _ _ ↦ smul_add _ _ _) (fun r m b ↦ by
      have h1 (x : M) : r • x = MulOpposite.op (algebraMap R B r) • x := by
        simp [Algebra.algebraMap_eq_smul_one, smul_assoc]
      rw [h1 m, ← mul_smul, ← MulOpposite.op_mul, Algebra.commutes, MulOpposite.op_mul, mul_smul,
        ← h1])
    (fun _ _ _ ↦ by rw [MulOpposite.op_add, add_smul])
    (fun _ _ _ ↦ by rw [MulOpposite.op_smul, smul_assoc])

variable {R B M} in
/-- Evaluation of `Bialgebra.rightActionMap` on a pure tensor `m ⊗ₜ b`. -/
@[simp, grind =] theorem rightActionMap_tmul (m : M) (b : B) :
    rightActionMap R B M (m ⊗ₜ[R] b) = MulOpposite.op b • m := rfl

/-- Diagonal right action `(m ⊗ₜ c, b₁ ⊗ₜ b₂) ↦ (MulOpposite.op b₁ • m) ⊗ₜ (c * b₂)`. -/
noncomputable def diagRightAction : (M ⊗[R] B) →ₗ[R] (B ⊗[R] B) →ₗ[R] M ⊗[R] B :=
  TensorProduct.curry <| _root_.TensorProduct.map (rightActionMap R B M) (LinearMap.mul' R B) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R M B B B).toLinearMap

/-- Unfolding equation for `Bialgebra.diagRightAction`. -/
theorem diagRightAction_def : diagRightAction R B M = TensorProduct.curry
    (_root_.TensorProduct.map (rightActionMap R B M) (LinearMap.mul' R B) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R M B B B).toLinearMap) := rfl

variable {R B M} in
/-- Evaluation of `Bialgebra.diagRightAction` on pure tensors `m ⊗ₜ c` and `b₁ ⊗ₜ b₂`. -/
@[simp, grind =] theorem diagRightAction_tmul (m : M) (c b₁ b₂ : B) :
    diagRightAction R B M (m ⊗ₜ[R] c) (b₁ ⊗ₜ[R] b₂) = (MulOpposite.op b₁ • m) ⊗ₜ[R] (c * b₂) := rfl
end DiagRightAction
/-- Right `B`-Hopf module: `coact (MulOpposite.op b • m) = diagRightAction (coact m) (comul b)`. -/
class IsRightHopfModule (R B M : Type*) [CommSemiring R] [Semiring B] [Bialgebra R B]
    [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
    [TauCeti.Comodule R B M] : Prop where
  /-- Coaction equivariance with respect to the diagonal right action of comultiplication. -/
  coact_op_smul : ∀ (m : M) (b : B),
    TauCeti.Comodule.coact (R := R) (C := B) (MulOpposite.op b • m) =
      diagRightAction R B M (TauCeti.Comodule.coact m) (Coalgebra.comul b)
section IsRightHopfModuleAPI
variable {R B M : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
  [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] [TauCeti.Comodule R B M]
variable (R B M) in
/-- Characterization of `Bialgebra.IsRightHopfModule` by diagonal right action equivariance. -/
@[grind =] theorem isRightHopfModule_iff : IsRightHopfModule R B M ↔
    ∀ (m : M) (b : B), TauCeti.Comodule.coact (R := R) (C := B) (MulOpposite.op b • m) =
      diagRightAction R B M (TauCeti.Comodule.coact m) (Coalgebra.comul b) := ⟨(·.1), (⟨·⟩)⟩

/-- Sweedler sum expansion of the right Hopf module law along any coproduct representation `r`. -/
theorem IsRightHopfModule.coact_op_smul_sum [IsRightHopfModule R B M] (m : M) {b : B} {ι : Type*}
    (r : Coalgebra.Repr R b ι) :
    TauCeti.Comodule.coact (R := R) (C := B) (MulOpposite.op b • m) =
      ∑ i ∈ r.index, diagRightAction R B M (TauCeti.Comodule.coact m) (r.left i ⊗ₜ[R] r.right i) :=
  by rw [IsRightHopfModule.coact_op_smul, ← r.eq, map_sum]

private lemma coact_op_smul_of_mem_fixedSubcomodule [IsRightHopfModule R B M]
    {v : M} (hv : v ∈ TauCeti.Comodule.fixedSubcomodule R B M) (b : B) :
    TauCeti.Comodule.coact (R := R) (C := B) (MulOpposite.op b • v) =
      (rightActionMap R B M ∘ₗ TensorProduct.mk R M B v).rTensor B (Coalgebra.comul b) := by
  rw [TauCeti.Comodule.mem_fixedSubcomodule] at hv; rw [IsRightHopfModule.coact_op_smul, hv]
  induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy] | tmul b₁ b₂ => simp
end IsRightHopfModuleAPI
/-- Bundled morphism of right `B`-Hopf modules (`R`-linear, right `B`-linear, `B`-colinear). -/
structure RightHopfModuleHom (R B M N : Type*) [CommSemiring R] [Semiring B] [Algebra R B]
    [Coalgebra R B] [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
    [TauCeti.Comodule R B M] [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N]
    [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N] extends M →ₗ[R] N where
  /-- Equivariance with respect to the right `B`-action. -/
  map_op_smul' : ∀ (b : B) (m : M), toLinearMap (MulOpposite.op b • m) =
    MulOpposite.op b • toLinearMap m
  /-- Equivariance with respect to the right `B`-coaction. -/
  map_coact' : _root_.TensorProduct.map toLinearMap LinearMap.id ∘ₗ
    TauCeti.Comodule.coact (R := R) (C := B) (M := M) =
    TauCeti.Comodule.coact (R := R) (C := B) (M := N) ∘ₗ toLinearMap
namespace RightHopfModuleHom
variable {R B M N P Q : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Coalgebra R B]
  [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] [TauCeti.Comodule R B M]
  [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N]
  [AddCommMonoid P] [Module R P] [Module Bᵐᵒᵖ P] [IsScalarTower R Bᵐᵒᵖ P] [TauCeti.Comodule R B P]
  [AddCommMonoid Q] [Module R Q] [Module Bᵐᵒᵖ Q] [IsScalarTower R Bᵐᵒᵖ Q] [TauCeti.Comodule R B Q]
/-- `FunLike` instance on `RightHopfModuleHom`. -/
instance instFunLike : FunLike (RightHopfModuleHom R B M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; cases LinearMap.ext (congr_fun h); rfl

/-- `LinearMapClass` instance over `R` on `RightHopfModuleHom`. -/
instance instLinearMapClass : LinearMapClass (RightHopfModuleHom R B M N) R M N where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul

/-- `MulActionHomClass` instance over `Bᵐᵒᵖ` on `RightHopfModuleHom`. -/
instance instMulActionHomClassOp : MulActionHomClass (RightHopfModuleHom R B M N) Bᵐᵒᵖ M N where
  map_smulₛₗ f c m := f.map_op_smul' c.unop m

/-- Coercion of `RightHopfModuleHom.toLinearMap` to a function agrees with `RightHopfModuleHom`. -/
@[simp, grind =] theorem coe_toLinearMap (f : RightHopfModuleHom R B M N) : ⇑f.1 = f := rfl

/-- Evaluation of `RightHopfModuleHom.toLinearMap` at an element `m : M`. -/
@[grind =] theorem toLinearMap_apply (f : RightHopfModuleHom R B M N) (m : M) : f.1 m = f m :=
  rfl

/-- Extensionality for morphisms of right `B`-Hopf modules. -/
@[ext] theorem ext {f g : RightHopfModuleHom R B M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- A morphism of right `B`-Hopf modules commutes with the right `B`-action. -/
@[grind =] theorem map_op_smul (f : RightHopfModuleHom R B M N) (b : B) (m : M) :
    f (MulOpposite.op b • m) = MulOpposite.op b • f m := f.map_op_smul' b m

/-- Underlying right `B`-comodule morphism of a `RightHopfModuleHom`. -/
def toComoduleHom (f : RightHopfModuleHom R B M N) : TauCeti.Comodule.Hom R B M N := ⟨f.1, f.3⟩

/-- Evaluation of `RightHopfModuleHom.toComoduleHom` at an element `m : M`. -/
@[simp, grind =] theorem toComoduleHom_apply (f : RightHopfModuleHom R B M N) (m : M) :
    f.toComoduleHom m = f m := rfl

/-- A morphism of right `B`-Hopf modules intertwines the right `B`-coactions. -/
@[simp, grind =] theorem map_coact_apply (f : RightHopfModuleHom R B M N) (m : M) :
    _root_.TensorProduct.map f.toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := B) (M := M) m) =
      TauCeti.Comodule.coact (R := R) (C := B) (M := N) (f m) := f.toComoduleHom.map_coact_apply m

variable (R B M) in /-- Identity morphism of a right `B`-Hopf module. -/
def id : RightHopfModuleHom R B M M :=
  ⟨LinearMap.id, fun _ _ ↦ rfl, (TauCeti.Comodule.Hom.id R B M).map_coact⟩

/-- Evaluation of `RightHopfModuleHom.id` at an element `m : M`. -/
@[simp, grind =] theorem id_apply (m : M) : id R B M m = m := rfl

/-- Composition of morphisms of right `B`-Hopf modules. -/
def comp (g : RightHopfModuleHom R B N P) (f : RightHopfModuleHom R B M N) :
    RightHopfModuleHom R B M P := ⟨g.1 ∘ₗ f.1, fun _ _ ↦ by simp,
      (g.toComoduleHom.comp f.toComoduleHom).map_coact⟩

/-- Evaluation of `RightHopfModuleHom.comp` at an element `m : M`. -/
@[simp, grind =] theorem comp_apply (g : RightHopfModuleHom R B N P)
    (f : RightHopfModuleHom R B M N) (m : M) : g.comp f m = g (f m) := rfl

/-- Left identity law for composition of `RightHopfModuleHom`. -/
@[simp] theorem id_comp (f : RightHopfModuleHom R B M N) : (id R B N).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for composition of `RightHopfModuleHom`. -/
@[simp] theorem comp_id (f : RightHopfModuleHom R B M N) : f.comp (id R B M) = f := ext fun _ ↦ rfl

/-- Associativity of composition of `RightHopfModuleHom`. -/
@[simp] theorem comp_assoc (h : RightHopfModuleHom R B P Q) (g : RightHopfModuleHom R B N P)
    (f : RightHopfModuleHom R B M N) : (h.comp g).comp f = h.comp (g.comp f) := rfl
end RightHopfModuleHom
/-- Bundled isomorphism of right `B`-Hopf modules (`R`-linear equiv, right `B`-linear, colinear). -/
structure RightHopfModuleEquiv (R B M N : Type*) [CommSemiring R] [Semiring B] [Algebra R B]
    [Coalgebra R B] [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M]
    [TauCeti.Comodule R B M] [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N]
    [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N] extends M ≃ₗ[R] N where
  /-- Equivariance with respect to the right `B`-action. -/
  map_op_smul' : ∀ (b : B) (m : M), toLinearEquiv (MulOpposite.op b • m) =
    MulOpposite.op b • toLinearEquiv m
  /-- Equivariance with respect to the right `B`-coaction. -/
  map_coact' : _root_.TensorProduct.map toLinearEquiv.toLinearMap LinearMap.id ∘ₗ
    TauCeti.Comodule.coact (R := R) (C := B) (M := M) =
    TauCeti.Comodule.coact (R := R) (C := B) (M := N) ∘ₗ toLinearEquiv.toLinearMap
namespace RightHopfModuleEquiv
variable {R B M N P : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Coalgebra R B]
  [AddCommMonoid M] [Module R M] [Module Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] [TauCeti.Comodule R B M]
  [AddCommMonoid N] [Module R N] [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N] [TauCeti.Comodule R B N]
  [AddCommMonoid P] [Module R P] [Module Bᵐᵒᵖ P] [IsScalarTower R Bᵐᵒᵖ P] [TauCeti.Comodule R B P]
/-- `EquivLike` instance on `RightHopfModuleEquiv`. -/
instance instEquivLike : EquivLike (RightHopfModuleEquiv R B M N) M N where
  coe e := e.toLinearEquiv; inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv; right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; cases LinearEquiv.ext (congr_fun h); rfl

/-- `LinearEquivClass` instance over `R` on `RightHopfModuleEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (RightHopfModuleEquiv R B M N) R M N where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Coercion of `RightHopfModuleEquiv.toLinearEquiv` agrees with `RightHopfModuleEquiv`. -/
@[simp, grind =] theorem coe_toLinearEquiv (e : RightHopfModuleEquiv R B M N) : ⇑e.1 = e := rfl

/-- Evaluation of `RightHopfModuleEquiv.toLinearEquiv` at an element `m : M`. -/
@[grind =] theorem toLinearEquiv_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.1 m = e m := rfl

/-- Extensionality for isomorphisms of right `B`-Hopf modules. -/
@[ext] theorem ext {e₁ e₂ : RightHopfModuleEquiv R B M N} (h : ∀ m, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Forward morphism underlying a `RightHopfModuleEquiv`. -/
def toHom (e : RightHopfModuleEquiv R B M N) : RightHopfModuleHom R B M N :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_op_smul', e.map_coact'⟩

/-- Evaluation of `RightHopfModuleEquiv.toHom` at an element `m : M`. -/
@[simp, grind =] theorem toHom_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.toHom m = e m := rfl

/-- Underlying right `B`-comodule morphism of a `RightHopfModuleEquiv`. -/
def toComoduleHom (e : RightHopfModuleEquiv R B M N) : TauCeti.Comodule.Hom R B M N :=
  e.toHom.toComoduleHom

/-- Evaluation of `RightHopfModuleEquiv.toComoduleHom` at an element `m : M`. -/
@[simp, grind =] theorem toComoduleHom_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.toComoduleHom m = e m := rfl

/-- An isomorphism of right `B`-Hopf modules commutes with the right `B`-action. -/
@[simp, grind =] theorem map_op_smul (e : RightHopfModuleEquiv R B M N) (b : B) (m : M) :
    e (MulOpposite.op b • m) = MulOpposite.op b • e m := e.map_op_smul' b m

/-- An isomorphism of right `B`-Hopf modules intertwines the right `B`-coactions. -/
@[simp, grind =] theorem map_coact_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    _root_.TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := B) (M := M) m) =
      TauCeti.Comodule.coact (R := R) (C := B) (M := N) (e m) := e.toHom.map_coact_apply m

variable (R B M) in /-- Reflexive identity isomorphism of a right `B`-Hopf module. -/
def refl : RightHopfModuleEquiv R B M M :=
  ⟨LinearEquiv.refl R M, fun _ _ ↦ rfl, (RightHopfModuleHom.id R B M).map_coact'⟩

/-- Evaluation of `RightHopfModuleEquiv.refl` at an element `m : M`. -/
@[simp, grind =] theorem refl_apply (m : M) : refl R B M m = m := rfl

/-- Inverse isomorphism of a `RightHopfModuleEquiv`. -/
def symm (e : RightHopfModuleEquiv R B M N) : RightHopfModuleEquiv R B N M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_op_smul' b n := e.toLinearEquiv.injective <| by
    rw [e.1.apply_symm_apply, toLinearEquiv_apply, e.map_op_smul, ← toLinearEquiv_apply,
      e.1.apply_symm_apply]
  map_coact' := LinearMap.ext fun n ↦
    (_root_.TensorProduct.congr e.1 (LinearEquiv.refl R B)).injective <| by
      change _root_.TensorProduct.map e.1.toLinearMap LinearMap.id (_root_.TensorProduct.map
        e.1.symm.toLinearMap LinearMap.id (TauCeti.Comodule.coact (R := R) (C := B) n)) =
        _root_.TensorProduct.map e.1.toLinearMap LinearMap.id (TauCeti.Comodule.coact (e.1.symm n))
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        _root_.TensorProduct.map_id, LinearMap.id_apply, e.map_coact_apply, ← toLinearEquiv_apply,
        e.1.apply_symm_apply]

/-- Underlying linear equivalence of `RightHopfModuleEquiv.symm`. -/
@[simp, grind =] theorem symm_toLinearEquiv (e : RightHopfModuleEquiv R B M N) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Left inverse cancellation for `RightHopfModuleEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : RightHopfModuleEquiv R B M N) (m : M) :
    e.symm (e m) = m := e.toLinearEquiv.symm_apply_apply m

/-- Right inverse cancellation for `RightHopfModuleEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : RightHopfModuleEquiv R B M N) (n : N) :
    e (e.symm n) = n := e.toLinearEquiv.apply_symm_apply n

/-- Transitive composition of isomorphisms of right `B`-Hopf modules. -/
def trans (e₁ : RightHopfModuleEquiv R B M N) (e₂ : RightHopfModuleEquiv R B N P) :
    RightHopfModuleEquiv R B M P :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, (e₂.toHom.comp e₁.toHom).map_op_smul',
    (e₂.toHom.comp e₁.toHom).map_coact'⟩

/-- Evaluation of `RightHopfModuleEquiv.trans` at an element `m : M`. -/
@[simp, grind =] theorem trans_apply (e₁ : RightHopfModuleEquiv R B M N)
    (e₂ : RightHopfModuleEquiv R B N P) (m : M) : e₁.trans e₂ m = e₂ (e₁ m) := rfl

/-- Construct a `RightHopfModuleEquiv` from a `RightHopfModuleHom` and two-sided linear inverse. -/
def ofHomInv (f : RightHopfModuleHom R B M N) (g : N →ₗ[R] M)
    (hleft : g ∘ₗ f.toLinearMap = LinearMap.id) (hright : f.toLinearMap ∘ₗ g = LinearMap.id) :
    RightHopfModuleEquiv R B M N :=
  ⟨LinearEquiv.ofLinearMap f.toLinearMap g hright hleft, f.map_op_smul', f.map_coact'⟩

/-- Forward evaluation of `RightHopfModuleEquiv.ofHomInv`. -/
@[simp, grind =] theorem ofHomInv_apply (f : RightHopfModuleHom R B M N) (g : N →ₗ[R] M)
    (hleft hright) (m : M) : ofHomInv f g hleft hright m = f m := rfl

/-- Inverse evaluation of `RightHopfModuleEquiv.ofHomInv`. -/
@[simp, grind =] theorem ofHomInv_symm_apply (f : RightHopfModuleHom R B M N) (g : N →ₗ[R] M)
    (hleft hright) (n : N) : (ofHomInv f g hleft hright).symm n = g n := rfl
end RightHopfModuleEquiv
section Cofree
variable (R B V : Type*) [CommSemiring R] [Semiring B] [Algebra R B] [AddCommMonoid V] [Module R V]
/-- Right `B`-module structure on `V ⊗[R] B` (`MulOpposite.op c • (v ⊗ₜ b) = v ⊗ₜ (b * c)`). -/
@[implicit_reducible] noncomputable def cofreeRightModule : Module Bᵐᵒᵖ (V ⊗[R] B) :=
  Module.compHom (V ⊗[R] B)
    ({ toFun := fun c : Bᵐᵒᵖ ↦ (LinearMap.mulRight R c.unop).lTensor V
       map_one' := by ext; simp
       map_mul' := fun _ _ ↦ by ext; simp [mul_assoc]
       map_zero' := by ext; simp
       map_add' := fun _ _ ↦ by ext; simp [mul_add, TensorProduct.tmul_add] } :
      Bᵐᵒᵖ →+* Module.End R (V ⊗[R] B))
attribute [local instance] cofreeRightModule
variable {R B V} in
/-- Evaluation of the cofree right `B`-module action on a pure tensor `v ⊗ₜ b`. -/
@[simp, grind =] theorem cofreeRightModule_op_smul_tmul (c : B) (v : V)
    (b : B) : MulOpposite.op c • (v ⊗ₜ[R] b) = v ⊗ₜ[R] (b * c) := rfl

/-- Scalar-tower compatibility `IsScalarTower R Bᵐᵒᵖ (V ⊗[R] B)` for `cofreeRightModule`. -/
theorem cofreeRightIsScalarTower : IsScalarTower R Bᵐᵒᵖ (V ⊗[R] B) := ⟨fun r c x ↦ by
  obtain ⟨c, rfl⟩ := MulOpposite.op_surjective c
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, hx, hy]
  | tmul v b => rw [← MulOpposite.op_smul, cofreeRightModule_op_smul_tmul,
      cofreeRightModule_op_smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes r b, mul_assoc]⟩
end Cofree
section CofreeHopfModule
variable (R B V : Type*) [CommSemiring R] [Semiring B] [Bialgebra R B]
  [AddCommMonoid V] [Module R V]
attribute [local instance] TauCeti.Comodule.cofree cofreeRightModule cofreeRightIsScalarTower
/-- Cofree comodule `V ⊗[R] B` with `cofreeRightModule R B V` is a right `B`-Hopf module. -/
theorem cofreeIsRightHopfModule : IsRightHopfModule R B (V ⊗[R] B) := ⟨fun x c ↦ by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, LinearMap.add_apply, hx, hy]
    | tmul v b =>
      simp only [cofreeRightModule_op_smul_tmul, TauCeti.Comodule.cofree_coact_tmul,
        Bialgebra.comul_mul]
      induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
      | add u w hu hw =>
        simp only [add_mul, TensorProduct.tmul_add, map_add, LinearMap.add_apply, hu, hw]
      | tmul b₁ b₂ =>
        induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
        | add u w hu hw => simp only [mul_add, TensorProduct.tmul_add, map_add, hu, hw]
        | tmul c₁ c₂ => simp⟩
end CofreeHopfModule
section SelfHopfModule
variable (R B : Type*) [CommSemiring R] [Semiring B] [Bialgebra R B]
/-- Every `R`-bialgebra `B` is a right `B`-Hopf module over itself (`TauCeti.Comodule.instSelf`). -/
instance instIsRightHopfModuleSelf : IsRightHopfModule R B B := ⟨fun b c ↦ by
    change Coalgebra.comul (b * c) = diagRightAction R B B (Coalgebra.comul b) (Coalgebra.comul c)
    rw [Bialgebra.comul_mul]
    induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
    | add u w hu hw => simp only [add_mul, map_add, LinearMap.add_apply, hu, hw]
    | tmul b₁ b₂ =>
      induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
      | add u w hu hw => simp only [mul_add, map_add, hu, hw] | tmul c₁ c₂ => simp⟩
end SelfHopfModule
section Witnesses
/-- Positive `[Nontrivial]` witness: `MonoidAlgebra ℤ (Multiplicative (ZMod 2))` over itself. -/
theorem exists_isRightHopfModule_monoidAlgebra :
    IsRightHopfModule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
      (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
      Nontrivial (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := ⟨inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` witness: `MonoidAlgebra ℤ (Multiplicative (ZMod 2))` with right
multiplication and trivial coaction (`TauCeti.Comodule.trivial`) is not a right Hopf module. -/
theorem exists_not_isRightHopfModule_monoidAlgebra :
    ∃ instC : TauCeti.Comodule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
        (MonoidAlgebra ℤ (Multiplicative (ZMod 2))),
      Nontrivial (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
        ¬ @IsRightHopfModule ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
          (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) _ _ _ _ _ _ _ instC := by
  let B := MonoidAlgebra ℤ (Multiplicative (ZMod 2))
  let instC : TauCeti.Comodule ℤ B B := TauCeti.Comodule.trivial (R := ℤ) (C := B) (M := B)
  refine ⟨instC, inferInstance, fun hHopf ↦ ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g ≠ 1 := by decide
  let x : B := MonoidAlgebra.single g 1
  let ev : B →ₗ[ℤ] ℤ := Finsupp.lapply (α := Multiplicative (ZMod 2)) (M := ℤ) (R := ℤ) g ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (R := ℤ) (S := ℤ) (M := Multiplicative (ZMod 2))).toLinearMap
  have hco := @IsRightHopfModule.coact_op_smul ℤ B B _ _ _ _ _ _ _ instC hHopf 1 x
  have hc1 : @TauCeti.Comodule.coact ℤ B B _ _ _ _ _ _ instC 1 = (1 : B) ⊗ₜ[ℤ] (1 : B) := rfl
  have hcx : @TauCeti.Comodule.coact ℤ B B _ _ _ _ _ _ instC x = x ⊗ₜ[ℤ] (1 : B) := rfl
  rw [show MulOpposite.op x • (1 : B) = x from one_mul x, hcx, hc1,
    (MonoidAlgebra.isGroupLikeElem_single_one (R := ℤ) (A := ℤ) g).comul_eq_tmul_self,
    diagRightAction_tmul, show MulOpposite.op x • (1 : B) = x from one_mul x, one_mul] at hco
  have hxg : ev x = 1 := Finsupp.single_eq_same
  have h1g : ev 1 = 0 := Finsupp.single_eq_of_ne (a := (1 : Multiplicative (ZMod 2))) hg1
  have hr := congrArg (TensorProduct.lid ℤ B ∘ ev.rTensor B) hco
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hxg, one_smul]
    at hr
  have h01 := congrArg ev hr; rw [h1g, hxg] at h01; exact zero_ne_one h01
end Witnesses
end Bialgebra

namespace HopfAlgebra
section CoinvariantProj
variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module Hᵐᵒᵖ M] [IsScalarTower R Hᵐᵒᵖ M] [TauCeti.Comodule R H M]
variable (R H M) in
/-- Coinvariant projection `P_M : M →ₗ[R] M` (`m ↦ ∑_{(m)} m_{(0)} ◁ S(m_{(1)})`). -/
noncomputable def coinvariantProj : M →ₗ[R] M :=
  Bialgebra.rightActionMap R H M ∘ₗ (antipode R (A := H)).lTensor M ∘ₗ
    TauCeti.Comodule.coact (R := R) (C := H) (M := M)

variable (R H M) in
/-- Unfolding equation for `HopfAlgebra.coinvariantProj`. -/
theorem coinvariantProj_def : coinvariantProj R H M =
    Bialgebra.rightActionMap R H M ∘ₗ (antipode R (A := H)).lTensor M ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := H) (M := M) := rfl

/-- On any coinvariant element `v ∈ fixedSubcomodule R H M`, `coinvariantProj` is the identity. -/
theorem coinvariantProj_of_mem_fixedSubcomodule {v : M}
    (hv : v ∈ TauCeti.Comodule.fixedSubcomodule R H M) : coinvariantProj R H M v = v := by
  rw [TauCeti.Comodule.mem_fixedSubcomodule] at hv; simp [coinvariantProj, hv]

/-- Reconstruction of `m : M` by contracting `(coinvariantProj R H M).rTensor H (coact m)` along
`Bialgebra.rightActionMap`. -/
@[simp, grind =] theorem rightActionMap_coinvariantProj_rTensor_coact (m : M) :
    Bialgebra.rightActionMap R H M
        ((coinvariantProj R H M).rTensor H (TauCeti.Comodule.coact (R := R) (C := H) m)) = m := by
  rw [coinvariantProj_def, ← LinearMap.comp_assoc, LinearMap.rTensor_comp, LinearMap.comp_apply,
    ← (TensorProduct.assoc R M H H).symm_apply_apply
      ((TauCeti.Comodule.coact (R := R) (C := H)).rTensor H (TauCeti.Comodule.coact m)),
    TauCeti.Comodule.coassoc_apply]
  suffices hkey : ∀ z : M ⊗[R] H, Bialgebra.rightActionMap R H M
      ((Bialgebra.rightActionMap R H M ∘ₗ (antipode R).lTensor M).rTensor H
        ((TensorProduct.assoc R M H H).symm (Coalgebra.comul.lTensor M z))) =
      TensorProduct.rid R M ((Coalgebra.counit (R := R)).lTensor M z) by
    rw [hkey, TauCeti.Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]
  intro z; induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x h =>
    have hh (w : H ⊗[R] H) : Bialgebra.rightActionMap R H M
        ((Bialgebra.rightActionMap R H M ∘ₗ (antipode R).lTensor M).rTensor H
          ((TensorProduct.assoc R M H H).symm (x ⊗ₜ[R] w))) =
        MulOpposite.op (LinearMap.mul' R H ((antipode R).rTensor H w)) • x := by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp [TensorProduct.tmul_add, add_smul, hu, hv]
      | tmul a b => simp [← mul_smul, ← MulOpposite.op_mul]
    simp only [LinearMap.lTensor_tmul, hh, HopfAlgebra.mul_antipode_rTensor_comul_apply,
      TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul,
      smul_assoc, MulOpposite.op_one, one_smul]

/-- Finite-sum Sweedler reconstruction: if `coact m = ∑ i ∈ s, m₀ i ⊗ₜ m₁ i`, then
`∑ i ∈ s, MulOpposite.op (m₁ i) • coinvariantProj R H M (m₀ i) = m`. -/
theorem sum_op_smul_coinvariantProj {m : M} {ι : Type*} (s : Finset ι) (m₀ : ι → M) (m₁ : ι → H)
    (hm : TauCeti.Comodule.coact (R := R) (C := H) m = ∑ i ∈ s, m₀ i ⊗ₜ[R] m₁ i) :
    ∑ i ∈ s, MulOpposite.op (m₁ i) • coinvariantProj R H M (m₀ i) = m := by
  have h := rightActionMap_coinvariantProj_rTensor_coact (R := R) (H := H) m
  rw [hm, map_sum, map_sum] at h; simpa using h
end CoinvariantProj
section FundamentalTheorem
variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module Hᵐᵒᵖ M] [IsScalarTower R Hᵐᵒᵖ M]
  [TauCeti.Comodule R H M] [Bialgebra.IsRightHopfModule R H M]
/-- In any right `H`-Hopf module `M`, `coinvariantProj R H M m` lies in `fixedSubcomodule R H M`. -/
theorem coinvariantProj_mem_fixedSubcomodule (m : M) :
    coinvariantProj R H M m ∈ TauCeti.Comodule.fixedSubcomodule R H M := by
  rw [TauCeti.Comodule.mem_fixedSubcomodule]
  let Φ : (M ⊗[R] H) ⊗[R] H →ₗ[R] M ⊗[R] H := TensorProduct.lift <| LinearMap.flip <|
    (LinearMap.flip (Bialgebra.diagRightAction R H M)).comp (Coalgebra.comul ∘ₗ antipode R)
  have h1 : TauCeti.Comodule.coact (R := R) (C := H) (coinvariantProj R H M m) =
      Φ ((TauCeti.Comodule.coact (R := R) (C := H)).rTensor H (TauCeti.Comodule.coact m)) := by
    change (TauCeti.Comodule.coact (R := R) (C := H) ∘ₗ Bialgebra.rightActionMap R H M ∘ₗ
      (antipode R (A := H)).lTensor M) (TauCeti.Comodule.coact m) =
      (Φ ∘ₗ (TauCeti.Comodule.coact (R := R) (C := H)).rTensor H) (TauCeti.Comodule.coact m)
    congr 1; exact TensorProduct.ext' fun x h ↦ by
      simp [Φ, Bialgebra.IsRightHopfModule.coact_op_smul]
  rw [h1, ← (TensorProduct.assoc R M H H).symm_apply_apply
    ((TauCeti.Comodule.coact (R := R) (C := H)).rTensor H (TauCeti.Comodule.coact m)),
    TauCeti.Comodule.coassoc_apply]
  suffices hkey : ∀ z : M ⊗[R] H, Φ ((TensorProduct.assoc R M H H).symm
      (Coalgebra.comul.lTensor M z)) =
      (Bialgebra.rightActionMap R H M ((antipode R).lTensor M z)) ⊗ₜ[R] (1 : H) from
    hkey (TauCeti.Comodule.coact m)
  intro z; induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
  | tmul x h =>
    let sx : H →ₗ[R] M := Bialgebra.rightActionMap R H M ∘ₗ TensorProduct.mk R M H x ∘ₗ antipode R
    let Ψ : H ⊗[R] (H ⊗[R] H) →ₗ[R] M ⊗[R] H :=
      _root_.TensorProduct.map sx (LinearMap.id : H →ₗ[R] H) ∘ₗ
        (TensorProduct.comm R H H).toLinearMap ∘ₗ
        _root_.TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id ∘ₗ
        (TensorProduct.assoc R H H H).symm.toLinearMap
    have hΨ : Φ ((TensorProduct.assoc R M H H).symm (x ⊗ₜ[R] Coalgebra.comul h)) =
        Ψ ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul h)) := by
      induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul a b =>
        simp only [Φ, TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
          LinearMap.comp_apply, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
          LinearMap.lTensor_tmul]
        induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
        | tmul p q => simp [Ψ, sx]
    simp only [LinearMap.lTensor_tmul]; rw [hΨ, ← Coalgebra.coassoc_apply]
    have hΨ2 (w : H ⊗[R] H) :
        Ψ (TensorProduct.assoc R H H H ((Coalgebra.comul (R := R)).rTensor H w)) =
          sx (TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H w)) ⊗ₜ[R] (1 : H) := by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
      | tmul u b =>
        simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          LinearMap.rTensor_tmul, _root_.TensorProduct.map_tmul,
          HopfAlgebra.mul_antipode_lTensor_comul_apply, LinearMap.id_apply, TensorProduct.lid_tmul]
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.comm_tmul,
          _root_.TensorProduct.map_tmul, LinearMap.id_apply]
    rw [hΨ2, Coalgebra.rTensor_counit_comul]; simp [sx]

variable (R H M) in /-- Codomain restriction of `coinvariantProj R H M` to coinvariants. -/
noncomputable def coinvariantProjToFixed : M →ₗ[R] TauCeti.Comodule.fixedSubcomodule R H M :=
  (coinvariantProj R H M).codRestrict (TauCeti.Comodule.fixedSubcomodule R H M).toSubmodule
    fun m ↦ TauCeti.Subcomodule.mem_toSubmodule.mpr (coinvariantProj_mem_fixedSubcomodule m)

/-- Underlying element of `HopfAlgebra.coinvariantProjToFixed R H M m` in `M`. -/
@[simp, grind =] theorem coe_coinvariantProjToFixed (m : M) :
    (coinvariantProjToFixed R H M m : M) = coinvariantProj R H M m := rfl

/-- Right `H`-equivariance of the coinvariant projection: `P_M (m ◁ h) = ε(h) • P_M(m)`. -/
@[simp, grind =] theorem coinvariantProj_op_smul (h : H) (m : M) :
    coinvariantProj R H M (MulOpposite.op h • m) =
      Coalgebra.counit (R := R) h • coinvariantProj R H M m := by
  change Bialgebra.rightActionMap R H M
    ((antipode R).lTensor M (TauCeti.Comodule.coact (R := R) (C := H) (MulOpposite.op h • m))) = _
  rw [Bialgebra.IsRightHopfModule.coact_op_smul]
  let mulAntipode : H ⊗[R] H →ₗ[R] H →ₗ[R] H :=
    LinearMap.mul R H ∘ₗ LinearMap.mul' R H ∘ₗ (antipode R).lTensor H
  have hkey (zm : M ⊗[R] H) (wh : H ⊗[R] H) :
      Bialgebra.rightActionMap R H M
        ((antipode R).lTensor M (Bialgebra.diagRightAction R H M zm wh)) =
      Bialgebra.rightActionMap R H M
        (_root_.TensorProduct.map LinearMap.id (mulAntipode wh ∘ₗ antipode R) zm) := by
    induction zm using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | tmul x c =>
      induction wh using TensorProduct.inductionOn with
      | add u v hu hv =>
        rw [map_add, map_add, map_add, hu, hv, map_add, LinearMap.add_comp,
          _root_.TensorProduct.map_add_right, LinearMap.add_apply, map_add]
      | tmul h₁ h₂ => simp [mulAntipode, HopfAlgebra.antipode_mul_antidistrib, ← mul_smul,
          ← MulOpposite.op_mul, mul_assoc]
  have heps : mulAntipode (Coalgebra.comul (R := R) h) =
      LinearMap.mul R H (algebraMap R H (Coalgebra.counit h)) := by simp [mulAntipode]
  rw [hkey, heps]
  suffices hscalar : ∀ (r : R) (zm : M ⊗[R] H), Bialgebra.rightActionMap R H M
      (_root_.TensorProduct.map LinearMap.id (LinearMap.mul R H (algebraMap R H r) ∘ₗ antipode R)
        zm) = r • Bialgebra.rightActionMap R H M ((antipode R).lTensor M zm) from
    hscalar (Coalgebra.counit h) (TauCeti.Comodule.coact m)
  intro r zm; induction zm using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]
  | tmul x c => simp [Algebra.algebraMap_eq_smul_one]

/-- Idempotency of the coinvariant projection: `P_M ∘ P_M = P_M`. -/
@[simp] theorem coinvariantProj_comp_self :
    coinvariantProj R H M ∘ₗ coinvariantProj R H M = coinvariantProj R H M :=
  LinearMap.ext fun m ↦
    coinvariantProj_of_mem_fixedSubcomodule (coinvariantProj_mem_fixedSubcomodule m)
attribute [local instance] TauCeti.Comodule.cofree Bialgebra.cofreeRightModule
  Bialgebra.cofreeRightIsScalarTower
variable (R H M) in /-- **Fundamental Theorem of Hopf Modules**: `M^{co H} ⊗[R] H ≃ M`. -/
noncomputable def fundamentalHopfModuleEquiv :
    Bialgebra.RightHopfModuleEquiv R H (TauCeti.Comodule.fixedSubcomodule R H M ⊗[R] H) M :=
  Bialgebra.RightHopfModuleEquiv.ofHomInv
    { toLinearMap := Bialgebra.rightActionMap R H M ∘ₗ
        (SMulMemClass.subtype (TauCeti.Comodule.fixedSubcomodule R H M)).rTensor H
      map_op_smul' := fun c z ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul v h => simp [← mul_smul, ← MulOpposite.op_mul]
      map_coact' := TensorProduct.ext' fun v h ↦ by
        simp only [LinearMap.comp_apply, TauCeti.Comodule.cofree_coact_tmul, LinearMap.rTensor_tmul,
          SMulMemClass.coe_subtype, Bialgebra.rightActionMap_tmul,
          Bialgebra.coact_op_smul_of_mem_fixedSubcomodule v.property]
        induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul h₁ h₂ => simp }
    ((coinvariantProjToFixed R H M).rTensor H ∘ₗ TauCeti.Comodule.coact (R := R) (C := H) (M := M))
    (TensorProduct.ext' fun v h ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.rTensor_tmul,
        SMulMemClass.coe_subtype, Bialgebra.rightActionMap_tmul]
      rw [Bialgebra.coact_op_smul_of_mem_fixedSubcomodule v.property,
        ← LinearMap.rTensor_comp_apply]
      have hcomp : coinvariantProjToFixed R H M ∘ₗ
          (Bialgebra.rightActionMap R H M ∘ₗ TensorProduct.mk R M H (v : M)) =
          LinearMap.toSpanSingleton R (TauCeti.Comodule.fixedSubcomodule R H M) v ∘ₗ
            Coalgebra.counit (R := R) :=
        LinearMap.ext fun c ↦ Subtype.ext <| by
          simp [coinvariantProj_of_mem_fixedSubcomodule v.property]
      have hspan (w : R ⊗[R] H) :
          (LinearMap.toSpanSingleton R (TauCeti.Comodule.fixedSubcomodule R H M) v).rTensor H w =
            v ⊗ₜ[R] TensorProduct.lid R H w := by
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul r c => simp [TensorProduct.smul_tmul]
      rw [hcomp, LinearMap.rTensor_comp_apply, hspan, Coalgebra.rTensor_counit_comul]; simp)
    (LinearMap.ext fun m ↦ by
      have hsub : SMulMemClass.subtype (TauCeti.Comodule.fixedSubcomodule R H M) ∘ₗ
          coinvariantProjToFixed R H M = coinvariantProj R H M := rfl
      simp only [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.rTensor_comp_apply, hsub,
        rightActionMap_coinvariantProj_rTensor_coact])

/-- Evaluation of `HopfAlgebra.fundamentalHopfModuleEquiv` on a pure tensor `v ⊗ₜ h`. -/
@[simp, grind =] theorem fundamentalHopfModuleEquiv_tmul
    (v : TauCeti.Comodule.fixedSubcomodule R H M) (h : H) :
    fundamentalHopfModuleEquiv R H M (v ⊗ₜ[R] h) = MulOpposite.op h • (v : M) := rfl

/-- Inverse evaluation of `HopfAlgebra.fundamentalHopfModuleEquiv` on an element `m : M`. -/
@[simp, grind =] theorem fundamentalHopfModuleEquiv_symm_apply (m : M) :
    (fundamentalHopfModuleEquiv R H M).symm m =
      (coinvariantProjToFixed R H M).rTensor H (TauCeti.Comodule.coact (R := R) (C := H) m) := rfl
end FundamentalTheorem
section CofreeFixed
variable {R B V : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]
  [AddCommMonoid V] [Module R V]
attribute [local instance] TauCeti.Comodule.cofree
variable (R B V) in /-- Unit embedding `v ↦ v ⊗ₜ 1` onto `(V ⊗[R] B)^{co B}`. -/
noncomputable def cofreeFixedEquiv : V ≃ₗ[R] TauCeti.Comodule.fixedSubcomodule R B (V ⊗[R] B) :=
  LinearEquiv.ofLinearMap
    (((TensorProduct.mk R V B).flip (1 : B)).codRestrict
      (TauCeti.Comodule.fixedSubcomodule R B (V ⊗[R] B)).toSubmodule fun v ↦ by
        rw [TauCeti.Subcomodule.mem_toSubmodule, TauCeti.Comodule.mem_fixedSubcomodule]
        simp [Algebra.TensorProduct.one_def])
    ((TensorProduct.rid R V).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := B)).lTensor V ∘ₗ
      SMulMemClass.subtype (TauCeti.Comodule.fixedSubcomodule R B (V ⊗[R] B)))
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      have h := congrArg (((TensorProduct.rid R V).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := B)).lTensor V).rTensor B)
        (TauCeti.Comodule.mem_fixedSubcomodule.mp z.property)
      have h1 : (((TensorProduct.rid R V).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := B)).lTensor V).rTensor B)
          (TauCeti.Comodule.coact (R := R) (C := B) (z : V ⊗[R] B)) = (z : V ⊗[R] B) :=
        LinearMap.congr_fun (TauCeti.Comodule.rTensor_rid_comp_lTensor_counit_comp_cofreeCoact
          (R := R) (C := B) (M := V)) (z : V ⊗[R] B)
      rw [h1, LinearMap.rTensor_tmul] at h; exact h.symm)
    (LinearMap.ext fun v ↦ by
      change TensorProduct.rid R V ((Coalgebra.counit (R := R)).lTensor V (v ⊗ₜ[R] (1 : B))) = v
      simp)

/-- Underlying tensor of `HopfAlgebra.cofreeFixedEquiv R B V v` in `V ⊗[R] B`. -/
@[simp, grind =] theorem coe_cofreeFixedEquiv_apply (v : V) :
    (cofreeFixedEquiv R B V v : V ⊗[R] B) = v ⊗ₜ[R] (1 : B) := rfl

/-- Inverse evaluation of `HopfAlgebra.cofreeFixedEquiv` via counit contraction. -/
@[simp, grind =] theorem cofreeFixedEquiv_symm_apply
    (z : TauCeti.Comodule.fixedSubcomodule R B (V ⊗[R] B)) :
    (cofreeFixedEquiv R B V).symm z =
      TensorProduct.rid R V ((Coalgebra.counit (R := R) (A := B)).lTensor V (z : V ⊗[R] B)) := rfl
end CofreeFixed
/-- Dedicated carrier wrapping `Module.Dual k H` for the Larson–Sweedler right `H`-Hopf module. -/
structure DualRightHopfModule (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H] where
  /-- Underlying `k`-linear functional `H →ₗ[k] k`. -/
  toDual : Module.Dual k H
namespace DualRightHopfModule
section ModuleStructure
variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
/-- Extensionality for `HopfAlgebra.DualRightHopfModule` by underlying linear functional. -/
@[ext] theorem ext {φ ψ : DualRightHopfModule k H} (h : φ.1 = ψ.1) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-- Additive commutative monoid structure on `DualRightHopfModule k H`. -/
instance instAddCommMonoid : AddCommMonoid (DualRightHopfModule k H) where
  zero := ⟨0⟩; add φ ψ := ⟨φ.toDual + ψ.toDual⟩; nsmul n φ := ⟨n • φ.toDual⟩
  add_assoc a b c := ext (add_assoc a.toDual b.toDual c.toDual)
  zero_add a := ext (zero_add a.toDual); add_zero a := ext (add_zero a.toDual)
  add_comm a b := ext (add_comm a.toDual b.toDual)
  nsmul_zero a := ext (zero_smul ℕ a.toDual); nsmul_succ n a := ext (succ_nsmul a.toDual n)

/-- Underlying linear functional of `0 : DualRightHopfModule k H`. -/
@[simp, grind =] theorem toDual_zero : (0 : DualRightHopfModule k H).toDual = 0 := rfl

/-- Underlying linear functional of a sum in `DualRightHopfModule k H`. -/
@[simp, grind =] theorem toDual_add (φ ψ : DualRightHopfModule k H) :
    (φ + ψ).toDual = φ.toDual + ψ.toDual := rfl

/-- `k`-module structure on `DualRightHopfModule k H`. -/
instance instModule : Module k (DualRightHopfModule k H) where
  smul c φ := ⟨c • φ.toDual⟩
  one_smul a := ext (one_smul k a.toDual); mul_smul c d a := ext (mul_smul c d a.toDual)
  smul_zero c := ext (smul_zero c); smul_add c a b := ext (smul_add c a.toDual b.toDual)
  add_smul c d a := ext (add_smul c d a.toDual); zero_smul a := ext (zero_smul k a.toDual)

/-- Underlying linear functional of a scalar multiple in `DualRightHopfModule k H`. -/
@[simp, grind =] theorem toDual_smul (c : k) (φ : DualRightHopfModule k H) :
    (c • φ).toDual = c • φ.toDual := rfl

variable (k H) in /-- Linear equivalence `DualRightHopfModule k H ≃ₗ[k] Module.Dual k H`. -/
def toDualLinearEquiv : DualRightHopfModule k H ≃ₗ[k] Module.Dual k H where
  toFun := toDual; invFun := mk
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Forward evaluation of `DualRightHopfModule.toDualLinearEquiv`. -/
@[simp, grind =] theorem toDualLinearEquiv_apply (φ : DualRightHopfModule k H) :
    toDualLinearEquiv k H φ = φ.toDual := rfl

/-- Inverse evaluation of `DualRightHopfModule.toDualLinearEquiv`. -/
@[simp, grind =] theorem toDualLinearEquiv_symm_apply (f : Module.Dual k H) :
    (toDualLinearEquiv k H).symm f = ⟨f⟩ := rfl
end ModuleStructure
section RightAction
variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
/-- Right `H`-module (`Module Hᵐᵒᵖ`) structure on `DualRightHopfModule k H`. -/
instance instModuleOp : Module Hᵐᵒᵖ (DualRightHopfModule k H) :=
  Module.compHom (DualRightHopfModule k H)
    ({ toFun := fun h : Hᵐᵒᵖ ↦ (toDualLinearEquiv k H).symm.toLinearMap ∘ₗ
         LinearMap.lcomp k k (LinearMap.mulLeft k h.unop) ∘ₗ (toDualLinearEquiv k H).toLinearMap
       map_one' := by ext φ x; exact congrArg φ.toDual (one_mul x)
       map_mul' := fun a b ↦ by ext; simp
       map_zero' := by ext; simp
       map_add' := fun a b ↦ by ext; simp [add_mul] } :
      Hᵐᵒᵖ →+* Module.End k (DualRightHopfModule k H))

/-- Evaluation of the right `H`-action on `DualRightHopfModule k H` at `x : H`. -/
@[simp, grind =] theorem toDual_op_smul_apply (h : H) (φ : DualRightHopfModule k H) (x : H) :
    (MulOpposite.op h • φ).toDual x = φ.toDual (h * x) := rfl

/-- Scalar-tower compatibility `IsScalarTower k Hᵐᵒᵖ (DualRightHopfModule k H)`. -/
instance instIsScalarTowerOp : IsScalarTower k Hᵐᵒᵖ (DualRightHopfModule k H) := ⟨fun r a φ ↦
  ext <| LinearMap.ext fun x ↦ by
    change φ.1 ((r • a).unop * x) = r • φ.1 (a.unop * x); simp⟩
end RightAction
section DualEndMap
variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
/-- Endomorphism representation `φ ↦ ((η ∘ φ) * S)` sending `y : H` to `∑_{(y)} φ(y₁) • S(y₂)`. -/
noncomputable def dualEndMap : DualRightHopfModule k H →ₗ[k] (H →ₗ[k] H) where
  toFun φ := (toConv (Algebra.linearMap k H ∘ₗ φ.toDual) * toConv (antipode k)).ofConv
  map_add' φ ψ := by
    ext y; simp only [toDual_add, LinearMap.add_apply, LinearMap.convMul_apply]
    have h : Algebra.linearMap k H ∘ₗ (φ.toDual + ψ.toDual) =
        Algebra.linearMap k H ∘ₗ φ.toDual + Algebra.linearMap k H ∘ₗ ψ.toDual := by ext; simp
    rw [h, _root_.TensorProduct.map_add_left, LinearMap.add_apply, map_add]
  map_smul' c φ := by
    ext y; simp only [toDual_smul, LinearMap.smul_apply, RingHom.id_apply, LinearMap.convMul_apply]
    have h : Algebra.linearMap k H ∘ₗ (c • φ.toDual) = c • (Algebra.linearMap k H ∘ₗ φ.toDual) := by
      ext; simp [Algebra.smul_def]
    rw [h, _root_.TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]

variable {k H} in
/-- Unfolding equation for `DualRightHopfModule.dualEndMap`. -/
theorem dualEndMap_def (φ : DualRightHopfModule k H) :
    dualEndMap k H φ = (toConv (Algebra.linearMap k H ∘ₗ φ.toDual) * toConv (antipode k)).ofConv :=
  rfl

variable {k H} in
/-- Evaluation of `DualRightHopfModule.dualEndMap` via `TensorProduct.lid` and `antipode k`. -/
theorem dualEndMap_apply (φ : DualRightHopfModule k H) (y : H) :
    dualEndMap k H φ y =
      TensorProduct.lid k H (φ.toDual.rTensor H ((antipode k).lTensor H (Coalgebra.comul y))) := by
  rw [dualEndMap_def, LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv] | tmul a b => simp [Algebra.algebraMap_eq_smul_one]

variable {k H} in private lemma dualEndMap_apply_sum (φ : DualRightHopfModule k H) {y : H}
    {ι : Type*} (r : Coalgebra.Repr k y ι) :
    dualEndMap k H φ y = ∑ i ∈ r.index, φ.toDual (r.left i) • antipode k (r.right i) := by
  rw [dualEndMap_apply, ← r.eq]; simp [map_sum]
end DualEndMap
section DualTensorEquiv
variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]
/-- Equivalence `DualRightHopfModule k H ⊗[k] N ≃ₗ[k] (H →ₗ[k] N)` via `dualTensorHomEquiv`. -/
noncomputable def dualTensorEquiv (N : Type*) [AddCommGroup N] [Module k N] :
    DualRightHopfModule k H ⊗[k] N ≃ₗ[k] (H →ₗ[k] N) := _root_.TensorProduct.congr
  (toDualLinearEquiv k H) (LinearEquiv.refl k N) ≪≫ₗ dualTensorHomEquiv k H N

/-- Evaluation of `DualRightHopfModule.dualTensorEquiv` on a pure tensor `φ ⊗ₜ n`. -/
@[simp, grind =] theorem dualTensorEquiv_tmul {N : Type*} [AddCommGroup N] [Module k N]
    (φ : DualRightHopfModule k H) (n : N) (y : H) :
    dualTensorEquiv N (φ ⊗ₜ[k] n) y = φ.toDual y • n := rfl

private lemma dualTensorEquiv_lTensor {N P : Type*} [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (f : N →ₗ[k] P) (z : DualRightHopfModule k H ⊗[k] N) (y : H) :
    dualTensorEquiv P (f.lTensor (DualRightHopfModule k H) z) y = f (dualTensorEquiv N z y) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv] | tmul φ n => simp
end DualTensorEquiv
section HopfComodule
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
variable (k H) in /-- Right `H`-coaction `ρ*` on `DualRightHopfModule k H`. -/
noncomputable def dualCoact : DualRightHopfModule k H →ₗ[k] DualRightHopfModule k H ⊗[k] H :=
  (dualTensorEquiv H).symm.toLinearMap ∘ₗ dualEndMap k H

/-- Unfolding equation for `DualRightHopfModule.dualCoact`. -/
theorem dualCoact_def :
    dualCoact k H = (dualTensorEquiv H).symm.toLinearMap ∘ₗ dualEndMap k H := rfl

private lemma dualTensorEquiv_dualCoact (φ : DualRightHopfModule k H) :
    dualTensorEquiv H (dualCoact k H φ) = dualEndMap k H φ :=
  (dualTensorEquiv H).apply_symm_apply (dualEndMap k H φ)

/-- Under `dualTensorHom`, `dualCoact k H φ` corresponds to convolution with `antipode k`. -/
@[simp, grind =] theorem dualTensorHom_dualCoact (φ : DualRightHopfModule k H) (y : H) :
    dualTensorHom k H H ((toDualLinearEquiv k H).toLinearMap.rTensor H (dualCoact k H φ)) y =
      (toConv (Algebra.linearMap k H ∘ₗ φ.toDual) * toConv (antipode k)).ofConv y := by
  have heq (z : DualRightHopfModule k H ⊗[k] H) :
      dualTensorHom k H H ((toDualLinearEquiv k H).toLinearMap.rTensor H z) =
        dualTensorEquiv H z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv] | tmul ψ h => ext x; rfl
  rw [heq, dualTensorEquiv_dualCoact, dualEndMap_def]

/-- Right `H`-comodule structure on `DualRightHopfModule k H`. -/
noncomputable instance instComodule : TauCeti.Comodule k H (DualRightHopfModule k H) where
  coact := dualCoact k H
  coassoc := LinearMap.ext fun φ ↦ (dualTensorEquiv (H ⊗[k] H)).injective <|
    LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dualTensorEquiv_lTensor,
        dualTensorEquiv_dualCoact]
      have hlhs (z : DualRightHopfModule k H ⊗[k] H) : dualTensorEquiv (H ⊗[k] H)
          (TensorProduct.assoc k (DualRightHopfModule k H) H H ((dualCoact k H).rTensor H z)) y =
          (antipode k).rTensor H
            (TensorProduct.comm k H H ((dualTensorEquiv H z).rTensor H (Coalgebra.comul y))) := by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, LinearMap.add_apply, LinearMap.rTensor_add, hu, hv]
        | tmul ψ a =>
          simp only [LinearMap.rTensor_tmul]
          have hψ (w : DualRightHopfModule k H ⊗[k] H) : dualTensorEquiv (H ⊗[k] H)
              (TensorProduct.assoc k (DualRightHopfModule k H) H H (w ⊗ₜ[k] a)) y =
              dualTensorEquiv H w y ⊗ₜ[k] a := by
            induction w using TensorProduct.inductionOn with
            | add u v hu hv => simp [TensorProduct.add_tmul, hu, hv]
            | tmul χ b => simp [TensorProduct.smul_tmul']
          rw [hψ, dualTensorEquiv_dualCoact, dualEndMap_apply]
          induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
          | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
          | tmul y₁ y₂ => simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      rw [hlhs, dualTensorEquiv_dualCoact]
      let Λ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
        TensorProduct.lid k (H ⊗[k] H) ∘ₗ φ.toDual.rTensor (H ⊗[k] H) ∘ₗ
          (_root_.TensorProduct.map (antipode k) (antipode k) ∘ₗ
            (TensorProduct.comm k H H).toLinearMap).lTensor H
      have hL : (antipode k).rTensor H (TensorProduct.comm k H H
          ((dualEndMap k H φ).rTensor H (Coalgebra.comul y))) =
          Λ (TensorProduct.assoc k H H H ((Coalgebra.comul (R := k)).rTensor H
            (Coalgebra.comul y))) := by
        induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v =>
          simp only [LinearMap.rTensor_tmul, dualEndMap_apply]
          induction Coalgebra.comul (R := k) u using TensorProduct.inductionOn with
          | add p q hp hq => simp only [map_add, TensorProduct.add_tmul, hp, hq]
          | tmul p q => simp [Λ, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      have hR : Coalgebra.comul (dualEndMap k H φ y) =
          Λ ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul y)) := by
        rw [dualEndMap_apply]
        induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v => simp [Λ, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
      rw [hL, hR, Coalgebra.coassoc_apply]
  lTensor_counit_comp_coact := LinearMap.ext fun φ ↦ (dualTensorEquiv k).injective <|
    LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        dualTensorEquiv_lTensor, dualTensorEquiv_dualCoact, dualTensorEquiv_tmul,
        smul_eq_mul, mul_one, dualEndMap_apply]
      have key (w : H ⊗[k] H) : Coalgebra.counit (R := k)
          (TensorProduct.lid k H (φ.toDual.rTensor H ((antipode k).lTensor H w))) =
          φ.toDual (TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H w)) := by
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv] | tmul a b => simp [mul_comm]
      rw [key, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- The `TauCeti.Comodule.coact` on `DualRightHopfModule k H` is `dualCoact k H`. -/
@[simp] theorem coact_eq_dualCoact :
    TauCeti.Comodule.coact (R := k) (C := H) (M := DualRightHopfModule k H) = dualCoact k H := rfl

/-- Larson–Sweedler right `H`-Hopf module structure on `DualRightHopfModule k H`. -/
instance instIsRightHopfModule : Bialgebra.IsRightHopfModule k H (DualRightHopfModule k H) where
  coact_op_smul φ h := by
    classical apply (dualTensorEquiv H).injective; ext x
    change dualTensorEquiv H (dualCoact k H (MulOpposite.op h • φ)) x = dualTensorEquiv H
      (Bialgebra.diagRightAction k H (DualRightHopfModule k H) (dualCoact k H φ)
        (Coalgebra.comul h)) x
    have hrhs (z : DualRightHopfModule k H ⊗[k] H) (wh : H ⊗[k] H) :
        dualTensorEquiv H (Bialgebra.diagRightAction k H (DualRightHopfModule k H) z wh) x =
          LinearMap.mul' k H (_root_.TensorProduct.map
            (dualTensorEquiv H z ∘ₗ LinearMap.mulRight k x) LinearMap.id wh) := by
      induction z using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [map_add, LinearMap.add_apply, LinearMap.add_comp,
          _root_.TensorProduct.map_add_left, hu, hv]
      | tmul ψ a =>
        induction wh using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv] | tmul h₁ h₂ => simp
    rw [hrhs, dualTensorEquiv_dualCoact, dualTensorEquiv_dualCoact]
    let B : (H ⊗[k] H) ⊗[k] H →ₗ[k] H := TensorProduct.lift <| TensorProduct.lift <|
      LinearMap.mk₂ k (fun u v ↦
        { toFun w := ∑ m ∈ (ℛ k x).index,
            φ.toDual (u * (ℛ k x).left m) • (antipode k ((ℛ k x).right m) * (antipode k v * w))
          map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
          map_smul' _ _ := by simp [Finset.smul_sum, smul_smul, mul_comm] })
      (fun _ _ _ ↦ by ext; simp [add_mul, add_smul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by ext; simp [Finset.smul_sum, smul_smul])
      (fun _ _ _ ↦ by ext; simp [add_mul, mul_add, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by ext; simp [Finset.smul_sum, smul_smul, mul_comm])
    have hR : LinearMap.mul' k H (_root_.TensorProduct.map
        (dualEndMap k H φ ∘ₗ LinearMap.mulRight k x) LinearMap.id (Coalgebra.comul h)) =
        B ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h)) := by
      induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b =>
        simp only [_root_.TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
          LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.rTensor_tmul,
          dualEndMap_apply_sum φ ((ℛ k a).mul (ℛ k x)), Coalgebra.Repr.mul_index,
          Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right, Finset.sum_product, Finset.sum_mul,
          smul_mul_assoc, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
        conv_rhs => rw [← (ℛ k a).eq]
        simp [B, map_sum, TensorProduct.sum_tmul]
    have hL : B ((TensorProduct.assoc k H H H).symm
        ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul h))) =
        dualEndMap k H (MulOpposite.op h • φ) x := by
      have h1 (w : H ⊗[k] H) :
          B ((TensorProduct.assoc k H H H).symm (Coalgebra.comul.lTensor H w)) =
            dualEndMap k H (MulOpposite.op (TensorProduct.rid k H
              ((Coalgebra.counit (R := k)).lTensor H w)) • φ) x := by
        induction w using TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [map_add, MulOpposite.op_add, add_smul, LinearMap.add_apply, hu, hv]
        | tmul a b =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
          conv_lhs => rw [← (ℛ k b).eq]
          simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul]
          change (∑ j ∈ (ℛ k b).index, ∑ m ∈ (ℛ k x).index, φ.toDual (a * (ℛ k x).left m) •
            (antipode k ((ℛ k x).right m) * (antipode k ((ℛ k b).left j) * (ℛ k b).right j))) = _
          rw [Finset.sum_comm, dualEndMap_apply_sum _ (ℛ k x)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.smul_sum, ← Finset.mul_sum, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k b)]
          simp [smul_smul, mul_comm]
      rw [h1, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
    rw [hR, ← (TensorProduct.assoc k H H H).symm_apply_apply
      ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul h)), Coalgebra.coassoc_apply, hL]

/-- Coinvariance under `ρ*` characterizes right-invariant integrals (`IsRightInvariantIntegral`). -/
@[grind =] theorem mem_fixedSubcomodule_iff (φ : DualRightHopfModule k H) :
    φ ∈ TauCeti.Comodule.fixedSubcomodule k H (DualRightHopfModule k H) ↔
      φ.toDual.IsRightInvariantIntegral := by
  rw [TauCeti.Comodule.mem_fixedSubcomodule, coact_eq_dualCoact,
    ← (dualTensorEquiv (k := k) (H := H) H).injective.eq_iff, dualTensorEquiv_dualCoact]
  let Fφ : H →ₗ[k] H := Algebra.linearMap k H ∘ₗ φ.toDual
  have h1 : dualTensorEquiv H (φ ⊗ₜ[k] (1 : H)) = Fφ := by
    ext y; simp [Fφ, Algebra.algebraMap_eq_smul_one]
  rw [h1, dualEndMap_def]
  have hconv : (toConv Fφ * toConv (antipode k)).ofConv = Fφ ↔
      toConv Fφ * toConv (antipode k) = toConv Fφ :=
    ⟨fun h ↦ WithConv.ofConv_injective h, fun h ↦ congrArg WithConv.ofConv h⟩
  have hcancel : toConv Fφ * toConv (antipode k) = toConv Fφ ↔
      toConv Fφ * toConv (LinearMap.id : H →ₗ[k] H) = toConv Fφ :=
    ⟨fun h ↦ by calc _ = (toConv Fφ * toConv (antipode k)) * toConv LinearMap.id := by rw [h]
      _ = toConv Fφ := by rw [mul_assoc, LinearMap.antipode_mul_id, mul_one],
     fun h ↦ by calc _ = (toConv Fφ * toConv LinearMap.id) * toConv (antipode k) := by rw [h]
      _ = toConv Fφ := by rw [mul_assoc, LinearMap.id_mul_antipode, mul_one]⟩
  rw [hconv, hcancel, ← WithConv.ofConv_injective.eq_iff, LinearMap.ext_iff,
    LinearMap.isRightInvariantIntegral_iff]
  refine forall_congr' fun y ↦ ?_
  have hid : (toConv Fφ * toConv (LinearMap.id : H →ₗ[k] H)).ofConv y =
      TensorProduct.lid k H (φ.toDual.rTensor H (Coalgebra.comul y)) := by
    rw [LinearMap.convMul_apply]
    induction Coalgebra.comul (R := k) y using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp [Fφ, Algebra.algebraMap_eq_smul_one]
  rw [hid]; simp [Fφ, Algebra.algebraMap_eq_smul_one]

/-- Coinvariance in `DualRightHopfModule k H` characterizes `TauCeti.IsRightCointegral`. -/
theorem mem_fixedSubcomodule_iff_isRightCointegral (φ : DualRightHopfModule k H) :
    φ ∈ TauCeti.Comodule.fixedSubcomodule k H (DualRightHopfModule k H) ↔
      TauCeti.IsRightCointegral φ.toDual := (mem_fixedSubcomodule_iff φ).trans
  (LinearMap.isRightInvariantIntegral_iff.trans (TauCeti.isRightCointegral_def φ.toDual).symm)
end HopfComodule
end DualRightHopfModule

section AntipodeCointegralBridge
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
/-- Over a bijective antipode `S`, `IsLeftCointegral (φ ∘ₗ S) ↔ IsRightCointegral φ`. -/
theorem isLeftCointegral_comp_antipode_iff
    (hS : Function.Bijective (antipode k : H → H)) (φ : Module.Dual k H) :
    TauCeti.IsLeftCointegral (φ ∘ₗ antipode k) ↔ TauCeti.IsRightCointegral φ := by
  let S_equiv : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  have hstep (h : H) :
      S_equiv (TensorProduct.rid k H ((φ ∘ₗ antipode k).lTensor H (Coalgebra.comul h))) =
        TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul (antipode k h))) := by
    rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
    induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => exact map_smul (antipode k) (φ (antipode k b)) a
  have hunit (h : H) : S_equiv ((φ ∘ₗ antipode k) h • (1 : H)) = φ (antipode k h) • (1 : H) := by
    change antipode k (φ (antipode k h) • (1 : H)) = _; rw [map_smul, HopfAlgebra.antipode_one]
  rw [TauCeti.isLeftCointegral_def, TauCeti.isRightCointegral_def]
  refine ⟨fun hL y ↦ ?_, fun hR h ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := hS.surjective y
    have hEq := congrArg S_equiv (hL h); rwa [hstep, hunit] at hEq
  · apply S_equiv.injective; rw [hstep, hunit]; exact hR (antipode k h)

/-- Linear equivalence `rightCointegrals k H ≃ₗ[k] leftCointegrals k H` via a bijective antipode. -/
noncomputable def rightCointegralsEquivLeftCointegrals
    (hS : Function.Bijective (antipode k : H → H)) :
    TauCeti.rightCointegrals k H ≃ₗ[k] TauCeti.leftCointegrals k H :=
  let S_equiv : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  LinearEquiv.ofLinearMap
    (((LinearMap.lcomp k k (antipode k)).comp (TauCeti.rightCointegrals k H).subtype).codRestrict
      (TauCeti.leftCointegrals k H) fun φ ↦ (TauCeti.mem_leftCointegrals _).mpr <|
        (isLeftCointegral_comp_antipode_iff hS φ.1).mpr ((TauCeti.mem_rightCointegrals _).mp φ.2))
    (((LinearMap.lcomp k k S_equiv.symm.toLinearMap).comp
      (TauCeti.leftCointegrals k H).subtype).codRestrict (TauCeti.rightCointegrals k H)
      fun ψ ↦ (TauCeti.mem_rightCointegrals _).mpr <|
        (isLeftCointegral_comp_antipode_iff hS (ψ.1 ∘ₗ S_equiv.symm.toLinearMap)).mp <| by
          have hcomp : (ψ.1 ∘ₗ S_equiv.symm.toLinearMap) ∘ₗ antipode k = ψ.1 :=
            LinearMap.ext fun x ↦ congrArg ψ.1 (S_equiv.symm_apply_apply x)
          rw [hcomp]; exact (TauCeti.mem_leftCointegrals _).mp ψ.2)
    (LinearMap.ext fun ψ ↦ Subtype.ext <| LinearMap.ext fun x ↦
      congrArg ψ.1 (S_equiv.symm_apply_apply x))
    (LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.ext fun x ↦
      congrArg φ.1 (S_equiv.apply_symm_apply x))

/-- Underlying functional of `HopfAlgebra.rightCointegralsEquivLeftCointegrals hS φ`. -/
@[simp, grind =] theorem coe_rightCointegralsEquivLeftCointegrals_apply
    (hS : Function.Bijective (antipode k : H → H)) (φ : TauCeti.rightCointegrals k H) :
    (rightCointegralsEquivLeftCointegrals hS φ : Module.Dual k H) = φ.1 ∘ₗ antipode k := rfl

/-- Underlying functional of `(HopfAlgebra.rightCointegralsEquivLeftCointegrals hS).symm ψ`. -/
@[simp, grind =] theorem coe_rightCointegralsEquivLeftCointegrals_symm_apply
    (hS : Function.Bijective (antipode k : H → H)) (ψ : TauCeti.leftCointegrals k H) :
    ((rightCointegralsEquivLeftCointegrals hS).symm ψ : Module.Dual k H) =
      ψ.1 ∘ₗ (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap := rfl
end AntipodeCointegralBridge

section LarsonSweedler
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
/-- Isomorphism `(DualRightHopfModule k H)^{co H} ≃ₗ[k] TauCeti.rightCointegrals k H`. -/
noncomputable def dualCoinvariantsEquivRightCointegrals :
    TauCeti.Comodule.fixedSubcomodule k H (DualRightHopfModule k H) ≃ₗ[k]
      TauCeti.rightCointegrals k H := LinearEquiv.ofLinearMap
  (((DualRightHopfModule.toDualLinearEquiv k H).toLinearMap ∘ₗ SMulMemClass.subtype
      (TauCeti.Comodule.fixedSubcomodule k H (DualRightHopfModule k H))).codRestrict
    (TauCeti.rightCointegrals k H) fun φ ↦ (TauCeti.mem_rightCointegrals _).mpr <|
      (DualRightHopfModule.mem_fixedSubcomodule_iff_isRightCointegral φ.1).mp φ.2)
    (((DualRightHopfModule.toDualLinearEquiv k H).symm.toLinearMap ∘ₗ
      (TauCeti.rightCointegrals k H).subtype).codRestrict
      (TauCeti.Comodule.fixedSubcomodule k H (DualRightHopfModule k H)).toSubmodule
      fun ψ ↦ TauCeti.Subcomodule.mem_toSubmodule.mpr <|
        (DualRightHopfModule.mem_fixedSubcomodule_iff_isRightCointegral ⟨ψ.1⟩).mpr
          ((TauCeti.mem_rightCointegrals _).mp ψ.2))
    (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)

variable {k H} in
/-- Underlying functional of `HopfAlgebra.dualCoinvariantsEquivRightCointegrals k H φ`. -/
@[simp, grind =] theorem coe_dualCoinvariantsEquivRightCointegrals_apply
    (φ : TauCeti.Comodule.fixedSubcomodule k H (DualRightHopfModule k H)) :
    (dualCoinvariantsEquivRightCointegrals k H φ : Module.Dual k H) = φ.1.toDual := rfl

variable {k H} in
/-- Underlying dual Hopf module element of
`(HopfAlgebra.dualCoinvariantsEquivRightCointegrals k H).symm ψ`. -/
@[simp, grind =] theorem coe_dualCoinvariantsEquivRightCointegrals_symm_apply
    (ψ : TauCeti.rightCointegrals k H) :
    ((dualCoinvariantsEquivRightCointegrals k H).symm ψ : DualRightHopfModule k H) = ⟨ψ.1⟩ := rfl

private lemma finrank_pos_of_hopfAlgebra : 0 < Module.finrank k H := by
  have : Nontrivial H := ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := k) <| by
    simpa only [Bialgebra.counit_one, map_zero] using congrArg (Coalgebra.counit (R := k)) h10⟩⟩
  exact Module.finrank_pos

attribute [local instance] TauCeti.Comodule.cofree Bialgebra.cofreeRightModule
  Bialgebra.cofreeRightIsScalarTower in
/-- **Larson–Sweedler Theorem (right cointegrals)**: `finrank k (rightCointegrals k H) = 1`. -/
theorem finrank_rightCointegrals : Module.finrank k (TauCeti.rightCointegrals k H) = 1 := by
  have : Module.Free k ↥(TauCeti.rightCointegrals k H) :=
    @Module.Free.of_divisionRing k ↥(TauCeti.rightCointegrals k H) _
      (TauCeti.rightCointegrals k H).addCommGroup _
  have hdim := (_root_.TensorProduct.congr (dualCoinvariantsEquivRightCointegrals k H).symm
    (LinearEquiv.refl k H) ≪≫ₗ
    (fundamentalHopfModuleEquiv k H (DualRightHopfModule k H)).toLinearEquiv ≪≫ₗ
    DualRightHopfModule.toDualLinearEquiv k H).finrank_eq
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq] at hdim
  exact Nat.eq_of_mul_eq_mul_right (finrank_pos_of_hopfAlgebra k H) (hdim.trans (one_mul _).symm)

variable {k H} in /-- `H` admits a nonzero right-invariant integral. -/
theorem exists_ne_zero_isRightInvariantIntegral :
    ∃ φ : H →ₗ[k] k, φ.IsRightInvariantIntegral ∧ φ ≠ 0 := by
  have : Nontrivial (TauCeti.rightCointegrals k H) := Module.nontrivial_of_finrank_pos
    (by rw [finrank_rightCointegrals k H]; exact Nat.zero_lt_one)
  obtain ⟨φ, hφ⟩ := exists_ne (0 : TauCeti.rightCointegrals k H)
  exact ⟨φ.1, LinearMap.isRightInvariantIntegral_iff.mpr
    ((TauCeti.isRightCointegral_def φ.1).mp ((TauCeti.mem_rightCointegrals _).mp φ.2)),
    fun h0 ↦ hφ (Subtype.ext h0)⟩

variable {k H} in /-- **Larson–Sweedler Frobenius Theorem**: `H` admits a Frobenius functional. -/
theorem exists_isFrobeniusFunctional : ∃ φ : H →ₗ[k] k, φ.IsFrobeniusFunctional :=
  let ⟨φ, hφ, h0⟩ := exists_ne_zero_isRightInvariantIntegral (k := k) (H := H)
  ⟨φ, hφ.isFrobeniusFunctional h0⟩

/-- **Larson–Sweedler Theorem (left integrals)**: `finrank k (TauCeti.leftIntegral k H) = 1`. -/
theorem finrank_leftIntegral : Module.finrank k (TauCeti.leftIntegral k H) = 1 :=
  let ⟨_, hφ⟩ := exists_isFrobeniusFunctional (k := k) (H := H); hφ.finrank_leftIntegral

/-- **Larson–Sweedler Theorem (right integrals)**: `finrank k (TauCeti.rightIntegral k H) = 1`. -/
theorem finrank_rightIntegral : Module.finrank k (TauCeti.rightIntegral k H) = 1 :=
  let ⟨_, hφ⟩ := exists_isFrobeniusFunctional (k := k) (H := H); hφ.finrank_rightIntegral

variable {k H} in /-- **Larson–Sweedler Antipode Theorem**: `antipode k : H → H` is bijective. -/
theorem bijective_antipode_of_finiteDimensional : Function.Bijective (antipode k : H → H) :=
  let ⟨_, hφ, h0⟩ := exists_ne_zero_isRightInvariantIntegral (k := k) (H := H)
  hφ.antipode_bijective h0

/-- **Larson–Sweedler Theorem (left cointegrals)**: `finrank k (leftCointegrals k H) = 1`. -/
theorem finrank_leftCointegrals : Module.finrank k (TauCeti.leftCointegrals k H) = 1 := by
  rw [← (rightCointegralsEquivLeftCointegrals (bijective_antipode_of_finiteDimensional
    (k := k) (H := H))).finrank_eq, finrank_rightCointegrals]

variable {k H} in /-- `H` admits a nonzero left-invariant integral. -/
theorem exists_ne_zero_isLeftInvariantIntegral :
    ∃ ψ : H →ₗ[k] k, ψ.IsLeftInvariantIntegral ∧ ψ ≠ 0 := by
  have : Nontrivial (TauCeti.leftCointegrals k H) := Module.nontrivial_of_finrank_pos
    (by rw [finrank_leftCointegrals k H]; exact Nat.zero_lt_one)
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : TauCeti.leftCointegrals k H)
  exact ⟨ψ.1, LinearMap.isLeftInvariantIntegral_iff.mpr
    ((TauCeti.isLeftCointegral_def ψ.1).mp ((TauCeti.mem_leftCointegrals _).mp ψ.2)),
    fun h0 ↦ hψ (Subtype.ext h0)⟩
end LarsonSweedler
end HopfAlgebra
