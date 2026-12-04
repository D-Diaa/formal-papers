/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Quandle
public import Mathlib.Basic.Real.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Idempotent Right Quasigroups, Loos Power Recursion, and Group-Indexed Dilations

Foundational algebraic theory of idempotent right quasigroups
(`PaperLib.IdempotentRightQuasigroup`), their homomorphisms (`PaperLib.IrqHom`), isomorphisms
(`PaperLib.IrqEquiv`), opposite/product/trivial/affine constructions, the exact characterization of
quandles via self-distributivity (with a finite `[Nontrivial]` non-quandle witness), Loos's
recursive power operation, group-indexed idempotent right quasigroups (`PaperLib.GroupIrq`), the
ten fundamental identities for approximate sum, difference, and inversion (`asum`, `adif`, `ainv`),
conical constructions from `MulDistribMulAction` and modules, and the non-commutative
three-dimensional Heisenberg group dilation witness (`TauCeti.HeisenbergGroup`).

## Main declarations

- `PaperLib.IdempotentRightQuasigroup`, `PaperLib.IdempotentRightQuasigroup.irqActEquiv`,
  `PaperLib.IdempotentRightQuasigroup.irqAct_left_cancel`,
  `PaperLib.IdempotentRightQuasigroup.irqInvAct_left_cancel`,
  `PaperLib.IdempotentRightQuasigroup.irqAct_eq_iff`,
  `PaperLib.IdempotentRightQuasigroup.irqInvAct_eq_iff`: idempotent right quasigroups, induced
  action equivalences, and left cancellation laws.
- `PaperLib.IrqHom`, `PaperLib.IrqHom.map_irqInvAct`, `PaperLib.IrqEquiv`,
  `PaperLib.IrqEquiv.ofBijective`, `PaperLib.IrqEquiv.instGroup`, `PaperLib.IrqOpp`,
  `PaperLib.Prod.instIdempotentRightQuasigroup`, `PaperLib.Pi.instIdempotentRightQuasigroup`,
  `PaperLib.IrqTrivial`, `PaperLib.IdempotentRightQuasigroup.ofAffine`: morphisms with automatic
  inverse preservation, equivalences, automorphism groups, opposite, product, trivial, and affine
  module constructions.
- `PaperLib.Quandle.toIdempotentRightQuasigroup`,
  `PaperLib.IdempotentRightQuasigroup.IsSelfDistrib`,
  `PaperLib.IdempotentRightQuasigroup.IsQuandle`, `PaperLib.IdempotentRightQuasigroup.toQuandle`,
  `PaperLib.IdempotentRightQuasigroup.isQuandle_iff_selfDistrib`,
  `PaperLib.IdempotentRightQuasigroup.NonQuandleFin3`,
  `PaperLib.IdempotentRightQuasigroup.loosIter`,
  `PaperLib.IdempotentRightQuasigroup.loosIter_add_two`,
  `PaperLib.IdempotentRightQuasigroup.irqAct_loosIter`: quandle bridge, self-distributivity
  characterization, `[Nontrivial]` three-element non-quandle witness, and Loos's power recursion.
- `PaperLib.GroupIrq`, `PaperLib.GroupIrq.toIdempotentRightQuasigroup`,
  `PaperLib.GroupIrq.invDil_inv`, `PaperLib.GroupIrq.invDil_mul`, `PaperLib.GroupIrq.dilEquiv`,
  `PaperLib.GroupIrq.asum`, `PaperLib.GroupIrq.adif`, `PaperLib.GroupIrq.ainv`,
  `PaperLib.GroupIrq.asum_adif`, `PaperLib.GroupIrq.adif_asum`,
  `PaperLib.GroupIrq.asum_dil_ainv`, `PaperLib.GroupIrq.asum_assoc`,
  `PaperLib.GroupIrq.ainv_dil_ainv`, `PaperLib.GroupIrq.asum_self_left`,
  `PaperLib.GroupIrq.asum_self_right`, `PaperLib.GroupIrq.dil_asum`, `PaperLib.GroupIrq.dil_ainv`,
  `PaperLib.GroupIrq.invDil_dil_dil`: group-indexed idempotent right quasigroups and the ten
  approximate operation identities.
- `PaperLib.GroupIrq.ofMulDistribMulAction`, `PaperLib.GroupIrq.ofModule`,
  `PaperLib.GroupIrq.instMulDistribMulActionUnitsHeisenbergGroup`,
  `PaperLib.GroupIrq.instGroupIrqUnitsHeisenbergGroup`,
  `PaperLib.GroupIrq.heisenbergGroup_asum_one_ne_comm`,
  `PaperLib.GroupIrq.heisenbergGroup_asum_one_mk0_ne_comm`: conical constructions and
  non-commutativity of the approximate sum on `TauCeti.HeisenbergGroup`.
-/

public section

open scoped Quandles

namespace PaperLib

/-! ### Idempotent Right Quasigroups and Cancellation API -/

/-- An **idempotent right quasigroup** structure on a type `X`, written in left-indexed action
notation `irqAct e x` (corresponding to `x * e` in right-quasigroup notation) and inverse action
`irqInvAct e x` (corresponding to `x / e`), such that every `irqAct e` is a bijection fixing `e`
with two-sided inverse `irqInvAct e`. -/
class IdempotentRightQuasigroup (X : Type*) where
  /-- Forward indexed action `(e, x) ↦ irqAct e x`. -/
  irqAct : X → X → X
  /-- Inverse indexed action `(e, x) ↦ irqInvAct e x`. -/
  irqInvAct : X → X → X
  /-- Idempotence of the forward action: `irqAct x x = x`. -/
  irqAct_self : ∀ x : X, irqAct x x = x
  /-- Idempotence of the inverse action: `irqInvAct x x = x`. -/
  irqInvAct_self : ∀ x : X, irqInvAct x x = x
  /-- Left-inverse cancellation: `irqInvAct x (irqAct x y) = y`. -/
  irqInvAct_irqAct : ∀ x y : X, irqInvAct x (irqAct x y) = y
  /-- Right-inverse cancellation: `irqAct x (irqInvAct x y) = y`. -/
  irqAct_irqInvAct : ∀ x y : X, irqAct x (irqInvAct x y) = y

namespace IdempotentRightQuasigroup

attribute [simp, grind =] irqAct_self irqInvAct_self irqInvAct_irqAct irqAct_irqInvAct

section Basic

variable {X : Type*} [IdempotentRightQuasigroup X]

/-- Bijection `y ↦ irqAct e y` induced by an element `e : X`, with inverse `y ↦ irqInvAct e y`. -/
@[expose] def irqActEquiv (e : X) : X ≃ X where
  toFun := irqAct e
  invFun := irqInvAct e
  left_inv := irqInvAct_irqAct e
  right_inv := irqAct_irqInvAct e

/-- Definitional unfolding of `IdempotentRightQuasigroup.irqActEquiv`. -/
theorem irqActEquiv_def (e : X) :
    irqActEquiv e = ⟨irqAct e, irqInvAct e, irqInvAct_irqAct e, irqAct_irqInvAct e⟩ := rfl
/-- Forward evaluation of `IdempotentRightQuasigroup.irqActEquiv e`. -/
@[simp, grind =] theorem irqActEquiv_apply (e x : X) : irqActEquiv e x = irqAct e x := rfl
/-- Inverse evaluation of `IdempotentRightQuasigroup.irqActEquiv e`. -/
@[simp, grind =] theorem irqActEquiv_symm_apply (e x : X) :
    (irqActEquiv e).symm x = irqInvAct e x := rfl
/-- Left cancellation for `irqAct`: if `irqAct x y = irqAct x z` then `y = z`. -/
theorem irqAct_left_cancel {x y z : X} (h : irqAct x y = irqAct x z) : y = z :=
  (irqActEquiv x).injective h
/-- Left cancellation for `irqInvAct`: if `irqInvAct x y = irqInvAct x z` then `y = z`. -/
theorem irqInvAct_left_cancel {x y z : X} (h : irqInvAct x y = irqInvAct x z) : y = z :=
  (irqActEquiv x).symm.injective h
/-- Cancellation equivalence `irqAct x y = irqAct x z ↔ y = z`. -/
@[simp] theorem irqAct_eq_iff (x : X) {y z : X} : irqAct x y = irqAct x z ↔ y = z :=
  (irqActEquiv x).injective.eq_iff
/-- Cancellation equivalence `irqInvAct x y = irqInvAct x z ↔ y = z`. -/
@[simp] theorem irqInvAct_eq_iff (x : X) {y z : X} : irqInvAct x y = irqInvAct x z ↔ y = z :=
  (irqActEquiv x).symm.injective.eq_iff
/-- Injectivity of `irqAct x`. -/
theorem irqAct_injective (x : X) : Function.Injective (irqAct x) := (irqActEquiv x).injective
/-- Injectivity of `irqInvAct x`. -/
theorem irqInvAct_injective (x : X) : Function.Injective (irqInvAct x) :=
  (irqActEquiv x).symm.injective
/-- Surjectivity of `irqAct x`. -/
theorem irqAct_surjective (x : X) : Function.Surjective (irqAct x) := (irqActEquiv x).surjective
/-- Surjectivity of `irqInvAct x`. -/
theorem irqInvAct_surjective (x : X) : Function.Surjective (irqInvAct x) :=
  (irqActEquiv x).symm.surjective
/-- Bijectivity of `irqAct x`. -/
theorem irqAct_bijective (x : X) : Function.Bijective (irqAct x) := (irqActEquiv x).bijective
/-- Bijectivity of `irqInvAct x`. -/
theorem irqInvAct_bijective (x : X) : Function.Bijective (irqInvAct x) :=
  (irqActEquiv x).symm.bijective
/-- Equivalence `irqAct x y = z ↔ y = irqInvAct x z`. -/
theorem irqAct_eq_iff_eq_irqInvAct {x y z : X} : irqAct x y = z ↔ y = irqInvAct x z :=
  (irqActEquiv x).eq_symm_apply.symm
/-- Equivalence `irqInvAct x y = z ↔ y = irqAct x z`. -/
theorem irqInvAct_eq_iff_eq_irqAct {x y z : X} : irqInvAct x y = z ↔ y = irqAct x z :=
  (irqActEquiv x).symm_apply_eq
/-- Equivalence `y = irqAct x z ↔ irqInvAct x y = z`. -/
theorem eq_irqAct_iff_irqInvAct_eq {x y z : X} : y = irqAct x z ↔ irqInvAct x y = z :=
  (irqActEquiv x).symm_apply_eq.symm
/-- Equivalence `y = irqInvAct x z ↔ irqAct x y = z`. -/
theorem eq_irqInvAct_iff_irqAct_eq {x y z : X} : y = irqInvAct x z ↔ irqAct x y = z :=
  (irqActEquiv x).eq_symm_apply

end Basic

end IdempotentRightQuasigroup

/-! ### Morphisms and Equivalences (`IrqHom` and `IrqEquiv`) -/

/-- Homomorphism between idempotent right quasigroups preserving `irqAct` (and hence automatically
preserving `irqInvAct`). -/
structure IrqHom (X Y : Type*) [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] where
  /-- Underlying function of an idempotent right quasigroup homomorphism. -/
  toFun : X → Y
  /-- Preservation of the forward action `irqAct`. -/
  map_irqAct' : ∀ {x y : X},
    toFun (IdempotentRightQuasigroup.irqAct x y) =
      IdempotentRightQuasigroup.irqAct (toFun x) (toFun y)

namespace IrqHom

open IdempotentRightQuasigroup

/-- Identity homomorphism on an idempotent right quasigroup `X`. -/
@[expose] def id (X : Type*) [IdempotentRightQuasigroup X] : IrqHom X X := ⟨_root_.id, rfl⟩

section Basic

variable {X Y Z W : Type*}
  [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y]
  [IdempotentRightQuasigroup Z] [IdempotentRightQuasigroup W]

/-- `FunLike` instance for `IrqHom`. -/
instance instFunLike : FunLike (IrqHom X Y) X Y where
  coe := toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- The `toFun` field of `f : IrqHom X Y` agrees with function coercion. -/
@[simp] theorem toFun_eq_coe (f : IrqHom X Y) : f.toFun = f := rfl
/-- Two `IrqHom`s are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : IrqHom X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h
/-- Every `IrqHom` preserves `irqAct`. -/
@[simp, grind =] theorem map_irqAct (f : IrqHom X Y) (x y : X) :
    f (irqAct x y) = irqAct (f x) (f y) := f.map_irqAct'

/-- Every `IrqHom` automatically preserves the inverse action `irqInvAct`. -/
@[simp, grind =] theorem map_irqInvAct (f : IrqHom X Y) (x y : X) :
    f (irqInvAct x y) = irqInvAct (f x) (f y) := by
  apply irqAct_left_cancel
  rw [← f.map_irqAct, irqAct_irqInvAct, irqAct_irqInvAct]

/-- `IrqHom.id` inhabits `IrqHom X X`. -/
instance instInhabited : Inhabited (IrqHom X X) := ⟨id X⟩
/-- Definitional unfolding of `IrqHom.id`. -/
theorem id_def : id X = ⟨_root_.id, rfl⟩ := rfl
/-- Evaluation of `IrqHom.id X`. -/
@[simp, grind =] theorem id_apply (x : X) : id X x = x := rfl
/-- Coercion of `IrqHom.id X` to a function is `_root_.id`. -/
@[simp] theorem coe_id : ⇑(id X) = _root_.id := rfl

/-- Composition of idempotent right quasigroup homomorphisms. -/
@[expose] def comp (g : IrqHom Y Z) (f : IrqHom X Y) : IrqHom X Z where
  toFun := g ∘ f
  map_irqAct' := by intro x y; simp

/-- Definitional unfolding of `IrqHom.comp`. -/
theorem comp_def (g : IrqHom Y Z) (f : IrqHom X Y) :
    comp g f = ⟨g ∘ f, by intro x y; simp⟩ := rfl
/-- Evaluation of `g.comp f`. -/
@[simp, grind =] theorem comp_apply (g : IrqHom Y Z) (f : IrqHom X Y) (x : X) :
    comp g f x = g (f x) := rfl
/-- Right identity law for `IrqHom.comp`. -/
@[simp] theorem comp_id (f : IrqHom X Y) : f.comp (id X) = f := by ext x; rfl
/-- Left identity law for `IrqHom.comp`. -/
@[simp] theorem id_comp (f : IrqHom X Y) : (id Y).comp f = f := by ext x; rfl
/-- Associativity of `IrqHom.comp`. -/
theorem comp_assoc (h : IrqHom Z W) (g : IrqHom Y Z) (f : IrqHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end Basic

end IrqHom

/-- Isomorphism between idempotent right quasigroups: a bijection `X ≃ Y` preserving `irqAct`. -/
structure IrqEquiv (X Y : Type*) [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y]
    extends X ≃ Y, IrqHom X Y

/-- Underlying bijection of an `IrqEquiv`. -/
add_decl_doc IrqEquiv.toEquiv
/-- Underlying `IrqHom` of an `IrqEquiv`. -/
add_decl_doc IrqEquiv.toIrqHom

namespace IrqEquiv

open IdempotentRightQuasigroup

/-- Identity isomorphism on an idempotent right quasigroup `X`. -/
@[expose, refl] def refl (X : Type*) [IdempotentRightQuasigroup X] : IrqEquiv X X :=
  { Equiv.refl X with map_irqAct' := rfl }

section Basic

variable {X Y Z W : Type*}
  [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y]
  [IdempotentRightQuasigroup Z] [IdempotentRightQuasigroup W]

/-- `EquivLike` instance for `IrqEquiv`. -/
instance instEquivLike : EquivLike (IrqEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- `e.toEquiv` coincides with coercing `e : IrqEquiv X Y` to `X ≃ Y`. -/
@[simp] theorem toEquiv_eq_coe (e : IrqEquiv X Y) : e.toEquiv = e := rfl
/-- Coercion of `(e : X ≃ Y)` to a function agrees with `e`. -/
@[simp] theorem coe_toEquiv (e : IrqEquiv X Y) : ⇑(e : X ≃ Y) = e := rfl
/-- Coercion of `e.toIrqHom` to a function agrees with `e`. -/
@[simp] theorem coe_toIrqHom (e : IrqEquiv X Y) : ⇑e.toIrqHom = e := rfl
/-- The `toFun` field of `e : IrqEquiv X Y` agrees with its function coercion. -/
@[simp] theorem toFun_eq_coe (e : IrqEquiv X Y) : e.toFun = e := rfl
/-- Two `IrqEquiv`s are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : IrqEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Every `IrqEquiv` preserves `irqAct`. -/
@[simp, grind =] theorem map_irqAct (e : IrqEquiv X Y) (x y : X) :
    e (irqAct x y) = irqAct (e x) (e y) := e.map_irqAct'
/-- Every `IrqEquiv` preserves `irqInvAct`. -/
@[simp, grind =] theorem map_irqInvAct (e : IrqEquiv X Y) (x y : X) :
    e (irqInvAct x y) = irqInvAct (e x) (e y) := e.toIrqHom.map_irqInvAct x y
/-- Bijectivity of an `IrqEquiv`. -/
protected theorem bijective (e : IrqEquiv X Y) : Function.Bijective e := EquivLike.bijective e
/-- Injectivity of an `IrqEquiv`. -/
protected theorem injective (e : IrqEquiv X Y) : Function.Injective e := EquivLike.injective e
/-- Surjectivity of an `IrqEquiv`. -/
protected theorem surjective (e : IrqEquiv X Y) : Function.Surjective e := EquivLike.surjective e

/-- `IrqEquiv.refl X` inhabits `IrqEquiv X X`. -/
instance instInhabited : Inhabited (IrqEquiv X X) := ⟨refl X⟩
/-- Evaluation of `IrqEquiv.refl X`. -/
@[simp, grind =] theorem refl_apply (x : X) : refl X x = x := rfl
/-- Coercion of `IrqEquiv.refl X` to a function is `_root_.id`. -/
@[simp] theorem coe_refl : ⇑(refl X) = _root_.id := rfl
/-- Underlying `IrqHom` of `IrqEquiv.refl X` is `IrqHom.id X`. -/
@[simp] theorem toIrqHom_refl : (refl X).toIrqHom = IrqHom.id X := rfl

/-- Inverse isomorphism of an `IrqEquiv`. -/
@[expose, symm] def symm (e : IrqEquiv X Y) : IrqEquiv Y X :=
  { e.toEquiv.symm with
    map_irqAct' := fun {u v} ↦ e.injective <| by
      change e (e.invFun (irqAct u v)) = e (irqAct (e.invFun u) (e.invFun v))
      rw [e.map_irqAct]
      exact (e.right_inv (irqAct u v)).trans
        (congrArg₂ irqAct (e.right_inv u).symm (e.right_inv v).symm) }

/-- Coercion of `(e : X ≃ Y).symm` to a function agrees with `e.symm`. -/
@[simp] theorem coe_toEquiv_symm (e : IrqEquiv X Y) : ⇑(e : X ≃ Y).symm = e.symm := rfl
/-- The `invFun` field of `e : IrqEquiv X Y` agrees with `e.symm`. -/
@[simp] theorem invFun_eq_symm (e : IrqEquiv X Y) : e.invFun = e.symm := rfl
/-- Taking `IrqEquiv.symm` twice recovers `e`. -/
@[simp, grind =] theorem symm_symm (e : IrqEquiv X Y) : e.symm.symm = e := rfl
/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : IrqEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x
/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : IrqEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y
/-- Inverse of `IrqEquiv.refl X` is itself. -/
@[simp] theorem refl_symm : (refl X).symm = refl X := rfl
/-- Characterization of `e.symm x = y` as `x = e y`. -/
theorem symm_apply_eq (e : IrqEquiv X Y) {x : Y} {y : X} : e.symm x = y ↔ x = e y :=
  e.toEquiv.symm_apply_eq
/-- Characterization of `y = e.symm x` as `e y = x`. -/
theorem eq_symm_apply (e : IrqEquiv X Y) {x : Y} {y : X} : y = e.symm x ↔ e y = x :=
  e.toEquiv.eq_symm_apply

/-- Composition of `IrqEquiv`s in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose, trans] def trans (e₁ : IrqEquiv X Y) (e₂ : IrqEquiv Y Z) : IrqEquiv X Z :=
  { e₁.toEquiv.trans e₂.toEquiv with map_irqAct' := by simp }

/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : IrqEquiv X Y) (e₂ : IrqEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl
/-- Function coercion of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : IrqEquiv X Y) (e₂ : IrqEquiv Y Z) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl
/-- Underlying `IrqHom` of `e₁.trans e₂`. -/
@[simp] theorem toIrqHom_trans (e₁ : IrqEquiv X Y) (e₂ : IrqEquiv Y Z) :
    (e₁.trans e₂).toIrqHom = e₂.toIrqHom.comp e₁.toIrqHom := rfl
/-- Evaluation of `(e₁.trans e₂).symm`. -/
@[simp] theorem symm_trans_apply (e₁ : IrqEquiv X Y) (e₂ : IrqEquiv Y Z) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl
/-- Right identity law for `IrqEquiv.trans`. -/
@[simp, grind =] theorem trans_refl (e : IrqEquiv X Y) : e.trans (refl Y) = e := by ext x; rfl
/-- Left identity law for `IrqEquiv.trans`. -/
@[simp, grind =] theorem refl_trans (e : IrqEquiv X Y) : (refl X).trans e = e := by ext x; rfl
/-- Associativity of `IrqEquiv.trans`. -/
theorem trans_assoc (e₁ : IrqEquiv X Y) (e₂ : IrqEquiv Y Z) (e₃ : IrqEquiv Z W) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl
/-- Composing `e.symm` followed by `e` yields `IrqEquiv.refl Y`. -/
@[simp, grind =] theorem symm_trans_self (e : IrqEquiv X Y) : e.symm.trans e = refl Y := by
  ext x; simp
/-- Composing `e` followed by `e.symm` yields `IrqEquiv.refl X`. -/
@[simp, grind =] theorem self_trans_symm (e : IrqEquiv X Y) : e.trans e.symm = refl X := by
  ext x; simp

/-- Every bijective `IrqHom` upgrades to an `IrqEquiv`. -/
@[expose] noncomputable def ofBijective (f : IrqHom X Y)
    (hf : Function.Bijective f) : IrqEquiv X Y :=
  { Equiv.ofBijective f hf with map_irqAct' := fun {x y} ↦ f.map_irqAct x y }

/-- Evaluation of `IrqEquiv.ofBijective f hf`. -/
@[simp, grind =] theorem ofBijective_apply (f : IrqHom X Y) (hf : Function.Bijective f) (x : X) :
    ofBijective f hf x = f x := rfl
/-- Function coercion of `IrqEquiv.ofBijective f hf` agrees with `f`. -/
@[simp] theorem coe_ofBijective (f : IrqHom X Y) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl
/-- Underlying `IrqHom` of `IrqEquiv.ofBijective f hf` is `f`. -/
@[simp] theorem toIrqHom_ofBijective (f : IrqHom X Y) (hf : Function.Bijective f) :
    (ofBijective f hf).toIrqHom = f := by ext x; rfl

end Basic

section AutGroup

variable {X : Type*} [IdempotentRightQuasigroup X]

/-- Automorphism group structure on `IrqEquiv X X` under composition (`(e₁ * e₂) x = e₁ (e₂ x)`). -/
instance instGroup : Group (IrqEquiv X X) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl X
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := self_trans_symm

/-- Evaluation of the identity automorphism `1 : IrqEquiv X X`. -/
@[simp, grind =] theorem one_apply (x : X) : (1 : IrqEquiv X X) x = x := rfl
/-- Evaluation of a product `e₁ * e₂` in `IrqEquiv X X`. -/
@[simp, grind =] theorem mul_apply (e₁ e₂ : IrqEquiv X X) (x : X) : (e₁ * e₂) x = e₁ (e₂ x) := rfl
/-- Group inversion in `IrqEquiv X X` coincides with `IrqEquiv.symm`. -/
theorem inv_eq_symm (e : IrqEquiv X X) : e⁻¹ = e.symm := rfl
/-- Evaluation of `e⁻¹` in `IrqEquiv X X`. -/
@[simp] theorem inv_apply (e : IrqEquiv X X) (x : X) : e⁻¹ x = e.symm x := rfl

end AutGroup

end IrqEquiv

/-! ### Opposite, Product, Trivial, and Affine Constructions -/

/-- Type wrapper equipping an idempotent right quasigroup `X` with its opposite idempotent right
quasigroup structure, swapping `irqAct` and `irqInvAct`. -/
@[ext] structure IrqOpp (X : Type*) where
  /-- Wraps an element of `X` into `IrqOpp X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace IrqOpp

open IdempotentRightQuasigroup

section Carrier

variable {X : Type*}

/-- Extracting `.val` after `IrqOpp.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl
/-- Wrapping `x.val` via `IrqOpp.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : IrqOpp X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `IrqOpp X` and `X`. -/
@[expose] def equiv : IrqOpp X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `IrqOpp.equiv`. -/
theorem equiv_def : equiv X = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
/-- Evaluation of `IrqOpp.equiv X`. -/
@[simp, grind =] theorem equiv_apply (x : IrqOpp X) : equiv X x = x.val := rfl
/-- Evaluation of `(IrqOpp.equiv X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

instance instNonempty [h : Nonempty X] : Nonempty (IrqOpp X) := h.map ofVal
instance instInhabited [Inhabited X] : Inhabited (IrqOpp X) := ⟨ofVal default⟩
instance instSubsingleton [Subsingleton X] : Subsingleton (IrqOpp X) :=
  (equiv X).injective.subsingleton
instance instNontrivial [Nontrivial X] : Nontrivial (IrqOpp X) :=
  (equiv X).symm.injective.nontrivial
instance instFinite [Finite X] : Finite (IrqOpp X) := Finite.of_equiv X (equiv X).symm
instance instFintype [Fintype X] : Fintype (IrqOpp X) := Fintype.ofEquiv X (equiv X).symm
instance instDecidableEq [DecidableEq X] : DecidableEq (IrqOpp X) := (equiv X).decidableEq

end Carrier

section Irq

variable {X Y : Type*} [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y]

/-- Opposite idempotent right quasigroup structure on `IrqOpp X`, swapping `irqAct` and
`irqInvAct`. -/
instance instIdempotentRightQuasigroup : IdempotentRightQuasigroup (IrqOpp X) where
  irqAct x y := ofVal (irqInvAct x.val y.val)
  irqInvAct x y := ofVal (irqAct x.val y.val)
  irqAct_self x := by ext; simp
  irqInvAct_self x := by ext; simp
  irqInvAct_irqAct x y := by ext; simp
  irqAct_irqInvAct x y := by ext; simp

/-- Forward action on `IrqOpp X` equals the inverse action on `X`. -/
@[simp, grind =] theorem irqAct_eq (x y : IrqOpp X) :
    irqAct x y = ofVal (irqInvAct x.val y.val) := rfl
/-- Inverse action on `IrqOpp X` equals the forward action on `X`. -/
@[simp, grind =] theorem irqInvAct_eq (x y : IrqOpp X) :
    irqInvAct x y = ofVal (irqAct x.val y.val) := rfl

/-- Functoriality of `IrqOpp` on homomorphisms `IrqHom X Y`. -/
@[expose] def map (f : IrqHom X Y) : IrqHom (IrqOpp X) (IrqOpp Y) where
  toFun x := ofVal (f x.val)
  map_irqAct' := by intro x y; ext; simp

/-- Evaluation of `IrqOpp.map f`. -/
@[simp, grind =] theorem map_apply (f : IrqHom X Y) (x : IrqOpp X) : map f x = ofVal (f x.val) :=
  rfl

/-- Functoriality of `IrqOpp` on equivalences `IrqEquiv X Y`. -/
@[expose] def mapEquiv (e : IrqEquiv X Y) : IrqEquiv (IrqOpp X) (IrqOpp Y) :=
  { (equiv X).trans (e.toEquiv.trans (equiv Y).symm) with
    map_irqAct' := by intro x y; ext; simp }

/-- Evaluation of `IrqOpp.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : IrqEquiv X Y) (x : IrqOpp X) :
    mapEquiv e x = ofVal (e x.val) := rfl
/-- Evaluation of `(IrqOpp.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : IrqEquiv X Y) (y : IrqOpp Y) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl

variable (X) in
/-- Double opposite equivalence `IrqOpp (IrqOpp X) ≃ X` as idempotent right quasigroups. -/
@[expose] def oppOppEquiv : IrqEquiv (IrqOpp (IrqOpp X)) X :=
  { (equiv (IrqOpp X)).trans (equiv X) with map_irqAct' := by intro x y; rfl }

/-- Evaluation of `IrqOpp.oppOppEquiv X`. -/
@[simp, grind =] theorem oppOppEquiv_apply (x : IrqOpp (IrqOpp X)) :
    oppOppEquiv X x = x.val.val := rfl

end Irq

end IrqOpp

namespace Prod

open IdempotentRightQuasigroup

/-- Coordinatewise idempotent right quasigroup structure on a binary product `X × Y`. -/
instance instIdempotentRightQuasigroup {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] :
    IdempotentRightQuasigroup (X × Y) where
  irqAct p q := (irqAct p.1 q.1, irqAct p.2 q.2)
  irqInvAct p q := (irqInvAct p.1 q.1, irqInvAct p.2 q.2)
  irqAct_self p := Prod.ext (irqAct_self p.1) (irqAct_self p.2)
  irqInvAct_self p := Prod.ext (irqInvAct_self p.1) (irqInvAct_self p.2)
  irqInvAct_irqAct p q := Prod.ext (irqInvAct_irqAct p.1 q.1) (irqInvAct_irqAct p.2 q.2)
  irqAct_irqInvAct p q := Prod.ext (irqAct_irqInvAct p.1 q.1) (irqAct_irqInvAct p.2 q.2)

/-- First coordinate of `irqAct p q` in `X × Y`. -/
@[simp, grind =] theorem fst_irqAct {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] (p q : X × Y) :
    (irqAct p q).1 = irqAct p.1 q.1 := rfl
/-- Second coordinate of `irqAct p q` in `X × Y`. -/
@[simp, grind =] theorem snd_irqAct {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] (p q : X × Y) :
    (irqAct p q).2 = irqAct p.2 q.2 := rfl
/-- First coordinate of `irqInvAct p q` in `X × Y`. -/
@[simp, grind =] theorem fst_irqInvAct {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] (p q : X × Y) :
    (irqInvAct p q).1 = irqInvAct p.1 q.1 := rfl
/-- Second coordinate of `irqInvAct p q` in `X × Y`. -/
@[simp, grind =] theorem snd_irqInvAct {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] (p q : X × Y) :
    (irqInvAct p q).2 = irqInvAct p.2 q.2 := rfl

end Prod

namespace Pi

open IdempotentRightQuasigroup

/-- Coordinatewise idempotent right quasigroup structure on an indexed product `∀ i, X i`. -/
instance instIdempotentRightQuasigroup {ι : Type*} {X : ι → Type*}
    [∀ i, IdempotentRightQuasigroup (X i)] : IdempotentRightQuasigroup (∀ i, X i) where
  irqAct f g i := irqAct (f i) (g i)
  irqInvAct f g i := irqInvAct (f i) (g i)
  irqAct_self f := funext fun i ↦ irqAct_self (f i)
  irqInvAct_self f := funext fun i ↦ irqInvAct_self (f i)
  irqInvAct_irqAct f g := funext fun i ↦ irqInvAct_irqAct (f i) (g i)
  irqAct_irqInvAct f g := funext fun i ↦ irqAct_irqInvAct (f i) (g i)

/-- Coordinate evaluation of `irqAct f g` in `∀ i, X i`. -/
@[simp, grind =] theorem irqAct_apply {ι : Type*} {X : ι → Type*}
    [∀ i, IdempotentRightQuasigroup (X i)] (f g : ∀ i, X i) (i : ι) :
    irqAct f g i = irqAct (f i) (g i) := rfl
/-- Coordinate evaluation of `irqInvAct f g` in `∀ i, X i`. -/
@[simp, grind =] theorem irqInvAct_apply {ι : Type*} {X : ι → Type*}
    [∀ i, IdempotentRightQuasigroup (X i)] (f g : ∀ i, X i) (i : ι) :
    irqInvAct f g i = irqInvAct (f i) (g i) := rfl

end Pi

namespace IrqHom

open IdempotentRightQuasigroup

/-- First projection `X × Y → X` as an `IrqHom`. -/
@[expose] def fst (X Y : Type*) [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] :
    IrqHom (X × Y) X := ⟨Prod.fst, rfl⟩
/-- Second projection `X × Y → Y` as an `IrqHom`. -/
@[expose] def snd (X Y : Type*) [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] :
    IrqHom (X × Y) Y := ⟨Prod.snd, rfl⟩
/-- Evaluation of `IrqHom.fst X Y`. -/
@[simp, grind =] theorem fst_apply {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] (p : X × Y) :
    fst X Y p = p.1 := rfl
/-- Evaluation of `IrqHom.snd X Y`. -/
@[simp, grind =] theorem snd_apply {X Y : Type*}
    [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y] (p : X × Y) :
    snd X Y p = p.2 := rfl

/-- Pairing of two `IrqHom`s into a product `Z → X × Y`. -/
@[expose] def prod {Z X Y : Type*}
    [IdempotentRightQuasigroup Z] [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y]
    (f : IrqHom Z X) (g : IrqHom Z Y) : IrqHom Z (X × Y) :=
  ⟨fun z ↦ (f z, g z), by intro x y; exact Prod.ext (f.map_irqAct x y) (g.map_irqAct x y)⟩

/-- Evaluation of `f.prod g`. -/
@[simp, grind =] theorem prod_apply {Z X Y : Type*}
    [IdempotentRightQuasigroup Z] [IdempotentRightQuasigroup X] [IdempotentRightQuasigroup Y]
    (f : IrqHom Z X) (g : IrqHom Z Y) (z : Z) : f.prod g z = (f z, g z) := rfl

end IrqHom

/-- Type wrapper equipping any type `X` with the trivial idempotent right quasigroup structure
`irqAct x y = y` and `irqInvAct x y = y`. -/
@[ext] structure IrqTrivial (X : Type*) where
  /-- Wraps an element of `X` into `IrqTrivial X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace IrqTrivial

open IdempotentRightQuasigroup

section Carrier

variable {X Y Z : Type*}

/-- Extracting `.val` after `IrqTrivial.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl
/-- Wrapping `x.val` via `IrqTrivial.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : IrqTrivial X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `IrqTrivial X` and `X`. -/
@[expose] def equiv : IrqTrivial X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `IrqTrivial.equiv`. -/
theorem equiv_def : equiv X = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
/-- Evaluation of `IrqTrivial.equiv X`. -/
@[simp, grind =] theorem equiv_apply (x : IrqTrivial X) : equiv X x = x.val := rfl
/-- Evaluation of `(IrqTrivial.equiv X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

instance instNonempty [h : Nonempty X] : Nonempty (IrqTrivial X) := h.map ofVal
instance instInhabited [Inhabited X] : Inhabited (IrqTrivial X) := ⟨ofVal default⟩
instance instSubsingleton [Subsingleton X] : Subsingleton (IrqTrivial X) :=
  (equiv X).injective.subsingleton
instance instNontrivial [Nontrivial X] : Nontrivial (IrqTrivial X) :=
  (equiv X).symm.injective.nontrivial
instance instFinite [Finite X] : Finite (IrqTrivial X) := Finite.of_equiv X (equiv X).symm
instance instFintype [Fintype X] : Fintype (IrqTrivial X) := Fintype.ofEquiv X (equiv X).symm
instance instDecidableEq [DecidableEq X] : DecidableEq (IrqTrivial X) := (equiv X).decidableEq

/-- Trivial idempotent right quasigroup structure on `IrqTrivial X`. -/
instance instIdempotentRightQuasigroup : IdempotentRightQuasigroup (IrqTrivial X) where
  irqAct _ y := y
  irqInvAct _ y := y
  irqAct_self _ := rfl
  irqInvAct_self _ := rfl
  irqInvAct_irqAct _ _ := rfl
  irqAct_irqInvAct _ _ := rfl

/-- Forward action on `IrqTrivial X` is projection `irqAct x y = y`. -/
@[simp, grind =] theorem irqAct_eq (x y : IrqTrivial X) : irqAct x y = y := rfl
/-- Inverse action on `IrqTrivial X` is projection `irqInvAct x y = y`. -/
@[simp, grind =] theorem irqInvAct_eq (x y : IrqTrivial X) : irqInvAct x y = y := rfl

/-- Every function `f : X → Y` induces a homomorphism `IrqTrivial X → IrqTrivial Y`. -/
@[expose] def map (f : X → Y) : IrqHom (IrqTrivial X) (IrqTrivial Y) :=
  ⟨fun x ↦ ofVal (f x.val), rfl⟩
/-- Evaluation of `IrqTrivial.map f`. -/
@[simp, grind =] theorem map_apply (f : X → Y) (x : IrqTrivial X) :
    map f x = ofVal (f x.val) := rfl

/-- Every equivalence `e : X ≃ Y` induces an isomorphism `IrqTrivial X ≃ IrqTrivial Y`. -/
@[expose] def mapEquiv (e : X ≃ Y) : IrqEquiv (IrqTrivial X) (IrqTrivial Y) :=
  { (equiv X).trans (e.trans (equiv Y).symm) with map_irqAct' := rfl }

/-- Evaluation of `IrqTrivial.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : X ≃ Y) (x : IrqTrivial X) :
    mapEquiv e x = ofVal (e x.val) := rfl
/-- Evaluation of `(IrqTrivial.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : X ≃ Y) (y : IrqTrivial Y) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl

end Carrier

end IrqTrivial

namespace IdempotentRightQuasigroup

section Affine

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- Affine idempotent right quasigroup structure on an `R`-module `X` induced by a unit
`u : Rˣ`, with `irqAct e x = (1 - (u : R)) • e + (u : R) • x` and
`irqInvAct e x = (1 - ((u⁻¹ : Rˣ) : R)) • e + ((u⁻¹ : Rˣ) : R) • x`. -/
@[expose, instance_reducible]
def ofAffine (u : Rˣ) : IdempotentRightQuasigroup X where
  irqAct e x := (1 - (u : R)) • e + (u : R) • x
  irqInvAct e x := (1 - ((u⁻¹ : Rˣ) : R)) • e + ((u⁻¹ : Rˣ) : R) • x
  irqAct_self e := by rw [← add_smul, sub_add_cancel, one_smul]
  irqInvAct_self e := by rw [← add_smul, sub_add_cancel, one_smul]
  irqInvAct_irqAct e x := by
    simp only [smul_add, smul_smul, ← add_assoc]
    have h1 : (1 - ((u⁻¹ : Rˣ) : R)) + ((u⁻¹ : Rˣ) : R) * (1 - (u : R)) = 0 := by
      rw [mul_sub, mul_one, Units.inv_mul]; ring
    rw [← add_smul, h1, zero_smul, zero_add, Units.inv_mul, one_smul]
  irqAct_irqInvAct e x := by
    simp only [smul_add, smul_smul, ← add_assoc]
    have h1 : (1 - (u : R)) + (u : R) * (1 - ((u⁻¹ : Rˣ) : R)) = 0 := by
      rw [mul_sub, mul_one, Units.mul_inv]; ring
    rw [← add_smul, h1, zero_smul, zero_add, Units.mul_inv, one_smul]

/-- Forward action formula for `IdempotentRightQuasigroup.ofAffine u`. -/
theorem ofAffine_irqAct (u : Rˣ) (e x : X) :
    (ofAffine (X := X) u).irqAct e x = (1 - (u : R)) • e + (u : R) • x := rfl

/-- Inverse action formula for `IdempotentRightQuasigroup.ofAffine u`. -/
theorem ofAffine_irqInvAct (u : Rˣ) (e x : X) :
    (ofAffine (X := X) u).irqInvAct e x =
      (1 - ((u⁻¹ : Rˣ) : R)) • e + ((u⁻¹ : Rˣ) : R) • x := rfl

/-- The affine idempotent right quasigroup `ofAffine u` is self-distributive. -/
theorem ofAffine_selfDistrib (u : Rˣ) (x y z : X) :
    let _ := ofAffine (X := X) u
    irqAct x (irqAct y z) = irqAct (irqAct x y) (irqAct x z) := by
  dsimp only [ofAffine_irqAct]
  simp only [smul_add, smul_smul]
  have h1 : (1 - (u : R)) • x =
      ((1 - (u : R)) * (1 - (u : R))) • x + ((u : R) * (1 - (u : R))) • x := by
    rw [← add_smul]
    congr 1
    ring
  have h2 : ((u : R) * (1 - (u : R))) • y = ((1 - (u : R)) * (u : R)) • y := by rw [mul_comm]
  rw [h1, h2]
  abel

end Affine

end IdempotentRightQuasigroup

/-! ### Quandle Bridge, Non-Quandle Witness, and Loos Power Recursion -/

namespace Quandle

/-- Every `Quandle Q` induces an `IdempotentRightQuasigroup Q` via `irqAct := (· ◃ ·)` and
`irqInvAct := (· ◃⁻¹ ·)`. -/
@[expose, instance_reducible]
def toIdempotentRightQuasigroup {Q : Type*} [Quandle Q] : IdempotentRightQuasigroup Q where
  irqAct := Shelf.act
  irqInvAct := Rack.invAct
  irqAct_self _ := Quandle.fix
  irqInvAct_self _ := Quandle.fix_inv
  irqInvAct_irqAct := Rack.invAct_act_eq
  irqAct_irqInvAct := Rack.act_invAct_eq

/-- Forward action of `Quandle.toIdempotentRightQuasigroup` is `Shelf.act`. -/
theorem toIdempotentRightQuasigroup_irqAct {Q : Type*} [Quandle Q] (x y : Q) :
    (toIdempotentRightQuasigroup (Q := Q)).irqAct x y = x ◃ y := rfl

/-- Inverse action of `Quandle.toIdempotentRightQuasigroup` is `Rack.invAct`. -/
theorem toIdempotentRightQuasigroup_irqInvAct {Q : Type*} [Quandle Q] (x y : Q) :
    (toIdempotentRightQuasigroup (Q := Q)).irqInvAct x y = x ◃⁻¹ y := rfl

end Quandle

namespace IdempotentRightQuasigroup

/-- Self-distributivity predicate on an idempotent right quasigroup `X`. -/
@[expose] def IsSelfDistrib (X : Type*) [IdempotentRightQuasigroup X] : Prop :=
  ∀ x y z : X, irqAct x (irqAct y z) = irqAct (irqAct x y) (irqAct x z)

/-- Definitional unfolding of `IdempotentRightQuasigroup.IsSelfDistrib`. -/
theorem isSelfDistrib_def (X : Type*) [IdempotentRightQuasigroup X] :
    IsSelfDistrib X = (∀ x y z : X, irqAct x (irqAct y z) = irqAct (irqAct x y) (irqAct x z)) :=
  rfl
/-- Characterization of `IdempotentRightQuasigroup.IsSelfDistrib X`. -/
@[grind =] theorem isSelfDistrib_iff (X : Type*) [IdempotentRightQuasigroup X] :
    IsSelfDistrib X ↔ ∀ x y z : X, irqAct x (irqAct y z) = irqAct (irqAct x y) (irqAct x z) :=
  Iff.rfl

/-- Predicate expressing that the operations `(irqAct, irqInvAct)` of an idempotent right
quasigroup `X` form a `Quandle X` structure. -/
@[expose] def IsQuandle (X : Type*) [IdempotentRightQuasigroup X] : Prop :=
  ∃ q : Quandle X,
    (∀ x y : X, @Shelf.act X q.toShelf x y = irqAct x y) ∧
      (∀ x y : X, @Rack.invAct X q.toRack x y = irqInvAct x y)

/-- Definitional unfolding of `IdempotentRightQuasigroup.IsQuandle`. -/
theorem isQuandle_def (X : Type*) [IdempotentRightQuasigroup X] :
    IsQuandle X =
      (∃ q : Quandle X,
        (∀ x y : X, @Shelf.act X q.toShelf x y = irqAct x y) ∧
          (∀ x y : X, @Rack.invAct X q.toRack x y = irqInvAct x y)) := rfl

section QuandleCharacterization

variable {X : Type*} [IdempotentRightQuasigroup X]

/-- Construct a `Quandle X` from an `IdempotentRightQuasigroup X` satisfying `IsSelfDistrib X`. -/
@[expose, instance_reducible]
def toQuandle (h : IsSelfDistrib X) : Quandle X where
  act := irqAct
  self_distrib := h _ _ _
  invAct := irqInvAct
  left_inv := irqInvAct_irqAct
  right_inv := irqAct_irqInvAct
  fix := irqAct_self _

/-- Forward action of `IdempotentRightQuasigroup.toQuandle` is `irqAct`. -/
@[simp, grind =] theorem toQuandle_act (h : IsSelfDistrib X) (x y : X) :
    @Shelf.act X (toQuandle h).toShelf x y = irqAct x y := rfl
/-- Inverse action of `IdempotentRightQuasigroup.toQuandle` is `irqInvAct`. -/
@[simp, grind =] theorem toQuandle_invAct (h : IsSelfDistrib X) (x y : X) :
    @Rack.invAct X (toQuandle h).toRack x y = irqInvAct x y := rfl

/-- An idempotent right quasigroup is a quandle if and only if it is self-distributive. -/
theorem isQuandle_iff_selfDistrib : IsQuandle X ↔ IsSelfDistrib X := by
  refine ⟨fun ⟨q, hact, _⟩ x y z ↦ ?_, fun h ↦ ⟨toQuandle h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  simp only [← hact]
  exact @Shelf.self_distrib X q.toShelf x y z

end QuandleCharacterization

/-- `Quandle.toIdempotentRightQuasigroup` is always self-distributive. -/
theorem isSelfDistrib_of_quandle (Q : Type*) [Quandle Q] :
    let _ := Quandle.toIdempotentRightQuasigroup (Q := Q)
    IsSelfDistrib Q :=
  fun x y z ↦ Shelf.self_distrib (x := x) (y := y) (z := z)

/-- `IdempotentRightQuasigroup.ofAffine u` is self-distributive for every unit `u : Rˣ`. -/
theorem isSelfDistrib_ofAffine {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (u : Rˣ) :
    let _ := ofAffine (X := X) u
    IsSelfDistrib X :=
  fun x y z ↦ ofAffine_selfDistrib u x y z

/-- Explicit three-element carrier equipped with an involutory idempotent right quasigroup
table that fails self-distributivity (hence is not a quandle):
`L_0 = id`, `L_1 = (0 2)`, `L_2 = (0 1)`. -/
@[ext] structure NonQuandleFin3 where
  /-- Wraps a `Fin 3` residue into `NonQuandleFin3`. -/
  ofFin ::
  /-- Extracts the underlying `Fin 3` coordinate. -/
  val : Fin 3
  deriving DecidableEq

namespace NonQuandleFin3

/-- Bijection between `NonQuandleFin3` and `Fin 3`. -/
@[expose] def equiv : NonQuandleFin3 ≃ Fin 3 := ⟨val, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `NonQuandleFin3` is nontrivial (`ofFin 0 ≠ ofFin 1`). -/
instance instNontrivial : Nontrivial NonQuandleFin3 := equiv.symm.injective.nontrivial
/-- `NonQuandleFin3` is finite of cardinality `3`. -/
instance instFintype : Fintype NonQuandleFin3 := Fintype.ofEquiv (Fin 3) equiv.symm

/-- Raw binary table on `Fin 3` with `L_0 = id`, `L_1 = (0 2)`, and `L_2 = (0 1)`. -/
@[expose] def rawAct (x y : Fin 3) : Fin 3 :=
  match x, y with
  | 0, y => y
  | 1, 0 => 2
  | 1, 1 => 1
  | 1, 2 => 0
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 2

/-- Involutory idempotent right quasigroup instance on `NonQuandleFin3`. -/
instance instIdempotentRightQuasigroup : IdempotentRightQuasigroup NonQuandleFin3 where
  irqAct x y := ofFin (rawAct x.val y.val)
  irqInvAct x y := ofFin (rawAct x.val y.val)
  irqAct_self x := by rcases x with ⟨x⟩; ext; fin_cases x <;> rfl
  irqInvAct_self x := by rcases x with ⟨x⟩; ext; fin_cases x <;> rfl
  irqInvAct_irqAct x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; ext; fin_cases x <;> fin_cases y <;> rfl
  irqAct_irqInvAct x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; ext; fin_cases x <;> fin_cases y <;> rfl

/-- `NonQuandleFin3` is involutory (`irqAct = irqInvAct`). -/
theorem irqAct_eq_irqInvAct (x y : NonQuandleFin3) : irqAct x y = irqInvAct x y := rfl

/-- `NonQuandleFin3` fails self-distributivity at `(1, 2, 0)`. -/
theorem not_isSelfDistrib : ¬ IsSelfDistrib NonQuandleFin3 := by
  intro h
  have h120 := h (ofFin 1) (ofFin 2) (ofFin 0)
  have hne : (1 : Fin 3) ≠ 2 := by decide
  exact hne (congrArg val h120)

/-- `NonQuandleFin3` is not a quandle. -/
theorem not_isQuandle : ¬ IsQuandle NonQuandleFin3 := by
  rw [isQuandle_iff_selfDistrib]
  exact not_isSelfDistrib

end NonQuandleFin3

/-- There exists a `[Nontrivial]` idempotent right quasigroup that is not a quandle. -/
theorem exists_nontrivial_not_isQuandle :
    ∃ (X : Type) (_ : Nontrivial X) (_ : IdempotentRightQuasigroup X), ¬ IsQuandle X :=
  ⟨NonQuandleFin3, inferInstance, inferInstance, NonQuandleFin3.not_isQuandle⟩

section Loos

variable {X : Type*} [IdempotentRightQuasigroup X]

/-- Loos's recursive power operation based at `e : X`:
`loosIter 0 e x = e` and `loosIter (n + 1) e x = loosIter n x (irqAct x e)`. -/
@[expose] def loosIter : ℕ → X → X → X
  | 0, e, _ => e
  | n + 1, e, x => loosIter n x (irqAct x e)

/-- Base case `loosIter 0 e x = e`. -/
@[simp, grind =] theorem loosIter_zero (e x : X) : loosIter 0 e x = e := rfl
/-- Inductive step `loosIter (n + 1) e x = loosIter n x (irqAct x e)`. -/
@[simp, grind =] theorem loosIter_succ (n : ℕ) (e x : X) :
    loosIter (n + 1) e x = loosIter n x (irqAct x e) := rfl
/-- First power `loosIter 1 e x = x`. -/
@[simp, grind =] theorem loosIter_one (e x : X) : loosIter 1 e x = x := rfl
/-- Second power `loosIter 2 e x = irqAct x e`. -/
theorem loosIter_two (e x : X) : loosIter 2 e x = irqAct x e := rfl

/-- Loos two-step recursion identity: in any self-distributive idempotent right quasigroup
(and in particular when `irqAct = irqInvAct` and `irqAct` is self-distributive),
`loosIter (n + 2) e x = irqAct x (irqAct e (loosIter n e x))`. -/
theorem loosIter_add_two (h : IsSelfDistrib X) (n : ℕ) (e x : X) :
    loosIter (n + 2) e x = irqAct x (irqAct e (loosIter n e x)) := by
  induction n generalizing e x with
  | zero => simp
  | succ n ih =>
    calc loosIter (n + 1 + 2) e x
        = loosIter (n + 2) x (irqAct x e) := rfl
      _ = irqAct (irqAct x e) (irqAct x (loosIter n x (irqAct x e))) := ih x (irqAct x e)
      _ = irqAct x (irqAct e (loosIter (n + 1) e x)) := (h x e (loosIter (n + 1) e x)).symm

/-- Swapped-basepoint reflection formula for `loosIter` in a self-distributive idempotent right
quasigroup: `irqAct x (loosIter n x e) = loosIter (n + 1) e x`. -/
theorem irqAct_loosIter_swap_step (h : IsSelfDistrib X) (n : ℕ) (e x : X) :
    irqAct x (loosIter n x e) = loosIter (n + 1) e x := by
  have pair : ∀ k : ℕ, ∀ a b : X,
      irqAct b (loosIter k b a) = loosIter (k + 1) a b ∧
        irqAct b (loosIter (k + 1) b a) = loosIter (k + 2) a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      exact ⟨by simp, rfl⟩
    | succ k ih =>
      intro a b
      refine ⟨(ih a b).2, ?_⟩
      calc irqAct b (loosIter (k + 2) b a)
          = irqAct b (irqAct a (irqAct b (loosIter k b a))) := by
              rw [loosIter_add_two h k b a]
        _ = irqAct b (irqAct a (loosIter (k + 1) a b)) := by rw [(ih a b).1]
        _ = loosIter (k + 3) a b := (loosIter_add_two h (k + 1) a b).symm
  exact (pair n e x).1

/-- Reflection of `loosIter (n + 1) x e` across `e` in an involutory self-distributive idempotent
right quasigroup (`irqAct = irqInvAct`). -/
theorem irqAct_base_loosIter_swap (h : IsSelfDistrib X)
    (hinv : ∀ a b : X, irqAct a b = irqInvAct a b) (n : ℕ) (e x : X) :
    irqAct e (loosIter (n + 1) x e) = loosIter n e x := by
  have hvol : ∀ a b : X, irqAct a (irqAct a b) = b := fun a b ↦ by
    rw [hinv a (irqAct a b), irqInvAct_irqAct]
  rw [← irqAct_loosIter_swap_step h n x e, hvol]

/-- Mixed Loos power law in an involutory self-distributive idempotent right quasigroup
(`irqAct = irqInvAct`):
`irqAct (loosIter m e x) (loosIter (n + 1) x e) = loosIter (2 * m + n) e x`. -/
theorem irqAct_loosIter_swap (h : IsSelfDistrib X)
    (hinv : ∀ a b : X, irqAct a b = irqInvAct a b) (m n : ℕ) (e x : X) :
    irqAct (loosIter m e x) (loosIter (n + 1) x e) = loosIter (2 * m + n) e x := by
  induction m generalizing n e x with
  | zero => simpa using irqAct_base_loosIter_swap h hinv n e x
  | succ m ih =>
    have hvol : ∀ a b : X, irqAct a (irqAct a b) = b := fun a b ↦ by
      rw [hinv a (irqAct a b), irqInvAct_irqAct]
    have h1 : loosIter (m + 1) e x = irqAct x (loosIter m x e) :=
      (irqAct_loosIter_swap_step h m e x).symm
    have h2 : loosIter (n + 1) x e = irqAct x (loosIter (n + 2) e x) := by
      rw [← irqAct_loosIter_swap_step h (n + 1) e x, hvol]
    calc irqAct (loosIter (m + 1) e x) (loosIter (n + 1) x e)
        = irqAct (irqAct x (loosIter m x e)) (irqAct x (loosIter (n + 2) e x)) := by rw [h1, h2]
      _ = irqAct x (irqAct (loosIter m x e) (loosIter ((n + 1) + 1) e x)) :=
          (h x (loosIter m x e) (loosIter (n + 2) e x)).symm
      _ = irqAct x (loosIter (2 * m + (n + 1)) x e) := by rw [ih (n + 1) x e]
      _ = loosIter (2 * m + (n + 1) + 1) e x := irqAct_loosIter_swap_step h _ e x
      _ = loosIter (2 * (m + 1) + n) e x := by ring_nf

private theorem irqAct_loosIter_le (h : IsSelfDistrib X)
    (hinv : ∀ a b : X, irqAct a b = irqInvAct a b) {m n : ℕ} (hle : n ≤ m) (e x : X) :
    irqAct (loosIter m e x) (loosIter n e x) = loosIter (2 * m - n) e x := by
  induction n generalizing m e x with
  | zero => simpa using irqAct_loosIter_swap h hinv m 0 e x
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hle' : n ≤ m := by omega
      calc irqAct (loosIter (m + 1) e x) (loosIter (n + 1) e x)
          = irqAct (loosIter m x (irqAct x e)) (loosIter n x (irqAct x e)) := rfl
        _ = loosIter (2 * m - n) x (irqAct x e) := ih hle' x (irqAct x e)
        _ = loosIter (2 * (m + 1) - (n + 1)) e x := by
          have hsub : 2 * (m + 1) - (n + 1) = (2 * m - n) + 1 := by omega
          rw [hsub, loosIter_succ]

/-- Loos symmetric-space power law in an involutory self-distributive idempotent right quasigroup
(`irqAct = irqInvAct`): for `n ≤ 2 * m`,
`irqAct (loosIter m e x) (loosIter n e x) = loosIter (2 * m - n) e x`. -/
theorem irqAct_loosIter (h : IsSelfDistrib X)
    (hinv : ∀ a b : X, irqAct a b = irqInvAct a b) {m n : ℕ} (hle : n ≤ 2 * m) (e x : X) :
    irqAct (loosIter m e x) (loosIter n e x) = loosIter (2 * m - n) e x := by
  by_cases hnm : n ≤ m
  · exact irqAct_loosIter_le h hinv hnm e x
  · have hdm : 2 * m - n ≤ m := by omega
    have hvol : ∀ a b : X, irqAct a (irqAct a b) = b := fun a b ↦ by
      rw [hinv a (irqAct a b), irqInvAct_irqAct]
    have hd := irqAct_loosIter_le h hinv hdm e x
    have hback : 2 * m - (2 * m - n) = n := by omega
    rw [hback] at hd
    rw [← hd, hvol]

end Loos

end IdempotentRightQuasigroup

/-! ### Group-Indexed Idempotent Right Quasigroups (`GroupIrq`) and Approximate Operations -/

/-- A **group-indexed idempotent right quasigroup** (dilation structure) over a commutative group
`N`, equipping `X` with indexed bijections `dil a e` and inverse `invDil a e` fixing `e` and
forming a group action in the scale parameter `a : N`. -/
class GroupIrq (N : Type*) (X : Type*) [CommGroup N] where
  /-- Forward dilation `dil a e x` with scale `a : N` and basepoint `e : X`. -/
  dil : N → X → X → X
  /-- Inverse dilation `invDil a e x` with scale `a : N` and basepoint `e : X`. -/
  invDil : N → X → X → X
  /-- Basepoint fixation for `dil`: `dil a x x = x`. -/
  dil_self : ∀ (a : N) (x : X), dil a x x = x
  /-- Basepoint fixation for `invDil`: `invDil a x x = x`. -/
  invDil_self : ∀ (a : N) (x : X), invDil a x x = x
  /-- Left inverse law: `invDil a x (dil a x y) = y`. -/
  invDil_dil : ∀ (a : N) (x y : X), invDil a x (dil a x y) = y
  /-- Right inverse law: `dil a x (invDil a x y) = y`. -/
  dil_invDil : ∀ (a : N) (x y : X), dil a x (invDil a x y) = y
  /-- Unit scale for `dil`: `dil 1 x y = y`. -/
  dil_one : ∀ (x y : X), dil 1 x y = y
  /-- Unit scale for `invDil`: `invDil 1 x y = y`. -/
  invDil_one : ∀ (x y : X), invDil 1 x y = y
  /-- Inverse scale law: `dil a⁻¹ x y = invDil a x y`. -/
  dil_inv : ∀ (a : N) (x y : X), dil a⁻¹ x y = invDil a x y
  /-- Multiplicative scale composition law: `dil (a * b) x y = dil a x (dil b x y)`. -/
  dil_mul : ∀ (a b : N) (x y : X), dil (a * b) x y = dil a x (dil b x y)

namespace GroupIrq

attribute [simp, grind =] dil_self invDil_self invDil_dil dil_invDil dil_one invDil_one dil_inv

section Basic

variable {N X : Type*} [CommGroup N] [GroupIrq N X]

/-- Every scale `a : N` in a `GroupIrq N X` defines an `IdempotentRightQuasigroup X`. -/
@[expose, instance_reducible]
def toIdempotentRightQuasigroup (a : N) : IdempotentRightQuasigroup X where
  irqAct := dil a
  irqInvAct := invDil a
  irqAct_self := dil_self a
  irqInvAct_self := invDil_self a
  irqInvAct_irqAct := invDil_dil a
  irqAct_irqInvAct := dil_invDil a

/-- Forward action of `GroupIrq.toIdempotentRightQuasigroup a` is `dil a`. -/
theorem toIdempotentRightQuasigroup_irqAct (a : N) (x y : X) :
    (toIdempotentRightQuasigroup (N := N) (X := X) a).irqAct x y = dil a x y := rfl

/-- Inverse action of `GroupIrq.toIdempotentRightQuasigroup a` is `invDil a`. -/
theorem toIdempotentRightQuasigroup_irqInvAct (a : N) (x y : X) :
    (toIdempotentRightQuasigroup (N := N) (X := X) a).irqInvAct x y = invDil a x y := rfl

/-- Inverse scale law for `invDil`: `invDil a⁻¹ x y = dil a x y`. -/
@[simp, grind =] theorem invDil_inv (a : N) (x y : X) : invDil a⁻¹ x y = dil a x y := by
  rw [← dil_inv, inv_inv]

/-- Multiplicative scale composition law for `invDil`:
`invDil (a * b) x y = invDil a x (invDil b x y)`. -/
theorem invDil_mul (a b : N) (x y : X) :
    invDil (a * b) x y = invDil a x (invDil b x y) := by
  rw [← dil_inv, mul_inv, dil_mul, dil_inv, dil_inv]

/-- Bijection `y ↦ dil a e y` with inverse `y ↦ invDil a e y`. -/
@[expose] def dilEquiv (a : N) (e : X) : X ≃ X where
  toFun := dil a e
  invFun := invDil a e
  left_inv := invDil_dil a e
  right_inv := dil_invDil a e

/-- Definitional unfolding of `GroupIrq.dilEquiv`. -/
theorem dilEquiv_def (a : N) (e : X) :
    dilEquiv a e = ⟨dil a e, invDil a e, invDil_dil a e, dil_invDil a e⟩ := rfl
/-- Forward evaluation of `GroupIrq.dilEquiv a e`. -/
@[simp, grind =] theorem dilEquiv_apply (a : N) (e x : X) : dilEquiv a e x = dil a e x := rfl
/-- Inverse evaluation of `GroupIrq.dilEquiv a e`. -/
@[simp, grind =] theorem dilEquiv_symm_apply (a : N) (e x : X) :
    (dilEquiv a e).symm x = invDil a e x := rfl
/-- Left cancellation for `dil`: if `dil a x y = dil a x z` then `y = z`. -/
theorem dil_left_cancel {a : N} {x y z : X} (h : dil a x y = dil a x z) : y = z :=
  (dilEquiv a x).injective h
/-- Left cancellation for `invDil`: if `invDil a x y = invDil a x z` then `y = z`. -/
theorem invDil_left_cancel {a : N} {x y z : X} (h : invDil a x y = invDil a x z) : y = z :=
  (dilEquiv a x).symm.injective h
/-- Cancellation equivalence `dil a x y = dil a x z ↔ y = z`. -/
@[simp] theorem dil_eq_iff (a : N) (x : X) {y z : X} : dil a x y = dil a x z ↔ y = z :=
  (dilEquiv a x).injective.eq_iff
/-- Cancellation equivalence `invDil a x y = invDil a x z ↔ y = z`. -/
@[simp] theorem invDil_eq_iff (a : N) (x : X) {y z : X} : invDil a x y = invDil a x z ↔ y = z :=
  (dilEquiv a x).symm.injective.eq_iff

/-- Commutativity of concentric dilations from commutativity of `N`:
`dil a e (dil b e x) = dil b e (dil a e x)`. -/
theorem dil_comm (a b : N) (e x : X) : dil a e (dil b e x) = dil b e (dil a e x) := by
  rw [← dil_mul, mul_comm, dil_mul]

/-- Commutativity of concentric inverse dilations from commutativity of `N`:
`invDil a e (invDil b e x) = invDil b e (invDil a e x)`. -/
theorem invDil_comm (a b : N) (e x : X) :
    invDil a e (invDil b e x) = invDil b e (invDil a e x) := by
  rw [← invDil_mul, mul_comm, invDil_mul]

/-- Commutativity of concentric `dil` and `invDil`:
`dil a e (invDil b e x) = invDil b e (dil a e x)`. -/
theorem dil_invDil_comm (a b : N) (e x : X) :
    dil a e (invDil b e x) = invDil b e (dil a e x) := by
  rw [← dil_inv b, dil_comm, dil_inv]

/-- Approximate sum operation at scale `a : N` and basepoint `e : X`:
`asum a e x y = invDil a e (dil a (dil a e x) y)`. -/
@[expose] def asum (a : N) (e x y : X) : X := invDil a e (dil a (dil a e x) y)
/-- Definitional unfolding of `GroupIrq.asum`. -/
theorem asum_def (a : N) (e x y : X) :
    asum a e x y = invDil a e (dil a (dil a e x) y) := rfl

/-- Approximate difference operation at scale `a : N` and basepoint `e : X`:
`adif a e x y = invDil a (dil a e x) (dil a e y)`. -/
@[expose] def adif (a : N) (e x y : X) : X := invDil a (dil a e x) (dil a e y)
/-- Definitional unfolding of `GroupIrq.adif`. -/
theorem adif_def (a : N) (e x y : X) :
    adif a e x y = invDil a (dil a e x) (dil a e y) := rfl

/-- Approximate inverse operation at scale `a : N` and basepoint `e : X`:
`ainv a e x = invDil a (dil a e x) e`. -/
@[expose] def ainv (a : N) (e x : X) : X := invDil a (dil a e x) e
/-- Definitional unfolding of `GroupIrq.ainv`. -/
theorem ainv_def (a : N) (e x : X) : ainv a e x = invDil a (dil a e x) e := rfl

/-- At unit scale `a = 1`, `asum 1 e x y = y`. -/
@[simp] theorem asum_one (e x y : X) : asum (1 : N) e x y = y := by simp [asum]
/-- At unit scale `a = 1`, `adif 1 e x y = y`. -/
@[simp] theorem adif_one (e x y : X) : adif (1 : N) e x y = y := by simp [adif]
/-- At unit scale `a = 1`, `ainv 1 e x = e`. -/
@[simp] theorem ainv_one (e x : X) : ainv (1 : N) e x = e := by simp [ainv]

/-- Identity 1: `asum a e x (adif a e x y) = y`. -/
@[simp] theorem asum_adif (a : N) (e x y : X) : asum a e x (adif a e x y) = y := by
  simp [asum, adif]

/-- Identity 2: `adif a e x (asum a e x y) = y`. -/
@[simp] theorem adif_asum (a : N) (e x y : X) : adif a e x (asum a e x y) = y := by
  simp [asum, adif]

/-- Identity 3: `asum a (dil a e x) (ainv a e x) y = adif a e x y`. -/
theorem asum_dil_ainv (a : N) (e x y : X) :
    asum a (dil a e x) (ainv a e x) y = adif a e x y := by
  simp [asum, ainv, adif]

/-- Identity 4 (approximate associativity):
`asum a e (asum a e x y) z = asum a e x (asum a (dil a e x) y z)`. -/
theorem asum_assoc (a : N) (e x y z : X) :
    asum a e (asum a e x y) z = asum a e x (asum a (dil a e x) y z) := by
  simp [asum]

/-- Identity 5: `ainv a (dil a e x) (ainv a e x) = x`. -/
@[simp] theorem ainv_dil_ainv (a : N) (e x : X) : ainv a (dil a e x) (ainv a e x) = x := by
  simp [ainv]

/-- Identity 6 (left basepoint identity): `asum a e e x = x`. -/
@[simp] theorem asum_self_left (a : N) (e x : X) : asum a e e x = x := by simp [asum]

/-- Identity 7 (right shifted-basepoint cancellation): `asum a e x (dil a e x) = x`. -/
@[simp] theorem asum_self_right (a : N) (e x : X) : asum a e x (dil a e x) = x := by
  simp [asum]

/-- Identity 8 (scaling equivariance of `asum`):
`dil b e (asum (a * b) e x y) = asum a e (dil b e x) (dil b (dil (a * b) e x) y)`. -/
theorem dil_asum (a b : N) (e x y : X) :
    dil b e (asum (a * b) e x y) = asum a e (dil b e x) (dil b (dil (a * b) e x) y) := by
  calc dil b e (asum (a * b) e x y)
      = dil b e (invDil b e (invDil a e (dil (a * b) (dil (a * b) e x) y))) := by
          rw [asum, mul_comm a b, invDil_mul]
    _ = invDil a e (dil (a * b) (dil (a * b) e x) y) := dil_invDil _ _ _
    _ = asum a e (dil b e x) (dil b (dil (a * b) e x) y) := by
          rw [asum, ← dil_mul a b e x, ← dil_mul a b (dil (a * b) e x) y]

/-- Identity 9 (scaling equivariance of `ainv`):
`dil b (dil (a * b) e x) (ainv (a * b) e x) = ainv a e (dil b e x)`. -/
theorem dil_ainv (a b : N) (e x : X) :
    dil b (dil (a * b) e x) (ainv (a * b) e x) = ainv a e (dil b e x) := by
  calc dil b (dil (a * b) e x) (ainv (a * b) e x)
      = dil b (dil (a * b) e x)
          (invDil b (dil (a * b) e x) (invDil a (dil (a * b) e x) e)) := by
          rw [ainv, mul_comm a b, invDil_mul]
    _ = invDil a (dil (a * b) e x) e := dil_invDil _ _ _
    _ = ainv a e (dil b e x) := by rw [ainv, dil_mul a b e x]

/-- Identity 10 (commutation of scales across `adif` and `asum`):
`invDil a e (dil A (dil a e x) (dil a e y)) = asum a e x (dil A (dil a e x) (adif a e x y))`. -/
theorem invDil_dil_dil (a A : N) (e x y : X) :
    invDil a e (dil A (dil a e x) (dil a e y)) =
      asum a e x (dil A (dil a e x) (adif a e x y)) := by
  simp only [asum, adif]
  congr 1
  rw [← dil_mul a A, mul_comm a A, dil_mul A a, dil_invDil]

end Basic

/-! ### Conical Constructions (`ofMulDistribMulAction` and `ofModule`) -/

section Constructions

/-- Any group `G` equipped with a `MulDistribMulAction` by a commutative group `N` forms a
`GroupIrq N G` with `dil a e x = e * (a • (e⁻¹ * x))` and `invDil a e x = e * (a⁻¹ • (e⁻¹ * x))`. -/
@[expose, instance_reducible]
def ofMulDistribMulAction {N G : Type*} [Group G] [CommGroup N] [MulDistribMulAction N G] :
    GroupIrq N G where
  dil a e x := e * (a • (e⁻¹ * x))
  invDil a e x := e * (a⁻¹ • (e⁻¹ * x))
  dil_self a x := by simp
  invDil_self a x := by simp
  invDil_dil a x y := by simp [← mul_assoc]
  dil_invDil a x y := by simp [← mul_assoc]
  dil_one x y := by simp
  invDil_one x y := by simp
  dil_inv a x y := rfl
  dil_mul a b x y := by simp [mul_smul, ← mul_assoc]

section MulDistribMulActionAPI

variable {N G : Type*} [Group G] [CommGroup N] [MulDistribMulAction N G]

/-- Formula for `dil` in `GroupIrq.ofMulDistribMulAction`. -/
@[simp, grind =] theorem ofMulDistribMulAction_dil (a : N) (e x : G) :
    (ofMulDistribMulAction (N := N) (G := G)).dil a e x = e * (a • (e⁻¹ * x)) := rfl

/-- Formula for `invDil` in `GroupIrq.ofMulDistribMulAction`. -/
@[simp, grind =] theorem ofMulDistribMulAction_invDil (a : N) (e x : G) :
    (ofMulDistribMulAction (N := N) (G := G)).invDil a e x = e * (a⁻¹ • (e⁻¹ * x)) := rfl

/-- Closed formula for `asum` at the identity basepoint `1 : G` in
`GroupIrq.ofMulDistribMulAction`: `asum a 1 x y = x * (a • x)⁻¹ * y`. -/
theorem ofMulDistribMulAction_asum_one (a : N) (x y : G) :
    let _ := ofMulDistribMulAction (N := N) (G := G)
    asum a (1 : G) x y = x * (a • x)⁻¹ * y := by
  dsimp only [asum, ofMulDistribMulAction_dil, ofMulDistribMulAction_invDil]
  simp only [inv_one, one_mul, smul_mul', smul_inv', inv_smul_smul, mul_assoc]

/-- Closed formula for `adif` at the identity basepoint `1 : G` in
`GroupIrq.ofMulDistribMulAction`: `adif a 1 x y = (a • x) * x⁻¹ * y`. -/
theorem ofMulDistribMulAction_adif_one (a : N) (x y : G) :
    let _ := ofMulDistribMulAction (N := N) (G := G)
    adif a (1 : G) x y = (a • x) * x⁻¹ * y := by
  dsimp only [adif, ofMulDistribMulAction_dil, ofMulDistribMulAction_invDil]
  simp only [inv_one, one_mul, smul_mul', smul_inv', inv_smul_smul, mul_assoc]

/-- Closed formula for `ainv` at the identity basepoint `1 : G` in
`GroupIrq.ofMulDistribMulAction`: `ainv a 1 x = (a • x) * x⁻¹`. -/
theorem ofMulDistribMulAction_ainv_one (a : N) (x : G) :
    let _ := ofMulDistribMulAction (N := N) (G := G)
    ainv a (1 : G) x = (a • x) * x⁻¹ := by
  dsimp only [ainv, ofMulDistribMulAction_dil, ofMulDistribMulAction_invDil]
  simp only [inv_one, one_mul, mul_one, smul_inv', inv_smul_smul]

end MulDistribMulActionAPI

/-- Any `R`-module `X` over a commutative ring `R` carries a `GroupIrq Rˣ X` structure with
`dil a e x = (1 - (a : R)) • e + (a : R) • x`. -/
@[expose, instance_reducible]
def ofModule {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] : GroupIrq Rˣ X where
  dil a e x := (1 - (a : R)) • e + (a : R) • x
  invDil a e x := (1 - ((a⁻¹ : Rˣ) : R)) • e + ((a⁻¹ : Rˣ) : R) • x
  dil_self a x := by rw [← add_smul, sub_add_cancel, one_smul]
  invDil_self a x := by rw [← add_smul, sub_add_cancel, one_smul]
  invDil_dil a x y := by
    simp only [smul_add, smul_smul, ← add_assoc]
    have h1 : (1 - ((a⁻¹ : Rˣ) : R)) + ((a⁻¹ : Rˣ) : R) * (1 - (a : R)) = 0 := by
      rw [mul_sub, mul_one, Units.inv_mul]; ring
    rw [← add_smul, h1, zero_smul, zero_add, Units.inv_mul, one_smul]
  dil_invDil a x y := by
    simp only [smul_add, smul_smul, ← add_assoc]
    have h1 : (1 - (a : R)) + (a : R) * (1 - ((a⁻¹ : Rˣ) : R)) = 0 := by
      rw [mul_sub, mul_one, Units.mul_inv]; ring
    rw [← add_smul, h1, zero_smul, zero_add, Units.mul_inv, one_smul]
  dil_one x y := by simp
  invDil_one x y := by simp
  dil_inv a x y := rfl
  dil_mul a b x y := by
    simp only [Units.val_mul, smul_add, smul_smul, ← add_assoc]
    have h1 : (1 - (a : R) * (b : R)) = (1 - (a : R)) + (a : R) * (1 - (b : R)) := by ring
    rw [← add_smul, h1]

section ModuleAPI

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- Formula for `dil` in `GroupIrq.ofModule`. -/
theorem ofModule_dil (a : Rˣ) (e x : X) :
    (ofModule (R := R) (X := X)).dil a e x = (1 - (a : R)) • e + (a : R) • x := rfl

/-- Formula for `invDil` in `GroupIrq.ofModule`. -/
theorem ofModule_invDil (a : Rˣ) (e x : X) :
    (ofModule (R := R) (X := X)).invDil a e x =
      (1 - ((a⁻¹ : Rˣ) : R)) • e + ((a⁻¹ : Rˣ) : R) • x := rfl

/-- Closed formula for `asum` in `GroupIrq.ofModule` at basepoint `0`:
`asum a 0 x y = (1 - (a : R)) • x + y`. -/
theorem ofModule_asum_zero (a : Rˣ) (x y : X) :
    let _ := ofModule (R := R) (X := X)
    asum a (0 : X) x y = (1 - (a : R)) • x + y := by
  dsimp only [asum, ofModule_dil, ofModule_invDil]
  simp only [smul_zero, zero_add, smul_add, smul_smul, Units.inv_mul, one_smul]
  have h : ((a⁻¹ : Rˣ) : R) * ((1 - (a : R)) * (a : R)) = 1 - (a : R) := by
    calc ((a⁻¹ : Rˣ) : R) * ((1 - (a : R)) * (a : R))
        = (((a⁻¹ : Rˣ) : R) * (a : R)) * (1 - (a : R)) := by ring
      _ = 1 - (a : R) := by rw [Units.inv_mul, one_mul]
  rw [h]

/-- Closed formula for `adif` in `GroupIrq.ofModule` at basepoint `0`:
`adif a 0 x y = -((1 - (a : R)) • x) + y`. -/
theorem ofModule_adif_zero (a : Rˣ) (x y : X) :
    let _ := ofModule (R := R) (X := X)
    adif a (0 : X) x y = -((1 - (a : R)) • x) + y := by
  dsimp only [adif, ofModule_dil, ofModule_invDil]
  simp only [smul_zero, zero_add, smul_smul, Units.inv_mul, one_smul]
  have h : (1 - ((a⁻¹ : Rˣ) : R)) * (a : R) = -(1 - (a : R)) := by
    rw [sub_mul, one_mul, Units.inv_mul]; ring
  rw [h, neg_smul]

/-- Closed formula for `ainv` in `GroupIrq.ofModule` at basepoint `0`:
`ainv a 0 x = -((1 - (a : R)) • x)`. -/
theorem ofModule_ainv_zero (a : Rˣ) (x : X) :
    let _ := ofModule (R := R) (X := X)
    ainv a (0 : X) x = -((1 - (a : R)) • x) := by
  simpa [ainv, adif] using ofModule_adif_zero a x 0

end ModuleAPI

end Constructions

/-! ### Three-Dimensional Heisenberg Group Dilation Witness (`TauCeti.HeisenbergGroup`) -/

section Heisenberg

/-- Parabolic Carnot scaling `δ_a(x, y, z) = (a * x, a * y, a ^ 2 * z)` on the canonical
three-dimensional Heisenberg group `TauCeti.HeisenbergGroup R` for `a : Rˣ` over a commutative
ring `R`. -/
scoped instance instSMulUnitsHeisenbergGroup {R : Type*} [CommRing R] :
    SMul Rˣ (TauCeti.HeisenbergGroup R) where
  smul a p := ⟨(a : R) * p.x, (a : R) * p.y, (a : R) ^ 2 * p.z⟩

private theorem heisenberg_smul_x {R : Type*} [CommRing R]
    (a : Rˣ) (p : TauCeti.HeisenbergGroup R) :
    (a • p).x = (a : R) * p.x := rfl

private theorem heisenberg_smul_y {R : Type*} [CommRing R]
    (a : Rˣ) (p : TauCeti.HeisenbergGroup R) :
    (a • p).y = (a : R) * p.y := rfl

private theorem heisenberg_smul_z {R : Type*} [CommRing R]
    (a : Rˣ) (p : TauCeti.HeisenbergGroup R) :
    (a • p).z = (a : R) ^ 2 * p.z := rfl

/-- Parabolic Carnot scaling gives a `MulDistribMulAction Rˣ (TauCeti.HeisenbergGroup R)` (action by
group automorphisms). -/
scoped instance instMulDistribMulActionUnitsHeisenbergGroup {R : Type*} [CommRing R] :
    MulDistribMulAction Rˣ (TauCeti.HeisenbergGroup R) where
  one_smul p := by
    ext <;> simp [heisenberg_smul_x, heisenberg_smul_y, heisenberg_smul_z]
  mul_smul a b p := by
    ext <;> simp only [heisenberg_smul_x, heisenberg_smul_y, heisenberg_smul_z, Units.val_mul] <;>
      ring
  smul_one a := by
    ext <;> simp [heisenberg_smul_x, heisenberg_smul_y, heisenberg_smul_z,
      TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y, TauCeti.HeisenbergGroup.one_z]
  smul_mul a p q := by
    ext <;> simp only [heisenberg_smul_x, heisenberg_smul_y, heisenberg_smul_z,
      TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z] <;> ring

/-- Canonical `GroupIrq Rˣ (TauCeti.HeisenbergGroup R)` induced by parabolic Carnot dilations. -/
scoped instance instGroupIrqUnitsHeisenbergGroup {R : Type*} [CommRing R] :
    GroupIrq Rˣ (TauCeti.HeisenbergGroup R) :=
  GroupIrq.ofMulDistribMulAction

/-- Non-commutativity of the approximate sum `asum a 1` in `TauCeti.HeisenbergGroup R` over any
nontrivial commutative ring `R` at every unit scaling factor `a : Rˣ`, witnessed by `⟨1, 0, 0⟩` and
`⟨0, 1, 0⟩`. -/
theorem heisenbergGroup_asum_one_ne_comm {R : Type*} [CommRing R] [Nontrivial R] (a : Rˣ) :
    GroupIrq.asum a (1 : TauCeti.HeisenbergGroup R) ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ≠
      GroupIrq.asum a (1 : TauCeti.HeisenbergGroup R) ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ := by
  intro h
  have hx := congrArg TauCeti.HeisenbergGroup.x h
  simp only [GroupIrq.ofMulDistribMulAction_asum_one, TauCeti.HeisenbergGroup.mul_x,
    TauCeti.HeisenbergGroup.inv_x, heisenberg_smul_x, mul_one, mul_zero, add_zero,
    zero_add, neg_zero] at hx
  rw [← sub_eq_add_neg] at hx
  exact a.ne_zero (sub_eq_self.mp hx)

/-- Non-commutativity of `asum` in `TauCeti.HeisenbergGroup ℝ` stated directly for any `(a : ℝ)`
with `ha : a ≠ 0` via `Units.mk0 a ha`. -/
theorem heisenbergGroup_asum_one_mk0_ne_comm {a : ℝ} (ha : a ≠ 0) :
    GroupIrq.asum (Units.mk0 a ha) (1 : TauCeti.HeisenbergGroup ℝ) ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ≠
      GroupIrq.asum (Units.mk0 a ha) (1 : TauCeti.HeisenbergGroup ℝ) ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ :=
  heisenbergGroup_asum_one_ne_comm (Units.mk0 a ha)

end Heisenberg

end GroupIrq

end PaperLib
