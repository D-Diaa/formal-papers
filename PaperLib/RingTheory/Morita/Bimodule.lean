/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import PaperLib.RingTheory.Azumaya.Progenerator
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import PaperLib.Algebra.BrauerGroup.Morita
import PaperLib.RingTheory.Morita.Progenerator
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Bimodule Realization (Morita II) and the Morita–Picard Autoequivalence Group (Morita III)

This module develops the canonical bimodule representation of `R`-Morita equivalences and the
group theory of Morita autoequivalences modulo natural isomorphism, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonical bimodules & Morita autoequivalences**: `MoritaEquivalence.FwdBimodule`,
   `MoritaEquivalence.InvBimodule`, `MoritaEquivalence.natIsoSetoid`, and `MoritaAut R A`.
2. **Morita II**: `MoritaEquivalence.homInvBimoduleEquiv` and `functorIsoHomInvBimodule` over
   `[CommSemiring R]`; `balancedTensorEquiv`, `functorIsoBalancedTensor`, `invBalancedTensorEquiv`,
   `inverseIsoBalancedTensor`, `fwdInvBalancedTensorEquiv`, and `invFwdBalancedTensorEquiv` over
   `[CommRing R]`.
3. **Morita III**: `MoritaAut.instGroup`, `MoritaAut.ofAlgEquivHom`,
   `MoritaEquivalence.instInvertibleFwdBimodule`, `MoritaEquivalence.ofInvertibleModule`,
   `MoritaAut.equivPic : MoritaAut R R ≃* CommRing.Pic R`, `Subsingleton (MoritaAut ℂ ℂ)`, and the
   order-`2` witness `MoritaAut.complexConjInt : MoritaAut ℤ ℂ` (`Nontrivial (MoritaAut ℤ ℂ)`).

## Main definitions

* `MoritaEquivalence.FwdBimodule`, `MoritaEquivalence.InvBimodule`,
  `MoritaEquivalence.FwdBimodule.equiv`, `MoritaEquivalence.InvBimodule.equiv`,
  `MoritaEquivalence.FwdBimodule.rightActionHom`, `MoritaEquivalence.FwdBimodule.endAlgEquiv`,
  `MoritaEquivalence.InvBimodule.endAlgEquiv`: canonical `(B, A)`- and `(A, B)`-bimodules and
  endomorphism algebra identifications.
* `MoritaEquivalence.natIsoSetoid`, `MoritaAut`, `MoritaAut.mk`, `MoritaAut.ofAlgEquivHom`:
  natural-isomorphism quotient group of Morita autoequivalences and algebra-automorphism map.
* `MoritaEquivalence.homInvBimoduleEquiv`, `MoritaEquivalence.homInvBimoduleFunctor`,
  `MoritaEquivalence.functorIsoHomInvBimodule`: representable Hom realization
  `F(M) ≃ₗ[B] (e.InvBimodule →ₗ[A] M)`.
* `MoritaEquivalence.FwdBimodule.balancedTensorModule`, `MoritaEquivalence.balancedTensorEquiv`,
  `MoritaEquivalence.balancedTensorFunctor`, `MoritaEquivalence.functorIsoBalancedTensor`,
  `MoritaEquivalence.invBalancedTensorEquiv`, `MoritaEquivalence.inverseIsoBalancedTensor`,
  `MoritaEquivalence.fwdInvBalancedTensorEquiv`, `MoritaEquivalence.invFwdBalancedTensorEquiv`:
  balanced tensor realization `Q_e ⊗_A M ≃ₗ[B] F(M)` and bimodule cancellation isomorphisms.
* `MoritaEquivalence.ofInvertibleModule`, `MoritaAut.equivPic`: Morita–Picard isomorphism
  `MoritaAut R R ≃* CommRing.Pic R`.
* `Complex.conjIntAlgEquiv`, `MoritaAut.complexConjInt`: complex conjugation as an order-`2`
  `ℤ`-linear Morita autoequivalence of `ℂ`.

## Main results

* `MoritaEquivalence.FwdBimodule.instIsProgenerator`: `e.FwdBimodule` is a left `B`-progenerator.
* `MoritaAut.instGroup`: `MoritaAut R A` forms a group under equivalence composition.
* `MoritaEquivalence.FwdBimodule.op_smul_eq_smul`, `MoritaEquivalence.instInvertibleFwdBimodule`:
  for `[CommRing R]` and `e : MoritaEquivalence R R R`, left and right `R`-actions on
  `e.FwdBimodule` agree and `e.FwdBimodule` is invertible.
* `MoritaAut.instSubsingletonComplex`, `MoritaAut.complexConjInt_sq`,
  `MoritaAut.complexConjInt_ne_one`, `MoritaAut.instNontrivialIntComplex`: sharpness of
  `R`-linearity comparing `MoritaAut ℂ ℂ` and `MoritaAut ℤ ℂ`.

## References

* K. Morita, *Duality for modules and its applications to the theory of rings with minimum
  condition*, Sci. Rep. Tokyo Kyoiku Daigaku Sect. A **6** (1958), 83–142.
* H. Bass, *Algebraic $K$-Theory*, W. A. Benjamin, New York, 1968.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics **13**, Springer, 1992, `doi:10.1007/978-1-4612-4418-9`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999, `doi:10.1007/978-1-4612-0525-8`.

## Tags

Morita equivalence, bimodule, progenerator, Picard group, Morita autoequivalence
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra TensorProduct ComplexConjugate

universe u₀ u

/-! ### 1. Canonical Bimodules of a Morita Equivalence -/

namespace MoritaEquivalence
section CanonicalBimodules
variable {R : Type u₀} [CommSemiring R] {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Canonical forward `(B, A)`-bimodule `Q_e = F(A)` attached to an `R`-Morita equivalence `e`,
wrapped so its right `A`-action (`Module Aᵐᵒᵖ`) creates no diamonds on `ModuleCat` objects. -/
def FwdBimodule (e : MoritaEquivalence R A B) : Type u := e.eqv.functor.obj (ModuleCat.of A A)

/-- Additive commutative group structure on `e.FwdBimodule`. -/
instance FwdBimodule.instAddCommGroup (e : MoritaEquivalence R A B) : AddCommGroup e.FwdBimodule :=
  inferInstanceAs (AddCommGroup (e.eqv.functor.obj (ModuleCat.of A A)))

/-- Left `B`-module structure on `e.FwdBimodule`. -/
instance FwdBimodule.instModuleLeft (e : MoritaEquivalence R A B) : Module B e.FwdBimodule :=
  inferInstanceAs (Module B (e.eqv.functor.obj (ModuleCat.of A A)))

/-- Ground `R`-module structure on `e.FwdBimodule`. -/
instance FwdBimodule.instModuleBase (e : MoritaEquivalence R A B) : Module R e.FwdBimodule :=
  inferInstanceAs (Module R (e.eqv.functor.obj (ModuleCat.of A A)))

/-- Scalar tower compatibility `IsScalarTower R B e.FwdBimodule`. -/
instance FwdBimodule.instIsScalarTowerLeft (e : MoritaEquivalence R A B) :
    IsScalarTower R B e.FwdBimodule :=
  inferInstanceAs (IsScalarTower R B (e.eqv.functor.obj (ModuleCat.of A A)))

/-- Commutativity of left `B`- and `R`-actions on `e.FwdBimodule`. -/
instance FwdBimodule.instSMulCommClassLeftBase (e : MoritaEquivalence R A B) :
    SMulCommClass B R e.FwdBimodule :=
  inferInstanceAs (SMulCommClass B R (e.eqv.functor.obj (ModuleCat.of A A)))

/-- Commutativity of `R`- and left `B`-actions on `e.FwdBimodule`. -/
instance FwdBimodule.instSMulCommClassBaseLeft (e : MoritaEquivalence R A B) :
    SMulCommClass R B e.FwdBimodule := SMulCommClass.symm B R e.FwdBimodule

/-- Canonical `B`-linear isomorphism `e.eqv.functor.obj (ModuleCat.of A A) ≃ₗ[B] e.FwdBimodule`. -/
def FwdBimodule.equiv (e : MoritaEquivalence R A B) :
    (e.eqv.functor.obj (ModuleCat.of A A) : Type u) ≃ₗ[B] e.FwdBimodule :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Right `A`-multiplication identifies `Aᵐᵒᵖ` with `Module.End B e.FwdBimodule` over `R`. -/
noncomputable def FwdBimodule.endAlgEquiv (e : MoritaEquivalence R A B) :
    Aᵐᵒᵖ ≃ₐ[R] Module.End B e.FwdBimodule :=
  (((ModuleCat.regularEndAlgEquiv R A).trans (e.endAlgEquiv (ModuleCat.of A A))).trans
    (ModuleCat.endModuleEndAlgEquiv R (e.eqv.functor.obj (ModuleCat.of A A)))).trans
    ((FwdBimodule.equiv e).conjAlgEquiv R)

/-- Right multiplication on `A` transported through `e.eqv.functor` as an `R`-algebra map. -/
noncomputable def FwdBimodule.rightActionHom (e : MoritaEquivalence R A B) :
    Aᵐᵒᵖ →ₐ[R] Module.End B e.FwdBimodule := (FwdBimodule.endAlgEquiv e).toAlgHom

/-- Definitional equation for `FwdBimodule.rightActionHom`. -/
theorem FwdBimodule.rightActionHom_def (e : MoritaEquivalence R A B) (a : Aᵐᵒᵖ) :
    FwdBimodule.rightActionHom e a = FwdBimodule.endAlgEquiv e a := (rfl)

/-- Right `A`-module structure (`Module Aᵐᵒᵖ`) on `e.FwdBimodule` via `F(mulRight A a)`. -/
noncomputable instance FwdBimodule.instModuleRight (e : MoritaEquivalence R A B) :
    Module Aᵐᵒᵖ e.FwdBimodule :=
  Module.compHom e.FwdBimodule (FwdBimodule.rightActionHom e).toRingHom

/-- Evaluation of `FwdBimodule.endAlgEquiv e a` at `q` is the right action `a • q`. -/
@[simp, grind =] theorem FwdBimodule.endAlgEquiv_apply (e : MoritaEquivalence R A B) (a : Aᵐᵒᵖ)
    (q : e.FwdBimodule) : FwdBimodule.endAlgEquiv e a q = a • q := (rfl)

/-- Transporting right multiplication by `a : A` across `FwdBimodule.equiv e` agrees with
applying `e.eqv.functor.map` to `LinearMap.mulRight A a`. -/
@[simp, grind =]
theorem FwdBimodule.op_smul_equiv_apply (e : MoritaEquivalence R A B) (a : A)
    (q : e.eqv.functor.obj (ModuleCat.of A A)) :
    MulOpposite.op a • FwdBimodule.equiv e q =
      FwdBimodule.equiv e
        ((e.eqv.functor.map (ModuleCat.ofHom (LinearMap.mulRight A a))).hom q) := by
  have hreg : (ModuleCat.regularEndAlgEquiv R A (MulOpposite.op a)).asHom =
      ModuleCat.ofHom (LinearMap.mulRight A a) :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ModuleCat.regularEndAlgEquiv_apply R A (MulOpposite.op a) x)
  change FwdBimodule.equiv e
      (ModuleCat.endModuleEndAlgEquiv R (e.eqv.functor.obj (ModuleCat.of A A))
        (e.endAlgEquiv (ModuleCat.of A A) (ModuleCat.regularEndAlgEquiv R A (MulOpposite.op a)))
        ((FwdBimodule.equiv e).symm (FwdBimodule.equiv e q))) = _
  rw [(FwdBimodule.equiv e).symm_apply_apply, ModuleCat.endModuleEndAlgEquiv_apply,
    e.endAlgEquiv_apply_asHom, hreg]

/-- Transporting right multiplication by `a : A` through `(FwdBimodule.equiv e).symm` equals
applying `e.eqv.functor.map` to `LinearMap.mulRight A a`. -/
@[simp, grind =]
theorem FwdBimodule.equiv_symm_op_smul (e : MoritaEquivalence R A B) (a : A) (q : e.FwdBimodule) :
    (FwdBimodule.equiv e).symm (MulOpposite.op a • q) =
      (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.mulRight A a))).hom
        ((FwdBimodule.equiv e).symm q) := by
  obtain ⟨q₀, rfl⟩ := (FwdBimodule.equiv e).surjective q
  rw [FwdBimodule.op_smul_equiv_apply, (FwdBimodule.equiv e).symm_apply_apply,
    (FwdBimodule.equiv e).symm_apply_apply]

/-- Left `B`-action and right `A`-action commute on `e.FwdBimodule`. -/
instance FwdBimodule.instSMulCommClassLeftRight (e : MoritaEquivalence R A B) :
    SMulCommClass B Aᵐᵒᵖ e.FwdBimodule :=
  ⟨fun b a q ↦ ((FwdBimodule.rightActionHom e a).map_smul b q).symm⟩

/-- Right `A`-action and left `B`-action commute on `e.FwdBimodule`. -/
instance FwdBimodule.instSMulCommClassRightLeft (e : MoritaEquivalence R A B) :
    SMulCommClass Aᵐᵒᵖ B e.FwdBimodule := SMulCommClass.symm B Aᵐᵒᵖ e.FwdBimodule

/-- `R`-centrality of the right `A`-action on `e.FwdBimodule` (`IsScalarTower R Aᵐᵒᵖ`). -/
instance FwdBimodule.instIsScalarTowerRight (e : MoritaEquivalence R A B) :
    IsScalarTower R Aᵐᵒᵖ e.FwdBimodule :=
  IsScalarTower.of_algebraMap_smul fun r q ↦ by
    change FwdBimodule.rightActionHom e (algebraMap R Aᵐᵒᵖ r) q = r • q
    rw [(FwdBimodule.rightActionHom e).commutes r]; rfl

/-- `R`-action and right `A`-action commute on `e.FwdBimodule`. -/
instance FwdBimodule.instSMulCommClassBaseRight (e : MoritaEquivalence R A B) :
    SMulCommClass R Aᵐᵒᵖ e.FwdBimodule :=
  ⟨fun r a q ↦ ((FwdBimodule.rightActionHom e a).map_smul_of_tower r q).symm⟩

/-- Right `A`-action and `R`-action commute on `e.FwdBimodule`. -/
instance FwdBimodule.instSMulCommClassRightBase (e : MoritaEquivalence R A B) :
    SMulCommClass Aᵐᵒᵖ R e.FwdBimodule := SMulCommClass.symm R Aᵐᵒᵖ e.FwdBimodule

/-- `e.FwdBimodule` is a left `B`-progenerator (`Module.IsProgenerator B e.FwdBimodule`). -/
instance FwdBimodule.instIsProgenerator (e : MoritaEquivalence R A B) :
    Module.IsProgenerator B e.FwdBimodule :=
  have : Module.IsProgenerator B (e.eqv.functor.obj (ModuleCat.of A A)) :=
    (e.eqv.isProgenerator_functor_obj_iff (ModuleCat.of A A)).mpr
      (inferInstanceAs (Module.IsProgenerator A A))
  Module.IsProgenerator.of_linearEquiv (FwdBimodule.equiv e)

/-- Canonical inverse `(A, B)`-bimodule `P_e = G(B)`, defined as `(e.symm R).FwdBimodule`. -/
abbrev InvBimodule (e : MoritaEquivalence R A B) : Type u := (e.symm R).FwdBimodule

/-- Canonical `A`-linear isomorphism `e.eqv.inverse.obj (ModuleCat.of B B) ≃ₗ[A] e.InvBimodule`. -/
def InvBimodule.equiv (e : MoritaEquivalence R A B) :
    (e.eqv.inverse.obj (ModuleCat.of B B) : Type u) ≃ₗ[A] e.InvBimodule :=
  FwdBimodule.equiv (e.symm R)

/-- Right `B`-multiplication identifies `Bᵐᵒᵖ` with `Module.End A e.InvBimodule` over `R`. -/
noncomputable def InvBimodule.endAlgEquiv (e : MoritaEquivalence R A B) :
    Bᵐᵒᵖ ≃ₐ[R] Module.End A e.InvBimodule := FwdBimodule.endAlgEquiv (e.symm R)

end CanonicalBimodules

/-! ### 2. Natural-Isomorphism Setoid and the Morita Autoequivalence Quotient -/

section NatIsoSetoid
variable (R : Type u₀) [CommSemiring R] (A B : Type u) [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Setoid of `R`-Morita equivalences up to `e₁.eqv.functor ≅ e₂.eqv.functor`. -/
def natIsoSetoid : Setoid (MoritaEquivalence R A B) where
  r e₁ e₂ := Nonempty (e₁.eqv.functor ≅ e₂.eqv.functor)
  iseqv :=
    { refl e := ⟨Iso.refl e.eqv.functor⟩
      symm := fun ⟨α⟩ ↦ ⟨α.symm⟩
      trans := fun ⟨α⟩ ⟨β⟩ ↦ ⟨α ≪≫ β⟩ }

variable {R A B} in
/-- Two `R`-Morita equivalences are related by `natIsoSetoid R A B` iff their forward functors are
naturally isomorphic. -/
@[simp, grind =] theorem natIsoSetoid_rel_iff (e₁ e₂ : MoritaEquivalence R A B) :
    (natIsoSetoid R A B).r e₁ e₂ ↔ Nonempty (e₁.eqv.functor ≅ e₂.eqv.functor) := Iff.rfl

end NatIsoSetoid
end MoritaEquivalence

/-- **Morita autoequivalence group carrier** `Aut_M(A/R)`, defined as the quotient of
`MoritaEquivalence R A A` modulo natural isomorphism of underlying functors (`Type (u + 1)`). -/
@[expose] def MoritaAut (R : Type u₀) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A] :
    Type (u + 1) := Quotient (MoritaEquivalence.natIsoSetoid R A A)

namespace MoritaAut
section Basic
variable {R : Type u₀} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]

/-- Quotient class `[e] ∈ MoritaAut R A` of an `R`-Morita autoequivalence `e`. -/
@[expose] def mk (e : MoritaEquivalence R A A) : MoritaAut R A :=
  Quotient.mk (MoritaEquivalence.natIsoSetoid R A A) e

/-- Two `R`-Morita autoequivalences coincide in `MoritaAut R A` iff their functors are naturally
isomorphic. -/
@[simp, grind =] theorem mk_eq_mk_iff {e₁ e₂ : MoritaEquivalence R A A} :
    mk e₁ = mk e₂ ↔ Nonempty (e₁.eqv.functor ≅ e₂.eqv.functor) :=
  Quotient.eq (r := MoritaEquivalence.natIsoSetoid R A A)

/-- Induction principle for `MoritaAut R A`. -/
@[elab_as_elim] theorem ind {motive : MoritaAut R A → Prop}
    (h : ∀ e : MoritaEquivalence R A A, motive (mk e)) (x : MoritaAut R A) : motive x :=
  Quotient.ind h x

/-- Two-variable induction principle for `MoritaAut R A`. -/
@[elab_as_elim] theorem ind₂ {motive : MoritaAut R A → MoritaAut R A → Prop}
    (h : ∀ e₁ e₂ : MoritaEquivalence R A A, motive (mk e₁) (mk e₂)) (x y : MoritaAut R A) :
    motive x y := Quotient.ind₂ h x y

/-- **Morita III(1) (Autoequivalence Group).** Over `[CommSemiring R]`, `MoritaAut R A` is a group
under `[e₁] * [e₂] = [e₂.trans R e₁]` (`M ↦ e₁.eqv.functor.obj (e₂.eqv.functor.obj M)`), with
`1 = [refl R A]` and `[e]⁻¹ = [e.symm R]`. -/
instance instGroup : Group (MoritaAut R A) where
  one := mk (MoritaEquivalence.refl R A)
  mul := Quotient.map₂ (sa := MoritaEquivalence.natIsoSetoid R A A)
    (sb := MoritaEquivalence.natIsoSetoid R A A) (sc := MoritaEquivalence.natIsoSetoid R A A)
    (fun e₁ e₂ ↦ e₂.trans R e₁) fun e₁ e₂ h₁ f₁ f₂ h₂ ↦ by
      obtain ⟨α⟩ : Nonempty (e₁.eqv.functor ≅ e₂.eqv.functor) := h₁
      obtain ⟨β⟩ : Nonempty (f₁.eqv.functor ≅ f₂.eqv.functor) := h₂
      exact ⟨CategoryTheory.NatIso.hcomp β α⟩
  inv := Quotient.map (sa := MoritaEquivalence.natIsoSetoid R A A)
    (sb := MoritaEquivalence.natIsoSetoid R A A) (fun e ↦ e.symm R) fun e₁ e₂ h ↦ by
      obtain ⟨α⟩ : Nonempty (e₁.eqv.functor ≅ e₂.eqv.functor) := h
      exact ⟨CategoryTheory.Iso.isoInverseOfIsoFunctor α⟩
  mul_assoc := ind fun e₁ ↦ ind fun e₂ ↦ ind fun e₃ ↦
    mk_eq_mk_iff.mpr ⟨Functor.associator e₃.eqv.functor e₂.eqv.functor e₁.eqv.functor⟩
  one_mul := ind fun e ↦ mk_eq_mk_iff.mpr ⟨Functor.rightUnitor e.eqv.functor⟩
  mul_one := ind fun e ↦ mk_eq_mk_iff.mpr ⟨Functor.leftUnitor e.eqv.functor⟩
  inv_mul_cancel := ind fun e ↦ mk_eq_mk_iff.mpr ⟨e.eqv.unitIso.symm⟩

/-- Definitional equation for the identity `1 : MoritaAut R A`. -/
theorem one_def : (1 : MoritaAut R A) = mk (MoritaEquivalence.refl R A) := (rfl)

/-- The class of the identity `R`-Morita equivalence `refl R A` is `1`. -/
@[simp, grind =] theorem mk_refl : mk (MoritaEquivalence.refl R A) = 1 := (rfl)

/-- Multiplication of classes in `MoritaAut R A` composes the underlying equivalences. -/
@[simp, grind =] theorem mk_mul_mk (e₁ e₂ : MoritaEquivalence R A A) :
    mk e₁ * mk e₂ = mk (e₂.trans R e₁) := (rfl)

/-- Inversion in `MoritaAut R A` reverses the underlying `R`-Morita equivalence. -/
@[simp, grind =] theorem inv_mk (e : MoritaEquivalence R A A) : (mk e)⁻¹ = mk (e.symm R) := (rfl)

variable (R A) in
/-- **Algebra-automorphism group homomorphism `Aut_{R-Alg}(A) →* Aut_M(A/R)`.** Sending
`σ : A ≃ₐ[R] A` to `MoritaEquivalence.ofAlgEquiv σ` (scalar restriction along `σ⁻¹`) defines a
group homomorphism into `MoritaAut R A`. -/
noncomputable def ofAlgEquivHom : (A ≃ₐ[R] A) →* MoritaAut R A where
  toFun σ := mk (MoritaEquivalence.ofAlgEquiv σ)
  map_one' := mk_eq_mk_iff.mpr ⟨ModuleCat.restrictScalarsId' _ rfl⟩
  map_mul' σ τ := mk_eq_mk_iff.mpr ⟨ModuleCat.restrictScalarsComp' σ.symm.toRingHom τ.symm.toRingHom
    (σ * τ).symm.toRingHom (RingHom.ext fun _ ↦ rfl)⟩

/-- Evaluation of `ofAlgEquivHom R A` sends `σ` to `mk (MoritaEquivalence.ofAlgEquiv σ)`. -/
@[simp, grind =] theorem ofAlgEquivHom_apply (σ : A ≃ₐ[R] A) :
    ofAlgEquivHom R A σ = mk (MoritaEquivalence.ofAlgEquiv σ) := (rfl)

end Basic
end MoritaAut

/-! ### 3. Morita II(1): Representable Realization `F(M) ≃ₗ[B] (P_e →ₗ[A] M)` -/

namespace MoritaEquivalence
section RepresentableRealization
variable {R : Type u₀} [CommSemiring R] {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Precomposition with the right `C`-action on `e'.FwdBimodule` (`(c • f) p = f (op c • p)`)
equips `e'.FwdBimodule →ₗ[D] M` with a canonical left `C`-module structure without creating any
instance diamond when `C` or `D` specializes to `R` (covering `e.InvBimodule →ₗ[A] M`). -/
noncomputable instance FwdBimodule.instModuleHom {C D : Type u} [Ring C] [Algebra R C] [Ring D]
    [Algebra R D] (e' : MoritaEquivalence R C D) (M : Type*) [AddCommMonoid M] [Module D M] :
    Module C (e'.FwdBimodule →ₗ[D] M) where
  smul c f := f ∘ₗ FwdBimodule.rightActionHom e' (MulOpposite.op c)
  one_smul f := LinearMap.ext fun p ↦ by
    change f (MulOpposite.op (1 : C) • p) = f p; rw [MulOpposite.op_one, one_smul]
  mul_smul c₁ c₂ f := LinearMap.ext fun p ↦ by
    change f (MulOpposite.op (c₁ * c₂) • p) = f (MulOpposite.op c₂ • (MulOpposite.op c₁ • p))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero _ := LinearMap.ext fun _ ↦ rfl
  smul_add _ _ _ := LinearMap.ext fun _ ↦ rfl
  add_smul c₁ c₂ f := LinearMap.ext fun p ↦ by
    change f (MulOpposite.op (c₁ + c₂) • p) = f (MulOpposite.op c₁ • p) + f (MulOpposite.op c₂ • p)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul f := LinearMap.ext fun p ↦ by
    change f (MulOpposite.op (0 : C) • p) = 0; rw [MulOpposite.op_zero, zero_smul, map_zero]

/-- Explicit alias of `FwdBimodule.instModuleHom` for `e.InvBimodule →ₗ[A] M`. -/
noncomputable abbrev InvBimodule.instModuleHom (e : MoritaEquivalence R A B) (M : Type*)
    [AddCommMonoid M] [Module A M] : Module B (e.InvBimodule →ₗ[A] M) :=
  FwdBimodule.instModuleHom (e.symm R) M

/-- Evaluation of the left `C`-action on `e'.FwdBimodule →ₗ[D] M` precomposes with `op c • ·`. -/
@[simp, grind =] theorem FwdBimodule.smul_hom_apply {C D : Type u} [Ring C] [Algebra R C] [Ring D]
    [Algebra R D] (e' : MoritaEquivalence R C D) {M : Type*} [AddCommMonoid M] [Module D M]
    (c : C) (f : e'.FwdBimodule →ₗ[D] M) (p : e'.FwdBimodule) :
    (c • f) p = f (MulOpposite.op c • p) := (rfl)

private lemma toSpanSingleton_comp_mulRight {S : Type*} [Semiring S] {M : Type*}
    [AddCommMonoid M] [Module S M] (s : S) (m : M) :
    LinearMap.toSpanSingleton S M (s • m) =
      LinearMap.toSpanSingleton S M m ∘ₗ LinearMap.mulRight S s :=
  LinearMap.ext fun x ↦ (mul_smul x s m).symm

/-- **Morita II (Representable Realization).** Over `[CommSemiring R]`, sending `y ∈ F(M)` to
`η_M⁻¹ ∘ G(b ↦ b • y)` defines a `B`-linear isomorphism `F(M) ≃ₗ[B] (e.InvBimodule →ₗ[A] M)`. -/
noncomputable def homInvBimoduleEquiv (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A) :
    (e.eqv.functor.obj M : Type u) ≃ₗ[B] (e.InvBimodule →ₗ[A] M) :=
  let spanEquiv : (e.eqv.functor.obj M : Type u) ≃ (B →ₗ[B] (e.eqv.functor.obj M : Type u)) :=
    { toFun y := LinearMap.toSpanSingleton B (e.eqv.functor.obj M) y, invFun u := u 1
      left_inv y := one_smul B y
      right_inv u := LinearMap.ext fun b ↦ by
        change b • u 1 = u b; rw [← u.map_smul b 1, smul_eq_mul, mul_one] }
  let domEquiv : ((e.eqv.inverse.obj (ModuleCat.of B B) : Type u) →ₗ[A] M) ≃
      (e.InvBimodule →ₗ[A] M) :=
    { toFun g := g ∘ₗ (InvBimodule.equiv e).symm.toLinearMap
      invFun f := f ∘ₗ (InvBimodule.equiv e).toLinearMap
      left_inv g := LinearMap.ext fun q ↦ congrArg g ((InvBimodule.equiv e).symm_apply_apply q)
      right_inv f := LinearMap.ext fun p ↦ congrArg f ((InvBimodule.equiv e).apply_symm_apply p) }
  let rawEquiv := spanEquiv.trans (ModuleCat.homEquiv.symm.trans
    (((e.eqv.symm.toAdjunction.homEquiv (ModuleCat.of B B) M).symm).trans
      (ModuleCat.homEquiv.trans domEquiv)))
  have hraw (y : e.eqv.functor.obj M) (p : e.InvBimodule) :
      rawEquiv y p = (e.eqv.unitIso.inv.app M).hom ((e.eqv.inverse.map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) y))).hom
          ((InvBimodule.equiv e).symm p)) := by
    change ((e.eqv.symm.toAdjunction.homEquiv (ModuleCat.of B B) M).symm
      (ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) y))).hom
        ((InvBimodule.equiv e).symm p) = _
    rw [Adjunction.homEquiv_counit]; rfl
  { toFun := rawEquiv, invFun := rawEquiv.symm
    left_inv := rawEquiv.left_inv, right_inv := rawEquiv.right_inv
    map_add' y₁ y₂ := LinearMap.ext fun p ↦ by
      rw [hraw, LinearMap.add_apply, hraw, hraw, LinearMap.toSpanSingleton_add,
        ModuleCat.ofHom_add, Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply, map_add]
    map_smul' b y := LinearMap.ext fun p ↦ by
      have heq_p : (InvBimodule.equiv e).symm (MulOpposite.op b • p) =
          (e.eqv.inverse.map (ModuleCat.ofHom (LinearMap.mulRight B b))).hom
            ((InvBimodule.equiv e).symm p) := FwdBimodule.equiv_symm_op_smul (e.symm R) b p
      rw [hraw, RingHom.id_apply, FwdBimodule.smul_hom_apply, hraw,
        toSpanSingleton_comp_mulRight, ModuleCat.ofHom_comp, Functor.map_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply, heq_p] }

/-- Explicit evaluation formula for `e.homInvBimoduleEquiv M y` at `p : e.InvBimodule`. -/
@[simp, grind =]
theorem homInvBimoduleEquiv_apply (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A)
    (y : e.eqv.functor.obj M) (p : e.InvBimodule) :
    e.homInvBimoduleEquiv M y p = (e.eqv.unitIso.inv.app M).hom
      ((e.eqv.inverse.map (ModuleCat.ofHom
        (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) y))).hom
          ((InvBimodule.equiv e).symm p)) := by
  change ((e.eqv.symm.toAdjunction.homEquiv (ModuleCat.of B B) M).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) y))).hom
      ((InvBimodule.equiv e).symm p) = _
  rw [Adjunction.homEquiv_counit]; rfl

/-- Explicit formula for the inverse `(e.homInvBimoduleEquiv M).symm f` via the counit at `B`. -/
@[simp, grind =]
theorem homInvBimoduleEquiv_symm_apply (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A)
    (f : e.InvBimodule →ₗ[A] M) :
    (e.homInvBimoduleEquiv M).symm f =
      ((e.eqv.counitIso.inv.app (ModuleCat.of B B) ≫ e.eqv.functor.map
        (ModuleCat.ofHom (f ∘ₗ (InvBimodule.equiv e).toLinearMap) :
          e.eqv.inverse.obj (ModuleCat.of B B) ⟶ M)).hom) (1 : B) := by
  change ((e.eqv.symm.toAdjunction.homEquiv (ModuleCat.of B B) M)
    (ModuleCat.ofHom (f ∘ₗ (InvBimodule.equiv e).toLinearMap))).hom 1 = _
  rw [Adjunction.homEquiv_unit]; rfl

/-- Covariant Hom functor `Hom_A(e.InvBimodule, -) : ModuleCat.{u} A ⥤ ModuleCat.{u} B`. -/
noncomputable def homInvBimoduleFunctor (e : MoritaEquivalence R A B) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (e.InvBimodule →ₗ[A] M)
  map φ := ModuleCat.ofHom
    { toFun f := φ.hom ∘ₗ f, map_add' _ _ := LinearMap.ext fun _ ↦ map_add φ.hom _ _
      map_smul' b f := LinearMap.ext fun p ↦ by
        rw [RingHom.id_apply, LinearMap.comp_apply, FwdBimodule.smul_hom_apply,
          FwdBimodule.smul_hom_apply, LinearMap.comp_apply] }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

/-- **Naturality of Morita II (Representable Realization).** The `B`-linear isomorphisms
`e.homInvBimoduleEquiv M` assemble into `e.eqv.functor ≅ e.homInvBimoduleFunctor`. -/
noncomputable def functorIsoHomInvBimodule (e : MoritaEquivalence R A B) :
    e.eqv.functor ≅ e.homInvBimoduleFunctor :=
  NatIso.ofComponents (fun M ↦ (e.homInvBimoduleEquiv M).toModuleIso) fun {M N} φ ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ LinearMap.ext fun p ↦ ?_)
    change e.homInvBimoduleEquiv N ((e.eqv.functor.map φ).hom y) p =
      φ.hom (e.homInvBimoduleEquiv M y p)
    simp only [homInvBimoduleEquiv_apply, ← LinearMap.comp_toSpanSingleton,
      ModuleCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact congrArg (fun k : e.eqv.inverse.obj (e.eqv.functor.obj M) ⟶ N ↦
      k.hom ((e.eqv.inverse.map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) y))).hom
          ((InvBimodule.equiv e).symm p))) (e.eqv.unitIso.inv.naturality φ)

end RepresentableRealization

/-! ### 4. Morita II(2): Balanced Tensor Realization `Q_e ⊗_A M ≃ₗ[B] F(M)` -/

section BalancedTensorRealization
variable {R : Type u₀} [CommRing R] {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Left outer `B`-module structure on `TauCeti.BalancedTensorProduct R A e.FwdBimodule M`, reused
directly from `TauCeti.BalancedTensorProduct.leftModule B` as an `@[instance_reducible] def`. -/
@[instance_reducible] noncomputable def FwdBimodule.balancedTensorModule
    (e : MoritaEquivalence R A B) (M : Type*) [AddCommGroup M] [Module R M] [Module A M] :
    Module B (TauCeti.BalancedTensorProduct R A e.FwdBimodule M) :=
  TauCeti.BalancedTensorProduct.leftModule B
attribute [local instance 100] FwdBimodule.balancedTensorModule

private def FwdBimodule.evalBilinear (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A) :
    e.FwdBimodule →ₗ[R] (M : Type u) →ₗ[R] (e.eqv.functor.obj M : Type u) where
  toFun q :=
    { toFun m := (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom
        ((FwdBimodule.equiv e).symm q)
      map_add' m₁ m₂ := by
        rw [LinearMap.toSpanSingleton_add, ModuleCat.ofHom_add, Functor.map_add,
          ModuleCat.hom_add, LinearMap.add_apply]
      map_smul' r m := by
        have hr : ModuleCat.ofHom (LinearMap.toSpanSingleton A M (r • m)) =
            r • ModuleCat.ofHom (LinearMap.toSpanSingleton A M m) :=
          ModuleCat.hom_ext (LinearMap.toSpanSingleton_smul r m)
        rw [hr, Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
  map_smul' r q := LinearMap.ext fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    let g := (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom
    exact (congrArg g (((FwdBimodule.equiv e).symm).map_smul_of_tower r q)).trans
      (g.map_smul_of_tower r ((FwdBimodule.equiv e).symm q))

private theorem FwdBimodule.evalBilinear_balanced (e : MoritaEquivalence R A B)
    (M : ModuleCat.{u} A)
    (a : A) (q : e.FwdBimodule) (m : M) :
    FwdBimodule.evalBilinear e M (MulOpposite.op a • q) m =
      FwdBimodule.evalBilinear e M q (a • m) := by
  change (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom
      ((FwdBimodule.equiv e).symm (MulOpposite.op a • q)) = _
  rw [FwdBimodule.equiv_symm_op_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← Functor.map_comp, ← ModuleCat.ofHom_comp, ← toSpanSingleton_comp_mulRight]; rfl

private noncomputable def balancedTensorMap (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A) :
    TauCeti.BalancedTensorProduct R A e.FwdBimodule M →ₗ[B] (e.eqv.functor.obj M : Type u) where
  toFun := TauCeti.BalancedTensorProduct.lift (FwdBimodule.evalBilinear e M)
    (FwdBimodule.evalBilinear_balanced e M)
  map_add' := map_add _
  map_smul' b z := TauCeti.BalancedTensorProduct.lift_smul_left B (FwdBimodule.evalBilinear e M)
    (FwdBimodule.evalBilinear_balanced e M) (fun b' q m ↦ by
      change (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom
        ((FwdBimodule.equiv e).symm (b' • q)) = _
      rw [map_smul,
        ((e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom).map_smul]
      rfl) b z

private theorem balancedTensorMap_tmul (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A)
    (q : e.FwdBimodule) (m : M) :
    e.balancedTensorMap M (TauCeti.BalancedTensorProduct.tmul R A q m) =
      (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom
        ((FwdBimodule.equiv e).symm q) :=
  TauCeti.BalancedTensorProduct.lift_tmul (FwdBimodule.evalBilinear e M)
    (FwdBimodule.evalBilinear_balanced e M) q m

private theorem balancedTensorMap_bijective (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A) :
    Function.Bijective (e.balancedTensorMap M) := by
  -- Step 1: Choose a finite `B`-generating system `(βᵢ, qᵢ)` for `e.FwdBimodule` and define `ψ`.
  obtain ⟨n, β, q, hgen⟩ :=
    TauCeti.Module.IsGenerator.exists_sum_eq_one (R := B) (M := e.FwdBimodule)
  let hMor (i : Fin n) (x : e.eqv.functor.obj M) : ModuleCat.of A A ⟶ M :=
    e.eqv.fullyFaithfulFunctor.preimage (ModuleCat.ofHom
      (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) x ∘ₗ β i ∘ₗ
        (FwdBimodule.equiv e).toLinearMap))
  let mCoord (i : Fin n) (x : e.eqv.functor.obj M) : M := (hMor i x).hom 1
  have hm_map (i : Fin n) (x : e.eqv.functor.obj M) :
      e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M (mCoord i x))) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) x ∘ₗ β i ∘ₗ
          (FwdBimodule.equiv e).toLinearMap) := by
    have hm_hom : ModuleCat.ofHom (LinearMap.toSpanSingleton A M (mCoord i x)) = hMor i x :=
      ModuleCat.hom_ext <| LinearMap.ext fun a ↦ by
        change a • (hMor i x).hom 1 = (hMor i x).hom a
        rw [← (hMor i x).hom.map_smul a 1, smul_eq_mul, mul_one]
    rw [hm_hom]; exact e.eqv.fullyFaithfulFunctor.map_preimage _
  let ψ : e.eqv.functor.obj M → TauCeti.BalancedTensorProduct R A e.FwdBimodule M :=
    fun x ↦ ∑ i : Fin n, TauCeti.BalancedTensorProduct.tmul R A (q i) (mCoord i x)
  -- Step 2: Verify `ψ` is a right inverse to `e.balancedTensorMap M`.
  have hright (x : e.eqv.functor.obj M) : e.balancedTensorMap M (ψ x) = x := by
    simp only [ψ, map_sum, balancedTensorMap_tmul, hm_map]
    have heval (i : Fin n) :
        (ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) x ∘ₗ β i ∘ₗ
          (FwdBimodule.equiv e).toLinearMap)).hom ((FwdBimodule.equiv e).symm (q i)) =
        β i (q i) • x := by
      change β i (FwdBimodule.equiv e ((FwdBimodule.equiv e).symm (q i))) • x = β i (q i) • x
      rw [(FwdBimodule.equiv e).apply_symm_apply]
    simp_rw [heval, ← Finset.sum_smul, hgen, one_smul]
  -- Step 3: Show `ψ` is additive so left-inversion reduces to pure tensors.
  have hψ_add (x₁ x₂ : e.eqv.functor.obj M) : ψ (x₁ + x₂) = ψ x₁ + ψ x₂ := by
    have hm_add (i : Fin n) : mCoord i (x₁ + x₂) = mCoord i x₁ + mCoord i x₂ := by
      have hspan_add :
          ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) (x₁ + x₂) ∘ₗ
            β i ∘ₗ (FwdBimodule.equiv e).toLinearMap) =
          ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) x₁ ∘ₗ
            β i ∘ₗ (FwdBimodule.equiv e).toLinearMap) +
          ModuleCat.ofHom (LinearMap.toSpanSingleton B (e.eqv.functor.obj M) x₂ ∘ₗ
            β i ∘ₗ (FwdBimodule.equiv e).toLinearMap) := by
        rw [LinearMap.toSpanSingleton_add, LinearMap.add_comp, ModuleCat.ofHom_add]
      have hpre : hMor i (x₁ + x₂) = hMor i x₁ + hMor i x₂ :=
        e.eqv.fullyFaithfulFunctor.map_injective (by
          rw [Functor.map_add]; dsimp only [hMor]
          rw [e.eqv.fullyFaithfulFunctor.map_preimage, e.eqv.fullyFaithfulFunctor.map_preimage,
            e.eqv.fullyFaithfulFunctor.map_preimage, hspan_add])
      change (hMor i (x₁ + x₂)).hom 1 = (hMor i x₁).hom 1 + (hMor i x₂).hom 1
      rw [hpre, ModuleCat.hom_add, LinearMap.add_apply]
    simp only [ψ, hm_add, TauCeti.BalancedTensorProduct.tmul_add, Finset.sum_add_distrib]
  -- Step 4: Verify `ψ (e.balancedTensorMap M z) = z` by `BalancedTensorProduct` induction.
  have hleft (z : TauCeti.BalancedTensorProduct R A e.FwdBimodule M) :
      ψ (e.balancedTensorMap M z) = z := by
    induction z using TauCeti.BalancedTensorProduct.induction_on with
    | ht q₀ m₀ =>
      let aCoord (i : Fin n) : A := ((FwdBimodule.endAlgEquiv e).symm
        (LinearMap.toSpanSingleton B e.FwdBimodule q₀ ∘ₗ β i)).unop
      have ha_smul (i : Fin n) (q' : e.FwdBimodule) :
          MulOpposite.op (aCoord i) • q' = β i q' • q₀ := by
        let gEnd := LinearMap.toSpanSingleton B e.FwdBimodule q₀ ∘ₗ β i
        have happ := congrArg (fun g : Module.End B e.FwdBimodule ↦ g q')
          ((FwdBimodule.endAlgEquiv e).apply_symm_apply gEnd)
        rw [FwdBimodule.endAlgEquiv_apply] at happ
        exact MulOpposite.op_unop ((FwdBimodule.endAlgEquiv e).symm gEnd) ▸ happ
      have hm_eq (i : Fin n) :
          mCoord i (e.balancedTensorMap M (TauCeti.BalancedTensorProduct.tmul R A q₀ m₀)) =
            aCoord i • m₀ := by
        have hF_eq : e.eqv.functor.map (hMor i
            (e.balancedTensorMap M (TauCeti.BalancedTensorProduct.tmul R A q₀ m₀))) =
            e.eqv.functor.map (ModuleCat.ofHom
              (LinearMap.toSpanSingleton A M (aCoord i • m₀))) := by
          dsimp only [hMor]; rw [e.eqv.fullyFaithfulFunctor.map_preimage]
          refine ModuleCat.hom_ext (LinearMap.ext fun q' ↦ ?_)
          let fSpan := (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m₀))).hom
          change β i (FwdBimodule.equiv e q') •
              e.balancedTensorMap M (TauCeti.BalancedTensorProduct.tmul R A q₀ m₀) =
            (e.eqv.functor.map (ModuleCat.ofHom
              (LinearMap.toSpanSingleton A M (aCoord i • m₀)))).hom q'
          rw [balancedTensorMap_tmul, ← fSpan.map_smul]
          have hq'_eq : β i (FwdBimodule.equiv e q') • (FwdBimodule.equiv e).symm q₀ =
              (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.mulRight A (aCoord i)))).hom q' := by
            simpa [map_smul] using
              (congrArg (FwdBimodule.equiv e).symm (ha_smul i (FwdBimodule.equiv e q'))).symm
          rw [hq'_eq]
          change fSpan ((e.eqv.functor.map (ModuleCat.ofHom
            (LinearMap.mulRight A (aCoord i)))).hom q') = _
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
            ← ModuleCat.ofHom_comp, ← toSpanSingleton_comp_mulRight]
        change (hMor i _).hom 1 = aCoord i • m₀
        rw [e.eqv.fullyFaithfulFunctor.map_injective hF_eq]; exact one_smul A (aCoord i • m₀)
      have htmul_sum (f : Fin n → e.FwdBimodule) :
          (∑ i : Fin n, TauCeti.BalancedTensorProduct.tmul R A (f i) m₀) =
            TauCeti.BalancedTensorProduct.tmul R A (∑ i : Fin n, f i) m₀ := by
        simp_rw [← TauCeti.BalancedTensorProduct.mk_apply]
        exact (map_sum ((TauCeti.BalancedTensorProduct.mk R A).flip m₀) f Finset.univ).symm
      calc ψ (e.balancedTensorMap M (TauCeti.BalancedTensorProduct.tmul R A q₀ m₀))
        _ = ∑ i : Fin n, TauCeti.BalancedTensorProduct.tmul R A (q i) (aCoord i • m₀) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hm_eq i]
        _ = ∑ i : Fin n,
              TauCeti.BalancedTensorProduct.tmul R A (MulOpposite.op (aCoord i) • q i) m₀ :=
            Finset.sum_congr rfl fun _ _ ↦ (TauCeti.BalancedTensorProduct.balance R A _ _ _).symm
        _ = TauCeti.BalancedTensorProduct.tmul R A
              (∑ i : Fin n, MulOpposite.op (aCoord i) • q i) m₀ :=
            htmul_sum fun i ↦ MulOpposite.op (aCoord i) • q i
        _ = TauCeti.BalancedTensorProduct.tmul R A q₀ m₀ := by
            simp_rw [ha_smul, ← Finset.sum_smul, hgen, one_smul]
    | ha z₁ z₂ hz₁ hz₂ => rw [map_add, hψ_add, hz₁, hz₂]
  exact Function.bijective_iff_has_inverse.mpr ⟨ψ, hleft, hright⟩

/-- **Morita II (Balanced Tensor Realization).** Over `[CommRing R]`, `(q, m) ↦ F(a ↦ a • m)(q)`
descends to `TauCeti.BalancedTensorProduct R A e.FwdBimodule M ≃ₗ[B] e.eqv.functor.obj M`. -/
noncomputable def balancedTensorEquiv (e : MoritaEquivalence R A B) (M : ModuleCat.{u} A) :
    TauCeti.BalancedTensorProduct R A e.FwdBimodule M ≃ₗ[B] (e.eqv.functor.obj M : Type u) :=
  LinearEquiv.ofBijective (e.balancedTensorMap M) (e.balancedTensorMap_bijective M)

/-- Evaluation of `e.balancedTensorEquiv M` on a pure tensor `q ⊗_A m`. -/
@[simp, grind =] theorem balancedTensorEquiv_tmul (e : MoritaEquivalence R A B)
    (M : ModuleCat.{u} A) (q : e.FwdBimodule) (m : M) :
    e.balancedTensorEquiv M (TauCeti.BalancedTensorProduct.tmul R A q m) =
      (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))).hom
        ((FwdBimodule.equiv e).symm q) := e.balancedTensorMap_tmul M q m

private noncomputable def balancedTensorLinearMap (e : MoritaEquivalence R A B)
    {M N : ModuleCat.{u} A} (φ : M ⟶ N) :
    TauCeti.BalancedTensorProduct R A e.FwdBimodule M →ₗ[B]
      TauCeti.BalancedTensorProduct R A e.FwdBimodule N where
  toFun := TauCeti.BalancedTensorProduct.map LinearMap.id (φ.hom.restrictScalars R)
    (fun _ _ ↦ rfl) (fun a m ↦ φ.hom.map_smul a m)
  map_add' := map_add _
  map_smul' b z := TauCeti.BalancedTensorProduct.map_smul_left B LinearMap.id
    (φ.hom.restrictScalars R) (fun _ _ ↦ rfl) (fun a m ↦ φ.hom.map_smul a m) (fun _ _ ↦ rfl) b z

/-- Covariant balanced tensor functor `e.FwdBimodule ⊗_A - : ModuleCat.{u} A ⥤ ModuleCat.{u} B`. -/
noncomputable def balancedTensorFunctor (e : MoritaEquivalence R A B) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (TauCeti.BalancedTensorProduct R A e.FwdBimodule M)
  map φ := ModuleCat.ofHom (balancedTensorLinearMap e φ)
  map_id M := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ congrArg (fun f ↦ f z)
    (TauCeti.BalancedTensorProduct.map_id (k := R) (A := A) (M := e.FwdBimodule) (N := M))
  map_comp φ ψ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ congrArg (fun f ↦ f z)
    (TauCeti.BalancedTensorProduct.map_comp LinearMap.id (φ.hom.restrictScalars R)
      LinearMap.id (ψ.hom.restrictScalars R) (fun _ _ ↦ rfl) (fun a m ↦ φ.hom.map_smul a m)
      (fun _ _ ↦ rfl) (fun a m ↦ ψ.hom.map_smul a m))

/-- **Naturality of Morita II (Balanced Tensor Realization).** Over `[CommRing R]`,
`e.balancedTensorEquiv` assembles into `e.eqv.functor ≅ e.balancedTensorFunctor`. -/
noncomputable def functorIsoBalancedTensor (e : MoritaEquivalence R A B) :
    e.eqv.functor ≅ e.balancedTensorFunctor :=
  (NatIso.ofComponents (fun M ↦ (e.balancedTensorEquiv M).toModuleIso)
    fun {M N} φ ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      induction z using TauCeti.BalancedTensorProduct.induction_on with
      | ht q m =>
        have htmul : balancedTensorLinearMap e φ (TauCeti.BalancedTensorProduct.tmul R A q m) =
            TauCeti.BalancedTensorProduct.tmul R A q (φ.hom m) :=
          TauCeti.BalancedTensorProduct.map_tmul LinearMap.id (φ.hom.restrictScalars R)
            (fun _ _ ↦ rfl) (fun a m' ↦ φ.hom.map_smul a m') q m
        change e.balancedTensorEquiv N
            (balancedTensorLinearMap e φ (TauCeti.BalancedTensorProduct.tmul R A q m)) =
          (e.eqv.functor.map φ).hom
            (e.balancedTensorEquiv M (TauCeti.BalancedTensorProduct.tmul R A q m))
        rw [htmul, balancedTensorEquiv_tmul, balancedTensorEquiv_tmul,
          ← LinearMap.comp_toSpanSingleton, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom,
          Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
      | ha x y hx hy =>
        change e.balancedTensorEquiv N (balancedTensorLinearMap e φ (x + y)) =
          (e.eqv.functor.map φ).hom (e.balancedTensorEquiv M (x + y))
        rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy).symm

/-- Dual balanced tensor realization
`TauCeti.BalancedTensorProduct R B e.InvBimodule N ≃ₗ[A] e.eqv.inverse.obj N`. -/
noncomputable def invBalancedTensorEquiv (e : MoritaEquivalence R A B) (N : ModuleCat.{u} B) :
    let _ := FwdBimodule.balancedTensorModule (e.symm R) N
    TauCeti.BalancedTensorProduct R B e.InvBimodule N ≃ₗ[A] (e.eqv.inverse.obj N : Type u) :=
  (e.symm R).balancedTensorEquiv N

/-- Evaluation of `e.invBalancedTensorEquiv N` on a pure tensor `p ⊗_B n`. -/
@[simp, grind =] theorem invBalancedTensorEquiv_tmul (e : MoritaEquivalence R A B)
    (N : ModuleCat.{u} B) (p : e.InvBimodule) (n : N) :
    e.invBalancedTensorEquiv N (TauCeti.BalancedTensorProduct.tmul R B p n) =
      (e.eqv.inverse.map (ModuleCat.ofHom (LinearMap.toSpanSingleton B N n))).hom
        ((InvBimodule.equiv e).symm p) := (e.symm R).balancedTensorEquiv_tmul N p n

/-- Natural isomorphism `e.eqv.inverse ≅ (e.symm R).balancedTensorFunctor`. -/
noncomputable def inverseIsoBalancedTensor (e : MoritaEquivalence R A B) :
    e.eqv.inverse ≅ (e.symm R).balancedTensorFunctor := (e.symm R).functorIsoBalancedTensor

/-- **Morita bimodule cancellation `Q_e ⊗_A P_e ≃ₗ[B] B`.** -/
noncomputable def fwdInvBalancedTensorEquiv (e : MoritaEquivalence R A B) :
    TauCeti.BalancedTensorProduct R A e.FwdBimodule e.InvBimodule ≃ₗ[B] B :=
  let cR := TauCeti.BalancedTensorProduct.congr (LinearEquiv.refl R e.FwdBimodule)
    ((InvBimodule.equiv e).symm.restrictScalars R) (fun _ _ ↦ rfl)
    (fun a p ↦ ((InvBimodule.equiv e).symm).map_smul a p)
  have hcongr : TauCeti.BalancedTensorProduct R A e.FwdBimodule e.InvBimodule ≃ₗ[B]
      TauCeti.BalancedTensorProduct R A e.FwdBimodule (e.eqv.inverse.obj (ModuleCat.of B B)) :=
    { toFun := cR, invFun := cR.symm, left_inv := cR.left_inv, right_inv := cR.right_inv
      map_add' := cR.map_add
      map_smul' b z := TauCeti.BalancedTensorProduct.congr_smul_left B
        (LinearEquiv.refl R e.FwdBimodule) ((InvBimodule.equiv e).symm.restrictScalars R)
        (fun _ _ ↦ rfl) (fun a p ↦ ((InvBimodule.equiv e).symm).map_smul a p) (fun _ _ ↦ rfl) b z }
  hcongr.trans ((e.balancedTensorEquiv (e.eqv.inverse.obj (ModuleCat.of B B))).trans
    (e.eqv.counitIso.app (ModuleCat.of B B)).toLinearEquiv)

/-- **Morita bimodule cancellation `P_e ⊗_B Q_e ≃ₗ[A] A`.** -/
noncomputable def invFwdBalancedTensorEquiv (e : MoritaEquivalence R A B) :
    let _ := FwdBimodule.balancedTensorModule (e.symm R) e.FwdBimodule
    TauCeti.BalancedTensorProduct R B e.InvBimodule e.FwdBimodule ≃ₗ[A] A :=
  (e.symm R).fwdInvBalancedTensorEquiv

end BalancedTensorRealization

/-! ### 5. Morita III(2): Commutative Morita–Picard Isomorphism `MoritaAut R R ≃* CommRing.Pic R` -/

section CommutativePicard
variable {R : Type u} [CommRing R]

/-- Over a commutative ring `R`, for any `e : MoritaEquivalence R R R`, the right `R`-action on
`e.FwdBimodule` coincides with its left `R`-action (`MulOpposite.op r • q = r • q`). -/
@[simp, grind =] theorem FwdBimodule.op_smul_eq_smul (e : MoritaEquivalence R R R) (r : R)
    (q : e.FwdBimodule) : MulOpposite.op r • q = r • q := IsScalarTower.algebraMap_smul Rᵐᵒᵖ r q

/-- Over `[CommRing R]`, `TauCeti.BalancedTensorProduct R R e.FwdBimodule M` coincides `R`-linearly
with `e.FwdBimodule ⊗[R] M`. -/
noncomputable def FwdBimodule.balancedTensorEquivTensor (e : MoritaEquivalence R R R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    e.FwdBimodule ⊗[R] M ≃ₗ[R] TauCeti.BalancedTensorProduct R R e.FwdBimodule M :=
  LinearEquiv.ofLinearMap (TauCeti.BalancedTensorProduct.mkQ R R)
    (TauCeti.BalancedTensorProduct.lift (TensorProduct.mk R e.FwdBimodule M) fun r q m ↦ by
      rw [TensorProduct.mk_apply, TensorProduct.mk_apply, FwdBimodule.op_smul_eq_smul,
        TensorProduct.smul_tmul])
    (TauCeti.BalancedTensorProduct.hom_ext fun q m ↦ by
      change TauCeti.BalancedTensorProduct.mkQ R R (TauCeti.BalancedTensorProduct.lift _ _
        (TauCeti.BalancedTensorProduct.tmul R R q m)) = TauCeti.BalancedTensorProduct.tmul R R q m
      rw [TauCeti.BalancedTensorProduct.lift_tmul, TensorProduct.mk_apply,
        TauCeti.BalancedTensorProduct.mkQ_tmul])
    (TensorProduct.ext' fun q m ↦ by
      change TauCeti.BalancedTensorProduct.lift _ _
        (TauCeti.BalancedTensorProduct.mkQ R R (q ⊗ₜ[R] m)) = q ⊗ₜ[R] m
      rw [TauCeti.BalancedTensorProduct.mkQ_tmul, TauCeti.BalancedTensorProduct.lift_tmul,
        TensorProduct.mk_apply])

/-- Evaluation of `FwdBimodule.balancedTensorEquivTensor e M` on a pure tensor `q ⊗ₜ[R] m`. -/
@[simp, grind =] theorem FwdBimodule.balancedTensorEquivTensor_tmul (e : MoritaEquivalence R R R)
    {M : Type*} [AddCommGroup M] [Module R M] (q : e.FwdBimodule) (m : M) :
    FwdBimodule.balancedTensorEquivTensor e M (q ⊗ₜ[R] m) =
      TauCeti.BalancedTensorProduct.tmul R R q m := TauCeti.BalancedTensorProduct.mkQ_tmul R R q m

/-- Evaluation of `(FwdBimodule.balancedTensorEquivTensor e M).symm` on a pure balanced tensor. -/
@[simp, grind =] theorem FwdBimodule.balancedTensorEquivTensor_symm_tmul
    (e : MoritaEquivalence R R R) {M : Type*} [AddCommGroup M] [Module R M] (q : e.FwdBimodule)
    (m : M) : (FwdBimodule.balancedTensorEquivTensor e M).symm
      (TauCeti.BalancedTensorProduct.tmul R R q m) = q ⊗ₜ[R] m := by
  change TauCeti.BalancedTensorProduct.lift (TensorProduct.mk R e.FwdBimodule M) _
    (TauCeti.BalancedTensorProduct.tmul R R q m) = q ⊗ₜ[R] m
  rw [TauCeti.BalancedTensorProduct.lift_tmul, TensorProduct.mk_apply]

/-- Over a commutative ring `R`, `e.FwdBimodule ⊗[R] M ≃ₗ[R] e.eqv.functor.obj M`. -/
noncomputable def commTensorEquiv (e : MoritaEquivalence R R R) (M : ModuleCat.{u} R) :
    e.FwdBimodule ⊗[R] (M : Type u) ≃ₗ[R] (e.eqv.functor.obj M : Type u) :=
  (FwdBimodule.balancedTensorEquivTensor e M).trans (LinearEquiv.ofBijective
    (TauCeti.BalancedTensorProduct.lift (FwdBimodule.evalBilinear e M)
      (FwdBimodule.evalBilinear_balanced e M)) (e.balancedTensorMap_bijective M))

/-- Evaluation of `e.commTensorEquiv M` on a pure tensor `q ⊗ₜ[R] m`. -/
@[simp, grind =] theorem commTensorEquiv_tmul (e : MoritaEquivalence R R R) (M : ModuleCat.{u} R)
    (q : e.FwdBimodule) (m : M) : e.commTensorEquiv M (q ⊗ₜ[R] m) =
      (e.eqv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))).hom
        ((FwdBimodule.equiv e).symm q) := by
  change TauCeti.BalancedTensorProduct.lift (FwdBimodule.evalBilinear e M)
    (FwdBimodule.evalBilinear_balanced e M) (FwdBimodule.balancedTensorEquivTensor e M (q ⊗ₜ[R] m))
      = _
  rw [FwdBimodule.balancedTensorEquivTensor_tmul, TauCeti.BalancedTensorProduct.lift_tmul]; rfl

/-- Over a commutative ring `R`, `e.FwdBimodule` of `e : MoritaEquivalence R R R` is invertible. -/
instance instInvertibleFwdBimodule (e : MoritaEquivalence R R R) :
    Module.Invertible R e.FwdBimodule :=
  Module.Invertible.left ((e.commTensorEquiv (e.eqv.inverse.obj (ModuleCat.of R R))).trans
    (e.eqv.counitIso.app (ModuleCat.of R R)).toLinearEquiv)

/-- Covariant tensor functor `L ⊗[R] - : ModuleCat.{u} R ⥤ ModuleCat.{u} R`. -/
def lTensorModuleFunctor (L : Type u) [AddCommGroup L] [Module R L] :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (L ⊗[R] M)
  map φ := ModuleCat.ofHom (φ.hom.lTensor L)
  map_id _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl

/-- `L ⊗[R] - : ModuleCat.{u} R ⥤ ModuleCat.{u} R` is an `R`-linear functor. -/
instance instLinearLTensorModuleFunctor (L : Type u) [AddCommGroup L] [Module R L] :
    (lTensorModuleFunctor (R := R) L).Linear R where
  map_smul φ r := ModuleCat.hom_ext (TensorProduct.ext' fun l m ↦ by
    change l ⊗ₜ[R] ((r • φ).hom m) = (r • ModuleCat.ofHom (φ.hom.lTensor L)).hom (l ⊗ₜ[R] m); simp)

private noncomputable def functorIsoLTensor (e : MoritaEquivalence R R R) :
    e.eqv.functor ≅ lTensorModuleFunctor (R := R) e.FwdBimodule :=
  (NatIso.ofComponents (fun M ↦ (e.commTensorEquiv M).toModuleIso) fun {M N} φ ↦
    ModuleCat.hom_ext (TensorProduct.ext' fun q m ↦ by
      change e.commTensorEquiv N (q ⊗ₜ[R] φ.hom m) =
        (e.eqv.functor.map φ).hom (e.commTensorEquiv M (q ⊗ₜ[R] m))
      simp only [commTensorEquiv_tmul, ← LinearMap.comp_toSpanSingleton, ModuleCat.ofHom_comp,
        ModuleCat.ofHom_hom, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply])).symm

/-- Every invertible `R`-module `L : Type u` (`[Module.Invertible R L]`) induces an `R`-Morita
autoequivalence `MoritaEquivalence R R R` with forward functor `M ↦ L ⊗[R] M`. -/
noncomputable def ofInvertibleModule (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] : MoritaEquivalence R R R where
  eqv :=
    let eL := Module.Invertible.linearEquiv R L
    let eR := TensorProduct.comm R L (Module.Dual R L) ≪≫ₗ eL
    CategoryTheory.Equivalence.mk (lTensorModuleFunctor (R := R) L)
      (lTensorModuleFunctor (R := R) (Module.Dual R L))
      (NatIso.ofComponents (fun M ↦ (Module.Invertible.leftCancelEquiv M eL).symm.toModuleIso)
        fun {M N} φ ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
          have h1 := LinearMap.congr_fun
            (Module.Invertible.leftCancelEquiv_comp_lTensor_comp_symm eL φ.hom) m
          change (Module.Invertible.leftCancelEquiv N eL).symm (φ.hom m) =
            (φ.hom.lTensor L).lTensor (Module.Dual R L)
              ((Module.Invertible.leftCancelEquiv M eL).symm m)
          exact (congrArg (Module.Invertible.leftCancelEquiv N eL).symm h1.symm).trans
            ((Module.Invertible.leftCancelEquiv N eL).symm_apply_apply _))
      (NatIso.ofComponents (fun N ↦ (Module.Invertible.leftCancelEquiv N eR).toModuleIso)
        fun {M N} φ ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
          obtain ⟨y, rfl⟩ := (Module.Invertible.leftCancelEquiv M eR).symm.surjective z
          have h1 := LinearMap.congr_fun
            (Module.Invertible.leftCancelEquiv_comp_lTensor_comp_symm eR φ.hom) y
          change Module.Invertible.leftCancelEquiv N eR
              ((φ.hom.lTensor (Module.Dual R L)).lTensor L
                ((Module.Invertible.leftCancelEquiv M eR).symm y)) =
            φ.hom (Module.Invertible.leftCancelEquiv M eR
              ((Module.Invertible.leftCancelEquiv M eR).symm y))
          rw [(Module.Invertible.leftCancelEquiv M eR).apply_symm_apply]; exact h1)
  linear := instLinearLTensorModuleFunctor L

/-- The forward functor of `ofInvertibleModule L` is `lTensorModuleFunctor L`. -/
@[simp, grind =] theorem ofInvertibleModule_functor (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] :
    (ofInvertibleModule (R := R) L).eqv.functor = lTensorModuleFunctor (R := R) L := (rfl)

private def lTensorModuleFunctorCongr {L₁ L₂ : Type u} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (e : L₁ ≃ₗ[R] L₂) :
    lTensorModuleFunctor (R := R) L₁ ≅ lTensorModuleFunctor (R := R) L₂ :=
  NatIso.ofComponents (fun M ↦ (e.rTensor M).toModuleIso)
    fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

end CommutativePicard
end MoritaEquivalence

namespace MoritaAut
section PicardEquiv
variable {R : Type u} [CommRing R]

variable (R) in
private noncomputable def toPicFun : MoritaAut R R → CommRing.Pic R :=
  Quotient.lift (s := MoritaEquivalence.natIsoSetoid R R R)
    (fun e ↦ CommRing.Pic.mk R e.FwdBimodule) fun e₁ e₂ ⟨α⟩ ↦ CommRing.Pic.mk_eq_mk_iff.mpr
      ⟨(MoritaEquivalence.FwdBimodule.equiv e₁).symm.trans
        ((α.app (ModuleCat.of R R)).toLinearEquiv.trans (MoritaEquivalence.FwdBimodule.equiv e₂))⟩

private theorem toPicFun_mk (e : MoritaEquivalence R R R) :
    toPicFun R (mk e) = CommRing.Pic.mk R e.FwdBimodule := (rfl)

variable (R) in
/-- **Morita III(2) (Morita–Picard Group Isomorphism).** Over any commutative ring `R : Type u`,
sending `[e] ∈ MoritaAut R R` to `CommRing.Pic.mk R e.FwdBimodule` defines a group isomorphism
`MoritaAut R R ≃* CommRing.Pic R`, with inverse `[L] ↦ mk (ofInvertibleModule L)`. -/
noncomputable def equivPic : MoritaAut R R ≃* CommRing.Pic R where
  toFun := toPicFun R
  invFun c := mk (MoritaEquivalence.ofInvertibleModule (R := R) c)
  left_inv := ind fun e ↦ by
    rw [toPicFun_mk, mk_eq_mk_iff, MoritaEquivalence.ofInvertibleModule_functor]
    exact ⟨MoritaEquivalence.lTensorModuleFunctorCongr
      (CommRing.Pic.mk.linearEquiv R e.FwdBimodule) ≪≫ e.functorIsoLTensor.symm⟩
  right_inv c := by
    rw [toPicFun_mk]
    exact CommRing.Pic.mk_eq_iff.mpr
      ⟨(MoritaEquivalence.FwdBimodule.equiv
        (MoritaEquivalence.ofInvertibleModule (R := R) c)).symm.trans (TensorProduct.rid R c)⟩
  map_mul' := ind₂ fun e₁ e₂ ↦ by
    rw [mk_mul_mk, toPicFun_mk, toPicFun_mk, toPicFun_mk, ← CommRing.Pic.mk_tensor,
      CommRing.Pic.mk_eq_mk_iff]
    exact ⟨(MoritaEquivalence.FwdBimodule.equiv (e₂.trans R e₁)).symm.trans
      ((e₁.commTensorEquiv (e₂.eqv.functor.obj (ModuleCat.of R R))).symm.trans
        ((MoritaEquivalence.FwdBimodule.equiv e₂).lTensor e₁.FwdBimodule))⟩

/-- Evaluation of `MoritaAut.equivPic R` on `mk e` is `CommRing.Pic.mk R e.FwdBimodule`. -/
@[simp, grind =] theorem equivPic_mk (e : MoritaEquivalence R R R) :
    equivPic R (mk e) = CommRing.Pic.mk R e.FwdBimodule := (rfl)

/-- Evaluation of `(MoritaAut.equivPic R).symm` on `c` is `mk (ofInvertibleModule c)`. -/
@[simp, grind =] theorem equivPic_symm_apply (c : CommRing.Pic R) :
    (equivPic R).symm c = mk (MoritaEquivalence.ofInvertibleModule (R := R) c) := (rfl)

/-- Evaluating `(MoritaAut.equivPic R).symm` on `CommRing.Pic.mk R L` yields
`mk (ofInvertibleModule L)`. -/
@[grind =] theorem equivPic_symm_mk (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] : (equivPic R).symm (CommRing.Pic.mk R L) =
      mk (MoritaEquivalence.ofInvertibleModule (R := R) L) := by
  rw [equivPic_symm_apply, mk_eq_mk_iff, MoritaEquivalence.ofInvertibleModule_functor,
    MoritaEquivalence.ofInvertibleModule_functor]
  exact ⟨MoritaEquivalence.lTensorModuleFunctorCongr (CommRing.Pic.mk.linearEquiv R L)⟩

end PicardEquiv
end MoritaAut

/-! ### 6. Morita III(3): Sharpness of `R`-Linearity (`MoritaAut ℂ ℂ` vs `MoritaAut ℤ ℂ`) -/

/-- Complex conjugation `z ↦ starRingEnd ℂ z` packaged as a `ℤ`-algebra automorphism `ℂ ≃ₐ[ℤ] ℂ`. -/
def Complex.conjIntAlgEquiv : ℂ ≃ₐ[ℤ] ℂ :=
  { toFun := starRingEnd ℂ, invFun := starRingEnd ℂ, left_inv := Complex.conj_conj,
    right_inv := Complex.conj_conj, map_mul' := map_mul _, map_add' := map_add _,
    commutes' := fun _ ↦ by simp }

/-- Evaluation of `Complex.conjIntAlgEquiv` at `z : ℂ` is complex conjugation `conj z`. -/
@[simp, grind =] theorem Complex.conjIntAlgEquiv_apply (z : ℂ) :
    Complex.conjIntAlgEquiv z = conj z := (rfl)

/-- `Complex.conjIntAlgEquiv` is its own inverse. -/
@[simp, grind =] theorem Complex.conjIntAlgEquiv_symm :
    Complex.conjIntAlgEquiv.symm = Complex.conjIntAlgEquiv := by ext; rfl

/-- The square of `Complex.conjIntAlgEquiv` in `ℂ ≃ₐ[ℤ] ℂ` is `1`. -/
@[simp, grind =] theorem Complex.conjIntAlgEquiv_sq :
    Complex.conjIntAlgEquiv * Complex.conjIntAlgEquiv = 1 := by ext z; exact Complex.conj_conj z

namespace MoritaAut

/-- **Triviality of `ℂ`-linear Morita autoequivalences of `ℂ`.** Since `ℂ` is a field,
`MoritaAut ℂ ℂ` is a subsingleton via `MoritaAut.equivPic ℂ`. -/
scoped instance instSubsingletonComplex : Subsingleton (MoritaAut ℂ ℂ) :=
  (equivPic ℂ).toEquiv.subsingleton

/-- `ℤ`-linear Morita autoequivalence of `ℂ` induced by complex conjugation. -/
noncomputable def complexConjInt : MoritaAut ℤ ℂ := ofAlgEquivHom ℤ ℂ Complex.conjIntAlgEquiv

/-- Definitional equation for `MoritaAut.complexConjInt`. -/
theorem complexConjInt_def : complexConjInt = ofAlgEquivHom ℤ ℂ Complex.conjIntAlgEquiv := (rfl)

/-- `MoritaAut.complexConjInt` has order dividing `2` (`complexConjInt ^ 2 = 1`). -/
@[simp, grind =] theorem complexConjInt_sq : complexConjInt ^ 2 = 1 := by
  rw [sq, complexConjInt_def, ← map_mul, Complex.conjIntAlgEquiv_sq, map_one]

/-- **Sharpness of `R`-linearity (`complexConjInt ≠ 1` in `MoritaAut ℤ ℂ`).** Scalar restriction
along complex conjugation is not naturally isomorphic to `𝟭 (ModuleCat ℂ)`: naturality against
multiplication by `Complex.I` on `ℂ` forces `-I * α_ℂ(1) = I * α_ℂ(1)` and `α_ℂ(1) = 0`. -/
theorem complexConjInt_ne_one : complexConjInt ≠ 1 := by
  intro h
  rw [complexConjInt_def, ofAlgEquivHom_apply, one_def, mk_eq_mk_iff] at h
  obtain ⟨α⟩ := h
  let C_mod : ModuleCat ℂ := ModuleCat.of ℂ ℂ
  let μI : C_mod ⟶ C_mod := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ ℂ Complex.I)
  let F_mod : ModuleCat ℂ :=
    (MoritaEquivalence.ofAlgEquiv Complex.conjIntAlgEquiv).eqv.functor.obj C_mod
  let fα : (F_mod : Type) →ₗ[ℂ] ℂ := (α.hom.app C_mod).hom
  let x1 : (F_mod : Type) := show ℂ from 1
  let xI : (F_mod : Type) := show ℂ from Complex.I
  have hx1_ne : x1 ≠ (0 : F_mod) := by change (1 : ℂ) ≠ (0 : ℂ); exact one_ne_zero
  have heval : fα (((MoritaEquivalence.ofAlgEquiv Complex.conjIntAlgEquiv).eqv.functor.map μI).hom
      x1) = μI.hom (fα x1) :=
    congrArg (fun f : F_mod ⟶ C_mod ↦ f.hom x1) (α.hom.naturality μI)
  have hμ : ((MoritaEquivalence.ofAlgEquiv Complex.conjIntAlgEquiv).eqv.functor.map μI).hom x1 =
      xI := one_smul ℂ Complex.I
  have hsmul : xI = (-Complex.I) • x1 := by
    change Complex.I = (Complex.conjIntAlgEquiv.symm (-Complex.I)) * (1 : ℂ)
    rw [Complex.conjIntAlgEquiv_symm, Complex.conjIntAlgEquiv_apply]; simp
  have hL : fα (((MoritaEquivalence.ofAlgEquiv Complex.conjIntAlgEquiv).eqv.functor.map μI).hom
      x1) = -Complex.I * fα x1 := by
    rw [hμ, hsmul, fα.map_smul]; exact smul_eq_mul (-Complex.I) (fα x1)
  have hR : μI.hom (fα x1) = Complex.I * fα x1 := by
    change fα x1 • Complex.I = Complex.I * fα x1; rw [smul_eq_mul, mul_comm]
  rw [hL, hR] at heval
  have hzero : ((2 : ℂ) * Complex.I) * fα x1 = 0 := by linear_combination -heval
  have ha1 : fα x1 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact hx1_ne ((α.app C_mod).toLinearEquiv.injective (ha1.trans (map_zero fα).symm))

/-- `MoritaAut ℤ ℂ` is nontrivial (`complexConjInt ≠ 1`), witnessing base-ring dependence. -/
scoped instance instNontrivialIntComplex : Nontrivial (MoritaAut ℤ ℂ) :=
  ⟨⟨complexConjInt, 1, complexConjInt_ne_one⟩⟩

end MoritaAut
end
