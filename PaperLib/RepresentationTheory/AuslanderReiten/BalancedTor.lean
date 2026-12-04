/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Balanced Tensor Functor and Sklyarenko's `Tor₁` Map for Auslander–Bridger Transpose

This module defines the covariant balanced tensor functor `X ↦ N ⊗_A X` on `ModuleCat.{u} A` and
its first left-derived functor `ModuleCat.torOneBalanced A N M`, and constructs Sklyarenko's
natural surjective homomorphism
`AuslanderReiten.homToTorOne : Hom_{Aᵐᵒᵖ}(Tr_{p₁}(M), N) →+ Tor₁^A(N, M)`
for a finite projective presentation `P₁ → P₀ → M → 0`, proving naturality, bimodule linearity,
and bijectivity when `p₁` is injective. All results hold unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ModuleCat.balancedTensorLeftFunctor`: covariant additive functor `X ↦ N ⊗_A X` on
  `ModuleCat.{u} A`.
* `ModuleCat.balancedTensorLeftNatTrans`: natural transformation in `N` for the balanced tensor
  functor.
* `ModuleCat.torOneBalanced`, `ModuleCat.torOneBalancedMap`: first left-derived balanced Tor group
  `Tor₁^A(N, M)` and its functoriality in `N`.
* `AuslanderReiten.balancedTensorDualEquiv`, `AuslanderReiten.transposeHomEquivKernel`:
  identifications of `N ⊗_A P` with `Hom_{Aᵐᵒᵖ}(P*, N)` and of `Hom_{Aᵐᵒᵖ}(Tr_{p₁}(M), N)`
  with `ker(1_N ⊗ p₁)`.
* `AuslanderReiten.homToTorOne`, `AuslanderReiten.homEquivTorOneBalanced`: Sklyarenko's map and its
  equivalence when `p₁` is injective.

## Main results

* `AuslanderReiten.homToTorOne_surjective`: Sklyarenko's map `ε_N` is always surjective.
* `AuslanderReiten.homToTorOne_naturality`, `AuslanderReiten.homToTorOne_bimodule_smul`:
  naturality in `N` and `(S, A)`-bimodule linearity.
* `AuslanderReiten.homToTorOne_bijective_of_injective`: when `p₁` is injective, `ε_N` is
  bijective.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Sections 2.1–2.6.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press (1995), Section IV.2.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.4.

## Tags

Auslander-Bridger transpose, balanced tensor product, Tor, projective presentation, Sklyarenko map
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TauCeti MulOpposite

section BalancedTensor

universe u v

/-- The additive functor `X ↦ N ⊗_A X` from `ModuleCat.{u} A` to `AddCommGrpCat.{max u v}`
defined via `TauCeti.BalancedTensorProduct ℤ A N X`. -/
@[expose] def balancedTensorLeftFunctor (A : Type u) (N : Type v) [Ring A] [AddCommGroup N]
    [Module Aᵐᵒᵖ N] : ModuleCat.{u} A ⥤ AddCommGrpCat.{max u v} where
  obj X := AddCommGrpCat.of (BalancedTensorProduct ℤ A N X)
  map f := AddCommGrpCat.ofHom
    (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N) (f.hom.restrictScalars ℤ)
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])).toAddMonoidHom
  map_id X := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ by
    have h : BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N)
        ((𝟙 X : X ⟶ X).hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
        (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) = LinearMap.id :=
      BalancedTensorProduct.hom_ext fun n x ↦ by
        simp only [BalancedTensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.restrictScalars_apply, hom_id]
    exact LinearMap.congr_fun h z
  map_comp {X Y Z} f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ by
    have h : BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N)
        ((f ≫ g).hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
        (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) =
      (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N)
        (g.hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
        (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])).comp
      (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N)
        (f.hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
        (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])) :=
      BalancedTensorProduct.hom_ext fun n x ↦ by
        have h1 := BalancedTensorProduct.map_tmul (k := ℤ) (A := A) (LinearMap.id : N →ₗ[ℤ] N)
          (f.hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) n x
        have h2 := BalancedTensorProduct.map_tmul (k := ℤ) (A := A) (LinearMap.id : N →ₗ[ℤ] N)
          (g.hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) n (f x)
        rw [LinearMap.comp_apply, h1]
        dsimp only [LinearMap.id_apply, LinearMap.restrictScalars_apply] at h2 ⊢
        rw [h2]
        exact BalancedTensorProduct.map_tmul (k := ℤ) (A := A) _ _ _ _ n x
    exact LinearMap.congr_fun h z

/-- Definitional formula for `ModuleCat.balancedTensorLeftFunctor`. -/
theorem balancedTensorLeftFunctor_def (A : Type u) (N : Type v) [Ring A] [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (X : ModuleCat.{u} A) :
    (balancedTensorLeftFunctor A N).obj X = AddCommGrpCat.of (BalancedTensorProduct ℤ A N X) := rfl

/-- Object action of `ModuleCat.balancedTensorLeftFunctor`. -/
theorem balancedTensorLeftFunctor_obj (A : Type u) (N : Type v) [Ring A] [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (X : ModuleCat.{u} A) :
    (balancedTensorLeftFunctor A N).obj X = AddCommGrpCat.of (BalancedTensorProduct ℤ A N X) := rfl

@[simp]
theorem balancedTensorLeftFunctor_map_tmul (A : Type u) (N : Type v) [Ring A] [AddCommGroup N]
    [Module Aᵐᵒᵖ N] {X Y : ModuleCat.{u} A} (f : X ⟶ Y) (n : N) (x : X) :
    (balancedTensorLeftFunctor A N).map f (BalancedTensorProduct.tmul ℤ A n x) =
      BalancedTensorProduct.tmul ℤ A n (f x) :=
  (BalancedTensorProduct.map_tmul (k := ℤ) (A := A) _ _ _ _ n x).trans rfl

private lemma balancedTensorLeftFunctor_ext {A : Type u} [Ring A] {N : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] {X : ModuleCat.{u} A} {Y : AddCommGrpCat.{max u v}}
    {F G : (balancedTensorLeftFunctor A N).obj X ⟶ Y}
    (h : ∀ n x, F (BalancedTensorProduct.tmul ℤ A n x) = G (BalancedTensorProduct.tmul ℤ A n x)) :
    F = G := by
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun (z : BalancedTensorProduct ℤ A N X) ↦ ?_
  have hhom : ∀ {H : (balancedTensorLeftFunctor A N).obj X ⟶ Y}
      (u v : BalancedTensorProduct ℤ A N X), H.hom (u + v) = H.hom u + H.hom v :=
    fun {H} u v ↦ H.hom.map_add u v
  induction z using BalancedTensorProduct.induction_on with
  | ht n x => exact h n x
  | ha u v hu hv => rw [hhom u v, hhom u v, hu, hv]

instance instAdditiveBalancedTensorLeftFunctor (A : Type u) (N : Type v) [Ring A]
    [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    (balancedTensorLeftFunctor A N).Additive where
  map_add {X Y} f g := balancedTensorLeftFunctor_ext fun n x ↦ by
    change ((balancedTensorLeftFunctor A N).map (f + g)) (BalancedTensorProduct.tmul ℤ A n x) =
      ((balancedTensorLeftFunctor A N).map f) (BalancedTensorProduct.tmul ℤ A n x) +
        ((balancedTensorLeftFunctor A N).map g) (BalancedTensorProduct.tmul ℤ A n x)
    rw [balancedTensorLeftFunctor_map_tmul, balancedTensorLeftFunctor_map_tmul,
      balancedTensorLeftFunctor_map_tmul]
    exact BalancedTensorProduct.tmul_add ℤ A n (f x) (g x)

/-- Natural transformation between balanced tensor functors induced by a right `A`-linear map
`g : N →ₗ[Aᵐᵒᵖ] N'`. -/
@[expose] def balancedTensorLeftNatTrans (A : Type u) [Ring A] {N N' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N'] (g : N →ₗ[Aᵐᵒᵖ] N') :
    balancedTensorLeftFunctor A N ⟶ balancedTensorLeftFunctor A N' where
  app X := AddCommGrpCat.ofHom
    (BalancedTensorProduct.map (A := A) (g.restrictScalars ℤ) (LinearMap.id : X →ₗ[ℤ] X)
      (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
      (fun _ _ ↦ rfl)).toAddMonoidHom
  naturality {X Y} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ by
    have h : (BalancedTensorProduct.map (A := A) (g.restrictScalars ℤ) (LinearMap.id : Y →ₗ[ℤ] Y)
        (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
        (fun _ _ ↦ rfl)).comp
        (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N) (f.hom.restrictScalars ℤ)
          (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])) =
      (BalancedTensorProduct.map (A := A) (LinearMap.id : N' →ₗ[ℤ] N') (f.hom.restrictScalars ℤ)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])).comp
        (BalancedTensorProduct.map (A := A) (g.restrictScalars ℤ) (LinearMap.id : X →ₗ[ℤ] X)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
          (fun _ _ ↦ rfl)) :=
      BalancedTensorProduct.hom_ext fun n x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        have h1 := BalancedTensorProduct.map_tmul (k := ℤ) (A := A) (LinearMap.id : N →ₗ[ℤ] N)
          (f.hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) n x
        have h2 := BalancedTensorProduct.map_tmul (k := ℤ) (A := A) (g.restrictScalars ℤ)
          (LinearMap.id : Y →ₗ[ℤ] Y)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
          (fun _ _ ↦ rfl) n (f x)
        have h3 := BalancedTensorProduct.map_tmul (k := ℤ) (A := A) (g.restrictScalars ℤ)
          (LinearMap.id : X →ₗ[ℤ] X)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
          (fun _ _ ↦ rfl) n x
        have h4 := BalancedTensorProduct.map_tmul (k := ℤ) (A := A) (LinearMap.id : N' →ₗ[ℤ] N')
          (f.hom.restrictScalars ℤ) (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) (g n) x
        rw [h1]; dsimp only [LinearMap.id_apply, LinearMap.restrictScalars_apply]
        rw [h2, h3]; dsimp only [LinearMap.id_apply, LinearMap.restrictScalars_apply]; rw [h4]; rfl
    exact LinearMap.congr_fun h z

@[simp]
theorem balancedTensorLeftNatTrans_app_tmul (A : Type u) [Ring A] {N N' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    (g : N →ₗ[Aᵐᵒᵖ] N') (X : ModuleCat.{u} A) (n : N) (x : X) :
    (balancedTensorLeftNatTrans A g).app X (BalancedTensorProduct.tmul ℤ A n x) =
      BalancedTensorProduct.tmul ℤ A (g n) x :=
  (BalancedTensorProduct.map_tmul (k := ℤ) (A := A) _ _ _ _ n x).trans rfl

@[simp]
theorem balancedTensorLeftNatTrans_id (A : Type u) [Ring A] (N : Type v)
    [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    balancedTensorLeftNatTrans A (LinearMap.id : N →ₗ[Aᵐᵒᵖ] N) =
      𝟙 (balancedTensorLeftFunctor A N) := by
  ext1; funext X; refine balancedTensorLeftFunctor_ext fun n x ↦ ?_
  change (balancedTensorLeftNatTrans A (LinearMap.id : N →ₗ[Aᵐᵒᵖ] N)).app X
      (BalancedTensorProduct.tmul ℤ A n x) = BalancedTensorProduct.tmul ℤ A n x
  rw [balancedTensorLeftNatTrans_app_tmul, LinearMap.id_apply]

@[simp]
theorem balancedTensorLeftNatTrans_comp (A : Type u) [Ring A] {N N' N'' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    [AddCommGroup N''] [Module Aᵐᵒᵖ N''] (g : N →ₗ[Aᵐᵒᵖ] N') (g' : N' →ₗ[Aᵐᵒᵖ] N'') :
    balancedTensorLeftNatTrans A (g'.comp g) =
      balancedTensorLeftNatTrans A g ≫ balancedTensorLeftNatTrans A g' := by
  ext1; funext X; refine balancedTensorLeftFunctor_ext fun n x ↦ ?_
  change (balancedTensorLeftNatTrans A (g'.comp g)).app X (BalancedTensorProduct.tmul ℤ A n x) =
    (balancedTensorLeftNatTrans A g').app X
      ((balancedTensorLeftNatTrans A g).app X (BalancedTensorProduct.tmul ℤ A n x))
  rw [balancedTensorLeftNatTrans_app_tmul, balancedTensorLeftNatTrans_app_tmul,
    balancedTensorLeftNatTrans_app_tmul, LinearMap.comp_apply]

/-- First balanced Tor group `Tor₁^A(N, M)` computed as the first left-derived functor of
`ModuleCat.balancedTensorLeftFunctor A N` evaluated at `ModuleCat.of A M`. -/
@[expose] noncomputable def torOneBalanced (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (M : Type u) [AddCommGroup M] [Module A M] : AddCommGrpCat.{max u v} :=
  ((balancedTensorLeftFunctor A N).leftDerived 1).obj (ModuleCat.of A M)

/-- Definitional formula for `ModuleCat.torOneBalanced`. -/
theorem torOneBalanced_def (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (M : Type u) [AddCommGroup M] [Module A M] :
    torOneBalanced A N M =
      ((balancedTensorLeftFunctor A N).leftDerived 1).obj (ModuleCat.of A M) := rfl

/-- Covariant functoriality of `ModuleCat.torOneBalanced` in the right `A`-module `N`. -/
noncomputable def torOneBalancedMap (A : Type u) [Ring A] {N N' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    (g : N →ₗ[Aᵐᵒᵖ] N') (M : Type u) [AddCommGroup M] [Module A M] :
    torOneBalanced A N M ⟶ torOneBalanced A N' M :=
  (NatTrans.leftDerived (balancedTensorLeftNatTrans A g) 1).app (ModuleCat.of A M)

/-- Definitional formula for `ModuleCat.torOneBalancedMap`. -/
theorem torOneBalancedMap_def (A : Type u) [Ring A] {N N' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    (g : N →ₗ[Aᵐᵒᵖ] N') (M : Type u) [AddCommGroup M] [Module A M] :
    torOneBalancedMap A g M =
      (NatTrans.leftDerived (balancedTensorLeftNatTrans A g) 1).app (ModuleCat.of A M) := by rfl

@[simp]
theorem torOneBalancedMap_id (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (M : Type u) [AddCommGroup M] [Module A M] :
    torOneBalancedMap A (LinearMap.id : N →ₗ[Aᵐᵒᵖ] N) M = 𝟙 (torOneBalanced A N M) := by
  rw [torOneBalancedMap_def, balancedTensorLeftNatTrans_id, NatTrans.leftDerived_id]; rfl

@[simp]
theorem torOneBalancedMap_comp (A : Type u) [Ring A] {N N' N'' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    [AddCommGroup N''] [Module Aᵐᵒᵖ N''] (g : N →ₗ[Aᵐᵒᵖ] N') (g' : N' →ₗ[Aᵐᵒᵖ] N'')
    (M : Type u) [AddCommGroup M] [Module A M] :
    torOneBalancedMap A (g'.comp g) M =
      torOneBalancedMap A g M ≫ torOneBalancedMap A g' M := by
  rw [torOneBalancedMap_def, balancedTensorLeftNatTrans_comp, NatTrans.leftDerived_comp]; rfl

/-- Naturality of `torOneBalancedMap` with respect to left `A`-linear maps in `M`. -/
theorem torOneBalancedMap_naturality (A : Type u) [Ring A] {N N' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    (g : N →ₗ[Aᵐᵒᵖ] N') {M M' : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (f : M →ₗ[A] M') :
    ((balancedTensorLeftFunctor A N).leftDerived 1).map (ModuleCat.ofHom f) ≫
        torOneBalancedMap A g M' =
      torOneBalancedMap A g M ≫
        ((balancedTensorLeftFunctor A N').leftDerived 1).map (ModuleCat.ofHom f) :=
  (NatTrans.leftDerived (balancedTensorLeftNatTrans A g) 1).naturality (ModuleCat.ofHom f)

end BalancedTensor

end ModuleCat

namespace AuslanderReiten

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TauCeti MulOpposite

section HomToTorOne

universe u v w

private noncomputable def balancedTensorDualFwd (A : Type u) [Ring A] (N : Type v)
    [AddCommGroup N] [Module Aᵐᵒᵖ N] (P : Type w) [AddCommGroup P] [Module A P] :
    BalancedTensorProduct ℤ A N P →ₗ[ℤ] (Module.Dual A P →ₗ[Aᵐᵒᵖ] N) :=
  BalancedTensorProduct.lift
    { toFun := fun n ↦
        { toFun := fun p ↦
            { toFun := fun φ ↦ op (φ p) • n
              map_add' := fun φ ψ ↦ by simp [add_smul]
              map_smul' := fun r φ ↦ by
                simp only [RingHom.id_apply]
                change op (φ p * r.unop) • n = r • (op (φ p) • n)
                rw [op_mul, mul_smul, op_unop] }
          map_add' := fun p q ↦ by ext φ; simp [add_smul]
          map_smul' := fun m p ↦ by
            ext φ
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_zsmul,
              RingHom.id_apply]
            have hop : op (m • φ p) = m • op (φ p) := rfl
            rw [hop, smul_assoc] }
      map_add' := fun n₁ n₂ ↦ by ext p φ; simp [smul_add]
      map_smul' := fun m n ↦ by
        ext p φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        exact (smul_comm m (op (φ p)) n).symm }
    (fun a n p ↦ by
      ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, ← mul_smul,
        ← op_mul])

private lemma balancedTensorDualFwd_tmul (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (P : Type w) [AddCommGroup P] [Module A P] (n : N) (p : P)
    (φ : Module.Dual A P) :
    balancedTensorDualFwd A N P (BalancedTensorProduct.tmul ℤ A n p) φ = op (φ p) • n :=
  LinearMap.congr_fun (BalancedTensorProduct.lift_tmul _ _ n p) φ

/-- For a finite projective left `A`-module `P` and a right `A`-module `N`, `N ⊗_A P` is
additively equivalent to `Hom_{Aᵐᵒᵖ}(P*, N)` via `n ⊗ p ↦ (φ ↦ op (φ p) • n)`. -/
noncomputable def balancedTensorDualEquiv (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (P : Type w) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] :
    BalancedTensorProduct ℤ A N P ≃+ (Module.Dual A P →ₗ[Aᵐᵒᵖ] N) :=
  let h := TauCeti.exists_sum_dual_smul_eq (R := A) (M := P)
  let d : ℕ := h.choose
  let b : Fin d → P := h.choose_spec.choose
  let φ : Fin d → Module.Dual A P := h.choose_spec.choose_spec.choose
  let hsum : ∀ x : P, ∑ i : Fin d, φ i x • b i = x := h.choose_spec.choose_spec.choose_spec
  have hdual (ψ : Module.Dual A P) : ∑ i : Fin d, op (ψ (b i)) • φ i = ψ := by
    ext x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, map_sum, map_smul, smul_eq_mul] using congrArg ψ (hsum x)
  let inv (G : Module.Dual A P →ₗ[Aᵐᵒᵖ] N) : BalancedTensorProduct ℤ A N P :=
    ∑ i : Fin d, BalancedTensorProduct.tmul ℤ A (G (φ i)) (b i)
  { toFun := balancedTensorDualFwd A N P
    invFun := inv
    map_add' := (balancedTensorDualFwd A N P).map_add
    left_inv := fun z ↦ by
      induction z using BalancedTensorProduct.induction_on with
      | ht n p =>
        dsimp [inv]
        simp_rw [balancedTensorDualFwd_tmul, BalancedTensorProduct.balance]
        let tadd : P →+ BalancedTensorProduct ℤ A N P :=
          AddMonoidHom.mk' (BalancedTensorProduct.tmul ℤ A n)
            (BalancedTensorProduct.tmul_add ℤ A n)
        change ∑ i : Fin d, tadd (φ i p • b i) = tadd p
        rw [← map_sum tadd, hsum p]
      | ha x y hx hy =>
        have hadd (u v : Module.Dual A P →ₗ[Aᵐᵒᵖ] N) : inv (u + v) = inv u + inv v := by
          simp [inv, BalancedTensorProduct.add_tmul, Finset.sum_add_distrib]
        rw [map_add, hadd, hx, hy]
    right_inv := fun G ↦ by
      ext ψ; dsimp [inv]
      rw [map_sum, LinearMap.sum_apply]
      simp_rw [balancedTensorDualFwd_tmul, ← map_smul G]
      rw [← map_sum G, hdual ψ] }

/-- Definitional formula for `AuslanderReiten.balancedTensorDualEquiv`. -/
theorem balancedTensorDualEquiv_def (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (P : Type w) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] (n : N) (p : P) (φ : Module.Dual A P) :
    balancedTensorDualEquiv A N P (BalancedTensorProduct.tmul ℤ A n p) φ = op (φ p) • n :=
  balancedTensorDualFwd_tmul A N P n p φ

@[simp]
theorem balancedTensorDualEquiv_tmul (A : Type u) [Ring A] (N : Type v) [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (P : Type w) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] (n : N) (p : P) (φ : Module.Dual A P) :
    balancedTensorDualEquiv A N P (BalancedTensorProduct.tmul ℤ A n p) φ = op (φ p) • n :=
  balancedTensorDualFwd_tmul A N P n p φ

/-- Naturality of `AuslanderReiten.balancedTensorDualEquiv` in `N`. -/
theorem balancedTensorDualEquiv_naturality_left (A : Type u) [Ring A] {N N' : Type v}
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N'] (g : N →ₗ[Aᵐᵒᵖ] N')
    (P : Type w) [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (z : BalancedTensorProduct ℤ A N P) :
    balancedTensorDualEquiv A N' P
        (BalancedTensorProduct.map (A := A) (g.restrictScalars ℤ) (LinearMap.id : P →ₗ[ℤ] P)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
          (fun _ _ ↦ rfl) z) =
      g.comp (balancedTensorDualEquiv A N P z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht n p =>
    ext φ; rw [BalancedTensorProduct.map_tmul]
    simp [balancedTensorDualEquiv_tmul, LinearMap.comp_apply]
  | ha _ _ hx hy => simp only [map_add, hx, hy, LinearMap.comp_add]

/-- Naturality of `AuslanderReiten.balancedTensorDualEquiv` in `P`. -/
theorem balancedTensorDualEquiv_naturality_right (A : Type u) [Ring A] (N : Type v)
    [AddCommGroup N] [Module Aᵐᵒᵖ N] {P₁ P₀ : Type w} [AddCommGroup P₁] [Module A P₁]
    [Module.Finite A P₁] [Module.Projective A P₁] [AddCommGroup P₀] [Module A P₀]
    [Module.Finite A P₀] [Module.Projective A P₀] (f : P₁ →ₗ[A] P₀)
    (z : BalancedTensorProduct ℤ A N P₁) :
    balancedTensorDualEquiv A N P₀
        (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N) (f.restrictScalars ℤ)
          (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) z) =
      (balancedTensorDualEquiv A N P₁ z).comp (f.lcomp Aᵐᵒᵖ A) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht n p =>
    ext φ; rw [BalancedTensorProduct.map_tmul]
    simp [balancedTensorDualEquiv_tmul]
  | ha _ _ hx hy => simp only [map_add, hx, hy, LinearMap.add_comp]

private lemma transposeHom_mem_ker {A : Type u} [Ring A] {N : Type v} [AddCommGroup N]
    [Module Aᵐᵒᵖ N] {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
    [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [Module.Projective A P₁] (p₁ : P₁ →ₗ[A] P₀) (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    ((balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) :
        ↑((ModuleCat.balancedTensorLeftFunctor A N).obj (ModuleCat.of A P₁))) ∈
      AddMonoidHom.ker ((ModuleCat.balancedTensorLeftFunctor A N).map
        (ModuleCat.ofHom p₁)).hom := by
  change ((ModuleCat.balancedTensorLeftFunctor A N).map (ModuleCat.ofHom p₁)).hom
    ((balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁))) = 0
  apply (balancedTensorDualEquiv A N P₀).injective
  change balancedTensorDualEquiv A N P₀
    (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N) (p₁.restrictScalars ℤ)
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
      ((balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)))) =
    balancedTensorDualEquiv A N P₀ 0
  rw [balancedTensorDualEquiv_naturality_right, map_zero]
  ext φ; simp [LinearMap.comp_apply, AuslanderReitenTranspose.mk_lcomp]

/-- Additive equivalence `Hom_{Aᵐᵒᵖ}(Tr_{p₁}(M), N) ≃+ ker(N ⊗_A p₁)` for a finite projective
presentation map `p₁ : P₁ →ₗ[A] P₀`. -/
noncomputable def transposeHomEquivKernel {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀] [AddCommGroup P₁]
    [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁] (p₁ : P₁ →ₗ[A] P₀)
    (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) ≃+
      AddMonoidHom.ker ((ModuleCat.balancedTensorLeftFunctor A N).map
        (ModuleCat.ofHom p₁)).hom where
  toFun F := ⟨(balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)),
    transposeHom_mem_ker p₁ F⟩
  map_add' F G := Subtype.ext <| by
    change (balancedTensorDualEquiv A N P₁).symm ((F + G).comp (AuslanderReitenTranspose.mk p₁)) =
      (balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) +
        (balancedTensorDualEquiv A N P₁).symm (G.comp (AuslanderReitenTranspose.mk p₁))
    rw [LinearMap.add_comp, map_add]
  invFun z := AuslanderReitenTranspose.lift p₁ (balancedTensorDualEquiv A N P₁ z.1) fun φ ↦ by
    have hm : ((ModuleCat.balancedTensorLeftFunctor A N).map (ModuleCat.ofHom p₁)) z.1 = 0 :=
      AddMonoidHom.mem_ker.mp z.2
    have h' : ((ModuleCat.balancedTensorLeftFunctor A N).map (ModuleCat.ofHom p₁)) z.1 =
        BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N) (p₁.restrictScalars ℤ)
          (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) z.1 := rfl
    have hz : balancedTensorDualEquiv A N P₀
        (BalancedTensorProduct.map (A := A) (LinearMap.id : N →ₗ[ℤ] N) (p₁.restrictScalars ℤ)
          (fun _ _ ↦ rfl)
          (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul]) z.1) = 0 := by
      rw [← h', hm]; exact map_zero _
    have hnat := balancedTensorDualEquiv_naturality_right A N p₁ z.1
    change (balancedTensorDualEquiv A N P₁ z.1).comp (p₁.lcomp Aᵐᵒᵖ A) φ = 0
    rw [← hnat, hz, LinearMap.zero_apply]
  left_inv F := AuslanderReitenTranspose.hom_ext p₁ fun φ ↦ by
    change AuslanderReitenTranspose.lift p₁ _ _ (AuslanderReitenTranspose.mk p₁ φ) = _
    rw [AuslanderReitenTranspose.lift_mk]
    simp only [AddEquiv.apply_symm_apply, LinearMap.comp_apply]
  right_inv z := Subtype.ext <| (balancedTensorDualEquiv A N P₁).injective
    (LinearMap.ext fun φ ↦ by
      simp only [AddEquiv.apply_symm_apply, LinearMap.comp_apply]
      rw [AuslanderReitenTranspose.lift_mk])

/-- Definitional formula for `AuslanderReiten.transposeHomEquivKernel`. -/
theorem transposeHomEquivKernel_def {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀] [AddCommGroup P₁]
    [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁] (p₁ : P₁ →ₗ[A] P₀)
    (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    (transposeHomEquivKernel p₁ N F).1 =
      (balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) := by rfl

@[simp]
theorem transposeHomEquivKernel_apply {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀] [AddCommGroup P₁]
    [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁] (p₁ : P₁ →ₗ[A] P₀)
    (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    (transposeHomEquivKernel p₁ N F).1 =
      (balancedTensorDualEquiv A N P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) := by rfl

/-- Naturality of `AuslanderReiten.transposeHomEquivKernel` in `g : N →ₗ[Aᵐᵒᵖ] N'`. -/
theorem transposeHomEquivKernel_naturality {A : Type u} [Ring A] {P₀ P₁ : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    (p₁ : P₁ →ₗ[A] P₀) {N N' : Type v} [AddCommGroup N] [Module Aᵐᵒᵖ N]
    [AddCommGroup N'] [Module Aᵐᵒᵖ N'] (g : N →ₗ[Aᵐᵒᵖ] N')
    (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    (ModuleCat.balancedTensorLeftNatTrans A g).app (ModuleCat.of A P₁)
        (transposeHomEquivKernel p₁ N F).1 =
      (transposeHomEquivKernel p₁ N' (g.comp F)).1 := by
  apply (balancedTensorDualEquiv A N' P₁).injective
  rw [transposeHomEquivKernel_apply, transposeHomEquivKernel_apply, AddEquiv.apply_symm_apply]
  change balancedTensorDualEquiv A N' P₁
    (BalancedTensorProduct.map (g.restrictScalars ℤ) (LinearMap.id : P₁ →ₗ[ℤ] P₁)
      (fun _ _ ↦ by simp only [LinearMap.restrictScalars_apply, map_smul])
      (fun _ _ ↦ rfl) _) = _
  rw [balancedTensorDualEquiv_naturality_left, AddEquiv.apply_symm_apply]; rfl

private noncomputable def presentationX {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [AddCommGroup P₁] [Module A P₁] (p₁ : P₁ →ₗ[A] P₀) : ℕ → ModuleCat.{u} A
  | 0 => ModuleCat.of A P₀
  | 1 => ModuleCat.of A P₁
  | n + 2 => (projectiveResolution (ModuleCat.of A (LinearMap.ker p₁))).complex.X n

private noncomputable def presentationD {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [AddCommGroup P₁] [Module A P₁] (p₁ : P₁ →ₗ[A] P₀) :
    (n : ℕ) → presentationX p₁ (n + 1) ⟶ presentationX p₁ n
  | 0 => ModuleCat.ofHom p₁
  | 1 => ModuleCat.ofHom ((LinearMap.ker p₁).subtype.comp
      ((projectiveResolution (ModuleCat.of A (LinearMap.ker p₁))).π.f 0).hom)
  | n + 2 => (projectiveResolution (ModuleCat.of A (LinearMap.ker p₁))).complex.d (n + 1) n

private noncomputable def presentationComplex {A : Type u} [Ring A] {P₀ P₁ : Type u}
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁] (p₁ : P₁ →ₗ[A] P₀) :
    ChainComplex (ModuleCat.{u} A) ℕ :=
  let Q := projectiveResolution (ModuleCat.of A (LinearMap.ker p₁))
  ChainComplex.of (presentationX p₁) (presentationD p₁) fun n ↦ by
    cases n with
    | zero => ext x; exact (Q.π.f 0 x).2
    | succ n =>
      cases n with
      | zero =>
        ext x
        have h0 : (Q.complex.d 1 0 ≫ Q.π.f 0) (x : Q.complex.X 1) = (0 : LinearMap.ker p₁) := by
          rw [Q.complex_d_comp_π_f_zero]; rfl
        change (LinearMap.ker p₁).subtype ((Q.complex.d 1 0 ≫ Q.π.f 0) (x : Q.complex.X 1)) = 0
        exact (congrArg (LinearMap.ker p₁).subtype h0).trans (map_zero _)
      | succ n => exact Q.complex.d_comp_d (n + 2) (n + 1) n

private lemma presentationComplex_d_zero {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [AddCommGroup P₁] [Module A P₁] (p₁ : P₁ →ₗ[A] P₀) :
    (presentationComplex p₁).d 1 0 = ModuleCat.ofHom p₁ :=
  ChainComplex.of_d (presentationX p₁) (presentationD p₁) 0

private lemma presentationComplex_d_one {A : Type u} [Ring A] {P₀ P₁ : Type u} [AddCommGroup P₀]
    [Module A P₀] [AddCommGroup P₁] [Module A P₁] (p₁ : P₁ →ₗ[A] P₀) :
    (presentationComplex p₁).d 2 1 = presentationD p₁ 1 :=
  ChainComplex.of_d (presentationX p₁) (presentationD p₁) 1

private lemma presentationComplex_d_succ_succ {A : Type u} [Ring A] {P₀ P₁ : Type u}
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁] (p₁ : P₁ →ₗ[A] P₀) (n : ℕ) :
    (presentationComplex p₁).d (n + 3) (n + 2) =
      (projectiveResolution (ModuleCat.of A (LinearMap.ker p₁))).complex.d (n + 1) n :=
  ChainComplex.of_d (presentationX p₁) (presentationD p₁) (n + 2)

private noncomputable def presentationResolution {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀) :
    ProjectiveResolution (ModuleCat.of A M) :=
  let Q := projectiveResolution (ModuleCat.of A (LinearMap.ker p₁))
  let K := presentationComplex p₁
  let π : K ⟶ (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A M) :=
    (ChainComplex.toSingle₀Equiv K (ModuleCat.of A M)).symm ⟨ModuleCat.ofHom p₀, by
      rw [presentationComplex_d_zero]; ext x; exact hexact.apply_apply_eq_zero x⟩
  { complex := K
    projective := fun n ↦ by
      cases n with
      | zero => exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A P₀)
      | succ n =>
        cases n with
        | zero => exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A P₁)
        | succ n => exact Q.projective n
    π := π
    quasiIso := by
      rw [quasiIso_iff]; intro i
      cases i with
      | zero =>
        -- Step 1: exactness and surjectivity at degree `0`.
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
          (K.shape 0 0 (by simp)) rfl rfl]
        refine ⟨?_, (ModuleCat.epi_iff_surjective (π.f 0)).mpr hsurj⟩
        rw [ShortComplex.moduleCat_exact_iff]; intro x hx
        change p₀ x = 0 at hx; obtain ⟨y, hy⟩ := (hexact x).mp hx
        exact ⟨y, by change (K.d 1 0) y = x; rw [presentationComplex_d_zero]; exact hy⟩
      | succ i =>
        rw [quasiIsoAt_iff_exactAt' _ (i + 1) (ChainComplex.exactAt_succ_single_obj _ i),
          HomologicalComplex.exactAt_iff' _ (i + 2) (i + 1) i (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        cases i with
        | zero =>
          -- Step 2: exactness at degree `1` (`ker p₁` covered by `Q₀`).
          intro x hx
          have hx' : p₁ x = 0 := by
            have : (K.d 1 0) x = 0 := hx; rwa [presentationComplex_d_zero] at this
          obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (Q.π.f 0)).mp inferInstance ⟨x, hx'⟩
          exact ⟨y, by change (K.d 2 1) y = x; rw [presentationComplex_d_one]
                       exact congrArg Subtype.val hy⟩
        | succ i =>
          cases i with
          | zero =>
            -- Step 3: exactness at degree `2` (`Q₁ → Q₀ → ker p₁`).
            intro x hx
            have hx' : Q.π.f 0 x = 0 := by
              have h21 : (K.d 2 1) x = 0 := hx
              rw [presentationComplex_d_one] at h21; exact Subtype.ext h21
            obtain ⟨y, hy⟩ := ((ShortComplex.moduleCat_exact_iff _).mp Q.exact₀) x hx'
            exact ⟨y, by change (K.d 3 2) y = x; rw [presentationComplex_d_succ_succ]; exact hy⟩
          | succ i =>
            -- Step 4: exactness in degrees `n ≥ 3` inherited from `Q`.
            intro x hx
            have hx' : Q.complex.d (i + 1) i x = 0 := by
              have h' : (K.d (i + 3) (i + 2)) x = 0 := hx
              rwa [presentationComplex_d_succ_succ] at h'
            obtain ⟨y, hy⟩ := ((ShortComplex.moduleCat_exact_iff _).mp (Q.exact_succ i)) x hx'
            exact ⟨y, by change (K.d (i + 4) (i + 3)) y = x
                         rw [presentationComplex_d_succ_succ]; exact hy⟩ }

private lemma presentationResolution_d_one_zero {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁]
    [Module.Projective A P₁] [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀) :
    (presentationResolution p₁ p₀ hexact hsurj).complex.d 1 0 = ModuleCat.ofHom p₁ :=
  presentationComplex_d_zero p₁

private lemma presentationResolution_d_two_one {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁]
    [Module.Projective A P₁] [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀) :
    (presentationResolution p₁ p₀ hexact hsurj).complex.d 2 1 = presentationD p₁ 1 :=
  presentationComplex_d_one p₁

/-- **Sklyarenko / Auslander--Bridger map `ε_N : Hom_{Aᵐᵒᵖ}(Tr_{p₁}(M), N) →+ Tor₁^A(N, M)`**
for a finite projective presentation `P₁ → P₀ → M → 0` and right `A`-module `N`. Always surjective,
and bijective whenever `p₁` is injective. -/
noncomputable def homToTorOne {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) →+ ModuleCat.torOneBalanced A N M :=
  let P := presentationResolution p₁ p₀ hexact hsurj
  let F := ModuleCat.balancedTensorLeftFunctor A N
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let S := K.sc' 2 1 0
  let iso : S.abLeftHomologyData.H ≅ ModuleCat.torOneBalanced A N M :=
    S.abLeftHomologyData.homologyIso.symm ≪≫
      (K.homologyIsoSc' 2 1 0 (by simp) (by simp)).symm ≪≫ (P.isoLeftDerivedObj F 1).symm
  let eKer : AddMonoidHom.ker (F.map (ModuleCat.ofHom p₁)).hom →+ S.abLeftHomologyData.K :=
    AddMonoidHom.mk' (fun x ↦ ⟨x.1, by
      change S.g x.1 = 0; change F.map (P.complex.d 1 0) x.1 = 0
      rw [presentationResolution_d_one_zero]; exact AddMonoidHom.mem_ker.mp x.2⟩) (fun _ _ ↦ rfl)
  iso.hom.hom.comp (S.abLeftHomologyData.π.hom.comp
    (eKer.comp (transposeHomEquivKernel p₁ N).toAddMonoidHom))

/-- `AuslanderReiten.homToTorOne` is always surjective. -/
theorem homToTorOne_surjective {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    Function.Surjective (homToTorOne p₁ p₀ hexact hsurj N) := by
  dsimp only [homToTorOne]
  rw [AddMonoidHom.coe_comp, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
  refine Function.Surjective.comp ?_ (Function.Surjective.comp ?_
    (Function.Surjective.comp ?_ (transposeHomEquivKernel p₁ N).surjective))
  · exact (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  · exact (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  · intro ⟨x, hx⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    change (ModuleCat.balancedTensorLeftFunctor A N).map (ModuleCat.ofHom p₁) x = 0
    rw [← presentationResolution_d_one_zero p₁ p₀ hexact hsurj]
    exact AddMonoidHom.mem_ker.mp hx

/-- Naturality of `AuslanderReiten.homToTorOne` in right `A`-linear maps `g : N →ₗ[Aᵐᵒᵖ] N'`. -/
@[simp]
theorem homToTorOne_naturality {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    {N N' : Type v} [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    (g : N →ₗ[Aᵐᵒᵖ] N') (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    ModuleCat.torOneBalancedMap A g M (homToTorOne p₁ p₀ hexact hsurj N F) =
      homToTorOne p₁ p₀ hexact hsurj N' (g.comp F) := by
  let P := presentationResolution p₁ p₀ hexact hsurj
  let F₁ := ModuleCat.balancedTensorLeftFunctor A N
  let F₂ := ModuleCat.balancedTensorLeftFunctor A N'
  let α := ModuleCat.balancedTensorLeftNatTrans A g
  let K₁ := (F₁.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let K₂ := (F₂.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let S₁ := K₁.sc' 2 1 0
  let S₂ := K₂.sc' 2 1 0
  let φ : K₁ ⟶ K₂ := (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex
  -- Step 1: express `torOneBalancedMap` via the chain map `φ` on the spliced resolution `P`.
  have htor (x : ModuleCat.torOneBalanced A N M) : ModuleCat.torOneBalancedMap A g M x =
      (P.isoLeftDerivedObj F₂ 1).inv ((HomologicalComplex.homologyFunctor AddCommGrpCat
        (ComplexShape.down ℕ) 1).map φ ((P.isoLeftDerivedObj F₁ 1).hom x)) := by
    dsimp only [ModuleCat.torOneBalanced, ModuleCat.torOneBalancedMap]
    rw [ProjectiveResolution.leftDerived_app_eq α P 1]; rfl
  -- Step 2: naturality on cycle kernels and homology projections.
  let mapK : S₁.abLeftHomologyData.K ⟶ S₂.abLeftHomologyData.K :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : S₁.abLeftHomologyData.K ↦
      ⟨α.app (P.complex.X 1) x.1, by
        change F₂.map (P.complex.d 1 0) (α.app (P.complex.X 1) x.1) = 0
        rw [← ConcreteCategory.comp_apply, (α.naturality (P.complex.d 1 0)).symm,
          ConcreteCategory.comp_apply]
        have hx : F₁.map (P.complex.d 1 0) x.1 = 0 := AddMonoidHom.mem_ker.mp x.2
        rw [hx, map_zero]⟩) (fun x y ↦ Subtype.ext ((α.app (P.complex.X 1)).hom.map_add x.1 y.1)))
  have hcyc : S₁.abLeftHomologyData.cyclesIso.inv ≫
      (K₁.cyclesIsoSc' 2 1 0 (by simp) (by simp)).inv ≫
        HomologicalComplex.cyclesMap φ 1 =
      mapK ≫ S₂.abLeftHomologyData.cyclesIso.inv ≫
        (K₂.cyclesIsoSc' 2 1 0 (by simp) (by simp)).inv := by
    rw [← cancel_mono (K₂.iCycles 1)]
    dsimp only [S₁, S₂]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles_assoc,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles]
    rw [ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles_assoc (S := K₁.sc' 2 1 0),
      ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles (S := K₂.sc' 2 1 0)]
    ext ⟨x, hx⟩; rfl
  have hcomm : S₁.abLeftHomologyData.π ≫ S₁.abLeftHomologyData.homologyIso.inv ≫
      (K₁.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv ≫
        HomologicalComplex.homologyMap φ 1 =
      mapK ≫ S₂.abLeftHomologyData.π ≫ S₂.abLeftHomologyData.homologyIso.inv ≫
        (K₂.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv := by
    dsimp only [S₁, S₂]
    rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv_assoc,
      HomologicalComplex.π_homologyIsoSc'_inv_assoc, HomologicalComplex.homologyπ_naturality,
      reassoc_of% hcyc, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv_assoc,
      HomologicalComplex.π_homologyIsoSc'_inv]
  -- Step 3: match both sides on `transposeHomEquivKernel` and conclude by naturality.
  have hmem1 : (transposeHomEquivKernel p₁ N F).1 ∈ AddMonoidHom.ker S₁.g.hom := by
    change F₁.map ((presentationResolution p₁ p₀ hexact hsurj).complex.d 1 0) _ = 0
    rw [presentationResolution_d_one_zero]
    exact AddMonoidHom.mem_ker.mp (transposeHomEquivKernel p₁ N F).2
  have hmem2 : (transposeHomEquivKernel p₁ N' (g.comp F)).1 ∈ AddMonoidHom.ker S₂.g.hom := by
    change F₂.map ((presentationResolution p₁ p₀ hexact hsurj).complex.d 1 0) _ = 0
    rw [presentationResolution_d_one_zero]
    exact AddMonoidHom.mem_ker.mp (transposeHomEquivKernel p₁ N' (g.comp F)).2
  have hlhs : (P.isoLeftDerivedObj F₁ 1).hom (homToTorOne p₁ p₀ hexact hsurj N F) =
      (K₁.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv
        (S₁.abLeftHomologyData.homologyIso.inv (S₁.abLeftHomologyData.π ⟨_, hmem1⟩)) := by
    dsimp only [homToTorOne, P, F₁, K₁, S₁]
    exact ConcreteCategory.congr_hom ((P.isoLeftDerivedObj F₁ 1).inv_hom_id) _
  have hrhs : homToTorOne p₁ p₀ hexact hsurj N' (g.comp F) =
      (P.isoLeftDerivedObj F₂ 1).inv ((K₂.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv
        (S₂.abLeftHomologyData.homologyIso.inv (S₂.abLeftHomologyData.π ⟨_, hmem2⟩))) := by
    dsimp only [homToTorOne, P, F₂, K₂, S₂]; rfl
  rw [htor (homToTorOne p₁ p₀ hexact hsurj N F), hlhs, hrhs]
  have hres := congrArg (fun f ↦ (P.isoLeftDerivedObj F₂ 1).inv
    (f ⟨(transposeHomEquivKernel p₁ N F).1, hmem1⟩)) (congrArg ConcreteCategory.hom hcomm)
  refine hres.trans ?_
  congr 1
  refine congrArg (fun x ↦ (K₂.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv
    (S₂.abLeftHomologyData.homologyIso.inv (S₂.abLeftHomologyData.π x))) ?_
  exact Subtype.ext (transposeHomEquivKernel_naturality p₁ g F)

/-- **Bimodule linearity of `ε_N`**: if `N` is an `(Aᵐᵒᵖ, S)`-bimodule
(`[Module S N] [SMulCommClass Aᵐᵒᵖ S N]`), `homToTorOne` intertwines the induced `S`-actions. -/
theorem homToTorOne_bimodule_smul {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] {S : Type*} [Ring S] [Module S N]
    [SMulCommClass Aᵐᵒᵖ S N] (s : S) (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    let _ : SMulCommClass S Aᵐᵒᵖ N := SMulCommClass.symm Aᵐᵒᵖ S N
    ModuleCat.torOneBalancedMap A (DistribSMul.toLinearMap Aᵐᵒᵖ N s) M
        (homToTorOne p₁ p₀ hexact hsurj N F) =
      homToTorOne p₁ p₀ hexact hsurj N ((DistribSMul.toLinearMap Aᵐᵒᵖ N s).comp F) := by
  intro _
  exact homToTorOne_naturality p₁ p₀ hexact hsurj (DistribSMul.toLinearMap Aᵐᵒᵖ N s) F

/-- When `p₁` is injective, `AuslanderReiten.homToTorOne` is bijective. -/
theorem homToTorOne_bijective_of_injective {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hinj : Function.Injective p₁) (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    Function.Bijective (homToTorOne p₁ p₀ hexact hsurj N) := by
  refine ⟨?_, homToTorOne_surjective p₁ p₀ hexact hsurj N⟩
  dsimp only [homToTorOne]
  -- Step 1: when `p₁` is injective, `ker p₁ = ⊥`, so the boundary differential `d 2 1` vanishes.
  have hker_bot : LinearMap.ker p₁ = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hsub_zero : (LinearMap.ker p₁).subtype = 0 := by ext ⟨x, hx⟩; rw [hker_bot] at hx; exact hx
  let P := presentationResolution p₁ p₀ hexact hsurj
  let F := ModuleCat.balancedTensorLeftFunctor A N
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let S := K.sc' 2 1 0
  have hd21 : P.complex.d 2 1 = 0 := by
    rw [presentationResolution_d_two_one]
    apply ModuleCat.hom_ext; ext x
    dsimp [presentationD]; rw [hsub_zero]; rfl
  -- Step 2: vanishing of `S.f` forces injectivity of the homology quotient projection.
  have hf_zero : S.f = 0 := by
    change F.map (P.complex.d 2 1) = 0; rw [hd21, Functor.map_zero]
  have hrng_bot : S.abToCycles.range = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩
    change (⟨S.f x, _⟩ : AddMonoidHom.ker S.g.hom) = 0
    ext; simp [hf_zero]
  have hq_inj : Function.Injective S.abLeftHomologyData.π.hom := by
    change Function.Injective (QuotientAddGroup.mk' S.abToCycles.range)
    exact (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      rwa [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk', hrng_bot] at hx
  have hiso_inj : Function.Injective
      (S.abLeftHomologyData.homologyIso.symm ≪≫
        (K.homologyIsoSc' 2 1 0 (by simp) (by simp)).symm ≪≫
          (P.isoLeftDerivedObj F 1).symm).hom.hom :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  -- Step 3: compose the injective maps from `Hom(Tr_{p₁}(M), N)` to `Tor₁^A(N, M)`.
  let eKer : AddMonoidHom.ker (F.map (ModuleCat.ofHom p₁)).hom →+ S.abLeftHomologyData.K :=
    AddMonoidHom.mk' (fun x ↦ ⟨x.1, by
      change S.g x.1 = 0; change F.map (P.complex.d 1 0) x.1 = 0
      rw [presentationResolution_d_one_zero]
      exact AddMonoidHom.mem_ker.mp x.2⟩) (fun _ _ ↦ rfl)
  have he_inj : Function.Injective eKer := fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)
  exact hiso_inj.comp (hq_inj.comp (he_inj.comp (transposeHomEquivKernel p₁ N).injective))

/-- When `p₁` is injective, `AuslanderReiten.homToTorOne` refines to an additive equivalence
`Hom_{Aᵐᵒᵖ}(Tr_{p₁}(M), N) ≃+ Tor₁^A(N, M)`. -/
noncomputable def homEquivTorOneBalanced {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hinj : Function.Injective p₁) (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) ≃+ ModuleCat.torOneBalanced A N M :=
  AddEquiv.ofBijective (homToTorOne p₁ p₀ hexact hsurj N)
    (homToTorOne_bijective_of_injective p₁ p₀ hexact hsurj hinj N)

/-- Definitional formula for `AuslanderReiten.homEquivTorOneBalanced`. -/
theorem homEquivTorOneBalanced_def {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hinj : Function.Injective p₁) (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N] :
    (homEquivTorOneBalanced p₁ p₀ hexact hsurj hinj N).toAddMonoidHom =
      homToTorOne p₁ p₀ hexact hsurj N := by
  ext F; simp [homEquivTorOneBalanced]

@[simp]
theorem homEquivTorOneBalanced_apply {A : Type u} [Ring A] {P₀ P₁ M : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M)
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hinj : Function.Injective p₁) (N : Type v) [AddCommGroup N] [Module Aᵐᵒᵖ N]
    (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] N) :
    homEquivTorOneBalanced p₁ p₀ hexact hsurj hinj N F = homToTorOne p₁ p₀ hexact hsurj N F := by
  simp [homEquivTorOneBalanced]

end HomToTorOne

end AuslanderReiten
