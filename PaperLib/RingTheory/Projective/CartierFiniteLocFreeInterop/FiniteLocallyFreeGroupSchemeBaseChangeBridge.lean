/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange

import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Augmentation
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.BaseChange
import TauCeti.Algebra.HopfAlgebra.Integral.MonoidAlgebra
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
import TauCeti.LinearAlgebra.Dual.Rank

/-!
# Base-Change Bridge for Finite Locally Free Commutative Affine Group Schemes

This module develops the functorial scalar-tower and rank-preservation bridge for finite locally
free bicommutative Hopf algebras and finite locally free commutative affine group schemes over
general commutative base rings, proved entirely under standard Lean axioms.

## Main declarations

* **Hopf-algebra base change and duality**:
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeHopfAlgBaseChangeIdIso`:
    base change along the identity ring map `R → R` is naturally isomorphic to the identity functor
    on `TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat R`.
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeHopfAlgBaseChangeTowerIso`:
    for a scalar tower `R → S → T`, iterated scalar extension is naturally isomorphic to direct
    scalar extension, with explicit action formulas
    `finiteLocallyFreeHopfAlg_baseChange_towerIso_hom_app_apply` and
    `finiteLocallyFreeHopfAlg_baseChange_towerIso_inv_app_apply`.
  * `finiteLocallyFreeHopfAlg_dual_baseChange_tower_compat`:
    compatibility of `baseChangeDualIso` with the scalar-tower isomorphism.
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeHopfAlgAntipodeEnd` and
    `AlgebraicGeometry.CartierRelSpecSerreInterop.exists_prime_fixed_by_antipode`:
    involutive antipode endomorphism and existence of an antipode-fixed prime ideal over a domain.
* **Group-scheme base change and Cartier duality**:
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeBaseChangeIdIso` and
    `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeBaseChangeTowerIso`:
    identity and scalar-tower transitivity for
    `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor`, lifted from
    `TauCeti.AffineGroupSchemeCat.baseChangeFunctorIdIso` and
    `TauCeti.AffineGroupSchemeCat.baseChangeFunctorCompIso`, together with component formulas
    `finiteLocallyFree_baseChange_towerIso_hom_app_hom_hom_hom` and
    `finiteLocallyFree_baseChange_towerIso_inv_app_hom_hom_hom`.
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.cartierDual_baseChange_tower_compat`:
    factorization of `cartierDualBaseChangeIso` across a scalar tower `R → S → T` via the
    Hopf-algebra tower coherence.
* **Hopf-spectrum and coordinate-Hopf compatibility**:
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.hopfSpecBaseChangeCompFunctorCompιIso`,
    `AlgebraicGeometry.CartierRelSpecSerreInterop.coordinateHopfBaseChangeHopfSpecCompat`, and
    `AlgebraicGeometry.CartierRelSpecSerreInterop.cartierDual_baseChange_coordinateHopf_compat`.
* **Stalk rank preservation and local constancy**:
  * `rankAtStalk_finiteLocallyFreeHopfAlg_baseChange`,
    `rankAtStalk_finiteLocallyFreeHopfAlg_dual`,
    `finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk`,
    `finrank_finiteLocallyFreeGroupScheme_baseChange`,
    `finrank_cartierDual_eq`, and
    `isLocallyConstant_finrank_finiteLocallyFreeGroupScheme`
    (all in `AlgebraicGeometry.CartierRelSpecSerreInterop`).
* **Non-degenerate witnesses**:
  * `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeGroupScheme_zmodTwo_witness`
    (rank 2 over the scalar tower `ℤ → ℚ → ℚ[X]`) and
    `AlgebraicGeometry.CartierRelSpecSerreInterop.finiteLocallyFreeGroupScheme_trivial_witness`
    (rank 1 over `ℤ`).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti
open scoped TensorProduct Polynomial

namespace AlgebraicGeometry.CartierRelSpecSerreInterop

universe u

/-! ### Section 1: Hopf-Algebra Base-Change Identity, Scalar Tower, and Duality -/

section HopfAlgBaseChange

/-- Objectwise left-unitor isomorphism for scalar extension of a finite locally free bicommutative
Hopf algebra along the identity map `R → R`. -/
private noncomputable def finiteLocallyFreeHopfAlgBaseChangeIdObjIso
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R R).obj H ≅
      (𝟭 (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)).obj H :=
  ObjectProperty.isoMk (finiteLocallyFreeBicommutativeHopfAlgProperty R)
    (_root_.CommHopfAlgCat.isoMk (Bialgebra.TensorProduct.lid R H))

/-- Base change of finite locally free bicommutative Hopf algebras along the identity ring
homomorphism is naturally isomorphic to the identity functor. -/
noncomputable def finiteLocallyFreeHopfAlgBaseChangeIdIso
    (R : Type u) [CommRing R] :
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R R ≅
      𝟭 (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :=
  NatIso.ofComponents (finiteLocallyFreeHopfAlgBaseChangeIdObjIso R) fun {H K} f => by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro z
    induction (z : R ⊗[R] H) using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (map_add _ x y).trans <| (congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm
    | tmul r h =>
      have hL :
          FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R R).map f ≫
                (finiteLocallyFreeHopfAlgBaseChangeIdObjIso R K).hom) (r ⊗ₜ[R] h) =
            r • FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f h := by
        change Bialgebra.TensorProduct.lid R K
            ((CommHopfAlgCat.baseChangeMap (K := R) f.hom).hom (r ⊗ₜ[R] h)) = _
        rw [CommHopfAlgCat.baseChangeMap_apply_tmul, Bialgebra.TensorProduct.lid_tmul]
      have hR :
          FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              ((finiteLocallyFreeHopfAlgBaseChangeIdObjIso R H).hom ≫
                (𝟭 (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)).map f) (r ⊗ₜ[R] h) =
            FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f (r • h) := by
        change FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f
            (Bialgebra.TensorProduct.lid R H (r ⊗ₜ[R] h)) = _
        rw [Bialgebra.TensorProduct.lid_tmul]
      exact hL.trans <|
        (map_smul (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f) r h).symm.trans hR.symm

/-- The forward component of `finiteLocallyFreeHopfAlgBaseChangeIdIso` acts by scalar
multiplication on pure tensors. -/
theorem finiteLocallyFreeHopfAlg_baseChange_idIso_hom_app_apply
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (r : R) (h : H) :
    ((finiteLocallyFreeHopfAlgBaseChangeIdIso R).hom.app H) (r ⊗ₜ[R] h) = r • h := by
  rfl

/-- The inverse component of `finiteLocallyFreeHopfAlgBaseChangeIdIso` inserts `1 : R` on the
left tensor factor. -/
theorem finiteLocallyFreeHopfAlg_baseChange_idIso_inv_app_apply
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (h : H) :
    ((finiteLocallyFreeHopfAlgBaseChangeIdIso R).inv.app H) h = (1 : R) ⊗ₜ[R] h := by
  rfl

/-- Compatibility of `finiteLocallyFreeHopfAlgBaseChangeIdIso` with finite dualization and
`baseChangeDualIso`. -/
theorem finiteLocallyFreeHopfAlg_dual_baseChange_id_compat
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso R H).hom ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
          ((finiteLocallyFreeHopfAlgBaseChangeIdIso R).inv.app H) =
      (finiteLocallyFreeHopfAlgBaseChangeIdIso R).hom.app
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H) := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro z
  induction (z : R ⊗[R] H.dual) using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans <| (congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm
  | tmul r φ =>
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro x
    let invH : H ⟶ FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange R H :=
      (finiteLocallyFreeHopfAlgBaseChangeIdIso R).inv.app H
    let x' : H := x
    have hL :
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso R H).hom ≫
            FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
              ((finiteLocallyFreeHopfAlgBaseChangeIdIso R).inv.app H))
          (r ⊗ₜ[R] φ)).ofConv x' = r * (1 : R) * algebraMap R R (φ.ofConv x') := by
      change (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso R H).hom ≫
            FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap invH)
          (r ⊗ₜ[R] φ)).ofConv x' = _
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap,
        ConvolutionDual.map_apply_apply]
      change (((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso R H).hom
          (r ⊗ₜ[R] φ)) : ConvolutionDual R (R ⊗[R] H)).ofConv (invH x') = _
      have hinv : invH x' = (1 : R) ⊗ₜ[R] x' :=
        finiteLocallyFreeHopfAlg_baseChange_idIso_inv_app_apply R H x'
      rw [hinv]
      exact FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_apply_tmul_apply_tmul
        R H r (1 : R) φ x'
    have hR :
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          ((finiteLocallyFreeHopfAlgBaseChangeIdIso R).hom.app
            (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))
          (r ⊗ₜ[R] φ)).ofConv x' = r * (1 : R) * algebraMap R R (φ.ofConv x') := by
      change (((finiteLocallyFreeHopfAlgBaseChangeIdIso R).hom.app
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H)) (r ⊗ₜ[R] φ)).ofConv x' = _
      rw [finiteLocallyFreeHopfAlg_baseChange_idIso_hom_app_apply, Algebra.algebraMap_self,
        RingHom.id_apply, mul_one, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hL.trans hR.symm

/-- Objectwise scalar-tower isomorphism for iterated base change of a finite locally free
bicommutative Hopf algebra along `R → S → T`. -/
private noncomputable def finiteLocallyFreeHopfAlgBaseChangeTowerObjIso
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S ⋙
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor S T).obj H ≅
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R T).obj H :=
  ObjectProperty.isoMk (finiteLocallyFreeBicommutativeHopfAlgProperty T)
    (CommHopfAlgCat.baseChangeTowerIso R T (E := S) H.obj)

/-- **Scalar-tower transitivity for finite locally free bicommutative Hopf algebras.**
Extending scalars along `R → S` and then along `S → T` is naturally isomorphic to extending
scalars directly along `R → T`. -/
noncomputable def finiteLocallyFreeHopfAlgBaseChangeTowerIso
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S ⋙
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor S T ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R T :=
  NatIso.ofComponents (finiteLocallyFreeHopfAlgBaseChangeTowerObjIso R S T) fun {H K} f => by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro z
    induction (z : T ⊗[S] (S ⊗[R] H)) using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (map_add _ x y).trans <| (congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm
    | tmul t w =>
      induction (w : S ⊗[R] H) using TensorProduct.inductionOn with
      | add u v hu hv =>
        exact (congrArg _ (TensorProduct.tmul_add t u v)).trans <|
          (map_add _ (t ⊗ₜ[S] u) (t ⊗ₜ[S] v)).trans <|
          (congrArg₂ (· + ·) hu hv).trans <|
          (map_add _ (t ⊗ₜ[S] u) (t ⊗ₜ[S] v)).symm.trans <|
          (congrArg _ (TensorProduct.tmul_add t u v).symm)
      | tmul s h =>
        have hL :
            FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
                (((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S ⋙
                    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor S T).map f) ≫
                  (finiteLocallyFreeHopfAlgBaseChangeTowerObjIso R S T K).hom)
                (t ⊗ₜ[S] (s ⊗ₜ[R] h)) =
              (s • t) ⊗ₜ[R] f h := by
          change (CommHopfAlgCat.baseChangeTowerIso R T (E := S) K.obj).hom.hom
              ((CommHopfAlgCat.baseChangeMap (K := T)
                (CommHopfAlgCat.baseChangeMap (K := S) f.hom)).hom (t ⊗ₜ[S] (s ⊗ₜ[R] h))) = _
          rw [CommHopfAlgCat.baseChangeMap_apply_tmul, CommHopfAlgCat.baseChangeMap_apply_tmul,
            CommHopfAlgCat.baseChangeTowerIso_hom_apply]
          rfl
        have hR :
            FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
                ((finiteLocallyFreeHopfAlgBaseChangeTowerObjIso R S T H).hom ≫
                  (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R T).map f)
                (t ⊗ₜ[S] (s ⊗ₜ[R] h)) =
              (s • t) ⊗ₜ[R] f h := by
          change (CommHopfAlgCat.baseChangeMap (K := T) f.hom).hom
              ((CommHopfAlgCat.baseChangeTowerIso R T (E := S) H.obj).hom.hom
                (t ⊗ₜ[S] (s ⊗ₜ[R] h))) = _
          rw [CommHopfAlgCat.baseChangeTowerIso_hom_apply,
            CommHopfAlgCat.baseChangeMap_apply_tmul]
          rfl
        exact hL.trans hR.symm

/-- The forward map of `finiteLocallyFreeHopfAlgBaseChangeTowerIso` absorbs the intermediate
scalar `s : S` into `t : T`. -/
theorem finiteLocallyFreeHopfAlg_baseChange_towerIso_hom_app_apply
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (t : T) (s : S) (h : H) :
    ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).hom.app H) (t ⊗ₜ[S] (s ⊗ₜ[R] h)) =
      (s • t) ⊗ₜ[R] h := by
  exact CommHopfAlgCat.baseChangeTowerIso_hom_apply R T (E := S) H.obj t s h

/-- The inverse map of `finiteLocallyFreeHopfAlgBaseChangeTowerIso` inserts `1 : S` as the
intermediate scalar. -/
theorem finiteLocallyFreeHopfAlg_baseChange_towerIso_inv_app_apply
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (t : T) (h : H) :
    ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H) (t ⊗ₜ[R] h) =
      t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] h) := by
  exact CommHopfAlgCat.baseChangeTowerIso_inv_apply R T (E := S) H.obj t h

/-- **Compatibility of finite dualization with scalar-tower base change.**
Applying `baseChangeDualIso` in two stages along `R → S → T` and transporting along
`finiteLocallyFreeHopfAlgBaseChangeTowerIso` agrees with collapsing the tower first and applying
`baseChangeDualIso` in a single step. -/
theorem finiteLocallyFreeHopfAlg_dual_baseChange_tower_compat
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap T
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom ≫
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom ≫
      FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
        ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H) =
    (finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).hom.app
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H) ≫
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro z
  induction (z : T ⊗[S] (S ⊗[R] H.dual)) using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans <| (congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm
  | tmul t w =>
    induction (w : S ⊗[R] H.dual) using TensorProduct.inductionOn with
    | add u v hu hv =>
      exact (congrArg _ (TensorProduct.tmul_add t u v)).trans <|
        (map_add _ (t ⊗ₜ[S] u) (t ⊗ₜ[S] v)).trans <|
        (congrArg₂ (· + ·) hu hv).trans <|
        (map_add _ (t ⊗ₜ[S] u) (t ⊗ₜ[S] v)).symm.trans <|
        (congrArg _ (TensorProduct.tmul_add t u v).symm)
    | tmul s φ =>
      apply WithConv.ofConv_injective
      apply LinearMap.ext
      intro y
      induction (y : T ⊗[R] H) using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (LinearMap.map_add _ a b).trans <|
          (congrArg₂ (· + ·) ha hb).trans (LinearMap.map_add _ a b).symm
      | tmul u x =>
        have hL :
            ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap T
                  (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom ≫
                (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
                  (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom ≫
                FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
                  ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H)))
                (t ⊗ₜ[S] (s ⊗ₜ[R] φ))).ofConv (u ⊗ₜ[R] x) =
              (s • t) * u * algebraMap R T (φ.ofConv x) := by
          let f₁ := FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap T
            (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom
          let f₂ := (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
            (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom
          let f₃ := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
            ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H)
          have h1 :
              FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₁ (t ⊗ₜ[S] (s ⊗ₜ[R] φ)) =
                t ⊗ₜ[S] ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom
                  (s ⊗ₜ[R] φ)) :=
            CommHopfAlgCat.baseChangeMap_apply_tmul
              (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom.hom t
              (s ⊗ₜ[R] φ)
          have h3 :
              ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₃)
                ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₂)
                  ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₁)
                    (t ⊗ₜ[S] (s ⊗ₜ[R] φ))))).ofConv (u ⊗ₜ[R] x) =
                ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₂)
                  ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₁)
                    (t ⊗ₜ[S] (s ⊗ₜ[R] φ)))).ofConv
                    (((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H)
                      (u ⊗ₜ[R] x)) :=
            ConvolutionDual.map_apply_apply T
              (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
                ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H)) _ (u ⊗ₜ[R] x)
          change ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₃)
              ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₂)
                ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f₁)
                  (t ⊗ₜ[S] (s ⊗ₜ[R] φ))))).ofConv (u ⊗ₜ[R] x) = _
          rw [h3, h1, finiteLocallyFreeHopfAlg_baseChange_towerIso_inv_app_apply]
          change (((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
              (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom
              (t ⊗ₜ[S] ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom
                (s ⊗ₜ[R] φ)))) :
              ConvolutionDual T (T ⊗[S] (S ⊗[R] H))).ofConv
              (u ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x)) = _
          rw [FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_apply_tmul_apply_tmul]
          rw [FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_apply_tmul_apply_tmul]
          simp only [map_mul, mul_one, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R S T]
          ring
        have hR :
            ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).hom.app
                  (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H) ≫
                (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom))
                (t ⊗ₜ[S] (s ⊗ₜ[R] φ))).ofConv (u ⊗ₜ[R] x) =
              (s • t) * u * algebraMap R T (φ.ofConv x) := by
          change (((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom
              (((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).hom.app
                (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))
                  (t ⊗ₜ[S] (s ⊗ₜ[R] φ)))) :
              ConvolutionDual T (T ⊗[R] H)).ofConv (u ⊗ₜ[R] x) = _
          rw [finiteLocallyFreeHopfAlg_baseChange_towerIso_hom_app_apply]
          exact
            FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_apply_tmul_apply_tmul
              (S := T) H (s • t) u φ x
        exact hL.trans hR.symm

/-- Variant of `finiteLocallyFreeHopfAlg_dual_baseChange_tower_compat` expressing the single-step
`baseChangeDualIso` directly via the intermediate ring `S`. -/
theorem finiteLocallyFreeHopfAlg_baseChangeDualIso_tower_factor
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom =
      (finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H) ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap T
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom ≫
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
          ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H) := by
  have h := finiteLocallyFreeHopfAlg_dual_baseChange_tower_compat R S T H
  let i := (finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H.dual
  let p := (finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).hom.app H.dual
  let e := (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom
  have hip : i ≫ p = 𝟙 _ :=
    (finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv_hom_id_app H.dual
  exact (Category.id_comp e).symm.trans <| (congrArg (· ≫ e) hip.symm).trans <|
    (Category.assoc i p e).trans <| congrArg (i ≫ ·) h.symm

/-- The antipode endomorphism of a finite locally free bicommutative Hopf algebra. -/
noncomputable def finiteLocallyFreeHopfAlgAntipodeEnd
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) : H ⟶ H :=
  FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
    (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := H))

/-- The antipode endomorphism acts on elements as `HopfAlgebra.antipode`. -/
@[simp]
theorem finiteLocallyFreeHopfAlg_antipodeEnd_apply
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (x : H) :
    (finiteLocallyFreeHopfAlgAntipodeEnd R H) x = HopfAlgebra.antipode R x :=
  TauCeti.HopfAlgebra.antipodeBialgHom_apply x

/-- On a finite locally free bicommutative Hopf algebra, the antipode endomorphism is involutive. -/
@[simp]
theorem finiteLocallyFreeHopfAlg_antipodeEnd_comp_self
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    finiteLocallyFreeHopfAlgAntipodeEnd R H ≫ finiteLocallyFreeHopfAlgAntipodeEnd R H = 𝟙 H := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro x
  rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply,
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, BialgHom.id_apply]
  change (finiteLocallyFreeHopfAlgAntipodeEnd R H)
      ((finiteLocallyFreeHopfAlgAntipodeEnd R H) x) = x
  rw [finiteLocallyFreeHopfAlg_antipodeEnd_apply, finiteLocallyFreeHopfAlg_antipodeEnd_apply]
  exact TauCeti.HopfAlgebra.antipode_antipode x

/-- Over an integral domain `R`, the antipode of any finite locally free bicommutative Hopf algebra
fixes a prime ideal of `H` (namely the kernel of the counit, representing the identity section). -/
theorem exists_prime_fixed_by_antipode
    (R : Type u) [CommRing R] [IsDomain R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    ∃ p : PrimeSpectrum H,
      PrimeSpectrum.comap (HopfAlgebra.antipodeAlgHom R H) p = p :=
  ⟨Bialgebra.augmentationPoint R H,
    TauCeti.HopfAlgebra.comap_antipodeAlgHom_augmentationPoint_eq_self⟩

end HopfAlgBaseChange

/-! ### Section 2: Group-Scheme Base-Change Identity, Scalar Tower, and Cartier Duality -/

section GroupSchemeBaseChange

/-- The bundled `CommRingCat` morphism of `algebraMap R R` is the identity morphism. -/
theorem ofHom_algebraMap_id (R : Type u) [CommRing R] :
    CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := by
  ext x
  rfl

/-- For a scalar tower `R → S → T`, the bundled `CommRingCat` morphism of `algebraMap R T` factors
as the composite of the two intermediate algebra maps. -/
theorem ofHom_algebraMap_tower
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    CommRingCat.ofHom (algebraMap R T) =
      CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom (algebraMap S T) := by
  ext x
  exact IsScalarTower.algebraMap_apply R S T x

private noncomputable def affineBaseChangeIdEqIso (R : Type u) [CommRing R] :
    AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R R)) ≅
      𝟭 (AffineGroupSchemeCat (CommRingCat.of R)) :=
  eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor (ofHom_algebraMap_id R)) ≪≫
    AffineGroupSchemeCat.baseChangeFunctorIdIso

private noncomputable def affineBaseChangeTowerEqIso
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R T)) ≅
      AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S)) ⋙
        AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T)) :=
  eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor (ofHom_algebraMap_tower R S T)) ≪≫
    AffineGroupSchemeCat.baseChangeFunctorCompIso
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap S T))

/-- Base change of finite locally free commutative affine group schemes along the identity ring
map `R → R` is naturally isomorphic to the identity functor, lifted from
`TauCeti.AffineGroupSchemeCat.baseChangeFunctorIdIso`. -/
noncomputable def finiteLocallyFreeBaseChangeIdIso
    (R : Type u) [CommRing R] :
    FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R R ≅
      𝟭 (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :=
  NatIso.ofComponents
    (fun G =>
      (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).isoMk
        (((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R R).app G) ≪≫
          ((affineBaseChangeIdEqIso R).app G.obj)))
    fun {G H} f => by
      apply (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.map_injective
      change ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R R).map f).hom ≫
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R R).hom.app H ≫
            (affineBaseChangeIdEqIso R).hom.app H.obj) =
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R R).hom.app G ≫
            (affineBaseChangeIdEqIso R).hom.app G.obj) ≫ f.hom
      have h1 :=
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R R).hom.naturality f
      have h2 := (affineBaseChangeIdEqIso R).hom.naturality f.hom
      simp only [Functor.comp_map, ObjectProperty.ι_map, Functor.id_map] at h1 h2
      rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

/-- The forward component of `finiteLocallyFreeBaseChangeIdIso` in `AffineGroupSchemeCat`. -/
theorem finiteLocallyFree_baseChange_idIso_hom_app_hom
    (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((finiteLocallyFreeBaseChangeIdIso R).hom.app G).hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R R).hom.app G ≫
        (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_id R))).hom.app G.obj ≫
        AffineGroupSchemeCat.baseChangeFunctorIdIso.hom.app G.obj := by
  rfl

private noncomputable def finiteLocallyFreeBaseChangeTowerObjIso
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R T).obj G ≅
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor S T).obj G :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of T)).isoMk
    (((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).app G) ≪≫
      ((affineBaseChangeTowerEqIso R S T).app G.obj) ≪≫
      ((AffineGroupSchemeCat.baseChangeFunctor
          (CommRingCat.ofHom (algebraMap S T))).mapIso
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).app G).symm) ≪≫
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).app
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)).symm)

private theorem affineBaseChangeTowerEqIso_hom_app
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (affineBaseChangeTowerEqIso R S T).hom.app G.obj =
      (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
        (ofHom_algebraMap_tower R S T))).hom.app G.obj ≫
      (AffineGroupSchemeCat.baseChangeFunctorCompIso
        (CommRingCat.ofHom (algebraMap R S))
        (CommRingCat.ofHom (algebraMap S T))).hom.app G.obj := by
  have h0 :
      (affineBaseChangeTowerEqIso R S T).hom =
        (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).hom ≫
        (AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).hom :=
    Iso.trans_hom _ _
  exact (NatTrans.congr_app h0 G.obj).trans (NatTrans.comp_app _ _ G.obj)

private theorem affineBaseChangeTowerEqIso_inv_app
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (affineBaseChangeTowerEqIso R S T).inv.app G.obj =
      (AffineGroupSchemeCat.baseChangeFunctorCompIso
        (CommRingCat.ofHom (algebraMap R S))
        (CommRingCat.ofHom (algebraMap S T))).inv.app G.obj ≫
      (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
        (ofHom_algebraMap_tower R S T))).inv.app G.obj := by
  have h0 :
      (affineBaseChangeTowerEqIso R S T).inv =
        (AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).inv ≫
        (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).inv :=
    Iso.trans_inv _ _
  exact (NatTrans.congr_app h0 G.obj).trans (NatTrans.comp_app _ _ G.obj)

private theorem finiteLocallyFreeBaseChangeTowerObjIso_hom_aux
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (finiteLocallyFreeBaseChangeTowerObjIso R S T G).hom.hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G ≫
        ((affineBaseChangeTowerEqIso R S T).hom.app G.obj ≫
        ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app G) ≫
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G))) :=
  rfl

private theorem finiteLocallyFreeBaseChangeTowerObjIso_hom_hom
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (finiteLocallyFreeBaseChangeTowerObjIso R S T G).hom.hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G ≫
        ((eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).hom.app G.obj ≫
        ((AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).hom.app G.obj ≫
        ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app G) ≫
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)))) := by
  let f1 := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G
  let f2 := (affineBaseChangeTowerEqIso R S T).hom.app G.obj
  let f2a := (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
    (ofHom_algebraMap_tower R S T))).hom.app G.obj
  let f2b := (AffineGroupSchemeCat.baseChangeFunctorCompIso
    (CommRingCat.ofHom (algebraMap R S))
    (CommRingCat.ofHom (algebraMap S T))).hom.app G.obj
  let f3 := (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app G)
  let f4 := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)
  have h1 : (finiteLocallyFreeBaseChangeTowerObjIso R S T G).hom.hom = f1 ≫ f2 ≫ f3 ≫ f4 :=
    finiteLocallyFreeBaseChangeTowerObjIso_hom_aux R S T G
  have hb : f2 = f2a ≫ f2b := affineBaseChangeTowerEqIso_hom_app R S T G
  exact h1.trans <| congrArg (f1 ≫ ·) <| (congrArg (· ≫ (f3 ≫ f4)) hb).trans <|
    Category.assoc f2a f2b (f3 ≫ f4)

private theorem finiteLocallyFreeBaseChangeTowerObjIso_inv_aux
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (finiteLocallyFreeBaseChangeTowerObjIso R S T G).inv.hom =
      (((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).hom.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G) ≫
        (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).hom.app G)) ≫
        (affineBaseChangeTowerEqIso R S T).inv.app G.obj) ≫
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).inv.app G :=
  rfl

private theorem finiteLocallyFreeBaseChangeTowerObjIso_inv_hom
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (finiteLocallyFreeBaseChangeTowerObjIso R S T G).inv.hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).hom.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G) ≫
        (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).hom.app G) ≫
        (AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).inv.app G.obj ≫
        (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).inv.app G.obj ≫
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).inv.app G := by
  let a := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).hom.app
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)
  let b := (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).hom.app G)
  let c := (affineBaseChangeTowerEqIso R S T).inv.app G.obj
  let c1 := (AffineGroupSchemeCat.baseChangeFunctorCompIso
    (CommRingCat.ofHom (algebraMap R S))
    (CommRingCat.ofHom (algebraMap S T))).inv.app G.obj
  let c2 := (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
    (ofHom_algebraMap_tower R S T))).inv.app G.obj
  let d := (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).inv.app G
  have h1 : (finiteLocallyFreeBaseChangeTowerObjIso R S T G).inv.hom =
      ((a ≫ b) ≫ c) ≫ d :=
    finiteLocallyFreeBaseChangeTowerObjIso_inv_aux R S T G
  have hc : c = c1 ≫ c2 := affineBaseChangeTowerEqIso_inv_app R S T G
  exact h1.trans <| (congrArg (fun k => ((a ≫ b) ≫ k) ≫ d) hc).trans <|
    (Category.assoc (a ≫ b) (c1 ≫ c2) d).trans <|
    (Category.assoc a b ((c1 ≫ c2) ≫ d)).trans <|
    congrArg (fun k => a ≫ b ≫ k) (Category.assoc c1 c2 d)

/-- **Scalar-tower transitivity for finite locally free commutative affine group schemes.**
Base change along `R → T` is naturally isomorphic to base change along `R → S` followed by base
change along `S → T`, lifted cleanly from `AffineGroupSchemeCat.baseChangeFunctorCompIso`. -/
noncomputable def finiteLocallyFreeBaseChangeTowerIso
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R T ≅
      FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor S T :=
  NatIso.ofComponents (finiteLocallyFreeBaseChangeTowerObjIso R S T) fun {G H} f => by
    apply (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of T)).ι.map_injective
    have hRT :=
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.naturality f
    have hRS :=
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.naturality f
    have hST :=
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.naturality
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f)
    have hTow := (affineBaseChangeTowerEqIso R S T).hom.naturality f.hom
    simp only [Functor.comp_map, ObjectProperty.ι_map] at hRT hRS hST hTow
    rw [ObjectProperty.ι_map, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom,
      finiteLocallyFreeBaseChangeTowerObjIso_hom_aux R S T H,
      finiteLocallyFreeBaseChangeTowerObjIso_hom_aux R S T G]
    calc
      _ = (((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R T).map f).hom ≫
            (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app H) ≫
            (affineBaseChangeTowerEqIso R S T).hom.app H.obj ≫
            (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
              ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app
                H) ≫
            (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
              ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj H) := by
          simp only [Category.assoc]
      _ = (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G ≫
            ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R T))).map
                f.hom ≫
              (affineBaseChangeTowerEqIso R S T).hom.app H.obj) ≫
            (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
              ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app
                H) ≫
            (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
              ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj H) := by
          rw [hRT]
          simp only [Category.assoc]
      _ = (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G ≫
            (affineBaseChangeTowerEqIso R S T).hom.app G.obj ≫
            ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
                ((AffineGroupSchemeCat.baseChangeFunctor
                    (CommRingCat.ofHom (algebraMap R S))).map f.hom ≫
                  (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso
                    R S).inv.app H)) ≫
            (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
              ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj H) := by
          rw [hTow]
          simp only [Category.assoc, Functor.map_comp]
      _ = (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G ≫
            (affineBaseChangeTowerEqIso R S T).hom.app G.obj ≫
            (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
              ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app
                G) ≫
            ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
                ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).map f).hom ≫
              (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
                ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj H)) := by
          rw [hRS]
          simp only [Functor.map_comp, Category.assoc]
      _ = _ := by
          rw [hST]
          simp only [Category.assoc]
          rfl

/-- The forward component of `finiteLocallyFreeBaseChangeTowerIso` in `AffineGroupSchemeCat`. -/
theorem finiteLocallyFree_baseChange_towerIso_hom_app_hom
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((finiteLocallyFreeBaseChangeTowerIso R S T).hom.app G).hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app G ≫
        ((eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).hom.app G.obj ≫
        ((AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).hom.app G.obj ≫
        ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app G) ≫
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)))) := by
  have h : (finiteLocallyFreeBaseChangeTowerIso R S T).hom.app G =
      (finiteLocallyFreeBaseChangeTowerObjIso R S T G).hom :=
    NatIso.ofComponents_hom_app _ _ G
  exact (congrArg (fun x => x.hom) h).trans (finiteLocallyFreeBaseChangeTowerObjIso_hom_hom R S T G)

/-- The inverse component of `finiteLocallyFreeBaseChangeTowerIso` in `AffineGroupSchemeCat`. -/
theorem finiteLocallyFree_baseChange_towerIso_inv_app_hom
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((finiteLocallyFreeBaseChangeTowerIso R S T).inv.app G).hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).hom.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G) ≫
        (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).hom.app G) ≫
        (AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).inv.app G.obj ≫
        (eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).inv.app G.obj ≫
        (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).inv.app G := by
  have h : (finiteLocallyFreeBaseChangeTowerIso R S T).inv.app G =
      (finiteLocallyFreeBaseChangeTowerObjIso R S T G).inv :=
    NatIso.ofComponents_inv_app _ _ G
  exact (congrArg (fun x => x.hom) h).trans (finiteLocallyFreeBaseChangeTowerObjIso_inv_hom R S T G)

/-- The underlying `Mon (Over (Spec T))` morphism of
`(finiteLocallyFreeBaseChangeTowerIso R S T).hom.app G`, decomposed via
`baseChangeFunctorCompιIso` and `AffineGroupSchemeCat.baseChangeFunctorCompIso`. -/
theorem finiteLocallyFree_baseChange_towerIso_hom_app_hom_hom_hom
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((finiteLocallyFreeBaseChangeTowerIso R S T).hom.app G).hom.hom.hom =
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app
          G).hom.hom ≫
        (((eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).hom.app G.obj).hom.hom ≫
        (((AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).hom.app G.obj).hom.hom ≫
        (((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app
            G)).hom.hom ≫
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj
            G)).hom.hom))) :=
  congrArg (fun x => x.hom.hom) (finiteLocallyFree_baseChange_towerIso_hom_app_hom R S T G)

/-- The underlying `Mon (Over (Spec T))` morphism of
`(finiteLocallyFreeBaseChangeTowerIso R S T).inv.app G`, decomposed via
`baseChangeFunctorCompιIso` and `AffineGroupSchemeCat.baseChangeFunctorCompIso`. -/
theorem finiteLocallyFree_baseChange_towerIso_inv_app_hom_hom_hom
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((finiteLocallyFreeBaseChangeTowerIso R S T).inv.app G).hom.hom.hom =
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).hom.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)).hom.hom ≫
        ((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).hom.app
            G)).hom.hom ≫
        ((AffineGroupSchemeCat.baseChangeFunctorCompIso
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).inv.app G.obj).hom.hom ≫
        ((eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).inv.app G.obj).hom.hom ≫
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).inv.app
          G).hom.hom := by
  exact congrArg (fun x => x.hom.hom) (finiteLocallyFree_baseChange_towerIso_inv_app_hom R S T G)

/-- At the level of objects over `Spec T`, the middle factor in
`finiteLocallyFree_baseChange_towerIso_hom_app_hom_hom_hom` reduces to
`TauCeti.AlgebraicGeometry.Over.pullbackSpecMapComp`. -/
theorem finiteLocallyFree_baseChange_towerIso_hom_app_over
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((finiteLocallyFreeBaseChangeTowerIso R S T).hom.app G).hom.hom.hom.hom =
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R T).hom.app
          G).hom.hom.hom ≫
        (((eqToIso (congrArg AffineGroupSchemeCat.baseChangeFunctor
          (ofHom_algebraMap_tower R S T))).hom.app G.obj).hom.hom.hom ≫
        ((TauCeti.AlgebraicGeometry.Over.pullbackSpecMapComp
          (CommRingCat.ofHom (algebraMap R S))
          (CommRingCat.ofHom (algebraMap S T))).hom.app G.obj.obj.X ≫
        (((AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).inv.app
            G)).hom.hom.hom ≫
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso S T).inv.app
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj
            G)).hom.hom.hom))) := by
  have h := congrArg (fun x => x.hom)
    (finiteLocallyFree_baseChange_towerIso_hom_app_hom_hom_hom R S T G)
  exact h.trans <| congrArg (_ ≫ ·) <| congrArg (_ ≫ ·) <| congrArg (· ≫ _)
    (AffineGroupSchemeCat.baseChangeFunctorCompIso_hom_app_hom_hom_hom
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap S T)) G.obj)

/-- Natural isomorphism comparing the Cartier dual of a direct base change along `R → T` with the
two-stage base change of the Cartier dual along `R → S → T`. -/
noncomputable def cartierDualBaseChangeTowerIso
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R T).op ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor T ≅
      FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor S T :=
  FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeNatIso R T ≪≫
    Functor.isoWhiskerLeft
      (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R)
      (finiteLocallyFreeBaseChangeTowerIso R S T)

/-- **Cartier duality and base-change tower factorization.**
Transporting `finiteLocallyFreeHopfAlg_dual_baseChange_tower_compat` through `Spec` factors the
direct Cartier-dual base-change morphism `(cartierDualBaseChangeIso T G).hom` through the
intermediate base ring `S` via `baseChangeDualIso` at `S` and `T` and
`finiteLocallyFreeHopfAlgBaseChangeTowerIso`. -/
theorem cartierDual_baseChange_tower_compat
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    let E :=
      finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat T
    let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso T G).hom =
      E.functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
            (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeIso
              T G).hom).op ≫
        E.functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
            ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H)).op ≫
        E.functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
            (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom.op ≫
        E.functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap T
            (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom).op ≫
        E.functor.map
          ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app
            (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H)).op ≫
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso R T).app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))).inv := by
  intro E H
  rw [FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso_hom]
  have hfac := congrArg (fun φ => E.functor.map φ.op)
    (finiteLocallyFreeHopfAlg_baseChangeDualIso_tower_factor R S T H)
  let a : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange T H.dual ⟶
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange T
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H.dual) :=
    (finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H.dual
  let b := FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap T
    (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom
  let c := (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T
    (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).hom
  let d : (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange T
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)).dual ⟶
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange T H).dual :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
      ((finiteLocallyFreeHopfAlgBaseChangeTowerIso R S T).inv.app H)
  have hdecomp : E.functor.map (a ≫ b ≫ c ≫ d).op =
      E.functor.map d.op ≫ E.functor.map c.op ≫ E.functor.map b.op ≫ E.functor.map a.op := by
    have h1 : (a ≫ b ≫ c ≫ d).op = (b ≫ c ≫ d).op ≫ a.op := op_comp (f := a) (g := b ≫ c ≫ d)
    have h2 : (b ≫ c ≫ d).op = (c ≫ d).op ≫ b.op := op_comp (f := b) (g := c ≫ d)
    have h3 : (c ≫ d).op = d.op ≫ c.op := op_comp (f := c) (g := d)
    rw [h1, E.functor.map_comp, h2, E.functor.map_comp, h3, E.functor.map_comp,
      Category.assoc, Category.assoc]
  have hmap :
      E.functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom.op =
        E.functor.map d.op ≫ E.functor.map c.op ≫ E.functor.map b.op ≫ E.functor.map a.op :=
    hfac.trans hdecomp
  change E.functor.map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
        (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeIso
          T G).hom).op ≫
    E.functor.map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso T H).hom.op ≫
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso R T).app
      (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))).inv = _
  let k0 := E.functor.map
    (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
      (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeIso
        T G).hom).op
  let kinv := ((FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso R T).app
    (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))).inv
  exact congrArg (fun x => k0 ≫ x ≫ kinv) hmap |>.trans <| by
    change k0 ≫ ((E.functor.map d.op ≫ E.functor.map c.op ≫ E.functor.map b.op ≫
      E.functor.map a.op) ≫ kinv) =
      k0 ≫ E.functor.map d.op ≫ E.functor.map c.op ≫ E.functor.map b.op ≫
        E.functor.map a.op ≫ kinv
    exact congrArg (k0 ≫ ·) <|
      (Category.assoc (E.functor.map d.op) _ kinv).trans <|
      congrArg (E.functor.map d.op ≫ ·) <|
      (Category.assoc (E.functor.map c.op) _ kinv).trans <|
      congrArg (E.functor.map c.op ≫ ·) (Category.assoc (E.functor.map b.op) _ kinv)

end GroupSchemeBaseChange

/-! ### Section 3: Hopf-Spectrum and Coordinate-Hopf Compatibility -/

section HopfSpecCoordinateCompat

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

/-- **Hopf-spectrum base change composed with the full-subcategory inclusions.**
Bridges `hopfSpecBaseChangeNatIso` with `TauCeti.functorCompιIso` to identify the underlying group
object over `Spec S` of a base-changed Hopf spectrum with Mathlib's `hopfSpec` of the
scalar-extended coordinate Hopf algebra. -/
noncomputable def hopfSpecBaseChangeCompFunctorCompιIso
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S) ⋙
        (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι ⋙
        (affineGroupSchemeProperty (CommRingCat.of S)).ι ≅
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op ⋙
        (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S)
          (CommHopfAlgCat.{u} S)).op ⋙
        hopfSpec (CommRingCat.of S) :=
  Functor.isoWhiskerRight
      (FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso R S)
      ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι ⋙
        (affineGroupSchemeProperty (CommRingCat.of S)).ι) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op
      (functorCompιIso S)

/-- Pullback comparison obtained by factoring through `baseChangeFunctorCompιIso`,
`functorCompFullSubcategoryιIso`, and `AffineGroupSchemeCat.hopfSpecBaseChangeNatIso`. -/
noncomputable def hopfSpecBaseChangeViaFunctorCompFullSubcategoryιIso
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor ⋙
        FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S) ⋙
        (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι ≅
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op ⋙
        (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S)
          (CommHopfAlgCat.{u} S)).op ⋙
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor
      (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (functorCompFullSubcategoryιIso R)
      (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op
      (AffineGroupSchemeCat.hopfSpecBaseChangeNatIso (R := R) (S := S)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctorCompιIso R S))
      (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
      simp only [Functor.comp_obj, Functor.comp_map, Iso.refl_hom, Category.comp_id,
        Category.id_comp]
      rfl

/-- **Coordinate Hopf algebra base-change compatibility with `hopfSpecCoordinateHopfAlgebraIso`.**
Identifies the affine group scheme associated with the scalar-extended coordinate Hopf algebra of
`G` with the affine pullback of `G`, bridging `coordinateHopfAlgebraBaseChangeNatIso`,
`hopfSpecCoordinateHopfAlgebraIso`, and `baseChangeFunctorCompιIso`. -/
noncomputable def coordinateHopfBaseChangeHopfSpecCompat
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor.obj
        (op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S
          (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G)).obj) ≅
      (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S))).obj
        ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.obj G) :=
  (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor.mapIso
      ((forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S) (CommHopfAlgCat.{u} S)).mapIso
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeNatIso R S).app
          (op G))).op ≪≫
    FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso S
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G) ≪≫
    (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctorCompιIso R S).app G

/-- **Cartier-dual base-change compatibility with coordinate Hopf algebras.**
Moving `hopfSpecBaseChangeNatIso` to the left side of `cartierDualBaseChangeIso_hom` shows that
`cartierDualBaseChangeIso` followed by `hopfSpecBaseChangeNatIso` is the Hopf-spectrum image of
`baseChangeDualIso` composed with the dual of `coordinateHopfAlgebraBaseChangeIso`. -/
theorem cartierDual_baseChange_coordinateHopf_compat
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    let E :=
      finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat S
    let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso S G).hom ≫
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso R S).app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))).hom =
      E.functor.map
        ((FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom ≫
          FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
            (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeIso
              S G).hom).op := by
  intro E H
  rw [FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso_hom]
  let f₁ := E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
    (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeIso S G).hom).op
  let f₂ := E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S H).hom.op
  let α := (FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso R S).app
    (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H))
  have h1 : (f₁ ≫ f₂ ≫ α.inv) ≫ α.hom = f₁ ≫ f₂ ≫ (α.inv ≫ α.hom) :=
    (Category.assoc _ _ _).trans <| congrArg (f₁ ≫ ·) (Category.assoc f₂ α.inv α.hom)
  have h2 : f₁ ≫ f₂ ≫ (α.inv ≫ α.hom) = f₁ ≫ f₂ ≫ 𝟙 _ :=
    congrArg (fun k => f₁ ≫ f₂ ≫ k) α.inv_hom_id
  have h3 : f₁ ≫ f₂ ≫ 𝟙 _ = f₁ ≫ f₂ := congrArg (f₁ ≫ ·) (Category.comp_id f₂)
  exact h1.trans <| h2.trans <| h3.trans <| (E.functor.map_comp _ _).symm.trans <|
    congrArg E.functor.map (op_comp (f := _) (g := _)).symm

end HopfSpecCoordinateCompat

/-! ### Section 4: Stalk Rank Preservation and Local Constancy -/

section RankPreservation

/-- Linear equivalence between the underlying modules of isomorphic objects in
`FiniteLocallyFreeBicommutativeHopfAlgCat`. -/
private noncomputable def hopfIsoToLinearEquiv
    {R : Type u} [CommRing R]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : H ≅ K) :
    H ≃ₗ[R] K :=
  LinearEquiv.ofLinearMap
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom).toLinearMap
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv).toLinearMap
    (by
      ext x
      have h := congrArg (fun f => FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f x)
        e.inv_hom_id
      exact h)
    (by
      ext x
      have h := congrArg (fun f => FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f x)
        e.hom_inv_id
      exact h)

/-- **Stalk-rank preservation under base change of finite locally free Hopf algebras.**
The stalk rank of `S ⊗[R] H` at `p ∈ Spec S` equals the stalk rank of `H` at the contracted prime
`p.comap (algebraMap R S) ∈ Spec R`. -/
theorem rankAtStalk_finiteLocallyFreeHopfAlg_baseChange
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (p : PrimeSpectrum S) :
    Module.rankAtStalk (R := S)
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H) p =
      Module.rankAtStalk (R := R) H (PrimeSpectrum.comap (algebraMap R S) p) := by
  have : Module.Flat R H := Module.Flat.of_projective
  exact Module.rankAtStalk_baseChange (R := R) (M := H) (S := S) p

/-- Iterated base change along a scalar tower `R → S → T` preserves stalk rank consistently with
direct base change along `R → T`. -/
theorem rankAtStalk_finiteLocallyFreeHopfAlg_baseChange_tower
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (p : PrimeSpectrum T) :
    Module.rankAtStalk (R := T)
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange T
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)) p =
      Module.rankAtStalk (R := R) H (PrimeSpectrum.comap (algebraMap R T) p) := by
  rw [rankAtStalk_finiteLocallyFreeHopfAlg_baseChange S T,
    rankAtStalk_finiteLocallyFreeHopfAlg_baseChange R S]
  congr 1
  ext x
  change algebraMap R S x ∈ Ideal.comap (algebraMap S T) p.asIdeal ↔
    algebraMap R T x ∈ p.asIdeal
  rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply R S T]

/-- **Stalk-rank preservation under finite dualization.**
The convolution dual of a finite locally free bicommutative Hopf algebra has the same stalk rank
at every prime ideal of `R`. -/
theorem rankAtStalk_finiteLocallyFreeHopfAlg_dual
    (R : Type u) [CommRing R]
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H) p =
      Module.rankAtStalk (R := R) H p := by
  have h1 :
      Module.rankAtStalk (R := R) (FiniteLocallyFreeBicommutativeHopfAlgCat.dual H) =
        Module.rankAtStalk (R := R) (Module.Dual R H) :=
    Module.rankAtStalk_eq_of_equiv (WithConv.linearEquiv R (Module.Dual R H))
  rw [congrFun h1 p]
  exact congrFun (TauCeti.Module.rankAtStalk_dual R H) p

/-- **Group-scheme rank equals coordinate Hopf algebra stalk rank.**
For any finite locally free commutative affine group scheme `G` over `Spec R`, its scheme-theoretic
`finrank` at `x ∈ Spec R` coincides with `Module.rankAtStalk` of its coordinate Hopf algebra. -/
theorem finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk
    (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (x : PrimeSpectrum R) :
    G.obj.obj.X.hom.finrank x =
      Module.rankAtStalk (R := R)
        (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G) x := by
  let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G
  let e : (hopfSpec (CommRingCat.of R)).obj (op H.obj) ≅ G.obj.obj :=
    ((commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (CommRingCat.of R)).app
        (op H.obj)).symm ≪≫
      (affineGroupSchemeProperty (CommRingCat.of R)).ι.mapIso
        (FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R G)
  have hfac : e.hom.hom.hom.left ≫ G.obj.obj.X.hom =
      ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom :=
    Over.w e.hom.hom.hom
  have : IsIso e.hom.hom.hom.left := by
    let eScheme : ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.left ≅ G.obj.obj.X.left :=
      (Over.forget (Spec (CommRingCat.of R))).mapIso ((Grp.forget _).mapIso e)
    exact (inferInstance : IsIso eScheme.hom)
  have hfin : G.obj.obj.X.hom.finrank =
      (((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X.hom).finrank := by
    rw [← hfac, Scheme.Hom.finrank_comp_left_of_isIso]
  have : Module.Flat R H.obj := Module.Flat.of_projective
  rw [congrFun hfin x]
  exact TauCeti.finrank_hopfSpec R H.obj x

/-- **Group-scheme rank is preserved under arbitrary base change.**
Pulling back `G` along `Spec S ⟶ Spec R` pulls back its rank function along
`PrimeSpectrum.comap (algebraMap R S)`. -/
theorem finrank_finiteLocallyFreeGroupScheme_baseChange
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (x : PrimeSpectrum S) :
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G).obj.obj.X.hom.finrank
        x =
      G.obj.obj.X.hom.finrank (PrimeSpectrum.comap (algebraMap R S) x) := by
  rw [finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk S,
    finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk R]
  have heq :
      Module.rankAtStalk (R := S)
          (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra S
            ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj G)) =
        Module.rankAtStalk (R := S)
          (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S
            (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G)) :=
    Module.rankAtStalk_eq_of_equiv
      (hopfIsoToLinearEquiv
        (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeIso S G))
  rw [congrFun heq x]
  exact rankAtStalk_finiteLocallyFreeHopfAlg_baseChange R S _ x

/-- **Group-scheme rank is invariant under Cartier duality.**
At every point `x ∈ Spec R`, a finite locally free commutative affine group scheme and its Cartier
dual have the same rank. -/
theorem finrank_cartierDual_eq
    (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (x : PrimeSpectrum R) :
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R G).obj.obj.X.hom.finrank x =
      G.obj.obj.X.hom.finrank x := by
  rw [finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk R,
    finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk R]
  have heq :
      Module.rankAtStalk (R := R)
          (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R
            (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R G)) =
        Module.rankAtStalk (R := R)
          (FiniteLocallyFreeBicommutativeHopfAlgCat.dual
            (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G)) :=
    Module.rankAtStalk_eq_of_equiv
      (hopfIsoToLinearEquiv
        (FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraCartierDualIso R G))
  rw [congrFun heq x]
  exact rankAtStalk_finiteLocallyFreeHopfAlg_dual R _ x

/-- **Local constancy of the rank of a finite locally free commutative affine group scheme.** -/
theorem isLocallyConstant_finrank_finiteLocallyFreeGroupScheme
    (R : Type u) [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    IsLocallyConstant (G.obj.obj.X.hom.finrank : PrimeSpectrum R → ℕ) := by
  let H := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra R G
  have hfun : (G.obj.obj.X.hom.finrank : PrimeSpectrum R → ℕ) =
      Module.rankAtStalk (R := R) H :=
    funext (finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk R G)
  rw [hfun]
  have : Module.FinitePresentation R H := Module.finitePresentation_of_projective R H
  have : Module.Flat R H := Module.Flat.of_projective
  exact Module.isLocallyConstant_rankAtStalk (R := R) (M := H)

end RankPreservation

/-! ### Section 5: Non-Degenerate Concrete Witnesses -/

section Witnesses

private theorem zmodTwo_monoidAlgebra_rankAtStalk (x : PrimeSpectrum ℤ) :
    Module.rankAtStalk (R := ℤ) (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) x = 2 := by
  have hfree : Module.rankAtStalk (R := ℤ) (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) =
      Function.const (PrimeSpectrum ℤ)
        (Module.finrank ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) :=
    Module.rankAtStalk_eq_finrank_of_free (R := ℤ)
      (M := MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
  rw [congrFun hfree x]
  dsimp only [Function.const_apply]
  change Module.finrank ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) = 2
  rw [(MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ).repr.finrank_eq,
    Module.finrank_finsupp_self]
  exact ZMod.card 2

private theorem zmodTwo_monoidAlgebra_nonzero_integral :
    ∃ t : MonoidAlgebra ℤ (Multiplicative (ZMod 2)),
      t ≠ 0 ∧ ∀ a : MonoidAlgebra ℤ (Multiplicative (ZMod 2)),
        a * t = Coalgebra.counit (R := ℤ) a • t := by
  refine ⟨∑ g : Multiplicative (ZMod 2), MonoidAlgebra.single g (1 : ℤ), ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun a : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) => a.coeff 1) h0
    simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply] at h1
  · exact (TauCeti.mem_leftIntegral_iff).mp
      (MonoidAlgebra.sum_single_one_mem_leftIntegral ℤ (Multiplicative (ZMod 2)))

private theorem zmodTwo_monoidAlgebra_counit_ne_coord :
    Coalgebra.counit (R := ℤ) (A := MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ≠
      (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ).coord 1 := by
  intro heq
  have hc : TauCeti.IsLeftCointegral
      ((MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ).coord 1) :=
    TauCeti.isLeftCointegral_monoidAlgebra_coord_one
  rw [← heq] at hc
  have hnot : ¬ TauCeti.IsLeftCointegral
      (Coalgebra.counit (R := ℤ) (A := MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) :=
    TauCeti.not_isLeftCointegral_monoidAlgebra_counit (m := Multiplicative.ofAdd (1 : ZMod 2))
      (by decide)
  exact hnot hc

private theorem rankAtStalk_hopfIso_eq {R : Type u} [CommRing R]
    {H₁ H₂ : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : H₁ ≅ H₂) :
    Module.rankAtStalk (R := R) H₁ = Module.rankAtStalk (R := R) H₂ :=
  Module.rankAtStalk_eq_of_equiv (hopfIsoToLinearEquiv e)

/-- **Rank-2 non-degenerate witness over the scalar tower `ℤ → ℚ → ℚ[X]`.**
The group algebra `ℤ[Multiplicative (ZMod 2)]` (representing the finite flat group scheme `μ₂` over
`Spec ℤ`) defines a finite locally free commutative affine group scheme over `ℤ` whose rank is
identically `2` over `Spec ℤ`, over `Spec ℚ`, over `Spec ℚ[X]`, under iterated base change along
`ℤ → ℚ → ℚ[X]`, and after Cartier dualization; moreover its coordinate Hopf algebra admits a
nonzero left integral and its counit is distinct from the coordinate functional at `1`. -/
theorem finiteLocallyFreeGroupScheme_zmodTwo_witness :
    ∃ (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of ℤ)),
      (∀ x : PrimeSpectrum ℤ, G.obj.obj.X.hom.finrank x = 2) ∧
      (∀ x : PrimeSpectrum ℤ,
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual ℤ G).obj.obj.X.hom.finrank x = 2) ∧
      (∀ y : PrimeSpectrum ℚ,
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor ℤ ℚ).obj
          G).obj.obj.X.hom.finrank y = 2) ∧
      (∀ z : PrimeSpectrum ℚ[X],
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor ℤ ℚ[X]).obj
          G).obj.obj.X.hom.finrank z = 2) ∧
      (∀ z : PrimeSpectrum ℚ[X],
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor ℚ ℚ[X]).obj
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor ℤ ℚ).obj
            G)).obj.obj.X.hom.finrank z = 2) ∧
      (∀ z : PrimeSpectrum ℚ[X],
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual ℚ[X]
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor ℤ ℚ[X]).obj
            G)).obj.obj.X.hom.finrank z = 2) ∧
      (∃ t : MonoidAlgebra ℤ (Multiplicative (ZMod 2)),
        t ≠ 0 ∧ ∀ a : MonoidAlgebra ℤ (Multiplicative (ZMod 2)),
          a * t = Coalgebra.counit (R := ℤ) a • t) ∧
      Coalgebra.counit (R := ℤ) (A := MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ≠
        (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ).coord 1 := by
  let H : FiniteLocallyFreeBicommutativeHopfAlgCat.{0} ℤ :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.of ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat ℤ
  let G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of ℤ) := E.functor.obj (op H)
  have hrankG : ∀ x : PrimeSpectrum ℤ, G.obj.obj.X.hom.finrank x = 2 := by
    intro x
    rw [finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk ℤ G x]
    let H' := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra ℤ G
    let eCoord : H' ≅ H := (E.rightOp.unitIso.app H).symm
    have heq := congrFun (rankAtStalk_hopfIso_eq eCoord) x
    refine heq.trans ?_
    convert zmodTwo_monoidAlgebra_rankAtStalk x
  refine ⟨G, hrankG, ?_, ?_, ?_, ?_, ?_, zmodTwo_monoidAlgebra_nonzero_integral,
    zmodTwo_monoidAlgebra_counit_ne_coord⟩
  · intro x; rw [finrank_cartierDual_eq ℤ G x]; exact hrankG x
  · intro y; rw [finrank_finiteLocallyFreeGroupScheme_baseChange ℤ ℚ G y]; exact hrankG _
  · intro z; rw [finrank_finiteLocallyFreeGroupScheme_baseChange ℤ ℚ[X] G z]; exact hrankG _
  · intro z
    rw [finrank_finiteLocallyFreeGroupScheme_baseChange ℚ ℚ[X],
      finrank_finiteLocallyFreeGroupScheme_baseChange ℤ ℚ]
    exact hrankG _
  · intro z
    rw [finrank_cartierDual_eq ℚ[X], finrank_finiteLocallyFreeGroupScheme_baseChange ℤ ℚ[X]]
    exact hrankG _

/-- **Rank-1 trivial witness over `ℤ`.**
The base ring `ℤ` itself defines the trivial finite locally free commutative affine group scheme
over `Spec ℤ`, whose rank is `1` at every prime ideal of `ℤ`, over its Cartier dual, and after
base change to `ℚ`. -/
theorem finiteLocallyFreeGroupScheme_trivial_witness :
    ∃ (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of ℤ)),
      (∀ x : PrimeSpectrum ℤ, G.obj.obj.X.hom.finrank x = 1) ∧
      (∀ x : PrimeSpectrum ℤ,
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual ℤ G).obj.obj.X.hom.finrank x = 1) ∧
      (∀ y : PrimeSpectrum ℚ,
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor ℤ ℚ).obj
          G).obj.obj.X.hom.finrank y = 1) := by
  let H : FiniteLocallyFreeBicommutativeHopfAlgCat.{0} ℤ :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.of ℤ ℤ
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat ℤ
  let G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of ℤ) := E.functor.obj (op H)
  have hrankG : ∀ x : PrimeSpectrum ℤ, G.obj.obj.X.hom.finrank x = 1 := by
    intro x
    rw [finrank_finiteLocallyFreeGroupScheme_eq_rankAtStalk ℤ G x]
    let H' := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra ℤ G
    let eCoord : H' ≅ H := (E.rightOp.unitIso.app H).symm
    refine (congrFun (rankAtStalk_hopfIso_eq eCoord) x).trans ?_
    convert congrFun (Module.rankAtStalk_self (R := ℤ)) x
  refine ⟨G, hrankG, ?_, ?_⟩
  · intro x; rw [finrank_cartierDual_eq ℤ G x]; exact hrankG x
  · intro y; rw [finrank_finiteLocallyFreeGroupScheme_baseChange ℤ ℚ G y]; exact hrankG _

end Witnesses

end AlgebraicGeometry.CartierRelSpecSerreInterop
