/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.CommutativeAlgebra.MatrixFactorization.Dual.Equivalence
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Homotopy
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Biproduct

import Mathlib.LinearAlgebra.Contraction
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Quotient.Preadditive
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Dual
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Homology.Curved.Duplex
import TauCeti.Algebra.Homology.Curved.Dual
import TauCeti.Algebra.Homology.Curved.Tensor
import TauCeti.CommutativeAlgebra.MatrixFactorization.Dual.Basic
import TauCeti.CommutativeAlgebra.MatrixFactorization.Dual.Homotopy
import TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic

/-!
# Homotopy Dual–Tensor Bridge for Matrix Factorizations

Categorical and homotopy-level compatibility between crossed-transpose duality, biproducts,
graded tensor products, unitors, and internal Hom of finite-projective matrix factorizations over
a commutative ring `S`.
-/

public section

universe u

namespace RingTheory.MatFactDualBackelinInterop

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite TauCeti
open TauCeti.MatrixFactorization (dual dualMap dualFunctor dualEquivalence homotopyDualFunctor
  homotopyTensor nullHomotopic tensorObj tensorHom biprodFst biprodSnd biprodInl biprodInr
  biprodLift biprodDesc)

attribute [local instance] FGModuleCat.projective_biprod

/-! ### 1. Potential transport along equalities of potentials -/

section CastPotential
variable {S : Type u} [CommRing S]

/-- Reindex a matrix factorization along `h : w₁ = w₂`, preserving modules and differentials. -/
@[expose] noncomputable def castPotentialObj {w₁ w₂ : S} (h : w₁ = w₂)
    (X : MatrixFactorization S w₁) : MatrixFactorization S w₂ :=
  MatrixFactorization.ofCurvedDuplex
    { X₀ := X.obj.X₀, X₁ := X.obj.X₁, d₀ := X.obj.d₀, d₁ := X.obj.d₁
      d₀_comp_d₁ := by rw [← h]; exact X.obj.d₀_comp_d₁
      d₁_comp_d₀ := by rw [← h]; exact X.obj.d₁_comp_d₀ } inferInstance inferInstance

/-- Even module of `castPotentialObj`. -/
@[simp] theorem castPotentialObj_X₀ {w₁ w₂ : S} (h : w₁ = w₂) (X : MatrixFactorization S w₁) :
    (castPotentialObj h X).obj.X₀ = X.obj.X₀ := (rfl)

/-- Odd module of `castPotentialObj`. -/
@[simp] theorem castPotentialObj_X₁ {w₁ w₂ : S} (h : w₁ = w₂) (X : MatrixFactorization S w₁) :
    (castPotentialObj h X).obj.X₁ = X.obj.X₁ := (rfl)

/-- Even differential of `castPotentialObj`. -/
@[simp] theorem castPotentialObj_d₀ {w₁ w₂ : S} (h : w₁ = w₂) (X : MatrixFactorization S w₁) :
    (castPotentialObj h X).obj.d₀ = X.obj.d₀ := (rfl)

/-- Odd differential of `castPotentialObj`. -/
@[simp] theorem castPotentialObj_d₁ {w₁ w₂ : S} (h : w₁ = w₂) (X : MatrixFactorization S w₁) :
    (castPotentialObj h X).obj.d₁ = X.obj.d₁ := (rfl)

/-- Potential transport along `rfl` is the identity on objects. -/
@[simp] theorem castPotentialObj_rfl {w : S} (X : MatrixFactorization S w) :
    castPotentialObj (rfl : w = w) X = X := (rfl)

/-- Reindex a morphism of matrix factorizations along `h : w₁ = w₂`. -/
noncomputable def castPotentialMap {w₁ w₂ : S} (h : w₁ = w₂)
    {X Y : MatrixFactorization S w₁} (f : X ⟶ Y) : castPotentialObj h X ⟶ castPotentialObj h Y :=
  ObjectProperty.homMk (CurvedDuplex.homMk f.hom.f₀ f.hom.f₁ f.hom.comm₀ f.hom.comm₁)

/-- Even component of `castPotentialMap`. -/
@[simp] theorem castPotentialMap_f₀ {w₁ w₂ : S} (h : w₁ = w₂)
    {X Y : MatrixFactorization S w₁} (f : X ⟶ Y) : (castPotentialMap h f).hom.f₀ = f.hom.f₀ := (rfl)

/-- Odd component of `castPotentialMap`. -/
@[simp] theorem castPotentialMap_f₁ {w₁ w₂ : S} (h : w₁ = w₂)
    {X Y : MatrixFactorization S w₁} (f : X ⟶ Y) : (castPotentialMap h f).hom.f₁ = f.hom.f₁ := (rfl)

/-- Potential transport along `rfl` is the identity on morphisms. -/
@[simp] theorem castPotentialMap_rfl {w : S} {X Y : MatrixFactorization S w} (f : X ⟶ Y) :
    castPotentialMap (rfl : w = w) f = f := InducedCategory.hom_ext (CurvedDuplex.hom_ext rfl rfl)

/-- Potential transport preserves identities. -/
@[simp] theorem castPotentialMap_id {w₁ w₂ : S} (h : w₁ = w₂) (X : MatrixFactorization S w₁) :
    castPotentialMap h (𝟙 X) = 𝟙 (castPotentialObj h X) :=
  InducedCategory.hom_ext (CurvedDuplex.hom_ext rfl rfl)

/-- Potential transport preserves composition. -/
@[simp] theorem castPotentialMap_comp {w₁ w₂ : S} (h : w₁ = w₂) {X Y Z : MatrixFactorization S w₁}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    castPotentialMap h (f ≫ g) = castPotentialMap h f ≫ castPotentialMap h g :=
  InducedCategory.hom_ext (CurvedDuplex.hom_ext rfl rfl)

/-- Potential transport along `h : w₁ = w₂` as an `S`-linear functor. -/
@[expose] noncomputable def castPotentialFunctor {w₁ w₂ : S} (h : w₁ = w₂) :
    MatrixFactorization S w₁ ⥤ MatrixFactorization S w₂ where
  obj := castPotentialObj h
  map := castPotentialMap h
  map_id := castPotentialMap_id h
  map_comp := castPotentialMap_comp h

/-- Object action of `castPotentialFunctor`. -/
@[simp] theorem castPotentialFunctor_obj {w₁ w₂ : S} (h : w₁ = w₂)
    (X : MatrixFactorization S w₁) : (castPotentialFunctor h).obj X = castPotentialObj h X := (rfl)

/-- Morphism action of `castPotentialFunctor`. -/
@[simp] theorem castPotentialFunctor_map {w₁ w₂ : S} (h : w₁ = w₂)
    {X Y : MatrixFactorization S w₁} (f : X ⟶ Y) :
    (castPotentialFunctor h).map f = castPotentialMap h f := (rfl)

instance {w₁ w₂ : S} (h : w₁ = w₂) : (castPotentialFunctor h).Additive where
  map_add := fun {_ _} _ _ ↦ InducedCategory.hom_ext (CurvedDuplex.hom_ext rfl rfl)

instance {w₁ w₂ : S} (h : w₁ = w₂) : (castPotentialFunctor h).Linear S where
  map_smul := fun _ _ ↦ InducedCategory.hom_ext (CurvedDuplex.hom_ext rfl rfl)

/-- Potential transport along `h : w₁ = w₂` is an equivalence of categories. -/
noncomputable def castPotentialEquivalence {w₁ w₂ : S} (h : w₁ = w₂) :
    MatrixFactorization S w₁ ≌ MatrixFactorization S w₂ :=
  CategoryTheory.Equivalence.mk (castPotentialFunctor h) (castPotentialFunctor h.symm)
    (NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦
      InducedCategory.hom_ext (CurvedDuplex.hom_ext (by simp; rfl) (by simp; rfl))))
    (NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦
      InducedCategory.hom_ext (CurvedDuplex.hom_ext (by simp; rfl) (by simp; rfl))))

/-- Forward functor of `castPotentialEquivalence`. -/
@[simp] theorem castPotentialEquivalence_functor {w₁ w₂ : S} (h : w₁ = w₂) :
    (castPotentialEquivalence h).functor = castPotentialFunctor h := (rfl)

/-- Inverse functor of `castPotentialEquivalence`. -/
@[simp] theorem castPotentialEquivalence_inverse {w₁ w₂ : S} (h : w₁ = w₂) :
    (castPotentialEquivalence h).inverse = castPotentialFunctor h.symm := (rfl)

instance {w₁ w₂ : S} (h : w₁ = w₂) : (castPotentialEquivalence h).functor.Additive := by
  rw [castPotentialEquivalence_functor]; infer_instance

/-- Null-homotopic morphisms are preserved and reflected by potential transport. -/
theorem castPotentialMap_mem_nullHomotopic_iff {w₁ w₂ : S} (h : w₁ = w₂)
    {X Y : MatrixFactorization S w₁} (f : X ⟶ Y) :
    castPotentialMap h f ∈ (nullHomotopic (S := S) (w := w₂)).hom _ _ ↔
      f ∈ (nullHomotopic (S := S) (w := w₁)).hom X Y := by
  subst h; rw [castPotentialMap_rfl]; exact Iff.rfl

/-- Comapping the null-homotopic ideal along `castPotentialFunctor h`. -/
theorem comap_castPotentialFunctor_nullHomotopic {w₁ w₂ : S} (h : w₁ = w₂) :
    (nullHomotopic (S := S) (w := w₂)).comap (castPotentialFunctor h) =
      nullHomotopic (S := S) (w := w₁) := by
  subst h; ext X Y f
  rw [MorphismIdeal.mem_comap_hom, castPotentialFunctor_map, castPotentialMap_rfl]; exact Iff.rfl

/-- Potential transport descended to the homotopy category. -/
noncomputable def homotopyCastPotentialFunctor {w₁ w₂ : S} (h : w₁ = w₂) :
    MatrixFactorization.HomotopyCategory (S := S) (w := w₁) ⥤
      MatrixFactorization.HomotopyCategory (S := S) (w := w₂) :=
  (nullHomotopic (S := S) (w := w₁)).map (nullHomotopic (S := S) (w := w₂))
    (castPotentialFunctor h) (comap_castPotentialFunctor_nullHomotopic h).ge

instance {w₁ w₂ : S} (h : w₁ = w₂) : (homotopyCastPotentialFunctor h).Additive := by
  unfold homotopyCastPotentialFunctor; infer_instance

/-- Potential transport commutes strictly with the homotopy quotient functors. -/
theorem castPotentialFunctor_comp_quotientFunctor {w₁ w₂ : S} (h : w₁ = w₂) :
    (nullHomotopic (S := S) (w := w₁)).quotientFunctor ⋙ homotopyCastPotentialFunctor h =
      castPotentialFunctor h ⋙ (nullHomotopic (S := S) (w := w₂)).quotientFunctor :=
  MorphismIdeal.quotientFunctor_comp_map _ _ _ _

/-- Object action of `homotopyCastPotentialFunctor` on quotient objects. -/
@[simp] theorem homotopyCastPotentialFunctor_obj_quotientFunctor_obj {w₁ w₂ : S} (h : w₁ = w₂)
    (X : MatrixFactorization S w₁) :
    (homotopyCastPotentialFunctor h).obj
        ((nullHomotopic (S := S) (w := w₁)).quotientFunctor.obj X) =
      (nullHomotopic (S := S) (w := w₂)).quotientFunctor.obj (castPotentialObj h X) :=
  MorphismIdeal.map_obj_quotientFunctor_obj _ _ _ _ X

/-- Morphism action of `homotopyCastPotentialFunctor` on quotient morphisms. -/
@[reassoc (attr := simp), simp]
theorem homotopyCastPotentialFunctor_map_quotientFunctor_map {w₁ w₂ : S} (h : w₁ = w₂)
    {X Y : MatrixFactorization S w₁} (f : X ⟶ Y) :
    (homotopyCastPotentialFunctor h).map
        ((nullHomotopic (S := S) (w := w₁)).quotientFunctor.map f) ≫
      eqToHom (homotopyCastPotentialFunctor_obj_quotientFunctor_obj h Y) =
    eqToHom (homotopyCastPotentialFunctor_obj_quotientFunctor_obj h X) ≫
      (nullHomotopic (S := S) (w := w₂)).quotientFunctor.map (castPotentialMap h f) :=
  MorphismIdeal.map_map_quotientFunctor_map _ _ _ _ f

/-- Potential transport equivalence on the homotopy category. -/
noncomputable def homotopyCastPotentialEquivalence {w₁ w₂ : S} (h : w₁ = w₂) :
    MatrixFactorization.HomotopyCategory (S := S) (w := w₁) ≌
      MatrixFactorization.HomotopyCategory (S := S) (w := w₂) :=
  MorphismIdeal.mapEquivalence (castPotentialEquivalence h)
    (nullHomotopic (S := S) (w := w₁)) (nullHomotopic (S := S) (w := w₂))
    (by subst h; ext X Y f; rw [MorphismIdeal.mem_comap_hom, castPotentialEquivalence_functor,
        castPotentialFunctor_map, castPotentialMap_rfl]; exact Iff.rfl)

/-- Forward functor of `homotopyCastPotentialEquivalence`. -/
@[simp] theorem homotopyCastPotentialEquivalence_functor {w₁ w₂ : S} (h : w₁ = w₂) :
    (homotopyCastPotentialEquivalence h).functor = homotopyCastPotentialFunctor h :=
  MorphismIdeal.mapEquivalence_functor _ _ _ _

/-- Inverse functor of `homotopyCastPotentialEquivalence`. -/
@[simp] theorem homotopyCastPotentialEquivalence_inverse {w₁ w₂ : S} (h : w₁ = w₂) :
    (homotopyCastPotentialEquivalence h).inverse = homotopyCastPotentialFunctor h.symm :=
  MorphismIdeal.mapEquivalence_inverse _ _ _ _

end CastPotential

/-! ### 2. Finite-projective `FGModuleCat` dual-biproduct and dual-tensor isomorphisms -/

section FGModuleCatDualInterop
variable {S : Type u} [CommRing S]

/-- Canonical isomorphism `(A ⊞ B)∨ ≅ A∨ ⊞ B∨` for finite-projective `S`-modules. -/
noncomputable def fgDualBiprodIso (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    FGModuleCat.dual S (A ⊞ B) ≅ FGModuleCat.dual S A ⊞ FGModuleCat.dual S B where
  hom := biprod.lift (FGModuleCat.dualMap biprod.inl) (FGModuleCat.dualMap biprod.inr)
  inv := biprod.desc (FGModuleCat.dualMap biprod.fst) (FGModuleCat.dualMap biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← FGModuleCat.dualMap_comp, ← FGModuleCat.dualMap_comp,
      ← FGModuleCat.dualMap_add, biprod.total, FGModuleCat.dualMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← FGModuleCat.dualMap_comp]

/-- First projection of `fgDualBiprodIso.hom`. -/
@[reassoc (attr := simp), simp] theorem fgDualBiprodIso_hom_fst (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    (fgDualBiprodIso A B).hom ≫ biprod.fst = FGModuleCat.dualMap biprod.inl := biprod.lift_fst _ _

/-- Second projection of `fgDualBiprodIso.hom`. -/
@[reassoc (attr := simp), simp] theorem fgDualBiprodIso_hom_snd (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    (fgDualBiprodIso A B).hom ≫ biprod.snd = FGModuleCat.dualMap biprod.inr := biprod.lift_snd _ _

/-- Left inclusion into `fgDualBiprodIso.inv`. -/
@[reassoc (attr := simp), simp] theorem fgDualBiprodIso_inl_inv (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    biprod.inl ≫ (fgDualBiprodIso A B).inv = FGModuleCat.dualMap biprod.fst := biprod.inl_desc _ _

/-- Right inclusion into `fgDualBiprodIso.inv`. -/
@[reassoc (attr := simp), simp] theorem fgDualBiprodIso_inr_inv (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    biprod.inr ≫ (fgDualBiprodIso A B).inv = FGModuleCat.dualMap biprod.snd := biprod.inr_desc _ _

/-- Naturality of `fgDualBiprodIso` with respect to `biprod.map f g`. -/
@[reassoc (attr := simp), simp] theorem fgDualBiprodIso_naturality
    {A A' B B' : FGModuleCat.{u} S} [Module.Projective S A] [Module.Projective S A']
    [Module.Projective S B] [Module.Projective S B'] (f : A ⟶ A') (g : B ⟶ B') :
    FGModuleCat.dualMap (biprod.map f g) ≫ (fgDualBiprodIso A B).hom =
      (fgDualBiprodIso A' B').hom ≫ biprod.map (FGModuleCat.dualMap f) (FGModuleCat.dualMap g) := by
  apply biprod.hom_ext <;> simp [← FGModuleCat.dualMap_comp]

/-- Canonical isomorphism `(A ⊗ B)∨ ≅ A∨ ⊗ B∨` via `(TensorProduct.dualDistribEquiv S A B).symm`. -/
noncomputable def fgDualTensorIso (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    FGModuleCat.dual S (A ⊗ B) ≅ FGModuleCat.dual S A ⊗ FGModuleCat.dual S B where
  hom := FGModuleCat.ofHom (TensorProduct.dualDistribEquiv S A B).symm.toLinearMap
  inv := FGModuleCat.ofHom (TensorProduct.dualDistribEquiv S A B).toLinearMap
  hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun φ ↦
    (TensorProduct.dualDistribEquiv S A B).apply_symm_apply φ)
  inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun z ↦
    (TensorProduct.dualDistribEquiv S A B).symm_apply_apply z)

/-- Underlying linear map of `(fgDualTensorIso A B).inv`. -/
@[simp] theorem fgDualTensorIso_inv_hom_hom (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    (fgDualTensorIso A B).inv.hom.hom = (TensorProduct.dualDistribEquiv S A B).toLinearMap := (rfl)

/-- Underlying linear map of `(fgDualTensorIso A B).hom`. -/
@[simp] theorem fgDualTensorIso_hom_hom_hom (A B : FGModuleCat.{u} S)
    [Module.Projective S A] [Module.Projective S B] :
    (fgDualTensorIso A B).hom.hom.hom =
      (TensorProduct.dualDistribEquiv S A B).symm.toLinearMap := (rfl)

/-- Naturality of `(fgDualTensorIso A B).inv` with respect to `f ⊗ₘ g`. -/
@[reassoc] theorem fgDualTensorIso_inv_naturality {A A' B B' : FGModuleCat.{u} S}
    [Module.Projective S A] [Module.Projective S A']
    [Module.Projective S B] [Module.Projective S B'] (f : A ⟶ A') (g : B ⟶ B') :
    (FGModuleCat.dualMap f ⊗ₘ FGModuleCat.dualMap g) ≫ (fgDualTensorIso A B).inv =
      (fgDualTensorIso A' B').inv ≫ FGModuleCat.dualMap (f ⊗ₘ g) := by
  apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro φ ψ
  apply TensorProduct.ext'; intro a b
  have hL : (TensorProduct.dualDistribEquiv S A B)
      ((FGModuleCat.dualMap f).hom.hom φ ⊗ₜ[S] (FGModuleCat.dualMap g).hom.hom ψ) (a ⊗ₜ[S] b) =
      ψ (g.hom.hom b) * φ (f.hom.hom a) := by
    rw [FGModuleCat.dualMap_hom, FGModuleCat.dualMap_hom,
      TensorProduct.dualDistribEquiv_tmul_tmul]; rfl
  have hR : ((FGModuleCat.dualMap (f ⊗ₘ g)).hom.hom
      ((TensorProduct.dualDistribEquiv S A' B') (φ ⊗ₜ[S] ψ))) (a ⊗ₜ[S] b) =
      ψ (g.hom.hom b) * φ (f.hom.hom a) := by
    rw [FGModuleCat.dualMap_hom]
    change (TensorProduct.dualDistribEquiv S A' B') (φ ⊗ₜ[S] ψ)
      (f.hom.hom a ⊗ₜ[S] g.hom.hom b) = _
    simp [TensorProduct.dualDistribEquiv_tmul_tmul]
  exact hL.trans hR.symm

/-- Naturality of `fgDualTensorIso` with respect to `f ⊗ₘ g`. -/
@[reassoc] theorem fgDualTensorIso_naturality
    {A A' B B' : FGModuleCat.{u} S} [Module.Projective S A] [Module.Projective S A']
    [Module.Projective S B] [Module.Projective S B'] (f : A ⟶ A') (g : B ⟶ B') :
    FGModuleCat.dualMap (f ⊗ₘ g) ≫ (fgDualTensorIso A B).hom =
      (fgDualTensorIso A' B').hom ≫ (FGModuleCat.dualMap f ⊗ₘ FGModuleCat.dualMap g) := by
  rw [← Iso.eq_comp_inv, Category.assoc, fgDualTensorIso_inv_naturality, Iso.hom_inv_id_assoc]

/-- Naturality of `fgDualTensorIso` with respect to right whiskering `f ▷ B`. -/
@[reassoc] theorem fgDualTensorIso_whiskerRight {A A' B : FGModuleCat.{u} S}
    [Module.Projective S A] [Module.Projective S A'] [Module.Projective S B] (f : A ⟶ A') :
    FGModuleCat.dualMap (f ▷ B) ≫ (fgDualTensorIso A B).hom =
      (fgDualTensorIso A' B).hom ≫ (FGModuleCat.dualMap f ▷ FGModuleCat.dual S B) := by
  simpa [MonoidalCategory.tensorHom_id, FGModuleCat.dualMap_id] using
    fgDualTensorIso_naturality f (𝟙 B)

/-- Naturality of `fgDualTensorIso` with respect to left whiskering `A ◁ g`. -/
@[reassoc] theorem fgDualTensorIso_whiskerLeft {A B B' : FGModuleCat.{u} S}
    [Module.Projective S A] [Module.Projective S B] [Module.Projective S B'] (g : B ⟶ B') :
    FGModuleCat.dualMap (A ◁ g) ≫ (fgDualTensorIso A B).hom =
      (fgDualTensorIso A B').hom ≫ (FGModuleCat.dual S A ◁ FGModuleCat.dualMap g) := by
  simpa [MonoidalCategory.id_tensorHom, FGModuleCat.dualMap_id] using
    fgDualTensorIso_naturality (𝟙 A) g

end FGModuleCatDualInterop

/-! ### 3. Direct-sum preservation of `MatrixFactorization.dualEquivalence` -/

section DualDirectSum
variable {S : Type u} [CommRing S]

private theorem mfBiprodTotal {w : S} (X Y : MatrixFactorization S w) :
    biprodFst X Y ≫ biprodInl X Y + biprodSnd X Y ≫ biprodInr X Y =
      𝟙 (MatrixFactorization.biprod X Y) := by
  apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext
  · change (biprodFst X Y).hom.f₀ ≫ (biprodInl X Y).hom.f₀ +
      (biprodSnd X Y).hom.f₀ ≫ (biprodInr X Y).hom.f₀ = 𝟙 _
    simp only [MatrixFactorization.biprodFst_hom_f₀, MatrixFactorization.biprodInl_hom_f₀,
      MatrixFactorization.biprodSnd_hom_f₀,
        MatrixFactorization.biprodInr_hom_f₀]; exact biprod.total
  · change (biprodFst X Y).hom.f₁ ≫ (biprodInl X Y).hom.f₁ +
      (biprodSnd X Y).hom.f₁ ≫ (biprodInr X Y).hom.f₁ = 𝟙 _
    simp only [MatrixFactorization.biprodFst_hom_f₁, MatrixFactorization.biprodInl_hom_f₁,
      MatrixFactorization.biprodSnd_hom_f₁,
        MatrixFactorization.biprodInr_hom_f₁]; exact biprod.total

private theorem mfBiprodLiftCompDesc {w : S} {Z X Y W : MatrixFactorization S w}
    (f : Z ⟶ X) (g : Z ⟶ Y) (u : X ⟶ W) (v : Y ⟶ W) :
    biprodLift f g ≫ biprodDesc u v = f ≫ u + g ≫ v := by
  apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext
  · change (biprodLift f g).hom.f₀ ≫ (biprodDesc u v).hom.f₀ =
      f.hom.f₀ ≫ u.hom.f₀ + g.hom.f₀ ≫ v.hom.f₀
    rw [MatrixFactorization.biprodLift_hom_f₀, MatrixFactorization.biprodDesc_hom_f₀]
    exact biprod.lift_desc
  · change (biprodLift f g).hom.f₁ ≫ (biprodDesc u v).hom.f₁ =
      f.hom.f₁ ≫ u.hom.f₁ + g.hom.f₁ ≫ v.hom.f₁
    rw [MatrixFactorization.biprodLift_hom_f₁, MatrixFactorization.biprodDesc_hom_f₁]
    exact biprod.lift_desc

/-- Canonical direct-sum preservation isomorphism for `MatrixFactorization.dualEquivalence`. -/
noncomputable def dualEquivalenceDirectSumIso {w : S} (X Y : MatrixFactorization S w) :
    (dualEquivalence (S := S) (w := w)).functor.obj (op (MatrixFactorization.biprod X Y)) ≅
      MatrixFactorization.biprod ((dualEquivalence (S := S) (w := w)).functor.obj (op X))
        ((dualEquivalence (S := S) (w := w)).functor.obj (op Y)) where
  hom := biprodLift ((dualEquivalence (S := S) (w := w)).functor.map (biprodInl X Y).op)
    ((dualEquivalence (S := S) (w := w)).functor.map (biprodInr X Y).op)
  inv := biprodDesc ((dualEquivalence (S := S) (w := w)).functor.map (biprodFst X Y).op)
    ((dualEquivalence (S := S) (w := w)).functor.map (biprodSnd X Y).op)
  hom_inv_id := by
    rw [mfBiprodLiftCompDesc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      ← op_comp, ← op_comp, ← op_add, mfBiprodTotal, op_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply MatrixFactorization.biprod_hom_ext' <;> apply MatrixFactorization.biprod_hom_ext
    · rw [Category.assoc, Category.assoc, MatrixFactorization.biprodLift_fst, ← Category.assoc,
        MatrixFactorization.biprodInl_desc, ← Functor.map_comp, ← op_comp,
        MatrixFactorization.biprodInl_fst, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
        MatrixFactorization.biprodInl_fst]
    · rw [Category.assoc, Category.assoc, MatrixFactorization.biprodLift_snd, ← Category.assoc,
        MatrixFactorization.biprodInl_desc, ← Functor.map_comp, ← op_comp,
        MatrixFactorization.biprodInr_fst, op_zero, Functor.map_zero, Category.comp_id,
        MatrixFactorization.biprodInl_snd]
    · rw [Category.assoc, Category.assoc, MatrixFactorization.biprodLift_fst, ← Category.assoc,
        MatrixFactorization.biprodInr_desc, ← Functor.map_comp, ← op_comp,
        MatrixFactorization.biprodInl_snd, op_zero, Functor.map_zero, Category.comp_id,
        MatrixFactorization.biprodInr_fst]
    · rw [Category.assoc, Category.assoc, MatrixFactorization.biprodLift_snd, ← Category.assoc,
        MatrixFactorization.biprodInr_desc, ← Functor.map_comp, ← op_comp,
        MatrixFactorization.biprodInr_snd, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
        MatrixFactorization.biprodInr_snd]

/-- Direct-sum preservation of `dualEquivalence` on the first biproduct projection. -/
@[reassoc (attr := simp), simp]
theorem dualEquivalence_preserves_directSum_simp {w : S} (X Y : MatrixFactorization S w) :
    (dualEquivalenceDirectSumIso X Y).hom ≫ biprodFst _ _ =
      (dualEquivalence (S := S) (w := w)).functor.map (biprodInl X Y).op :=
  MatrixFactorization.biprodLift_fst _ _

/-- Direct-sum preservation of `dualEquivalence` on the second biproduct projection. -/
@[reassoc (attr := simp), simp]
theorem dualEquivalenceDirectSumIso_hom_snd {w : S} (X Y : MatrixFactorization S w) :
    (dualEquivalenceDirectSumIso X Y).hom ≫ biprodSnd _ _ =
      (dualEquivalence (S := S) (w := w)).functor.map (biprodInr X Y).op :=
  MatrixFactorization.biprodLift_snd _ _

/-- Left inclusion into `(dualEquivalenceDirectSumIso X Y).inv`. -/
@[reassoc (attr := simp), simp]
theorem dualEquivalenceDirectSumIso_inl_inv {w : S} (X Y : MatrixFactorization S w) :
    biprodInl _ _ ≫ (dualEquivalenceDirectSumIso X Y).inv =
      (dualEquivalence (S := S) (w := w)).functor.map (biprodFst X Y).op :=
  MatrixFactorization.biprodInl_desc _ _

/-- Right inclusion into `(dualEquivalenceDirectSumIso X Y).inv`. -/
@[reassoc (attr := simp), simp]
theorem dualEquivalenceDirectSumIso_inr_inv {w : S} (X Y : MatrixFactorization S w) :
    biprodInr _ _ ≫ (dualEquivalenceDirectSumIso X Y).inv =
      (dualEquivalence (S := S) (w := w)).functor.map (biprodSnd X Y).op :=
  MatrixFactorization.biprodInr_desc _ _

/-- Naturality of `dualEquivalenceDirectSumIso` for morphisms `f : X ⟶ X'` and `g : Y ⟶ Y'`. -/
theorem dualEquivalenceDirectSumIso_naturality {w : S}
    {X X' Y Y' : MatrixFactorization S w} (f : X ⟶ X') (g : Y ⟶ Y') :
    (dualEquivalence (S := S) (w := w)).functor.map
        (biprodLift (biprodFst X Y ≫ f) (biprodSnd X Y ≫ g)).op ≫
      (dualEquivalenceDirectSumIso X Y).hom =
    (dualEquivalenceDirectSumIso X' Y').hom ≫
      biprodLift (biprodFst _ _ ≫ (dualEquivalence (S := S) (w := w)).functor.map f.op)
        (biprodSnd _ _ ≫ (dualEquivalence (S := S) (w := w)).functor.map g.op) := by
  apply MatrixFactorization.biprod_hom_ext
  · rw [Category.assoc, dualEquivalence_preserves_directSum_simp, ← Functor.map_comp, ← op_comp,
      Category.assoc, MatrixFactorization.biprodLift_fst,
      dualEquivalence_preserves_directSum_simp_assoc, ← Functor.map_comp, ← op_comp]
    congr 2; apply MatrixFactorization.biprod_hom_ext
    · rw [Category.assoc, MatrixFactorization.biprodLift_fst, ← Category.assoc,
        MatrixFactorization.biprodInl_fst, Category.id_comp, Category.assoc,
        MatrixFactorization.biprodInl_fst, Category.comp_id]
    · rw [Category.assoc, MatrixFactorization.biprodLift_snd, ← Category.assoc,
        MatrixFactorization.biprodInl_snd, zero_comp, Category.assoc,
        MatrixFactorization.biprodInl_snd, comp_zero]
  · rw [Category.assoc, dualEquivalenceDirectSumIso_hom_snd, ← Functor.map_comp, ← op_comp,
      Category.assoc, MatrixFactorization.biprodLift_snd,
      dualEquivalenceDirectSumIso_hom_snd_assoc, ← Functor.map_comp, ← op_comp]
    congr 2; apply MatrixFactorization.biprod_hom_ext
    · rw [Category.assoc, MatrixFactorization.biprodLift_fst, ← Category.assoc,
        MatrixFactorization.biprodInr_fst, zero_comp, Category.assoc,
        MatrixFactorization.biprodInr_fst, comp_zero]
    · rw [Category.assoc, MatrixFactorization.biprodLift_snd, ← Category.assoc,
        MatrixFactorization.biprodInr_snd, Category.id_comp, Category.assoc,
        MatrixFactorization.biprodInr_snd, Category.comp_id]

/-- `MatrixFactorization.dualEquivalence` preserves the zero matrix factorization. -/
noncomputable def dualEquivalenceZeroIso (w : S) :
    (dualEquivalence (S := S) (w := w)).functor.obj (op (MatrixFactorization.zero (S := S) (w :=
      w)))
      ≅ MatrixFactorization.zero (S := S) (w := -w) :=
  IsZero.iso ((dualEquivalence (S := S) (w := w)).functor.map_isZero
      (MatrixFactorization.isZero_zero (S := S) (w := w)).op)
    (MatrixFactorization.isZero_zero (S := S) (w := -w))

end DualDirectSum

/-! ### 4. Monoidal dual–tensor isomorphism `(X ⊗ Y)∨ ≅ X∨ ⊗ Y∨` -/

section DualTensorBridge
variable {S : Type u} [CommRing S]

private noncomputable def negSelfIso (A : FGModuleCat.{u} S) : A ≅ A :=
  { hom := -𝟙 A, inv := -𝟙 A, hom_inv_id := by simp, inv_hom_id := by simp }

private noncomputable def dualTensorIso₀ {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    FGModuleCat.dual S (X.obj.X₀ ⊗ Y.obj.X₀ ⊞ X.obj.X₁ ⊗ Y.obj.X₁) ≅
      FGModuleCat.dual S X.obj.X₀ ⊗ FGModuleCat.dual S Y.obj.X₀ ⊞
        FGModuleCat.dual S X.obj.X₁ ⊗ FGModuleCat.dual S Y.obj.X₁ :=
  fgDualBiprodIso (X.obj.X₀ ⊗ Y.obj.X₀) (X.obj.X₁ ⊗ Y.obj.X₁) ≪≫
    biprod.mapIso (fgDualTensorIso X.obj.X₀ Y.obj.X₀)
      (fgDualTensorIso X.obj.X₁ Y.obj.X₁ ≪≫ negSelfIso _)

private noncomputable def dualTensorIso₁ {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    FGModuleCat.dual S (X.obj.X₁ ⊗ Y.obj.X₀ ⊞ X.obj.X₀ ⊗ Y.obj.X₁) ≅
      FGModuleCat.dual S X.obj.X₁ ⊗ FGModuleCat.dual S Y.obj.X₀ ⊞
        FGModuleCat.dual S X.obj.X₀ ⊗ FGModuleCat.dual S Y.obj.X₁ :=
  fgDualBiprodIso (X.obj.X₁ ⊗ Y.obj.X₀) (X.obj.X₀ ⊗ Y.obj.X₁) ≪≫
    biprod.mapIso (fgDualTensorIso X.obj.X₁ Y.obj.X₀) (fgDualTensorIso X.obj.X₀ Y.obj.X₁)

@[reassoc] private theorem dualTensorIso₀_hom_fst {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : (dualTensorIso₀ X Y).hom ≫ biprod.fst =
      FGModuleCat.dualMap biprod.inl ≫ (fgDualTensorIso X.obj.X₀ Y.obj.X₀).hom := by
  simp [dualTensorIso₀]

@[reassoc] private theorem dualTensorIso₀_hom_snd {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : (dualTensorIso₀ X Y).hom ≫ biprod.snd =
      -(FGModuleCat.dualMap biprod.inr ≫ (fgDualTensorIso X.obj.X₁ Y.obj.X₁).hom) := by
  simp [dualTensorIso₀, negSelfIso]

@[reassoc] private theorem dualTensorIso₁_hom_fst {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : (dualTensorIso₁ X Y).hom ≫ biprod.fst =
      FGModuleCat.dualMap biprod.inl ≫ (fgDualTensorIso X.obj.X₁ Y.obj.X₀).hom := by
  simp [dualTensorIso₁]

@[reassoc] private theorem dualTensorIso₁_hom_snd {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : (dualTensorIso₁ X Y).hom ≫ biprod.snd =
      FGModuleCat.dualMap biprod.inr ≫ (fgDualTensorIso X.obj.X₀ Y.obj.X₁).hom := by
  simp [dualTensorIso₁]

@[reassoc] private theorem dualTensorIso₀_inl_inv {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : biprod.inl ≫ (dualTensorIso₀ X Y).inv =
      (fgDualTensorIso X.obj.X₀ Y.obj.X₀).inv ≫ FGModuleCat.dualMap biprod.fst := by
  simp [dualTensorIso₀]

@[reassoc] private theorem dualTensorIso₀_inr_inv {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : biprod.inr ≫ (dualTensorIso₀ X Y).inv =
      -((fgDualTensorIso X.obj.X₁ Y.obj.X₁).inv ≫ FGModuleCat.dualMap biprod.snd) := by
  simp [dualTensorIso₀, negSelfIso]

@[reassoc] private theorem dualTensorIso₁_inl_inv {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : biprod.inl ≫ (dualTensorIso₁ X Y).inv =
      (fgDualTensorIso X.obj.X₁ Y.obj.X₀).inv ≫ FGModuleCat.dualMap biprod.fst := by
  simp [dualTensorIso₁]

@[reassoc] private theorem dualTensorIso₁_inr_inv {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) : biprod.inr ≫ (dualTensorIso₁ X Y).inv =
      (fgDualTensorIso X.obj.X₀ Y.obj.X₁).inv ≫ FGModuleCat.dualMap biprod.snd := by
  simp [dualTensorIso₁]

@[reassoc] private theorem dualMap_triple_comp {A B C D : FGModuleCat.{u} S}
    [Module.Projective S A] [Module.Projective S B]
    [Module.Projective S C] [Module.Projective S D] (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    FGModuleCat.dualMap h ≫ FGModuleCat.dualMap g ≫ FGModuleCat.dualMap f =
      FGModuleCat.dualMap (f ≫ g ≫ h) := by
  rw [← FGModuleCat.dualMap_comp, ← FGModuleCat.dualMap_comp, Category.assoc]

private theorem dualTensor_comm₀ {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) :
    (dualTensorIso₀ X Y).hom ≫ CurvedDuplex.tensorD₀ X.obj.dual Y.obj.dual =
      FGModuleCat.dualMap (CurvedDuplex.tensorD₁ X.obj Y.obj) ≫ (dualTensorIso₁ X Y).hom := by
  rw [← Iso.eq_inv_comp]; apply biprod.hom_ext' <;> apply biprod.hom_ext
  · rw [← Category.assoc, CurvedDuplex.biprod_inl_comp_tensorD₀, dualTensorIso₀_inl_inv]
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_fst, biprod.inr_fst,
      Category.comp_id, comp_zero, add_zero, dualTensorIso₁_hom_fst, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inl, CurvedDuplex.biprod_inl_comp_tensorD₁]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, biprod.inl_fst,
      biprod.inr_fst, Category.comp_id, comp_zero, neg_zero, add_zero,
      fgDualTensorIso_whiskerRight, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, CurvedDuplex.biprod_inl_comp_tensorD₀, dualTensorIso₀_inl_inv]
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_snd, biprod.inr_snd,
      Category.comp_id, comp_zero, zero_add, dualTensorIso₁_hom_snd, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inr, CurvedDuplex.biprod_inr_comp_tensorD₁]
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_fst, biprod.inr_fst,
      Category.comp_id, comp_zero, add_zero, fgDualTensorIso_whiskerLeft, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, CurvedDuplex.biprod_inr_comp_tensorD₀, dualTensorIso₀_inr_inv]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, biprod.inl_fst,
      biprod.inr_fst, Category.comp_id, comp_zero, add_zero, whiskerLeft_neg, neg_neg,
      dualTensorIso₁_hom_fst, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inl, CurvedDuplex.biprod_inl_comp_tensorD₁]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, biprod.inl_snd,
      biprod.inr_snd, Category.comp_id, comp_zero, zero_add, FGModuleCat.dualMap_neg,
      fgDualTensorIso_whiskerLeft, Preadditive.comp_neg, Iso.inv_hom_id_assoc, neg_neg]
  · rw [← Category.assoc, CurvedDuplex.biprod_inr_comp_tensorD₀, dualTensorIso₀_inr_inv]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, biprod.inl_snd,
      biprod.inr_snd, Category.comp_id, comp_zero, neg_zero, zero_add, neg_whiskerRight,
      dualTensorIso₁_hom_snd, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inr, CurvedDuplex.biprod_inr_comp_tensorD₁]
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_snd, biprod.inr_snd,
      Category.comp_id, comp_zero, zero_add, fgDualTensorIso_whiskerRight, Iso.inv_hom_id_assoc]

private theorem dualTensor_comm₁ {v w : S} (X : MatrixFactorization S v)
    (Y : MatrixFactorization S w) :
    (dualTensorIso₁ X Y).hom ≫ CurvedDuplex.tensorD₁ X.obj.dual Y.obj.dual =
      (-FGModuleCat.dualMap (CurvedDuplex.tensorD₀ X.obj Y.obj)) ≫ (dualTensorIso₀ X Y).hom := by
  rw [← Iso.eq_inv_comp]; apply biprod.hom_ext' <;> apply biprod.hom_ext
  · rw [← Category.assoc, CurvedDuplex.biprod_inl_comp_tensorD₁, dualTensorIso₁_inl_inv]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
      biprod.inl_fst, biprod.inr_fst, Category.comp_id, comp_zero, neg_zero, add_zero,
      neg_whiskerRight, dualTensorIso₀_hom_fst, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inl, CurvedDuplex.biprod_inl_comp_tensorD₀]
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_fst, biprod.inr_fst,
      Category.comp_id, comp_zero, add_zero, fgDualTensorIso_whiskerRight, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, CurvedDuplex.biprod_inl_comp_tensorD₁, dualTensorIso₁_inl_inv]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
      biprod.inl_snd, biprod.inr_snd, Category.comp_id, comp_zero, zero_add,
      dualTensorIso₀_hom_snd, neg_neg, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inr, CurvedDuplex.biprod_inr_comp_tensorD₀]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, biprod.inl_fst,
      biprod.inr_fst, Category.comp_id, comp_zero, add_zero, FGModuleCat.dualMap_neg,
      fgDualTensorIso_whiskerLeft, Preadditive.comp_neg, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, CurvedDuplex.biprod_inr_comp_tensorD₁, dualTensorIso₁_inr_inv]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
      biprod.inl_fst, biprod.inr_fst, Category.comp_id, comp_zero, add_zero, whiskerLeft_neg,
      dualTensorIso₀_hom_fst, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inl, CurvedDuplex.biprod_inl_comp_tensorD₀]
    simp only [Preadditive.add_comp, Category.assoc, biprod.inl_snd, biprod.inr_snd,
      Category.comp_id, comp_zero, zero_add, fgDualTensorIso_whiskerLeft, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, CurvedDuplex.biprod_inr_comp_tensorD₁, dualTensorIso₁_inr_inv]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
      biprod.inl_snd, biprod.inr_snd, Category.comp_id, comp_zero, zero_add,
      dualTensorIso₀_hom_snd, neg_neg, dualMap_triple_comp_assoc]
    rw [← Category.assoc biprod.inr, CurvedDuplex.biprod_inr_comp_tensorD₀]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, biprod.inl_snd,
      biprod.inr_snd, Category.comp_id, comp_zero, neg_zero, zero_add,
      fgDualTensorIso_whiskerRight, Iso.inv_hom_id_assoc]

/-- Canonical monoidal dual–tensor isomorphism `(X ⊗ Y)∨ ≅ X∨ ⊗ Y∨`. -/
@[nolint defsWithUnderscore]
noncomputable def dual_tensorObj_potentialNegAdd_iso {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    dual (tensorObj X Y) ≅ castPotentialObj (neg_add v w).symm (tensorObj (dual X) (dual Y)) :=
  ObjectProperty.isoMk _ (CurvedDuplex.isoMk (dualTensorIso₀ X Y) (dualTensorIso₁ X Y)
    (dualTensor_comm₀ X Y) (dualTensor_comm₁ X Y))

/-- Even-degree component of `dual_tensorObj_potentialNegAdd_iso.hom` on `X₀∨ ⊗ Y₀∨`. -/
theorem dual_tensorObj_potentialNegAdd_iso_hom_f₀_fst {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (dual_tensorObj_potentialNegAdd_iso X Y).hom.hom.f₀ ≫ biprod.fst =
      FGModuleCat.dualMap biprod.inl ≫ (fgDualTensorIso X.obj.X₀ Y.obj.X₀).hom :=
  dualTensorIso₀_hom_fst X Y

/-- Even-degree component of `dual_tensorObj_potentialNegAdd_iso.hom` on `X₁∨ ⊗ Y₁∨` (sign `-1`). -/
theorem dual_tensorObj_potentialNegAdd_iso_hom_f₀_snd {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (dual_tensorObj_potentialNegAdd_iso X Y).hom.hom.f₀ ≫ biprod.snd =
      -(FGModuleCat.dualMap biprod.inr ≫ (fgDualTensorIso X.obj.X₁ Y.obj.X₁).hom) :=
  dualTensorIso₀_hom_snd X Y

/-- Odd-degree component of `dual_tensorObj_potentialNegAdd_iso.hom` on `X₁∨ ⊗ Y₀∨`. -/
theorem dual_tensorObj_potentialNegAdd_iso_hom_f₁_fst {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (dual_tensorObj_potentialNegAdd_iso X Y).hom.hom.f₁ ≫ biprod.fst =
      FGModuleCat.dualMap biprod.inl ≫ (fgDualTensorIso X.obj.X₁ Y.obj.X₀).hom :=
  dualTensorIso₁_hom_fst X Y

/-- Odd-degree component of `dual_tensorObj_potentialNegAdd_iso.hom` on `X₀∨ ⊗ Y₁∨`. -/
theorem dual_tensorObj_potentialNegAdd_iso_hom_f₁_snd {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (dual_tensorObj_potentialNegAdd_iso X Y).hom.hom.f₁ ≫ biprod.snd =
      FGModuleCat.dualMap biprod.inr ≫ (fgDualTensorIso X.obj.X₀ Y.obj.X₁).hom :=
  dualTensorIso₁_hom_snd X Y

/-- Naturality of `dual_tensorObj_potentialNegAdd_iso` with respect to `tensorHom f g`. -/
theorem dual_tensorObj_potentialNegAdd_iso_naturality {v w : S}
    {X X' : MatrixFactorization S v} {Y Y' : MatrixFactorization S w}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    dualMap (tensorHom f g) ≫ (dual_tensorObj_potentialNegAdd_iso X Y).hom =
      (dual_tensorObj_potentialNegAdd_iso X' Y').hom ≫
        castPotentialMap (neg_add v w).symm (tensorHom (dualMap f) (dualMap g)) := by
  apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext
  · change (dualMap (tensorHom f g)).hom.f₀ ≫ (dual_tensorObj_potentialNegAdd_iso X Y).hom.hom.f₀ =
      (dual_tensorObj_potentialNegAdd_iso X' Y').hom.hom.f₀ ≫
        (castPotentialMap (neg_add v w).symm (tensorHom (dualMap f) (dualMap g))).hom.f₀
    rw [castPotentialMap_f₀, MatrixFactorization.tensorHom_hom, CurvedDuplex.tensorHom_f₀,
      MatrixFactorization.dualMap_f₀, MatrixFactorization.tensorHom_hom, CurvedDuplex.tensorHom_f₀,
      MatrixFactorization.dualMap_f₀, MatrixFactorization.dualMap_f₀,
      MatrixFactorization.dualMap_f₁, MatrixFactorization.dualMap_f₁]
    change FGModuleCat.dualMap (biprod.map (f.hom.f₀ ⊗ₘ g.hom.f₀) (f.hom.f₁ ⊗ₘ g.hom.f₁)) ≫
        (dualTensorIso₀ X Y).hom = (dualTensorIso₀ X' Y').hom ≫
      biprod.map (FGModuleCat.dualMap f.hom.f₀ ⊗ₘ FGModuleCat.dualMap g.hom.f₀)
        (FGModuleCat.dualMap f.hom.f₁ ⊗ₘ FGModuleCat.dualMap g.hom.f₁)
    apply biprod.hom_ext
    · rw [Category.assoc, dualTensorIso₀_hom_fst, Category.assoc, biprod.map_fst, ← Category.assoc,
        ← FGModuleCat.dualMap_comp, biprod.inl_map, FGModuleCat.dualMap_comp, Category.assoc,
        fgDualTensorIso_naturality, dualTensorIso₀_hom_fst_assoc]
    · rw [Category.assoc, dualTensorIso₀_hom_snd, Category.assoc, biprod.map_snd,
        Preadditive.comp_neg, ← Category.assoc, ← FGModuleCat.dualMap_comp, biprod.inr_map,
        FGModuleCat.dualMap_comp, Category.assoc, fgDualTensorIso_naturality,
        dualTensorIso₀_hom_snd_assoc, Preadditive.neg_comp, Category.assoc]
  · change (dualMap (tensorHom f g)).hom.f₁ ≫ (dual_tensorObj_potentialNegAdd_iso X Y).hom.hom.f₁ =
      (dual_tensorObj_potentialNegAdd_iso X' Y').hom.hom.f₁ ≫
        (castPotentialMap (neg_add v w).symm (tensorHom (dualMap f) (dualMap g))).hom.f₁
    rw [castPotentialMap_f₁, MatrixFactorization.tensorHom_hom, CurvedDuplex.tensorHom_f₁,
      MatrixFactorization.dualMap_f₁, MatrixFactorization.tensorHom_hom, CurvedDuplex.tensorHom_f₁,
      MatrixFactorization.dualMap_f₀, MatrixFactorization.dualMap_f₀,
      MatrixFactorization.dualMap_f₁, MatrixFactorization.dualMap_f₁]
    change FGModuleCat.dualMap (biprod.map (f.hom.f₁ ⊗ₘ g.hom.f₀) (f.hom.f₀ ⊗ₘ g.hom.f₁)) ≫
        (dualTensorIso₁ X Y).hom = (dualTensorIso₁ X' Y').hom ≫
      biprod.map (FGModuleCat.dualMap f.hom.f₁ ⊗ₘ FGModuleCat.dualMap g.hom.f₀)
        (FGModuleCat.dualMap f.hom.f₀ ⊗ₘ FGModuleCat.dualMap g.hom.f₁)
    apply biprod.hom_ext
    · rw [Category.assoc, dualTensorIso₁_hom_fst, Category.assoc, biprod.map_fst, ← Category.assoc,
        ← FGModuleCat.dualMap_comp, biprod.inl_map, FGModuleCat.dualMap_comp, Category.assoc,
        fgDualTensorIso_naturality, dualTensorIso₁_hom_fst_assoc]
    · rw [Category.assoc, dualTensorIso₁_hom_snd, Category.assoc, biprod.map_snd, ← Category.assoc,
        ← FGModuleCat.dualMap_comp, biprod.inr_map, FGModuleCat.dualMap_comp, Category.assoc,
        fgDualTensorIso_naturality, dualTensorIso₁_hom_snd_assoc]

private theorem homotopyDual_map_op_eqToHom_cancel {w : S}
    {A B : MatrixFactorization.HomotopyCategory (S := S) (w := w)}
    {X Y : MatrixFactorization S w} (u : A ⟶ B) (f : X ⟶ Y)
    (hA : A = (nullHomotopic (S := S) (w := w)).quotientFunctor.obj X)
    (hB : B = (nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y)
    (huf : u ≫ eqToHom hB = eqToHom hA ≫ (nullHomotopic (S := S) (w := w)).quotientFunctor.map f) :
    (homotopyDualFunctor (S := S) (w := w)).map u.op ≫
        eqToHom (by rw [hA, MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj]) =
      eqToHom (by rw [hB, MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj]) ≫
        (nullHomotopic (S := S) (w := -w)).quotientFunctor.map (dualMap f) := by
  subst hA hB; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at huf; subst huf
  exact MatrixFactorization.homotopyDualFunctor_map_quotientFunctor_map f

private theorem homotopyTensor_map_eqToHom_cancel {v w : S}
    {DX : MatrixFactorization.HomotopyCategory (S := S) (w := v)}
    {DY DY' : MatrixFactorization.HomotopyCategory (S := S) (w := w)}
    {X : MatrixFactorization S v} {Y Y' : MatrixFactorization S w} (u : DY ⟶ DY') (g : Y ⟶ Y')
    (hX : DX = (nullHomotopic (S := S) (w := v)).quotientFunctor.obj X)
    (hY : DY = (nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y)
    (hY' : DY' = (nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y')
    (hug : u ≫ eqToHom hY' = eqToHom hY ≫ (nullHomotopic (S := S) (w := w)).quotientFunctor.map g) :
    ((homotopyTensor S v w).obj DX).map u ≫
        eqToHom (by rw [hX, hY', MatrixFactorization.homotopyTensor_obj_obj]) =
      eqToHom (by rw [hX, hY, MatrixFactorization.homotopyTensor_obj_obj]) ≫
        (nullHomotopic (S := S) (w := v + w)).quotientFunctor.map (tensorHom (𝟙 X) g) := by
  subst hX hY hY'; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hug ⊢
  rw [hug, MatrixFactorization.homotopyTensor_obj_map]
  change (nullHomotopic (S := S) (w := v + w)).quotientFunctor.map (tensorHom (𝟙 X) g) ≫ 𝟙 _ =
    𝟙 _ ≫ (nullHomotopic (S := S) (w := v + w)).quotientFunctor.map (tensorHom (𝟙 X) g)
  rw [Category.comp_id, Category.id_comp]

private theorem sq_of_eqToHom_conj {C : Type*} [Category C] {A A' B B' C₀ C₀' D D' : C}
    (hA : A = A') (hB : B = B') (hC : C₀ = C₀') (hD : D = D')
    {f : A ⟶ B} {f' : A' ⟶ B'} {g : C₀ ⟶ D} {g' : C₀' ⟶ D'} {u : A' ⟶ C₀'} {v : B' ⟶ D'}
    (hf : f ≫ eqToHom hB = eqToHom hA ≫ f') (hg : g ≫ eqToHom hD = eqToHom hC ≫ g')
    (hsq : f' ≫ v = u ≫ g') :
    f ≫ (eqToHom hB ≫ v ≫ eqToHom hD.symm) = (eqToHom hA ≫ u ≫ eqToHom hC.symm) ≫ g := by
  subst hA hB hC hD; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg ⊢
  rw [hf, hg, hsq]

/-- Descent of the monoidal dual–tensor isomorphism to the homotopy category. -/
noncomputable def homotopyDualTensorNegAddIso {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (homotopyDualFunctor (S := S) (w := v + w)).obj
        (op (((homotopyTensor S v w).obj
          ((nullHomotopic (S := S) (w := v)).quotientFunctor.obj X)).obj
          ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y))) ≅
      (homotopyCastPotentialFunctor (neg_add v w).symm).obj
        (((homotopyTensor S (-v) (-w)).obj
          ((homotopyDualFunctor (S := S) (w := v)).obj
            (op ((nullHomotopic (S := S) (w := v)).quotientFunctor.obj X)))).obj
          ((homotopyDualFunctor (S := S) (w := w)).obj
            (op ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y)))) :=
  eqToIso (by rw [MatrixFactorization.homotopyTensor_obj_obj,
      MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj]) ≪≫
    (nullHomotopic (S := S) (w := -(v + w))).quotientFunctor.mapIso
      (dual_tensorObj_potentialNegAdd_iso X Y) ≪≫
    eqToIso (by rw [MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
      MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
      MatrixFactorization.homotopyTensor_obj_obj,
      homotopyCastPotentialFunctor_obj_quotientFunctor_obj])

/-- Naturality of `homotopyDualTensorNegAddIso` in the second variable. -/
theorem homotopyDualTensorNegAddIso_naturality_right {v w : S}
    (X : MatrixFactorization S v) {Y Y' : MatrixFactorization S w} (g : Y ⟶ Y') :
    (homotopyDualFunctor (S := S) (w := v + w)).map
        ((((homotopyTensor S v w).obj
          ((nullHomotopic (S := S) (w := v)).quotientFunctor.obj X)).map
          ((nullHomotopic (S := S) (w := w)).quotientFunctor.map g)).op) ≫
      (homotopyDualTensorNegAddIso X Y).hom =
    (homotopyDualTensorNegAddIso X Y').hom ≫
      (homotopyCastPotentialFunctor (neg_add v w).symm).map
        (((homotopyTensor S (-v) (-w)).obj
          ((homotopyDualFunctor (S := S) (w := v)).obj
            (op ((nullHomotopic (S := S) (w := v)).quotientFunctor.obj X)))).map
          ((homotopyDualFunctor (S := S) (w := w)).map
            ((nullHomotopic (S := S) (w := w)).quotientFunctor.map g).op)) := by
  let Qv := (nullHomotopic (S := S) (w := v)).quotientFunctor
  let Qw := (nullHomotopic (S := S) (w := w)).quotientFunctor
  let Qneg := (nullHomotopic (S := S) (w := -(v + w))).quotientFunctor
  let Dvw := homotopyDualFunctor (S := S) (w := v + w)
  let C := homotopyCastPotentialFunctor (S := S) (neg_add v w).symm
  have hL : Dvw.map ((((homotopyTensor S v w).obj (Qv.obj X)).map (Qw.map g)).op) ≫
      eqToHom (by rw [MatrixFactorization.homotopyTensor_obj_obj,
        MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj]) =
      eqToHom (by rw [MatrixFactorization.homotopyTensor_obj_obj,
        MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj]) ≫
        Qneg.map (dualMap (tensorHom (𝟙 X) g)) := by
    rw [MatrixFactorization.homotopyTensor_obj_map]
    exact MatrixFactorization.homotopyDualFunctor_map_quotientFunctor_map _
  have hnat := congrArg Qneg.map (dual_tensorObj_potentialNegAdd_iso_naturality (𝟙 X) g)
  simp only [Functor.map_comp, MatrixFactorization.dualMap_id] at hnat
  have hR_cast := congrArg C.map (homotopyTensor_map_eqToHom_cancel
    ((homotopyDualFunctor (S := S) (w := w)).map (Qw.map g).op) (dualMap g)
    (MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj X)
    (MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj Y')
    (MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj Y)
    (MatrixFactorization.homotopyDualFunctor_map_quotientFunctor_map g))
  simp only [Functor.map_comp, eqToHom_map] at hR_cast
  have hR : C.map (((homotopyTensor S (-v) (-w)).obj
        ((homotopyDualFunctor (S := S) (w := v)).obj (op (Qv.obj X)))).map
        ((homotopyDualFunctor (S := S) (w := w)).map (Qw.map g).op)) ≫
      eqToHom (by rw [MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
        MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
        MatrixFactorization.homotopyTensor_obj_obj,
        homotopyCastPotentialFunctor_obj_quotientFunctor_obj]) =
      eqToHom (by rw [MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
        MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
        MatrixFactorization.homotopyTensor_obj_obj,
        homotopyCastPotentialFunctor_obj_quotientFunctor_obj]) ≫
        Qneg.map (castPotentialMap (neg_add v w).symm (tensorHom (𝟙 (dual X)) (dualMap g))) := by
    rw [← eqToHom_trans (by rw [MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
          MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
          MatrixFactorization.homotopyTensor_obj_obj])
        (homotopyCastPotentialFunctor_obj_quotientFunctor_obj _ _),
      ← Category.assoc, hR_cast, Category.assoc,
      homotopyCastPotentialFunctor_map_quotientFunctor_map, eqToHom_trans_assoc]
  simpa only [homotopyDualTensorNegAddIso, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, Category.assoc] using sq_of_eqToHom_conj _ _ _ _ hL hR hnat

end DualTensorBridge

/-! ### 5. Homotopy duality involution compatibility -/

section HomotopyDoubleDual
variable {S : Type u} [CommRing S]

/-- Canonical isomorphism `X∨∨ ≅ castPotentialObj (neg_neg w).symm X`. -/
noncomputable def dualDualCastIso {w : S} (X : MatrixFactorization S w) :
    dual (dual X) ≅ castPotentialObj (neg_neg w).symm X :=
  let e₀ : FGModuleCat.dual S (FGModuleCat.dual S X.obj.X₀) ≅ X.obj.X₀ :=
    { hom := -(FGModuleCat.dualEvalIso X.obj.X₀).hom
      inv := -(FGModuleCat.dualEvalIso X.obj.X₀).inv
      hom_inv_id := by simp, inv_hom_id := by simp }
  ObjectProperty.isoMk _ (CurvedDuplex.isoMk e₀ (FGModuleCat.dualEvalIso X.obj.X₁)
    (by
      change (-(FGModuleCat.dualEvalIso X.obj.X₀).hom) ≫ X.obj.d₀ =
        FGModuleCat.dualMap (-FGModuleCat.dualMap X.obj.d₀) ≫ (FGModuleCat.dualEvalIso X.obj.X₁).hom
      rw [FGModuleCat.dualMap_neg, Preadditive.neg_comp, Preadditive.neg_comp,
        FGModuleCat.dualEvalIso_hom_naturality])
    (by
      change (FGModuleCat.dualEvalIso X.obj.X₁).hom ≫ X.obj.d₁ =
        (-FGModuleCat.dualMap (FGModuleCat.dualMap X.obj.d₁)) ≫
          (-(FGModuleCat.dualEvalIso X.obj.X₀).hom)
      rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
        FGModuleCat.dualEvalIso_hom_naturality]))

/-- Even-degree component of `dualDualCastIso`. -/
@[simp] theorem dualDualCastIso_hom_f₀ {w : S} (X : MatrixFactorization S w) :
    (dualDualCastIso X).hom.hom.f₀ = -(FGModuleCat.dualEvalIso X.obj.X₀).hom := (rfl)

/-- Odd-degree component of `dualDualCastIso`. -/
@[simp] theorem dualDualCastIso_hom_f₁ {w : S} (X : MatrixFactorization S w) :
    (dualDualCastIso X).hom.hom.f₁ = (FGModuleCat.dualEvalIso X.obj.X₁).hom := (rfl)

/-- Component-wise agreement of `dualDualCastIso` with `MatrixFactorization.doubleDualIso`. -/
theorem dualDualCastIso_hom_eq_doubleDualIso_components {w : S} (X : MatrixFactorization S w) :
    (dualDualCastIso X).hom.hom.f₀ = (MatrixFactorization.doubleDualIso X).hom.hom.f₀ ∧
      (dualDualCastIso X).hom.hom.f₁ = (MatrixFactorization.doubleDualIso X).hom.hom.f₁ :=
  ⟨by rw [dualDualCastIso_hom_f₀, MatrixFactorization.doubleDualIso_f₀],
   by rw [dualDualCastIso_hom_f₁, MatrixFactorization.doubleDualIso_f₁]⟩

/-- Naturality of `dualDualCastIso` on morphisms. -/
theorem dualDualCastIso_naturality {w : S} {X Y : MatrixFactorization S w} (f : X ⟶ Y) :
    dualMap (dualMap f) ≫ (dualDualCastIso Y).hom =
      (dualDualCastIso X).hom ≫ castPotentialMap (neg_neg w).symm f := by
  apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext
  · change (dualMap (dualMap f)).hom.f₀ ≫ (dualDualCastIso Y).hom.hom.f₀ =
      (dualDualCastIso X).hom.hom.f₀ ≫ (castPotentialMap (neg_neg w).symm f).hom.f₀
    rw [MatrixFactorization.dualMap_f₀, MatrixFactorization.dualMap_f₀,
      dualDualCastIso_hom_f₀, dualDualCastIso_hom_f₀, castPotentialMap_f₀]
    change FGModuleCat.dualMap (FGModuleCat.dualMap f.hom.f₀) ≫
        (-(FGModuleCat.dualEvalIso Y.obj.X₀).hom) =
      (-(FGModuleCat.dualEvalIso X.obj.X₀).hom) ≫ f.hom.f₀
    rw [Preadditive.comp_neg, Preadditive.neg_comp, FGModuleCat.dualEvalIso_hom_naturality]
  · change (dualMap (dualMap f)).hom.f₁ ≫ (dualDualCastIso Y).hom.hom.f₁ =
      (dualDualCastIso X).hom.hom.f₁ ≫ (castPotentialMap (neg_neg w).symm f).hom.f₁
    rw [MatrixFactorization.dualMap_f₁, MatrixFactorization.dualMap_f₁,
      dualDualCastIso_hom_f₁, dualDualCastIso_hom_f₁, castPotentialMap_f₁]
    exact FGModuleCat.dualEvalIso_hom_naturality f.hom.f₁

/-- Homotopy double-dual isomorphism identifying double duality with `w = - -w` transport. -/
noncomputable def homotopyDoubleDualIso {w : S} (X : MatrixFactorization S w) :
    (homotopyDualFunctor (S := S) (w := -w)).obj
        (op ((homotopyDualFunctor (S := S) (w := w)).obj
          (op ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X)))) ≅
      (homotopyCastPotentialFunctor (neg_neg w).symm).obj
        ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X) :=
  eqToIso (by rw [MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
      MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj]) ≪≫
    (nullHomotopic (S := S) (w := - -w)).quotientFunctor.mapIso (dualDualCastIso X) ≪≫
    eqToIso (homotopyCastPotentialFunctor_obj_quotientFunctor_obj (neg_neg w).symm X).symm

/-- Compatibility of `homotopyDoubleDualIso` with `dualDualCastIso` under the quotient functor. -/
theorem homotopyDoubleDualIso_compat_doubleDualIso {w : S} (X : MatrixFactorization S w) :
    eqToHom (by rw [MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj,
        MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj] :
        (homotopyDualFunctor (S := S) (w := -w)).obj
          (op ((homotopyDualFunctor (S := S) (w := w)).obj
            (op ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X)))) = _).symm ≫
      (homotopyDoubleDualIso X).hom ≫
      eqToHom (homotopyCastPotentialFunctor_obj_quotientFunctor_obj (neg_neg w).symm X) =
    (nullHomotopic (S := S) (w := - -w)).quotientFunctor.map (dualDualCastIso X).hom := by
  simp [homotopyDoubleDualIso]

/-- Involution naturality square for `homotopyDualFunctor` applied twice on morphisms. -/
theorem homotopyDualFunctor_involution_compat {w : S} {X Y : MatrixFactorization S w} (f : X ⟶ Y) :
    (homotopyDualFunctor (S := S) (w := -w)).map
        ((homotopyDualFunctor (S := S) (w := w)).map
          ((nullHomotopic (S := S) (w := w)).quotientFunctor.map f).op).op ≫
      (homotopyDoubleDualIso Y).hom =
    (homotopyDoubleDualIso X).hom ≫
      (homotopyCastPotentialFunctor (neg_neg w).symm).map
        ((nullHomotopic (S := S) (w := w)).quotientFunctor.map f) := by
  have hmid := homotopyDual_map_op_eqToHom_cancel
    ((homotopyDualFunctor (S := S) (w := w)).map
      ((nullHomotopic (S := S) (w := w)).quotientFunctor.map f).op) (dualMap f)
    (MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj Y)
    (MatrixFactorization.homotopyDualFunctor_obj_quotientFunctor_obj X)
    (MatrixFactorization.homotopyDualFunctor_map_quotientFunctor_map f)
  have hnat := congrArg (nullHomotopic (S := S) (w := - -w)).quotientFunctor.map
    (dualDualCastIso_naturality f)
  simp only [Functor.map_comp] at hnat
  simpa only [homotopyDoubleDualIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Category.assoc] using sq_of_eqToHom_conj _ _ _ _ hmid
    (homotopyCastPotentialFunctor_map_quotientFunctor_map (neg_neg w).symm f) hnat

end HomotopyDoubleDual

/-! ### 6. Tensor unit and zero-potential unitors -/

section TensorUnit

/-- The unit matrix factorization of potential `0`, with even module `S` and odd module `0`. -/
@[expose] noncomputable def unitMatFact (S : Type u) [CommRing S] : MatrixFactorization S 0 :=
  MatrixFactorization.ofCurvedDuplex
    { X₀ := FGModuleCat.of S S, X₁ := FGModuleCat.of S PUnit.{u + 1}, d₀ := 0, d₁ := 0
      d₀_comp_d₁ := by simp, d₁_comp_d₀ := by simp } inferInstance
    (MatrixFactorization.zero_X₀ (S := S) (w := 0) ▸
      (inferInstance : Module.Projective S (MatrixFactorization.zero (S := S) (w := 0)).obj.X₀))

variable {S : Type u} [CommRing S]

private theorem isZero_punit_fg : IsZero (FGModuleCat.of S PUnit.{u + 1}) := by
  rw [IsZero.iff_id_eq_zero]; apply FGModuleCat.hom_ext; ext x

private theorem isZero_tensor_zero_right_fg {A B : FGModuleCat.{u} S} (hB : IsZero B) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero] at hB ⊢
  rw [← MonoidalCategory.id_tensorHom_id, hB, MonoidalCategory.id_tensorHom,
    MonoidalPreadditive.whiskerLeft_zero]

private theorem isZero_tensor_zero_left_fg {A B : FGModuleCat.{u} S} (hA : IsZero A) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero] at hA ⊢
  rw [← MonoidalCategory.id_tensorHom_id, hA, MonoidalCategory.tensorHom_id,
    MonoidalPreadditive.zero_whiskerRight]

/-- Even module of `unitMatFact S`. -/
@[simp] theorem unitMatFact_X₀ : (unitMatFact S).obj.X₀ = FGModuleCat.of S S := (rfl)

/-- Odd module of `unitMatFact S`. -/
@[simp] theorem unitMatFact_X₁ : (unitMatFact S).obj.X₁ = FGModuleCat.of S PUnit.{u + 1} := (rfl)

/-- Even differential of `unitMatFact S`. -/
@[simp] theorem unitMatFact_d₀ : (unitMatFact S).obj.d₀ = 0 := (rfl)

/-- Odd differential of `unitMatFact S`. -/
@[simp] theorem unitMatFact_d₁ : (unitMatFact S).obj.d₁ = 0 := (rfl)

private noncomputable def biprodZeroRightIso (A B : FGModuleCat.{u} S) (hB : IsZero B) :
    (A ⊞ B) ≅ A :=
  { hom := biprod.fst, inv := biprod.inl, inv_hom_id := biprod.inl_fst
    hom_inv_id := by
      apply biprod.hom_ext'
      · rw [biprod.inl_fst_assoc, Category.comp_id]
      · exact hB.eq_of_src _ _ }

private noncomputable def biprodZeroLeftIso (A B : FGModuleCat.{u} S) (hA : IsZero A) :
    (A ⊞ B) ≅ B :=
  { hom := biprod.snd, inv := biprod.inr, inv_hom_id := biprod.inr_snd
    hom_inv_id := by
      apply biprod.hom_ext'
      · exact hA.eq_of_src _ _
      · rw [biprod.inr_snd_assoc, Category.comp_id] }

/-- Self-duality of the unit matrix factorization `unitMatFact S`. -/
noncomputable def dualUnitMatFactIso :
    dual (unitMatFact S) ≅ castPotentialObj (neg_zero : -(0 : S) = 0).symm (unitMatFact S) :=
  let e₀ : FGModuleCat.dual S (FGModuleCat.of S S) ≅ FGModuleCat.of S S :=
    { hom := FGModuleCat.ofHom (LinearMap.ringLmapEquivSelf S S S).toLinearMap
      inv := FGModuleCat.ofHom (LinearMap.ringLmapEquivSelf S S S).symm.toLinearMap
      hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext
        (LinearMap.ringLmapEquivSelf S S S).symm_apply_apply)
      inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext
        (LinearMap.ringLmapEquivSelf S S S).apply_symm_apply) }
  let hPUnitDual : IsZero (FGModuleCat.dual S (FGModuleCat.of S PUnit.{u + 1})) := by
    rw [IsZero.iff_id_eq_zero]; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply LinearMap.ext; intro x; have hx : x = 0 := Subsingleton.elim _ _; subst hx; simp
  ObjectProperty.isoMk _ (CurvedDuplex.isoMk e₀ (IsZero.iso hPUnitDual isZero_punit_fg)
    (isZero_punit_fg.eq_of_tgt _ _) (hPUnitDual.eq_of_src _ _))

/-- Right unitor isomorphism `X ⊗ unitMatFact S ≅ X` transporting `v` to `v + 0`. -/
noncomputable def tensorObjUnitRightIso {v : S} (X : MatrixFactorization S v) :
    tensorObj X (unitMatFact S) ≅ castPotentialObj (add_zero v).symm X :=
  let e₀ : (X.obj.X₀ ⊗ 𝟙_ (FGModuleCat.{u} S) ⊞ X.obj.X₁ ⊗ FGModuleCat.of S PUnit.{u + 1}) ≅
      X.obj.X₀ :=
    biprodZeroRightIso _ _ (isZero_tensor_zero_right_fg isZero_punit_fg) ≪≫ ρ_ X.obj.X₀
  let e₁ : (X.obj.X₁ ⊗ 𝟙_ (FGModuleCat.{u} S) ⊞ X.obj.X₀ ⊗ FGModuleCat.of S PUnit.{u + 1}) ≅
      X.obj.X₁ :=
    biprodZeroRightIso _ _ (isZero_tensor_zero_right_fg isZero_punit_fg) ≪≫ ρ_ X.obj.X₁
  ObjectProperty.isoMk _ (CurvedDuplex.isoMk e₀ e₁
    (by
      apply biprod.hom_ext'
      · change biprod.inl ≫ (biprod.fst ≫ (ρ_ X.obj.X₀).hom) ≫ X.obj.d₀ =
          (biprod.inl ≫ CurvedDuplex.tensorD₀ X.obj (unitMatFact S).obj) ≫
            biprod.fst ≫ (ρ_ X.obj.X₁).hom
        rw [CurvedDuplex.biprod_inl_comp_tensorD₀, Preadditive.add_comp]
        change biprod.inl ≫ (biprod.fst ≫ (ρ_ X.obj.X₀).hom) ≫ X.obj.d₀ =
          (X.obj.d₀ ▷ 𝟙_ (FGModuleCat.{u} S) ≫ biprod.inl) ≫ biprod.fst ≫ (ρ_ X.obj.X₁).hom +
          (X.obj.X₀ ◁ (0 : 𝟙_ (FGModuleCat.{u} S) ⟶ FGModuleCat.of S PUnit.{u + 1}) ≫
            biprod.inr) ≫ biprod.fst ≫ (ρ_ X.obj.X₁).hom
        simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_fst_assoc, zero_comp,
          comp_zero, add_zero, rightUnitor_naturality]
      · exact (isZero_tensor_zero_right_fg isZero_punit_fg).eq_of_src _ _)
    (by
      apply biprod.hom_ext'
      · change biprod.inl ≫ (biprod.fst ≫ (ρ_ X.obj.X₁).hom) ≫ X.obj.d₁ =
          (biprod.inl ≫ CurvedDuplex.tensorD₁ X.obj (unitMatFact S).obj) ≫
            biprod.fst ≫ (ρ_ X.obj.X₀).hom
        rw [CurvedDuplex.biprod_inl_comp_tensorD₁, Preadditive.add_comp, Preadditive.neg_comp]
        change biprod.inl ≫ (biprod.fst ≫ (ρ_ X.obj.X₁).hom) ≫ X.obj.d₁ =
          (X.obj.d₁ ▷ 𝟙_ (FGModuleCat.{u} S) ≫ biprod.inl) ≫ biprod.fst ≫ (ρ_ X.obj.X₀).hom +
          -((X.obj.X₁ ◁ (0 : 𝟙_ (FGModuleCat.{u} S) ⟶ FGModuleCat.of S PUnit.{u + 1}) ≫
            biprod.inr) ≫ biprod.fst ≫ (ρ_ X.obj.X₀).hom)
        simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_fst_assoc, zero_comp,
          comp_zero, neg_zero, add_zero, rightUnitor_naturality]
      · exact (isZero_tensor_zero_right_fg isZero_punit_fg).eq_of_src _ _))

/-- Even component of `(tensorObjUnitRightIso X).hom`. -/
@[simp] theorem tensorObjUnitRightIso_hom_f₀ {v : S} (X : MatrixFactorization S v) :
    (tensorObjUnitRightIso X).hom.hom.f₀ = biprod.fst ≫ (ρ_ X.obj.X₀).hom := (rfl)

/-- Odd component of `(tensorObjUnitRightIso X).hom`. -/
@[simp] theorem tensorObjUnitRightIso_hom_f₁ {v : S} (X : MatrixFactorization S v) :
    (tensorObjUnitRightIso X).hom.hom.f₁ = biprod.fst ≫ (ρ_ X.obj.X₁).hom := (rfl)

/-- Left unitor isomorphism `unitMatFact S ⊗ X ≅ X` transporting `w` to `0 + w`. -/
noncomputable def tensorObjUnitLeftIso {w : S} (X : MatrixFactorization S w) :
    tensorObj (unitMatFact S) X ≅ castPotentialObj (zero_add w).symm X :=
  let e₀ : (𝟙_ (FGModuleCat.{u} S) ⊗ X.obj.X₀ ⊞ FGModuleCat.of S PUnit.{u + 1} ⊗ X.obj.X₁) ≅
      X.obj.X₀ := biprodZeroRightIso _ _ (isZero_tensor_zero_left_fg isZero_punit_fg) ≪≫ λ_ X.obj.X₀
  let e₁ : (FGModuleCat.of S PUnit.{u + 1} ⊗ X.obj.X₀ ⊞ 𝟙_ (FGModuleCat.{u} S) ⊗ X.obj.X₁) ≅
      X.obj.X₁ := biprodZeroLeftIso _ _ (isZero_tensor_zero_left_fg isZero_punit_fg) ≪≫ λ_ X.obj.X₁
  ObjectProperty.isoMk _ (CurvedDuplex.isoMk e₀ e₁
    (by
      apply biprod.hom_ext'
      · change biprod.inl ≫ (biprod.fst ≫ (λ_ X.obj.X₀).hom) ≫ X.obj.d₀ =
          (biprod.inl ≫ CurvedDuplex.tensorD₀ (unitMatFact S).obj X.obj) ≫
            biprod.snd ≫ (λ_ X.obj.X₁).hom
        rw [CurvedDuplex.biprod_inl_comp_tensorD₀, Preadditive.add_comp]
        change biprod.inl ≫ (biprod.fst ≫ (λ_ X.obj.X₀).hom) ≫ X.obj.d₀ =
          ((0 : 𝟙_ (FGModuleCat.{u} S) ⟶ FGModuleCat.of S PUnit.{u + 1}) ▷ X.obj.X₀ ≫
            biprod.inl) ≫ biprod.snd ≫ (λ_ X.obj.X₁).hom +
          (𝟙_ (FGModuleCat.{u} S) ◁ X.obj.d₀ ≫ biprod.inr) ≫ biprod.snd ≫ (λ_ X.obj.X₁).hom
        simp only [Category.assoc, biprod.inl_snd_assoc, biprod.inr_snd_assoc,
          biprod.inl_fst_assoc, zero_comp, comp_zero, zero_add, leftUnitor_naturality]
      · exact (isZero_tensor_zero_left_fg isZero_punit_fg).eq_of_src _ _)
    (by
      apply biprod.hom_ext'
      · exact (isZero_tensor_zero_left_fg isZero_punit_fg).eq_of_src _ _
      · change biprod.inr ≫ (biprod.snd ≫ (λ_ X.obj.X₁).hom) ≫ X.obj.d₁ =
          (biprod.inr ≫ CurvedDuplex.tensorD₁ (unitMatFact S).obj X.obj) ≫
            biprod.fst ≫ (λ_ X.obj.X₀).hom
        rw [CurvedDuplex.biprod_inr_comp_tensorD₁, Preadditive.add_comp]
        change biprod.inr ≫ (biprod.snd ≫ (λ_ X.obj.X₁).hom) ≫ X.obj.d₁ =
          (𝟙_ (FGModuleCat.{u} S) ◁ X.obj.d₁ ≫ biprod.inl) ≫ biprod.fst ≫ (λ_ X.obj.X₀).hom +
          ((0 : 𝟙_ (FGModuleCat.{u} S) ⟶ FGModuleCat.of S PUnit.{u + 1}) ▷ X.obj.X₁ ≫
            biprod.inr) ≫ biprod.fst ≫ (λ_ X.obj.X₀).hom
        simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_fst_assoc,
          biprod.inr_snd_assoc, zero_comp, comp_zero, add_zero, leftUnitor_naturality]))

/-- Even component of `(tensorObjUnitLeftIso X).hom`. -/
@[simp] theorem tensorObjUnitLeftIso_hom_f₀ {w : S} (X : MatrixFactorization S w) :
    (tensorObjUnitLeftIso X).hom.hom.f₀ = biprod.fst ≫ (λ_ X.obj.X₀).hom := (rfl)

/-- Odd component of `(tensorObjUnitLeftIso X).hom`. -/
@[simp] theorem tensorObjUnitLeftIso_hom_f₁ {w : S} (X : MatrixFactorization S w) :
    (tensorObjUnitLeftIso X).hom.hom.f₁ = biprod.snd ≫ (λ_ X.obj.X₁).hom := (rfl)

/-- Naturality of `tensorObjUnitRightIso` with `tensorHom f (𝟙 (unitMatFact S))` and
`castPotentialFunctor (add_zero v).symm`. -/
theorem tensorObj_zeroRight_unitCompat {v : S} {X Y : MatrixFactorization S v} (f : X ⟶ Y) :
    tensorHom f (𝟙 (unitMatFact S)) ≫ (tensorObjUnitRightIso Y).hom =
      (tensorObjUnitRightIso X).hom ≫ (castPotentialFunctor (add_zero v).symm).map f := by
  apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext
  · change (tensorHom f (𝟙 (unitMatFact S))).hom.f₀ ≫ (tensorObjUnitRightIso Y).hom.hom.f₀ =
      (tensorObjUnitRightIso X).hom.hom.f₀ ≫ (castPotentialMap (add_zero v).symm f).hom.f₀
    rw [MatrixFactorization.tensorHom_hom, CurvedDuplex.tensorHom_f₀,
      tensorObjUnitRightIso_hom_f₀, tensorObjUnitRightIso_hom_f₀, castPotentialMap_f₀]
    change biprod.map (f.hom.f₀ ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{u} S)))
        (f.hom.f₁ ⊗ₘ 𝟙 (FGModuleCat.of S PUnit.{u + 1})) ≫ biprod.fst ≫ (ρ_ Y.obj.X₀).hom =
      (biprod.fst ≫ (ρ_ X.obj.X₀).hom) ≫ f.hom.f₀
    rw [biprod.map_fst_assoc, Category.assoc, MonoidalCategory.tensorHom_id, rightUnitor_naturality]
  · change (tensorHom f (𝟙 (unitMatFact S))).hom.f₁ ≫ (tensorObjUnitRightIso Y).hom.hom.f₁ =
      (tensorObjUnitRightIso X).hom.hom.f₁ ≫ (castPotentialMap (add_zero v).symm f).hom.f₁
    rw [MatrixFactorization.tensorHom_hom, CurvedDuplex.tensorHom_f₁,
      tensorObjUnitRightIso_hom_f₁, tensorObjUnitRightIso_hom_f₁, castPotentialMap_f₁]
    change biprod.map (f.hom.f₁ ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{u} S)))
        (f.hom.f₀ ⊗ₘ 𝟙 (FGModuleCat.of S PUnit.{u + 1})) ≫ biprod.fst ≫ (ρ_ Y.obj.X₁).hom =
      (biprod.fst ≫ (ρ_ X.obj.X₁).hom) ≫ f.hom.f₁
    rw [biprod.map_fst_assoc, Category.assoc, MonoidalCategory.tensorHom_id, rightUnitor_naturality]

/-- Tensoring on the right with the zero matrix factorization yields a zero object. -/
theorem isZero_tensorObj_zero_right {v w : S} (X : MatrixFactorization S v) :
    IsZero (tensorObj X (MatrixFactorization.zero (S := S) (w := w))) := by
  have hz₀ : IsZero (MatrixFactorization.zero (S := S) (w := w)).obj.X₀ := by
    rw [MatrixFactorization.zero_X₀]; exact isZero_punit_fg
  have hz₁ : IsZero (MatrixFactorization.zero (S := S) (w := w)).obj.X₁ := by
    rw [MatrixFactorization.zero_X₁]; exact isZero_punit_fg
  rw [IsZero.iff_id_eq_zero]; apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext <;>
    apply biprod.hom_ext' <;> first
    | exact (isZero_tensor_zero_right_fg hz₀).eq_of_src _ _
    | exact (isZero_tensor_zero_right_fg hz₁).eq_of_src _ _

/-- Tensoring on the left with the zero matrix factorization yields a zero object. -/
theorem isZero_tensorObj_zero_left {v w : S} (Y : MatrixFactorization S w) :
    IsZero (tensorObj (MatrixFactorization.zero (S := S) (w := v)) Y) := by
  have hz₀ : IsZero (MatrixFactorization.zero (S := S) (w := v)).obj.X₀ := by
    rw [MatrixFactorization.zero_X₀]; exact isZero_punit_fg
  have hz₁ : IsZero (MatrixFactorization.zero (S := S) (w := v)).obj.X₁ := by
    rw [MatrixFactorization.zero_X₁]; exact isZero_punit_fg
  rw [IsZero.iff_id_eq_zero]; apply InducedCategory.hom_ext; apply CurvedDuplex.hom_ext <;>
    apply biprod.hom_ext' <;> first
    | exact (isZero_tensor_zero_left_fg hz₀).eq_of_src _ _
    | exact (isZero_tensor_zero_left_fg hz₁).eq_of_src _ _

end TensorUnit

/-! ### 7. Internal Hom realization `X∨ ⊗ Y` and non-vacuity witness -/

section InternalHom

/-- Internal Hom bifunctor `(MF(S, v))ᵒᵖ ⥤ MF(S, w) ⥤ MF(S, -v + w)`. -/
noncomputable def internalHomFunctor (S : Type u) [CommRing S] (v w : S) :
    (MatrixFactorization S v)ᵒᵖ ⥤ MatrixFactorization S w ⥤ MatrixFactorization S ((-v) + w) :=
  dualFunctor (S := S) (w := v) ⋙ MatrixFactorization.tensor S (-v) w

/-- Homotopy-category internal Hom bifunctor `HMF(S, v)ᵒᵖ ⥤ HMF(S, w) ⥤ HMF(S, -v + w)`. -/
noncomputable def homotopyInternalHom (S : Type u) [CommRing S] (v w : S) :
    (MatrixFactorization.HomotopyCategory (S := S) (w := v))ᵒᵖ ⥤
      MatrixFactorization.HomotopyCategory (S := S) (w := w) ⥤
        MatrixFactorization.HomotopyCategory (S := S) (w := (-v) + w) :=
  homotopyDualFunctor (S := S) (w := v) ⋙ homotopyTensor S (-v) w

variable {S : Type u} [CommRing S]

instance (v w : S) : (internalHomFunctor S v w).Additive := by
  unfold internalHomFunctor; infer_instance

instance (v w : S) : (homotopyInternalHom S v w).Additive := by
  unfold homotopyInternalHom; infer_instance

/-- Internal Hom matrix factorization `X∨ ⊗ Y` of potential `-v + w`. -/
@[expose] noncomputable def internalHomObj {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    MatrixFactorization S ((-v) + w) := tensorObj (dual X) Y

/-- Definitional unfolding of `internalHomObj`. -/
theorem internalHomObj_def {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    internalHomObj X Y = tensorObj (dual X) Y := (rfl)

/-- Action of internal Hom on morphisms, contravariant in `X` and covariant in `Y`. -/
noncomputable def internalHomHom {v w : S}
    {X X' : MatrixFactorization S v} {Y Y' : MatrixFactorization S w}
    (f : X' ⟶ X) (g : Y ⟶ Y') : internalHomObj X Y ⟶ internalHomObj X' Y' :=
  tensorHom (dualMap f) g

/-- Internal Hom preserves identity morphisms. -/
@[simp] theorem internalHomHom_id {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    internalHomHom (𝟙 X) (𝟙 Y) = 𝟙 (internalHomObj X Y) := by simp [internalHomHom, internalHomObj]

/-- Object-level agreement between `homotopyInternalHom` and `internalHomObj`. -/
@[simp] theorem homotopyInternalHom_obj_obj {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    ((homotopyInternalHom S v w).obj
        (op ((nullHomotopic (S := S) (w := v)).quotientFunctor.obj X))).obj
        ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Y) =
      (nullHomotopic (S := S) (w := (-v) + w)).quotientFunctor.obj (internalHomObj X Y) := by
  simp [homotopyInternalHom, internalHomObj]

/-- `S`-linear equivalence identifying `(internalHomObj X Y)₀` with `(X₀ →ₗ Y₀) × (X₁ →ₗ Y₁)`. -/
noncomputable def internalHomObjX₀LinearEquiv {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (internalHomObj X Y).obj.X₀ ≃ₗ[S] (X.obj.X₀ →ₗ[S] Y.obj.X₀) × (X.obj.X₁ →ₗ[S] Y.obj.X₁) :=
  (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd
      (FGModuleCat.dual S X.obj.X₀ ⊗ Y.obj.X₀) (FGModuleCat.dual S X.obj.X₁ ⊗ Y.obj.X₁))).trans
    (LinearEquiv.prodCongr
      (dualTensorHomEquiv S X.obj.X₀ Y.obj.X₀) (dualTensorHomEquiv S X.obj.X₁ Y.obj.X₁))

/-- `S`-linear equivalence identifying `(internalHomObj X Y)₁` with `(X₁ →ₗ Y₀) × (X₀ →ₗ Y₁)`. -/
noncomputable def internalHomObjX₁LinearEquiv {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w) :
    (internalHomObj X Y).obj.X₁ ≃ₗ[S] (X.obj.X₁ →ₗ[S] Y.obj.X₀) × (X.obj.X₀ →ₗ[S] Y.obj.X₁) :=
  (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd
      (FGModuleCat.dual S X.obj.X₁ ⊗ Y.obj.X₀) (FGModuleCat.dual S X.obj.X₀ ⊗ Y.obj.X₁))).trans
    (LinearEquiv.prodCongr
      (dualTensorHomEquiv S X.obj.X₁ Y.obj.X₀) (dualTensorHomEquiv S X.obj.X₀ Y.obj.X₁))

private theorem fgBiprodIsoProd_fst (A B : FGModuleCat.{u} S) (u : (A ⊞ B : FGModuleCat.{u} S)) :
    (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd A B) u).1 =
      (biprod.fst : (A ⊞ B : FGModuleCat.{u} S) ⟶ A).hom.hom u := by
  set p := FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd A B) u
  have hu := (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd A B)).symm_apply_apply u
  have h := congrArg (fun k : FGModuleCat.of S (A × B) ⟶ A ↦ k.hom.hom p)
    (FGModuleCat.biprodIsoProd_inv_comp_fst A B)
  change (biprod.fst : (A ⊞ B : FGModuleCat.{u} S) ⟶ A).hom.hom
      ((FGModuleCat.biprodIsoProd A B).inv.hom.hom p) = p.1 at h
  rw [show (FGModuleCat.biprodIsoProd A B).inv.hom.hom p = u from hu] at h; exact h.symm

private theorem fgBiprodIsoProd_snd (A B : FGModuleCat.{u} S) (u : (A ⊞ B : FGModuleCat.{u} S)) :
    (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd A B) u).2 =
      (biprod.snd : (A ⊞ B : FGModuleCat.{u} S) ⟶ B).hom.hom u := by
  set p := FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd A B) u
  have hu := (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd A B)).symm_apply_apply u
  have h := congrArg (fun k : FGModuleCat.of S (A × B) ⟶ B ↦ k.hom.hom p)
    (FGModuleCat.biprodIsoProd_inv_comp_snd A B)
  change (biprod.snd : (A ⊞ B : FGModuleCat.{u} S) ⟶ B).hom.hom
      ((FGModuleCat.biprodIsoProd A B).inv.hom.hom p) = p.2 at h
  rw [show (FGModuleCat.biprodIsoProd A B).inv.hom.hom p = u from hu] at h; exact h.symm

private theorem dualTensorHom_rTensor_dualMap_apply
    {A B C : FGModuleCat.{u} S} [Module.Projective S A] [Module.Projective S B]
    (u : A ⟶ B) (z : (FGModuleCat.dual S B ⊗ C : FGModuleCat.{u} S)) (a : A) :
    dualTensorHomEquiv S A C (((FGModuleCat.dualMap u) ▷ C).hom.hom z) a =
      dualTensorHomEquiv S B C z (u.hom.hom a) := by
  induction z using TensorProduct.inductionOn with
  | tmul φ c =>
    rw [FGModuleCat.whiskerRight_hom_hom, FGModuleCat.dualMap_hom, LinearMap.rTensor_tmul]; simp
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]

private theorem dualTensorHom_lTensor_apply {A B C : FGModuleCat.{u} S} [Module.Projective S A]
    (v : B ⟶ C) (z : (FGModuleCat.dual S A ⊗ B : FGModuleCat.{u} S)) (a : A) :
    dualTensorHomEquiv S A C ((FGModuleCat.dual S A ◁ v).hom.hom z) a =
      v.hom.hom (dualTensorHomEquiv S A B z a) := by
  induction z using TensorProduct.inductionOn with
  | tmul φ b =>
    change dualTensorHomEquiv S A C (φ ⊗ₜ[S] v.hom.hom b) a =
      v.hom.hom (dualTensorHomEquiv S A B (φ ⊗ₜ[S] b) a); simp
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]

private theorem fg_hom_hom_sub {A B : FGModuleCat.{u} S} (f g : A ⟶ B) :
    (f - g).hom.hom = f.hom.hom - g.hom.hom :=
  eq_sub_iff_add_eq.mpr (by rw [← FGModuleCat.hom_hom_add, sub_add_cancel])

private theorem internalHomObj_d₀_linearEquiv_apply {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    (z : (internalHomObj X Y).obj.X₀) :
    internalHomObjX₁LinearEquiv X Y ((internalHomObj X Y).obj.d₀.hom.hom z) =
      ((internalHomObjX₀LinearEquiv X Y z).1.comp X.obj.d₁.hom.hom -
          Y.obj.d₁.hom.hom.comp (internalHomObjX₀LinearEquiv X Y z).2,
        Y.obj.d₀.hom.hom.comp (internalHomObjX₀LinearEquiv X Y z).1 -
          (internalHomObjX₀LinearEquiv X Y z).2.comp X.obj.d₀.hom.hom) := by
  have hfst : CurvedDuplex.tensorD₀ X.obj.dual Y.obj ≫ biprod.fst =
      biprod.fst ≫ (FGModuleCat.dualMap X.obj.d₁ ▷ Y.obj.X₀) -
        biprod.snd ≫ (FGModuleCat.dual S X.obj.X₁ ◁ Y.obj.d₁) := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, CurvedDuplex.biprod_inl_comp_tensorD₀]; simp
    · rw [← Category.assoc, CurvedDuplex.biprod_inr_comp_tensorD₀]; simp
  have hsnd : CurvedDuplex.tensorD₀ X.obj.dual Y.obj ≫ biprod.snd =
      biprod.fst ≫ (FGModuleCat.dual S X.obj.X₀ ◁ Y.obj.d₀) -
        biprod.snd ≫ (FGModuleCat.dualMap X.obj.d₀ ▷ Y.obj.X₁) := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, CurvedDuplex.biprod_inl_comp_tensorD₀]; simp
    · rw [← Category.assoc, CurvedDuplex.biprod_inr_comp_tensorD₀]; simp [neg_whiskerRight]
  let z' : (FGModuleCat.dual S X.obj.X₀ ⊗ Y.obj.X₀ ⊞ FGModuleCat.dual S X.obj.X₁ ⊗ Y.obj.X₁ :
      FGModuleCat.{u} S) := z
  have h1 := congrArg (fun k ↦ k.hom.hom z') hfst
  have h2 := congrArg (fun k ↦ k.hom.hom z') hsnd
  apply Prod.ext
  · ext x₁
    change dualTensorHomEquiv S X.obj.X₁ Y.obj.X₀
        (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd _ _)
          ((CurvedDuplex.tensorD₀ X.obj.dual Y.obj).hom.hom z')).1 x₁ =
      dualTensorHomEquiv S X.obj.X₀ Y.obj.X₀
        (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd _ _) z').1 (X.obj.d₁.hom.hom x₁) -
      Y.obj.d₁.hom.hom (dualTensorHomEquiv S X.obj.X₁ Y.obj.X₁
        (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd _ _) z').2 x₁)
    rw [fgBiprodIsoProd_fst, fgBiprodIsoProd_fst, fgBiprodIsoProd_snd]
    change dualTensorHomEquiv S X.obj.X₁ Y.obj.X₀
      ((CurvedDuplex.tensorD₀ X.obj.dual Y.obj ≫ biprod.fst).hom.hom z') x₁ = _
    rw [h1, fg_hom_hom_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    change dualTensorHomEquiv S X.obj.X₁ Y.obj.X₀ ((FGModuleCat.dualMap X.obj.d₁ ▷ Y.obj.X₀).hom.hom
        ((biprod.fst : _ ⟶ FGModuleCat.dual S X.obj.X₀ ⊗ Y.obj.X₀).hom.hom z')) x₁ -
      dualTensorHomEquiv S X.obj.X₁ Y.obj.X₀ ((FGModuleCat.dual S X.obj.X₁ ◁ Y.obj.d₁).hom.hom
        ((biprod.snd : _ ⟶ FGModuleCat.dual S X.obj.X₁ ⊗ Y.obj.X₁).hom.hom z')) x₁ = _
    rw [dualTensorHom_rTensor_dualMap_apply, dualTensorHom_lTensor_apply]
  · ext x₀
    change dualTensorHomEquiv S X.obj.X₀ Y.obj.X₁
        (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd _ _)
          ((CurvedDuplex.tensorD₀ X.obj.dual Y.obj).hom.hom z')).2 x₀ =
      Y.obj.d₀.hom.hom (dualTensorHomEquiv S X.obj.X₀ Y.obj.X₀
        (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd _ _) z').1 x₀) -
      dualTensorHomEquiv S X.obj.X₁ Y.obj.X₁
        (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd _ _) z').2 (X.obj.d₀.hom.hom x₀)
    rw [fgBiprodIsoProd_snd, fgBiprodIsoProd_fst, fgBiprodIsoProd_snd]
    change dualTensorHomEquiv S X.obj.X₀ Y.obj.X₁
      ((CurvedDuplex.tensorD₀ X.obj.dual Y.obj ≫ biprod.snd).hom.hom z') x₀ = _
    rw [h2, fg_hom_hom_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    change dualTensorHomEquiv S X.obj.X₀ Y.obj.X₁ ((FGModuleCat.dual S X.obj.X₀ ◁ Y.obj.d₀).hom.hom
        ((biprod.fst : _ ⟶ FGModuleCat.dual S X.obj.X₀ ⊗ Y.obj.X₀).hom.hom z')) x₀ -
      dualTensorHomEquiv S X.obj.X₀ Y.obj.X₁ ((FGModuleCat.dualMap X.obj.d₀ ▷ Y.obj.X₁).hom.hom
        ((biprod.snd : _ ⟶ FGModuleCat.dual S X.obj.X₁ ⊗ Y.obj.X₁).hom.hom z')) x₀ = _
    rw [dualTensorHom_lTensor_apply, dualTensorHom_rTensor_dualMap_apply]

/-- For equal potentials `w`, `ker(d₀)` on `internalHomObj X Y` is `S`-linearly equivalent to
`X ⟶ Y`. -/
noncomputable def internalHomObjKerD₀EquivHom {w : S} (X Y : MatrixFactorization S w) :
    LinearMap.ker (internalHomObj X Y).obj.d₀.hom.hom ≃ₗ[S] (X ⟶ Y) :=
  let e₀ := internalHomObjX₀LinearEquiv X Y
  let e₁ := internalHomObjX₁LinearEquiv X Y
  { toFun := fun z ↦
      ObjectProperty.homMk (CurvedDuplex.homMk
        (FGModuleCat.ofHom (e₀ z.1).1) (FGModuleCat.ofHom (e₀ z.1).2)
        (by
          have hz := congrArg e₁ z.2
          rw [map_zero, internalHomObj_d₀_linearEquiv_apply] at hz
          have h2 := congrArg Prod.snd hz; simp only [Prod.snd_zero] at h2
          apply FGModuleCat.hom_ext
          change Y.obj.d₀.hom.hom.comp (e₀ z.1).1 = (e₀ z.1).2.comp X.obj.d₀.hom.hom
          exact sub_eq_zero.mp h2)
        (by
          have hz := congrArg e₁ z.2
          rw [map_zero, internalHomObj_d₀_linearEquiv_apply] at hz
          have h1 := congrArg Prod.fst hz; simp only [Prod.fst_zero] at h1
          apply FGModuleCat.hom_ext
          change Y.obj.d₁.hom.hom.comp (e₀ z.1).2 = (e₀ z.1).1.comp X.obj.d₁.hom.hom
          exact (sub_eq_zero.mp h1).symm))
    invFun := fun f ↦ ⟨e₀.symm (f.hom.f₀.hom.hom, f.hom.f₁.hom.hom), by
      rw [LinearMap.mem_ker]; apply e₁.injective
      rw [map_zero, internalHomObj_d₀_linearEquiv_apply, LinearEquiv.apply_symm_apply]
      exact Prod.ext (sub_eq_zero.mpr (congrArg (fun k ↦ k.hom.hom) f.hom.comm₁).symm)
        (sub_eq_zero.mpr (congrArg (fun k ↦ k.hom.hom) f.hom.comm₀))⟩
    map_add' := fun z₁ z₂ ↦ InducedCategory.hom_ext (CurvedDuplex.hom_ext
      (FGModuleCat.hom_ext (by
        change (e₀ (z₁.1 + z₂.1)).1 = (e₀ z₁.1).1 + (e₀ z₂.1).1; rw [map_add]; rfl))
      (FGModuleCat.hom_ext (by
        change (e₀ (z₁.1 + z₂.1)).2 = (e₀ z₁.1).2 + (e₀ z₂.1).2; rw [map_add]; rfl)))
    map_smul' := fun r z ↦ InducedCategory.hom_ext (CurvedDuplex.hom_ext
      (FGModuleCat.hom_ext (by change (e₀ (r • z.1)).1 = r • (e₀ z.1).1; rw [map_smul]; rfl))
      (FGModuleCat.hom_ext (by change (e₀ (r • z.1)).2 = r • (e₀ z.1).2; rw [map_smul]; rfl)))
    left_inv := fun z ↦ by
      apply Subtype.ext; apply e₀.injective
      change e₀ (e₀.symm ((e₀ z.1).1, (e₀ z.1).2)) = _; rw [LinearEquiv.apply_symm_apply]
    right_inv := fun f ↦ InducedCategory.hom_ext (CurvedDuplex.hom_ext
      (FGModuleCat.hom_ext (by change (e₀ (e₀.symm _)).1 = _; simp))
      (FGModuleCat.hom_ext (by change (e₀ (e₀.symm _)).2 = _; simp))) }

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear in
/-- Non-vacuity witness on non-trivial rank-1 matrix factorizations over `ℤ`. -/
theorem dual_tensorObj_and_internalHom_nonvacuous :
    let X : MatrixFactorization ℤ 6 := MatrixFactorization.rankOne (2 : ℤ) 3 (by decide)
    let Y : MatrixFactorization ℤ 35 := MatrixFactorization.rankOne (5 : ℤ) 7 (by decide)
    Nonempty (dual (tensorObj X Y) ≅
        castPotentialObj (neg_add (6 : ℤ) 35).symm (tensorObj (dual X) (dual Y))) ∧
      ∃ z : LinearMap.ker (internalHomObj X X).obj.d₀.hom.hom,
        z ≠ 0 ∧ internalHomObjKerD₀EquivHom X X z = 𝟙 X := by
  intro X Y
  refine ⟨⟨dual_tensorObj_potentialNegAdd_iso X Y⟩,
    (internalHomObjKerD₀EquivHom X X).symm (𝟙 X), ?_, by simp⟩
  intro hz
  have h1 : (𝟙 X : X ⟶ X) = 0 := by simpa using congrArg (internalHomObjKerD₀EquivHom X X) hz
  have h0 := congrArg (fun k : X ⟶ X ↦ k.hom.f₀.hom.hom (1 : ℤ)) h1
  change (1 : ℤ) = 0 at h0; exact one_ne_zero h0

end InternalHom

end RingTheory.MatFactDualBackelinInterop
