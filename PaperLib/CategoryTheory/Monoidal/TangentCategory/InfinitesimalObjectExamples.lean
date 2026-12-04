/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.InfinitesimalObject

/-!
# Concrete Examples and Rigidity for Infinitesimal Objects

This module constructs concrete non-trivial infinitesimal objects in `ModuleCat.{u} R` for any
commutative ring `R`, proves non-degeneracy and strict idempotency over nontrivial rings, and
establishes the rigidity of infinitesimal objects in `Type u` (every infinitesimal object in
`Type u` has a subsingleton underlying type and an isomorphism zero section).

## Main definitions

* `CategoryTheory.moduleCatZero`, `CategoryTheory.moduleCatCounit`, `CategoryTheory.moduleCatMul`,
  `CategoryTheory.moduleCatCoadd`, `CategoryTheory.moduleCatInfinitesimalObject`: non-trivial
  infinitesimal object structure on `ModuleCat.of R (R × R)` for any commutative ring `R`.

## Main results

* `CategoryTheory.not_isIso_moduleCatInfinitesimalObject_zero`,
  `CategoryTheory.moduleCatInfinitesimalObject_counit_zero_ne_id`: non-degeneracy and strict
  idempotency of `counit ≫ zero` over any nontrivial commutative ring `R`.
* `CategoryTheory.subsingleton_of_infinitesimalObject_type`,
  `CategoryTheory.isIso_zero_of_infinitesimalObject_type`: rigidity of infinitesimal objects in
  `Type u`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417, Section 5, doi:10.1007/s10485-013-9312-0.
* R. Garner, *An embedding theorem for tangent categories*, Adv. Math. 323 (2018), 668–687,
  doi:10.1016/j.aim.2017.10.039.
* P. Leung, *Classifying tangent structures using Weil algebras*, Theory Appl. Categ. 32 (2017),
  286–337, doi:10.70930/tac/4fxr6zrg.
* B. MacAdam, *Tangent categories, Weil algebras, and synthetic differential geometry*, PhD thesis
  (2023), Chapter 1, Section 1.3.

## Tags

infinitesimal object, tangent category, dual numbers, module category, rigidity
-/

public section

universe u

namespace CategoryTheory

open Limits MonoidalCategory BraidedCategory

section ModuleCatExample

/-- Zero section `r ↦ (r, 0)` on `R × R` in `ModuleCat R`. -/
@[expose]
def moduleCatZero (R : Type u) [CommRing R] :
    𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R (R × R) :=
  ModuleCat.ofHom
    { toFun := fun r ↦ (r, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero (0 : R)).symm
      map_smul' := fun r _ ↦ Prod.ext rfl (smul_zero r).symm }

@[simp] theorem moduleCatZero_apply {R : Type u} [CommRing R] (r : R) :
    (moduleCatZero R) r = (r, 0) := rfl

/-- Counit `(a, b) ↦ a` on `R × R` in `ModuleCat R`. -/
@[expose]
def moduleCatCounit (R : Type u) [CommRing R] :
    ModuleCat.of R (R × R) ⟶ 𝟙_ (ModuleCat.{u} R) :=
  ModuleCat.ofHom
    { toFun := fun p ↦ p.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] theorem moduleCatCounit_apply {R : Type u} [CommRing R] (p : R × R) :
    (moduleCatCounit R) p = p.1 := rfl

/-- Semigroup multiplication `(a₁, b₁) ⊗ (a₂, b₂) ↦ (a₁ * a₂, b₁ * b₂)` on `R × R`. -/
@[expose]
def moduleCatMul (R : Type u) [CommRing R] :
    ModuleCat.of R (R × R) ⊗ ModuleCat.of R (R × R) ⟶ ModuleCat.of R (R × R) :=
  ModuleCat.MonoidalCategory.tensorLift (fun p q : R × R ↦ (p.1 * q.1, p.2 * q.2))
    (fun p₁ p₂ q ↦ Prod.ext (add_mul p₁.1 p₂.1 q.1) (add_mul p₁.2 p₂.2 q.2))
    (fun r p q ↦ Prod.ext (mul_assoc r p.1 q.1) (mul_assoc r p.2 q.2))
    (fun p q₁ q₂ ↦ Prod.ext (mul_add p.1 q₁.1 q₂.1) (mul_add p.2 q₁.2 q₂.2))
    (fun r p q ↦ Prod.ext (mul_left_comm p.1 r q.1) (mul_left_comm p.2 r q.2))

@[simp] theorem moduleCatMul_tmul {R : Type u} [CommRing R] (p q : ModuleCat.of R (R × R)) :
    (moduleCatMul R) (p ⊗ₜ[R] q) = (p.1 * q.1, p.2 * q.2) :=
  ModuleCat.MonoidalCategory.tensorLift_tmul _ _ _ _ _ p q

/-- Coaddition `(a, b) ↦ ι₀(a, b) + ι₁(0, b)` on `R × R` in `ModuleCat R`. -/
@[expose]
noncomputable def moduleCatCoadd (R : Type u) [CommRing R] :
    ModuleCat.of R (R × R) ⟶ pushoutPower (moduleCatZero R) 2 :=
  ModuleCat.ofHom
    { toFun := fun p ↦
        pushoutPowerι (moduleCatZero R) 2 0 p + pushoutPowerι (moduleCatZero R) 2 1 (0, p.2)
      map_add' := fun p q ↦ by
        dsimp
        have hq : ((0 : R), p.2 + q.2) = (0, p.2) + (0, q.2) :=
          Prod.ext (add_zero (0 : R)).symm rfl
        rw [hq, map_add, map_add]; abel
      map_smul' := fun r p ↦ by
        dsimp
        have hr : ((0 : R), r * p.2) = r • (0, p.2) := Prod.ext (smul_zero r).symm rfl
        rw [hr, map_smul, map_smul, smul_add] }

@[simp] theorem moduleCatCoadd_apply {R : Type u} [CommRing R] (p : R × R) :
    (moduleCatCoadd R) p =
      pushoutPowerι (moduleCatZero R) 2 0 p + pushoutPowerι (moduleCatZero R) 2 1 (0, p.2) :=
  rfl

/-- Every pushout leg agrees with the head map on `(r, 0)`. -/
theorem moduleCat_ι_eq_head {R : Type u} [CommRing R] (n : ℕ) (j : Fin n) (r : R) :
    (pushoutPowerι (moduleCatZero R) n j) (r, 0) =
      (pushoutPowerHead (moduleCatZero R) n) r :=
  congrArg (fun f ↦ f r) (WidePushout.arrow_ι (fun _ : Fin n ↦ moduleCatZero R) j)

/-- Evaluation of `pushoutCopair` on a sum of images from the two pushout legs. -/
theorem moduleCat_pushoutCopair_add {R : Type u} [CommRing R]
    {D X : ModuleCat.{u} R} (zero : 𝟙_ (ModuleCat.{u} R) ⟶ D)
    (f g : D ⟶ X) (h : zero ≫ f = zero ≫ g) (a b : D) :
    (pushoutCopair zero f g h) (pushoutPowerι zero 2 0 a + pushoutPowerι zero 2 1 b) =
      f a + g b := by
  rw [map_add]
  change ((pushoutPowerι zero 2 0 ≫ pushoutCopair zero f g h) a) +
    ((pushoutPowerι zero 2 1 ≫ pushoutCopair zero f g h) b) = f a + g b
  rw [pushoutCopair_ι_zero, pushoutCopair_ι_one]

/-- Evaluation of `tensorLeftCopair` on a pure tensor with a sum from the two pushout legs. -/
theorem moduleCat_tensorLeftCopair_tmul {R : Type u} [CommRing R]
    {D Y Z : ModuleCat.{u} R} (zero : 𝟙_ (ModuleCat.{u} R) ⟶ D)
    (f g : Y ⊗ D ⟶ Z) (h : (Y ◁ zero) ≫ f = (Y ◁ zero) ≫ g) (y : Y) (a b : D) :
    (tensorLeftCopair zero Y f g h)
        (y ⊗ₜ[R] (pushoutPowerι zero 2 0 a + pushoutPowerι zero 2 1 b)) =
      f (y ⊗ₜ[R] a) + g (y ⊗ₜ[R] b) := by
  rw [TensorProduct.tmul_add, map_add, ← ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ← ModuleCat.MonoidalCategory.whiskerLeft_apply]
  change ((Y ◁ pushoutPowerι zero 2 0) ≫ tensorLeftCopair zero Y f g h) (y ⊗ₜ[R] a) +
    ((Y ◁ pushoutPowerι zero 2 1) ≫ tensorLeftCopair zero Y f g h) (y ⊗ₜ[R] b) =
    f (y ⊗ₜ[R] a) + g (y ⊗ₜ[R] b)
  rw [tensorLeftCopair_ι_zero, tensorLeftCopair_ι_one]

/-- Non-trivial infinitesimal object on `ModuleCat.of R (R × R)` for any commutative ring `R`. -/
@[expose]
noncomputable def moduleCatInfinitesimalObject (R : Type u) [CommRing R] :
    InfinitesimalObject (ModuleCat.{u} R) where
  obj := ModuleCat.of R (R × R)
  zero := moduleCatZero R
  counit := moduleCatCounit R
  mul := moduleCatMul R
  hasWidePushout _ := inferInstance
  coadd := moduleCatCoadd R
  zero_counit := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  mul_comm := ModuleCat.MonoidalCategory.tensor_ext fun p q ↦ by
    change (moduleCatMul R) ((β_ (ModuleCat.of R (R × R)) (ModuleCat.of R (R × R))).hom
      (p ⊗ₜ[R] q)) = (moduleCatMul R) (p ⊗ₜ[R] q)
    rw [ModuleCat.MonoidalCategory.braiding_hom_apply, moduleCatMul_tmul, moduleCatMul_tmul,
      mul_comm q.1 p.1, mul_comm q.2 p.2]
  mul_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun p q s ↦ by
    change (moduleCatMul R) (((moduleCatMul R) (p ⊗ₜ[R] q)) ⊗ₜ[R] s) =
      (moduleCatMul R) ((ModuleCat.of R (R × R) ◁ moduleCatMul R)
        ((α_ (ModuleCat.of R (R × R)) (ModuleCat.of R (R × R))
          (ModuleCat.of R (R × R))).hom ((p ⊗ₜ[R] q) ⊗ₜ[R] s)))
    rw [ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, moduleCatMul_tmul, moduleCatMul_tmul,
      moduleCatMul_tmul, moduleCatMul_tmul, mul_assoc, mul_assoc]
  mul_zero := ModuleCat.hom_ext (LinearMap.ext fun p ↦ by
    change (moduleCatMul R) ((ModuleCat.of R (R × R) ◁ moduleCatZero R)
      ((ρ_ (ModuleCat.of R (R × R))).inv p)) = (moduleCatZero R) ((moduleCatCounit R) p)
    rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, moduleCatZero_apply, moduleCatMul_tmul,
      moduleCatCounit_apply, moduleCatZero_apply, mul_one, mul_zero])
  zero_coadd := ModuleCat.hom_ext (LinearMap.ext fun r : R ↦ by
    change (moduleCatCoadd R) ((moduleCatZero R) r) = (pushoutPowerHead (moduleCatZero R) 2) r
    rw [moduleCatZero_apply, moduleCatCoadd_apply, moduleCat_ι_eq_head 2 0 r]
    have h0 : ((0 : R), (0 : R)) = (0 : R × R) := rfl
    rw [h0, map_zero, add_zero])
  coadd_coassoc := ModuleCat.hom_ext (LinearMap.ext fun p ↦ by
    set j₀ := pushoutPowerι (moduleCatZero R) 3 0
    set j₁ := pushoutPowerι (moduleCatZero R) 3 1
    set j₂ := pushoutPowerι (moduleCatZero R) 3 2
    change (pushoutAddLeft (moduleCatZero R) (moduleCatCoadd R) _) ((moduleCatCoadd R) p) =
      (pushoutAddRight (moduleCatZero R) (moduleCatCoadd R) _) ((moduleCatCoadd R) p)
    rw [moduleCatCoadd_apply, pushoutAddLeft_def, pushoutAddRight_def,
      moduleCat_pushoutCopair_add, moduleCat_pushoutCopair_add]
    change (pushoutCopair (moduleCatZero R) j₀ j₁ _) ((moduleCatCoadd R) p) + j₂ (0, p.2) =
      j₀ p + (pushoutCopair (moduleCatZero R) j₁ j₂ _) ((moduleCatCoadd R) (0, p.2))
    rw [moduleCatCoadd_apply, moduleCatCoadd_apply, moduleCat_pushoutCopair_add,
      moduleCat_pushoutCopair_add, add_assoc])
  coadd_cocomm := ModuleCat.hom_ext (LinearMap.ext fun p ↦ by
    change (pushoutSwap (moduleCatZero R)) ((moduleCatCoadd R) p) = (moduleCatCoadd R) p
    rw [moduleCatCoadd_apply, pushoutSwap_def, moduleCat_pushoutCopair_add]
    have hp : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero p.1).symm (zero_add p.2).symm
    conv_lhs =>
      arg 1; rw [hp, map_add, (moduleCat_ι_eq_head 2 1 p.1).trans
        (moduleCat_ι_eq_head 2 0 p.1).symm]
    conv_rhs => arg 1; rw [hp, map_add]
    abel)
  coadd_counit := ModuleCat.hom_ext (LinearMap.ext fun p ↦ by
    change (pushoutCopair (moduleCatZero R) (moduleCatCounit R ≫ moduleCatZero R)
      (𝟙 (ModuleCat.of R (R × R))) _) ((moduleCatCoadd R) p) = p
    rw [moduleCatCoadd_apply, moduleCat_pushoutCopair_add]
    exact Prod.ext (add_zero p.1) (zero_add p.2))
  mul_coadd := ModuleCat.MonoidalCategory.tensor_ext fun p q ↦ by
    set ι₀ := pushoutPowerι (moduleCatZero R) 2 0
    set ι₁ := pushoutPowerι (moduleCatZero R) 2 1
    change (tensorLeftCopair (moduleCatZero R) (ModuleCat.of R (R × R))
      (moduleCatMul R ≫ ι₀) (moduleCatMul R ≫ ι₁) _)
        ((ModuleCat.of R (R × R) ◁ moduleCatCoadd R) (p ⊗ₜ[R] q)) =
      (moduleCatCoadd R) ((moduleCatMul R) (p ⊗ₜ[R] q))
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, moduleCatCoadd_apply,
      moduleCat_tensorLeftCopair_tmul]
    change ι₀ ((moduleCatMul R) (p ⊗ₜ[R] q)) + ι₁ ((moduleCatMul R) (p ⊗ₜ[R] (0, q.2))) =
      (moduleCatCoadd R) ((moduleCatMul R) (p ⊗ₜ[R] q))
    rw [moduleCatMul_tmul, moduleCatMul_tmul, mul_zero, moduleCatCoadd_apply]
  isColimitCoeq := by
    set D := ModuleCat.of R (R × R)
    set ι₀ := pushoutPowerι (moduleCatZero R) 2 0
    set ι₁ := pushoutPowerι (moduleCatZero R) 2 1
    have hbasis : ∀ a b : R,
        (a, b) = a • ((1 : R), (0 : R)) + b • ((0 : R), (1 : R)) := fun _ _ ↦ by
      ext <;> simp
    set f₀ : D ⟶ D ⊗ D := ModuleCat.ofHom
      { toFun := fun p ↦ ((1 : R), (0 : R)) ⊗ₜ[R] p
        map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
        map_smul' := fun r p ↦ ((TensorProduct.smul_tmul r ((1 : R), (0 : R)) p).symm.trans
          (TensorProduct.smul_tmul' r ((1 : R), (0 : R)) p).symm) }
    set f₁ : D ⟶ D ⊗ D := ModuleCat.ofHom
      { toFun := fun p ↦ ((1 : R), (0 : R)) ⊗ₜ[R] (p.1, 0) + ((0 : R), (1 : R)) ⊗ₜ[R] (0, p.2)
        map_add' := fun p q ↦ by
          dsimp
          have h1 : (p.1 + q.1, (0 : R)) = (p.1, 0) + (q.1, 0) :=
            Prod.ext rfl (add_zero (0 : R)).symm
          have h2 : ((0 : R), p.2 + q.2) = (0, p.2) + (0, q.2) :=
            Prod.ext (add_zero (0 : R)).symm rfl
          rw [h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_add]; abel
        map_smul' := fun r p ↦ by
          dsimp
          have h1 : (r * p.1, (0 : R)) = r • (p.1, 0) := Prod.ext rfl (smul_zero r).symm
          have h2 : ((0 : R), r * p.2) = r • (0, p.2) := Prod.ext (smul_zero r).symm rfl
          rw [h1, h2, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
            ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_add] }
    have h01 : moduleCatZero R ≫ f₀ = moduleCatZero R ≫ f₁ := by
      refine ModuleCat.hom_ext (LinearMap.ext fun r : R ↦ ?_)
      change ((1 : R), (0 : R)) ⊗ₜ[R] (r, 0) =
        ((1 : R), (0 : R)) ⊗ₜ[R] (r, 0) + ((0 : R), (1 : R)) ⊗ₜ[R] ((0 : R), (0 : R))
      have hz : ((0 : R), (0 : R)) = (0 : R × R) := rfl
      rw [hz, TensorProduct.tmul_zero, add_zero]
    set sec : pushoutPower (moduleCatZero R) 2 ⟶ D ⊗ D :=
      pushoutCopair (moduleCatZero R) f₀ f₁ h01
    set t : D ⊗ D ⟶ D ⊗ 𝟙_ (ModuleCat.{u} R) :=
      ModuleCat.MonoidalCategory.tensorLift (fun p q : R × R ↦ ((0 : R), p.2) ⊗ₜ[R] q.1)
        (fun p₁ p₂ q ↦ by
          have h : ((0 : R), (p₁ + p₂).2) = (0, p₁.2) + (0, p₂.2) :=
            Prod.ext (add_zero (0 : R)).symm rfl
          rw [h, TensorProduct.add_tmul])
        (fun r p q ↦ by
          have h : ((0 : R), (r • p).2) = r • (0, p.2) := Prod.ext (smul_zero r).symm rfl
          rw [h, TensorProduct.smul_tmul'])
        (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _)
        (fun r p q ↦ (TensorProduct.smul_tmul r ((0 : R), p.2) q.1).symm.trans
          (TensorProduct.smul_tmul' r ((0 : R), p.2) q.1).symm)
    have hpair_colift : (D ◁ moduleCatZero R) ≫ (moduleCatCounit R ▷ D) ≫ (λ_ D).hom ≫ ι₀ =
        (D ◁ moduleCatZero R) ≫ moduleCatMul R ≫ ι₁ := by
      refine ModuleCat.MonoidalCategory.tensor_ext fun p (r : R) ↦ ?_
      change ι₀ ((λ_ D).hom ((moduleCatCounit R p) ⊗ₜ[R] (moduleCatZero R r))) =
        ι₁ ((moduleCatMul R) (p ⊗ₜ[R] (moduleCatZero R r)))
      rw [moduleCatCounit_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
        moduleCatZero_apply, moduleCatMul_tmul, mul_zero]
      have hsmul : p.1 • (r, (0 : R)) = (p.1 * r, 0) := Prod.ext rfl (smul_zero p.1)
      change ι₀ (p.1 • (r, (0 : R))) = ι₁ (p.1 * r, 0)
      rw [hsmul]
      exact (moduleCat_ι_eq_head 2 0 (p.1 * r)).trans (moduleCat_ι_eq_head 2 1 (p.1 * r)).symm
    set colift : D ⊗ D ⟶ pushoutPower (moduleCatZero R) 2 :=
      (D ◁ moduleCatCoadd R) ≫ tensorLeftCopair (moduleCatZero R) D
        ((moduleCatCounit R ▷ D) ≫ (λ_ D).hom ≫ ι₀) (moduleCatMul R ≫ ι₁) hpair_colift
    have hcolift : ∀ p q : R × R,
        colift (p ⊗ₜ[R] q) = ι₀ (p.1 * q.1, p.1 * q.2) + ι₁ (0, p.2 * q.2) := by
      intro p q
      change (tensorLeftCopair (moduleCatZero R) D
        ((moduleCatCounit R ▷ D) ≫ (λ_ D).hom ≫ ι₀) (moduleCatMul R ≫ ι₁) hpair_colift)
        ((D ◁ moduleCatCoadd R) (p ⊗ₜ[R] q)) = _
      rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, moduleCatCoadd_apply,
        moduleCat_tensorLeftCopair_tmul]
      congr 1
      change ι₁ ((moduleCatMul R) (p ⊗ₜ[R] (0, q.2))) = ι₁ (0, p.2 * q.2)
      rw [moduleCatMul_tmul, mul_zero]
    let isColimitSplit : ∀ {X Y Q : ModuleCat.{u} R} {f g : X ⟶ Y} {π : Y ⟶ Q}
        (hfg : f ≫ π = g ≫ π) (s' : Q ⟶ Y) (t' : Y ⟶ X),
        s' ≫ π = 𝟙 Q → t' ≫ f = 0 → π ≫ s' + t' ≫ g = 𝟙 Y →
        IsColimit (Cofork.ofπ π hfg) := fun {X Y Q f g π} hfg s' t' hs' ht' hsp ↦ by
      refine Cofork.IsColimit.mk _ (fun s ↦ s' ≫ s.π) (fun s ↦ ?_) (fun s m hm ↦ ?_)
      · have hπ : π ≫ s' = 𝟙 Y - t' ≫ g := eq_sub_of_add_eq hsp
        calc
          π ≫ s' ≫ s.π = (π ≫ s') ≫ s.π := (Category.assoc _ _ _).symm
          _ = (𝟙 Y - t' ≫ g) ≫ s.π := by rw [hπ]
          _ = s.π - t' ≫ (g ≫ s.π) := by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc]
          _ = s.π - t' ≫ (f ≫ s.π) := by rw [← s.condition]
          _ = s.π := by rw [← Category.assoc, ht', Limits.zero_comp, sub_zero]
      · dsimp at hm
        calc
          m = (s' ≫ π) ≫ m := by rw [hs', Category.id_comp]
          _ = s' ≫ s.π := by rw [Category.assoc, hm]
    intro _ _
    refine isColimitSplit _ sec t ?_ ?_ ?_
    · -- Step 1: Verify the section `sec ≫ colift = 𝟙 D(2)` on both pushout summands.
      apply pushoutCopair_hom_ext
      · rw [← Category.assoc, pushoutCopair_ι_zero, Category.comp_id]
        apply ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
        change colift (((1 : R), (0 : R)) ⊗ₜ[R] p) = ι₀ p
        rw [hcolift (1, 0) p, one_mul, one_mul, zero_mul]
        have hz : ((0 : R), (0 : R)) = (0 : R × R) := rfl
        rw [hz, map_zero, add_zero]
      · rw [← Category.assoc, pushoutCopair_ι_one, Category.comp_id]
        apply ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
        change colift (((1 : R), (0 : R)) ⊗ₜ[R] (p.1, 0) +
          ((0 : R), (1 : R)) ⊗ₜ[R] (0, p.2)) = ι₁ p
        rw [map_add, hcolift (1, 0) (p.1, 0), hcolift (0, 1) (0, p.2)]
        have hz : ((0 : R), (0 : R)) = (0 : R × R) := rfl
        simp only [one_mul, zero_mul, mul_zero, hz, map_zero, add_zero, zero_add]
        rw [(moduleCat_ι_eq_head 2 0 p.1).trans (moduleCat_ι_eq_head 2 1 p.1).symm, ← map_add]
        exact congrArg ι₁ (Prod.ext (add_zero p.1) (zero_add p.2))
    · -- Step 2: Verify `t ≫ ((counit ≫ zero) ⊗ₘ zero) = 0`.
      apply ModuleCat.MonoidalCategory.tensor_ext; intro p q
      change (((moduleCatCounit R ≫ moduleCatZero R) ⊗ₘ moduleCatZero R) (t (p ⊗ₜ[R] q))) = 0
      have ht : t (p ⊗ₜ[R] q) = ((0 : R), p.2) ⊗ₜ[R] q.1 :=
        ModuleCat.MonoidalCategory.tensorLift_tmul _ _ _ _ _ p q
      rw [ht, ModuleCat.MonoidalCategory.tensorHom_tmul]
      change (moduleCatZero R ((moduleCatCounit R) ((0 : R), p.2))) ⊗ₜ[R] (moduleCatZero R q.1) = 0
      have hz : (moduleCatZero R ((moduleCatCounit R) ((0 : R), p.2))) = (0 : R × R) := rfl
      rw [hz, TensorProduct.zero_tmul]
    · -- Step 3: Verify the homotopy identity `colift ≫ sec + t ≫ (D ◁ zero) = 𝟙 (D ⊗ D)`.
      apply ModuleCat.MonoidalCategory.tensor_ext; intro p q
      change sec (colift (p ⊗ₜ[R] q)) + (D ◁ moduleCatZero R) (t (p ⊗ₜ[R] q)) = p ⊗ₜ[R] q
      rw [hcolift p q, moduleCat_pushoutCopair_add]
      have ht : t (p ⊗ₜ[R] q) = ((0 : R), p.2) ⊗ₜ[R] q.1 :=
        ModuleCat.MonoidalCategory.tensorLift_tmul _ _ _ _ _ p q
      rw [ht, ModuleCat.MonoidalCategory.whiskerLeft_apply, moduleCatZero_apply]
      change ((1 : R), (0 : R)) ⊗ₜ[R] (p.1 * q.1, p.1 * q.2) +
          (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (0 : R)) +
            ((0 : R), (1 : R)) ⊗ₜ[R] (0, p.2 * q.2)) +
          ((0 : R), p.2) ⊗ₜ[R] (q.1, 0) = (p.1, p.2) ⊗ₜ[R] (q.1, q.2)
      have hz : ((0 : R), (0 : R)) = (0 : R × R) := rfl
      rw [hz, TensorProduct.tmul_zero, zero_add]
      conv_rhs => rw [hbasis p.1 p.2, hbasis q.1 q.2]
      rw [hbasis (p.1 * q.1) (p.1 * q.2), hbasis (0 : R) (p.2 * q.2),
        hbasis (0 : R) p.2, hbasis q.1 (0 : R)]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        smul_add, ← TensorProduct.smul_tmul', smul_smul, zero_smul, zero_add, add_zero]
      rw [mul_comm q.1 p.1, mul_comm q.1 p.2, mul_comm q.2 p.1, mul_comm q.2 p.2]
      abel

@[simp] theorem moduleCatInfinitesimalObject_obj (R : Type u) [CommRing R] :
    (moduleCatInfinitesimalObject R).obj = ModuleCat.of R (R × R) := rfl

@[simp] theorem moduleCatInfinitesimalObject_zero (R : Type u) [CommRing R] :
    (moduleCatInfinitesimalObject R).zero = moduleCatZero R := rfl

@[simp] theorem moduleCatInfinitesimalObject_counit (R : Type u) [CommRing R] :
    (moduleCatInfinitesimalObject R).counit = moduleCatCounit R := rfl

@[simp] theorem moduleCatInfinitesimalObject_mul (R : Type u) [CommRing R] :
    (moduleCatInfinitesimalObject R).mul = moduleCatMul R := rfl

@[simp] theorem moduleCatInfinitesimalObject_coadd (R : Type u) [CommRing R] :
    (moduleCatInfinitesimalObject R).coadd = moduleCatCoadd R := rfl

/-- Over any nontrivial commutative ring `R`, the zero section of
`moduleCatInfinitesimalObject R` is not an isomorphism. -/
theorem not_isIso_moduleCatInfinitesimalObject_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsIso (moduleCatInfinitesimalObject R).zero := by
  intro h
  have hinv := congrArg (fun f : ModuleCat.of R (R × R) ⟶ ModuleCat.of R (R × R) ↦
    (f ((0 : R), (1 : R))).2) (IsIso.inv_hom_id (moduleCatInfinitesimalObject R).zero)
  have h0 : ((inv (moduleCatInfinitesimalObject R).zero ≫
      (moduleCatInfinitesimalObject R).zero) ((0 : R), (1 : R))).2 = 0 := rfl
  have h1 : ((𝟙 (ModuleCat.of R (R × R))) ((0 : R), (1 : R))).2 = 1 := rfl
  exact zero_ne_one (h0.symm.trans (hinv.trans h1))

/-- Over any nontrivial commutative ring `R`, `counit ≫ zero` of
`moduleCatInfinitesimalObject R` is strictly idempotent (`counit ≫ zero ≠ 𝟙 _`). -/
theorem moduleCatInfinitesimalObject_counit_zero_ne_id (R : Type u) [CommRing R] [Nontrivial R] :
    (moduleCatInfinitesimalObject R).counit ≫ (moduleCatInfinitesimalObject R).zero ≠
      𝟙 (moduleCatInfinitesimalObject R).obj := by
  intro h
  have hp := congrArg (fun f : ModuleCat.of R (R × R) ⟶ ModuleCat.of R (R × R) ↦
    (f ((0 : R), (1 : R))).2) h
  have hl : ((moduleCatCounit R ≫ moduleCatZero R) ((0 : R), (1 : R))).2 = 0 := rfl
  have hr : ((𝟙 (ModuleCat.of R (R × R))) ((0 : R), (1 : R))).2 = 1 := rfl
  exact zero_ne_one (hl.symm.trans (hp.trans hr))

end ModuleCatExample

section TypeRigidity

private theorem types_pushout_jointly_surjective (D : InfinitesimalObject (Type u))
    (p : D.power 2) :
    (∃ x : D.obj, D.ι 2 0 x = p) ∨ (∃ y : D.obj, D.ι 2 1 y = p) := by
  let S : Type u := { q : D.power 2 // (∃ x : D.obj, D.ι 2 0 x = q) ∨
    (∃ y : D.obj, D.ι 2 1 y = q) }
  let inc : S ⟶ D.power 2 := TypeCat.ofHom Subtype.val
  let f₀ : D.obj ⟶ S := TypeCat.ofHom fun x ↦ ⟨D.ι 2 0 x, Or.inl ⟨x, rfl⟩⟩
  let f₁ : D.obj ⟶ S := TypeCat.ofHom fun y ↦ ⟨D.ι 2 1 y, Or.inr ⟨y, rfl⟩⟩
  have h01 : D.zero ≫ f₀ = D.zero ≫ f₁ := by
    refine ConcreteCategory.hom_ext _ _ (fun u ↦ Subtype.ext ?_)
    exact (ConcreteCategory.congr_hom (D.zero_ι 2 0) u).trans
      (ConcreteCategory.congr_hom (D.zero_ι 2 1) u).symm
  let g : D.power 2 ⟶ S := pushoutCopair D.zero f₀ f₁ h01
  have hgi : g ≫ inc = 𝟙 (D.power 2) := by
    apply pushoutCopair_hom_ext
    · rw [← Category.assoc, pushoutCopair_ι_zero, Category.comp_id]; rfl
    · rw [← Category.assoc, pushoutCopair_ι_one, Category.comp_id]; rfl
  have hp := ConcreteCategory.congr_hom hgi p
  change (g p).1 = p at hp
  rw [← hp]; exact (g p).2

/-- Every infinitesimal object in `Type u` has a subsingleton underlying type. -/
theorem subsingleton_of_infinitesimalObject_type (D : InfinitesimalObject (Type u)) :
    Subsingleton D.obj := by
  have : Subsingleton (𝟙_ (Type u)) := inferInstanceAs (Subsingleton PUnit.{u + 1})
  refine ⟨fun x y ↦ ?_⟩
  have hx : ∀ z : D.obj, z = D.zero PUnit.unit := by
    intro z
    rcases types_pushout_jointly_surjective D (D.coadd z) with ⟨a, ha⟩ | ⟨b, hb⟩
    · have hc := ConcreteCategory.congr_hom D.coadd_counit z
      change (pushoutCopair D.zero (D.counit ≫ D.zero) (𝟙 D.obj) _) (D.coadd z) = z at hc
      rw [← ha] at hc
      change (D.ι 2 0 ≫ pushoutCopair D.zero (D.counit ≫ D.zero) (𝟙 D.obj) _) a = z at hc
      rw [pushoutCopair_ι_zero] at hc
      have hu : D.counit a = PUnit.unit := Subsingleton.elim _ _
      change D.zero (D.counit a) = z at hc; rw [hu] at hc; exact hc.symm
    · have hc := ConcreteCategory.congr_hom (InfinitesimalObject.coadd_counit_right D) z
      change (pushoutCopair D.zero (𝟙 D.obj) (D.counit ≫ D.zero) _) (D.coadd z) = z at hc
      rw [← hb] at hc
      change (D.ι 2 1 ≫ pushoutCopair D.zero (𝟙 D.obj) (D.counit ≫ D.zero) _) b = z at hc
      rw [pushoutCopair_ι_one] at hc
      have hu : D.counit b = PUnit.unit := Subsingleton.elim _ _
      change D.zero (D.counit b) = z at hc; rw [hu] at hc; exact hc.symm
  exact (hx x).trans (hx y).symm

/-- For every infinitesimal object `D` in `Type u`, `D.zero` is an isomorphism. -/
theorem isIso_zero_of_infinitesimalObject_type (D : InfinitesimalObject (Type u)) :
    IsIso D.zero := by
  have : Subsingleton D.obj := subsingleton_of_infinitesimalObject_type D
  exact ⟨⟨D.counit, D.zero_counit, ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _⟩⟩

end TypeRigidity

end CategoryTheory
