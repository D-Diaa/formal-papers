/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Growth.CompleteSeries
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Trivial Monoid-Algebra Modules

This module defines the trivial `R[G]`-module `PaperLib.Algebra.Homology.TrivMod R G` for an
arbitrary semiring `R` and unital magma/monoid `G`, acting through the coefficient-sum augmentation
homomorphism `PaperLib.MonoidAlgebra.augmentationHom R G : R[G] →+* R`. All results are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.Homology.TrivMod`: wrapper structure carrying `val : R` with trivial
  `R[G]`-action.
* `PaperLib.Algebra.Homology.TrivMod.of`: canonical constructor from `R`.
* `PaperLib.Algebra.Homology.TrivMod.equivBase`: `R`-linear equivalence `TrivMod R G ≃ₗ[R] R`.
* `PaperLib.Algebra.Homology.TrivMod.augMap`: augmentation map `R[G] →ₗ[R[G]] TrivMod R G`.

## Main results

* `PaperLib.Algebra.Homology.TrivMod.of_val`, `PaperLib.Algebra.Homology.TrivMod.smul_base_val`,
  `PaperLib.Algebra.Homology.TrivMod.smul_val`, `PaperLib.Algebra.Homology.TrivMod.augMap_apply`:
  evaluation and scalar-action formulas.
* `PaperLib.Algebra.Homology.TrivMod.instAddCommMonoid`,
  `PaperLib.Algebra.Homology.TrivMod.instAddCommGroup`,
  `PaperLib.Algebra.Homology.TrivMod.instModuleBase`,
  `PaperLib.Algebra.Homology.TrivMod.instModule`,
  `PaperLib.Algebra.Homology.TrivMod.instIsScalarTower`,
  `PaperLib.Algebra.Homology.TrivMod.instProjectiveBase`: algebraic, scalar-tower, and
  base-projectivity instances.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  DOI `10.1007/978-1-4684-9327-6`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, DOI `10.1017/CBO9781139644136`.
-/

public section

namespace PaperLib.Algebra.Homology

universe u v

/-- The trivial `R[G]`-module with underlying scalar type `R`. -/
@[ext]
structure TrivMod (R : Type u) (G : Type v) : Type u where
  /-- The underlying scalar in `R`. -/
  val : R

namespace TrivMod

section AddCommMonoid

variable {R : Type u} {G : Type v}

/-- Additive commutative monoid structure on `TrivMod R G` inherited from `R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (TrivMod R G) where
  zero := ⟨0⟩
  add a b := ⟨a.1 + b.1⟩
  nsmul n a := ⟨n • a.1⟩
  add_assoc _ _ _ := TrivMod.ext (add_assoc _ _ _)
  zero_add _ := TrivMod.ext (zero_add _)
  add_zero _ := TrivMod.ext (add_zero _)
  add_comm _ _ := TrivMod.ext (add_comm _ _)
  nsmul_zero _ := TrivMod.ext (zero_nsmul _)
  nsmul_succ _ _ := TrivMod.ext (succ_nsmul _ _)

/-- Additive commutative group structure on `TrivMod R G` inherited from `R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (TrivMod R G) where
  __ := instAddCommMonoid
  neg a := ⟨-a.1⟩
  sub a b := ⟨a.1 - b.1⟩
  zsmul n a := ⟨n • a.1⟩
  neg_add_cancel _ := TrivMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TrivMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := TrivMod.ext (zero_zsmul _)
  zsmul_succ' _ _ := TrivMod.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TrivMod.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Construct an element of `TrivMod R G` from a scalar in `R`. -/
@[expose] def of (r : R) : TrivMod R G := ⟨r⟩

/-- Underlying scalar of `TrivMod.of r`. -/
@[simp] theorem of_val (r : R) : (of (G := G) r).val = r := rfl

end AddCommMonoid

section BaseAction

variable {R : Type u} {G : Type v} [Semiring R]

/-- Base `R`-module structure on `TrivMod R G` acting by left scalar multiplication on `R`. -/
instance instModuleBase : Module R (TrivMod R G) where
  smul r a := ⟨r • a.1⟩
  one_smul _ := TrivMod.ext (one_smul R _)
  mul_smul _ _ _ := TrivMod.ext (mul_smul _ _ _)
  smul_zero _ := TrivMod.ext (smul_zero _)
  smul_add _ _ _ := TrivMod.ext (smul_add _ _ _)
  add_smul _ _ _ := TrivMod.ext (add_smul _ _ _)
  zero_smul _ := TrivMod.ext (zero_smul R _)

/-- Base scalar action formula on `TrivMod R G`. -/
@[simp] theorem smul_base_val (r : R) (a : TrivMod R G) : (r • a).val = r * a.val := rfl

/-- `R`-linear equivalence `TrivMod R G ≃ₗ[R] R`. -/
@[expose] def equivBase : TrivMod R G ≃ₗ[R] R where
  toFun := TrivMod.val
  invFun := of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `TrivMod R G` is projective as an `R`-module whenever `R` is a ring. -/
instance instProjectiveBase {R' : Type u} [Ring R'] :
    Module.Projective R' (TrivMod R' G) :=
  Module.Projective.of_equiv (equivBase (R := R') (G := G)).symm

end BaseAction

section MonoidAction

variable {R : Type u} {G : Type v} [Semiring R] [Monoid G]

/-- Trivial `MonoidAlgebra R G`-module structure on `TrivMod R G` acting through the
augmentation homomorphism `PaperLib.MonoidAlgebra.augmentationHom R G`. -/
noncomputable instance instModule : Module (MonoidAlgebra R G) (TrivMod R G) where
  smul r a := ⟨PaperLib.MonoidAlgebra.augmentationHom R G r * a.1⟩
  one_smul _ := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R G 1 * _ = _; simp
  mul_smul _ _ _ := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R G (_ * _) * _ =
      PaperLib.MonoidAlgebra.augmentationHom R G _ *
        (PaperLib.MonoidAlgebra.augmentationHom R G _ * _)
    simp [mul_assoc]
  smul_zero _ := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R G _ * 0 = 0; simp
  smul_add _ _ _ := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R G _ * (_ + _) =
      PaperLib.MonoidAlgebra.augmentationHom R G _ * _ +
        PaperLib.MonoidAlgebra.augmentationHom R G _ * _
    simp [mul_add]
  add_smul _ _ _ := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R G (_ + _) * _ =
      PaperLib.MonoidAlgebra.augmentationHom R G _ * _ +
        PaperLib.MonoidAlgebra.augmentationHom R G _ * _
    simp [add_mul]
  zero_smul _ := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R G 0 * _ = 0; simp

/-- Action formula on `TrivMod R G` for `MonoidAlgebra R G`. -/
@[simp] theorem smul_val (r : MonoidAlgebra R G) (a : TrivMod R G) :
    (r • a).val = PaperLib.MonoidAlgebra.augmentationHom R G r * a.val := rfl

/-- Compatibility of `R`-scalar multiplication with the `MonoidAlgebra R G`-action on
`TrivMod R G`. -/
instance instIsScalarTower {R' : Type u} [CommSemiring R'] {G' : Type v} [Monoid G'] :
    IsScalarTower R' (MonoidAlgebra R' G') (TrivMod R' G') where
  smul_assoc c r a := TrivMod.ext <| by
    change PaperLib.MonoidAlgebra.augmentationHom R' G' (c • r) * a.1 =
      c • (PaperLib.MonoidAlgebra.augmentationHom R' G' r * a.1)
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ =>
      simp only [smul_add, map_add, add_mul, smul_eq_mul] at h₁ h₂ ⊢
      rw [h₁, h₂, mul_add]
    | single g b =>
      rw [MonoidAlgebra.smul_single, PaperLib.MonoidAlgebra.augmentationHom_single,
        PaperLib.MonoidAlgebra.augmentationHom_single, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The augmentation map `R[G] →ₗ[R[G]] TrivMod R G`. -/
@[expose] noncomputable def augMap : MonoidAlgebra R G →ₗ[MonoidAlgebra R G] TrivMod R G where
  toFun r := of (PaperLib.MonoidAlgebra.augmentationHom R G r)
  map_add' r s := TrivMod.ext (map_add _ r s)
  map_smul' r s := TrivMod.ext (map_mul _ r s)

/-- Evaluation of `augMap`. -/
@[simp] theorem augMap_apply (r : MonoidAlgebra R G) :
    augMap r = of (PaperLib.MonoidAlgebra.augmentationHom R G r) := rfl

end MonoidAction

section Witness

example :
    let m : TrivMod ℤ (Multiplicative ℤ) := TrivMod.of 3
    MonoidAlgebra.single (Multiplicative.ofAdd (5 : ℤ)) (2 : ℤ) • m = TrivMod.of 6 := by
  intro m
  ext
  simp [m]

end Witness

end TrivMod

end PaperLib.Algebra.Homology
