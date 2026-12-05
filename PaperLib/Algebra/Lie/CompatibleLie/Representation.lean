module

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology

import Mathlib.Tactic.Abel

/-!
# Canonical Representations and Lie-Module Wrappers for Compatible Lie Algebras

This module defines the trivial, adjoint, and switched compatible Lie algebra representations,
establishes the mixed representation commutator identity, and provides the type wrappers
`FirstMod`, `SecondMod`, and `SumMod` equipping a compatible representation with `LieModule`
structures over `FirstLie L`, `SecondLie L`, and `LinearCombLie R L 1 1`.

## Main declarations

* `CompatibleLie.CompatibleLieModule.trivial`: the trivial compatible representation on any
  `R`-module.
* `CompatibleLie.CompatibleLieModule.adjoint`: the adjoint representation of a compatible Lie
  algebra on itself.
* `CompatibleLie.CompatibleLieModule.switched`: bracket-swapped representation of `Switched L`.
* `CompatibleLie.CompatibleLieModule.act₁_bracket₂_add_act₂_bracket₁`: mixed representation
  commutator identity.
* `CompatibleLie.CompatibleLieModule.FirstMod`, `CompatibleLie.CompatibleLieModule.SecondMod`,
  `CompatibleLie.CompatibleLieModule.SumMod`: Lie-module wrappers over `FirstLie L`,
  `SecondLie L`, and `LinearCombLie R L 1 1`, with canonical `R`-linear equivalences to `M`.
-/

public section

universe u v w

namespace CompatibleLie

open scoped CompatibleLie

section RepresentationsAndModules

variable (R : Type u) (L : Type v) (M : Type w) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup M] [Module R M]

namespace CompatibleLieModule

/-- The trivial representation of a compatible Lie algebra `L` on an `R`-module `M`. -/
@[expose]
def trivial : CompatibleLieModule R L M where
  act₁ := 0
  act₂ := 0
  act₁_bracket₁ _ _ _ := by simp
  act₂_bracket₂ _ _ _ := by simp
  act_add_bracket _ _ _ := by simp

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem trivial_act₁ (x : L) (m : M) : (trivial R L M).act₁ x m = 0 := rfl

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem trivial_act₂ (x : L) (m : M) : (trivial R L M).act₂ x m = 0 := rfl

/-- The adjoint representation of a compatible Lie algebra `L` on itself. -/
def adjoint : CompatibleLieModule R L L where
  act₁ :=
    { toFun := fun x ↦
        { toFun := fun m ↦ ⁅x, m⁆₁
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun r m ↦ CompatibleLieAlgebra.bracket₁_smul r x m }
      map_add' := fun _ _ ↦ by ext m; simp
      map_smul' := fun r x ↦ by ext m; simp }
  act₂ :=
    { toFun := fun x ↦
        { toFun := fun m ↦ ⁅x, m⁆₂
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun r m ↦ CompatibleLieAlgebra.bracket₂_smul r x m }
      map_add' := fun _ _ ↦ by ext m; simp
      map_smul' := fun r x ↦ by ext m; simp }
  act₁_bracket₁ x y m := by
    change ⁅⁅x, y⁆₁, m⁆₁ = ⁅x, ⁅y, m⁆₁⁆₁ - ⁅y, ⁅x, m⁆₁⁆₁
    exact eq_sub_of_add_eq (CompatibleLieRing.leibniz₁ x y m).symm
  act₂_bracket₂ x y m := by
    change ⁅⁅x, y⁆₂, m⁆₂ = ⁅x, ⁅y, m⁆₂⁆₂ - ⁅y, ⁅x, m⁆₂⁆₂
    exact eq_sub_of_add_eq (CompatibleLieRing.leibniz₂ x y m).symm
  act_add_bracket x y m := by
    change ⁅⁅x, y⁆₁ + ⁅x, y⁆₂, m⁆₁ + ⁅⁅x, y⁆₁ + ⁅x, y⁆₂, m⁆₂ =
      (⁅x, ⁅y, m⁆₁ + ⁅y, m⁆₂⁆₁ + ⁅x, ⁅y, m⁆₁ + ⁅y, m⁆₂⁆₂) -
      (⁅y, ⁅x, m⁆₁ + ⁅x, m⁆₂⁆₁ + ⁅y, ⁅x, m⁆₁ + ⁅x, m⁆₂⁆₂)
    have hmix := CompatibleLieRing.mixed_jacobi x y m
    have h1 : (⁅x, ⁅y, m⁆₁⁆₁ : L) = ⁅⁅x, y⁆₁, m⁆₁ + ⁅y, ⁅x, m⁆₁⁆₁ :=
      CompatibleLieRing.leibniz₁ x y m
    have h2 : (⁅x, ⁅y, m⁆₂⁆₂ : L) = ⁅⁅x, y⁆₂, m⁆₂ + ⁅y, ⁅x, m⁆₂⁆₂ :=
      CompatibleLieRing.leibniz₂ x y m
    have h5 : (⁅⁅y, m⁆₁, x⁆₂ : L) = -⁅x, ⁅y, m⁆₁⁆₂ := CompatibleLieAlgebra.bracket₂_skew _ _
    have h6 : (⁅⁅y, m⁆₂, x⁆₁ : L) = -⁅x, ⁅y, m⁆₂⁆₁ := CompatibleLieAlgebra.bracket₁_skew _ _
    have h7 : (⁅⁅m, x⁆₁, y⁆₂ : L) = ⁅y, ⁅x, m⁆₁⁆₂ := by
      rw [CompatibleLieAlgebra.bracket₁_skew m x, map_neg, AddMonoidHom.neg_apply,
        CompatibleLieAlgebra.bracket₂_skew _ y, neg_neg]
    have h8 : (⁅⁅m, x⁆₂, y⁆₁ : L) = ⁅y, ⁅x, m⁆₂⁆₁ := by
      rw [CompatibleLieAlgebra.bracket₂_skew m x, map_neg, AddMonoidHom.neg_apply,
        CompatibleLieAlgebra.bracket₁_skew _ y, neg_neg]
    have hm : (⁅⁅x, y⁆₁, m⁆₂ : L) + ⁅⁅x, y⁆₂, m⁆₁ =
        (⁅x, ⁅y, m⁆₂⁆₁ + ⁅x, ⁅y, m⁆₁⁆₂) - (⁅y, ⁅x, m⁆₂⁆₁ + ⁅y, ⁅x, m⁆₁⁆₂) := by
      rw [h5, h6, h7, h8] at hmix
      calc
        (⁅⁅x, y⁆₁, m⁆₂ : L) + ⁅⁅x, y⁆₂, m⁆₁
          = (⁅⁅x, y⁆₁, m⁆₂ + ⁅⁅x, y⁆₂, m⁆₁) -
              (⁅⁅x, y⁆₁, m⁆₂ + -⁅x, ⁅y, m⁆₁⁆₂ + ⁅y, ⁅x, m⁆₁⁆₂ +
               ⁅⁅x, y⁆₂, m⁆₁ + -⁅x, ⁅y, m⁆₂⁆₁ + ⁅y, ⁅x, m⁆₂⁆₁) := by
            rw [hmix, sub_zero]
        _ = (⁅x, ⁅y, m⁆₂⁆₁ + ⁅x, ⁅y, m⁆₁⁆₂) - (⁅y, ⁅x, m⁆₂⁆₁ + ⁅y, ⁅x, m⁆₁⁆₂) := by abel
    simp only [map_add, AddMonoidHom.add_apply]
    calc
      (⁅⁅x, y⁆₁, m⁆₁ + ⁅⁅x, y⁆₂, m⁆₁) + (⁅⁅x, y⁆₁, m⁆₂ + ⁅⁅x, y⁆₂, m⁆₂)
        = (⁅⁅x, y⁆₁, m⁆₁ + ⁅⁅x, y⁆₂, m⁆₂) + (⁅⁅x, y⁆₁, m⁆₂ + ⁅⁅x, y⁆₂, m⁆₁) := by abel
      _ = ((⁅x, ⁅y, m⁆₁⁆₁ - ⁅y, ⁅x, m⁆₁⁆₁) + (⁅x, ⁅y, m⁆₂⁆₂ - ⁅y, ⁅x, m⁆₂⁆₂)) +
            ((⁅x, ⁅y, m⁆₂⁆₁ + ⁅x, ⁅y, m⁆₁⁆₂) - (⁅y, ⁅x, m⁆₂⁆₁ + ⁅y, ⁅x, m⁆₁⁆₂)) := by
          rw [h1, h2, hm]; abel
      _ = (⁅x, ⁅y, m⁆₁⁆₁ + ⁅x, ⁅y, m⁆₂⁆₁ + (⁅x, ⁅y, m⁆₁⁆₂ + ⁅x, ⁅y, m⁆₂⁆₂)) -
            (⁅y, ⁅x, m⁆₁⁆₁ + ⁅y, ⁅x, m⁆₂⁆₁ + (⁅y, ⁅x, m⁆₁⁆₂ + ⁅y, ⁅x, m⁆₂⁆₂)) := by abel

variable {R L M}

/-- Swap the two actions of a `CompatibleLieModule R L M` to obtain a representation of
`CompatibleLieAlgebra.Switched L`. -/
def switched (ρ : CompatibleLieModule R L M) :
    CompatibleLieModule R (CompatibleLieAlgebra.Switched L) M where
  act₁ :=
    { toFun := fun x ↦ ρ.act₂ x.val
      map_add' := fun _ _ ↦ map_add ρ.act₂ _ _
      map_smul' := fun r x ↦ map_smul ρ.act₂ r x.val }
  act₂ :=
    { toFun := fun x ↦ ρ.act₁ x.val
      map_add' := fun _ _ ↦ map_add ρ.act₁ _ _
      map_smul' := fun r x ↦ map_smul ρ.act₁ r x.val }
  act₁_bracket₁ x y m := ρ.act₂_bracket₂ x.val y.val m
  act₂_bracket₂ x y m := ρ.act₁_bracket₁ x.val y.val m
  act_add_bracket x y m := by
    have h := ρ.act_add_bracket x.val y.val m
    change (ρ.act₂ + ρ.act₁) (⁅x.val, y.val⁆₂ + ⁅x.val, y.val⁆₁) m =
      (ρ.act₂ + ρ.act₁) x.val ((ρ.act₂ + ρ.act₁) y.val m) -
        (ρ.act₂ + ρ.act₁) y.val ((ρ.act₂ + ρ.act₁) x.val m)
    simpa [add_comm] using h

omit [CompatibleLieAlgebra R L] in
/-- Mixed representation identity obtained by expanding `act_add_bracket`. -/
theorem act₁_bracket₂_add_act₂_bracket₁ (ρ : CompatibleLieModule R L M) (x y : L) (m : M) :
    ρ.act₁ ⁅x, y⁆₂ m + ρ.act₂ ⁅x, y⁆₁ m =
      (ρ.act₁ x (ρ.act₂ y m) - ρ.act₂ y (ρ.act₁ x m)) +
      (ρ.act₂ x (ρ.act₁ y m) - ρ.act₁ y (ρ.act₂ x m)) := by
  have h := ρ.act_add_bracket x y m
  simp only [LinearMap.add_apply, map_add] at h
  have hcancel :
      (ρ.act₁ x (ρ.act₁ y m) - ρ.act₁ y (ρ.act₁ x m) +
        (ρ.act₂ x (ρ.act₂ y m) - ρ.act₂ y (ρ.act₂ x m))) +
      (ρ.act₁ ⁅x, y⁆₂ m + ρ.act₂ ⁅x, y⁆₁ m) =
      (ρ.act₁ x (ρ.act₁ y m) - ρ.act₁ y (ρ.act₁ x m) +
        (ρ.act₂ x (ρ.act₂ y m) - ρ.act₂ y (ρ.act₂ x m))) +
      ((ρ.act₁ x (ρ.act₂ y m) - ρ.act₂ y (ρ.act₁ x m)) +
        (ρ.act₂ x (ρ.act₁ y m) - ρ.act₁ y (ρ.act₂ x m))) := by
    calc
      _ = (ρ.act₁ ⁅x, y⁆₁ m + ρ.act₁ ⁅x, y⁆₂ m) + (ρ.act₂ ⁅x, y⁆₁ m + ρ.act₂ ⁅x, y⁆₂ m) := by
          rw [ρ.act₁_bracket₁ x y m, ρ.act₂_bracket₂ x y m]; abel
      _ = (ρ.act₁ x (ρ.act₁ y m) + ρ.act₂ x (ρ.act₁ y m) +
            (ρ.act₁ x (ρ.act₂ y m) + ρ.act₂ x (ρ.act₂ y m))) -
            (ρ.act₁ y (ρ.act₁ x m) + ρ.act₂ y (ρ.act₁ x m) +
              (ρ.act₁ y (ρ.act₂ x m) + ρ.act₂ y (ρ.act₂ x m))) := by rw [← h]; abel
      _ = _ := by abel
  exact add_left_cancel hcancel

/-- Type wrapper equipping `M` with the `LieModule` structure of `ρ.act₁` over `FirstLie L`. -/
@[ext]
structure FirstMod (_ρ : CompatibleLieModule R L M) where
  /-- Underlying module element. -/
  val : M

/-- Type wrapper equipping `M` with the `LieModule` structure of `ρ.act₂` over `SecondLie L`. -/
@[ext]
structure SecondMod (_ρ : CompatibleLieModule R L M) where
  /-- Underlying module element. -/
  val : M

/-- Type wrapper equipping `M` with the `LieModule` structure of `ρ.act₁ + ρ.act₂` over
`LinearCombLie R L 1 1`. -/
@[ext]
structure SumMod (_ρ : CompatibleLieModule R L M) where
  /-- Underlying module element. -/
  val : M

namespace FirstMod

variable (ρ : CompatibleLieModule R L M)

instance : AddCommGroup (FirstMod ρ) where
  add a b := ⟨a.val + b.val⟩; zero := ⟨0⟩; neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (FirstMod ρ) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : LieRingModule (CompatibleLieAlgebra.FirstLie L) (FirstMod ρ) where
  bracket x m := ⟨ρ.act₁ x.val m.val⟩
  add_lie x y m := by ext; change ρ.act₁ (x.val + y.val) m.val = _; rw [map_add]; rfl
  lie_add x m n := by ext; change ρ.act₁ x.val (m.val + n.val) = _; rw [map_add]; rfl
  leibniz_lie x y m := by
    ext
    change ρ.act₁ x.val (ρ.act₁ y.val m.val) =
      ρ.act₁ ⁅x.val, y.val⁆₁ m.val + ρ.act₁ y.val (ρ.act₁ x.val m.val)
    rw [ρ.act₁_bracket₁]; abel

instance : LieModule R (CompatibleLieAlgebra.FirstLie L) (FirstMod ρ) where
  smul_lie r x m := by ext; change ρ.act₁ (r • x.val) m.val = r • ρ.act₁ x.val m.val; simp
  lie_smul r x m := by ext; change ρ.act₁ x.val (r • m.val) = r • ρ.act₁ x.val m.val; simp

/-- Canonical `R`-linear equivalence `FirstMod ρ ≃ₗ[R] M`. -/
@[expose]
def linearEquiv : FirstMod ρ ≃ₗ[R] M where
  toFun := FirstMod.val; invFun := FirstMod.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (m : FirstMod ρ) : linearEquiv ρ m = m.val := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_symm_apply (m : M) : (linearEquiv ρ).symm m = ⟨m⟩ := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem bracket_val (x : CompatibleLieAlgebra.FirstLie L) (m : FirstMod ρ) :
    (⁅x, m⁆ : FirstMod ρ).val = ρ.act₁ x.val m.val := rfl

end FirstMod

namespace SecondMod

variable (ρ : CompatibleLieModule R L M)

instance : AddCommGroup (SecondMod ρ) where
  add a b := ⟨a.val + b.val⟩; zero := ⟨0⟩; neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (SecondMod ρ) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : LieRingModule (CompatibleLieAlgebra.SecondLie L) (SecondMod ρ) where
  bracket x m := ⟨ρ.act₂ x.val m.val⟩
  add_lie x y m := by ext; change ρ.act₂ (x.val + y.val) m.val = _; rw [map_add]; rfl
  lie_add x m n := by ext; change ρ.act₂ x.val (m.val + n.val) = _; rw [map_add]; rfl
  leibniz_lie x y m := by
    ext
    change ρ.act₂ x.val (ρ.act₂ y.val m.val) =
      ρ.act₂ ⁅x.val, y.val⁆₂ m.val + ρ.act₂ y.val (ρ.act₂ x.val m.val)
    rw [ρ.act₂_bracket₂]; abel

instance : LieModule R (CompatibleLieAlgebra.SecondLie L) (SecondMod ρ) where
  smul_lie r x m := by ext; change ρ.act₂ (r • x.val) m.val = r • ρ.act₂ x.val m.val; simp
  lie_smul r x m := by ext; change ρ.act₂ x.val (r • m.val) = r • ρ.act₂ x.val m.val; simp

/-- Canonical `R`-linear equivalence `SecondMod ρ ≃ₗ[R] M`. -/
@[expose]
def linearEquiv : SecondMod ρ ≃ₗ[R] M where
  toFun := SecondMod.val; invFun := SecondMod.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (m : SecondMod ρ) : linearEquiv ρ m = m.val := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_symm_apply (m : M) : (linearEquiv ρ).symm m = ⟨m⟩ := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem bracket_val (x : CompatibleLieAlgebra.SecondLie L) (m : SecondMod ρ) :
    (⁅x, m⁆ : SecondMod ρ).val = ρ.act₂ x.val m.val := rfl

end SecondMod

namespace SumMod

variable (ρ : CompatibleLieModule R L M)

instance : AddCommGroup (SumMod ρ) where
  add a b := ⟨a.val + b.val⟩; zero := ⟨0⟩; neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (SumMod ρ) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

instance : LieRingModule (CompatibleLieAlgebra.LinearCombLie R L 1 1) (SumMod ρ) where
  bracket x m := ⟨(ρ.act₁ + ρ.act₂) x.val m.val⟩
  add_lie x y m := by
    ext
    change (ρ.act₁ + ρ.act₂) (x.val + y.val) m.val =
      (ρ.act₁ + ρ.act₂) x.val m.val + (ρ.act₁ + ρ.act₂) y.val m.val
    rw [map_add, LinearMap.add_apply]
  lie_add x m n := by
    ext
    change (ρ.act₁ + ρ.act₂) x.val (m.val + n.val) =
      (ρ.act₁ + ρ.act₂) x.val m.val + (ρ.act₁ + ρ.act₂) x.val n.val
    rw [map_add]
  leibniz_lie x y m := by
    ext
    change (ρ.act₁ + ρ.act₂) x.val ((ρ.act₁ + ρ.act₂) y.val m.val) =
      (ρ.act₁ + ρ.act₂) ((1 : R) • ⁅x.val, y.val⁆₁ + (1 : R) • ⁅x.val, y.val⁆₂) m.val +
      (ρ.act₁ + ρ.act₂) y.val ((ρ.act₁ + ρ.act₂) x.val m.val)
    simp only [one_smul]
    rw [ρ.act_add_bracket]; abel

instance : LieModule R (CompatibleLieAlgebra.LinearCombLie R L 1 1) (SumMod ρ) where
  smul_lie r x m := by
    ext; change (ρ.act₁ + ρ.act₂) (r • x.val) m.val = r • (ρ.act₁ + ρ.act₂) x.val m.val; simp
  lie_smul r x m := by
    ext; change (ρ.act₁ + ρ.act₂) x.val (r • m.val) = r • (ρ.act₁ + ρ.act₂) x.val m.val; simp

/-- Canonical `R`-linear equivalence `SumMod ρ ≃ₗ[R] M`. -/
@[expose]
def linearEquiv : SumMod ρ ≃ₗ[R] M where
  toFun := SumMod.val; invFun := SumMod.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_apply (m : SumMod ρ) : linearEquiv ρ m = m.val := rfl

omit [CompatibleLieAlgebra R L] in
@[simp] theorem linearEquiv_symm_apply (m : M) : (linearEquiv ρ).symm m = ⟨m⟩ := rfl

@[simp] theorem bracket_val (x : CompatibleLieAlgebra.LinearCombLie R L 1 1) (m : SumMod ρ) :
    (⁅x, m⁆ : SumMod ρ).val = ρ.act₁ x.val m.val + ρ.act₂ x.val m.val := rfl

end SumMod

end CompatibleLieModule

end RepresentationsAndModules

end CompatibleLie

end
