module

public import PaperLib.Algebra.NonAssociative.A3Associative.Coalgebra

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $A_3$-Associative Yang-Baxter Equation and Triangular $A_3$-Associative Bialgebras

This module formalizes the $A_3$-associative Yang-Baxter operator `aybeBilin` and `aybeOp`,
solutions `IsA3YangBaxterSolution` and skew-symmetric tensors `IsSkewSymmetricTensor`, the
coboundary comultiplication `coboundaryComul r x = (id ⊗ L(x) - R(x) ⊗ id)(r)`, exact necessary
and sufficient conditions for `(A, coboundaryComul r)` to form an $A_3$-associative coalgebra and
bialgebra over an admissible $A_3$-associative algebra `A`, triangular $A_3$-associative
bialgebras `IsTriangularBialgebra`, and concrete positive and negative witnesses on
`NonAbelianLie2D ℚ` and `AdmissibleEx213 ℚ`.

## Main declarations

- Yang-Baxter operator and skew-symmetric tensors: `PaperLib.A3Associative.aybeBilin`,
  `PaperLib.A3Associative.aybeBilin_def`, `PaperLib.A3Associative.aybeBilin_tmul_tmul`,
  `PaperLib.A3Associative.aybeOp`, `PaperLib.A3Associative.aybeOp_def`,
  `PaperLib.A3Associative.aybeOp_apply`, `PaperLib.A3Associative.aybeOp_zero`,
  `PaperLib.A3Associative.aybeOp_tmul`, `PaperLib.A3Associative.aybeOp_add`,
  `PaperLib.A3Associative.aybeOp_smul`, `PaperLib.A3Associative.IsA3YangBaxterSolution`,
  `PaperLib.A3Associative.isA3YangBaxterSolution_def`,
  `PaperLib.A3Associative.isA3YangBaxterSolution_iff`,
  `PaperLib.A3Associative.isA3YangBaxterSolution_zero`,
  `PaperLib.A3Associative.IsSkewSymmetricTensor`,
  `PaperLib.A3Associative.isSkewSymmetricTensor_def`,
  `PaperLib.A3Associative.isSkewSymmetricTensor_iff`,
  `PaperLib.A3Associative.isSkewSymmetricTensor_zero`,
  `PaperLib.A3Associative.isSkewSymmetricTensor_iff_comm_eq_neg`,
  `PaperLib.A3Associative.isSkewSymmetricTensor_tmul_sub`,
  `PaperLib.A3Associative.IsSkewSymmetricTensor.add`,
  `PaperLib.A3Associative.IsSkewSymmetricTensor.smul`.
- Coboundary comultiplication and coalgebra criterion: `PaperLib.A3Associative.coboundaryComul`,
  `PaperLib.A3Associative.coboundaryComul_def`, `PaperLib.A3Associative.coboundaryComul_apply`,
  `PaperLib.A3Associative.coboundaryComul_apply_tmul`,
  `PaperLib.A3Associative.coboundaryComul_zero`, `PaperLib.A3Associative.coboundaryComul_add`,
  `PaperLib.A3Associative.coboundaryComul_smul`, `PaperLib.A3Associative.coboundaryCoalgSymmDefect`,
  `PaperLib.A3Associative.coboundaryCoalgSymmDefect_def`,
  `PaperLib.A3Associative.coboundaryCoalgSymmDefect_zero`,
  `PaperLib.A3Associative.coboundaryCoalgSymmDefect_eq_zero_of_isSkewSymmetric`,
  `PaperLib.A3Associative.isCoalgebra_coboundaryComul_iff`,
  `PaperLib.A3Associative.IsA3YangBaxterSolution.isCoalgebra_coboundaryComul`.
- Bialgebra criterion and triangular bialgebras: `PaperLib.A3Associative.coboundaryCompat1Op`,
  `PaperLib.A3Associative.coboundaryCompat1Op_def`, `PaperLib.A3Associative.coboundaryCompat2Op`,
  `PaperLib.A3Associative.coboundaryCompat2Op_def`,
  `PaperLib.A3Associative.isBialgebraCompat1_coboundaryComul_iff`,
  `PaperLib.A3Associative.isBialgebraCompat2_coboundaryComul_iff`,
  `PaperLib.A3Associative.isBialgebraCompat1_coboundaryComul_of_isSkewSymmetric`,
  `PaperLib.A3Associative.isBialgebraCompat2_coboundaryComul_of_isSkewSymmetric`,
  `PaperLib.A3Associative.IsA3YangBaxterSolution.isBialgebra_coboundaryComul`,
  `PaperLib.A3Associative.IsTriangularBialgebra`,
  `PaperLib.A3Associative.isTriangularBialgebra_def`,
  `PaperLib.A3Associative.isTriangularBialgebra_iff`,
  `PaperLib.A3Associative.IsTriangularBialgebra.isA3Associative`,
  `PaperLib.A3Associative.IsTriangularBialgebra.isAntiFlexible`,
  `PaperLib.A3Associative.IsTriangularBialgebra.isSkewSymmetric`,
  `PaperLib.A3Associative.IsTriangularBialgebra.isA3YangBaxterSolution`,
  `PaperLib.A3Associative.IsTriangularBialgebra.isBialgebra`.
- Concrete witnesses: `PaperLib.A3Associative.nonAbelianLie2DRMatrix`,
  `PaperLib.A3Associative.nonAbelianLie2DRMatrix_def`,
  `PaperLib.A3Associative.nonAbelianLie2D_rMatrix_isTriangular`,
  `PaperLib.A3Associative.admissibleEx213RMatrix`,
  `PaperLib.A3Associative.admissibleEx213RMatrix_def`,
  `PaperLib.A3Associative.admissibleEx213_rMatrix_not_yangBaxter`.
-/

public section

open scoped TensorProduct

namespace PaperLib.A3Associative

/-! ### 1. $A_3$-Associative Yang-Baxter Operator and Skew-Symmetric Tensors -/

section SkewTensor
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- A 2-tensor `r : A ⊗[R] A` is *skew-symmetric* if `r + τ(r) = 0`, where
`τ = TensorProduct.comm R A A`. -/
@[expose] def IsSkewSymmetricTensor (r : A ⊗[R] A) : Prop :=
  r + TensorProduct.comm R A A r = 0

/-- Definitional formula for `A3Associative.IsSkewSymmetricTensor`. -/
theorem isSkewSymmetricTensor_def (r : A ⊗[R] A) :
    IsSkewSymmetricTensor r = (r + TensorProduct.comm R A A r = 0) := rfl

@[simp, grind =] theorem isSkewSymmetricTensor_iff (r : A ⊗[R] A) :
    IsSkewSymmetricTensor r ↔ r + TensorProduct.comm R A A r = 0 := Iff.rfl

/-- The zero 2-tensor is skew-symmetric. -/
theorem isSkewSymmetricTensor_zero : IsSkewSymmetricTensor (0 : A ⊗[R] A) := by
  simp

/-- Skew-symmetric tensors are closed under addition. -/
theorem IsSkewSymmetricTensor.add {r s : A ⊗[R] A} (hr : IsSkewSymmetricTensor r)
    (hs : IsSkewSymmetricTensor s) : IsSkewSymmetricTensor (r + s) := by
  rw [isSkewSymmetricTensor_iff] at hr hs ⊢
  calc
    r + s + TensorProduct.comm R A A (r + s)
      = (r + TensorProduct.comm R A A r) + (s + TensorProduct.comm R A A s) := by
        simp only [map_add]
        abel
    _ = 0 := by rw [hr, hs, add_zero]

/-- Skew-symmetric tensors are closed under scalar multiplication. -/
theorem IsSkewSymmetricTensor.smul {r : A ⊗[R] A} (c : R) (hr : IsSkewSymmetricTensor r) :
    IsSkewSymmetricTensor (c • r) := by
  rw [isSkewSymmetricTensor_iff] at hr ⊢
  rw [map_smul, ← smul_add, hr, smul_zero]

end SkewTensor

section SkewTensorRing
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Over a ring, `r` is skew-symmetric if and only if `τ(r) = -r`. -/
theorem isSkewSymmetricTensor_iff_comm_eq_neg (r : A ⊗[R] A) :
    IsSkewSymmetricTensor r ↔ TensorProduct.comm R A A r = -r := by
  rw [isSkewSymmetricTensor_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- Every antisymmetrized pure tensor `u ⊗ₜ v - v ⊗ₜ u` is skew-symmetric. -/
theorem isSkewSymmetricTensor_tmul_sub (u v : A) :
    IsSkewSymmetricTensor (u ⊗ₜ[R] v - v ⊗ₜ[R] u) := by
  rw [isSkewSymmetricTensor_iff]
  simp only [map_sub, TensorProduct.comm_tmul]
  abel

end SkewTensorRing

section YangBaxterDef
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private def aybeInner (u₁ v₁ : A) : A →ₗ[R] A →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.mk₂ R
    (fun u₂ v₂ ↦
      u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] (v₁ * v₂)) -
        u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] v₂) +
        (u₂ * u₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] v₁))
    (fun u₂ u₂' v₂ ↦ by
      simp only [add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (fun c u₂ v₂ ↦ by
      simp only [smul_mul_assoc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_add, smul_sub])
    (fun u₂ v₂ v₂' ↦ by
      simp only [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (fun c u₂ v₂ ↦ by
      simp only [mul_smul_comm, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_add, smul_sub])

private def aybeOuter : A →ₗ[R] A →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.mk₂ R
    (fun u₁ v₁ ↦ TensorProduct.lift (aybeInner R A u₁ v₁))
    (fun u₁ u₁' v₁ ↦ by
      refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, aybeInner, LinearMap.mk₂_apply,
        mul_add, TensorProduct.add_tmul]
      abel)
    (fun c u₁ v₁ ↦ by
      refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, aybeInner, LinearMap.mk₂_apply,
        mul_smul_comm, ← TensorProduct.smul_tmul', smul_add, smul_sub])
    (fun u₁ v₁ v₁' ↦ by
      refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, aybeInner, LinearMap.mk₂_apply,
        mul_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (fun c u₁ v₁ ↦ by
      refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, aybeInner, LinearMap.mk₂_apply,
        smul_mul_assoc, mul_smul_comm, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_add, smul_sub])

/-- Polarized $A_3$-associative Yang-Baxter bilinear operator
`(A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A)` sending
`(u₁ ⊗ₜ v₁, u₂ ⊗ₜ v₂)` to
`u₁ ⊗ₜ (u₂ ⊗ₜ (v₁ * v₂)) - u₁ ⊗ₜ ((u₂ * v₁) ⊗ₜ v₂) + (u₂ * u₁) ⊗ₜ (v₂ ⊗ₜ v₁)`. -/
def aybeBilin : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.lift (aybeOuter R A)

variable {R A}

/-- Definitional evaluation formula for `A3Associative.aybeBilin` on pure tensors. -/
theorem aybeBilin_def (u₁ v₁ u₂ v₂ : A) :
    aybeBilin R A (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂) =
      u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] (v₁ * v₂)) -
        u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] v₂) +
        (u₂ * u₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] v₁) := by
  simp [aybeBilin, aybeOuter, aybeInner]

@[simp, grind =] theorem aybeBilin_tmul_tmul (u₁ v₁ u₂ v₂ : A) :
    aybeBilin R A (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂) =
      u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] (v₁ * v₂)) -
        u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] v₂) +
        (u₂ * u₁) ⊗ₜ[R] (v₂ ⊗ₜ[R] v₁) := by
  simp [aybeBilin, aybeOuter, aybeInner]

/-- The $A_3$-associative Yang-Baxter operator `AY(r) = aybeBilin R A r r` on `A ⊗[R] A`. -/
@[expose] def aybeOp (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  aybeBilin R A r r

theorem aybeOp_tmul (u v : A) :
    aybeOp (u ⊗ₜ[R] v) =
      u ⊗ₜ[R] (u ⊗ₜ[R] (v * v)) -
        u ⊗ₜ[R] ((u * v) ⊗ₜ[R] v) +
        (u * u) ⊗ₜ[R] (v ⊗ₜ[R] v) := by
  simp [aybeOp]

/-- Definitional formula for `A3Associative.aybeOp`. -/
theorem aybeOp_def (r : A ⊗[R] A) : aybeOp r = aybeBilin R A r r := rfl

@[simp, grind =] theorem aybeOp_apply (r : A ⊗[R] A) : aybeOp r = aybeBilin R A r r := rfl

theorem aybeOp_zero : aybeOp (0 : A ⊗[R] A) = 0 := by
  simp [aybeOp_apply]

/-- Polarization expansion of `aybeOp` on a sum of 2-tensors. -/
theorem aybeOp_add (r s : A ⊗[R] A) :
    aybeOp (r + s) = aybeOp r + aybeBilin R A r s + aybeBilin R A s r + aybeOp s := by
  simp only [aybeOp_apply, map_add, LinearMap.add_apply]
  abel

/-- Quadratic scaling of `aybeOp` under scalar multiplication. -/
theorem aybeOp_smul (c : R) (r : A ⊗[R] A) :
    aybeOp (c • r) = (c * c) • aybeOp r := by
  simp only [aybeOp_apply, map_smul, LinearMap.smul_apply, smul_smul]

/-- A 2-tensor `r : A ⊗[R] A` is a *solution of the $A_3$-associative Yang-Baxter equation* if
`AY(r) = 0`. -/
@[expose] def IsA3YangBaxterSolution (r : A ⊗[R] A) : Prop :=
  aybeOp r = 0

/-- Definitional formula for `A3Associative.IsA3YangBaxterSolution`. -/
theorem isA3YangBaxterSolution_def (r : A ⊗[R] A) :
    IsA3YangBaxterSolution r = (aybeOp r = 0) := rfl

@[simp, grind =] theorem isA3YangBaxterSolution_iff (r : A ⊗[R] A) :
    IsA3YangBaxterSolution r ↔ aybeOp r = 0 := Iff.rfl

/-- The zero 2-tensor is a solution of the $A_3$-associative Yang-Baxter equation. -/
theorem isA3YangBaxterSolution_zero : IsA3YangBaxterSolution (0 : A ⊗[R] A) :=
  aybeOp_zero

end YangBaxterDef

/-! ### 2. Coboundary Comultiplication and Coalgebra Criterion -/

section CoboundaryCoalgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Coboundary comultiplication `Δ_r(x) = (id ⊗ L(x) - R(x) ⊗ id)(r)` associated to a 2-tensor
`r : A ⊗[R] A`. -/
@[expose] def coboundaryComul (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A) r
  map_add' x y := by
    simp only [map_add, LinearMap.lTensor_add, LinearMap.rTensor_add, add_sub_add_comm,
      LinearMap.add_apply]
  map_smul' c x := by
    simp only [map_smul, LinearMap.lTensor_smul, LinearMap.rTensor_smul, ← smul_sub,
      LinearMap.sub_apply, LinearMap.smul_apply, RingHom.id_apply]

/-- Definitional formula for `A3Associative.coboundaryComul`. -/
theorem coboundaryComul_def (r : A ⊗[R] A) (x : A) :
    coboundaryComul r x = ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A) r := rfl

@[simp, grind =] theorem coboundaryComul_apply (r : A ⊗[R] A) (x : A) :
    coboundaryComul r x = ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A) r := rfl

@[simp, grind =] theorem coboundaryComul_apply_tmul (u v x : A) :
    coboundaryComul (u ⊗ₜ[R] v) x = u ⊗ₜ[R] (x * v) - (u * x) ⊗ₜ[R] v := rfl

@[simp, grind =] theorem coboundaryComul_zero :
    coboundaryComul (0 : A ⊗[R] A) = 0 := by
  ext x; simp

/-- `coboundaryComul` is additive in `r`. -/
theorem coboundaryComul_add (r s : A ⊗[R] A) :
    coboundaryComul (r + s) = coboundaryComul r + coboundaryComul s := by
  ext x
  simp
  abel

/-- `coboundaryComul` commutes with scalar multiplication in `r`. -/
theorem coboundaryComul_smul (c : R) (r : A ⊗[R] A) :
    coboundaryComul (c • r) = c • coboundaryComul r := by
  ext x; simp

private def coalgDefectTerm1 (x u₂ v₂ : A) : A ⊗[R] A →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    (LinearMap.rTensor A
      (((rightMul R A u₂ ∘ₗ leftMul R A x - leftMul R A x ∘ₗ rightMul R A u₂).lTensor A) ∘ₗ
        (LinearMap.id + (TensorProduct.comm R A A).toLinearMap))) ∘ₗ
    ((TensorProduct.mk R (A ⊗[R] A) A).flip v₂)

private def coalgDefectTerm2 (x u₁ v₁ : A) : A ⊗[R] A →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.mk R A (A ⊗[R] A) u₁) ∘ₗ
    (((rightMul R A x ∘ₗ leftMul R A v₁ - leftMul R A v₁ ∘ₗ rightMul R A x).rTensor A) ∘ₗ
      (LinearMap.id + (TensorProduct.comm R A A).toLinearMap))

private def coalgDefectPart1 (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.lift
    (LinearMap.mk₂ R
      (fun u₂ v₂ ↦ coalgDefectTerm1 x u₂ v₂)
      (fun u₂ u₂' v₂ ↦ by
        refine TensorProduct.ext' fun u₁ v₁ ↦ ?_
        simp [coalgDefectTerm1, mul_add, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
        abel)
      (fun c u₂ v₂ ↦ by
        refine TensorProduct.ext' fun u₁ v₁ ↦ ?_
        simp [coalgDefectTerm1, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add, smul_sub])
      (fun u₂ v₂ v₂' ↦ by
        refine TensorProduct.ext' fun u₁ v₁ ↦ ?_
        simp only [coalgDefectTerm1, map_add, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, leftMul_apply, rightMul_apply, TensorProduct.add_tmul,
          TensorProduct.assoc_tmul])
      (fun c u₂ v₂ ↦ by
        refine TensorProduct.ext' fun u₁ v₁ ↦ ?_
        simp [coalgDefectTerm1, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.assoc_tmul,
          smul_add, smul_sub]
        abel))).flip

private def coalgDefectPart2 (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.lift
    (LinearMap.mk₂ R
      (fun u₁ v₁ ↦ coalgDefectTerm2 x u₁ v₁)
      (fun u₁ u₁' v₁ ↦ by
        refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
        simp only [coalgDefectTerm2, map_add, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, leftMul_apply, rightMul_apply]
        abel)
      (fun c u₁ v₁ ↦ by
        refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
        simp [coalgDefectTerm2, TensorProduct.smul_tmul'])
      (fun u₁ v₁ v₁' ↦ by
        refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
        simp only [coalgDefectTerm2, LinearMap.comp_apply, map_add, map_sub,
          LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.sub_apply,
          LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          leftMul_apply, rightMul_apply, TensorProduct.add_tmul,
          TensorProduct.sub_tmul]
        simp only [TensorProduct.mk_apply, sub_eq_add_neg]
        abel)
      (fun c u₁ v₁ ↦ by
        refine TensorProduct.ext' fun u₂ v₂ ↦ ?_
        simp [coalgDefectTerm2, ← TensorProduct.smul_tmul']
        simp only [← smul_sub, ← smul_add, TensorProduct.tmul_smul]))

private def coalgDefectBilin (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  coalgDefectPart1 x + coalgDefectPart2 x

private lemma coalgDefectTerm1_apply (x u₂ v₂ : A) (r : A ⊗[R] A) :
    coalgDefectTerm1 x u₂ v₂ r =
      (TensorProduct.assoc R A A A)
        (((rightMul R A u₂ ∘ₗ leftMul R A x - leftMul R A x ∘ₗ rightMul R A u₂).lTensor A
            (r + TensorProduct.comm R A A r)) ⊗ₜ[R] v₂) := rfl

private lemma coalgDefectTerm2_apply (x u₁ v₁ : A) (s : A ⊗[R] A) :
    coalgDefectTerm2 x u₁ v₁ s =
      u₁ ⊗ₜ[R]
        ((rightMul R A x ∘ₗ leftMul R A v₁ - leftMul R A v₁ ∘ₗ rightMul R A x).rTensor A
          (s + TensorProduct.comm R A A s)) := rfl

private lemma coalgDefectPart1_eq_zero {x : A} {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (s : A ⊗[R] A) :
    coalgDefectPart1 x r s = 0 := by
  refine TensorProduct.inductionOn (motive := fun t ↦ coalgDefectPart1 x r t = 0) s
    (fun u₂ v₂ ↦ ?_) (fun t₁ t₂ ht₁ ht₂ ↦ by rw [map_add, ht₁, ht₂, add_zero])
  rw [coalgDefectPart1, LinearMap.flip_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    coalgDefectTerm1_apply, hr, map_zero, TensorProduct.zero_tmul, map_zero]

private lemma coalgDefectPart2_eq_zero {x : A} (r : A ⊗[R] A) {s : A ⊗[R] A}
    (hs : s + TensorProduct.comm R A A s = 0) :
    coalgDefectPart2 x r s = 0 := by
  refine TensorProduct.inductionOn (motive := fun q ↦ coalgDefectPart2 x q s = 0) r
    (fun u₁ v₁ ↦ ?_) (fun q₁ q₂ hq₁ hq₂ ↦ by rw [map_add, LinearMap.add_apply, hq₁, hq₂, add_zero])
  rw [coalgDefectPart2, TensorProduct.lift.tmul, LinearMap.mk₂_apply, coalgDefectTerm2_apply,
    hs, map_zero, TensorProduct.tmul_zero]

/-- Auxiliary commutator defect terms involving `r + τ(r)` in the coalgebra criterion for
`coboundaryComul r`. -/
def coboundaryCoalgSymmDefect (x : A) (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  coalgDefectBilin x r r

/-- Definitional evaluation formula for `A3Associative.coboundaryCoalgSymmDefect` on a pure
tensor `u ⊗ₜ v`. -/
theorem coboundaryCoalgSymmDefect_def (x u v : A) :
    coboundaryCoalgSymmDefect x (u ⊗ₜ[R] v) =
      u ⊗ₜ[R] ((((x * v) * u - x * (v * u)) + ((v * u) * x - v * (u * x))) ⊗ₜ[R] v) +
        v ⊗ₜ[R] (((x * u) * u - x * (u * u)) ⊗ₜ[R] v) +
        u ⊗ₜ[R] (((v * v) * x - v * (v * x)) ⊗ₜ[R] u) := by
  simp [coboundaryCoalgSymmDefect, coalgDefectBilin, coalgDefectPart1, coalgDefectPart2,
    coalgDefectTerm1, coalgDefectTerm2, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- `coboundaryCoalgSymmDefect x 0 = 0`. -/
@[simp, grind =] theorem coboundaryCoalgSymmDefect_zero (x : A) :
    coboundaryCoalgSymmDefect x (0 : A ⊗[R] A) = 0 := by
  simp [coboundaryCoalgSymmDefect]

/-- When `r` is skew-symmetric (`r + τ(r) = 0`), `coboundaryCoalgSymmDefect x r` vanishes. -/
theorem coboundaryCoalgSymmDefect_eq_zero_of_isSkewSymmetric (x : A) {r : A ⊗[R] A}
    (hr : IsSkewSymmetricTensor r) : coboundaryCoalgSymmDefect x r = 0 := by
  simp only [coboundaryCoalgSymmDefect, coalgDefectBilin, LinearMap.add_apply,
    coalgDefectPart1_eq_zero hr r, coalgDefectPart2_eq_zero r hr, add_zero]

private def coalgLHSStep (x : A) (t : A ⊗[R] A) :
    A ⊗[R] A →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  cyclicSum ∘ₗ
    ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (coboundaryComul t).rTensor A -
      (coboundaryComul t).lTensor A) ∘ₗ
    ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A)

private def coalgLHSBilin (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) where
  toFun s :=
    { toFun := fun t ↦ coalgLHSStep x t s
      map_add' := fun t₁ t₂ ↦ by
        simp [coalgLHSStep, coboundaryComul_add]
        abel
      map_smul' := fun c t ↦ by
        simp [coalgLHSStep, coboundaryComul_smul, smul_sub] }
  map_add' s₁ s₂ := by
    ext t
    simp [coalgLHSStep]
    abel
  map_smul' c s := by ext t; simp [coalgLHSStep]

private lemma coalgLHSBilin_diag (x : A) (r : A ⊗[R] A) :
    coalgLHSBilin x r r =
      cyclicSum
        ((TensorProduct.assoc R A A A) ((coboundaryComul r).rTensor A (coboundaryComul r x)) -
          (coboundaryComul r).lTensor A (coboundaryComul r x)) := rfl

private def coalgRHSBilin (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (aybeBilin R A).compr₂
    (cyclicSum ∘ₗ
      ((rightMul R A x).rTensor (A ⊗[R] A) - ((leftMul R A x).lTensor A).lTensor A)) +
    (coalgDefectBilin x).compr₂ cyclicSum

private lemma coalgRHSBilin_diag (x : A) (r : A ⊗[R] A) :
    coalgRHSBilin x r r =
      cyclicSum
        (((rightMul R A x).rTensor (A ⊗[R] A) - ((leftMul R A x).lTensor A).lTensor A) (aybeOp r) +
          coboundaryCoalgSymmDefect x r) := by
  simp only [coalgRHSBilin, coboundaryCoalgSymmDefect, LinearMap.add_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, aybeOp_def, map_add]

private lemma coalgDiff_pointwise_expand [IsA3Associative A] [IsAntiFlexible A]
    (x u₁ v₁ u₂ v₂ : A) :
    ((TensorProduct.assoc R A A A)
          ((coboundaryComul (u₂ ⊗ₜ[R] v₂)).rTensor A (coboundaryComul (u₁ ⊗ₜ[R] v₁) x)) -
        (coboundaryComul (u₂ ⊗ₜ[R] v₂)).lTensor A (coboundaryComul (u₁ ⊗ₜ[R] v₁) x)) -
      ((((rightMul R A x).rTensor (A ⊗[R] A) - ((leftMul R A x).lTensor A).lTensor A)
          (aybeBilin R A (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂))) +
        coalgDefectBilin x (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂)) =
      (((x * u₁) * u₂ - x * (u₁ * u₂)) ⊗ₜ[R] (v₂ ⊗ₜ[R] v₁) -
          v₁ ⊗ₜ[R] (((x * u₁) * u₂ - x * (u₁ * u₂)) ⊗ₜ[R] v₂)) +
        (u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x) - u₁ ⊗ₜ[R] (associator v₁ v₂ x ⊗ₜ[R] u₂)) +
        ((u₂ ⊗ₜ[R] ((u₁ * v₂) ⊗ₜ[R] (x * v₁)) - u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] (x * v₂))) +
          (u₁ ⊗ₜ[R] (((u₂ * x) * v₁) ⊗ₜ[R] v₂) - u₂ ⊗ₜ[R] (((u₁ * x) * v₂) ⊗ₜ[R] v₁)) +
          (u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] associator v₂ v₁ x) - u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x))) := by
  have h1 : u₂ * (u₁ * x) = (u₂ * u₁) * x + ((x * u₁) * u₂ - x * (u₁ * u₂)) := by
    have hswap := IsAntiFlexible.anti_flexible x u₂ u₁
    simp only [associator_apply] at hswap
    rw [← sub_eq_zero, hswap]
    abel
  have h2 : x * (v₁ * v₂) = (x * v₁) * v₂ + ((v₂ * v₁) * x - v₂ * (v₁ * x)) := by
    have hswap := IsAntiFlexible.anti_flexible x v₂ v₁
    simp only [associator_apply] at hswap
    calc
      x * (v₁ * v₂) = (x * v₁) * v₂ - ((x * v₁) * v₂ - x * (v₁ * v₂)) := by abel
      _ = (x * v₁) * v₂ + ((v₂ * v₁) * x - v₂ * (v₁ * x)) := by rw [hswap]; abel
  have h3 :
      u₂ * (x * v₁) =
        (u₂ * x) * v₁ + ((x * v₁) * u₂ - x * (v₁ * u₂) + ((v₁ * u₂) * x - v₁ * (u₂ * x))) := by
    have hsum := IsA3Associative.a3_assoc u₂ x v₁
    simp only [associator_apply] at hsum
    rw [← sub_eq_zero, ← neg_zero, ← hsum]
    abel
  simp only [coboundaryComul_apply_tmul, map_sub, map_add, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.add_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.comm_tmul, aybeBilin_tmul_tmul, coalgDefectBilin, coalgDefectPart1,
    coalgDefectPart2, coalgDefectTerm1, coalgDefectTerm2, LinearMap.add_apply,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, LinearMap.sub_apply, LinearMap.id_apply, leftMul_apply,
    rightMul_apply, associator_apply, h1, h2, h3, TensorProduct.tmul_add]
  abel

private lemma coalgDiff_tmul_tmul [IsA3Associative A] [IsAntiFlexible A] (x u₁ v₁ u₂ v₂ : A) :
    (coalgLHSBilin (R := R) x - coalgRHSBilin (R := R) x) (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂) =
      cyclicSum
        ((u₂ ⊗ₜ[R] ((u₁ * v₂) ⊗ₜ[R] (x * v₁)) - u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] (x * v₂))) +
          (u₁ ⊗ₜ[R] (((u₂ * x) * v₁) ⊗ₜ[R] v₂) - u₂ ⊗ₜ[R] (((u₁ * x) * v₂) ⊗ₜ[R] v₁)) +
          (u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] associator v₂ v₁ x) - u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x))) := by
  have hcyc1 :
      cyclicSum
          (((x * u₁) * u₂ - x * (u₁ * u₂)) ⊗ₜ[R] (v₂ ⊗ₜ[R] v₁) -
            v₁ ⊗ₜ[R] (((x * u₁) * u₂ - x * (u₁ * u₂)) ⊗ₜ[R] v₂)) = 0 := by
    have hperm :
        cyclicPerm123 (((x * u₁) * u₂ - x * (u₁ * u₂)) ⊗ₜ[R] (v₂ ⊗ₜ[R] v₁)) =
          v₁ ⊗ₜ[R] (((x * u₁) * u₂ - x * (u₁ * u₂)) ⊗ₜ[R] v₂) :=
      cyclicPerm123_tmul _ v₂ v₁
    rw [← hperm, map_sub, cyclicSum_cyclicPerm123, sub_self]
  have hcyc2 :
      cyclicSum
          (u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x) -
            u₁ ⊗ₜ[R] (associator v₁ v₂ x ⊗ₜ[R] u₂)) = 0 := by
    have hperm :
        cyclicPerm123 (u₁ ⊗ₜ[R] (associator v₁ v₂ x ⊗ₜ[R] u₂)) =
          u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x) :=
      cyclicPerm123_tmul u₁ (associator v₁ v₂ x) u₂
    rw [← hperm, map_sub, cyclicSum_cyclicPerm123, sub_self]
  change cyclicSum
      ((TensorProduct.assoc R A A A)
            ((coboundaryComul (u₂ ⊗ₜ[R] v₂)).rTensor A (coboundaryComul (u₁ ⊗ₜ[R] v₁) x)) -
          (coboundaryComul (u₂ ⊗ₜ[R] v₂)).lTensor A (coboundaryComul (u₁ ⊗ₜ[R] v₁) x)) -
    (cyclicSum
        (((rightMul R A x).rTensor (A ⊗[R] A) - ((leftMul R A x).lTensor A).lTensor A)
          (aybeBilin R A (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂))) +
      cyclicSum (coalgDefectBilin x (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂))) = _
  rw [← map_add, ← map_sub, coalgDiff_pointwise_expand, map_add, map_add, hcyc1, hcyc2, zero_add,
    zero_add]

private lemma coalgDiff_diag [IsA3Associative A] [IsAntiFlexible A] (x : A) (r : A ⊗[R] A) :
    (coalgLHSBilin (R := R) x - coalgRHSBilin (R := R) x) r r = 0 := by
  let D : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    coalgLHSBilin (R := R) x - coalgRHSBilin (R := R) x
  have hsymm : ∀ s t : A ⊗[R] A, D s t + D t s = 0 := by
    have hmap : D + D.flip = 0 := by
      refine TensorProduct.ext' fun u₁ v₁ ↦ TensorProduct.ext' fun u₂ v₂ ↦ ?_
      simp only [D, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
        coalgDiff_tmul_tmul, ← map_add]
      have h0 :
          ((u₂ ⊗ₜ[R] ((u₁ * v₂) ⊗ₜ[R] (x * v₁)) - u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] (x * v₂))) +
              (u₁ ⊗ₜ[R] (((u₂ * x) * v₁) ⊗ₜ[R] v₂) - u₂ ⊗ₜ[R] (((u₁ * x) * v₂) ⊗ₜ[R] v₁)) +
              (u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] associator v₂ v₁ x) - u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x))) +
            ((u₁ ⊗ₜ[R] ((u₂ * v₁) ⊗ₜ[R] (x * v₂)) - u₂ ⊗ₜ[R] ((u₁ * v₂) ⊗ₜ[R] (x * v₁))) +
              (u₂ ⊗ₜ[R] (((u₁ * x) * v₂) ⊗ₜ[R] v₁) - u₁ ⊗ₜ[R] (((u₂ * x) * v₁) ⊗ₜ[R] v₂)) +
              (u₂ ⊗ₜ[R] (u₁ ⊗ₜ[R] associator v₁ v₂ x) - u₁ ⊗ₜ[R] (u₂ ⊗ₜ[R] associator v₂ v₁ x))) =
            0 := by abel
      rw [h0, map_zero]
    intro s t
    exact DFunLike.congr_fun (DFunLike.congr_fun hmap s) t
  change D r r = 0
  refine TensorProduct.inductionOn (motive := fun q ↦ D q q = 0) r
    (fun u v ↦ ?_) (fun q₁ q₂ hq₁ hq₂ ↦ ?_)
  · simp only [D, coalgDiff_tmul_tmul, sub_self, add_zero, map_zero]
  · simp only [map_add, LinearMap.add_apply, hq₁, hq₂, zero_add, add_zero]
    exact hsymm q₂ q₁

/-- Necessary and sufficient condition for `(A, coboundaryComul r)` to be an $A_3$-associative
coalgebra over an admissible $A_3$-associative algebra `A`. -/
theorem isCoalgebra_coboundaryComul_iff [IsA3Associative A] [IsAntiFlexible A] (r : A ⊗[R] A) :
    IsCoalgebra (coboundaryComul r) ↔
      ∀ x : A,
        cyclicSum
            (((rightMul R A x).rTensor (A ⊗[R] A) -
                ((leftMul R A x).lTensor A).lTensor A) (aybeOp r) +
              coboundaryCoalgSymmDefect x r) = 0 := by
  rw [isCoalgebra_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  have hdiag :
      (coalgLHSBilin (R := R) x - coalgRHSBilin (R := R) x) r r = 0 := coalgDiff_diag x r
  rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, coalgLHSBilin_diag,
    coalgRHSBilin_diag] at hdiag
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply,
    LinearEquiv.coe_coe, hdiag]

/-- If `r` is a skew-symmetric solution of the $A_3$-associative Yang-Baxter equation over an
admissible $A_3$-associative algebra `A`, then `(A, coboundaryComul r)` is an $A_3$-associative
coalgebra. -/
theorem IsA3YangBaxterSolution.isCoalgebra_coboundaryComul [IsA3Associative A] [IsAntiFlexible A]
    {r : A ⊗[R] A} (hskew : IsSkewSymmetricTensor r) (hyb : IsA3YangBaxterSolution r) :
    IsCoalgebra (coboundaryComul r) := by
  rw [isCoalgebra_coboundaryComul_iff]
  intro x
  rw [isA3YangBaxterSolution_iff] at hyb
  rw [hyb, map_zero, coboundaryCoalgSymmDefect_eq_zero_of_isSkewSymmetric x hskew, add_zero,
    map_zero]

end CoboundaryCoalgebra

/-! ### 3. Bialgebra Compatibility and Triangular $A_3$-Associative Bialgebras -/

section CoboundaryBialgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Linear operator acting on `r + τ(r)` in the first bialgebra compatibility criterion for
`coboundaryComul r`. -/
@[expose] def coboundaryCompat1Op (x y : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (leftMul R A x ∘ₗ leftMul R A y - leftMul R A (x * y) -
      rightMul R A x ∘ₗ leftMul R A y).lTensor A +
    (leftMul R A (x * y) - leftMul R A x ∘ₗ leftMul R A y -
      rightMul R A y ∘ₗ leftMul R A x).rTensor A +
    TensorProduct.map (leftMul R A x) (leftMul R A y) +
    TensorProduct.map (rightMul R A y) (rightMul R A x)

/-- Definitional formula for `A3Associative.coboundaryCompat1Op`. -/
theorem coboundaryCompat1Op_def (x y : A) :
    coboundaryCompat1Op x y =
      (leftMul R A x ∘ₗ leftMul R A y - leftMul R A (x * y) -
          rightMul R A x ∘ₗ leftMul R A y).lTensor A +
        (leftMul R A (x * y) - leftMul R A x ∘ₗ leftMul R A y -
          rightMul R A y ∘ₗ leftMul R A x).rTensor A +
        TensorProduct.map (leftMul R A x) (leftMul R A y) +
        TensorProduct.map (rightMul R A y) (rightMul R A x) := rfl

/-- Linear operator acting on `r + τ(r)` in the second bialgebra compatibility criterion for
`coboundaryComul r`. -/
@[expose] def coboundaryCompat2Op (x y : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (rightMul R A (y * x) - rightMul R A x ∘ₗ rightMul R A y +
      leftMul R A y ∘ₗ leftMul R A x - leftMul R A (y * x) -
      rightMul R A y ∘ₗ leftMul R A x).lTensor A +
    (leftMul R A (x * y) - rightMul R A (x * y) -
      leftMul R A x ∘ₗ leftMul R A y + rightMul R A y ∘ₗ rightMul R A x -
      leftMul R A y ∘ₗ rightMul R A x).rTensor A +
    TensorProduct.map (leftMul R A y) (leftMul R A x) +
    TensorProduct.map (rightMul R A x) (rightMul R A y)

/-- Definitional formula for `A3Associative.coboundaryCompat2Op`. -/
theorem coboundaryCompat2Op_def (x y : A) :
    coboundaryCompat2Op x y =
      (rightMul R A (y * x) - rightMul R A x ∘ₗ rightMul R A y +
          leftMul R A y ∘ₗ leftMul R A x - leftMul R A (y * x) -
          rightMul R A y ∘ₗ leftMul R A x).lTensor A +
        (leftMul R A (x * y) - rightMul R A (x * y) -
          leftMul R A x ∘ₗ leftMul R A y + rightMul R A y ∘ₗ rightMul R A x -
          leftMul R A y ∘ₗ rightMul R A x).rTensor A +
        TensorProduct.map (leftMul R A y) (leftMul R A x) +
        TensorProduct.map (rightMul R A x) (rightMul R A y) := rfl

private def compat1LHSLinear (x y : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A where
  toFun r :=
    ((TensorProduct.comm R A A).toLinearMap - (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A))
        (coboundaryComul r (x * y) - (rightMul R A y).rTensor A (coboundaryComul r x) -
          (leftMul R A x).lTensor A (coboundaryComul r y)) +
      ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A)
        (TensorProduct.comm R A A (coboundaryComul r x)) +
      ((leftMul R A x).rTensor A - (rightMul R A x).lTensor A) (coboundaryComul r y)
  map_add' r s := by
    simp [coboundaryComul_add]
    abel
  map_smul' c r := by
    simp [coboundaryComul_smul, smul_sub, smul_add]

private def compat2LHSLinear (x y : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A where
  toFun r :=
    coboundaryComul r (x * y - y * x) +
      ((leftMul R A y).rTensor A + (leftMul R A y).lTensor A -
        (rightMul R A y).lTensor A - (rightMul R A y).rTensor A) (coboundaryComul r x) -
      ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A)
        (coboundaryComul r y - TensorProduct.comm R A A (coboundaryComul r y))
  map_add' r s := by
    simp [coboundaryComul_add]
    abel
  map_smul' c r := by
    simp [coboundaryComul_smul, smul_sub, smul_add]

/-- First bialgebra compatibility criterion for `coboundaryComul r` over an admissible
$A_3$-associative algebra `A`. -/
theorem isBialgebraCompat1_coboundaryComul_iff [IsA3Associative A] [IsAntiFlexible A]
    (r : A ⊗[R] A) :
    IsBialgebraCompat1 (coboundaryComul r) ↔
      ∀ x y : A, coboundaryCompat1Op x y (r + TensorProduct.comm R A A r) = 0 := by
  rw [isBialgebraCompat1_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hop :
      compat1LHSLinear x y =
        coboundaryCompat1Op x y ∘ₗ
          (LinearMap.id + (TensorProduct.comm R A A).toLinearMap) := by
    refine TensorProduct.ext' fun u v ↦ ?_
    have ha3 :
        x * (y * u) - (x * y) * u - (y * u) * x -
            ((u * x) * y - u * (x * y) - y * (u * x)) = 0 := by
      have hsum := IsA3Associative.a3_assoc u x y
      simp only [associator_apply] at hsum
      rw [← neg_zero, ← hsum]
      abel
    have haf :
        u * (x * y) - (u * x) * y - x * (u * y) -
            ((x * y) * u - x * (y * u) - (x * u) * y) = 0 := by
      have hsum := IsA3Associative.a3_assoc u x y
      have hswap := IsAntiFlexible.anti_flexible x y u
      simp only [associator_apply] at hsum hswap
      calc
        u * (x * y) - (u * x) * y - x * (u * y) -
            ((x * y) * u - x * (y * u) - (x * u) * y)
          = -(((u * x) * y - u * (x * y)) + ((x * y) * u - x * (y * u)) +
              ((y * u) * x - y * (u * x))) +
            (((x * u) * y - x * (u * y)) + ((y * u) * x - y * (u * x))) := by abel
        _ = 0 := by rw [hsum, hswap]; abel
    simp only [compat1LHSLinear, coboundaryCompat1Op, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, coboundaryComul_apply_tmul, map_sub, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul, leftMul_apply,
      rightMul_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    have hsum0 :
        -v ⊗ₜ[R] (x * (y * u) - (x * y) * u - (y * u) * x -
          ((u * x) * y - u * (x * y) - y * (u * x))) +
        (u * (x * y) - (u * x) * y - x * (u * y) -
          ((x * y) * u - x * (y * u) - (x * u) * y)) ⊗ₜ[R] v = 0 := by
      rw [ha3, haf, TensorProduct.tmul_zero, TensorProduct.zero_tmul, neg_zero, add_zero]
    simp only [TensorProduct.tmul_sub, TensorProduct.sub_tmul] at hsum0
    rw [← sub_eq_zero, ← hsum0]
    abel
  have hval := DFunLike.congr_fun hop r
  simp only [compat1LHSLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hval
  rw [hval]

/-- Second bialgebra compatibility criterion for `coboundaryComul r` over an admissible
$A_3$-associative algebra `A`. -/
theorem isBialgebraCompat2_coboundaryComul_iff [IsA3Associative A] [IsAntiFlexible A]
    (r : A ⊗[R] A) :
    IsBialgebraCompat2 (coboundaryComul r) ↔
      ∀ x y : A, coboundaryCompat2Op x y (r + TensorProduct.comm R A A r) = 0 := by
  rw [isBialgebraCompat2_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hop :
      compat2LHSLinear x y =
        coboundaryCompat2Op x y ∘ₗ
          (LinearMap.id + (TensorProduct.comm R A A).toLinearMap) := by
    refine TensorProduct.ext' fun u v ↦ ?_
    have hsum0 :
        u ⊗ₜ[R] (associator x y v + associator v y x) +
          v ⊗ₜ[R] (associator u y x + associator y x u + associator x u y) -
          (associator x y u + associator u y x) ⊗ₜ[R] v -
          (associator x y v + associator y v x + associator v x y) ⊗ₜ[R] u = 0 := by
      rw [associator_add_swap_eq_zero x v y, IsA3Associative.a3_assoc u y x,
        associator_add_swap_eq_zero x u y, IsA3Associative.a3_assoc x y v]
      simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, sub_self]
    simp only [associator_apply, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul] at hsum0
    simp only [compat2LHSLinear, coboundaryCompat2Op, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, coboundaryComul_apply_tmul, map_sub, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul, leftMul_apply,
      rightMul_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    rw [← sub_eq_zero, ← hsum0]
    abel
  have hval := DFunLike.congr_fun hop r
  simp only [compat2LHSLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hval
  rw [hval]

/-- Any skew-symmetric 2-tensor over an admissible $A_3$-associative algebra satisfies the first
bialgebra compatibility equation for `coboundaryComul r`. -/
theorem isBialgebraCompat1_coboundaryComul_of_isSkewSymmetric [IsA3Associative A] [IsAntiFlexible A]
    {r : A ⊗[R] A} (hskew : IsSkewSymmetricTensor r) :
    IsBialgebraCompat1 (coboundaryComul r) := by
  rw [isBialgebraCompat1_coboundaryComul_iff]
  intro x y
  rw [isSkewSymmetricTensor_iff] at hskew
  rw [hskew, map_zero]

/-- Any skew-symmetric 2-tensor over an admissible $A_3$-associative algebra satisfies the second
bialgebra compatibility equation for `coboundaryComul r`. -/
theorem isBialgebraCompat2_coboundaryComul_of_isSkewSymmetric [IsA3Associative A] [IsAntiFlexible A]
    {r : A ⊗[R] A} (hskew : IsSkewSymmetricTensor r) :
    IsBialgebraCompat2 (coboundaryComul r) := by
  rw [isBialgebraCompat2_coboundaryComul_iff]
  intro x y
  rw [isSkewSymmetricTensor_iff] at hskew
  rw [hskew, map_zero]

/-- A skew-symmetric solution of the $A_3$-associative Yang-Baxter equation over an admissible
$A_3$-associative algebra `A` induces an $A_3$-associative bialgebra `(A, *, coboundaryComul r)`. -/
theorem IsA3YangBaxterSolution.isBialgebra_coboundaryComul [IsA3Associative A] [IsAntiFlexible A]
    {r : A ⊗[R] A} (hskew : IsSkewSymmetricTensor r) (hyb : IsA3YangBaxterSolution r) :
    IsBialgebra (coboundaryComul r) :=
  ⟨inferInstance, hyb.isCoalgebra_coboundaryComul hskew,
    isBialgebraCompat1_coboundaryComul_of_isSkewSymmetric hskew,
    isBialgebraCompat2_coboundaryComul_of_isSkewSymmetric hskew⟩

/-- A *triangular $A_3$-associative bialgebra* is an admissible $A_3$-associative algebra `A`
equipped with a skew-symmetric solution `r : A ⊗[R] A` of the $A_3$-associative Yang-Baxter
equation. -/
@[expose] def IsTriangularBialgebra (r : A ⊗[R] A) : Prop :=
  IsA3Associative A ∧ IsAntiFlexible A ∧ IsSkewSymmetricTensor r ∧ IsA3YangBaxterSolution r

/-- Definitional formula for `A3Associative.IsTriangularBialgebra`. -/
theorem isTriangularBialgebra_def (r : A ⊗[R] A) :
    IsTriangularBialgebra r =
      (IsA3Associative A ∧ IsAntiFlexible A ∧ IsSkewSymmetricTensor r ∧
        IsA3YangBaxterSolution r) := rfl

@[grind =] theorem isTriangularBialgebra_iff (r : A ⊗[R] A) :
    IsTriangularBialgebra r ↔
      IsA3Associative A ∧ IsAntiFlexible A ∧ IsSkewSymmetricTensor r ∧
        IsA3YangBaxterSolution r := Iff.rfl

/-- Extract `IsA3Associative A` from `IsTriangularBialgebra r`. -/
theorem IsTriangularBialgebra.isA3Associative {r : A ⊗[R] A} (h : IsTriangularBialgebra r) :
    IsA3Associative A := h.1

/-- Extract `IsAntiFlexible A` from `IsTriangularBialgebra r`. -/
theorem IsTriangularBialgebra.isAntiFlexible {r : A ⊗[R] A} (h : IsTriangularBialgebra r) :
    IsAntiFlexible A := h.2.1

/-- Extract `IsSkewSymmetricTensor r` from `IsTriangularBialgebra r`. -/
theorem IsTriangularBialgebra.isSkewSymmetric {r : A ⊗[R] A} (h : IsTriangularBialgebra r) :
    IsSkewSymmetricTensor r := h.2.2.1

/-- Extract `IsA3YangBaxterSolution r` from `IsTriangularBialgebra r`. -/
theorem IsTriangularBialgebra.isA3YangBaxterSolution {r : A ⊗[R] A}
    (h : IsTriangularBialgebra r) : IsA3YangBaxterSolution r := h.2.2.2

/-- Every triangular $A_3$-associative bialgebra yields an $A_3$-associative bialgebra
`(A, *, coboundaryComul r)`. -/
theorem IsTriangularBialgebra.isBialgebra {r : A ⊗[R] A} (h : IsTriangularBialgebra r) :
    IsBialgebra (coboundaryComul r) := by
  have := h.isA3Associative
  have := h.isAntiFlexible
  exact h.isA3YangBaxterSolution.isBialgebra_coboundaryComul h.isSkewSymmetric

end CoboundaryBialgebra

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

private def ex213Coord₀ : Module.Dual ℚ (AdmissibleEx213 ℚ) :=
  { toFun := fun x ↦ x.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def ex213Coord₁ : Module.Dual ℚ (AdmissibleEx213 ℚ) :=
  { toFun := fun x ↦ x.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def triplePair {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) : R :=
  TensorProduct.dualDistrib R M (M ⊗[R] M) (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) t

@[simp] private lemma triplePair_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) : triplePair a b c 0 = 0 := map_zero _

@[simp] private lemma triplePair_add {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (t₁ + t₂) = triplePair a b c t₁ + triplePair a b c t₂ := map_add _ _ _

@[simp] private lemma triplePair_sub {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (t₁ - t₂) = triplePair a b c t₁ - triplePair a b c t₂ := map_sub _ _ _

@[simp] private lemma triplePair_tmul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (x y z : M) :
    triplePair a b c (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = a x * (b y * c z) := rfl

private lemma lie2d_expand (x : NonAbelianLie2D ℚ) :
    x = x.val 0 • NonAbelianLie2D.e₀ + x.val 1 • NonAbelianLie2D.e₁ := by
  ext i; fin_cases i <;> simp

/-- Skew-symmetric classical $r$-matrix `e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `NonAbelianLie2D ℚ`. -/
@[expose] def nonAbelianLie2DRMatrix : NonAbelianLie2D ℚ ⊗[ℚ] NonAbelianLie2D ℚ :=
  NonAbelianLie2D.e₀ ⊗ₜ[ℚ] NonAbelianLie2D.e₁ - NonAbelianLie2D.e₁ ⊗ₜ[ℚ] NonAbelianLie2D.e₀

/-- Definitional formula for `A3Associative.nonAbelianLie2DRMatrix`. -/
theorem nonAbelianLie2DRMatrix_def :
    nonAbelianLie2DRMatrix =
      NonAbelianLie2D.e₀ ⊗ₜ[ℚ] NonAbelianLie2D.e₁ -
        NonAbelianLie2D.e₁ ⊗ₜ[ℚ] NonAbelianLie2D.e₀ := rfl

/-- Positive triangular bialgebra witness on `NonAbelianLie2D ℚ`: `nonAbelianLie2DRMatrix` is a
skew-symmetric solution of the $A_3$-associative Yang-Baxter equation whose coboundary
comultiplication recovers `nonAbelianLie2DSkewComul`. -/
theorem nonAbelianLie2D_rMatrix_isTriangular :
    IsSkewSymmetricTensor nonAbelianLie2DRMatrix ∧
      IsA3YangBaxterSolution nonAbelianLie2DRMatrix ∧
      IsTriangularBialgebra nonAbelianLie2DRMatrix ∧
      coboundaryComul nonAbelianLie2DRMatrix = nonAbelianLie2DSkewComul := by
  have hskew : IsSkewSymmetricTensor nonAbelianLie2DRMatrix :=
    isSkewSymmetricTensor_tmul_sub NonAbelianLie2D.e₀ NonAbelianLie2D.e₁
  have hyb : IsA3YangBaxterSolution nonAbelianLie2DRMatrix := by
    rw [isA3YangBaxterSolution_iff, nonAbelianLie2DRMatrix_def, aybeOp_apply]
    simp only [map_sub, LinearMap.sub_apply, aybeBilin_tmul_tmul,
      NonAbelianLie2D.e₀_mul_e₀, NonAbelianLie2D.e₀_mul_e₁,
      NonAbelianLie2D.e₁_mul_e₀, NonAbelianLie2D.e₁_mul_e₁,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    abel
  have htri : IsTriangularBialgebra nonAbelianLie2DRMatrix :=
    ⟨inferInstance, inferInstance, hskew, hyb⟩
  have hcomul : coboundaryComul nonAbelianLie2DRMatrix = nonAbelianLie2DSkewComul := by
    have he₀ : coboundaryComul nonAbelianLie2DRMatrix NonAbelianLie2D.e₀ =
        nonAbelianLie2DSkewComul NonAbelianLie2D.e₀ := by
      simp [nonAbelianLie2DRMatrix_def, nonAbelianLie2DSkewComul_apply, TensorProduct.neg_tmul]
    have he₁ : coboundaryComul nonAbelianLie2DRMatrix NonAbelianLie2D.e₁ =
        nonAbelianLie2DSkewComul NonAbelianLie2D.e₁ := by
      simp [nonAbelianLie2DRMatrix_def, nonAbelianLie2DSkewComul_apply, TensorProduct.tmul_neg]
    ext x : 1
    rw [lie2d_expand x, map_add, map_smul, map_smul, map_add, map_smul, map_smul, he₀, he₁]
  exact ⟨hskew, hyb, htri, hcomul⟩

/-- Skew-symmetric 2-tensor `e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `AdmissibleEx213 ℚ`. -/
@[expose] def admissibleEx213RMatrix : AdmissibleEx213 ℚ ⊗[ℚ] AdmissibleEx213 ℚ :=
  AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁ - AdmissibleEx213.e₁ ⊗ₜ[ℚ] AdmissibleEx213.e₀

/-- Definitional formula for `A3Associative.admissibleEx213RMatrix`. -/
theorem admissibleEx213RMatrix_def :
    admissibleEx213RMatrix =
      AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁ -
        AdmissibleEx213.e₁ ⊗ₜ[ℚ] AdmissibleEx213.e₀ := rfl

/-- Negative witness on `AdmissibleEx213 ℚ`: `admissibleEx213RMatrix` is skew-symmetric yet fails
the $A_3$-associative Yang-Baxter equation (hence does not define a triangular $A_3$-associative
bialgebra). -/
theorem admissibleEx213_rMatrix_not_yangBaxter :
    IsSkewSymmetricTensor admissibleEx213RMatrix ∧
      ¬ IsA3YangBaxterSolution admissibleEx213RMatrix ∧
      ¬ IsTriangularBialgebra admissibleEx213RMatrix := by
  have hskew : IsSkewSymmetricTensor admissibleEx213RMatrix :=
    isSkewSymmetricTensor_tmul_sub AdmissibleEx213.e₀ AdmissibleEx213.e₁
  have hnyb : ¬ IsA3YangBaxterSolution admissibleEx213RMatrix := by
    rw [isA3YangBaxterSolution_iff, admissibleEx213RMatrix_def, aybeOp_apply]
    intro h
    have hpair := congrArg (triplePair ex213Coord₀ ex213Coord₀ ex213Coord₁) h
    simp only [map_sub, LinearMap.sub_apply, aybeBilin_tmul_tmul,
      AdmissibleEx213.e₀_mul_e₀, AdmissibleEx213.e₀_mul_e₁,
      AdmissibleEx213.e₁_mul_e₀, AdmissibleEx213.e₁_mul_e₁,
      triplePair_sub, triplePair_add, triplePair_tmul, triplePair_zero,
      ex213Coord₀, ex213Coord₁, LinearMap.coe_mk, AddHom.coe_mk,
      AdmissibleEx213.add_val, AdmissibleEx213.smul_val,
      AdmissibleEx213.e₀_val_zero, AdmissibleEx213.e₀_val_one,
      AdmissibleEx213.e₁_val_zero, AdmissibleEx213.e₁_val_one] at hpair
    norm_num at hpair
  exact ⟨hskew, hnyb, fun h ↦ hnyb h.isA3YangBaxterSolution⟩

end Witnesses

end PaperLib.A3Associative
