module

public import PaperLib.Algebra.NonAssociative.LeftAlia.Bialgebra

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left-Alia Yang--Baxter Equation and Coboundary Left-Alia Bialgebras

This module develops the left-Alia Yang--Baxter equation (ALYBE), coboundary comultiplications
attached to 2-tensors via `PaperLib.LeftAlia.tensorInvAction`, tensor characterizations of solutions
of the ALYBE in the left-associated tensor space `((A ⊗[R] A) ⊗[R] A)`, exact necessary and
sufficient obstructions for coboundary comultiplications to form left-Alia coalgebras and left-Alia
bialgebras over an arbitrary commutative ring `R`, the triangular left-Alia bialgebra theorem, and
nontrivial 3-dimensional positive and negative witnesses on `Fin 3 → ℚ`.

## Main declarations

- Skew-symmetric tensors: `PaperLib.LeftAlia.IsSkewSymmTensor`, `PaperLib.LeftAlia.symmPart`,
  `PaperLib.LeftAlia.isSkewSymmTensor_tmul_sub`,
  `PaperLib.LeftAlia.isSkewSymmTensor_iff_symmPart_eq_zero`.
- Left-Alia Yang--Baxter equation: `PaperLib.LeftAlia.alybeBilin`,
  `PaperLib.LeftAlia.alybeTensor`, `PaperLib.LeftAlia.SatisfiesALYBE`,
  `PaperLib.LeftAlia.pairTensor3_alybeBilin`, `PaperLib.LeftAlia.pairTensor3_alybeTensor`.
- Coboundary comultiplication: `PaperLib.LeftAlia.coboundaryComul`,
  `PaperLib.LeftAlia.coboundaryComul_tmul`,
  `PaperLib.LeftAlia.isInvariantTensor_iff_coboundaryComul_eq_zero`.
- Tensor characterizations: `PaperLib.LeftAlia.mul12Tensor`, `PaperLib.LeftAlia.mul34Tensor`,
  `PaperLib.LeftAlia.lTensor_coboundaryComul_eq`,
  `PaperLib.LeftAlia.satisfiesALYBE_iff_lTensor_coboundaryComul`,
  `PaperLib.LeftAlia.rTensor_coboundaryComul_eq`,
  `PaperLib.LeftAlia.IsSkewSymmTensor.satisfiesALYBE_iff_rTensor_coboundaryComul`.
- Coboundary and triangular bialgebras: `PaperLib.LeftAlia.coboundaryCoalgMismatch`,
  `PaperLib.LeftAlia.coboundaryCoalgObstruction`, `PaperLib.LeftAlia.coboundaryBialgObstruction`,
  `PaperLib.LeftAlia.coalgebraOperator_coboundaryComul_eq`,
  `PaperLib.LeftAlia.isLeftAliaCoalgebra_coboundaryComul_iff`,
  `PaperLib.LeftAlia.bialgebraCompatExpr_coboundaryComul_eq`,
  `PaperLib.LeftAlia.isBialgebraCompat_coboundaryComul_iff`,
  `PaperLib.LeftAlia.isLeftAliaBialgebra_coboundaryComul_iff`,
  `PaperLib.LeftAlia.IsSkewSymmTensor.isLeftAliaBialgebra_coboundaryComul`.
- 3-dimensional witnesses over `ℚ`: `PaperLib.LeftAlia.triangularBracketRat`,
  `PaperLib.LeftAlia.isLeftAlia_triangularBracketRat`, `PaperLib.LeftAlia.triangularRMatrixRat`,
  `PaperLib.LeftAlia.isLeftAliaBialgebra_triangularRMatrixRat`,
  `PaperLib.LeftAlia.nonALYBERMatrixRat`,
  `PaperLib.LeftAlia.not_satisfiesALYBE_nonALYBERMatrixRat`,
  `PaperLib.LeftAlia.not_isLeftAliaCoalgebra_coboundaryComul_nonALYBERMatrixRat`.
-/

public section

open scoped TensorProduct

namespace PaperLib.LeftAlia

/-! ### 1. Skew-symmetric 2-tensors and symmetrized part -/

section SkewSymmTensor

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A 2-tensor `r : A ⊗[R] A` is *skew-symmetric* if `tensorSwap R A r + r = 0`. -/
@[expose] def IsSkewSymmTensor (r : A ⊗[R] A) : Prop :=
  tensorSwap R A r + r = 0

/-- Definitional unfolding of `PaperLib.LeftAlia.IsSkewSymmTensor`. -/
theorem isSkewSymmTensor_def (r : A ⊗[R] A) :
    IsSkewSymmTensor r ↔ tensorSwap R A r + r = 0 := Iff.rfl

@[simp, grind =] theorem isSkewSymmTensor_iff (r : A ⊗[R] A) :
    IsSkewSymmTensor r ↔ tensorSwap R A r + r = 0 := Iff.rfl

/-- Skew-symmetry is equivalent to `tensorSwap R A r = -r`. -/
theorem isSkewSymmTensor_iff_tensorSwap_eq_neg (r : A ⊗[R] A) :
    IsSkewSymmTensor r ↔ tensorSwap R A r = -r := by
  rw [isSkewSymmTensor_iff, add_eq_zero_iff_eq_neg]

/-- Extract `tensorSwap R A r = -r` from `IsSkewSymmTensor r`. -/
theorem IsSkewSymmTensor.tensorSwap_eq_neg {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) :
    tensorSwap R A r = -r :=
  (isSkewSymmTensor_iff_tensorSwap_eq_neg r).mp hr

/-- The zero 2-tensor is skew-symmetric. -/
theorem isSkewSymmTensor_zero : IsSkewSymmTensor (0 : A ⊗[R] A) := by simp

/-- Skew-symmetric tensors are closed under addition. -/
theorem IsSkewSymmTensor.add {r s : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (hs : IsSkewSymmTensor s) : IsSkewSymmTensor (r + s) := by
  rw [isSkewSymmTensor_iff] at hr hs ⊢
  rw [map_add, add_add_add_comm, hr, hs, zero_add]

/-- Skew-symmetric tensors are closed under negation. -/
theorem IsSkewSymmTensor.neg {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) :
    IsSkewSymmTensor (-r) := by
  rw [isSkewSymmTensor_iff] at hr ⊢
  rw [map_neg, ← neg_add, hr, neg_zero]

/-- Skew-symmetric tensors are closed under subtraction. -/
theorem IsSkewSymmTensor.sub {r s : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (hs : IsSkewSymmTensor s) : IsSkewSymmTensor (r - s) :=
  sub_eq_add_neg r s ▸ hr.add hs.neg

/-- Skew-symmetric tensors are closed under scalar multiplication. -/
theorem IsSkewSymmTensor.smul {r : A ⊗[R] A} (c : R) (hr : IsSkewSymmTensor r) :
    IsSkewSymmTensor (c • r) := by
  rw [isSkewSymmTensor_iff] at hr ⊢
  rw [map_smul, ← smul_add, hr, smul_zero]

/-- Every antisymmetrized pure tensor `a ⊗ₜ b - b ⊗ₜ a` is skew-symmetric. -/
theorem isSkewSymmTensor_tmul_sub (a b : A) : IsSkewSymmTensor (a ⊗ₜ[R] b - b ⊗ₜ[R] a) := by
  simp only [isSkewSymmTensor_iff, map_sub, tensorSwap_tmul]; abel

/-- Symmetrized part `r + tensorSwap R A r` of a 2-tensor `r : A ⊗[R] A`. -/
@[expose] def symmPart (r : A ⊗[R] A) : A ⊗[R] A :=
  r + tensorSwap R A r

/-- Definitional unfolding of `PaperLib.LeftAlia.symmPart`. -/
theorem symmPart_def (r : A ⊗[R] A) :
    symmPart r = r + tensorSwap R A r := rfl

@[simp, grind =] theorem symmPart_apply (r : A ⊗[R] A) :
    symmPart r = r + tensorSwap R A r := rfl

/-- `symmPart 0 = 0`. -/
theorem symmPart_zero : symmPart (0 : A ⊗[R] A) = 0 := by simp

/-- `symmPart` is additive. -/
theorem symmPart_add (r s : A ⊗[R] A) : symmPart (r + s) = symmPart r + symmPart s := by
  simp only [symmPart_apply, map_add]; abel

/-- `symmPart` preserves negation. -/
theorem symmPart_neg (r : A ⊗[R] A) : symmPart (-r) = -symmPart r := by
  simp only [symmPart_apply, map_neg]; abel

/-- `symmPart` is `R`-homogeneous. -/
theorem symmPart_smul (c : R) (r : A ⊗[R] A) : symmPart (c • r) = c • symmPart r := by
  simp only [symmPart_apply, map_smul, smul_add]

/-- Action of `PaperLib.LeftAlia.symmPart` on a pure 2-tensor `a ⊗ₜ b`. -/
theorem symmPart_tmul (a b : A) : symmPart (a ⊗ₜ[R] b) = a ⊗ₜ[R] b + b ⊗ₜ[R] a := by simp

/-- `r` is skew-symmetric if and only if `symmPart r = 0`. -/
theorem isSkewSymmTensor_iff_symmPart_eq_zero (r : A ⊗[R] A) :
    IsSkewSymmTensor r ↔ symmPart r = 0 := by
  rw [isSkewSymmTensor_iff, symmPart_apply, add_comm]

/-- For a skew-symmetric 2-tensor `r`, `symmPart r = 0`. -/
theorem IsSkewSymmTensor.symmPart_eq_zero {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) :
    symmPart r = 0 :=
  (isSkewSymmTensor_iff_symmPart_eq_zero r).mp hr

/-- Pairing `pairTensor2` with a skew-symmetric tensor is skew-symmetric in the dual functionals. -/
theorem IsSkewSymmTensor.pairTensor2_swap {r : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (a b : Module.Dual R A) : pairTensor2 b a r = -pairTensor2 a b r := by
  rw [← pairTensor2_tensorSwap a b r, hr.tensorSwap_eq_neg, map_neg]

end SkewSymmTensor

/-! ### 2. Left-Alia Yang--Baxter equation -/

section YangBaxterDef

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Polarized left-Alia Yang--Baxter bilinear operator
`(A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A)` sending `(a₁ ⊗ₜ b₁)` and `(a₂ ⊗ₜ b₂)`
to `((μ a₁ a₂) ⊗ₜ b₁) ⊗ₜ b₂ + (a₁ ⊗ₜ (μ a₂ b₁ - μ b₁ a₂)) ⊗ₜ b₂ - (a₁ ⊗ₜ a₂) ⊗ₜ (μ b₂ b₁)`. -/
@[expose] def alybeBilin (μ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  let reassoc := (TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap
  let swap23 := (TensorProduct.rightComm R A A A).toLinearMap.rTensor A ∘ₗ reassoc
  let term1 := (((TensorProduct.lift μ).rTensor A).rTensor A) ∘ₗ swap23
  let term2 :=
    (((TensorProduct.lift (μ.flip - μ)).lTensor A).rTensor A) ∘ₗ
      (TensorProduct.assoc R A A A).toLinearMap.rTensor A ∘ₗ reassoc
  let term3 :=
    (TensorProduct.lift μ.flip).lTensor (A ⊗[R] A) ∘ₗ
      (TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap ∘ₗ swap23
  (TensorProduct.mk R (A ⊗[R] A) (A ⊗[R] A)).compr₂ (term1 + term2 - term3)

/-- Definitional evaluation of `PaperLib.LeftAlia.alybeBilin` on pure 2-tensors. -/
theorem alybeBilin_def (μ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    alybeBilin μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      ((μ a₁ a₂) ⊗ₜ[R] b₁) ⊗ₜ[R] b₂ +
        (a₁ ⊗ₜ[R] (μ a₂ b₁ - μ b₁ a₂)) ⊗ₜ[R] b₂ -
        (a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (μ b₂ b₁) := by
  simp [alybeBilin]

@[simp, grind =] theorem alybeBilin_tmul_tmul (μ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    alybeBilin μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      ((μ a₁ a₂) ⊗ₜ[R] b₁) ⊗ₜ[R] b₂ +
        (a₁ ⊗ₜ[R] (μ a₂ b₁ - μ b₁ a₂)) ⊗ₜ[R] b₂ -
        (a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (μ b₂ b₁) :=
  alybeBilin_def μ a₁ b₁ a₂ b₂

/-- Pairing `pairTensor3 a b c` with `alybeBilin μ` on pure 2-tensors. -/
theorem pairTensor3_alybeBilin (μ : A →ₗ[R] A →ₗ[R] A) (a b c : Module.Dual R A)
    (a₁ b₁ a₂ b₂ : A) :
    pairTensor3 a b c (alybeBilin μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂)) =
      a (μ a₁ a₂) * b b₁ * c b₂ + a a₁ * b (μ a₂ b₁ - μ b₁ a₂) * c b₂ -
        a a₁ * b a₂ * c (μ b₂ b₁) := by
  simp [alybeBilin_tmul_tmul]

/-- Left-Alia Yang--Baxter tensor
`alybeTensor μ r = TensorProduct.lift (alybeBilin μ) (r ⊗ₜ[R] r)` in `((A ⊗[R] A) ⊗[R] A)`. -/
@[expose] def alybeTensor (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : (A ⊗[R] A) ⊗[R] A :=
  TensorProduct.lift (alybeBilin μ) (r ⊗ₜ[R] r)

/-- Definitional unfolding of `PaperLib.LeftAlia.alybeTensor`. -/
theorem alybeTensor_def (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    alybeTensor μ r = alybeBilin μ r r := rfl

@[simp, grind =] theorem alybeTensor_tmul (μ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    alybeTensor μ (a ⊗ₜ[R] b) =
      ((μ a a) ⊗ₜ[R] b) ⊗ₜ[R] b +
        (a ⊗ₜ[R] (μ a b - μ b a)) ⊗ₜ[R] b -
        (a ⊗ₜ[R] a) ⊗ₜ[R] (μ b b) := by
  simp [alybeTensor_def]

/-- Pairing `pairTensor3 a b c` with `alybeTensor μ` on a pure 2-tensor `x ⊗ₜ y`. -/
theorem pairTensor3_alybeTensor (μ : A →ₗ[R] A →ₗ[R] A) (a b c : Module.Dual R A) (x y : A) :
    pairTensor3 a b c (alybeTensor μ (x ⊗ₜ[R] y)) =
      a (μ x x) * b y * c y + a x * b (μ x y - μ y x) * c y -
        a x * b x * c (μ y y) := by
  rw [alybeTensor_def, pairTensor3_alybeBilin]

/-- `alybeTensor μ 0 = 0`. -/
theorem alybeTensor_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    alybeTensor μ (0 : A ⊗[R] A) = 0 := by
  simp [alybeTensor_def]

/-- `alybeTensor` vanishes for the zero bracket. -/
@[simp] theorem alybeTensor_zero_bracket (r : A ⊗[R] A) :
    alybeTensor (0 : A →ₗ[R] A →ₗ[R] A) r = 0 := by
  have h : alybeBilin (0 : A →ₗ[R] A →ₗ[R] A) = 0 :=
    TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ by simp
  rw [alybeTensor_def, h, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Polarization formula for `alybeTensor μ (r + s)`. -/
theorem alybeTensor_add (μ : A →ₗ[R] A →ₗ[R] A) (r s : A ⊗[R] A) :
    alybeTensor μ (r + s) =
      alybeTensor μ r + alybeBilin μ r s + alybeBilin μ s r + alybeTensor μ s := by
  simp only [alybeTensor_def, map_add, LinearMap.add_apply]
  abel

/-- Quadratic homogeneity `alybeTensor μ (c • r) = (c * c) • alybeTensor μ r`. -/
theorem alybeTensor_smul (μ : A →ₗ[R] A →ₗ[R] A) (c : R) (r : A ⊗[R] A) :
    alybeTensor μ (c • r) = (c * c) • alybeTensor μ r := by
  simp only [alybeTensor_def, map_smul, LinearMap.smul_apply, smul_smul]

/-- Invariance of `alybeTensor` under negation. -/
theorem alybeTensor_neg (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    alybeTensor μ (-r) = alybeTensor μ r := by
  simp only [alybeTensor_def, map_neg, LinearMap.neg_apply, neg_neg]

/-- Predicate that `r : A ⊗[R] A` solves the left-Alia Yang--Baxter equation
(`alybeTensor μ r = 0`). -/
@[expose] def SatisfiesALYBE (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : Prop :=
  alybeTensor μ r = 0

/-- Definitional unfolding of `PaperLib.LeftAlia.SatisfiesALYBE`. -/
theorem satisfiesALYBE_def (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    SatisfiesALYBE μ r ↔ alybeTensor μ r = 0 := Iff.rfl

@[simp, grind =] theorem satisfiesALYBE_iff (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    SatisfiesALYBE μ r ↔ alybeTensor μ r = 0 := Iff.rfl

/-- The zero 2-tensor satisfies the left-Alia Yang--Baxter equation for every bracket `μ`. -/
theorem satisfiesALYBE_zero (μ : A →ₗ[R] A →ₗ[R] A) : SatisfiesALYBE μ (0 : A ⊗[R] A) := by
  simp [alybeTensor_zero]

/-- Every 2-tensor satisfies the left-Alia Yang--Baxter equation for the zero bracket. -/
theorem satisfiesALYBE_zero_bracket (r : A ⊗[R] A) :
    SatisfiesALYBE (0 : A →ₗ[R] A →ₗ[R] A) r := by simp

/-- Solutions of the left-Alia Yang--Baxter equation are closed under scalar multiplication. -/
theorem SatisfiesALYBE.smul {μ : A →ₗ[R] A →ₗ[R] A} {r : A ⊗[R] A} (c : R)
    (hr : SatisfiesALYBE μ r) : SatisfiesALYBE μ (c • r) := by
  rw [satisfiesALYBE_iff] at hr ⊢; rw [alybeTensor_smul, hr, smul_zero]

/-- Solutions of the left-Alia Yang--Baxter equation are closed under negation. -/
theorem SatisfiesALYBE.neg {μ : A →ₗ[R] A →ₗ[R] A} {r : A ⊗[R] A} (hr : SatisfiesALYBE μ r) :
    SatisfiesALYBE μ (-r) := by
  rw [satisfiesALYBE_iff] at hr ⊢; rw [alybeTensor_neg, hr]

end YangBaxterDef

/-! ### 3. Coboundary comultiplication -/

section CoboundaryComul

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Coboundary comultiplication `coboundaryComul μ r : A →ₗ[R] A ⊗[R] A` attached to a 2-tensor
`r : A ⊗[R] A` via `PaperLib.LeftAlia.tensorInvAction μ`:
`coboundaryComul μ r x = tensorInvAction μ x r`. -/
@[expose] def coboundaryComul (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A :=
  (tensorInvAction μ).flip r

/-- Definitional unfolding of `PaperLib.LeftAlia.coboundaryComul`. -/
theorem coboundaryComul_def (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x : A) :
    coboundaryComul μ r x = tensorInvAction μ x r := rfl

@[grind =] theorem coboundaryComul_apply (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x : A) :
    coboundaryComul μ r x = tensorInvAction μ x r := rfl

@[simp, grind =] theorem coboundaryComul_tmul (μ : A →ₗ[R] A →ₗ[R] A) (a b x : A) :
    coboundaryComul μ (a ⊗ₜ[R] b) x = (μ a x - μ x a) ⊗ₜ[R] b - a ⊗ₜ[R] μ b x := by
  rw [coboundaryComul_apply, tensorInvAction_apply_tmul]

/-- `coboundaryComul μ 0 = 0`. -/
@[simp, grind =] theorem coboundaryComul_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    coboundaryComul μ (0 : A ⊗[R] A) = 0 := by
  ext x; simp [coboundaryComul_apply]

/-- `coboundaryComul 0 r = 0`. -/
@[simp, grind =] theorem coboundaryComul_zero_bracket (r : A ⊗[R] A) :
    coboundaryComul (0 : A →ₗ[R] A →ₗ[R] A) r = 0 := by
  have hflip : (0 : A →ₗ[R] A →ₗ[R] A).flip = 0 := rfl
  ext x
  rw [coboundaryComul_apply, tensorInvAction_def]
  simp [rightMul_def, leftMul_def, hflip]

/-- Additivity of `coboundaryComul` in the 2-tensor `r`. -/
theorem coboundaryComul_add (μ : A →ₗ[R] A →ₗ[R] A) (r s : A ⊗[R] A) :
    coboundaryComul μ (r + s) = coboundaryComul μ r + coboundaryComul μ s := by
  ext x; simp only [LinearMap.add_apply, coboundaryComul_apply, map_add]

/-- Scalar-linearity of `coboundaryComul` in the 2-tensor `r`. -/
theorem coboundaryComul_smul (μ : A →ₗ[R] A →ₗ[R] A) (c : R) (r : A ⊗[R] A) :
    coboundaryComul μ (c • r) = c • coboundaryComul μ r := by
  ext x; simp [coboundaryComul_apply]

/-- Negation under `coboundaryComul`. -/
theorem coboundaryComul_neg (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    coboundaryComul μ (-r) = -coboundaryComul μ r := by
  ext x; simp only [LinearMap.neg_apply, coboundaryComul_apply, map_neg]

/-- Subtraction under `coboundaryComul`. -/
theorem coboundaryComul_sub (μ : A →ₗ[R] A →ₗ[R] A) (r s : A ⊗[R] A) :
    coboundaryComul μ (r - s) = coboundaryComul μ r - coboundaryComul μ s := by
  rw [sub_eq_add_neg, coboundaryComul_add, coboundaryComul_neg, ← sub_eq_add_neg]

/-- A 2-tensor `r` is invariant on `(A, μ)` if and only if `coboundaryComul μ r = 0`. -/
theorem isInvariantTensor_iff_coboundaryComul_eq_zero (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    IsInvariantTensor μ r ↔ coboundaryComul μ r = 0 := by
  rw [isInvariantTensor_iff]
  exact ⟨fun h ↦ LinearMap.ext h, fun h x ↦ LinearMap.congr_fun h x⟩

end CoboundaryComul

/-! ### 4. Tensor characterizations of the left-Alia Yang--Baxter equation -/

section TensorCharacterization

/-- Injectivity of the cyclic permutation `tensorCycle R A`. -/
theorem tensorCycle_injective (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    Function.Injective (tensorCycle R A) :=
  Function.LeftInverse.injective (g := tensorCycle R A ∘ₗ tensorCycle R A) fun x ↦ by
    have h := LinearMap.congr_fun (tensorCycle_cube R A) x
    simpa [LinearMap.comp_apply] using h

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Bilinear tensor multiplication `mul12Tensor μ (a₁ ⊗ₜ b₁) (a₂ ⊗ₜ b₂) = ((μ a₁ a₂) ⊗ₜ b₁) ⊗ₜ b₂`
in `((A ⊗[R] A) ⊗[R] A)`. -/
@[expose] def mul12Tensor (μ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  (TensorProduct.mk R (A ⊗[R] A) (A ⊗[R] A)).compr₂
    ((((TensorProduct.lift μ).rTensor A).rTensor A) ∘ₗ
      (TensorProduct.rightComm R A A A).toLinearMap.rTensor A ∘ₗ
      (TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap)

/-- Definitional evaluation of `PaperLib.LeftAlia.mul12Tensor` on pure 2-tensors. -/
theorem mul12Tensor_def (μ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    mul12Tensor μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = ((μ a₁ a₂) ⊗ₜ[R] b₁) ⊗ₜ[R] b₂ := by
  simp [mul12Tensor]

@[simp, grind =] theorem mul12Tensor_tmul (μ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    mul12Tensor μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = ((μ a₁ a₂) ⊗ₜ[R] b₁) ⊗ₜ[R] b₂ :=
  mul12Tensor_def μ a₁ b₁ a₂ b₂

/-- Bilinear tensor multiplication `mul34Tensor μ (a₁ ⊗ₜ b₁) (a₂ ⊗ₜ b₂) = (a₁ ⊗ₜ a₂) ⊗ₜ (μ b₁ b₂)`
in `((A ⊗[R] A) ⊗[R] A)`. -/
@[expose] def mul34Tensor (μ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  (TensorProduct.mk R (A ⊗[R] A) (A ⊗[R] A)).compr₂
    ((TensorProduct.lift μ).lTensor (A ⊗[R] A) ∘ₗ
      (TensorProduct.assoc R (A ⊗[R] A) A A).toLinearMap ∘ₗ
      (TensorProduct.rightComm R A A A).toLinearMap.rTensor A ∘ₗ
      (TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap)

/-- Definitional evaluation of `PaperLib.LeftAlia.mul34Tensor` on pure 2-tensors. -/
theorem mul34Tensor_def (μ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    mul34Tensor μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = (a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (μ b₁ b₂) := by
  simp [mul34Tensor]

@[simp, grind =] theorem mul34Tensor_tmul (μ : A →ₗ[R] A →ₗ[R] A) (a₁ b₁ a₂ b₂ : A) :
    mul34Tensor μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = (a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (μ b₁ b₂) :=
  mul34Tensor_def μ a₁ b₁ a₂ b₂

private lemma lTensor_coboundaryComul_bilin (μ : A →ₗ[R] A →ₗ[R] A) (r₁ r₂ : A ⊗[R] A) :
    (coboundaryComul μ r₂).lTensor A r₁ =
      TensorProduct.assoc R A A A (alybeBilin μ r₁ r₂ - mul12Tensor μ r₁ r₂) := by
  let L : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
    { toFun := fun s₁ ↦
        { toFun := fun s₂ ↦ (coboundaryComul μ s₂).lTensor A s₁
          map_add' := fun s₂ s₂' ↦ by simp [coboundaryComul_add, LinearMap.lTensor_add]
          map_smul' := fun c s₂ ↦ by simp [coboundaryComul_smul, LinearMap.lTensor_smul] }
      map_add' := fun s₁ s₁' ↦ by ext s₂; simp
      map_smul' := fun c s₁ ↦ by ext s₂; simp }
  have hL :
      L = (alybeBilin μ - mul12Tensor μ).compr₂ (TensorProduct.assoc R A A A).toLinearMap := by
    refine TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ ?_
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LinearMap.lTensor_tmul, coboundaryComul_tmul, alybeBilin_tmul_tmul,
      mul12Tensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, map_add,
      TensorProduct.assoc_tmul]
    abel
  have hev := DFunLike.congr_fun (DFunLike.congr_fun hL r₁) r₂
  simpa [L] using hev

/-- Exact tensor identity equating `(coboundaryComul μ r).lTensor A r` with
`TensorProduct.assoc R A A A (alybeTensor μ r - mul12Tensor μ r r)`. -/
theorem lTensor_coboundaryComul_eq (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    (coboundaryComul μ r).lTensor A r =
      TensorProduct.assoc R A A A (alybeTensor μ r - mul12Tensor μ r r) :=
  lTensor_coboundaryComul_bilin μ r r

/-- `r` solves the left-Alia Yang--Baxter equation if and only if
`(coboundaryComul μ r).lTensor A r = -TensorProduct.assoc R A A A (mul12Tensor μ r r)`. -/
theorem satisfiesALYBE_iff_lTensor_coboundaryComul (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) :
    SatisfiesALYBE μ r ↔
      (coboundaryComul μ r).lTensor A r = -TensorProduct.assoc R A A A (mul12Tensor μ r r) := by
  rw [satisfiesALYBE_iff, lTensor_coboundaryComul_eq, map_sub, sub_eq_neg_self,
    LinearEquiv.map_eq_zero_iff]

private lemma tensorCycle_assoc_symm_lTensor_eq_rTensor_tensorSwap (f : A →ₗ[R] A ⊗[R] A)
    (s : A ⊗[R] A) :
    tensorCycle R A ((TensorProduct.assoc R A A A).symm (f.lTensor A s)) =
      f.rTensor A (tensorSwap R A s) := by
  refine TensorProduct.inductionOn s ?_ fun q₁ q₂ hq₁ hq₂ ↦ by simp only [map_add, hq₁, hq₂]
  intro a b
  simp only [LinearMap.lTensor_tmul, tensorSwap_tmul, LinearMap.rTensor_tmul]
  refine TensorProduct.inductionOn (f b) (fun u v ↦ by simp) fun t₁ t₂ ht₁ ht₂ ↦ by
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, ht₁, ht₂]

private lemma tensorCycle_mul12Tensor (μ : A →ₗ[R] A →ₗ[R] A) (r₁ r₂ : A ⊗[R] A) :
    tensorCycle R A (mul12Tensor μ r₁ r₂) =
      mul34Tensor μ (tensorSwap R A r₁) (tensorSwap R A r₂) := by
  let L₁ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
    (mul12Tensor μ).compr₂ (tensorCycle R A)
  let L₂ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
    ((mul34Tensor μ).comp (tensorSwap R A)).compl₂ (tensorSwap R A)
  have hL : L₁ = L₂ := TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ by
    simp [L₁, L₂]
  exact DFunLike.congr_fun (DFunLike.congr_fun hL r₁) r₂

/-- For any skew-symmetric 2-tensor `r`, `(coboundaryComul μ r).rTensor A r` equals
`mul34Tensor μ r r - tensorCycle R A (alybeTensor μ r)`. -/
theorem rTensor_coboundaryComul_eq (μ : A →ₗ[R] A →ₗ[R] A) {r : A ⊗[R] A}
    (hr : IsSkewSymmTensor r) :
    (coboundaryComul μ r).rTensor A r =
      mul34Tensor μ r r - tensorCycle R A (alybeTensor μ r) := by
  have h1 := congrArg (fun t ↦ tensorCycle R A ((TensorProduct.assoc R A A A).symm t))
    (lTensor_coboundaryComul_eq μ r)
  rw [tensorCycle_assoc_symm_lTensor_eq_rTensor_tensorSwap, hr.tensorSwap_eq_neg, map_neg,
    LinearEquiv.symm_apply_apply, map_sub, alybeTensor_def, tensorCycle_mul12Tensor,
    hr.tensorSwap_eq_neg] at h1
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at h1
  have h2 := congrArg Neg.neg h1
  rwa [neg_neg, neg_sub] at h2

/-- For a skew-symmetric 2-tensor `r`, `SatisfiesALYBE μ r` is equivalent to
`(coboundaryComul μ r).rTensor A r = mul34Tensor μ r r`. -/
theorem IsSkewSymmTensor.satisfiesALYBE_iff_rTensor_coboundaryComul {r : A ⊗[R] A}
    (hr : IsSkewSymmTensor r) (μ : A →ₗ[R] A →ₗ[R] A) :
    SatisfiesALYBE μ r ↔ (coboundaryComul μ r).rTensor A r = mul34Tensor μ r r := by
  rw [satisfiesALYBE_iff, rTensor_coboundaryComul_eq μ hr, sub_eq_self,
    (map_eq_zero_iff (tensorCycle R A) (tensorCycle_injective R A))]

end TensorCharacterization

/-! ### 5. Exact obstructions and triangular left-Alia bialgebra theorem -/

section CoboundaryBialgebra

section ObstructionDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Trilinear mismatch operator on `(x, r, symmPart r)` appearing in the coboundary coalgebra
obstruction for `coboundaryComul μ r`. On `(x, a ⊗ₜ b, s)` it evaluates to
`(tensorInvAction μ (μ a x - μ x a) s) ⊗ₜ b`
`+ (tensorSwap R A (tensorInvAction μ a s)) ⊗ₜ (μ b x)`
`+ (TensorProduct.assoc R A A A).symm (b ⊗ₜ ((rightMul μ a).rTensor A (tensorInvAction μ x s)))`
`+ (TensorProduct.assoc R A A A).symm (a ⊗ₜ (TensorProduct.map (rightMul μ b) (rightMul μ x) s))`
`+ (TensorProduct.assoc R A A A).symm (b ⊗ₜ (TensorProduct.map (rightMul μ a) (rightMul μ x) s))`.
-/
@[expose] def coboundaryCoalgMismatch (μ : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  let pullB : ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) ⊗[R] A :=
    (TensorProduct.assoc R A (A ⊗[R] A) A).symm.toLinearMap ∘ₗ
      (TensorProduct.comm R A (A ⊗[R] A)).toLinearMap.lTensor A ∘ₗ
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap
  let midMulFlip : ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
    ((TensorProduct.lift μ.flip).lTensor A).rTensor A ∘ₗ
      (TensorProduct.assoc R A A A).toLinearMap.rTensor A ∘ₗ
      (TensorProduct.assoc R (A ⊗[R] A) A A).symm.toLinearMap
  let invLift : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] A) := TensorProduct.lift (tensorInvAction μ)
  let act (x : A) : ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
    ((invLift ∘ₗ (rightMul μ x - leftMul μ x).rTensor (A ⊗[R] A)).rTensor A ∘ₗ pullB) +
      (((tensorSwap R A ∘ₗ invLift).rTensor A ∘ₗ pullB) ∘ₗ
        (((rightMul μ x).lTensor A).rTensor (A ⊗[R] A))) +
      (midMulFlip ∘ₗ TensorProduct.map (tensorSwap R A) (tensorInvAction μ x)) +
      (midMulFlip ∘ₗ ((rightMul μ x).lTensor A).lTensor (A ⊗[R] A)) +
      (midMulFlip ∘ₗ ((rightMul μ x).lTensor A).lTensor (A ⊗[R] A) ∘ₗ
        (tensorSwap R A).rTensor (A ⊗[R] A))
  { toFun := fun x ↦ (TensorProduct.mk R (A ⊗[R] A) (A ⊗[R] A)).compr₂ (act x)
    map_add' := fun x₁ x₂ ↦ by
      refine TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun u v ↦ ?_
      have hcomm : μ a (x₁ + x₂) - μ (x₁ + x₂) a =
          (μ a x₁ - μ x₁ a) + (μ a x₂ - μ x₂ a) := by
        simp only [map_add, LinearMap.add_apply]; abel
      simp only [act, pullB, midMulFlip, invLift, LinearMap.add_apply, LinearMap.compr₂_apply,
        TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.sub_apply, rightMul_apply,
        leftMul_apply, TensorProduct.lift.tmul, tensorSwap_tmul, TensorProduct.map_tmul,
        LinearMap.flip_apply]
      rw [hcomm]
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    map_smul' := fun c x ↦ by
      refine TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun u v ↦ ?_
      have hcomm : μ a (c • x) - μ (c • x) a = c • (μ a x - μ x a) := by
        simp only [map_smul, LinearMap.smul_apply, smul_sub]
      simp only [act, pullB, midMulFlip, invLift, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, TensorProduct.comm_tmul,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.sub_apply, rightMul_apply, leftMul_apply, TensorProduct.lift.tmul,
        tensorSwap_tmul, TensorProduct.map_tmul, LinearMap.flip_apply, RingHom.id_apply]
      rw [hcomm]
      simp only [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_add] }

/-- Definitional unfolding of `PaperLib.LeftAlia.coboundaryCoalgMismatch` on `x`, `a ⊗ₜ b`,
and `s`. -/
theorem coboundaryCoalgMismatch_def (μ : A →ₗ[R] A →ₗ[R] A) (x a b : A) (s : A ⊗[R] A) :
    coboundaryCoalgMismatch μ x (a ⊗ₜ[R] b) s =
      (tensorInvAction μ (μ a x - μ x a) s) ⊗ₜ[R] b +
        (tensorSwap R A (tensorInvAction μ a s)) ⊗ₜ[R] (μ b x) +
        (TensorProduct.assoc R A A A).symm
          (b ⊗ₜ[R] ((rightMul μ a).rTensor A (tensorInvAction μ x s))) +
        (TensorProduct.assoc R A A A).symm
          (a ⊗ₜ[R] (TensorProduct.map (rightMul μ b) (rightMul μ x) s)) +
        (TensorProduct.assoc R A A A).symm
          (b ⊗ₜ[R] (TensorProduct.map (rightMul μ a) (rightMul μ x) s)) := by
  refine TensorProduct.inductionOn s (fun u v ↦ ?_) (fun s₁ s₂ hs₁ hs₂ ↦ ?_)
  · simp only [coboundaryCoalgMismatch, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply,
      TensorProduct.mk_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, TensorProduct.comm_tmul,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.sub_apply, rightMul_apply, leftMul_apply, TensorProduct.lift.tmul,
      tensorSwap_tmul, TensorProduct.map_tmul, LinearMap.flip_apply, tensorInvAction_apply_tmul,
      map_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  · simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hs₁, hs₂]; abel

@[simp, grind =] theorem coboundaryCoalgMismatch_tmul (μ : A →ₗ[R] A →ₗ[R] A) (x a b : A)
    (s : A ⊗[R] A) :
    coboundaryCoalgMismatch μ x (a ⊗ₜ[R] b) s =
      (tensorInvAction μ (μ a x - μ x a) s) ⊗ₜ[R] b +
        (tensorSwap R A (tensorInvAction μ a s)) ⊗ₜ[R] (μ b x) +
        (TensorProduct.assoc R A A A).symm
          (b ⊗ₜ[R] ((rightMul μ a).rTensor A (tensorInvAction μ x s))) +
        (TensorProduct.assoc R A A A).symm
          (a ⊗ₜ[R] (TensorProduct.map (rightMul μ b) (rightMul μ x) s)) +
        (TensorProduct.assoc R A A A).symm
          (b ⊗ₜ[R] (TensorProduct.map (rightMul μ a) (rightMul μ x) s)) :=
  coboundaryCoalgMismatch_def μ x a b s

/-- Exact coalgebra obstruction for `(A, coboundaryComul μ r)` evaluated at `x : A`. -/
@[expose] def coboundaryCoalgObstruction (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x : A) :
    (A ⊗[R] A) ⊗[R] A :=
  ((LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A :
      ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A))
    ((rightMul μ x).lTensor (A ⊗[R] A)
        (TensorProduct.rightComm R A A A (alybeTensor μ r)) +
      coboundaryCoalgMismatch μ x r (symmPart r)))

/-- Definitional unfolding of `PaperLib.LeftAlia.coboundaryCoalgObstruction`. -/
theorem coboundaryCoalgObstruction_def (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x : A) :
    coboundaryCoalgObstruction μ r x =
      ((LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A :
          ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A))
        ((rightMul μ x).lTensor (A ⊗[R] A)
            (TensorProduct.rightComm R A A A (alybeTensor μ r)) +
          coboundaryCoalgMismatch μ x r (symmPart r))) := rfl

@[simp, grind =] theorem coboundaryCoalgObstruction_apply (μ : A →ₗ[R] A →ₗ[R] A)
    (r : A ⊗[R] A) (x : A) :
    coboundaryCoalgObstruction μ r x =
      ((LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A :
          ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A))
        ((rightMul μ x).lTensor (A ⊗[R] A)
            (TensorProduct.rightComm R A A A (alybeTensor μ r)) +
          coboundaryCoalgMismatch μ x r (symmPart r))) := rfl

/-- `coboundaryCoalgObstruction μ 0 x = 0`. -/
theorem coboundaryCoalgObstruction_zero (μ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    coboundaryCoalgObstruction μ (0 : A ⊗[R] A) x = 0 := by
  simp [alybeTensor_zero]

/-- `coboundaryCoalgObstruction 0 r x = 0`. -/
theorem coboundaryCoalgObstruction_zero_bracket (r : A ⊗[R] A) (x : A) :
    coboundaryCoalgObstruction (0 : A →ₗ[R] A →ₗ[R] A) r x = 0 := by
  have hflip : (0 : A →ₗ[R] A →ₗ[R] A).flip = 0 := rfl
  have hmis : coboundaryCoalgMismatch (0 : A →ₗ[R] A →ₗ[R] A) x = 0 := by
    refine TensorProduct.ext' fun a b ↦ TensorProduct.ext' fun u v ↦ ?_
    simp [rightMul_def, tensorInvAction_def, leftMul_def, hflip]
  simp [rightMul_def, hflip, hmis]

/-- For a skew-symmetric 2-tensor `r`, the coalgebra obstruction reduces to the cyclic sum of
`(rightMul μ x).lTensor (A ⊗[R] A) (TensorProduct.rightComm R A A A (alybeTensor μ r))`. -/
theorem IsSkewSymmTensor.coboundaryCoalgObstruction_eq {r : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (μ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    coboundaryCoalgObstruction μ r x =
      ((LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A :
          ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A))
        ((rightMul μ x).lTensor (A ⊗[R] A)
          (TensorProduct.rightComm R A A A (alybeTensor μ r)))) := by
  rw [coboundaryCoalgObstruction_def, hr.symmPart_eq_zero, map_zero, add_zero]

/-- Exact bialgebra compatibility obstruction for `(A, μ, coboundaryComul μ r)` evaluated at
`x, y : A`. -/
@[expose]
def coboundaryBialgObstruction (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x y : A) : A ⊗[R] A :=
  tensorSwap R A (tensorInvAction μ (μ x y - μ y x) (symmPart r)) -
    (rightMul μ y).lTensor A (tensorSwap R A (tensorInvAction μ x (symmPart r))) +
    (rightMul μ x).lTensor A (tensorSwap R A (tensorInvAction μ y (symmPart r)))

/-- Definitional unfolding of `PaperLib.LeftAlia.coboundaryBialgObstruction`. -/
theorem coboundaryBialgObstruction_def (μ : A →ₗ[R] A →ₗ[R] A) (r : A ⊗[R] A) (x y : A) :
    coboundaryBialgObstruction μ r x y =
      tensorSwap R A (tensorInvAction μ (μ x y - μ y x) (symmPart r)) -
        (rightMul μ y).lTensor A (tensorSwap R A (tensorInvAction μ x (symmPart r))) +
        (rightMul μ x).lTensor A (tensorSwap R A (tensorInvAction μ y (symmPart r))) := rfl

@[simp, grind =] theorem coboundaryBialgObstruction_apply (μ : A →ₗ[R] A →ₗ[R] A)
    (r : A ⊗[R] A) (x y : A) :
    coboundaryBialgObstruction μ r x y =
      tensorSwap R A (tensorInvAction μ (μ x y - μ y x) (symmPart r)) -
        (rightMul μ y).lTensor A (tensorSwap R A (tensorInvAction μ x (symmPart r))) +
        (rightMul μ x).lTensor A (tensorSwap R A (tensorInvAction μ y (symmPart r))) := rfl

/-- `coboundaryBialgObstruction μ 0 x y = 0`. -/
theorem coboundaryBialgObstruction_zero (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    coboundaryBialgObstruction μ (0 : A ⊗[R] A) x y = 0 := by
  simp

/-- `coboundaryBialgObstruction 0 r x y = 0`. -/
theorem coboundaryBialgObstruction_zero_bracket (r : A ⊗[R] A) (x y : A) :
    coboundaryBialgObstruction (0 : A →ₗ[R] A →ₗ[R] A) r x y = 0 := by
  have hflip : (0 : A →ₗ[R] A →ₗ[R] A).flip = 0 := rfl
  simp [rightMul_def, tensorInvAction_def, leftMul_def, hflip]

/-- For a skew-symmetric 2-tensor `r`, the bialgebra compatibility obstruction vanishes. -/
theorem IsSkewSymmTensor.coboundaryBialgObstruction_eq_zero {r : A ⊗[R] A}
    (hr : IsSkewSymmTensor r) (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    coboundaryBialgObstruction μ r x y = 0 := by
  rw [coboundaryBialgObstruction_def, hr.symmPart_eq_zero]
  simp

end ObstructionDefs

section MainTheorems

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private def tensorCycSum : ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
  LinearMap.id + tensorCycle R A + tensorCycle R A ∘ₗ tensorCycle R A

private lemma tensorCycSum_comp_cycle :
    (tensorCycSum (R := R) (A := A)) ∘ₗ tensorCycle R A = tensorCycSum := by
  refine TensorProduct.ext_threefold fun x y z ↦ ?_
  simp only [tensorCycSum, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    tensorCycle_tmul]
  abel

private lemma tensorCycSum_cyc_eq (u v w : A) :
    tensorCycSum ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = tensorCycSum ((v ⊗ₜ[R] w) ⊗ₜ[R] u) := by
  have h := LinearMap.congr_fun (tensorCycSum_comp_cycle (R := R) (A := A))
    ((u ⊗ₜ[R] v) ⊗ₜ[R] w)
  simpa [LinearMap.comp_apply, tensorCycle_tmul] using h.symm

private lemma tensorCycSum_cyc2_eq (u v w : A) :
    tensorCycSum ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = tensorCycSum ((w ⊗ₜ[R] u) ⊗ₜ[R] v) := by
  rw [tensorCycSum_cyc_eq, tensorCycSum_cyc_eq]

private def coalgLHSBilin (μ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) where
  toFun r₁ :=
    { toFun := fun r₂ ↦
        tensorCycSum
          ((((tensorSwap R A).rTensor A - LinearMap.id :
              ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A))
            ((coboundaryComul μ r₂).rTensor A (coboundaryComul μ r₁ x))))
      map_add' := fun r₂ r₂' ↦ by
        simp only [coboundaryComul_add, LinearMap.add_apply, LinearMap.rTensor_add, map_add]
      map_smul' := fun c r₂ ↦ by
        simp only [coboundaryComul_smul, LinearMap.smul_apply, LinearMap.rTensor_smul, map_smul,
          RingHom.id_apply] }
  map_add' r₁ r₁' := by
    refine LinearMap.ext fun r₂ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, coboundaryComul_add, map_add]
  map_smul' c r₁ := by
    refine LinearMap.ext fun r₂ ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, coboundaryComul_smul,
      map_smul, RingHom.id_apply]

private def coalgRHSBilin (μ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) where
  toFun r₁ :=
    { toFun := fun r₂ ↦
        -(tensorCycSum
          ((rightMul μ x).lTensor (A ⊗[R] A)
              (TensorProduct.rightComm R A A A (alybeBilin μ r₁ r₂)) +
            coboundaryCoalgMismatch μ x r₁ (symmPart r₂)))
      map_add' := fun r₂ r₂' ↦ by
        simp only [symmPart_add, map_add]; abel
      map_smul' := fun c r₂ ↦ by
        simp only [symmPart_smul, map_smul, ← smul_add, ← smul_neg, RingHom.id_apply] }
  map_add' r₁ r₁' := by
    refine LinearMap.ext fun r₂ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]; abel
  map_smul' c r₁ := by
    refine LinearMap.ext fun r₂ ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, ← smul_add,
      ← smul_neg, RingHom.id_apply]

private lemma coalgLHSBilin_diag (μ : A →ₗ[R] A →ₗ[R] A) (x : A) (r : A ⊗[R] A) :
    coalgLHSBilin μ x r r = coalgebraOperator (coboundaryComul μ r) x := by
  simp [coalgLHSBilin, coalgebraOperator_def, tensorCycSum]

private lemma coalgRHSBilin_diag (μ : A →ₗ[R] A →ₗ[R] A) (x : A) (r : A ⊗[R] A) :
    coalgRHSBilin μ x r r = -coboundaryCoalgObstruction μ r x := by
  simp [coalgRHSBilin, alybeTensor_def, tensorCycSum]

private lemma coalgDiff_inner_tmul (μ : A →ₗ[R] A →ₗ[R] A) (x a₁ b₁ a₂ b₂ : A) :
    (((tensorSwap R A).rTensor A - LinearMap.id :
        ((A ⊗[R] A) ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A))
        ((coboundaryComul μ (a₂ ⊗ₜ[R] b₂)).rTensor A (coboundaryComul μ (a₁ ⊗ₜ[R] b₁) x))) +
      ((rightMul μ x).lTensor (A ⊗[R] A)
          (TensorProduct.rightComm R A A A (alybeBilin μ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂))) +
        coboundaryCoalgMismatch μ x (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂ + b₂ ⊗ₜ[R] a₂)) =
      -(b₂ ⊗ₜ[R] (μ (μ a₁ x - μ x a₁) a₂)) ⊗ₜ[R] b₁ -
        ((μ (μ a₁ x - μ x a₁) b₂) ⊗ₜ[R] a₂) ⊗ₜ[R] b₁ -
        (a₂ ⊗ₜ[R] (μ a₁ b₂)) ⊗ₜ[R] (μ b₁ x) +
        (a₁ ⊗ₜ[R] b₂) ⊗ₜ[R] (μ (μ a₂ b₁ - μ b₁ a₂) x) +
        (b₁ ⊗ₜ[R] (μ (μ a₂ x - μ x a₂) a₁)) ⊗ₜ[R] b₂ +
        (b₁ ⊗ₜ[R] (μ (μ b₂ x - μ x b₂) a₁)) ⊗ₜ[R] a₂ +
        (a₁ ⊗ₜ[R] (μ a₂ b₁)) ⊗ₜ[R] (μ b₂ x) := by
  simp only [coboundaryComul_tmul, alybeBilin_tmul_tmul, coboundaryCoalgMismatch_tmul,
    tensorInvAction_apply_tmul, rightMul_apply, map_add, map_sub, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, tensorSwap_tmul,
    TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.rightComm_tmul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma coalgDiff_tmul_tmul (μ : A →ₗ[R] A →ₗ[R] A) (x a₁ b₁ a₂ b₂ : A) :
    (coalgLHSBilin μ x - coalgRHSBilin μ x) (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      tensorCycSum
        (-(b₂ ⊗ₜ[R] (μ (μ a₁ x - μ x a₁) a₂)) ⊗ₜ[R] b₁ -
          ((μ (μ a₁ x - μ x a₁) b₂) ⊗ₜ[R] a₂) ⊗ₜ[R] b₁ -
          (a₂ ⊗ₜ[R] (μ a₁ b₂)) ⊗ₜ[R] (μ b₁ x) +
          (a₁ ⊗ₜ[R] b₂) ⊗ₜ[R] (μ (μ a₂ b₁ - μ b₁ a₂) x) +
          (b₁ ⊗ₜ[R] (μ (μ a₂ x - μ x a₂) a₁)) ⊗ₜ[R] b₂ +
          (b₁ ⊗ₜ[R] (μ (μ b₂ x - μ x b₂) a₁)) ⊗ₜ[R] a₂ +
          (a₁ ⊗ₜ[R] (μ a₂ b₁)) ⊗ₜ[R] (μ b₂ x)) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply]
  dsimp only [coalgLHSBilin, coalgRHSBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [symmPart_tmul, sub_neg_eq_add, ← map_add, coalgDiff_inner_tmul]

private lemma symJacobi_rearrange {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) (a b x : A) :
    μ (μ a b - μ b a) x + μ (μ b x - μ x b) a - μ (μ a x - μ x a) b = 0 := by
  have h := (isLeftAlia_iff_symJacobi_eq_zero μ).mp hμ a b x
  rw [symJacobi_apply] at h
  have hsub : μ x a - μ a x = -(μ a x - μ x a) := by abel
  rwa [hsub, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg] at h

private lemma coalgDiff_symm_tmul {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (x a₁ b₁ a₂ b₂ : A) :
    (coalgLHSBilin μ x - coalgRHSBilin μ x) (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) +
      (coalgLHSBilin μ x - coalgRHSBilin μ x) (a₂ ⊗ₜ[R] b₂) (a₁ ⊗ₜ[R] b₁) = 0 := by
  rw [coalgDiff_tmul_tmul, coalgDiff_tmul_tmul]
  have hsj1 := symJacobi_rearrange hμ a₁ b₂ x
  have hsj2 := symJacobi_rearrange hμ a₂ b₁ x
  simp only [(tensorCycSum (R := R) (A := A)).map_add,
    (tensorCycSum (R := R) (A := A)).map_sub]
  rw [tensorCycSum_cyc2_eq (μ (μ a₁ x - μ x a₁) b₂) a₂ b₁,
    tensorCycSum_cyc2_eq (μ (μ a₂ x - μ x a₂) b₁) a₁ b₂,
    tensorCycSum_cyc_eq a₂ b₁ (μ (μ a₁ b₂ - μ b₂ a₁) x),
    tensorCycSum_cyc_eq a₁ b₂ (μ (μ a₂ b₁ - μ b₁ a₂) x)]
  simp only [← (tensorCycSum (R := R) (A := A)).map_add,
    ← (tensorCycSum (R := R) (A := A)).map_sub]
  have hsj_cyc :
      tensorCycSum
        ((b₁ ⊗ₜ[R]
            (μ (μ a₁ b₂ - μ b₂ a₁) x + μ (μ b₂ x - μ x b₂) a₁ -
              μ (μ a₁ x - μ x a₁) b₂)) ⊗ₜ[R] a₂ +
          (b₂ ⊗ₜ[R]
            (μ (μ a₂ b₁ - μ b₁ a₂) x + μ (μ b₁ x - μ x b₁) a₂ -
              μ (μ a₂ x - μ x a₂) b₁)) ⊗ₜ[R] a₁) = 0 := by
    simp only [hsj1, hsj2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]
  rw [← hsj_cyc]
  congr 1
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  abel

private lemma coalgDiff_diag_tmul {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (x u v : A) :
    (coalgLHSBilin μ x - coalgRHSBilin μ x) (u ⊗ₜ[R] v) (u ⊗ₜ[R] v) = 0 := by
  rw [coalgDiff_tmul_tmul]
  have hsj := symJacobi_rearrange hμ u v x
  simp only [(tensorCycSum (R := R) (A := A)).map_add,
    (tensorCycSum (R := R) (A := A)).map_sub]
  rw [tensorCycSum_cyc2_eq (μ (μ u x - μ x u) v) u v,
    tensorCycSum_cyc_eq u v (μ (μ u v - μ v u) x)]
  simp only [← (tensorCycSum (R := R) (A := A)).map_add,
    ← (tensorCycSum (R := R) (A := A)).map_sub]
  have hsj_cyc :
      tensorCycSum
        ((v ⊗ₜ[R] (μ (μ u v - μ v u) x + μ (μ v x - μ x v) u -
          μ (μ u x - μ x u) v)) ⊗ₜ[R] u) = 0 := by
    simp only [hsj, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  rw [← hsj_cyc]
  congr 1
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  abel

private lemma coalgDiff_diag {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (x : A) (r : A ⊗[R] A) :
    (coalgLHSBilin μ x - coalgRHSBilin μ x) r r = 0 := by
  let D : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] ((A ⊗[R] A) ⊗[R] A) :=
    coalgLHSBilin μ x - coalgRHSBilin μ x
  have hsymm : ∀ s t : A ⊗[R] A, D s t + D t s = 0 := by
    have hmap : D + D.flip = 0 := by
      refine TensorProduct.ext' fun a₁ b₁ ↦ TensorProduct.ext' fun a₂ b₂ ↦ ?_
      simp only [D, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply]
      exact coalgDiff_symm_tmul hμ x a₁ b₁ a₂ b₂
    intro s t
    exact DFunLike.congr_fun (DFunLike.congr_fun hmap s) t
  change D r r = 0
  refine TensorProduct.inductionOn (motive := fun q ↦ D q q = 0) r
    (fun u v ↦ coalgDiff_diag_tmul hμ x u v) (fun q₁ q₂ hq₁ hq₂ ↦ ?_)
  simp only [map_add, LinearMap.add_apply, hq₁, hq₂, zero_add, add_zero]
  exact hsymm q₂ q₁

/-- Exact identity expressing `coalgebraOperator (coboundaryComul μ r) x` as the negative of
`coboundaryCoalgObstruction μ r x` for any left-Alia algebra `(A, μ)` over `R`. -/
theorem coalgebraOperator_coboundaryComul_eq {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (r : A ⊗[R] A) (x : A) :
    coalgebraOperator (coboundaryComul μ r) x = -coboundaryCoalgObstruction μ r x := by
  have h := coalgDiff_diag hμ x r
  rwa [LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, coalgLHSBilin_diag,
    coalgRHSBilin_diag] at h

/-- For a left-Alia algebra `(A, μ)`, `(A, coboundaryComul μ r)` is a left-Alia `R`-coalgebra if
and only if `coboundaryCoalgObstruction μ r x = 0` for all `x : A`. -/
theorem isLeftAliaCoalgebra_coboundaryComul_iff {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (r : A ⊗[R] A) :
    IsLeftAliaCoalgebra (coboundaryComul μ r) ↔ ∀ x : A, coboundaryCoalgObstruction μ r x = 0 := by
  rw [isLeftAliaCoalgebra_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  · have hx := LinearMap.congr_fun h x
    rwa [LinearMap.zero_apply, coalgebraOperator_coboundaryComul_eq hμ, neg_eq_zero] at hx
  · rw [coalgebraOperator_coboundaryComul_eq hμ, h x, neg_zero, LinearMap.zero_apply]

private def bialgDiffLinear (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    (A ⊗[R] A) →ₗ[R] A ⊗[R] A where
  toFun r := bialgebraCompatExpr μ (coboundaryComul μ r) x y - coboundaryBialgObstruction μ r x y
  map_add' r s := by
    simp only [bialgebraCompatExpr_def, coboundaryBialgObstruction_def, coboundaryComul_add,
      symmPart_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, map_sub]
    abel
  map_smul' c r := by
    simp only [bialgebraCompatExpr_def, coboundaryBialgObstruction_def, coboundaryComul_smul,
      symmPart_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      RingHom.id_apply, map_add, map_sub, map_smul, smul_add, smul_sub]

/-- Exact identity equating `bialgebraCompatExpr μ (coboundaryComul μ r) x y` with
`coboundaryBialgObstruction μ r x y` for any left-Alia algebra `(A, μ)` over `R`. -/
theorem bialgebraCompatExpr_coboundaryComul_eq {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (r : A ⊗[R] A) (x y : A) :
    bialgebraCompatExpr μ (coboundaryComul μ r) x y = coboundaryBialgObstruction μ r x y := by
  rw [← sub_eq_zero]
  change bialgDiffLinear μ x y r = 0
  have hzero : bialgDiffLinear μ x y = 0 := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [bialgDiffLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      bialgebraCompatExpr_def, coboundaryBialgObstruction_def, LinearMap.sub_apply,
      LinearMap.id_apply, coboundaryComul_tmul, symmPart_tmul, tensorInvAction_apply_tmul,
      map_sub, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, tensorSwap_tmul,
      rightMul_apply]
    have ha := (isLeftAlia_iff_symJacobi_eq_zero μ).mp hμ x y a
    have hb := (isLeftAlia_iff_symJacobi_eq_zero μ).mp hμ x y b
    have hsj : symJacobi μ x y a ⊗ₜ[R] b + a ⊗ₜ[R] symJacobi μ x y b = 0 := by
      rw [ha, hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    rw [← hsj, symJacobi_apply, symJacobi_apply]
    simp only [map_sub, LinearMap.sub_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  exact DFunLike.congr_fun hzero r

/-- For a left-Alia algebra `(A, μ)`, `IsBialgebraCompat μ (coboundaryComul μ r)` holds if and only
if `coboundaryBialgObstruction μ r x y = 0` for all `x, y : A`. -/
theorem isBialgebraCompat_coboundaryComul_iff {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (r : A ⊗[R] A) :
    IsBialgebraCompat μ (coboundaryComul μ r) ↔
      ∀ x y : A, coboundaryBialgObstruction μ r x y = 0 := by
  rw [isBialgebraCompat_iff]
  exact forall₂_congr fun x y ↦ by rw [bialgebraCompatExpr_coboundaryComul_eq hμ]

/-- For a left-Alia algebra `(A, μ)`, `(A, μ, coboundaryComul μ r)` is a left-Alia `R`-bialgebra if
and only if both `coboundaryCoalgObstruction μ r` and `coboundaryBialgObstruction μ r` vanish
identically. -/
theorem isLeftAliaBialgebra_coboundaryComul_iff {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (r : A ⊗[R] A) :
    IsLeftAliaBialgebra μ (coboundaryComul μ r) ↔
      (∀ x : A, coboundaryCoalgObstruction μ r x = 0) ∧
        (∀ x y : A, coboundaryBialgObstruction μ r x y = 0) := by
  rw [isLeftAliaBialgebra_iff, isLeftAliaCoalgebra_coboundaryComul_iff hμ,
    isBialgebraCompat_coboundaryComul_iff hμ]
  exact ⟨fun ⟨_, hco, hb⟩ ↦ ⟨hco, hb⟩, fun ⟨hco, hb⟩ ↦ ⟨hμ, hco, hb⟩⟩

/-- For any skew-symmetric 2-tensor `r` on a left-Alia algebra `(A, μ)`, `coboundaryComul μ r`
satisfies the bialgebra compatibility condition. -/
theorem IsSkewSymmTensor.isBialgebraCompat_coboundaryComul {r : A ⊗[R] A}
    (hr : IsSkewSymmTensor r) {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsBialgebraCompat μ (coboundaryComul μ r) :=
  (isBialgebraCompat_coboundaryComul_iff hμ r).mpr fun x y ↦
    hr.coboundaryBialgObstruction_eq_zero μ x y

/-- For any skew-symmetric ALYBE solution `r` on a left-Alia algebra `(A, μ)`,
`coboundaryComul μ r` defines a left-Alia coalgebra. -/
theorem IsSkewSymmTensor.isLeftAliaCoalgebra_coboundaryComul {r : A ⊗[R] A}
    (hr : IsSkewSymmTensor r) {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (hyb : SatisfiesALYBE μ r) :
    IsLeftAliaCoalgebra (coboundaryComul μ r) :=
  (isLeftAliaCoalgebra_coboundaryComul_iff hμ r).mpr fun x ↦ by
    rw [hr.coboundaryCoalgObstruction_eq, (satisfiesALYBE_iff μ r).mp hyb, map_zero, map_zero,
      map_zero]

/-- **Triangular left-Alia bialgebra theorem**: if `r : A ⊗[R] A` is a skew-symmetric solution of
the left-Alia Yang--Baxter equation on a left-Alia `R`-algebra `(A, μ)`, then
`(A, μ, coboundaryComul μ r)` is a left-Alia `R`-bialgebra. -/
theorem IsSkewSymmTensor.isLeftAliaBialgebra_coboundaryComul {r : A ⊗[R] A}
    (hr : IsSkewSymmTensor r) {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (hyb : SatisfiesALYBE μ r) :
    IsLeftAliaBialgebra μ (coboundaryComul μ r) :=
  ⟨hμ, hr.isLeftAliaCoalgebra_coboundaryComul hμ hyb, hr.isBialgebraCompat_coboundaryComul hμ⟩

end MainTheorems
end CoboundaryBialgebra

/-! ### 6. Concrete 3-dimensional positive and negative witnesses over `ℚ` -/

section Witnesses

private def e₀Rat : Fin 3 → ℚ := Pi.single (0 : Fin 3) (1 : ℚ)

private def e₁Rat : Fin 3 → ℚ := Pi.single (1 : Fin 3) (1 : ℚ)

/-- A concrete 3-dimensional non-commutative, non-alternating left-Alia bracket on `Fin 3 → ℚ`
defined on basis vectors by `[e₀, e₁] = e₁`, `[e₁, e₀] = 2 e₁`, `[e₀, e₂] = e₂`,
`[e₂, e₀] = 2 e₂`, and all remaining basis products zero. -/
@[expose] def triangularBracketRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y k ↦
      match k with
      | 0 => 0
      | 1 => x 0 * y 1 + 2 * (x 1 * y 0)
      | 2 => x 0 * y 2 + 2 * (x 2 * y 0))
    (fun x₁ x₂ y ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun r x y ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun r x y ↦ by ext k; fin_cases k <;> simp <;> ring)

/-- Definitional unfolding of `PaperLib.LeftAlia.triangularBracketRat`. -/
theorem triangularBracketRat_def (x y : Fin 3 → ℚ) (k : Fin 3) :
    triangularBracketRat x y k =
      match k with
      | 0 => 0
      | 1 => x 0 * y 1 + 2 * (x 1 * y 0)
      | 2 => x 0 * y 2 + 2 * (x 2 * y 0) := by
  fin_cases k <;> rfl

@[simp, grind =] theorem triangularBracketRat_apply_zero (x y : Fin 3 → ℚ) :
    triangularBracketRat x y 0 = 0 := rfl

@[simp, grind =] theorem triangularBracketRat_apply_one (x y : Fin 3 → ℚ) :
    triangularBracketRat x y 1 = x 0 * y 1 + 2 * (x 1 * y 0) := rfl

@[simp, grind =] theorem triangularBracketRat_apply_two (x y : Fin 3 → ℚ) :
    triangularBracketRat x y 2 = x 0 * y 2 + 2 * (x 2 * y 0) := rfl

/-- `triangularBracketRat` defines a left-Alia algebra on `Fin 3 → ℚ`. -/
theorem isLeftAlia_triangularBracketRat : IsLeftAlia triangularBracketRat := by
  intro x y z
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triangularBracketRat_apply_zero,
      triangularBracketRat_apply_one, triangularBracketRat_apply_two, Pi.add_apply] <;>
    ring

/-- `triangularBracketRat` is not commutative. -/
theorem not_comm_triangularBracketRat :
    ¬ ∀ x y : Fin 3 → ℚ, triangularBracketRat x y = triangularBracketRat y x := by
  intro h
  have h1 := congrFun (h e₀Rat e₁Rat) 1
  simp [e₀Rat, e₁Rat] at h1

/-- `triangularBracketRat` is not alternating (hence not a Lie bracket). -/
theorem not_alternating_triangularBracketRat :
    ¬ ∀ x : Fin 3 → ℚ, triangularBracketRat x x = 0 := by
  intro h
  have h1 := congrFun (h (e₀Rat + e₁Rat)) 1
  simp [e₀Rat, e₁Rat] at h1
  norm_num at h1

/-- Skew-symmetric classical `r`-matrix `e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `Fin 3 → ℚ`. -/
@[expose] def triangularRMatrixRat : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ) -
    Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ)

/-- Definitional unfolding of `PaperLib.LeftAlia.triangularRMatrixRat`. -/
theorem triangularRMatrixRat_def :
    triangularRMatrixRat =
      Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ) -
        Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ) := rfl

/-- `triangularRMatrixRat` is nonzero. -/
theorem triangularRMatrixRat_ne_zero : triangularRMatrixRat ≠ 0 := by
  intro h
  have hp := congrArg (pairTensor2 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3))) h
  simp [triangularRMatrixRat_def] at hp

/-- `triangularRMatrixRat` is skew-symmetric. -/
theorem isSkewSymmTensor_triangularRMatrixRat : IsSkewSymmTensor triangularRMatrixRat :=
  isSkewSymmTensor_tmul_sub _ _

/-- `triangularRMatrixRat` solves the ALYBE for `triangularBracketRat` via nontrivial cancellation
between nonzero terms. -/
theorem satisfiesALYBE_triangularRMatrixRat :
    SatisfiesALYBE triangularBracketRat triangularRMatrixRat := by
  rw [satisfiesALYBE_iff, triangularRMatrixRat_def, alybeTensor_def]
  have h00 : triangularBracketRat e₀Rat e₀Rat = 0 := by
    ext k; fin_cases k <;> simp [e₀Rat]
  have h11 : triangularBracketRat e₁Rat e₁Rat = 0 := by
    ext k; fin_cases k <;> simp [e₁Rat]
  have h01 : triangularBracketRat e₀Rat e₁Rat = e₁Rat := by
    ext k; fin_cases k <;> simp [e₀Rat, e₁Rat]
  have h10 : triangularBracketRat e₁Rat e₀Rat = (2 : ℚ) • e₁Rat := by
    ext k; fin_cases k <;> simp [e₀Rat, e₁Rat]
  change alybeBilin triangularBracketRat (e₀Rat ⊗ₜ[ℚ] e₁Rat - e₁Rat ⊗ₜ[ℚ] e₀Rat)
      (e₀Rat ⊗ₜ[ℚ] e₁Rat - e₁Rat ⊗ₜ[ℚ] e₀Rat) = 0
  simp only [map_sub, LinearMap.sub_apply, alybeBilin_tmul_tmul, h00, h11, h01, h10,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_self, zero_add, sub_zero]
  simp only [two_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]
  have hdiff1 : e₁Rat - (e₁Rat + e₁Rat) = -e₁Rat := by abel
  have hdiff2 : e₁Rat + e₁Rat - e₁Rat = e₁Rat := by abel
  rw [hdiff1, hdiff2, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  abel

/-- The coboundary comultiplication attached to `triangularRMatrixRat` on `triangularBracketRat`
is nonzero. -/
theorem coboundaryComul_triangularRMatrixRat_ne_zero :
    coboundaryComul triangularBracketRat triangularRMatrixRat ≠ 0 := by
  intro h
  have hp := congrArg
    (pairTensor2 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3)))
    (LinearMap.congr_fun h e₀Rat)
  rw [triangularRMatrixRat_def, coboundaryComul_sub, LinearMap.sub_apply] at hp
  simp only [LinearMap.zero_apply, map_zero, map_sub, coboundaryComul_tmul, pairTensor2_tmul,
    LinearMap.proj_apply, e₀Rat] at hp
  norm_num [triangularBracketRat_apply_zero, triangularBracketRat_apply_one] at hp

/-- Positive 3D triangular witness: `(Fin 3 → ℚ, triangularBracketRat, coboundaryComul ...)`
is a nontrivial non-abelian, non-Lie triangular left-Alia bialgebra over `ℚ`. -/
theorem isLeftAliaBialgebra_triangularRMatrixRat :
    IsLeftAliaBialgebra triangularBracketRat
      (coboundaryComul triangularBracketRat triangularRMatrixRat) :=
  isSkewSymmTensor_triangularRMatrixRat.isLeftAliaBialgebra_coboundaryComul
    isLeftAlia_triangularBracketRat satisfiesALYBE_triangularRMatrixRat

/-- Skew-symmetric 2-tensor `e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `Fin 3 → ℚ`, serving as a negative
witness for `witnessBracketRat`. -/
@[expose] def nonALYBERMatrixRat : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ) -
    Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ)

/-- Definitional unfolding of `PaperLib.LeftAlia.nonALYBERMatrixRat`. -/
theorem nonALYBERMatrixRat_def :
    nonALYBERMatrixRat =
      Pi.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 3) (1 : ℚ) -
        Pi.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 3) (1 : ℚ) := rfl

/-- `nonALYBERMatrixRat` is skew-symmetric. -/
theorem isSkewSymmTensor_nonALYBERMatrixRat : IsSkewSymmTensor nonALYBERMatrixRat :=
  isSkewSymmTensor_tmul_sub _ _

/-- Negative ALYBE witness: `nonALYBERMatrixRat` is skew-symmetric yet fails the ALYBE on
`witnessBracketRat`. -/
theorem not_satisfiesALYBE_nonALYBERMatrixRat :
    ¬ SatisfiesALYBE witnessBracketRat nonALYBERMatrixRat := by
  intro h
  rw [satisfiesALYBE_iff, nonALYBERMatrixRat_def, alybeTensor_def] at h
  have hp := congrArg
    (pairTensor3 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (0 : Fin 3))
      (LinearMap.proj (2 : Fin 3))) h
  change pairTensor3 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (0 : Fin 3))
      (LinearMap.proj (2 : Fin 3))
      (alybeBilin witnessBracketRat (e₀Rat ⊗ₜ[ℚ] e₁Rat - e₁Rat ⊗ₜ[ℚ] e₀Rat)
        (e₀Rat ⊗ₜ[ℚ] e₁Rat - e₁Rat ⊗ₜ[ℚ] e₀Rat)) = 0 at hp
  simp only [map_sub, LinearMap.sub_apply, pairTensor3_alybeBilin, LinearMap.proj_apply] at hp
  norm_num [e₀Rat, e₁Rat, witnessBracketRat_apply_zero, witnessBracketRat_apply_one,
    witnessBracketRat_apply_two] at hp

private lemma pairTensor3_lTensor_rightComm {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (a b c : Module.Dual R A) (f : A →ₗ[R] A) (t : (A ⊗[R] A) ⊗[R] A) :
    pairTensor3 a b c (f.lTensor (A ⊗[R] A) (TensorProduct.rightComm R A A A t)) =
      pairTensor3 a (f.dualMap c) b t := by
  have h : (pairTensor3 a b c ∘ₗ f.lTensor (A ⊗[R] A) ∘ₗ
      (TensorProduct.rightComm R A A A).toLinearMap) = pairTensor3 a (f.dualMap c) b :=
    TensorProduct.ext_threefold fun x y z ↦ by
      simp [LinearMap.dualMap_apply, mul_assoc, mul_comm, mul_left_comm]
  exact LinearMap.congr_fun h t

/-- Negative coboundary coalgebra witness: `coboundaryComul witnessBracketRat nonALYBERMatrixRat`
fails `IsLeftAliaCoalgebra` (and hence fails `IsLeftAliaBialgebra`). -/
theorem not_isLeftAliaCoalgebra_coboundaryComul_nonALYBERMatrixRat :
    ¬ IsLeftAliaCoalgebra (coboundaryComul witnessBracketRat nonALYBERMatrixRat) := by
  intro h
  have hobs := (isLeftAliaCoalgebra_coboundaryComul_iff isLeftAlia_witnessBracketRat
    nonALYBERMatrixRat).mp h e₀Rat
  rw [isSkewSymmTensor_nonALYBERMatrixRat.coboundaryCoalgObstruction_eq] at hobs
  have hp := congrArg
    (pairTensor3 (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3))
      (LinearMap.proj (2 : Fin 3))) hobs
  simp only [LinearMap.add_apply, LinearMap.id_apply, pairTensor3_tensorCycle,
    LinearMap.comp_apply, map_add, map_zero, pairTensor3_lTensor_rightComm] at hp
  rw [nonALYBERMatrixRat_def, alybeTensor_def] at hp
  change _ = (0 : ℚ) at hp
  simp only [map_sub, LinearMap.sub_apply, pairTensor3_alybeBilin, LinearMap.dualMap_apply,
    LinearMap.proj_apply, rightMul_apply] at hp
  norm_num [e₀Rat, e₁Rat, witnessBracketRat_apply_zero, witnessBracketRat_apply_one,
    witnessBracketRat_apply_two] at hp

/-- `nonALYBERMatrixRat` satisfies `IsBialgebraCompat` on `witnessBracketRat` by skew-symmetry,
yet fails `IsLeftAliaBialgebra`. -/
theorem not_isLeftAliaBialgebra_coboundaryComul_nonALYBERMatrixRat :
    IsBialgebraCompat witnessBracketRat (coboundaryComul witnessBracketRat nonALYBERMatrixRat) ∧
      ¬ IsLeftAliaBialgebra witnessBracketRat
        (coboundaryComul witnessBracketRat nonALYBERMatrixRat) :=
  ⟨isSkewSymmTensor_nonALYBERMatrixRat.isBialgebraCompat_coboundaryComul
      isLeftAlia_witnessBracketRat,
    fun h ↦ not_isLeftAliaCoalgebra_coboundaryComul_nonALYBERMatrixRat h.isLeftAliaCoalgebra⟩

end Witnesses

end PaperLib.LeftAlia
