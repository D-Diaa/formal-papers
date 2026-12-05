module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Matrix-Valued Reproducing Kernels and Linear Differential Operators

This module develops matrix-valued positive-definite kernels
$K : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^{Q \times Q}$ on subsets
$X \subseteq \mathbb{R}^d$, their canonical operator-valued reproducing kernel Hilbert space
realization via `Mathlib`'s `RKHS.OfKernel`, within-set partial derivatives and mixed
$\mathcal{C}^{s, s}$ regularity, and linear differential operators $O_{1, s}$ and $O_{Q, s}$.

## Main declarations

- Matrix-valued kernels & `RKHS` bridge (`RKHS`):
  `IsMatrixKernel`, `MatrixKernel.toOperatorKernel`, `posSemidef_toOperatorKernel`,
  `MatrixVRKHS`, `IsMatrixKernelRepresentation`, `isMatrixKernelRepresentation_ofKernel`.
- Zero-extension, within-set partial derivatives, and mixed $\mathcal{C}^{s, s}$ regularity:
  `extendByZero`, `partialDerivWithin`, `multiPartialDerivWithin`, `mixedPartialDerivWithin`,
  `IsMixedContDiffOn`, `ContDiffOn.isMixedContDiffOn`.
- Linear differential operators:
  `ScalarDiffOp`, `ScalarDiffOp.apply`, `VectorDiffOp`, `VectorDiffOp.apply`,
  `VectorDiffOp.applyKernelLeft`, `VectorDiffOp.applyKernelPair`,
  `VectorDiffOp.applyKernelPair_eq_apply_applyKernelLeft`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix ContDiff InnerProductSpace

namespace RKHS

noncomputable section

/-! ### 1. Matrix-Valued Kernels and Operator-Valued RKHS Bridge -/

section MatrixKernel

/-- A symmetric matrix-valued kernel
`K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ` that is
positive semidefinite on `X : Set (EuclideanSpace ℝ (Fin d))`. -/
@[ext]
structure IsMatrixKernel {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ) :
    Prop where
  /-- Symmetry of the matrix kernel: `K x y = (K y x)ᵀ`. -/
  symm : ∀ x y, K x y = (K y x)ᵀ
  /-- Positive semidefiniteness on finite point sets in `X`. -/
  posSemidef : ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin N → Fin Q → ℝ),
    (∀ n, x n ∈ X) →
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin Q, ∑ q : Fin Q,
      v i p * K (x i) (x j) p q * v j q

/-- Entrywise symmetry of a matrix kernel: `K x y p q = K y x q p`. -/
theorem IsMatrixKernel.symm_apply {d Q : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMatrixKernel X K) (x y : EuclideanSpace ℝ (Fin d)) (p q : Fin Q) :
    K x y p q = K y x q p := by
  have h := congrArg (fun M : Matrix (Fin Q) (Fin Q) ℝ ↦ M p q) (hK.symm x y)
  simpa only [Matrix.transpose_apply] using h

/-- Operator-valued kernel matrix
`X × X → (EuclideanSpace ℝ (Fin Q) →L[ℝ] EuclideanSpace ℝ (Fin Q))` induced by a matrix-valued
kernel `K` on `X`. -/
def MatrixKernel.toOperatorKernel {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ) :
    Matrix X X (EuclideanSpace ℝ (Fin Q) →L[ℝ] EuclideanSpace ℝ (Fin Q)) :=
  Matrix.of fun x y ↦ (Matrix.toEuclideanLin (K x.1 y.1)).toContinuousLinearMap

/-- Definitional unfolding of `MatrixKernel.toOperatorKernel`. -/
theorem MatrixKernel.toOperatorKernel_def {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ) :
    MatrixKernel.toOperatorKernel X K =
      Matrix.of fun x y ↦ (Matrix.toEuclideanLin (K x.1 y.1)).toContinuousLinearMap :=
  rfl

/-- Entry evaluation of `MatrixKernel.toOperatorKernel`. -/
@[simp, grind =]
theorem MatrixKernel.toOperatorKernel_apply {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (x y : X) :
    MatrixKernel.toOperatorKernel X K x y =
      (Matrix.toEuclideanLin (K x.1 y.1)).toContinuousLinearMap :=
  rfl

/-- Inner product formula for `MatrixKernel.toOperatorKernel X K x y`. -/
theorem MatrixKernel.toOperatorKernel_inner {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (x y : X) (u w : EuclideanSpace ℝ (Fin Q)) :
    ⟪MatrixKernel.toOperatorKernel X K x y u, w⟫_ℝ =
      ∑ p : Fin Q, ∑ q : Fin Q, w p * K x.1 y.1 p q * u q := by
  simp only [MatrixKernel.toOperatorKernel_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Evaluating `MatrixKernel.toOperatorKernel X K x y` on standard basis vectors recovers
the matrix entries `K x.1 y.1 p q`. -/
theorem MatrixKernel.toOperatorKernel_inner_single {d Q : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (x y : X) (p q : Fin Q) :
    ⟪MatrixKernel.toOperatorKernel X K x y (EuclideanSpace.single q 1),
      EuclideanSpace.single p 1⟫_ℝ = K x.1 y.1 p q := by
  rw [MatrixKernel.toOperatorKernel_inner]
  simp [PiLp.single_apply]

/-- Symmetry of `K` implies Hermiticity of `MatrixKernel.toOperatorKernel X K`. -/
theorem isHermitian_toOperatorKernel {d Q : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMatrixKernel X K) :
    (MatrixKernel.toOperatorKernel X K).IsHermitian := by
  ext x y : 1
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
  simp only [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm, MatrixKernel.toOperatorKernel_inner,
    MatrixKernel.toOperatorKernel_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hK.symm_apply x.1 y.1 p q]
  ring

/-- Positive semidefiniteness of `MatrixKernel.toOperatorKernel X K` for any matrix kernel `K`
on `X`. -/
theorem posSemidef_toOperatorKernel {d Q : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMatrixKernel X K) :
    (MatrixKernel.toOperatorKernel X K).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨isHermitian_toOperatorKernel hK, fun vv ↦ ?_⟩
  let N : ℕ := vv.support.card
  let e : vv.support ≃ Fin N := vv.support.equivFin
  let pts : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (e.symm i).1.1
  let vecs : Fin N → Fin Q → ℝ := fun i p ↦ vv (e.symm i).1 p
  have hpts : ∀ i, pts i ∈ X := fun i ↦ (e.symm i).1.2
  have hpsd := hK.posSemidef N pts vecs hpts
  rw [RCLike.re_to_real]
  simp only [Finsupp.sum]
  simp_rw [MatrixKernel.toOperatorKernel_inner]
  have h1 : ∀ a ∈ vv.support,
      (∑ b ∈ vv.support, ∑ p : Fin Q, ∑ q : Fin Q,
        (vv b) p * K b.1 a.1 p q * (vv a) q) =
      ∑ i : Fin N, ∑ p : Fin Q, ∑ q : Fin Q,
        vecs i p * K (pts i) a.1 p q * (vv a) q := fun a _ ↦ by
    rw [← Finset.sum_coe_sort vv.support]
    exact (Equiv.sum_comp e.symm fun z : vv.support ↦
      ∑ p : Fin Q, ∑ q : Fin Q, (vv z.1) p * K z.1.1 a.1 p q * (vv a) q).symm
  rw [Finset.sum_congr rfl h1, ← Finset.sum_coe_sort vv.support]
  rw [← Equiv.sum_comp e.symm fun z : vv.support ↦
    ∑ i : Fin N, ∑ p : Fin Q, ∑ q : Fin Q, vecs i p * K (pts i) z.1.1 p q * (vv z.1) q]
  rw [Finset.sum_comm]
  exact hpsd

/-- `Fact` instance providing positive semidefiniteness of `MatrixKernel.toOperatorKernel X K`
when `[Fact (IsMatrixKernel X K)]` is in scope. -/
instance instFactPosSemidefToOperatorKernel {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    [hK : Fact (IsMatrixKernel X K)] :
    Fact (MatrixKernel.toOperatorKernel X K).PosSemidef :=
  ⟨posSemidef_toOperatorKernel hK.elim⟩

/-- Canonical vector-valued reproducing kernel Hilbert space `MatrixVRKHS X K hK` associated with a
matrix-valued kernel `K` on `X`, realized via Mathlib's `RKHS.OfKernel`. -/
abbrev MatrixVRKHS {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (hK : IsMatrixKernel X K) : Type :=
  @RKHS.OfKernel (𝕜 := ℝ) (X := X) (V := EuclideanSpace ℝ (Fin Q)) _ _ _ _
    (MatrixKernel.toOperatorKernel X K) ⟨posSemidef_toOperatorKernel hK⟩

/-- Predicate asserting that a vector-valued reproducing kernel Hilbert space `H` over `X`
represents the matrix-valued kernel `K`, i.e. the matrix entries of `RKHS.kernel H x y` in the
standard basis equal `K x.1 y.1 p q`. -/
def IsMatrixKernelRepresentation {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))] : Prop :=
  ∀ (x y : X) (p q : Fin Q),
    ⟪RKHS.kernel H x y (EuclideanSpace.single q 1), EuclideanSpace.single p 1⟫_ℝ = K x.1 y.1 p q

/-- Definitional unfolding of `IsMatrixKernelRepresentation`. -/
theorem isMatrixKernelRepresentation_def {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))] :
    IsMatrixKernelRepresentation X K H ↔
      ∀ (x y : X) (p q : Fin Q),
        ⟪RKHS.kernel H x y (EuclideanSpace.single q 1), EuclideanSpace.single p 1⟫_ℝ =
          K x.1 y.1 p q :=
  Iff.rfl

/-- The canonical space `MatrixVRKHS X K hK` represents `K`. -/
theorem isMatrixKernelRepresentation_ofKernel {d Q : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (hK : IsMatrixKernel X K) :
    IsMatrixKernelRepresentation X K (MatrixVRKHS X K hK) := by
  intro x y p q
  let _ : Fact (MatrixKernel.toOperatorKernel X K).PosSemidef :=
    ⟨posSemidef_toOperatorKernel hK⟩
  rw [RKHS.OfKernel.kernel_ofKernel]
  exact MatrixKernel.toOperatorKernel_inner_single X K x y p q

/-- Coordinate evaluation of a kernel vector `RKHS.kerFun H y (EuclideanSpace.single q 1)` under
`IsMatrixKernelRepresentation`. -/
theorem IsMatrixKernelRepresentation.kerFun_apply_single {d Q : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) (x y : X) (p q : Fin Q) :
    (RKHS.kerFun H y (EuclideanSpace.single q 1) x) p = K x.1 y.1 p q := by
  rw [RKHS.kerFun_apply, ← EuclideanSpace.inner_basisFun_real (Fin Q) _ p,
    EuclideanSpace.basisFun_apply]
  exact hRep x y p q

/-- Inner product between standard kernel vectors `RKHS.kerFun H x' (EuclideanSpace.single p 1)`
and `RKHS.kerFun H x (EuclideanSpace.single q 1)` under `IsMatrixKernelRepresentation`. -/
theorem IsMatrixKernelRepresentation.inner_kerFun_single {d Q : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) (x' x : X) (p q : Fin Q) :
    ⟪RKHS.kerFun H x' (EuclideanSpace.single p 1),
      RKHS.kerFun H x (EuclideanSpace.single q 1)⟫_ℝ = K x'.1 x.1 p q := by
  rw [RKHS.kerFun_inner, ← hRep.kerFun_apply_single x' x p q,
    ← EuclideanSpace.inner_basisFun_real (Fin Q) _ p, EuclideanSpace.basisFun_apply,
    real_inner_comm]

end MatrixKernel

/-! ### 2. Zero-Extension, Within-Set Partial Derivatives, and Mixed `C^{s,s}` Regularity -/

section PartialDerivatives

/-- Zero extension of a function `f : X → F` defined on a subtype `X : Set E` to the ambient
space `E`. -/
def extendByZero {E : Type*} (X : Set E) {F : Type*} [Zero F] (f : X → F) (x : E) : F := by
  classical
  exact if hx : x ∈ X then f ⟨x, hx⟩ else 0

/-- Definitional unfolding of `extendByZero`. -/
theorem extendByZero_def {E : Type*} (X : Set E) {F : Type*} [Zero F] (f : X → F) (x : E) :
    extendByZero X f x = @dite F (x ∈ X) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩)
      (fun _ ↦ 0) :=
  rfl

/-- Evaluation of `extendByZero X f` at a point `x ∈ X`. -/
@[simp, grind =]
theorem extendByZero_of_mem {E : Type*} (X : Set E) {F : Type*} [Zero F] (f : X → F)
    {x : E} (hx : x ∈ X) :
    extendByZero X f x = f ⟨x, hx⟩ := by
  classical
  simp [extendByZero, hx]

/-- Evaluation of `extendByZero X f` at a point `x ∉ X`. -/
@[simp]
theorem extendByZero_of_notMem {E : Type*} (X : Set E) {F : Type*} [Zero F] (f : X → F)
    {x : E} (hx : x ∉ X) :
    extendByZero X f x = 0 := by
  classical
  simp [extendByZero, hx]

/-- `extendByZero X` commutes with addition. -/
theorem extendByZero_add {E : Type*} (X : Set E) {F : Type*} [AddZeroClass F]
    (f g : X → F) (x : E) :
    extendByZero X (f + g) x = extendByZero X f x + extendByZero X g x := by
  by_cases hx : x ∈ X <;> simp [hx]

/-- `extendByZero X` commutes with scalar multiplication. -/
theorem extendByZero_smul {E R : Type*} (X : Set E) {F : Type*} [Zero F] [SMulZeroClass R F]
    (c : R) (f : X → F) (x : E) :
    extendByZero X (c • f) x = c • extendByZero X f x := by
  by_cases hx : x ∈ X <;> simp [hx]

/-- First-order partial derivative within `X` in coordinate `p : Fin d` of
`f : EuclideanSpace ℝ (Fin d) → F` at `x`. -/
def partialDerivWithin {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (p : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderivWithin ℝ f X x (EuclideanSpace.single p 1)

/-- Definitional unfolding of `partialDerivWithin`. -/
theorem partialDerivWithin_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (p : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivWithin X p f x = fderivWithin ℝ f X x (EuclideanSpace.single p 1) :=
  rfl

/-- Congruence of `partialDerivWithin` when two functions agree on `X`. -/
theorem partialDerivWithin_congr {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (h : EqOn f g X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (p : Fin d) :
    partialDerivWithin X p f x = partialDerivWithin X p g x := by
  rw [partialDerivWithin_def, partialDerivWithin_def, fderivWithin_congr h (h hx)]

/-- Linearity of `partialDerivWithin` under addition of functions differentiable within `X`. -/
theorem partialDerivWithin_add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hU : UniqueDiffWithinAt ℝ X x)
    (hf : DifferentiableWithinAt ℝ f X x) (hg : DifferentiableWithinAt ℝ g X x) (p : Fin d) :
    partialDerivWithin X p (f + g) x =
      partialDerivWithin X p f x + partialDerivWithin X p g x := by
  rw [partialDerivWithin_def, partialDerivWithin_def, partialDerivWithin_def,
    fderivWithin_add hU hf hg, FunLike.coe_add, Pi.add_apply]

/-- Linearity of `partialDerivWithin` under scalar multiplication. -/
theorem partialDerivWithin_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hU : UniqueDiffWithinAt ℝ X x)
    (hf : DifferentiableWithinAt ℝ f X x) (c : ℝ) (p : Fin d) :
    partialDerivWithin X p (c • f) x = c • partialDerivWithin X p f x := by
  rw [partialDerivWithin_def, partialDerivWithin_def,
    fderivWithin_const_smul hU hf c, FunLike.coe_smul, Pi.smul_apply]

/-- At any interior point `x ∈ interior X`, `partialDerivWithin X p f x` agrees with the ambient
directional derivative `fderiv ℝ f x (EuclideanSpace.single p 1)`. -/
theorem partialDerivWithin_of_mem_interior {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} (p : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior X) :
    partialDerivWithin X p f x = fderiv ℝ f x (EuclideanSpace.single p 1) := by
  rw [partialDerivWithin_def, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]

/-- Higher-order multi-index partial derivative within `X` associated with `r : Fin d → ℕ`,
defined by iterating `partialDerivWithin X p` `r p` times over `p ∈ List.finRange d`. -/
def multiPartialDerivWithin {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (r : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → F) : EuclideanSpace ℝ (Fin d) → F :=
  (List.finRange d).foldr (fun p g ↦ (partialDerivWithin X p)^[r p] g) f

/-- Definitional unfolding of `multiPartialDerivWithin`. -/
theorem multiPartialDerivWithin_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (r : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    multiPartialDerivWithin X r f =
      (List.finRange d).foldr (fun p g ↦ (partialDerivWithin X p)^[r p] g) f :=
  rfl

/-- Zero multi-index leaves `f` unchanged under `multiPartialDerivWithin`. -/
@[simp]
theorem multiPartialDerivWithin_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F) :
    multiPartialDerivWithin X 0 f = f := by
  rw [multiPartialDerivWithin_def]
  induction (List.finRange d) with
  | nil => rfl
  | cons p ps _ => simp

/-- Unit multi-index `Pi.single p 1` reduces `multiPartialDerivWithin` to `partialDerivWithin`. -/
@[simp]
theorem multiPartialDerivWithin_single {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (p : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) :
    multiPartialDerivWithin X (Pi.single p 1) f = partialDerivWithin X p f := by
  rw [multiPartialDerivWithin_def]
  have hfold : ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → F),
      l.Nodup →
      l.foldr (fun q h ↦ (partialDerivWithin X q)^[(Pi.single p 1 : Fin d → ℕ) q] h) g =
        if p ∈ l then partialDerivWithin X p g else g := by
    intro l g hl
    induction l generalizing g with
    | nil => simp
    | cons q qs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, ih g hl.2, List.mem_cons]
      by_cases hpq : p = q
      · subst hpq
        simp [hl.1]
      · simp [hpq]
  rw [hfold (List.finRange d) f (List.nodup_finRange d)]
  simp

private lemma partialDerivWithin_iter_congr {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} {u v : EuclideanSpace ℝ (Fin d) → F}
    (h : EqOn u v X) (p : Fin d) (k : ℕ) :
    EqOn ((partialDerivWithin X p)^[k] u) ((partialDerivWithin X p)^[k] v) X := by
  induction k generalizing u v with
  | zero => exact h
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialDerivWithin_congr (ih h) hx p

/-- Congruence of `multiPartialDerivWithin` on `X`. -/
theorem multiPartialDerivWithin_congr {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d)))
    {f g : EuclideanSpace ℝ (Fin d) → F} (h : EqOn f g X) (r : Fin d → ℕ) :
    EqOn (multiPartialDerivWithin X r f) (multiPartialDerivWithin X r g) X := by
  rw [multiPartialDerivWithin_def, multiPartialDerivWithin_def]
  have hfold : ∀ (l : List (Fin d)) {u v : EuclideanSpace ℝ (Fin d) → F},
      EqOn u v X →
      EqOn (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) u)
        (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) v) X := by
    intro l u v huv
    induction l with
    | nil => exact huv
    | cons p ps ih => exact partialDerivWithin_iter_congr ih p (r p)
  exact hfold (List.finRange d) h

/-- Mixed multi-index partial derivative within `X`: applies `multiPartialDerivWithin X q` to
the second variable `w ↦ K z w` at `x`, and then `multiPartialDerivWithin X r` to the first
variable `z ↦ ...` at `x'`. -/
def mixedPartialDerivWithin {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (r q : Fin d → ℕ)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F)
    (x' x : EuclideanSpace ℝ (Fin d)) : F :=
  multiPartialDerivWithin X r (fun z ↦ multiPartialDerivWithin X q (fun w ↦ K z w) x) x'

/-- Definitional unfolding of `mixedPartialDerivWithin`. -/
theorem mixedPartialDerivWithin_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set (EuclideanSpace ℝ (Fin d))) (r q : Fin d → ℕ)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    mixedPartialDerivWithin X r q K x' x =
      multiPartialDerivWithin X r (fun z ↦ multiPartialDerivWithin X q (fun w ↦ K z w) x) x' :=
  rfl

/-! #### Smoothness bridges for `partialDerivWithin` and `multiPartialDerivWithin` -/

section SmoothnessBridges

private def coordProjCLM (d : ℕ) (p : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) p

private lemma coordProjCLM_apply (d : ℕ) (p : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordProjCLM d p v = v p :=
  rfl

/-- Every vector in `EuclideanSpace ℝ (Fin d)` decomposes in the standard basis
`EuclideanSpace.single p 1`. -/
theorem eq_sum_single_euclideanSpace {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ p : Fin d, v p • EuclideanSpace.single p (1 : ℝ) := by
  ext q
  simp [Pi.single_apply]

/-- Fréchet derivative within `X` expressed in terms of `partialDerivWithin X p`. -/
theorem fderivWithin_eq_sum_partialDerivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d)) :
    fderivWithin ℝ f X x v = ∑ p : Fin d, v p • partialDerivWithin X p f x := by
  conv_lhs => rw [eq_sum_single_euclideanSpace v]
  simp [partialDerivWithin_def]

/-- If `f` is `C^(n + 1)` on `X` and `UniqueDiffOn ℝ X`, then `partialDerivWithin X p f` is
`C^n` on `X`. -/
theorem _root_.ContDiffOn.partialDerivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ (n + 1) f X) (hU : UniqueDiffOn ℝ X) (p : Fin d) :
    ContDiffOn ℝ n (partialDerivWithin X p f) X :=
  (hf.fderivWithin hU le_rfl).clm_apply contDiffOn_const

private lemma contDiffOn_iter_partialDerivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (p : Fin d) (k n : ℕ) {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : ContDiffOn ℝ (n + k : ℕ) g X) :
    ContDiffOn ℝ n ((partialDerivWithin X p)^[k] g) X := by
  induction k generalizing n with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ']
    have hg' : ContDiffOn ℝ ((n + 1) + k : ℕ) g X := by
      convert hg using 2
      ring
    exact (ih (n + 1) hg').partialDerivWithin hU p

private lemma contDiffOn_foldr_partialDerivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (r : Fin d → ℕ) (l : List (Fin d)) (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : ContDiffOn ℝ (n + (l.map r).sum : ℕ) g X) :
    ContDiffOn ℝ n (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) g) X := by
  induction l generalizing n with
  | nil => simpa using hg
  | cons p ps ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons] at hg ⊢
    have hg' : ContDiffOn ℝ ((n + r p) + (ps.map r).sum : ℕ) g X := by
      convert hg using 2
      ring
    exact contDiffOn_iter_partialDerivWithin hU p (r p) n (ih (n + r p) hg')

private lemma sum_map_finRange_eq {d : ℕ} (r : Fin d → ℕ) :
    ((List.finRange d).map r).sum = ∑ p : Fin d, r p := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- If `f` is `C^(m + ∑ p, r p)` on `X` and `UniqueDiffOn ℝ X`, then `multiPartialDerivWithin X r f`
is `C^m` on `X`. -/
theorem _root_.ContDiffOn.multiPartialDerivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    (r : Fin d → ℕ) (hf : ContDiffOn ℝ (m + ∑ p : Fin d, r p : ℕ) f X)
    (hU : UniqueDiffOn ℝ X) :
    ContDiffOn ℝ m (multiPartialDerivWithin X r f) X := by
  rw [← sum_map_finRange_eq r] at hf
  rw [multiPartialDerivWithin_def]
  exact contDiffOn_foldr_partialDerivWithin hU r (List.finRange d) m hf

/-- Reconstructing `ContDiffOn ℝ (n + 1) f X` from `DifferentiableOn ℝ f X` and
`ContDiffOn ℝ n (partialDerivWithin X p f) X` for all `p : Fin d`. -/
theorem contDiffOn_succ_of_partialDerivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf_diff : DifferentiableOn ℝ f X)
    (hf_part : ∀ p : Fin d, ContDiffOn ℝ n (partialDerivWithin X p f) X) :
    ContDiffOn ℝ (n + 1) f X := by
  refine contDiffOn_succ_of_fderivWithin hf_diff (by simp) ?_
  let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
    fun x ↦ ∑ p : Fin d, (coordProjCLM d p).smulRight (partialDerivWithin X p f x)
  have hf'_cont : ContDiffOn ℝ n f' X := ContDiffOn.sum fun p _ ↦
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) F
      (coordProjCLM d p)).contDiff.comp_contDiffOn (hf_part p)
  refine hf'_cont.congr fun x _ ↦ ?_
  ext v
  simp only [f', FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, coordProjCLM_apply]
  exact fderivWithin_eq_sum_partialDerivWithin v

/-- Linearity of `multiPartialDerivWithin` under addition on `C^m` functions. -/
theorem multiPartialDerivWithin_add {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    {f g : EuclideanSpace ℝ (Fin d) → F} (r : Fin d → ℕ)
    (hm : ∑ p : Fin d, r p ≤ m)
    (hf : ContDiffOn ℝ m f X) (hg : ContDiffOn ℝ m g X) :
    EqOn (multiPartialDerivWithin X r (f + g))
      (multiPartialDerivWithin X r f + multiPartialDerivWithin X r g) X := by
  rw [multiPartialDerivWithin_def, multiPartialDerivWithin_def, multiPartialDerivWithin_def]
  have hiter : ∀ (p : Fin d) (k n : ℕ) {u v : EuclideanSpace ℝ (Fin d) → F},
      ContDiffOn ℝ (n + k : ℕ) u X → ContDiffOn ℝ (n + k : ℕ) v X →
      EqOn ((partialDerivWithin X p)^[k] (u + v))
        ((partialDerivWithin X p)^[k] u + (partialDerivWithin X p)^[k] v) X := by
    intro p k n u v hu hv
    induction k generalizing n u v with
    | zero => intro _ _; rfl
    | succ k ih =>
      have hk1 : (1 : WithTop ℕ∞) ≤ (n + (k + 1) : ℕ) := by norm_cast; omega
      have hu1 := contDiffOn_iter_partialDerivWithin hU p 1 (n + k) (by convert hu using 2)
      have hv1 := contDiffOn_iter_partialDerivWithin hU p 1 (n + k) (by convert hv using 2)
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hstep : EqOn (partialDerivWithin X p (u + v))
          (partialDerivWithin X p u + partialDerivWithin X p v) X := fun y hy ↦
        partialDerivWithin_add (hU y hy)
          ((hu y hy).differentiableWithinAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hk1)))
          ((hv y hy).differentiableWithinAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hk1))) p
      exact (partialDerivWithin_iter_congr hstep p k hx).trans (ih n hu1 hv1 hx)
  have hfold : ∀ (l : List (Fin d)) (n : ℕ) {u v : EuclideanSpace ℝ (Fin d) → F},
      ContDiffOn ℝ (n + (l.map r).sum : ℕ) u X → ContDiffOn ℝ (n + (l.map r).sum : ℕ) v X →
      EqOn (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) (u + v))
        (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) u +
          l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) v) X := by
    intro l n u v hu hv
    induction l generalizing n with
    | nil => intro _ _; rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons] at hu hv ⊢
      have hu' : ContDiffOn ℝ ((n + r p) + (ps.map r).sum : ℕ) u X := by
        convert hu using 2; ring
      have hv' : ContDiffOn ℝ ((n + r p) + (ps.map r).sum : ℕ) v X := by
        convert hv using 2; ring
      have hcu := contDiffOn_foldr_partialDerivWithin hU r ps (n + r p) hu'
      have hcv := contDiffOn_foldr_partialDerivWithin hU r ps (n + r p) hv'
      intro x hx
      rw [partialDerivWithin_iter_congr (ih (n + r p) hu' hv') p (r p) hx]
      exact hiter p (r p) n hcu hcv hx
  have hle : ((0 + ((List.finRange d).map r).sum : ℕ) : WithTop ℕ∞) ≤ m := by
    rw [sum_map_finRange_eq]; norm_cast; omega
  exact hfold (List.finRange d) 0 (hf.of_le hle) (hg.of_le hle)

/-- Linearity of `multiPartialDerivWithin` under scalar multiplication on `C^m` functions. -/
theorem multiPartialDerivWithin_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → F} (r : Fin d → ℕ)
    (hm : ∑ p : Fin d, r p ≤ m) (hf : ContDiffOn ℝ m f X) :
    EqOn (multiPartialDerivWithin X r (c • f))
      (c • multiPartialDerivWithin X r f) X := by
  rw [multiPartialDerivWithin_def, multiPartialDerivWithin_def]
  have hiter : ∀ (p : Fin d) (k n : ℕ) {u : EuclideanSpace ℝ (Fin d) → F},
      ContDiffOn ℝ (n + k : ℕ) u X →
      EqOn ((partialDerivWithin X p)^[k] (c • u))
        (c • (partialDerivWithin X p)^[k] u) X := by
    intro p k n u hu
    induction k generalizing n u with
    | zero => intro _ _; rfl
    | succ k ih =>
      have hk1 : (1 : WithTop ℕ∞) ≤ (n + (k + 1) : ℕ) := by norm_cast; omega
      have hu1 := contDiffOn_iter_partialDerivWithin hU p 1 (n + k) (by convert hu using 2)
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hstep : EqOn (partialDerivWithin X p (c • u))
          (c • partialDerivWithin X p u) X := fun y hy ↦
        partialDerivWithin_smul (hU y hy)
          ((hu y hy).differentiableWithinAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hk1))) c p
      exact (partialDerivWithin_iter_congr hstep p k hx).trans (ih n hu1 hx)
  have hfold : ∀ (l : List (Fin d)) (n : ℕ) {u : EuclideanSpace ℝ (Fin d) → F},
      ContDiffOn ℝ (n + (l.map r).sum : ℕ) u X →
      EqOn (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) (c • u))
        (c • l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) u) X := by
    intro l n u hu
    induction l generalizing n with
    | nil => intro _ _; rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons] at hu ⊢
      have hu' : ContDiffOn ℝ ((n + r p) + (ps.map r).sum : ℕ) u X := by
        convert hu using 2; ring
      have hcu := contDiffOn_foldr_partialDerivWithin hU r ps (n + r p) hu'
      intro x hx
      rw [partialDerivWithin_iter_congr (ih (n + r p) hu') p (r p) hx]
      exact hiter p (r p) n hcu hx
  have hle : ((0 + ((List.finRange d).map r).sum : ℕ) : WithTop ℕ∞) ≤ m := by
    rw [sum_map_finRange_eq]; norm_cast; omega
  exact hfold (List.finRange d) 0 (hf.of_le hle)

private lemma multiPartialDerivWithin_sum {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    {ι : Type*} (S : Finset ι) (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : Fin d → ℕ) (m : ℕ) (hm : ∑ p : Fin d, r p ≤ m)
    (hF : ∀ i ∈ S, ContDiffOn ℝ m (F i) X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    multiPartialDerivWithin X r (fun z ↦ ∑ i ∈ S, F i z) x =
      ∑ i ∈ S, multiPartialDerivWithin X r (F i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) =
        (0 : ℝ) • (fun _ ↦ (0 : ℝ)) := by ext; simp
    rw [hzero]
    simpa using multiPartialDerivWithin_smul hU (0 : ℝ) r hm
      (contDiffOn_const (c := (0 : ℝ))) hx
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hFa : ContDiffOn ℝ m (F a) X := hF a (Finset.mem_insert_self a S)
    have hFS : ContDiffOn ℝ m (fun z ↦ ∑ i ∈ S, F i z) X :=
      ContDiffOn.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hadd := multiPartialDerivWithin_add hU r hm hFa hFS hx
    simp only [Pi.add_apply] at hadd
    change multiPartialDerivWithin X r (F a + fun z ↦ ∑ i ∈ S, F i z) x = _
    rw [hadd, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

end SmoothnessBridges

/-! #### Mixed `C^{s,s}` regularity on `X ×ˢ X` -/

/-- Mixed $\mathcal{C}^{s, s}$ regularity of a matrix-valued kernel
`K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ` on `X`:
mixed partial derivatives $\partial_1^{\mathbf{r}} \partial_2^{\mathbf{q}} K$ up to
$|\mathbf{r}| \le s$ and $|\mathbf{q}| \le s$ exist within `X`, are jointly continuous on
`X ×ˢ X`, and commute on `interior X ×ˢ interior X`. -/
structure IsMixedContDiffOn {d Q : ℕ} (s : ℕ)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- For fixed `x ∈ X` and `|q| ≤ s`, `z ↦ ∂_2^q K(z, x)` is `C^(s - |r|)` in `z` on `X`. -/
  contDiffOn_fst : ∀ (r q : Fin d → ℕ),
    (∑ p : Fin d, r p) ≤ s → (∑ p : Fin d, q p) ≤ s →
    ∀ x ∈ X, ∀ i j : Fin Q,
      ContDiffOn ℝ (s - ∑ p : Fin d, r p : ℕ)
        (fun z ↦ mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) z x) X
  /-- For fixed `x' ∈ X` and `|r| ≤ s`, `w ↦ ∂_1^r K(x', w)` is `C^(s - |q|)` in `w` on `X`. -/
  contDiffOn_snd : ∀ (r q : Fin d → ℕ),
    (∑ p : Fin d, r p) ≤ s → (∑ p : Fin d, q p) ≤ s →
    ∀ x' ∈ X, ∀ i j : Fin Q,
      ContDiffOn ℝ (s - ∑ p : Fin d, q p : ℕ)
        (fun w ↦ mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) x' w) X
  /-- Joint continuity of `mixedPartialDerivWithin X r q` on `X ×ˢ X` for `|r| ≤ s, |q| ≤ s`. -/
  continuousOn_mixed : ∀ (r q : Fin d → ℕ),
    (∑ p : Fin d, r p) ≤ s → (∑ p : Fin d, q p) ≤ s →
    ∀ i j : Fin Q,
      ContinuousOn
        (Function.uncurry (mixedPartialDerivWithin X r q (fun a b ↦ K a b i j)))
        (X ×ˢ X)
  /-- Commutativity of an additional first-variable partial derivative on
  `interior X ×ˢ interior X`. -/
  comm_interior_fst : ∀ (r q : Fin d → ℕ) (p : Fin d),
    (∑ k : Fin d, r k) + 1 ≤ s → (∑ k : Fin d, q k) ≤ s →
    ∀ x' ∈ interior X, ∀ x ∈ interior X, ∀ i j : Fin Q,
      partialDerivWithin X p
        (fun z ↦ mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) z x) x' =
      mixedPartialDerivWithin X (r + Pi.single p 1) q (fun a b ↦ K a b i j) x' x
  /-- Commutativity of an additional second-variable partial derivative on
  `interior X ×ˢ interior X`. -/
  comm_interior_snd : ∀ (r q : Fin d → ℕ) (p : Fin d),
    (∑ k : Fin d, r k) ≤ s → (∑ k : Fin d, q k) + 1 ≤ s →
    ∀ x' ∈ interior X, ∀ x ∈ interior X, ∀ i j : Fin Q,
      partialDerivWithin X p
        (fun w ↦ mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) x' w) x =
      mixedPartialDerivWithin X r (q + Pi.single p 1) (fun a b ↦ K a b i j) x' x
  /-- Swapping first-variable `r`-differentiation and second-variable `q`-differentiation on
  `interior X ×ˢ interior X`. -/
  swap_interior : ∀ (r q : Fin d → ℕ),
    (∑ k : Fin d, r k) ≤ s → (∑ k : Fin d, q k) ≤ s →
    ∀ x' ∈ interior X, ∀ x ∈ interior X, ∀ i j : Fin Q,
      multiPartialDerivWithin X q
        (fun w ↦ multiPartialDerivWithin X r (fun z ↦ K z w i j) x') x =
      mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) x' x

section MixedContDiffConstructor

private def prodDirWithin {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderivWithin ℝ G (X ×ˢ X) z v

private def foldProdDirWithin {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (l : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
  l.foldr (prodDirWithin X) G

private lemma contDiffOn_foldProdDirWithin {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hU : UniqueDiffOn ℝ X)
    (l : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (n : ℕ)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ (n + l.length : ℕ) G (X ×ˢ X)) :
    ContDiffOn ℝ n (foldProdDirWithin X l G) (X ×ˢ X) := by
  induction l generalizing n with
  | nil => simpa [foldProdDirWithin] using hG
  | cons v vs ih =>
    simp only [foldProdDirWithin, List.foldr_cons, List.length_cons] at hG ⊢
    have hrec : ContDiffOn ℝ (n + 1 : ℕ) (foldProdDirWithin X vs G) (X ×ˢ X) :=
      ih (n + 1) (by convert hG using 2; ring)
    exact (hrec.fderivWithin (hU.prod hU) le_rfl).clm_apply contDiffOn_const

private lemma partialDerivWithin_comp_affine {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo (fun z ↦ L z + b) X (X ×ˢ X))
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ 1 G (X ×ˢ X)) (p : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    partialDerivWithin X p (fun z ↦ G (L z + b)) x =
      prodDirWithin X (L (EuclideanSpace.single p 1)) G (L x + b) := by
  have hdiff : DifferentiableWithinAt ℝ G (X ×ˢ X) (L x + b) :=
    (hG (L x + b) (hmaps hx)).differentiableWithinAt one_ne_zero
  have haff : HasFDerivAt (fun z ↦ L z + b) L x := L.hasFDerivAt.add_const b
  have hcomp : HasFDerivWithinAt (fun z ↦ G (L z + b))
      ((fderivWithin ℝ G (X ×ˢ X) (L x + b)).comp L) X x :=
    hdiff.hasFDerivWithinAt.comp x haff.hasFDerivWithinAt hmaps
  rw [partialDerivWithin_def, hcomp.fderivWithin (hU x hx)]
  rfl

private lemma iter_partialDerivWithin_comp_affine {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo (fun z ↦ L z + b) X (X ×ˢ X))
    (p : Fin d) (k m : ℕ)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ (m + k : ℕ) G (X ×ˢ X))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (partialDerivWithin X p)^[k] (fun z ↦ G (L z + b)) x =
      foldProdDirWithin X (List.replicate k (L (EuclideanSpace.single p 1))) G (L x + b) := by
  induction k generalizing m G with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hG1 : ContDiffOn ℝ ((m + k) + 1 : ℕ) G (X ×ˢ X) := by convert hG using 2
    have hcongr : EqOn (partialDerivWithin X p (fun z ↦ G (L z + b)))
        (fun z ↦ prodDirWithin X (L (EuclideanSpace.single p 1)) G (L z + b)) X :=
      fun z hz ↦ partialDerivWithin_comp_affine hU L b hmaps
        (hG1.of_le (by norm_cast; omega)) p hz
    rw [partialDerivWithin_iter_congr hcongr p k hx]
    have hD1 : ContDiffOn ℝ (m + k : ℕ)
        (prodDirWithin X (L (EuclideanSpace.single p 1)) G) (X ×ˢ X) :=
      contDiffOn_foldProdDirWithin hU [L (EuclideanSpace.single p 1)] (m + k) hG1
    rw [ih m hD1]
    simp [foldProdDirWithin, List.replicate_succ', List.foldr_append]

private def listOfMultiIndex {d : ℕ} (r : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun p ↦ List.replicate (r p) p

private lemma length_listOfMultiIndex {d : ℕ} (r : Fin d → ℕ) :
    (listOfMultiIndex r).length = ∑ p : Fin d, r p := by
  rw [listOfMultiIndex, List.length_flatMap]
  simpa using sum_map_finRange_eq r

private lemma multiPartialDerivWithin_comp_affine {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo (fun z ↦ L z + b) X (X ×ˢ X))
    (r : Fin d → ℕ) (m : ℕ)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ (m + ∑ p : Fin d, r p : ℕ) G (X ×ˢ X))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    multiPartialDerivWithin X r (fun z ↦ G (L z + b)) x =
      foldProdDirWithin X ((listOfMultiIndex r).map fun p ↦ L (EuclideanSpace.single p 1))
        G (L x + b) := by
  rw [← sum_map_finRange_eq r] at hG
  rw [multiPartialDerivWithin_def, listOfMultiIndex]
  have hfold : ∀ (l : List (Fin d)) (n : ℕ) {H : _},
      ContDiffOn ℝ (n + (l.map r).sum : ℕ) H (X ×ˢ X) →
      ∀ z ∈ X, l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h)
        (fun a ↦ H (L a + b)) z =
        foldProdDirWithin X ((l.flatMap fun p ↦ List.replicate (r p) p).map
          fun p ↦ L (EuclideanSpace.single p 1)) H (L z + b) := by
    intro l n H hH z hz
    induction l generalizing n H z with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, List.flatMap_cons, List.map_append, List.map_cons,
        List.sum_cons, List.map_replicate] at hH ⊢
      set psDirs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        (ps.flatMap fun q ↦ List.replicate (r q) q).map fun q ↦ L (EuclideanSpace.single q 1)
      have hlen : psDirs.length = (ps.map r).sum := by
        simp [psDirs, List.length_flatMap]
      have hH' : ContDiffOn ℝ ((n + r p) + psDirs.length : ℕ) H (X ×ˢ X) := by
        rw [hlen]; convert hH using 2; ring
      have hcongr : EqOn (ps.foldr (fun q h ↦ (partialDerivWithin X q)^[r q] h)
          (fun a ↦ H (L a + b))) (fun z' ↦ foldProdDirWithin X psDirs H (L z' + b)) X :=
        fun z' hz' ↦ ih (n + r p) (by rw [← hlen]; exact hH') z' hz'
      rw [partialDerivWithin_iter_congr hcongr p (r p) hz]
      have hps_cd := contDiffOn_foldProdDirWithin hU psDirs (n + r p) hH'
      rw [iter_partialDerivWithin_comp_affine hU L b hmaps p (r p) n hps_cd hz]
      simp [foldProdDirWithin, List.foldr_append, psDirs]
  exact hfold (List.finRange d) m hG x hx

private def fstDirs {d : ℕ} (r : Fin d → ℕ) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (listOfMultiIndex r).map fun p ↦ (EuclideanSpace.single p 1, 0)

private def sndDirs {d : ℕ} (q : Fin d → ℕ) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (listOfMultiIndex q).map fun p ↦ (0, EuclideanSpace.single p 1)

private lemma multiPartialDerivWithin_fst_eq_fold {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (r : Fin d → ℕ) (m : ℕ)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ (m + ∑ p : Fin d, r p : ℕ) G (X ×ˢ X))
    {x' x : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ X) (hx : x ∈ X) :
    multiPartialDerivWithin X r (fun z ↦ G (z, x)) x' =
      foldProdDirWithin X (fstDirs r) G (x', x) := by
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin d) ↦
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) z +
        (0, x)) X (X ×ˢ X) := fun z hz ↦ by simpa using ⟨hz, hx⟩
  have h := multiPartialDerivWithin_comp_affine hU
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (0, x) hmaps r m hG hx'
  simpa [fstDirs] using h

private lemma multiPartialDerivWithin_snd_eq_fold {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (q : Fin d → ℕ) (m : ℕ)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ (m + ∑ p : Fin d, q p : ℕ) G (X ×ˢ X))
    {x' x : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ X) (hx : x ∈ X) :
    multiPartialDerivWithin X q (fun w ↦ G (x', w)) x =
      foldProdDirWithin X (sndDirs q) G (x', x) := by
  have hmaps : MapsTo (fun w : EuclideanSpace ℝ (Fin d) ↦
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) w +
        (x', 0)) X (X ×ˢ X) := fun w hw ↦ by simpa using ⟨hx', hw⟩
  have h := multiPartialDerivWithin_comp_affine hU
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x', 0) hmaps q m hG hx
  simpa [sndDirs] using h

private lemma listOfMultiIndex_add_single_perm {d : ℕ} (r : Fin d → ℕ) (p : Fin d) :
    (listOfMultiIndex (r + Pi.single p 1)).Perm (p :: listOfMultiIndex r) := by
  let e : Fin d → ℕ := Pi.single p 1
  have hfold : ∀ (l : List (Fin d)), l.Nodup →
      (l.flatMap fun q ↦ List.replicate (r q + e q) q).Perm
        (if p ∈ l then p :: (l.flatMap fun q ↦ List.replicate (r q) q)
        else l.flatMap fun q ↦ List.replicate (r q) q) := by
    intro l hl
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, List.mem_cons]
      have ih' := ih hl.2
      by_cases hpq : p = q
      · subst hpq
        have heq : e p = 1 := by simp [e]
        simp only [hl.1, ↓reduceIte] at ih'
        simp only [hl.1, ↓reduceIte, true_or, heq, List.replicate_succ, List.cons_append]
        exact List.Perm.cons p (List.Perm.append_left _ ih')
      · have hqp : e q = 0 := by simp [e, Ne.symm hpq]
        rw [hqp, add_zero]
        by_cases hpqs : p ∈ qs
        · simp only [hpqs, ↓reduceIte] at ih'
          simp only [hpqs, ↓reduceIte, or_true]
          exact (List.Perm.append_left _ ih').trans List.perm_middle
        · simp only [hpqs, ↓reduceIte] at ih'
          simp only [hpq, hpqs, or_self, ↓reduceIte]
          exact List.Perm.append_left _ ih'
  simpa [listOfMultiIndex, e] using hfold (List.finRange d) (List.nodup_finRange d)

private lemma perm_foldProdDirWithin_interior {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hperm : l₁.Perm l₂)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiffOn ℝ l₁.length G (X ×ˢ X)) :
    EqOn (foldProdDirWithin X l₁ G) (foldProdDirWithin X l₂ G) (interior X ×ˢ interior X) := by
  have hU_open : IsOpen (interior X ×ˢ interior X) := isOpen_interior.prod isOpen_interior
  have hU_sub : interior X ×ˢ interior X ⊆ X ×ˢ X := prod_mono interior_subset interior_subset
  let dirInt : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) := fun v H z ↦ fderiv ℝ H z v
  have hfold_eq : ∀ (l : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (H : _),
      EqOn (foldProdDirWithin X l H) (l.foldr dirInt H) (interior X ×ˢ interior X) := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons v vs ih =>
      intro H z hz
      have hev : List.foldr (prodDirWithin X) H vs =ᶠ[𝓝 z] vs.foldr dirInt H :=
        eventuallyEq_of_mem (hU_open.mem_nhds hz) (ih H)
      simp only [foldProdDirWithin, List.foldr_cons, prodDirWithin, dirInt]
      rw [fderivWithin_of_mem_nhds
        (Filter.mem_of_superset (hU_open.mem_nhds hz) hU_sub), hev.fderiv_eq]
  have hcd_int : ∀ (l : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (n : ℕ)
      {H : _}, ContDiffOn ℝ (n + l.length : ℕ) H (interior X ×ˢ interior X) →
      ContDiffOn ℝ n (l.foldr dirInt H) (interior X ×ˢ interior X) := by
    intro l
    induction l with
    | nil => intro n H hH; simpa using hH
    | cons v vs ih =>
      intro n H hH
      simp only [List.foldr_cons, List.length_cons] at hH ⊢
      have hrec := ih (n + 1) (by convert hH using 2; ring)
      exact ((hrec.fderivWithin hU_open.uniqueDiffOn le_rfl).congr fun z hz ↦
        (fderivWithin_of_mem_nhds (hU_open.mem_nhds hz)).symm).clm_apply contDiffOn_const
  have hperm_int : ∀ {l₁ l₂ : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))},
      l₁.Perm l₂ → ∀ {H : _}, ContDiffOn ℝ l₁.length H (interior X ×ˢ interior X) →
      EqOn (l₁.foldr dirInt H) (l₂.foldr dirInt H) (interior X ×ˢ interior X) := by
    intro l₁ l₂ hp
    refine List.Perm.rec (motive := fun a b _ ↦
      ∀ {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiffOn ℝ a.length H (interior X ×ˢ interior X) →
        EqOn (a.foldr dirInt H) (b.foldr dirInt H) (interior X ×ˢ interior X))
      (fun _ _ _ ↦ rfl) ?_ ?_ ?_ hp
    · intro v a b _ ih H hH z hz
      have hev : a.foldr dirInt H =ᶠ[𝓝 z] b.foldr dirInt H :=
        eventuallyEq_of_mem (hU_open.mem_nhds hz) (ih (hH.of_le (by simp)))
      simp only [List.foldr_cons, dirInt]
      rw [hev.fderiv_eq]
    · intro u v l H hH z hz
      change fderiv ℝ (fun y ↦ fderiv ℝ (l.foldr dirInt H) y u) z v =
        fderiv ℝ (fun y ↦ fderiv ℝ (l.foldr dirInt H) y v) z u
      have hH2 : ContDiffOn ℝ (2 + l.length : ℕ) H (interior X ×ˢ interior X) := by
        convert hH using 2; simp only [List.length_cons]; omega
      have hz_cd := (hcd_int l 2 hH2).contDiffAt (hU_open.mem_nhds hz)
      have hd_diff : DifferentiableAt ℝ (fderiv ℝ (l.foldr dirInt H)) z :=
        (hz_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have h_app : ∀ w, fderiv ℝ (fun y ↦ fderiv ℝ (l.foldr dirInt H) y w) z =
          (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (l.foldr dirInt H)) z) :=
        fun w ↦ ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hd_diff.hasFDerivAt).fderiv
      rw [h_app u, h_app v]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact (hz_cd.isSymmSndFDerivAt (by simp)).eq v u
    · intro a b c hab _ iha ihb H hH
      exact (iha hH).trans (ihb (hab.length_eq ▸ hH))
  intro z hz
  exact (hfold_eq l₁ G hz).trans
    ((hperm_int hperm (hG.mono hU_sub) hz).trans (hfold_eq l₂ G hz).symm)

/-- Entrywise `C^(2 * s)` matrix-valued kernels on `X ×ˢ X` (with `UniqueDiffOn ℝ X`) satisfy
`IsMixedContDiffOn s K X`. -/
theorem isMixedContDiffOn_of_entries {d Q : ℕ} (s : ℕ)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hEntry : ∀ i j : Fin Q, ContDiffOn ℝ (2 * s : ℕ)
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K z.1 z.2 i j) (X ×ˢ X))
    (hU : UniqueDiffOn ℝ X) :
    IsMixedContDiffOn s K X := by
  have hMixed_eq : ∀ (r q : Fin d → ℕ),
      (∑ p : Fin d, r p) ≤ s → (∑ p : Fin d, q p) ≤ s →
      ∀ i j : Fin Q,
        EqOn (Function.uncurry (mixedPartialDerivWithin X r q (fun a b ↦ K a b i j)))
          (foldProdDirWithin X (fstDirs r ++ sndDirs q) (fun z ↦ K z.1 z.2 i j))
          (X ×ˢ X) := by
    intro r q hr hq i j z hz
    rcases z with ⟨x', x⟩
    set G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ K w.1 w.2 i j
    have hG_q : ContDiffOn ℝ ((2 * s - ∑ p, q p) + ∑ p, q p : ℕ) G (X ×ˢ X) := by
      convert hEntry i j using 2; omega
    have hinner : EqOn (fun a ↦ multiPartialDerivWithin X q (fun b ↦ K a b i j) x)
        (fun a ↦ foldProdDirWithin X (sndDirs q) G (a, x)) X := fun a ha ↦
      multiPartialDerivWithin_snd_eq_fold hU q (2 * s - ∑ p, q p) hG_q ha hz.2
    have hSnd_cd : ContDiffOn ℝ ((2 * s - (∑ p, r p + ∑ p, q p)) + ∑ p, r p : ℕ)
        (foldProdDirWithin X (sndDirs q) G) (X ×ˢ X) := by
      refine contDiffOn_foldProdDirWithin hU (sndDirs q)
        ((2 * s - (∑ p, r p + ∑ p, q p)) + ∑ p, r p) ?_
      refine (hEntry i j).of_le ?_
      norm_cast; simp [sndDirs, length_listOfMultiIndex]; omega
    simp only [Function.uncurry_apply_pair, mixedPartialDerivWithin_def]
    rw [multiPartialDerivWithin_congr X hinner r hz.1,
      multiPartialDerivWithin_fst_eq_fold hU r (2 * s - (∑ p, r p + ∑ p, q p)) hSnd_cd hz.1 hz.2]
    simp [foldProdDirWithin, List.foldr_append]
  have hMixed_cd : ∀ (r q : Fin d → ℕ),
      (∑ p : Fin d, r p) ≤ s → (∑ p : Fin d, q p) ≤ s →
      ∀ i j : Fin Q,
        ContDiffOn ℝ (2 * s - (∑ p : Fin d, r p + ∑ p : Fin d, q p) : ℕ)
          (Function.uncurry (mixedPartialDerivWithin X r q (fun a b ↦ K a b i j)))
          (X ×ˢ X) := by
    intro r q hr hq i j
    refine ContDiffOn.congr ?_ (hMixed_eq r q hr hq i j)
    refine contDiffOn_foldProdDirWithin hU (fstDirs r ++ sndDirs q)
      (2 * s - (∑ p, r p + ∑ p, q p)) ?_
    refine (hEntry i j).of_le ?_
    norm_cast; simp [fstDirs, sndDirs, length_listOfMultiIndex]; omega
  have hMixed_apply : ∀ (r q : Fin d → ℕ),
      (∑ p : Fin d, r p) ≤ s → (∑ p : Fin d, q p) ≤ s →
      ∀ i j : Fin Q, ∀ {a b : EuclideanSpace ℝ (Fin d)}, a ∈ X → b ∈ X →
        mixedPartialDerivWithin X r q (fun u v ↦ K u v i j) a b =
          foldProdDirWithin X (fstDirs r ++ sndDirs q) (fun z ↦ K z.1 z.2 i j) (a, b) := by
    intro r q hr hq i j a b ha hb
    have h := hMixed_eq r q hr hq i j (Set.mk_mem_prod ha hb)
    simpa [Function.uncurry_apply_pair] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r q hr hq x hx i j
    exact ((hMixed_cd r q hr hq i j).of_le (by norm_cast; omega)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz ↦ ⟨hz, hx⟩
  · intro r q hr hq x' hx' i j
    exact ((hMixed_cd r q hr hq i j).of_le (by norm_cast; omega)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw ↦ ⟨hx', hw⟩
  · intro r q hr hq i j
    exact (hMixed_cd r q hr hq i j).continuousOn
  · intro r q p hr hq x' hx' x hx i j
    set G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ K w.1 w.2 i j
    have hr' : (∑ k : Fin d, (r + Pi.single p 1 : Fin d → ℕ) k) ≤ s := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]; omega
    have hFst_cd : ContDiffOn ℝ 1 (foldProdDirWithin X (fstDirs r ++ sndDirs q) G) (X ×ˢ X) := by
      refine contDiffOn_foldProdDirWithin hU (fstDirs r ++ sndDirs q) 1 ?_
      refine (hEntry i j).of_le ?_
      norm_cast; simp [fstDirs, sndDirs, length_listOfMultiIndex]; omega
    have hcongr_lhs : EqOn
        (fun z ↦ mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) z x)
        (fun z ↦ foldProdDirWithin X (fstDirs r ++ sndDirs q) G
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) z +
            (0, x))) X := fun z hz ↦ by
      simpa only [ContinuousLinearMap.inl_apply, zero_add, Prod.mk_add_mk, add_zero] using
        hMixed_apply r q (by omega) hq i j hz (interior_subset hx)
    have hcomp := partialDerivWithin_comp_affine hU
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (0, x) (fun z hz ↦ by simpa using ⟨hz, interior_subset hx⟩)
      hFst_cd p (interior_subset hx')
    rw [partialDerivWithin_congr hcongr_lhs (interior_subset hx') p, hcomp]
    simp only [ContinuousLinearMap.inl_apply, zero_add, Prod.mk_add_mk, add_zero]
    rw [hMixed_apply (r + Pi.single p 1) q hr' hq i j (interior_subset hx') (interior_subset hx)]
    refine perm_foldProdDirWithin_interior
      (((listOfMultiIndex_add_single_perm r p).symm.map _).append_right (sndDirs q))
      ((hEntry i j).of_le ?_) (Set.mk_mem_prod hx' hx)
    norm_cast; simp [sndDirs, length_listOfMultiIndex]; omega
  · intro r q p hr hq x' hx' x hx i j
    set G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ K w.1 w.2 i j
    have hq' : (∑ k : Fin d, (q + Pi.single p 1 : Fin d → ℕ) k) ≤ s := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]; omega
    have hFst_cd : ContDiffOn ℝ 1 (foldProdDirWithin X (fstDirs r ++ sndDirs q) G) (X ×ˢ X) := by
      refine contDiffOn_foldProdDirWithin hU (fstDirs r ++ sndDirs q) 1 ?_
      refine (hEntry i j).of_le ?_
      norm_cast; simp [fstDirs, sndDirs, length_listOfMultiIndex]; omega
    have hcongr_rhs : EqOn
        (fun w ↦ mixedPartialDerivWithin X r q (fun a b ↦ K a b i j) x' w)
        (fun w ↦ foldProdDirWithin X (fstDirs r ++ sndDirs q) G
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) w +
            (x', 0))) X := fun w hw ↦ by
      simpa only [ContinuousLinearMap.inr_apply, add_zero, Prod.mk_add_mk, zero_add] using
        hMixed_apply r q hr (by omega) i j (interior_subset hx') hw
    have hcomp := partialDerivWithin_comp_affine hU
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (x', 0) (fun w hw ↦ by simpa using ⟨interior_subset hx', hw⟩)
      hFst_cd p (interior_subset hx)
    rw [partialDerivWithin_congr hcongr_rhs (interior_subset hx) p, hcomp]
    simp only [ContinuousLinearMap.inr_apply, add_zero, Prod.mk_add_mk, zero_add]
    rw [hMixed_apply r (q + Pi.single p 1) hr hq' i j (interior_subset hx') (interior_subset hx)]
    have hperm_snd : (((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single p 1) ::
        sndDirs q).Perm (sndDirs (q + Pi.single p 1)) := by
      simpa [sndDirs] using
        ((listOfMultiIndex_add_single_perm q p).symm.map
          fun k : Fin d ↦ ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single k 1))
    have hperm : (((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single p 1) ::
        (fstDirs r ++ sndDirs q)).Perm (fstDirs r ++ sndDirs (q + Pi.single p 1)) :=
      List.perm_middle.symm.trans (List.Perm.append_left (fstDirs r) hperm_snd)
    refine perm_foldProdDirWithin_interior hperm ((hEntry i j).of_le ?_)
      (Set.mk_mem_prod hx' hx)
    norm_cast; simp [fstDirs, sndDirs, length_listOfMultiIndex]; omega
  · intro r q hr hq x' hx' x hx i j
    set G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ K w.1 w.2 i j
    have hG_r : ContDiffOn ℝ ((2 * s - ∑ k, r k) + ∑ k, r k : ℕ) G (X ×ˢ X) := by
      convert hEntry i j using 2; omega
    have hinner1 : EqOn (fun b ↦ multiPartialDerivWithin X r (fun a ↦ K a b i j) x')
        (fun b ↦ foldProdDirWithin X (fstDirs r) G (x', b)) X :=
      fun b hb ↦ multiPartialDerivWithin_fst_eq_fold hU r (2 * s - ∑ k, r k) hG_r
        (interior_subset hx') hb
    have hFst_cd : ContDiffOn ℝ (0 + ∑ k, q k : ℕ)
        (foldProdDirWithin X (fstDirs r) G) (X ×ˢ X) := by
      refine contDiffOn_foldProdDirWithin hU (fstDirs r) (0 + ∑ k, q k) ?_
      refine (hEntry i j).of_le ?_
      norm_cast; simp [fstDirs, length_listOfMultiIndex]; omega
    rw [multiPartialDerivWithin_congr X hinner1 q (interior_subset hx),
      multiPartialDerivWithin_snd_eq_fold hU q 0 hFst_cd (interior_subset hx') (interior_subset hx),
      hMixed_apply r q hr hq i j (interior_subset hx') (interior_subset hx)]
    have hlen : (sndDirs q ++ fstDirs r).length ≤ 2 * s := by
      simp only [List.length_append, fstDirs, sndDirs, List.length_map, length_listOfMultiIndex]
      omega
    have hperm := perm_foldProdDirWithin_interior
      (l₁ := sndDirs q ++ fstDirs r) (l₂ := fstDirs r ++ sndDirs q) List.perm_append_comm
      ((hEntry i j).of_le (by norm_cast)) (Set.mk_mem_prod hx' hx)
    simpa only [foldProdDirWithin, List.foldr_append] using hperm

section ElementwiseMatrixNorm
open scoped Matrix.Norms.Elementwise

/-- A `C^(2 * s)` matrix-valued kernel on `X ×ˢ X` (with `UniqueDiffOn ℝ X`) satisfies
`IsMixedContDiffOn s K X`. -/
theorem _root_.ContDiffOn.isMixedContDiffOn {d Q : ℕ} {s : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hK : ContDiffOn ℝ (2 * s) (Function.uncurry K) (X ×ˢ X))
    (hU : UniqueDiffOn ℝ X) :
    IsMixedContDiffOn s K X := by
  refine isMixedContDiffOn_of_entries s (fun i j ↦ ?_) hU
  let entryProj : Matrix (Fin Q) (Fin Q) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun A ↦ by change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_norm A)
  exact entryProj.contDiff.comp_contDiffOn hK

end ElementwiseMatrixNorm

end MixedContDiffConstructor

end PartialDerivatives

/-! ### 3. Linear Differential Operators `O_{1,s}` and `O_{Q,s}` -/

section DifferentialOperators

/-- Scalar linear partial differential operator of order `≤ s` in dimension `d` (`O_{1,s}`),
represented as a finitely supported real linear combination of multi-indices `r : Fin d → ℕ`
satisfying `∑ p, r p ≤ s`. -/
@[ext]
structure ScalarDiffOp (d s : ℕ) where
  /-- Coefficients indexed by multi-indices `r : Fin d → ℕ` of total order `≤ s`. -/
  coeff : {r : Fin d → ℕ // ∑ p : Fin d, r p ≤ s} →₀ ℝ

instance instZeroScalarDiffOp (d s : ℕ) : Zero (ScalarDiffOp d s) := ⟨⟨0⟩⟩

instance instAddScalarDiffOp (d s : ℕ) : Add (ScalarDiffOp d s) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.coeff + L₂.coeff⟩⟩

instance instNegScalarDiffOp (d s : ℕ) : Neg (ScalarDiffOp d s) := ⟨fun L ↦ ⟨-L.coeff⟩⟩

instance instSubScalarDiffOp (d s : ℕ) : Sub (ScalarDiffOp d s) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.coeff - L₂.coeff⟩⟩

instance instSMulRealScalarDiffOp (d s : ℕ) : SMul ℝ (ScalarDiffOp d s) :=
  ⟨fun c L ↦ ⟨c • L.coeff⟩⟩

instance instAddCommGroupScalarDiffOp (d s : ℕ) : AddCommGroup (ScalarDiffOp d s) where
  add_assoc a b c := ScalarDiffOp.ext (add_assoc a.coeff b.coeff c.coeff)
  zero_add a := ScalarDiffOp.ext (zero_add a.coeff)
  add_zero a := ScalarDiffOp.ext (add_zero a.coeff)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ScalarDiffOp.ext (neg_add_cancel a.coeff)
  add_comm a b := ScalarDiffOp.ext (add_comm a.coeff b.coeff)
  sub_eq_add_neg a b := ScalarDiffOp.ext (sub_eq_add_neg a.coeff b.coeff)

instance instModuleRealScalarDiffOp (d s : ℕ) : Module ℝ (ScalarDiffOp d s) where
  one_smul a := by ext r; change (1 : ℝ) * a.coeff r = a.coeff r; ring
  mul_smul c₁ c₂ a := by ext r; change (c₁ * c₂) * a.coeff r = c₁ * (c₂ * a.coeff r); ring
  smul_zero c := by ext r; change c * (0 : ℝ) = 0; ring
  smul_add c a b := by
    ext r; change c * (a.coeff r + b.coeff r) = c * a.coeff r + c * b.coeff r; ring
  add_smul c₁ c₂ a := by
    ext r; change (c₁ + c₂) * a.coeff r = c₁ * a.coeff r + c₂ * a.coeff r; ring
  zero_smul a := by ext r; change (0 : ℝ) * a.coeff r = 0; ring

/-- Elementary monomial differential operator `c • ∂^r` of order `≤ s`. -/
def ScalarDiffOp.monomial {d s : ℕ} (r : Fin d → ℕ) (hr : ∑ p : Fin d, r p ≤ s) (c : ℝ) :
    ScalarDiffOp d s :=
  ⟨Finsupp.single ⟨r, hr⟩ c⟩

/-- Point-evaluation operator `f ↦ f x` as a `ScalarDiffOp d s`. -/
def ScalarDiffOp.evalOp (d s : ℕ) : ScalarDiffOp d s :=
  ScalarDiffOp.monomial 0 (by simp) 1

/-- First-order coordinate partial derivative operator `∂_p` as a `ScalarDiffOp d s`
(for `1 ≤ s`). -/
def ScalarDiffOp.partial {d s : ℕ} (p : Fin d) (hs : 1 ≤ s) : ScalarDiffOp d s :=
  ScalarDiffOp.monomial (Pi.single p 1) (by simpa using hs) 1

/-- Action of a scalar differential operator `L : ScalarDiffOp d s` on `f : E → ℝ` within `X`
at `x : E`. -/
def ScalarDiffOp.apply {d s : ℕ} (L : ScalarDiffOp d s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L.coeff.sum fun r c ↦ c * multiPartialDerivWithin X r.1 f x

/-- Definitional unfolding of `ScalarDiffOp.apply`. -/
theorem ScalarDiffOp.apply_def {d s : ℕ} (L : ScalarDiffOp d s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    L.apply X f x = L.coeff.sum fun r c ↦ c * multiPartialDerivWithin X r.1 f x :=
  rfl

/-- Evaluation of a monomial differential operator `ScalarDiffOp.monomial r hr c`. -/
@[simp, grind =]
theorem ScalarDiffOp.apply_monomial {d s : ℕ} (r : Fin d → ℕ) (hr : ∑ p : Fin d, r p ≤ s)
    (c : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (ScalarDiffOp.monomial r hr c).apply X f x = c * multiPartialDerivWithin X r f x := by
  simp [ScalarDiffOp.apply, ScalarDiffOp.monomial]

/-- Congruence of `ScalarDiffOp.apply` when two functions agree on `X`. -/
theorem ScalarDiffOp.apply_congr {d s : ℕ} (L : ScalarDiffOp d s)
    {X : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : EqOn f g X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    L.apply X f x = L.apply X g x := by
  simp only [ScalarDiffOp.apply_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [multiPartialDerivWithin_congr X h r.1 hx]

/-- Additivity of `ScalarDiffOp.apply` in the function argument on `C^s` functions. -/
theorem ScalarDiffOp.apply_add {d s : ℕ} (L : ScalarDiffOp d s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ s f X) (hg : ContDiffOn ℝ s g X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    L.apply X (f + g) x = L.apply X f x + L.apply X g x := by
  simp only [ScalarDiffOp.apply_def, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hadd := multiPartialDerivWithin_add hU r.1 r.2 hf hg hx
  simp only [Pi.add_apply] at hadd
  rw [hadd]
  ring

/-- Homogeneity of `ScalarDiffOp.apply` in the function argument on `C^s` functions. -/
theorem ScalarDiffOp.apply_smul {d s : ℕ} (L : ScalarDiffOp d s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ s f X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    L.apply X (c • f) x = c * L.apply X f x := by
  simp only [ScalarDiffOp.apply_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsmul := multiPartialDerivWithin_smul hU c r.1 r.2 hf hx
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [hsmul]
  ring

/-- Vector-valued linear differential operator of order `≤ s` acting on
`EuclideanSpace ℝ (Fin Q)`-valued functions (`O_{Q,s}`): given by weights `beta : Fin Q → ℝ`
and component scalar operators `ops : Fin Q → ScalarDiffOp d s`. -/
@[ext]
structure VectorDiffOp (d Q s : ℕ) where
  /-- Component weights `β_q ∈ ℝ` for `q : Fin Q`. -/
  beta : Fin Q → ℝ
  /-- Component scalar differential operators `L_q ∈ O_{1,s}` for `q : Fin Q`. -/
  ops : Fin Q → ScalarDiffOp d s

/-- Action `(D f)(x) = ∑ q, D.beta q * (D.ops q).apply X (fun z ↦ f z q) x` of a vector
differential operator `D : VectorDiffOp d Q s` on `f : E → EuclideanSpace ℝ (Fin Q)` within `X`
at `x`. -/
def VectorDiffOp.apply {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Q))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q : Fin Q, D.beta q * (D.ops q).apply X (fun z ↦ f z q) x

/-- Definitional unfolding of `VectorDiffOp.apply`. -/
theorem VectorDiffOp.apply_def {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Q))
    (x : EuclideanSpace ℝ (Fin d)) :
    D.apply X f x = ∑ q : Fin Q, D.beta q * (D.ops q).apply X (fun z ↦ f z q) x :=
  rfl

/-- Congruence of `VectorDiffOp.apply` when two vector-valued functions agree on `X`. -/
theorem VectorDiffOp.apply_congr {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Q)}
    (h : EqOn f g X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    D.apply X f x = D.apply X g x := by
  simp only [VectorDiffOp.apply_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(D.ops q).apply_congr (fun z hz ↦ congrArg (fun v ↦ v q) (h hz)) hx]

/-- Additivity of `VectorDiffOp.apply` on `C^s` functions. -/
theorem VectorDiffOp.apply_add {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Q)}
    (hf : ContDiffOn ℝ s f X) (hg : ContDiffOn ℝ s g X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    D.apply X (f + g) x = D.apply X f x + D.apply X g x := by
  simp only [VectorDiffOp.apply_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfq : ContDiffOn ℝ s (fun z ↦ f z q) X :=
    (coordProjCLM Q q).contDiff.comp_contDiffOn hf
  have hgq : ContDiffOn ℝ s (fun z ↦ g z q) X :=
    (coordProjCLM Q q).contDiff.comp_contDiffOn hg
  have hadd := (D.ops q).apply_add hU hfq hgq hx
  change D.beta q * (D.ops q).apply X ((fun z ↦ f z q) + (fun z ↦ g z q)) x = _
  rw [hadd]; ring

/-- Homogeneity of `VectorDiffOp.apply` on `C^s` functions. -/
theorem VectorDiffOp.apply_smul {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hU : UniqueDiffOn ℝ X)
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin Q)}
    (hf : ContDiffOn ℝ s f X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    D.apply X (c • f) x = c * D.apply X f x := by
  simp only [VectorDiffOp.apply_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfq : ContDiffOn ℝ s (fun z ↦ f z q) X :=
    (coordProjCLM Q q).contDiff.comp_contDiffOn hf
  have hsmul := (D.ops q).apply_smul hU c hfq hx
  change D.beta q * (D.ops q).apply X (c • (fun z ↦ f z q)) x = _
  rw [hsmul]; ring

/-- Kernel action `D K(x', x) ∈ EuclideanSpace ℝ (Fin Q)` obtained by applying `D` to the second
argument `w ↦ K x' w` at `x`: its `p`-th coordinate is
`∑ q, D.beta q * (D.ops q).apply X (fun w ↦ K x' w p q) x`. -/
def VectorDiffOp.applyKernelLeft {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 fun p : Fin Q ↦
    ∑ q : Fin Q, D.beta q * (D.ops q).apply X (fun w ↦ K x' w p q) x

/-- Definitional unfolding of `VectorDiffOp.applyKernelLeft`. -/
theorem VectorDiffOp.applyKernelLeft_def {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    D.applyKernelLeft X K x' x =
      WithLp.toLp 2 fun p : Fin Q ↦
        ∑ q : Fin Q, D.beta q * (D.ops q).apply X (fun w ↦ K x' w p q) x :=
  rfl

/-- Coordinate evaluation of `D.applyKernelLeft X K x' x`. -/
@[simp, grind =]
theorem VectorDiffOp.applyKernelLeft_apply {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (x' x : EuclideanSpace ℝ (Fin d)) (p : Fin Q) :
    (D.applyKernelLeft X K x' x) p =
      ∑ q : Fin Q, D.beta q * (D.ops q).apply X (fun w ↦ K x' w p q) x :=
  rfl

/-- Bilinear kernel differential pairing `(Dtilde^⊤ D K)(x', x)`. -/
def VectorDiffOp.applyKernelPair {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (Dtilde : VectorDiffOp d Q s)
    (x' x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : Fin Q, ∑ q : Fin Q, Dtilde.beta p * D.beta q *
    (Dtilde.ops p).coeff.sum fun rtilde ctilde ↦
      (D.ops q).coeff.sum fun r c ↦
        ctilde * c * mixedPartialDerivWithin X rtilde.1 r.1 (fun a b ↦ K a b p q) x' x

/-- Definitional unfolding of `VectorDiffOp.applyKernelPair`. -/
theorem VectorDiffOp.applyKernelPair_def {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (Dtilde : VectorDiffOp d Q s)
    (x' x : EuclideanSpace ℝ (Fin d)) :
    D.applyKernelPair X K Dtilde x' x =
      ∑ p : Fin Q, ∑ q : Fin Q, Dtilde.beta p * D.beta q *
        (Dtilde.ops p).coeff.sum fun rtilde ctilde ↦
          (D.ops q).coeff.sum fun r c ↦
            ctilde * c * mixedPartialDerivWithin X rtilde.1 r.1 (fun a b ↦ K a b p q) x' x :=
  rfl

/-- Under `IsMixedContDiffOn s K X` and `UniqueDiffOn ℝ X`, `D.applyKernelPair X K Dtilde x' x`
coincides with `Dtilde.apply X (fun z ↦ D.applyKernelLeft X K z x) x'` for all `x', x ∈ X`. -/
theorem VectorDiffOp.applyKernelPair_eq_apply_applyKernelLeft {d Q s : ℕ}
    (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X) (hU : UniqueDiffOn ℝ X)
    (Dtilde : VectorDiffOp d Q s)
    {x' x : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ X) (hx : x ∈ X) :
    D.applyKernelPair X K Dtilde x' x =
      Dtilde.apply X (fun z ↦ D.applyKernelLeft X K z x) x' := by
  rw [VectorDiffOp.apply_def, VectorDiffOp.applyKernelPair_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [VectorDiffOp.applyKernelLeft_apply, ScalarDiffOp.apply_def, Finsupp.sum]
  have hsum_cd : ∀ (q : Fin Q) (r : {r : Fin d → ℕ // ∑ k : Fin d, r k ≤ s}),
      ContDiffOn ℝ s (fun z ↦ multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x) X :=
    fun q r ↦ by
      simpa [mixedPartialDerivWithin_def] using
        hK.contDiffOn_fst 0 r.1 (by simp) r.2 x hx p q
  have hlin_q : ∀ q : Fin Q,
      ContDiffOn ℝ s (fun z ↦ D.beta q * ∑ r ∈ (D.ops q).coeff.support,
        (D.ops q).coeff r * multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x) X :=
    fun q ↦ ContDiffOn.const_smul (D.beta q)
      (ContDiffOn.sum fun r _ ↦ ContDiffOn.const_smul ((D.ops q).coeff r) (hsum_cd q r))
  have hrhs_inner : ∀ rtilde ∈ (Dtilde.ops p).coeff.support,
      (Dtilde.ops p).coeff rtilde *
        multiPartialDerivWithin X rtilde.1
          (fun z ↦ ∑ q : Fin Q, D.beta q * ∑ r ∈ (D.ops q).coeff.support,
            (D.ops q).coeff r * multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x) x' =
        ∑ q : Fin Q, D.beta q * ∑ r ∈ (D.ops q).coeff.support,
          (Dtilde.ops p).coeff rtilde * (D.ops q).coeff r *
            mixedPartialDerivWithin X rtilde.1 r.1 (fun a b ↦ K a b p q) x' x := by
    intro rtilde _
    rw [multiPartialDerivWithin_sum hU Finset.univ _ rtilde.1 s rtilde.2
      (fun q _ ↦ hlin_q q) hx', Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsum_q : ContDiffOn ℝ s (fun z ↦ ∑ r ∈ (D.ops q).coeff.support,
        (D.ops q).coeff r * multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x) X :=
      ContDiffOn.sum fun r _ ↦ ContDiffOn.const_smul ((D.ops q).coeff r) (hsum_cd q r)
    have hsm1 := multiPartialDerivWithin_smul (F := ℝ) hU (D.beta q) rtilde.1 rtilde.2 hsum_q hx'
    simp only [Pi.smul_apply, smul_eq_mul] at hsm1
    change (Dtilde.ops p).coeff rtilde * (multiPartialDerivWithin X rtilde.1
      (D.beta q • fun z ↦ ∑ r ∈ (D.ops q).coeff.support,
        (D.ops q).coeff r * multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x) x') = _
    rw [hsm1, multiPartialDerivWithin_sum hU (D.ops q).coeff.support
      (fun r z ↦ (D.ops q).coeff r * multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x)
      rtilde.1 s rtilde.2
      (fun r _ ↦ ContDiffOn.const_smul ((D.ops q).coeff r) (hsum_cd q r)) hx']
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsm2 := multiPartialDerivWithin_smul (F := ℝ) hU ((D.ops q).coeff r) rtilde.1 rtilde.2
      (hsum_cd q r) hx'
    simp only [Pi.smul_apply, smul_eq_mul] at hsm2
    change (Dtilde.ops p).coeff rtilde * (D.beta q * (multiPartialDerivWithin X rtilde.1
      ((D.ops q).coeff r • fun z ↦ multiPartialDerivWithin X r.1 (fun w ↦ K z w p q) x) x')) = _
    rw [hsm2, ← mixedPartialDerivWithin_def]
    ring
  rw [Finset.sum_congr rfl hrhs_inner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Finset.mul_sum, mul_assoc]

end DifferentialOperators

end

end RKHS
