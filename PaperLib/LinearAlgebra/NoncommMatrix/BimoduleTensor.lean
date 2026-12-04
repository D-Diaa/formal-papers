module

public import PaperLib.LinearAlgebra.NoncommMatrix.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.BigOperators.Fin

/-!
# Bimodule Sandwich Operators, Polylinear Words, and Noncommutative Tensor Determinants

This module develops bimodule sandwich evaluation on `A ⊗[D] A` and `(A ⊗[D] A) ⊗[D] A` over a
commutative base semiring `D` and an associative `D`-algebra `A`, passive coordinate and tensor
transformation laws under the column-by-row general linear action from
`PaperLib.LinearAlgebra.NoncommMatrix.Basic`, `n`-ary polylinear word contractions, and the
noncommutative determinant-like tensor operator `Algebra.tensorDetStar`.

## Main declarations

- `Algebra.bimoduleSandwichEval`, `Algebra.bimoduleInnerRightAct`,
  `Algebra.bimoduleOuterRightAct`, `Algebra.bimoduleOuterLeftAct`: bimodule sandwich evaluation
  `a ⊗ₜ b ↦ (x ↦ a * x * b)` and its compatible right/left factor endomorphisms on `A ⊗[D] A`.
- `Algebra.bimoduleTensorCoordEval`, `Algebra.bimoduleTensorCoordLinearMap`,
  `Algebra.bimoduleTensorVecEval`, `Algebra.passiveTransformLinearTensor`,
  `Algebra.passiveCrTransformLinearTensor`: coordinate and vector evaluation of linear tensors
  valued in `A ⊗[D] A`, passive transformation laws, and commutative collapse.
- `Algebra.polylinearWordSandwichEval`, `Algebra.passiveTransformPolylinearWord`,
  `Algebra.passiveCrTransformPolylinearWord`, `Algebra.polylinearWordCoordEval`,
  `Algebra.polylinearWordVecEval`: arbitrary-arity `n`-ary polylinear word sandwich contraction
  and passive transformation invariance.
- `Algebra.bilinearSandwichEval`, `Algebra.bilinearSandwichTensorEval`,
  `Algebra.bilinearFactorTransform`, `Algebra.bilinearTensorCoordEval`,
  `Algebra.bilinearTensorVecEval`, `Algebra.passiveCrTransformBilinearTensor`: 3-fold bilinear
  sandwich operators on `(A ⊗[D] A) ⊗[D] A` and passive transformation laws.
- `Algebra.tensorDetStar`: the noncommutative `2 × 2` determinant-like tensor
  `u₁ ⊗ₜ v₂ - v₁ ⊗ₜ u₂` in `A ⊗[D] A`, its alternating properties, skew-symmetric bilinear
  decomposition, passive transformation laws, and concrete nontrivial witnesses over
  `Matrix (Fin 2) (Fin 2) ℚ`.
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra

/-! ### Bimodule sandwich operators on `A ⊗[D] A` and passive transformation of linear tensors -/

section BimoduleSandwich

variable {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]

/-- Bimodule sandwich evaluation `A ⊗[D] A →ₗ[D] (A →ₗ[D] A)` sending a pure tensor `a ⊗ₜ[D] b`
to the two-sided multiplication operator `x ↦ a * x * b`. -/
def bimoduleSandwichEval : A ⊗[D] A →ₗ[D] (A →ₗ[D] A) :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun x ↦ a * x * b
              map_add' := fun x y ↦ by simp [mul_add, add_mul]
              map_smul' := fun r x ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
          map_add' := fun b₁ b₂ ↦ by ext x; simp [mul_add]
          map_smul' := fun r b ↦ by ext x; simp [Algebra.mul_smul_comm] }
      map_add' := fun a₁ a₂ ↦ by ext b x; simp [add_mul]
      map_smul' := fun r a ↦ by ext b x; simp [Algebra.smul_mul_assoc] }

@[simp, grind =]
theorem bimoduleSandwichEval_tmul (a b x : A) :
    bimoduleSandwichEval (a ⊗ₜ[D] b) x = a * x * b := rfl

theorem bimoduleSandwichEval_one_tmul (b x : A) :
    bimoduleSandwichEval ((1 : A) ⊗ₜ[D] b) x = x * b := by simp

theorem bimoduleSandwichEval_tmul_one (a x : A) :
    bimoduleSandwichEval (a ⊗ₜ[D] (1 : A)) x = a * x := by simp

theorem bimoduleSandwichEval_one_tmul_one (x : A) :
    bimoduleSandwichEval ((1 : A) ⊗ₜ[D] (1 : A)) x = x := by simp

/-- Inner right factor action on `A ⊗[D] A` sending `a ⊗ₜ[D] b ↦ a ⊗ₜ[D] (c * b)`, compatible with
right multiplication of the argument under `Algebra.bimoduleSandwichEval`. -/
def bimoduleInnerRightAct (c : A) : A ⊗[D] A →ₗ[D] A ⊗[D] A :=
  TensorProduct.map LinearMap.id (LinearMap.mulLeft D c)

/-- Outer right factor action on `A ⊗[D] A` sending `a ⊗ₜ[D] b ↦ a ⊗ₜ[D] (b * d)`, compatible with
right multiplication of the output under `Algebra.bimoduleSandwichEval`. -/
def bimoduleOuterRightAct (d : A) : A ⊗[D] A →ₗ[D] A ⊗[D] A :=
  TensorProduct.map LinearMap.id (LinearMap.mulRight D d)

/-- Outer left factor action on `A ⊗[D] A` sending `a ⊗ₜ[D] b ↦ (c * a) ⊗ₜ[D] b`, compatible with
left multiplication of the output under `Algebra.bimoduleSandwichEval`. -/
def bimoduleOuterLeftAct (c : A) : A ⊗[D] A →ₗ[D] A ⊗[D] A :=
  TensorProduct.map (LinearMap.mulLeft D c) LinearMap.id

@[simp, grind =]
theorem bimoduleInnerRightAct_tmul (c a b : A) :
    bimoduleInnerRightAct (D := D) c (a ⊗ₜ[D] b) = a ⊗ₜ[D] (c * b) := rfl

@[simp, grind =]
theorem bimoduleOuterRightAct_tmul (d a b : A) :
    bimoduleOuterRightAct (D := D) d (a ⊗ₜ[D] b) = a ⊗ₜ[D] (b * d) := rfl

@[simp, grind =]
theorem bimoduleOuterLeftAct_tmul (c a b : A) :
    bimoduleOuterLeftAct (D := D) c (a ⊗ₜ[D] b) = (c * a) ⊗ₜ[D] b := rfl

/-- Applying `bimoduleInnerRightAct c` to a tensor multiplies the sandwich argument on the right
by `c`. -/
@[simp]
theorem bimoduleSandwichEval_bimoduleInnerRightAct (c : A) (t : A ⊗[D] A) (x : A) :
    bimoduleSandwichEval (bimoduleInnerRightAct c t) x = bimoduleSandwichEval t (x * c) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [mul_assoc]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Applying `bimoduleOuterRightAct d` to a tensor multiplies the sandwich output on the right
by `d`. -/
@[simp]
theorem bimoduleSandwichEval_bimoduleOuterRightAct (d : A) (t : A ⊗[D] A) (x : A) :
    bimoduleSandwichEval (bimoduleOuterRightAct d t) x = bimoduleSandwichEval t x * d := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [mul_assoc]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂, add_mul]

/-- Applying `bimoduleOuterLeftAct c` to a tensor multiplies the sandwich output on the left
by `c`. -/
@[simp]
theorem bimoduleSandwichEval_bimoduleOuterLeftAct (c : A) (t : A ⊗[D] A) (x : A) :
    bimoduleSandwichEval (bimoduleOuterLeftAct c t) x = c * bimoduleSandwichEval t x := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [mul_assoc]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]

end BimoduleSandwich

section LinearTensorPassive

variable {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]

/-- Coordinate evaluation of a matrix `T : ι → ι → A ⊗[D] A` of bimodule tensors on a coordinate
tuple `v : ι → A`, returning `i ↦ ∑ j, bimoduleSandwichEval (T i j) (v j)`. -/
def bimoduleTensorCoordEval {ι : Type*} [Fintype ι] (T : ι → ι → A ⊗[D] A) (v : ι → A) : ι → A :=
  fun i ↦ ∑ j, bimoduleSandwichEval (T i j) (v j)

/-- Definitional expansion of `Algebra.bimoduleTensorCoordEval`. -/
theorem bimoduleTensorCoordEval_def {ι : Type*} [Fintype ι] (T : ι → ι → A ⊗[D] A) (v : ι → A) :
    bimoduleTensorCoordEval T v = fun i ↦ ∑ j, bimoduleSandwichEval (T i j) (v j) := rfl

@[simp, grind =]
theorem bimoduleTensorCoordEval_apply {ι : Type*} [Fintype ι] (T : ι → ι → A ⊗[D] A)
    (v : ι → A) (i : ι) :
    bimoduleTensorCoordEval T v i = ∑ j, bimoduleSandwichEval (T i j) (v j) := rfl

/-- `D`-linear map bundling `Algebra.bimoduleTensorCoordEval T`. -/
def bimoduleTensorCoordLinearMap {ι : Type*} [Fintype ι] (T : ι → ι → A ⊗[D] A) :
    (ι → A) →ₗ[D] (ι → A) where
  toFun := bimoduleTensorCoordEval T
  map_add' v w := by ext i; simp [Finset.sum_add_distrib]
  map_smul' r v := by ext i; simp [Finset.smul_sum]

@[simp, grind =]
theorem bimoduleTensorCoordLinearMap_apply {ι : Type*} [Fintype ι] (T : ι → ι → A ⊗[D] A)
    (v : ι → A) : bimoduleTensorCoordLinearMap T v = bimoduleTensorCoordEval T v := rfl

/-- Vector evaluation of a bimodule linear tensor `T : ι → ι → A ⊗[D] A` on coordinates `v : ι → A`
and basis family `e : ι → V` in a left `A`-module `V`. -/
def bimoduleTensorVecEval {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module A V]
    (T : ι → ι → A ⊗[D] A) (v : ι → A) (e : ι → V) : V :=
  Matrix.leftColVecComb (bimoduleTensorCoordEval T v) e

/-- Definitional expansion of `Algebra.bimoduleTensorVecEval`. -/
theorem bimoduleTensorVecEval_def {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module A V]
    (T : ι → ι → A ⊗[D] A) (v : ι → A) (e : ι → V) :
    bimoduleTensorVecEval T v e = Matrix.leftColVecComb (bimoduleTensorCoordEval T v) e := rfl

/-- Passive transformation of a bimodule linear tensor `T : ι → ι → A ⊗[D] A` by a pair of
transition matrices `(g, h)`. -/
def passiveTransformLinearTensor {ι : Type*} [Fintype ι] (g h : Matrix ι ι A)
    (T : ι → ι → A ⊗[D] A) : ι → ι → A ⊗[D] A :=
  fun l k ↦ ∑ i, ∑ j, bimoduleOuterRightAct (h l i) (bimoduleInnerRightAct (g j k) (T i j))

/-- Definitional expansion of `Algebra.passiveTransformLinearTensor`. -/
theorem passiveTransformLinearTensor_def {ι : Type*} [Fintype ι] (g h : Matrix ι ι A)
    (T : ι → ι → A ⊗[D] A) :
    passiveTransformLinearTensor g h T =
      fun l k ↦ ∑ i, ∑ j, bimoduleOuterRightAct (h l i) (bimoduleInnerRightAct (g j k) (T i j)) :=
  rfl

@[simp, grind =]
theorem passiveTransformLinearTensor_apply {ι : Type*} [Fintype ι] (g h : Matrix ι ι A)
    (T : ι → ι → A ⊗[D] A) (l k : ι) :
    passiveTransformLinearTensor g h T l k =
      ∑ i, ∑ j, bimoduleOuterRightAct (h l i) (bimoduleInnerRightAct (g j k) (T i j)) := rfl

/-- Passive column-by-row transformation of a bimodule linear tensor `T : ι → ι → A ⊗[D] A` by
a square matrix `g` and its canonical column-by-row inverse `g.crInv`. -/
noncomputable def passiveCrTransformLinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι A) (T : ι → ι → A ⊗[D] A) : ι → ι → A ⊗[D] A :=
  passiveTransformLinearTensor g g.crInv T

/-- Definitional expansion of `Algebra.passiveCrTransformLinearTensor`. -/
theorem passiveCrTransformLinearTensor_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι A) (T : ι → ι → A ⊗[D] A) :
    passiveCrTransformLinearTensor g T = passiveTransformLinearTensor g g.crInv T := rfl

/-- Coordinate evaluation of a passively transformed bimodule linear tensor contracts the input
coordinates with `g` and the output coordinates with `h`. -/
theorem bimoduleTensorCoordEval_passiveTransformLinearTensor {ι : Type*} [Fintype ι]
    (g h : Matrix ι ι A) (T : ι → ι → A ⊗[D] A) (v₂ : ι → A) (l : ι) :
    bimoduleTensorCoordEval (passiveTransformLinearTensor g h T) v₂ l =
      Matrix.vecCrMul (bimoduleTensorCoordEval T (Matrix.vecCrMul v₂ g)) h l := by
  simp only [bimoduleTensorCoordEval_apply, passiveTransformLinearTensor_apply,
    Matrix.vecCrMul_apply, map_sum, LinearMap.sum_apply,
    bimoduleSandwichEval_bimoduleOuterRightAct, bimoduleSandwichEval_bimoduleInnerRightAct]
  calc
    ∑ k, ∑ i, ∑ j, bimoduleSandwichEval (T i j) (v₂ k * g j k) * h l i
      = ∑ i, ∑ k, ∑ j, bimoduleSandwichEval (T i j) (v₂ k * g j k) * h l i := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, bimoduleSandwichEval (T i j) (v₂ k * g j k) * h l i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, (∑ j, ∑ k, bimoduleSandwichEval (T i j) (v₂ k * g j k)) * h l i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Coordinate evaluation under passive column-by-row transformation by `g` transforms the
coordinate output by `g.crInv` after transforming the input by `g`. -/
theorem bimoduleTensorCoordEval_passiveCrTransformLinearTensor {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : Matrix ι ι A) (T : ι → ι → A ⊗[D] A) (v₂ : ι → A) :
    bimoduleTensorCoordEval (passiveCrTransformLinearTensor g T) v₂ =
      Matrix.vecCrMul (bimoduleTensorCoordEval T (Matrix.vecCrMul v₂ g)) g.crInv := by
  ext l
  exact bimoduleTensorCoordEval_passiveTransformLinearTensor g g.crInv T v₂ l

/-- Right-multiplying the passively transformed coordinate output by a column-by-row nonsingular
matrix `g` recovers `bimoduleTensorCoordEval T (Matrix.vecCrMul v₂ g)`. -/
theorem vecCrMul_bimoduleTensorCoordEval_passiveCrTransformLinearTensor {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : Matrix ι ι A} (hg : g.IsCrNonsingular)
    (T : ι → ι → A ⊗[D] A) (v₂ : ι → A) :
    Matrix.vecCrMul (bimoduleTensorCoordEval (passiveCrTransformLinearTensor g T) v₂) g =
      bimoduleTensorCoordEval T (Matrix.vecCrMul v₂ g) := by
  rw [bimoduleTensorCoordEval_passiveCrTransformLinearTensor, Matrix.vecCrMul_vecCrMul,
    hg.crInv_crMul, Matrix.vecCrMul_one]

/-- Passive basis-change invariance of `Algebra.bimoduleTensorVecEval` for a column-by-row
nonsingular transition matrix `g`. -/
theorem bimoduleTensorVecEval_passiveCrTransformLinearTensor {ι V : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module A V] {g : Matrix ι ι A} (hg : g.IsCrNonsingular)
    (T : ι → ι → A ⊗[D] A) (v₂ : ι → A) (e₁ : ι → V) :
    bimoduleTensorVecEval (passiveCrTransformLinearTensor g T) v₂ (Matrix.basisCrMul g e₁) =
      bimoduleTensorVecEval T (Matrix.vecCrMul v₂ g) e₁ := by
  rw [bimoduleTensorVecEval_def, bimoduleTensorVecEval_def,
    bimoduleTensorCoordEval_passiveCrTransformLinearTensor,
    Matrix.leftColVecComb_vecCrMul_crInv_basisCrMul hg]

/-- Over a commutative `D`-algebra `C`, evaluating the passive column-by-row transformation of
pure left-factor tensors `M i j ⊗ₜ 1` at `1` collapses to the conjugation
`((g.crMul M).crMul g.crInv) l k`. -/
theorem bimoduleSandwichEval_passiveCrTransformLinearTensor_tmul_one {ι C : Type*} [Fintype ι]
    [DecidableEq ι] [CommSemiring C] [Algebra D C] (g M : Matrix ι ι C) (l k : ι) :
    bimoduleSandwichEval
        (passiveCrTransformLinearTensor (D := D) g (fun i j ↦ M i j ⊗ₜ[D] (1 : C)) l k) 1 =
      ((g.crMul M).crMul g.crInv) l k := by
  simp only [passiveCrTransformLinearTensor_def, passiveTransformLinearTensor_apply,
    bimoduleInnerRightAct_tmul, bimoduleOuterRightAct_tmul, map_sum, LinearMap.sum_apply,
    bimoduleSandwichEval_tmul, Matrix.crMul_apply, Finset.sum_mul, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  exact mul_comm _ _

end LinearTensorPassive

/-! ### `n`-ary polylinear words and 3-fold bilinear tensor operators -/

section PolylinearWords

variable {A : Type*} [Semiring A]

/-- Recursive sandwich evaluation of an `n`-ary polylinear word with coefficient tuple
`a : Fin (n + 1) → A` and argument tuple `x : Fin n → A`:
`a 0` for `n = 0`, and `a 0 * x 0 * polylinearWordSandwichEval (a ∘ Fin.succ) (x ∘ Fin.succ)`
for `n + 1`. -/
def polylinearWordSandwichEval : {n : ℕ} → (Fin (n + 1) → A) → (Fin n → A) → A
  | 0, a, _ => a 0
  | _ + 1, a, x => a 0 * x 0 * polylinearWordSandwichEval (fun r ↦ a r.succ) (fun r ↦ x r.succ)

@[simp, grind =]
theorem polylinearWordSandwichEval_zero (a : Fin 1 → A) (x : Fin 0 → A) :
    polylinearWordSandwichEval a x = a 0 := rfl

@[simp, grind =]
theorem polylinearWordSandwichEval_succ {n : ℕ} (a : Fin (n + 2) → A) (x : Fin (n + 1) → A) :
    polylinearWordSandwichEval a x =
      a 0 * x 0 * polylinearWordSandwichEval (fun r ↦ a r.succ) (fun r ↦ x r.succ) := rfl

@[simp]
theorem polylinearWordSandwichEval_one (a : Fin 2 → A) (x : Fin 1 → A) :
    polylinearWordSandwichEval a x = a 0 * x 0 * a 1 := rfl

@[simp]
theorem polylinearWordSandwichEval_two (a : Fin 3 → A) (x : Fin 2 → A) :
    polylinearWordSandwichEval a x = a 0 * x 0 * (a 1 * x 1 * a 2) := rfl

/-- Passive factor transformation of an `n`-ary polylinear word `a : Fin (n + 1) → A`,
multiplying each `a r.succ` on the left by `c r` and `a (Fin.last n)` on the right by `d`. -/
def passiveTransformPolylinearWord :
    {n : ℕ} → (Fin n → A) → A → (Fin (n + 1) → A) → (Fin (n + 1) → A)
  | 0, _, d, a => fun _ ↦ a 0 * d
  | _ + 1, c, d, a =>
      Fin.cons (a 0) fun r ↦
        passiveTransformPolylinearWord (fun s ↦ c s.succ) d
          (Fin.cons (c 0 * a 1) fun s ↦ a s.succ.succ) r

@[simp]
theorem passiveTransformPolylinearWord_zero (c : Fin 0 → A) (d : A) (a : Fin 1 → A) (r : Fin 1) :
    passiveTransformPolylinearWord c d a r = a 0 * d := rfl

@[simp]
theorem passiveTransformPolylinearWord_succ_zero {n : ℕ} (c : Fin (n + 1) → A) (d : A)
    (a : Fin (n + 2) → A) : passiveTransformPolylinearWord c d a 0 = a 0 := rfl

@[simp]
theorem passiveTransformPolylinearWord_succ_succ {n : ℕ} (c : Fin (n + 1) → A) (d : A)
    (a : Fin (n + 2) → A) (r : Fin (n + 1)) :
    passiveTransformPolylinearWord c d a r.succ =
      passiveTransformPolylinearWord (fun s ↦ c s.succ) d
        (Fin.cons (c 0 * a 1) fun s ↦ a s.succ.succ) r := rfl

/-- Evaluating a passively transformed `n`-ary polylinear word multiplies each argument `x r` on the
right by `c r` and multiplies the final output on the right by `d`. -/
theorem polylinearWordSandwichEval_passiveTransformPolylinearWord {n : ℕ} (c : Fin n → A) (d : A)
    (a : Fin (n + 1) → A) (x : Fin n → A) :
    polylinearWordSandwichEval (passiveTransformPolylinearWord c d a) x =
      polylinearWordSandwichEval a (fun r ↦ x r * c r) * d := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [polylinearWordSandwichEval_succ, passiveTransformPolylinearWord_succ_zero]
    have htail :
        (fun r : Fin (m + 1) ↦ passiveTransformPolylinearWord c d a r.succ) =
          passiveTransformPolylinearWord (fun s ↦ c s.succ) d
            (Fin.cons (c 0 * a 1) fun s ↦ a s.succ.succ) :=
      funext (passiveTransformPolylinearWord_succ_succ c d a)
    rw [htail, ih]
    cases m with
    | zero => simp [mul_assoc]
    | succ k => simp [polylinearWordSandwichEval_succ, mul_assoc]

/-- Passive column-by-row transformation of an `n`-ary polylinear word `a : Fin (n + 1) → A`
indexed by `(l, i, j, k)`. -/
noncomputable def passiveCrTransformPolylinearWord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (g : Matrix ι ι A) (a : Fin (n + 1) → A) (l i : ι) (j k : Fin n → ι) :
    Fin (n + 1) → A :=
  passiveTransformPolylinearWord (fun r ↦ g (j r) (k r)) (g.crInv l i) a

/-- Definitional expansion of `Algebra.passiveCrTransformPolylinearWord`. -/
theorem passiveCrTransformPolylinearWord_def {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (g : Matrix ι ι A) (a : Fin (n + 1) → A) (l i : ι) (j k : Fin n → ι) :
    passiveCrTransformPolylinearWord g a l i j k =
      passiveTransformPolylinearWord (fun r ↦ g (j r) (k r)) (g.crInv l i) a := rfl

private lemma polylinearWordSandwichEval_sum_args {ι : Type*} [Fintype ι] :
    ∀ {n : ℕ} (a : Fin (n + 1) → A) (f : Fin n → ι → A),
      polylinearWordSandwichEval a (fun r ↦ ∑ k : ι, f r k) =
        ∑ k : Fin n → ι, polylinearWordSandwichEval a (fun r ↦ f r (k r))
  | 0, _, _ => by simp
  | n + 1, a, f => by
    rw [polylinearWordSandwichEval_succ, polylinearWordSandwichEval_sum_args,
      Finset.mul_sum (a := a 0), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)) _ _
      fun p ↦ by simp [Fin.consEquiv_apply]

/-- Coordinate evaluation of a family of `n`-ary polylinear words
`T : ι → (Fin n → ι) → Fin (n + 1) → A` on an `n`-tuple of coordinate vectors `v : Fin n → ι → A`,
returning `i ↦ ∑ j : Fin n → ι, polylinearWordSandwichEval (T i j) (fun r ↦ v r (j r))`. -/
def polylinearWordCoordEval {ι : Type*} [Fintype ι] {n : ℕ}
    (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v : Fin n → ι → A) : ι → A :=
  fun i ↦ ∑ j : Fin n → ι, polylinearWordSandwichEval (T i j) (fun r ↦ v r (j r))

/-- Definitional expansion of `Algebra.polylinearWordCoordEval`. -/
theorem polylinearWordCoordEval_def {ι : Type*} [Fintype ι] {n : ℕ}
    (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v : Fin n → ι → A) :
    polylinearWordCoordEval T v =
      fun i ↦ ∑ j : Fin n → ι, polylinearWordSandwichEval (T i j) (fun r ↦ v r (j r)) := rfl

@[simp, grind =]
theorem polylinearWordCoordEval_apply {ι : Type*} [Fintype ι] {n : ℕ}
    (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v : Fin n → ι → A) (i : ι) :
    polylinearWordCoordEval T v i =
      ∑ j : Fin n → ι, polylinearWordSandwichEval (T i j) (fun r ↦ v r (j r)) := rfl

/-- Vector evaluation of a family of `n`-ary polylinear words `T` on an `n`-tuple of coordinate
vectors `v : Fin n → ι → A` and basis family `e : ι → V` in a left `A`-module `V`. -/
def polylinearWordVecEval {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module A V] {n : ℕ}
    (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v : Fin n → ι → A) (e : ι → V) : V :=
  Matrix.leftColVecComb (polylinearWordCoordEval T v) e

/-- Definitional expansion of `Algebra.polylinearWordVecEval`. -/
theorem polylinearWordVecEval_def {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module A V] {n : ℕ}
    (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v : Fin n → ι → A) (e : ι → V) :
    polylinearWordVecEval T v e = Matrix.leftColVecComb (polylinearWordCoordEval T v) e := rfl

/-- Passive coordinate transformation law for an `n`-ary polylinear word family `T` under a pair
of transition matrices `(g, h)`. -/
theorem polylinearWordCoordEval_passiveTransform {ι : Type*} [Fintype ι] {n : ℕ}
    (g h : Matrix ι ι A) (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v₂ : Fin n → ι → A) (l : ι) :
    (∑ k : Fin n → ι, ∑ i : ι, ∑ j : Fin n → ι,
      polylinearWordSandwichEval
        (passiveTransformPolylinearWord (fun r ↦ g (j r) (k r)) (h l i) (T i j))
        (fun r ↦ v₂ r (k r))) =
      Matrix.vecCrMul (polylinearWordCoordEval T (fun r ↦ Matrix.vecCrMul (v₂ r) g)) h l := by
  simp_rw [polylinearWordSandwichEval_passiveTransformPolylinearWord]
  rw [Finset.sum_comm]
  simp only [Matrix.vecCrMul_apply, polylinearWordCoordEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polylinearWordSandwichEval_sum_args, Finset.sum_mul]

/-- Passive basis-change invariance of `Algebra.polylinearWordVecEval` under a column-by-row
nonsingular transition matrix `g`. -/
theorem polylinearWordVecEval_passiveCrTransform {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module A V] {n : ℕ} {g : Matrix ι ι A} (hg : g.IsCrNonsingular)
    (T : ι → (Fin n → ι) → Fin (n + 1) → A) (v₂ : Fin n → ι → A) (e₁ : ι → V) :
    Matrix.leftColVecComb
        (fun l ↦ ∑ k : Fin n → ι, ∑ i : ι, ∑ j : Fin n → ι,
          polylinearWordSandwichEval (passiveCrTransformPolylinearWord g (T i j) l i j k)
            (fun r ↦ v₂ r (k r)))
        (Matrix.basisCrMul g e₁) =
      polylinearWordVecEval T (fun r ↦ Matrix.vecCrMul (v₂ r) g) e₁ := by
  have hcoord :
      (fun l ↦ ∑ k : Fin n → ι, ∑ i : ι, ∑ j : Fin n → ι,
        polylinearWordSandwichEval (passiveCrTransformPolylinearWord g (T i j) l i j k)
          (fun r ↦ v₂ r (k r))) =
        Matrix.vecCrMul (polylinearWordCoordEval T (fun r ↦ Matrix.vecCrMul (v₂ r) g)) g.crInv :=
    funext (polylinearWordCoordEval_passiveTransform g g.crInv T v₂)
  rw [hcoord, polylinearWordVecEval_def, Matrix.leftColVecComb_vecCrMul_crInv_basisCrMul hg]

end PolylinearWords

section BilinearSandwich

variable {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]

/-- 3-fold bilinear sandwich evaluation `(A ⊗[D] A) ⊗[D] A →ₗ[D] (A →ₗ[D] (A →ₗ[D] A))` sending
`(a ⊗ₜ[D] b) ⊗ₜ[D] c` to the bilinear operator `u ↦ v ↦ a * u * b * v * c`. -/
def bilinearSandwichEval : (A ⊗[D] A) ⊗[D] A →ₗ[D] (A →ₗ[D] (A →ₗ[D] A)) :=
  TensorProduct.lift <| TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦
                { toFun := fun u ↦
                    { toFun := fun v ↦ a * u * b * v * c
                      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
                      map_smul' := fun _ _ ↦ by
                        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
                  map_add' := fun _ _ ↦ by ext v; simp [mul_add, add_mul]
                  map_smul' := fun _ _ ↦ by
                    ext v; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
              map_add' := fun _ _ ↦ by ext u v; simp [mul_add]
              map_smul' := fun _ _ ↦ by ext u v; simp [Algebra.mul_smul_comm] }
          map_add' := fun _ _ ↦ by ext c u v; simp [mul_add, add_mul]
          map_smul' := fun _ _ ↦ by
            ext c u v; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
      map_add' := fun _ _ ↦ by ext b c u v; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext b c u v; simp [Algebra.smul_mul_assoc] }

@[simp, grind =]
theorem bilinearSandwichEval_tmul (a b c u v : A) :
    bilinearSandwichEval ((a ⊗ₜ[D] b) ⊗ₜ[D] c) u v = a * u * b * v * c := rfl

/-- Tensor-uncurried 3-fold bilinear sandwich evaluation
`(A ⊗[D] A) ⊗[D] A →ₗ[D] (A ⊗[D] A →ₗ[D] A)` sending `(a ⊗ₜ[D] b) ⊗ₜ[D] c` and `u ⊗ₜ[D] v`
to `a * u * b * v * c`. -/
def bilinearSandwichTensorEval : (A ⊗[D] A) ⊗[D] A →ₗ[D] (A ⊗[D] A →ₗ[D] A) :=
  (TensorProduct.uncurry (RingHom.id D) A A A).comp (bilinearSandwichEval (D := D) (A := A))

@[simp, grind =]
theorem bilinearSandwichTensorEval_tmul (a b c u v : A) :
    bilinearSandwichTensorEval ((a ⊗ₜ[D] b) ⊗ₜ[D] c) (u ⊗ₜ[D] v) = a * u * b * v * c := rfl

/-- Factorwise endomorphism on `(A ⊗[D] A) ⊗[D] A` sending
`(a ⊗ₜ[D] b) ⊗ₜ[D] e ↦ (a ⊗ₜ[D] (c₁ * b)) ⊗ₜ[D] (c₂ * e * d)`, compatible with right-scaling the
two arguments by `c₁`, `c₂` and the output by `d`. -/
def bilinearFactorTransform (c₁ c₂ d : A) : (A ⊗[D] A) ⊗[D] A →ₗ[D] (A ⊗[D] A) ⊗[D] A :=
  TensorProduct.map (bimoduleInnerRightAct (D := D) c₁)
    ((LinearMap.mulRight D d).comp (LinearMap.mulLeft D c₂))

@[simp, grind =]
theorem bilinearFactorTransform_tmul (c₁ c₂ d a b e : A) :
    bilinearFactorTransform (D := D) c₁ c₂ d ((a ⊗ₜ[D] b) ⊗ₜ[D] e) =
      (a ⊗ₜ[D] (c₁ * b)) ⊗ₜ[D] (c₂ * e * d) := rfl

/-- Evaluating a factor-transformed 3-fold bilinear tensor right-multiplies the first argument by
`c₁`, the second argument by `c₂`, and the output by `d`. -/
@[simp]
theorem bilinearSandwichEval_bilinearFactorTransform (c₁ c₂ d : A) (t : (A ⊗[D] A) ⊗[D] A)
    (u v : A) :
    bilinearSandwichEval (bilinearFactorTransform c₁ c₂ d t) u v =
      bilinearSandwichEval t (u * c₁) (v * c₂) * d := by
  induction t using TensorProduct.inductionOn with
  | tmul t₁ e =>
    induction t₁ using TensorProduct.inductionOn with
    | tmul a b => simp [mul_assoc]
    | add x y ihx ihy => simp [TensorProduct.add_tmul, ihx, ihy, add_mul]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂, add_mul]

/-- Tensor-uncurried evaluation of a factor-transformed 3-fold bilinear tensor on `w : A ⊗[D] A`. -/
theorem bilinearSandwichTensorEval_bilinearFactorTransform (c₁ c₂ d : A)
    (t : (A ⊗[D] A) ⊗[D] A) (w : A ⊗[D] A) :
    bilinearSandwichTensorEval (bilinearFactorTransform c₁ c₂ d t) w =
      bilinearSandwichTensorEval t
        (TensorProduct.map (LinearMap.mulRight D c₁) (LinearMap.mulRight D c₂) w) * d := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    change bilinearSandwichEval (bilinearFactorTransform c₁ c₂ d t) u v =
      bilinearSandwichEval t (u * c₁) (v * c₂) * d
    exact bilinearSandwichEval_bilinearFactorTransform c₁ c₂ d t u v
  | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂, add_mul]

/-- Coordinate evaluation of a 3-fold bilinear tensor `B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A` on
coordinate tuples `u v : ι → A`. -/
def bilinearTensorCoordEval {ι : Type*} [Fintype ι]
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u v : ι → A) : ι → A :=
  fun i ↦ ∑ j₁, ∑ j₂, bilinearSandwichEval (B i j₁ j₂) (u j₁) (v j₂)

/-- Definitional expansion of `Algebra.bilinearTensorCoordEval`. -/
theorem bilinearTensorCoordEval_def {ι : Type*} [Fintype ι]
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u v : ι → A) :
    bilinearTensorCoordEval B u v =
      fun i ↦ ∑ j₁, ∑ j₂, bilinearSandwichEval (B i j₁ j₂) (u j₁) (v j₂) := rfl

@[simp, grind =]
theorem bilinearTensorCoordEval_apply {ι : Type*} [Fintype ι]
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u v : ι → A) (i : ι) :
    bilinearTensorCoordEval B u v i =
      ∑ j₁, ∑ j₂, bilinearSandwichEval (B i j₁ j₂) (u j₁) (v j₂) := rfl

/-- Vector evaluation of a 3-fold bilinear tensor `B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A` on
coordinate tuples `u v : ι → A` and basis family `e : ι → V` in a left `A`-module `V`. -/
def bilinearTensorVecEval {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module A V]
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u v : ι → A) (e : ι → V) : V :=
  Matrix.leftColVecComb (bilinearTensorCoordEval B u v) e

/-- Definitional expansion of `Algebra.bilinearTensorVecEval`. -/
theorem bilinearTensorVecEval_def {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module A V]
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u v : ι → A) (e : ι → V) :
    bilinearTensorVecEval B u v e = Matrix.leftColVecComb (bilinearTensorCoordEval B u v) e := rfl

/-- Passive column-by-row transformation of a 3-fold bilinear tensor
`B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A` by a square matrix `g` and its canonical inverse `g.crInv`. -/
noncomputable def passiveCrTransformBilinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι A) (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) :
    ι → ι → ι → (A ⊗[D] A) ⊗[D] A :=
  fun l k₁ k₂ ↦ ∑ i, ∑ j₁, ∑ j₂,
    bilinearFactorTransform (g j₁ k₁) (g j₂ k₂) (g.crInv l i) (B i j₁ j₂)

/-- Definitional expansion of `Algebra.passiveCrTransformBilinearTensor`. -/
theorem passiveCrTransformBilinearTensor_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι A) (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) :
    passiveCrTransformBilinearTensor g B =
      fun l k₁ k₂ ↦ ∑ i, ∑ j₁, ∑ j₂,
        bilinearFactorTransform (g j₁ k₁) (g j₂ k₂) (g.crInv l i) (B i j₁ j₂) := rfl

@[simp, grind =]
theorem passiveCrTransformBilinearTensor_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι A) (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (l k₁ k₂ : ι) :
    passiveCrTransformBilinearTensor g B l k₁ k₂ =
      ∑ i, ∑ j₁, ∑ j₂,
        bilinearFactorTransform (g j₁ k₁) (g j₂ k₂) (g.crInv l i) (B i j₁ j₂) := rfl

/-- Coordinate evaluation of a passively transformed 3-fold bilinear tensor contracts both input
tuples with `g` and the output coordinates with `g.crInv`. -/
theorem bilinearTensorCoordEval_passiveCrTransformBilinearTensor {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : Matrix ι ι A) (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u₂ v₂ : ι → A) :
    bilinearTensorCoordEval (passiveCrTransformBilinearTensor g B) u₂ v₂ =
      Matrix.vecCrMul
        (bilinearTensorCoordEval B (Matrix.vecCrMul u₂ g) (Matrix.vecCrMul v₂ g)) g.crInv := by
  ext l
  simp only [bilinearTensorCoordEval_apply, passiveCrTransformBilinearTensor_apply,
    Matrix.vecCrMul_apply, map_sum, LinearMap.sum_apply,
    bilinearSandwichEval_bilinearFactorTransform]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Passive basis-change invariance of `Algebra.bilinearTensorVecEval` for a column-by-row
nonsingular transition matrix `g`. -/
theorem bilinearTensorVecEval_passiveCrTransformBilinearTensor {ι V : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module A V] {g : Matrix ι ι A} (hg : g.IsCrNonsingular)
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u₂ v₂ : ι → A) (e₁ : ι → V) :
    bilinearTensorVecEval (passiveCrTransformBilinearTensor g B) u₂ v₂ (Matrix.basisCrMul g e₁) =
      bilinearTensorVecEval B (Matrix.vecCrMul u₂ g) (Matrix.vecCrMul v₂ g) e₁ := by
  rw [bilinearTensorVecEval_def, bilinearTensorVecEval_def,
    bilinearTensorCoordEval_passiveCrTransformBilinearTensor,
    Matrix.leftColVecComb_vecCrMul_crInv_basisCrMul hg]

end BilinearSandwich

/-! ### Noncommutative determinant-like tensor operator `Algebra.tensorDetStar` -/

section TensorDetStar

/-- Noncommutative `2 × 2` determinant-like tensor operator in `A ⊗[D] A`, defined by
`tensorDetStar D u₁ v₁ u₂ v₂ = u₁ ⊗ₜ[D] v₂ - v₁ ⊗ₜ[D] u₂`. -/
def tensorDetStar (D : Type*) [CommRing D] {A : Type*} [Ring A] [Algebra D A]
    (u₁ v₁ u₂ v₂ : A) : A ⊗[D] A :=
  u₁ ⊗ₜ[D] v₂ - v₁ ⊗ₜ[D] u₂

variable {D A : Type*} [CommRing D] [Ring A] [Algebra D A]

/-- Definitional expansion of `Algebra.tensorDetStar`. -/
theorem tensorDetStar_def (u₁ v₁ u₂ v₂ : A) :
    tensorDetStar D u₁ v₁ u₂ v₂ = u₁ ⊗ₜ[D] v₂ - v₁ ⊗ₜ[D] u₂ := rfl

/-- Swapping the two columns `(u₁, u₂)` and `(v₁, v₂)` negates `Algebra.tensorDetStar`. -/
theorem tensorDetStar_swap_cols (u₁ v₁ u₂ v₂ : A) :
    tensorDetStar D v₁ u₁ v₂ u₂ = -tensorDetStar D u₁ v₁ u₂ v₂ := by simp [tensorDetStar_def]

/-- Swapping the two rows `(u₁, v₁)` and `(u₂, v₂)` with tensor factor swap via
`TensorProduct.comm D A A` negates `Algebra.tensorDetStar`. -/
theorem tensorDetStar_swap_rows (u₁ v₁ u₂ v₂ : A) :
    TensorProduct.comm D A A (tensorDetStar D u₂ v₂ u₁ v₁) = -tensorDetStar D u₁ v₁ u₂ v₂ := by
  simp [tensorDetStar_def]

/-- Equal columns cause `Algebra.tensorDetStar` to vanish. -/
@[simp]
theorem tensorDetStar_self_cols (u₁ u₂ : A) : tensorDetStar D u₁ u₁ u₂ u₂ = 0 := by
  simp [tensorDetStar_def]

/-- Equal rows cause `Algebra.tensorDetStar` to vanish when the two entries are equal in both
positions. -/
theorem tensorDetStar_self_rows (u : A) : tensorDetStar D u u u u = 0 := by simp

/-- Evaluating a 3-fold bilinear tensor `t` on `tensorDetStar D u₁ v₁ u₂ v₂` equals the
antisymmetrized difference `bilinearSandwichEval t u₁ v₂ - bilinearSandwichEval t v₁ u₂`. -/
theorem bilinearSandwichTensorEval_apply_tensorDetStar (t : (A ⊗[D] A) ⊗[D] A)
    (u₁ v₁ u₂ v₂ : A) :
    bilinearSandwichTensorEval t (tensorDetStar D u₁ v₁ u₂ v₂) =
      bilinearSandwichEval t u₁ v₂ - bilinearSandwichEval t v₁ u₂ := by
  rw [tensorDetStar_def, map_sub]; rfl

/-- For a skew-symmetric 3-fold bilinear operator family satisfying
`bilinearSandwichEval (B j₂ j₁) y x = -bilinearSandwichEval (B j₁ j₂) x y`,
twice its double sum equals the double sum of the antisymmetrized differences. -/
theorem two_smul_skewSymmetric_bilinear_eq_sub {ι : Type*} [Fintype ι]
    (B : ι → ι → (A ⊗[D] A) ⊗[D] A)
    (hskew : ∀ j₁ j₂ x y,
      bilinearSandwichEval (B j₂ j₁) y x = -bilinearSandwichEval (B j₁ j₂) x y)
    (u v : ι → A) :
    (2 : D) • (∑ j₁, ∑ j₂, bilinearSandwichEval (B j₁ j₂) (u j₁) (v j₂)) =
      ∑ j₁, ∑ j₂,
        (bilinearSandwichEval (B j₁ j₂) (u j₁) (v j₂) -
          bilinearSandwichEval (B j₁ j₂) (v j₁) (u j₂)) := by
  have hswap :
      ∑ j₁, ∑ j₂, bilinearSandwichEval (B j₁ j₂) (u j₁) (v j₂) =
        ∑ j₁, ∑ j₂, -bilinearSandwichEval (B j₁ j₂) (v j₁) (u j₂) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ hskew j₁ j₂ (v j₁) (u j₂)
  rw [two_smul]
  conv_rhs => simp only [sub_eq_add_neg, Finset.sum_add_distrib]
  rw [← hswap]

/-- Twice the coordinate evaluation of a skew-symmetric 3-fold bilinear tensor `B` equals the
double sum of `bilinearSandwichTensorEval (B i j₁ j₂)` evaluated on
`tensorDetStar D (u j₁) (v j₁) (u j₂) (v j₂)`. -/
theorem two_smul_bilinearTensorCoordEval_eq_sum_tensorDetStar {ι : Type*} [Fintype ι]
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A)
    (hskew : ∀ i j₁ j₂ x y,
      bilinearSandwichEval (B i j₂ j₁) y x = -bilinearSandwichEval (B i j₁ j₂) x y)
    (u v : ι → A) (i : ι) :
    (2 : D) • bilinearTensorCoordEval B u v i =
      ∑ j₁, ∑ j₂,
        bilinearSandwichTensorEval (B i j₁ j₂) (tensorDetStar D (u j₁) (v j₁) (u j₂) (v j₂)) := by
  rw [bilinearTensorCoordEval_apply, two_smul_skewSymmetric_bilinear_eq_sub (B i) (hskew i) u v]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    (bilinearSandwichTensorEval_apply_tensorDetStar (B i j₁ j₂) (u j₁) (v j₁) (u j₂) (v j₂)).symm

/-- When `2` is invertible in `D`, the coordinate evaluation of a skew-symmetric 3-fold bilinear
tensor `B` decomposes as `⅟(2 : D)` times the double sum over `tensorDetStar`. -/
theorem bilinearTensorCoordEval_eq_invOf_two_sum_tensorDetStar {ι : Type*} [Fintype ι]
    [Invertible (2 : D)] (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A)
    (hskew : ∀ i j₁ j₂ x y,
      bilinearSandwichEval (B i j₂ j₁) y x = -bilinearSandwichEval (B i j₁ j₂) x y)
    (u v : ι → A) (i : ι) :
    bilinearTensorCoordEval B u v i =
      (⅟(2 : D)) • ∑ j₁, ∑ j₂,
        bilinearSandwichTensorEval (B i j₁ j₂) (tensorDetStar D (u j₁) (v j₁) (u j₂) (v j₂)) := by
  rw [← two_smul_bilinearTensorCoordEval_eq_sum_tensorDetStar B hskew u v i, ← mul_smul,
    invOf_mul_self, one_smul]

/-- Expansion of `tensorDetStar` evaluated on right-transformed coordinates `Matrix.vecCrMul u₂ g`
and `Matrix.vecCrMul v₂ g` as a double sum over factorwise right-multiplied `tensorDetStar`
tensors. -/
theorem tensorDetStar_vecCrMul_sum {ι : Type*} [Fintype ι] (g : Matrix ι ι A)
    (u₂ v₂ : ι → A) (j₁ j₂ : ι) :
    tensorDetStar D (Matrix.vecCrMul u₂ g j₁) (Matrix.vecCrMul v₂ g j₁)
        (Matrix.vecCrMul u₂ g j₂) (Matrix.vecCrMul v₂ g j₂) =
      ∑ k₁, ∑ k₂,
        TensorProduct.map (LinearMap.mulRight D (g j₁ k₁)) (LinearMap.mulRight D (g j₂ k₂))
          (tensorDetStar D (u₂ k₁) (v₂ k₁) (u₂ k₂) (v₂ k₂)) := by
  simp only [tensorDetStar_def, Matrix.vecCrMul_apply, map_sub, TensorProduct.map_tmul,
    LinearMap.mulRight_apply, Finset.sum_sub_distrib, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  congr 1 <;> exact Finset.sum_comm

/-- Passive coordinate transformation of the `tensorDetStar` pairing of a 3-fold bilinear tensor `B`
under `passiveCrTransformBilinearTensor g B`. -/
theorem bilinearSandwichTensorEval_passiveCrTransform_tensorDetStar {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : Matrix ι ι A) (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A)
    (u₂ v₂ : ι → A) (l : ι) :
    (∑ k₁, ∑ k₂,
      bilinearSandwichTensorEval (passiveCrTransformBilinearTensor g B l k₁ k₂)
        (tensorDetStar D (u₂ k₁) (v₂ k₁) (u₂ k₂) (v₂ k₂))) =
      Matrix.vecCrMul
        (fun i ↦ ∑ j₁, ∑ j₂,
          bilinearSandwichTensorEval (B i j₁ j₂)
            (tensorDetStar D (Matrix.vecCrMul u₂ g j₁) (Matrix.vecCrMul v₂ g j₁)
              (Matrix.vecCrMul u₂ g j₂) (Matrix.vecCrMul v₂ g j₂)))
        g.crInv l := by
  simp only [bilinearSandwichTensorEval_apply_tensorDetStar, Matrix.vecCrMul_apply,
    Finset.sum_sub_distrib, sub_mul]
  change bilinearTensorCoordEval (passiveCrTransformBilinearTensor g B) u₂ v₂ l -
      bilinearTensorCoordEval (passiveCrTransformBilinearTensor g B) v₂ u₂ l =
    Matrix.vecCrMul
      (bilinearTensorCoordEval B (Matrix.vecCrMul u₂ g) (Matrix.vecCrMul v₂ g)) g.crInv l -
    Matrix.vecCrMul
      (bilinearTensorCoordEval B (Matrix.vecCrMul v₂ g) (Matrix.vecCrMul u₂ g)) g.crInv l
  rw [bilinearTensorCoordEval_passiveCrTransformBilinearTensor,
    bilinearTensorCoordEval_passiveCrTransformBilinearTensor]

/-- Passive basis-change invariance of the vector combination formed from the `tensorDetStar`
pairing of a 3-fold bilinear tensor `B` under a column-by-row nonsingular matrix `g`. -/
theorem bilinearSandwichTensorEval_vec_passiveCrTransform_tensorDetStar {ι V : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommMonoid V] [Module A V] {g : Matrix ι ι A} (hg : g.IsCrNonsingular)
    (B : ι → ι → ι → (A ⊗[D] A) ⊗[D] A) (u₂ v₂ : ι → A) (e₁ : ι → V) :
    Matrix.leftColVecComb
        (fun l ↦ ∑ k₁, ∑ k₂,
          bilinearSandwichTensorEval (passiveCrTransformBilinearTensor g B l k₁ k₂)
            (tensorDetStar D (u₂ k₁) (v₂ k₁) (u₂ k₂) (v₂ k₂)))
        (Matrix.basisCrMul g e₁) =
      Matrix.leftColVecComb
        (fun i ↦ ∑ j₁, ∑ j₂,
          bilinearSandwichTensorEval (B i j₁ j₂)
            (tensorDetStar D (Matrix.vecCrMul u₂ g j₁) (Matrix.vecCrMul v₂ g j₁)
              (Matrix.vecCrMul u₂ g j₂) (Matrix.vecCrMul v₂ g j₂)))
        e₁ := by
  have hcoord := funext (bilinearSandwichTensorEval_passiveCrTransform_tensorDetStar g B u₂ v₂)
  rw [hcoord, Matrix.leftColVecComb_vecCrMul_crInv_basisCrMul hg]

end TensorDetStar

/-! ### Concrete nontrivial witnesses over `Matrix (Fin 2) (Fin 2) ℚ` -/

section Witnesses

/-- Over the noncommutative `ℚ`-algebra `A = Matrix (Fin 2) (Fin 2) ℚ`, `bimoduleSandwichEval`
strictly distinguishes left multiplication `a ⊗ₜ 1` from right multiplication `1 ⊗ₜ a`. -/
theorem exists_bimoduleSandwichEval_left_ne_right_matrix_rat :
    ∃ a x : Matrix (Fin 2) (Fin 2) ℚ,
      bimoduleSandwichEval (D := ℚ) (a ⊗ₜ[ℚ] (1 : Matrix (Fin 2) (Fin 2) ℚ)) x ≠
        bimoduleSandwichEval (D := ℚ) ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ] a) x := by
  let a : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let x : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨a, x, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h
  simp [a, x, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Over `D = ℚ` and `A = Matrix (Fin 2) (Fin 2) ℚ`, the determinant-like tensor
`Algebra.tensorDetStar` is genuinely nontrivial (admits a nonzero value). -/
theorem exists_tensorDetStar_ne_zero_matrix_rat :
    ∃ u₁ v₁ u₂ v₂ : Matrix (Fin 2) (Fin 2) ℚ, tensorDetStar ℚ u₁ v₁ u₂ v₂ ≠ 0 := by
  let a : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨a, 0, 0, b, ?_⟩
  intro h
  have heval := congrArg
    (fun w : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ ↦
      bilinearSandwichTensorEval (D := ℚ)
        (((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ] (1 : Matrix (Fin 2) (Fin 2) ℚ)) ⊗ₜ[ℚ]
          (1 : Matrix (Fin 2) (Fin 2) ℚ)) w 0 0) h
  simp [bilinearSandwichTensorEval_apply_tensorDetStar, a, b, Matrix.mul_apply] at heval

end Witnesses

end Algebra
