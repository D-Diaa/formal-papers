module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Spatial Lipschitz Bounds and Joint Parameter-Space Smoothness of Neural Networks

This module develops Euclidean operator-norm bounds, spatial Fréchet derivative and global
Lipschitz estimates, and joint state-parameter `ContDiff` regularity for feedforward artificial
neural networks (`NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, and `NeuralNetwork.ANN`):

1. **Euclidean affine-layer realizations and operator-norm bounds**: we define the Euclidean-space
   affine layer map `AffineLayer.evalEuclid`, its linear part `AffineLayer.weightCLM`, the
   `AffineLayer.weightOpNorm`, and `AffineLayer.frobeniusNorm`, proving
   `fderiv ℝ L.evalEuclid x = L.weightCLM`, `‖fderiv ℝ L.evalEuclid x‖ ≤ L.weightOpNorm`, and
   `L.weightOpNorm ≤ L.frobeniusNorm`. We lift realizations to `ANNChain.realizeEuclid` and define
   both the cumulative operator-norm product `ANNChain.weightNormProd` / `ANN.weightNormProd` and
   the cumulative Frobenius-norm product `ANNChain.frobeniusNormProd` / `ANN.frobeniusNormProd`,
   proving `weightNormProd_le_frobeniusNormProd`.
2. **Spatial Fréchet derivative and global Lipschitz bounds**: for any differentiable activation
   `a : ℝ → ℝ` with `|deriv a t| ≤ M` (`0 ≤ M`), we establish
   `‖fderiv ℝ (c.realizeEuclid a) x‖ ≤ M ^ c.hiddenLength * c.weightNormProd` and global
   Lipschitz bounds in terms of both `weightNormProd` and `frobeniusNormProd`. Specializing to
   `Real.tanh` (`|deriv Real.tanh t| ≤ 1`), we deduce spatial Fréchet derivative bounds and
   global Euclidean Lipschitz continuity for `ANNChain.realizeEuclid`, `ANN.realizeEuclidVec`,
   and `ANN.realizeEuclidScalar`.
3. **Joint `(x, θ)` `ContDiff` regularity**: for any template chain `c₀ : ANNChain m n` and
   `ContDiff ℝ k a`, the joint state-parameter evaluation
   `(x, θ) ↦ (c₀.ofParams θ.ofLp).realizeEuclid a x` is `ContDiff ℝ k`, specializing to `C^k`
   regularity for scalar `Real.tanh` networks.
4. **Non-vacuity and sharpness witnesses**: we construct a positive-dimension depth-2 network
   with strictly positive `weightNormProd`, the `2 × 2` identity layer `I_2` showing strict
   inequality `1 = weightOpNorm < frobeniusNorm = √2`, and prove that a 2-layer `Real.tanh` network
   with `W₁ = (2)`, `W₂ = (3)` attains `weightNormProd = 6` both in Fréchet derivative norm at the
   origin and as its sharp global Lipschitz constant.

## Main declarations

- **Euclidean layer and chain norms**:
  `NeuralNetwork.euclidCast`, `NeuralNetwork.multidimActEuclid`,
  `NeuralNetwork.AffineLayer.evalEuclid`, `NeuralNetwork.AffineLayer.weightCLM`,
  `NeuralNetwork.AffineLayer.weightOpNorm`, `NeuralNetwork.AffineLayer.weightOpNorm_nonneg`,
  `NeuralNetwork.AffineLayer.fderiv_evalEuclid`, `NeuralNetwork.AffineLayer.norm_fderiv_evalEuclid`,
  `NeuralNetwork.AffineLayer.norm_fderiv_evalEuclid_le`, `NeuralNetwork.AffineLayer.frobeniusNorm`,
  `NeuralNetwork.AffineLayer.weightOpNorm_le_frobeniusNorm`,
  `NeuralNetwork.ANNChain.realizeEuclid`, `NeuralNetwork.ANNChain.realizeEuclid_single`,
  `NeuralNetwork.ANNChain.realizeEuclid_cons`, `NeuralNetwork.ANN.realizeEuclidVec_eq_recast`,
  `NeuralNetwork.ANN.realizeEuclidScalar_eq_recast`, `NeuralNetwork.ANNChain.weightNormProd`,
  `NeuralNetwork.ANNChain.weightNormProd_nonneg`, `NeuralNetwork.ANNChain.frobeniusNormProd`,
  `NeuralNetwork.ANNChain.frobeniusNormProd_nonneg`,
  `NeuralNetwork.ANNChain.weightNormProd_le_frobeniusNormProd`, `NeuralNetwork.ANN.weightNormProd`,
  `NeuralNetwork.ANN.weightNormProd_nonneg`, `NeuralNetwork.ANN.frobeniusNormProd`,
  `NeuralNetwork.ANN.frobeniusNormProd_nonneg`,
  `NeuralNetwork.ANN.weightNormProd_le_frobeniusNormProd`.
- **Spatial Fréchet derivative and Lipschitz bounds**:
  `NeuralNetwork.ANNChain.differentiable_realizeEuclid`,
  `NeuralNetwork.ANNChain.norm_fderiv_realizeEuclid_le`,
  `NeuralNetwork.ANNChain.norm_fderiv_realizeEuclid_frobenius_le`,
  `NeuralNetwork.ANNChain.lipschitz_realizeEuclid`,
  `NeuralNetwork.ANNChain.lipschitz_realizeEuclid_frobenius`, `NeuralNetwork.abs_deriv_tanh_le_one`,
  `NeuralNetwork.ANNChain.norm_fderiv_realizeEuclid_tanh_le`,
  `NeuralNetwork.ANNChain.norm_fderiv_realizeEuclid_tanh_frobenius_le`,
  `NeuralNetwork.ANNChain.lipschitz_realizeEuclid_tanh`,
  `NeuralNetwork.ANNChain.lipschitz_realizeEuclid_tanh_frobenius`,
  `NeuralNetwork.ANN.norm_fderiv_realizeEuclidVec_tanh_le`,
  `NeuralNetwork.ANN.norm_fderiv_realizeEuclidScalar_tanh_le`,
  `NeuralNetwork.ANN.lipschitz_realizeEuclidVec_tanh`,
  `NeuralNetwork.ANN.lipschitz_realizeEuclidScalar_tanh`,
  `NeuralNetwork.ANN.lipschitz_realizeEuclidVec_tanh_frobenius`,
  `NeuralNetwork.ANN.lipschitz_realizeEuclidScalar_tanh_frobenius`.
- **Joint `(x, θ)` `ContDiff` regularity**:
  `NeuralNetwork.ANNChain.contDiff_realize_ofParams`,
  `NeuralNetwork.ANNChain.contDiff_realizeEuclid_ofParams`,
  `NeuralNetwork.ANNChain.contDiff_realizeEuclidScalar_ofParams`,
  `NeuralNetwork.ANNChain.contDiff_realizeEuclidScalar_ofParams_tanh`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidScalar_ofParams_tanh`.
- **Non-vacuity and sharpness witnesses**:
  `NeuralNetwork.exists_ann_weightNormProd_pos`,
  `NeuralNetwork.exists_weightOpNorm_lt_frobeniusNorm`,
  `NeuralNetwork.exists_ann_tanh_lipschitz_sharp`.

## Formalization notes

None.
-/

@[expose] public section

namespace NeuralNetwork

/-! ### 1. Euclidean Casts, Affine-Layer Operator Norms, and Chain Realizations -/

section EuclideanBasics

/-- Isometric coordinate-reindexing linear isometry equivalence
`EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` along `h : m = n`. -/
noncomputable def euclidCast {m n : ℕ} (h : m = n) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)

lemma euclidCast_def {m n : ℕ} (h : m = n) :
    euclidCast h = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h) := rfl

@[simp, grind =]
lemma ofLp_euclidCast {m n : ℕ} (h : m = n) (x : EuclideanSpace ℝ (Fin m)) :
    (euclidCast h x).ofLp = castVec h.symm x.ofLp := rfl

@[simp, grind =]
lemma euclidCast_apply {m n : ℕ} (h : m = n) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    euclidCast h x i = x (i.cast h.symm) := rfl

@[simp, grind =]
lemma euclidCast_rfl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : euclidCast rfl x = x := by
  ext i; rfl

/-- Coordinatewise `d`-dimensional activation map lifted to `EuclideanSpace ℝ (Fin d)`. -/
def multidimActEuclid (a : ℝ → ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (multidimAct a x.ofLp)

lemma multidimActEuclid_def (a : ℝ → ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    multidimActEuclid a x = WithLp.toLp 2 (multidimAct a x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_multidimActEuclid (a : ℝ → ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (multidimActEuclid a x).ofLp = multidimAct a x.ofLp := rfl

@[simp, grind =]
lemma multidimActEuclid_apply (a : ℝ → ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    multidimActEuclid a x i = a (x i) := rfl

end EuclideanBasics

namespace AffineLayer

/-- Euclidean-space realization `EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` of an
`AffineLayer m n`, defined by `x ↦ WithLp.toLp 2 (L.eval x.ofLp)`. -/
def evalEuclid {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (L.eval x.ofLp)

lemma evalEuclid_def {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    L.evalEuclid x = WithLp.toLp 2 (L.eval x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_evalEuclid {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    (L.evalEuclid x).ofLp = L.eval x.ofLp := rfl

@[simp, grind =]
lemma evalEuclid_apply {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin n) : L.evalEuclid x i = (L.weight.mulVec x.ofLp) i + L.bias i := rfl

/-- Continuous linear map on Euclidean space induced by the weight matrix `L.weight` of an
`AffineLayer m n`. -/
noncomputable def weightCLM {m n : ℕ} (L : AffineLayer m n) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin L.weight).toContinuousLinearMap

lemma weightCLM_def {m n : ℕ} (L : AffineLayer m n) :
    L.weightCLM = (Matrix.toEuclideanLin L.weight).toContinuousLinearMap := rfl

@[simp, grind =]
lemma ofLp_weightCLM {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    (L.weightCLM x).ofLp = L.weight.mulVec x.ofLp := rfl

@[simp, grind =]
lemma weightCLM_apply {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin n) : L.weightCLM x i = (L.weight.mulVec x.ofLp) i := rfl

lemma evalEuclid_eq_weightCLM_add {m n : ℕ} (L : AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) : L.evalEuclid x = L.weightCLM x + WithLp.toLp 2 L.bias := rfl

/-- Euclidean (`ℓ²`) operator norm `‖L.weightCLM‖` of the weight matrix of an `AffineLayer`. -/
noncomputable def weightOpNorm {m n : ℕ} (L : AffineLayer m n) : ℝ := ‖L.weightCLM‖

lemma weightOpNorm_def {m n : ℕ} (L : AffineLayer m n) : L.weightOpNorm = ‖L.weightCLM‖ := rfl

open scoped Matrix.Norms.L2Operator in
lemma weightOpNorm_eq_l2_opNorm {m n : ℕ} (L : AffineLayer m n) :
    L.weightOpNorm = ‖L.weight‖ := rfl

/-- The weight operator norm of any affine layer is nonnegative. -/
theorem weightOpNorm_nonneg {m n : ℕ} (L : AffineLayer m n) : 0 ≤ L.weightOpNorm := norm_nonneg _

lemma le_weightOpNorm {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    ‖L.weightCLM x‖ ≤ L.weightOpNorm * ‖x‖ := L.weightCLM.le_opNorm x

lemma weightOpNorm_le_iff {m n : ℕ} (L : AffineLayer m n) {C : ℝ} (hC : 0 ≤ C) :
    L.weightOpNorm ≤ C ↔ ∀ x : EuclideanSpace ℝ (Fin m), ‖L.weightCLM x‖ ≤ C * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hC

/-- Frobenius norm `√(∑ i, ∑ j, (L.weight i j) ^ 2)` of the weight matrix of an `AffineLayer`. -/
noncomputable def frobeniusNorm {m n : ℕ} (L : AffineLayer m n) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2)

lemma frobeniusNorm_def {m n : ℕ} (L : AffineLayer m n) :
    L.frobeniusNorm = Real.sqrt (∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2) := rfl

/-- The Frobenius norm of any affine layer is nonnegative. -/
theorem frobeniusNorm_nonneg {m n : ℕ} (L : AffineLayer m n) : 0 ≤ L.frobeniusNorm :=
  Real.sqrt_nonneg _

lemma frobeniusNorm_sq {m n : ℕ} (L : AffineLayer m n) :
    L.frobeniusNorm ^ 2 = ∑ i : Fin n, ∑ j : Fin m, L.weight i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
lemma frobeniusNorm_eq_matrix_norm {m n : ℕ} (L : AffineLayer m n) :
    L.frobeniusNorm = ‖L.weight‖ := by
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The Euclidean operator norm of an affine layer's weight matrix is bounded above by its
Frobenius norm. -/
theorem weightOpNorm_le_frobeniusNorm {m n : ℕ} (L : AffineLayer m n) :
    L.weightOpNorm ≤ L.frobeniusNorm := by
  refine L.weightCLM.opNorm_le_bound L.frobeniusNorm_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.frobeniusNorm_nonneg (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, L.frobeniusNorm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, weightCLM_apply, Matrix.mulVec, dotProduct]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin m ↦ L.weight i j)
    (fun j : Fin m ↦ x.ofLp j)
  have hxsq : (∑ j : Fin m, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rwa [hxsq] at hcs

/-- The Euclidean affine layer realization `L.evalEuclid` has Fréchet derivative `L.weightCLM` at
every point `x`. -/
theorem hasFDerivAt_evalEuclid {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt L.evalEuclid L.weightCLM x := by
  rw [show L.evalEuclid = fun y ↦ L.weightCLM y + WithLp.toLp 2 L.bias from
    funext L.evalEuclid_eq_weightCLM_add]
  exact L.weightCLM.hasFDerivAt.add_const (WithLp.toLp 2 L.bias)

theorem differentiableAt_evalEuclid {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ L.evalEuclid x := (L.hasFDerivAt_evalEuclid x).differentiableAt

theorem differentiable_evalEuclid {m n : ℕ} (L : AffineLayer m n) :
    Differentiable ℝ L.evalEuclid := fun x ↦ L.differentiableAt_evalEuclid x

/-- Exact Fréchet derivative of `L.evalEuclid` at `x`: `fderiv ℝ L.evalEuclid x = L.weightCLM`. -/
theorem fderiv_evalEuclid {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ L.evalEuclid x = L.weightCLM := (L.hasFDerivAt_evalEuclid x).fderiv

/-- Operator norm of the Fréchet derivative of `L.evalEuclid` at `x`. -/
theorem norm_fderiv_evalEuclid {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ L.evalEuclid x‖ = L.weightOpNorm := by rw [L.fderiv_evalEuclid x, weightOpNorm_def]

/-- Operator-norm bound `‖fderiv ℝ L.evalEuclid x‖ ≤ L.weightOpNorm` for an affine layer. -/
theorem norm_fderiv_evalEuclid_le {m n : ℕ} (L : AffineLayer m n) (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ L.evalEuclid x‖ ≤ L.weightOpNorm := (L.norm_fderiv_evalEuclid x).le

end AffineLayer

namespace ANNChain

/-- Euclidean-space realization `EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` of an
`ANNChain m n` with scalar activation function `a : ℝ → ℝ`. -/
def realizeEuclid {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (c.realize a x.ofLp)

lemma realizeEuclid_def {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    c.realizeEuclid a x = WithLp.toLp 2 (c.realize a x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_realizeEuclid {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (c.realizeEuclid a x).ofLp = c.realize a x.ofLp := rfl

@[simp, grind =]
lemma realizeEuclid_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (single L).realizeEuclid a x = L.evalEuclid x := rfl

@[simp, grind =]
lemma realizeEuclid_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (cons head tail).realizeEuclid a x =
      tail.realizeEuclid a (multidimActEuclid a (head.evalEuclid x)) := rfl

lemma realizeEuclid_cons_eq_comp {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) :
    (cons head tail).realizeEuclid a =
      (tail.realizeEuclid a) ∘ (multidimActEuclid a) ∘ head.evalEuclid := rfl

/-- Product of layerwise Euclidean operator norms `∏_{k=1}^L ‖W_k‖₂` along an `ANNChain`. -/
noncomputable def weightNormProd : {m n : ℕ} → ANNChain m n → ℝ
  | _, _, single L => L.weightOpNorm
  | _, _, cons head tail => tail.weightNormProd * head.weightOpNorm

@[simp, grind =]
lemma weightNormProd_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).weightNormProd = L.weightOpNorm := rfl

@[simp, grind =]
lemma weightNormProd_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).weightNormProd = tail.weightNormProd * head.weightOpNorm := rfl

/-- The layerwise operator-norm product of any chain is nonnegative. -/
theorem weightNormProd_nonneg {m n : ℕ} (c : ANNChain m n) : 0 ≤ c.weightNormProd := by
  induction c with
  | single L => exact L.weightOpNorm_nonneg
  | cons head tail ih => exact mul_nonneg ih head.weightOpNorm_nonneg

/-- Product of layerwise Frobenius norms `∏_{k=1}^L ‖W_k‖_F` along an `ANNChain`. -/
noncomputable def frobeniusNormProd : {m n : ℕ} → ANNChain m n → ℝ
  | _, _, single L => L.frobeniusNorm
  | _, _, cons head tail => tail.frobeniusNormProd * head.frobeniusNorm

@[simp, grind =]
lemma frobeniusNormProd_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).frobeniusNormProd = L.frobeniusNorm := rfl

@[simp, grind =]
lemma frobeniusNormProd_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).frobeniusNormProd = tail.frobeniusNormProd * head.frobeniusNorm := rfl

/-- The layerwise Frobenius-norm product of any chain is nonnegative. -/
theorem frobeniusNormProd_nonneg {m n : ℕ} (c : ANNChain m n) : 0 ≤ c.frobeniusNormProd := by
  induction c with
  | single L => exact L.frobeniusNorm_nonneg
  | cons head tail ih => exact mul_nonneg ih head.frobeniusNorm_nonneg

/-- The cumulative operator-norm product along an `ANNChain` is bounded by the cumulative
Frobenius-norm product: `c.weightNormProd ≤ c.frobeniusNormProd`. -/
theorem weightNormProd_le_frobeniusNormProd {m n : ℕ} (c : ANNChain m n) :
    c.weightNormProd ≤ c.frobeniusNormProd := by
  induction c with
  | single L => exact L.weightOpNorm_le_frobeniusNorm
  | cons head tail ih =>
    exact mul_le_mul ih head.weightOpNorm_le_frobeniusNorm head.weightOpNorm_nonneg
      tail.frobeniusNormProd_nonneg

end ANNChain

namespace ANN

/-- Product of layerwise Euclidean operator norms `∏_{k=1}^L ‖W_k‖₂` of an `ANN`. -/
noncomputable def weightNormProd (Φ : ANN) : ℝ := Φ.chain.weightNormProd

lemma weightNormProd_def (Φ : ANN) : Φ.weightNormProd = Φ.chain.weightNormProd := rfl

@[simp, grind =]
lemma weightNormProd_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).weightNormProd = c.weightNormProd := rfl

@[simp, grind =]
lemma weightNormProd_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).weightNormProd = L.weightOpNorm := rfl

/-- The layerwise operator-norm product of any `ANN` is nonnegative. -/
theorem weightNormProd_nonneg (Φ : ANN) : 0 ≤ Φ.weightNormProd := Φ.chain.weightNormProd_nonneg

/-- Product of layerwise Frobenius norms `∏_{k=1}^L ‖W_k‖_F` of an `ANN`. -/
noncomputable def frobeniusNormProd (Φ : ANN) : ℝ := Φ.chain.frobeniusNormProd

lemma frobeniusNormProd_def (Φ : ANN) :
    Φ.frobeniusNormProd = Φ.chain.frobeniusNormProd := rfl

@[simp, grind =]
lemma frobeniusNormProd_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).frobeniusNormProd = c.frobeniusNormProd := rfl

@[simp, grind =]
lemma frobeniusNormProd_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).frobeniusNormProd = L.frobeniusNorm := rfl

/-- The layerwise Frobenius-norm product of any `ANN` is nonnegative. -/
theorem frobeniusNormProd_nonneg (Φ : ANN) :
    0 ≤ Φ.frobeniusNormProd := Φ.chain.frobeniusNormProd_nonneg

/-- The cumulative operator-norm product of any `ANN` is bounded by its cumulative Frobenius-norm
product: `Φ.weightNormProd ≤ Φ.frobeniusNormProd`. -/
theorem weightNormProd_le_frobeniusNormProd (Φ : ANN) :
    Φ.weightNormProd ≤ Φ.frobeniusNormProd :=
  Φ.chain.weightNormProd_le_frobeniusNormProd

/-- Compatibility relating `ANN.realizeEuclidVec` to `Φ.chain.realizeEuclid` via isometric
dimension reindexing `euclidCast`. -/
theorem realizeEuclidVec_eq_recast (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidVec a hin hout x =
      euclidCast hout (Φ.chain.realizeEuclid a (euclidCast hin.symm x)) := rfl

lemma realizeEuclidVec_eq_comp (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    Φ.realizeEuclidVec a hin hout =
      (euclidCast hout) ∘ (Φ.chain.realizeEuclid a) ∘ (euclidCast hin.symm) := rfl

@[simp, grind =]
lemma realizeEuclidVec_rfl {d : ℕ} (c : ANNChain d d) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ANN.mk d d c).realizeEuclidVec a rfl rfl x = c.realizeEuclid a x := rfl

/-- Compatibility relating `ANN.realizeEuclidScalar` to `Φ.chain.realizeEuclid` via isometric
dimension reindexing `euclidCast`. -/
theorem realizeEuclidScalar_eq_recast (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalar a hin hout x =
      (euclidCast hout (Φ.chain.realizeEuclid a (euclidCast hin.symm x))) 0 := rfl

@[simp, grind =]
lemma realizeEuclidScalar_rfl {d : ℕ} (c : ANNChain d 1) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ANN.mk d 1 c).realizeEuclidScalar a rfl rfl x = c.realizeEuclid a x 0 := rfl

end ANN

/-! ### 2. Spatial Fréchet Derivative and Global Lipschitz Bounds -/

section SpatialFDeriv

/-- Diagonal continuous linear operator `v ↦ (w i * v i)_i` on `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def diagEuclidCLM {d : ℕ} (w : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ w i • PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i)

private lemma diagEuclidCLM_apply {d : ℕ} (w : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    diagEuclidCLM w v i = w i * v i := rfl

private lemma norm_diagEuclidCLM_le {d : ℕ} (w : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i : Fin d, |w i| ≤ M) :
    ‖diagEuclidCLM w‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, diagEuclidCLM_apply, mul_pow,
    ← sq_abs (w i)]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hM).mpr (hw i)) (sq_nonneg _)

private theorem hasFDerivAt_multidimActEuclid {a : ℝ → ℝ} (ha : Differentiable ℝ a) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (multidimActEuclid a) (diagEuclidCLM (fun i ↦ deriv a (x i))) x :=
  (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun i : Fin d ↦ a (x.ofLp i))).comp x
    (hasFDerivAt_pi.mpr fun i ↦
      (ha (x.ofLp i)).hasDerivAt.comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i))

private theorem differentiable_multidimActEuclid {a : ℝ → ℝ} (ha : Differentiable ℝ a) {d : ℕ} :
    Differentiable ℝ (multidimActEuclid a (d := d)) :=
  fun x ↦ (hasFDerivAt_multidimActEuclid ha x).differentiableAt

private theorem norm_fderiv_multidimActEuclid_le {a : ℝ → ℝ} (ha : Differentiable ℝ a) {M : ℝ}
    (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (multidimActEuclid a) x‖ ≤ M := by
  rw [(hasFDerivAt_multidimActEuclid ha x).fderiv]
  exact norm_diagEuclidCLM_le _ hM fun i ↦ hderiv (x i)

namespace ANNChain

/-- If `a : ℝ → ℝ` is differentiable everywhere, then `c.realizeEuclid a` is Fréchet
differentiable everywhere on `EuclideanSpace ℝ (Fin m)`. -/
theorem differentiable_realizeEuclid {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) :
    Differentiable ℝ (c.realizeEuclid a) := by
  induction c with
  | single L => exact L.differentiable_evalEuclid
  | cons head tail ih =>
    rw [realizeEuclid_cons_eq_comp]
    exact ih.comp ((differentiable_multidimActEuclid ha).comp head.differentiable_evalEuclid)

/-- Layerwise Fréchet derivative operator-norm bound: if `a : ℝ → ℝ` is differentiable with
`|deriv a t| ≤ M` (`0 ≤ M`), then for every `x : EuclideanSpace ℝ (Fin m)`,
`‖fderiv ℝ (c.realizeEuclid a) x‖ ≤ M ^ c.hiddenLength * c.weightNormProd`. -/
theorem norm_fderiv_realizeEuclid_le {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (c.realizeEuclid a) x‖ ≤ M ^ c.hiddenLength * c.weightNormProd := by
  induction c with
  | single L =>
    rw [hiddenLength_single, pow_zero, one_mul, weightNormProd_single]
    exact L.norm_fderiv_evalEuclid_le x
  | @cons m k n head tail ih =>
    let y := head.evalEuclid x
    let z := multidimActEuclid a y
    have h1 := head.differentiableAt_evalEuclid x
    have h2 := differentiable_multidimActEuclid ha y
    have h3 := tail.differentiable_realizeEuclid ha z
    rw [realizeEuclid_cons_eq_comp, fderiv_comp x h3 (h2.comp x h1), fderiv_comp x h2 h1]
    have hpow : M ^ tail.hiddenLength * M = M ^ (cons head tail).hiddenLength := by
      rw [hiddenLength_cons, ← pow_succ, hiddenLength_def]
      congr 1; have hlen := tail.one_le_length; omega
    calc ‖(fderiv ℝ (tail.realizeEuclid a) z).comp
            ((fderiv ℝ (multidimActEuclid a) y).comp (fderiv ℝ head.evalEuclid x))‖
      _ ≤ ‖fderiv ℝ (tail.realizeEuclid a) z‖ *
            ‖(fderiv ℝ (multidimActEuclid a) y).comp (fderiv ℝ head.evalEuclid x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (tail.realizeEuclid a) z‖ *
            (‖fderiv ℝ (multidimActEuclid a) y‖ * ‖fderiv ℝ head.evalEuclid x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (M ^ tail.hiddenLength * tail.weightNormProd) * (M * head.weightOpNorm) :=
          mul_le_mul (ih z)
            (mul_le_mul (norm_fderiv_multidimActEuclid_le ha hM hderiv y)
              (head.norm_fderiv_evalEuclid_le x) (norm_nonneg _) hM)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (pow_nonneg hM _) tail.weightNormProd_nonneg)
      _ = (M ^ tail.hiddenLength * M) * (tail.weightNormProd * head.weightOpNorm) := by ring
      _ = M ^ (cons head tail).hiddenLength * (cons head tail).weightNormProd := by
          rw [hpow, weightNormProd_cons]

/-- Global Euclidean Lipschitz continuity of `c.realizeEuclid a` when `a` has derivative bounded
by `M ≥ 0`. -/
theorem lipschitz_realizeEuclid {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖c.realizeEuclid a x - c.realizeEuclid a y‖ ≤
      M ^ c.hiddenLength * c.weightNormProd * ‖x - y‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ c.differentiable_realizeEuclid ha z)
    (fun z _ ↦ c.norm_fderiv_realizeEuclid_le ha hM hderiv z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [norm_sub_rev] using h

/-- Frobenius Fréchet derivative bound for `c.realizeEuclid a` when `|deriv a t| ≤ M`. -/
theorem norm_fderiv_realizeEuclid_frobenius_le {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (c.realizeEuclid a) x‖ ≤ M ^ c.hiddenLength * c.frobeniusNormProd :=
  (c.norm_fderiv_realizeEuclid_le ha hM hderiv x).trans
    (mul_le_mul_of_nonneg_left c.weightNormProd_le_frobeniusNormProd (pow_nonneg hM _))

/-- Global Euclidean Frobenius Lipschitz continuity of `c.realizeEuclid a` when
`|deriv a t| ≤ M`. -/
theorem lipschitz_realizeEuclid_frobenius {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖c.realizeEuclid a x - c.realizeEuclid a y‖ ≤
      M ^ c.hiddenLength * c.frobeniusNormProd * ‖x - y‖ :=
  (c.lipschitz_realizeEuclid ha hM hderiv x y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c.weightNormProd_le_frobeniusNormProd (pow_nonneg hM _))
      (norm_nonneg _))

end ANNChain

/-! #### Specialization to `Real.tanh` and Bundled `ANN`s -/

/-- The derivative of `Real.tanh` is bounded in absolute value by `1` everywhere on `ℝ`. -/
theorem abs_deriv_tanh_le_one (t : ℝ) : |deriv Real.tanh t| ≤ 1 := by
  rw [Real.deriv_tanh]
  have hcosh : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hsq : 1 ≤ Real.cosh t ^ 2 := by nlinarith
  have hpos : 0 < Real.cosh t ^ 2 := by positivity
  rw [abs_of_pos (div_pos zero_lt_one hpos)]
  exact (div_le_one hpos).mpr hsq

private lemma differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun t ↦ (Real.hasDerivAt_tanh t).differentiableAt

namespace ANNChain

/-- Every `Real.tanh`-activated `ANNChain` realization is Fréchet differentiable everywhere. -/
theorem differentiable_realizeEuclid_tanh {m n : ℕ} (c : ANNChain m n) :
    Differentiable ℝ (c.realizeEuclid Real.tanh) :=
  c.differentiable_realizeEuclid differentiable_tanh

/-- Spatial Fréchet derivative bound `‖fderiv ℝ (c.realizeEuclid Real.tanh) x‖ ≤ c.weightNormProd`
for `Real.tanh`-activated layer chains. -/
theorem norm_fderiv_realizeEuclid_tanh_le {m n : ℕ} (c : ANNChain m n)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (c.realizeEuclid Real.tanh) x‖ ≤ c.weightNormProd := by
  simpa using c.norm_fderiv_realizeEuclid_le differentiable_tanh zero_le_one abs_deriv_tanh_le_one x

/-- Global Euclidean Lipschitz bound for `Real.tanh`-activated layer chains. -/
theorem lipschitz_realizeEuclid_tanh {m n : ℕ} (c : ANNChain m n)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖c.realizeEuclid Real.tanh x - c.realizeEuclid Real.tanh y‖ ≤
      c.weightNormProd * ‖x - y‖ := by
  simpa using c.lipschitz_realizeEuclid differentiable_tanh zero_le_one abs_deriv_tanh_le_one x y

/-- Spatial Fréchet derivative bound using `frobeniusNormProd` for `Real.tanh` layer chains. -/
theorem norm_fderiv_realizeEuclid_tanh_frobenius_le {m n : ℕ} (c : ANNChain m n)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (c.realizeEuclid Real.tanh) x‖ ≤ c.frobeniusNormProd :=
  (c.norm_fderiv_realizeEuclid_tanh_le x).trans c.weightNormProd_le_frobeniusNormProd

/-- Global Euclidean Frobenius Lipschitz bound for `Real.tanh`-activated layer chains. -/
theorem lipschitz_realizeEuclid_tanh_frobenius {m n : ℕ} (c : ANNChain m n)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖c.realizeEuclid Real.tanh x - c.realizeEuclid Real.tanh y‖ ≤
      c.frobeniusNormProd * ‖x - y‖ :=
  (c.lipschitz_realizeEuclid_tanh x y).trans
    (mul_le_mul_of_nonneg_right c.weightNormProd_le_frobeniusNormProd (norm_nonneg _))

end ANNChain

namespace ANN

private noncomputable def scalarProj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1)

private lemma scalarProj0_apply (z : EuclideanSpace ℝ (Fin 1)) :
    scalarProj0 z = z.ofLp 0 := by
  simp [scalarProj0, EuclideanSpace.inner_single_left]

private lemma norm_scalarProj0_le : ‖scalarProj0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [scalarProj0_apply, one_mul]
  exact (Real.norm_eq_abs (z.ofLp 0)).symm.trans_le (PiLp.norm_apply_le z 0)

private lemma norm_euclidCast_clm_le {m n : ℕ} (h : m = n) :
    ‖(euclidCast h).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simp

private lemma realizeEuclidScalar_eq_comp (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    Φ.realizeEuclidScalar a hin hout =
      scalarProj0 ∘ ((euclidCast hout) ∘ (Φ.chain.realizeEuclid a) ∘
        (euclidCast hin.symm)) := by
  ext x
  exact (scalarProj0_apply (euclidCast hout (Φ.chain.realizeEuclid a (euclidCast hin.symm x)))).symm

private lemma norm_fderiv_conj_euclidCast {d d' m n : ℕ} (hin : m = d) (hout : n = d')
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ ((euclidCast hout) ∘ g ∘ (euclidCast hin.symm)) x‖ ≤
      ‖fderiv ℝ g (euclidCast hin.symm x)‖ := by
  let eIn := (euclidCast hin.symm).toContinuousLinearEquiv.toContinuousLinearMap
  let eOut := (euclidCast hout).toContinuousLinearEquiv.toContinuousLinearMap
  change ‖fderiv ℝ (eOut ∘ (g ∘ eIn)) x‖ ≤ ‖fderiv ℝ g (eIn x)‖
  rw [fderiv_comp x eOut.differentiableAt ((hg (eIn x)).comp x eIn.differentiableAt),
    fderiv_comp x (hg (eIn x)) eIn.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  calc ‖eOut.comp ((fderiv ℝ g (eIn x)).comp eIn)‖
    _ ≤ ‖eOut‖ * ‖(fderiv ℝ g (eIn x)).comp eIn‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖fderiv ℝ g (eIn x)‖ * ‖eIn‖) :=
        mul_le_mul (norm_euclidCast_clm_le hout) (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖fderiv ℝ g (eIn x)‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_euclidCast_clm_le hin.symm) (norm_nonneg _))
          zero_le_one
    _ = ‖fderiv ℝ g (eIn x)‖ := by ring

/-- Fréchet differentiability of `Φ.realizeEuclidVec` for any differentiable activation `a`. -/
theorem differentiable_realizeEuclidVec (Φ : ANN) {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    Differentiable ℝ (Φ.realizeEuclidVec a hin hout) := by
  rw [realizeEuclidVec_eq_comp]
  exact (euclidCast hout).toContinuousLinearEquiv.differentiable.comp
    ((Φ.chain.differentiable_realizeEuclid ha).comp
      (euclidCast hin.symm).toContinuousLinearEquiv.differentiable)

/-- Fréchet differentiability of `Φ.realizeEuclidScalar` for any differentiable activation `a`. -/
theorem differentiable_realizeEuclidScalar (Φ : ANN) {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    Differentiable ℝ (Φ.realizeEuclidScalar a hin hout) := by
  rw [realizeEuclidScalar_eq_comp]
  exact scalarProj0.differentiable.comp
    ((euclidCast hout).toContinuousLinearEquiv.differentiable.comp
      ((Φ.chain.differentiable_realizeEuclid ha).comp
        (euclidCast hin.symm).toContinuousLinearEquiv.differentiable))

/-- Spatial Fréchet derivative bound for `Φ.realizeEuclidVec` with `|deriv a t| ≤ M`. -/
theorem norm_fderiv_realizeEuclidVec_le (Φ : ANN) {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (Φ.realizeEuclidVec a hin hout) x‖ ≤ M ^ Φ.hiddenLength * Φ.weightNormProd :=
  (norm_fderiv_conj_euclidCast hin hout (Φ.chain.differentiable_realizeEuclid ha) x).trans
    (Φ.chain.norm_fderiv_realizeEuclid_le ha hM hderiv _)

/-- Spatial Fréchet derivative bound for `Φ.realizeEuclidScalar` with `|deriv a t| ≤ M`. -/
theorem norm_fderiv_realizeEuclidScalar_le (Φ : ANN) {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv a t| ≤ M) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (Φ.realizeEuclidScalar a hin hout) x‖ ≤
      M ^ Φ.hiddenLength * Φ.weightNormProd := by
  let conj := (euclidCast hout) ∘ (Φ.chain.realizeEuclid a) ∘ (euclidCast hin.symm)
  have hconj : DifferentiableAt ℝ conj x :=
    ((euclidCast hout).toContinuousLinearEquiv.differentiable.comp
      ((Φ.chain.differentiable_realizeEuclid ha).comp
        (euclidCast hin.symm).toContinuousLinearEquiv.differentiable)) x
  rw [realizeEuclidScalar_eq_comp, fderiv_comp x scalarProj0.differentiableAt hconj,
    ContinuousLinearMap.fderiv]
  calc ‖scalarProj0.comp (fderiv ℝ conj x)‖
    _ ≤ ‖scalarProj0‖ * ‖fderiv ℝ conj x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ conj x‖ := mul_le_mul_of_nonneg_right norm_scalarProj0_le (norm_nonneg _)
    _ = ‖fderiv ℝ conj x‖ := one_mul _
    _ ≤ ‖fderiv ℝ (Φ.chain.realizeEuclid a) (euclidCast hin.symm x)‖ :=
        norm_fderiv_conj_euclidCast hin hout (Φ.chain.differentiable_realizeEuclid ha) x
    _ ≤ M ^ Φ.hiddenLength * Φ.weightNormProd := Φ.chain.norm_fderiv_realizeEuclid_le ha hM hderiv _

/-- Spatial Fréchet derivative bound `‖fderiv ℝ (Φ.realizeEuclidVec Real.tanh hin hout) x‖ ≤
Φ.weightNormProd` for `Real.tanh`-activated networks. -/
theorem norm_fderiv_realizeEuclidVec_tanh_le (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (Φ.realizeEuclidVec Real.tanh hin hout) x‖ ≤ Φ.weightNormProd := by
  simpa using Φ.norm_fderiv_realizeEuclidVec_le differentiable_tanh zero_le_one
    abs_deriv_tanh_le_one hin hout x

/-- Spatial Fréchet derivative bound `‖fderiv ℝ (Φ.realizeEuclidScalar Real.tanh hin hout) x‖ ≤
Φ.weightNormProd` for scalar `Real.tanh`-activated networks. -/
theorem norm_fderiv_realizeEuclidScalar_tanh_le (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (Φ.realizeEuclidScalar Real.tanh hin hout) x‖ ≤ Φ.weightNormProd := by
  simpa using Φ.norm_fderiv_realizeEuclidScalar_le differentiable_tanh zero_le_one
    abs_deriv_tanh_le_one hin hout x

/-- Global Euclidean Lipschitz continuity of `Φ.realizeEuclidVec Real.tanh hin hout`. -/
theorem lipschitz_realizeEuclidVec_tanh (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖Φ.realizeEuclidVec Real.tanh hin hout x - Φ.realizeEuclidVec Real.tanh hin hout y‖ ≤
      Φ.weightNormProd * ‖x - y‖ := by
  simpa only [norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ Φ.differentiable_realizeEuclidVec differentiable_tanh hin hout z)
    (fun z _ ↦ Φ.norm_fderiv_realizeEuclidVec_tanh_le hin hout z)
    (Set.mem_univ y) (Set.mem_univ x)

/-- Global Euclidean Lipschitz continuity of `Φ.realizeEuclidScalar Real.tanh hin hout`:
`|Φ.realizeEuclidScalar Real.tanh hin hout x - Φ.realizeEuclidScalar Real.tanh hin hout y| ≤
Φ.weightNormProd * ‖x - y‖`. -/
theorem lipschitz_realizeEuclidScalar_tanh (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x y : EuclideanSpace ℝ (Fin d)) :
    |Φ.realizeEuclidScalar Real.tanh hin hout x - Φ.realizeEuclidScalar Real.tanh hin hout y| ≤
      Φ.weightNormProd * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ Φ.differentiable_realizeEuclidScalar differentiable_tanh hin hout z)
      (fun z _ ↦ Φ.norm_fderiv_realizeEuclidScalar_tanh_le hin hout z)
      (Set.mem_univ y) (Set.mem_univ x)

/-- Global Euclidean Frobenius Lipschitz continuity of `Φ.realizeEuclidVec Real.tanh hin hout`. -/
theorem lipschitz_realizeEuclidVec_tanh_frobenius (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖Φ.realizeEuclidVec Real.tanh hin hout x - Φ.realizeEuclidVec Real.tanh hin hout y‖ ≤
      Φ.frobeniusNormProd * ‖x - y‖ :=
  (Φ.lipschitz_realizeEuclidVec_tanh hin hout x y).trans
    (mul_le_mul_of_nonneg_right Φ.weightNormProd_le_frobeniusNormProd (norm_nonneg _))

/-- Global Euclidean Frobenius Lipschitz continuity of
`Φ.realizeEuclidScalar Real.tanh hin hout`. -/
theorem lipschitz_realizeEuclidScalar_tanh_frobenius (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x y : EuclideanSpace ℝ (Fin d)) :
    |Φ.realizeEuclidScalar Real.tanh hin hout x - Φ.realizeEuclidScalar Real.tanh hin hout y| ≤
      Φ.frobeniusNormProd * ‖x - y‖ :=
  (Φ.lipschitz_realizeEuclidScalar_tanh hin hout x y).trans
    (mul_le_mul_of_nonneg_right Φ.weightNormProd_le_frobeniusNormProd (norm_nonneg _))

end ANN

end SpatialFDeriv

/-! ### 3. Joint `(x, θ)` `ContDiff` Regularity of Parameterized Networks -/

section JointSmoothness

namespace ANNChain

private lemma contDiff_eval_ofParams {m n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (fun q : (Fin m → ℝ) × (Fin (n * (m + 1)) → ℝ) ↦
        (AffineLayer.ofParams q.2).eval q.1) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun q : (Fin m → ℝ) × (Fin (n * (m + 1)) → ℝ) ↦
    (∑ j : Fin m, q.2 (finProdFinEquiv (i, j.castSucc)) * q.1 j) +
      q.2 (finProdFinEquiv (i, Fin.last m))
  have hsum : ContDiff ℝ k fun q : (Fin m → ℝ) × (Fin (n * (m + 1)) → ℝ) ↦
      ∑ j : Fin m, q.2 (finProdFinEquiv (i, j.castSucc)) * q.1 j :=
    ContDiff.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ : Fin (n * (m + 1)) ↦ ℝ) _).comp contDiff_snd).mul
        ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp contDiff_fst)
  exact hsum.add ((contDiff_apply ℝ (fun _ : Fin (n * (m + 1)) ↦ ℝ) _).comp contDiff_snd)

/-- Joint state-parameter `ContDiff ℝ k` regularity on coordinate spaces: for any template chain
`c₀ : ANNChain m n` and `ContDiff ℝ k a`, the map `(x, θ) ↦ (c₀.ofParams θ).realize a x` is
`ContDiff ℝ k`. -/
theorem contDiff_realize_ofParams {m n : ℕ} (c₀ : ANNChain m n) {k : WithTop ℕ∞}
    {a : ℝ → ℝ} (ha : ContDiff ℝ k a) :
    ContDiff ℝ k
      (fun q : (Fin m → ℝ) × (Fin c₀.paramCount → ℝ) ↦ (c₀.ofParams q.2).realize a q.1) := by
  induction c₀ with
  | @single m n L₀ => exact contDiff_eval_ofParams
  | @cons m r n head₀ tail₀ ih =>
    have hsplitHead : ContDiff ℝ k
        (fun θ : Fin (r * (m + 1) + tail₀.paramCount) → ℝ ↦
          fun p : Fin (r * (m + 1)) ↦ θ (Fin.castAdd tail₀.paramCount p)) :=
      contDiff_pi.mpr fun p ↦ contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.castAdd tail₀.paramCount p)
    have hsplitTail : ContDiff ℝ k
        (fun θ : Fin (r * (m + 1) + tail₀.paramCount) → ℝ ↦
          fun q : Fin tail₀.paramCount ↦ θ (Fin.natAdd (r * (m + 1)) q)) :=
      contDiff_pi.mpr fun q ↦ contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.natAdd (r * (m + 1)) q)
    exact ih.comp
      (((contDiff_multidimAct ha).comp
        (contDiff_eval_ofParams.comp (contDiff_fst.prodMk (hsplitHead.comp contDiff_snd)))).prodMk
        (hsplitTail.comp contDiff_snd))

/-- Joint `(x, θ)` `ContDiff ℝ k` regularity on Euclidean spaces: for any template chain
`c₀ : ANNChain m n`, `k : WithTop ℕ∞`, and `ContDiff ℝ k a`, the joint map
`fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin c₀.paramCount) ↦
(c₀.ofParams p.2.ofLp).realizeEuclid a p.1` is `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclid_ofParams {m n : ℕ} (c₀ : ANNChain m n) {k : WithTop ℕ∞}
    {a : ℝ → ℝ} (ha : ContDiff ℝ k a) :
    ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        (c₀.ofParams p.2.ofLp).realizeEuclid a p.1) := by
  have hof : ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        (p.1.ofLp, p.2.ofLp)) :=
    ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst).prodMk
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd)
  exact (PiLp.contDiff_toLp (p := 2)).comp ((c₀.contDiff_realize_ofParams ha).comp hof)

/-- Joint `(x, θ)` `ContDiff ℝ k` regularity of scalar-output (`n = 1`) parameterized chains. -/
theorem contDiff_realizeEuclidScalar_ofParams {m : ℕ} (c₀ : ANNChain m 1) {k : WithTop ℕ∞}
    {a : ℝ → ℝ} (ha : ContDiff ℝ k a) :
    ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        (c₀.ofParams p.2.ofLp).realizeEuclid a p.1 0) :=
  (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).comp (c₀.contDiff_realizeEuclid_ofParams ha)

/-- Joint `(x, θ)` `ContDiff ℝ k` regularity of scalar-output (`n = 1`) `Real.tanh`-activated
parameterized chains. -/
theorem contDiff_realizeEuclidScalar_ofParams_tanh {m : ℕ} (c₀ : ANNChain m 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        (c₀.ofParams p.2.ofLp).realizeEuclid Real.tanh p.1 0) :=
  c₀.contDiff_realizeEuclidScalar_ofParams contDiff_tanh

end ANNChain

namespace ANN

/-- Joint `(x, θ)` `ContDiff ℝ k` regularity of scalar `Real.tanh`-activated bundled `ANN`s. -/
theorem contDiff_realizeEuclidScalar_ofParams_tanh (Φ₀ : ANN) {d : ℕ}
    (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin Φ₀.paramCount) ↦
        (ANN.mk Φ₀.inDim Φ₀.outDim (Φ₀.chain.ofParams p.2.ofLp)).realizeEuclidScalar
          Real.tanh hin hout p.1) := by
  have hin_map : ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin Φ₀.paramCount) ↦
        (euclidCast hin.symm p.1, p.2)) :=
    ((euclidCast hin.symm).toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).comp
    ((euclidCast hout).toContinuousLinearEquiv.contDiff.comp
      ((Φ₀.chain.contDiff_realizeEuclid_ofParams contDiff_tanh).comp hin_map))

end ANN

end JointSmoothness

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def witnessEmbedLayer : AffineLayer 2 3 :=
  ⟨fun i j ↦ if i.val = j.val then 1 else 0, 0⟩

private def witnessProjLayer : AffineLayer 3 1 := ⟨fun _ j ↦ if j = 0 then 1 else 0, 0⟩

private def witnessIdLayer2 : AffineLayer 2 2 := ⟨1, 0⟩

private def witnessScaleLayer1 (c : ℝ) : AffineLayer 1 1 := ⟨fun _ _ ↦ c, 0⟩

private lemma weightOpNorm_eq_one_of_le_one_and_unit {m n : ℕ} (L : AffineLayer m n)
    (hle : ∀ x : EuclideanSpace ℝ (Fin m), ‖L.weightCLM x‖ ≤ ‖x‖)
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1) (hLe : ‖L.weightCLM e‖ = 1) :
    L.weightOpNorm = 1 := by
  refine le_antisymm ((L.weightOpNorm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [one_mul]; exact hle x
  · calc (1 : ℝ) = ‖L.weightCLM e‖ := hLe.symm
      _ ≤ L.weightOpNorm * ‖e‖ := L.le_weightOpNorm e
      _ = L.weightOpNorm := by rw [he, mul_one]

private lemma norm_witnessEmbedLayer_weightCLM (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessEmbedLayer.weightCLM x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [witnessEmbedLayer, Matrix.mulVec, dotProduct]

private lemma witnessEmbedLayer_weightOpNorm : witnessEmbedLayer.weightOpNorm = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  exact weightOpNorm_eq_one_of_le_one_and_unit witnessEmbedLayer
    (fun x ↦ (norm_witnessEmbedLayer_weightCLM x).le) e₀ he₀
    ((norm_witnessEmbedLayer_weightCLM e₀).trans he₀)

private lemma witnessProjLayer_weightOpNorm : witnessProjLayer.weightOpNorm = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine weightOpNorm_eq_one_of_le_one_and_unit witnessProjLayer (fun y ↦ ?_) e₀
    (by simp [e₀]) ?_
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, AffineLayer.weightCLM_apply,
      witnessProjLayer, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0 : |y.ofLp 0| ≤ ‖y‖ :=
      (Real.norm_eq_abs (y.ofLp 0)).symm.trans_le (PiLp.norm_apply_le y (0 : Fin 3))
    simpa using h0
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [e₀, witnessProjLayer, Matrix.mulVec, dotProduct]

private lemma witnessIdLayer2_weightCLM (x : EuclideanSpace ℝ (Fin 2)) :
    witnessIdLayer2.weightCLM x = x := by
  ext i
  rw [AffineLayer.weightCLM_apply]
  change ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec x.ofLp) i = x i
  simp

private lemma witnessIdLayer2_weightOpNorm : witnessIdLayer2.weightOpNorm = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  exact weightOpNorm_eq_one_of_le_one_and_unit witnessIdLayer2
    (fun x ↦ by rw [witnessIdLayer2_weightCLM x]) e₀ (by simp [e₀])
    (by simp [e₀, witnessIdLayer2_weightCLM e₀])

private lemma witnessScaleLayer1_weightOpNorm {c : ℝ} (hc : 0 ≤ c) :
    (witnessScaleLayer1 c).weightOpNorm = c := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖(witnessScaleLayer1 c).weightCLM x‖ = c * ‖x‖ :=
    fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, AffineLayer.weightCLM_apply,
        witnessScaleLayer1, Matrix.mulVec, dotProduct, Fin.sum_univ_one, abs_mul,
        abs_of_nonneg hc]
      simp [abs_abs]
  refine le_antisymm (((witnessScaleLayer1 c).weightOpNorm_le_iff hc).mpr fun x ↦ (hnorm x).le) ?_
  calc c = c * ‖e₀‖ := by rw [he₀, mul_one]
    _ = ‖(witnessScaleLayer1 c).weightCLM e₀‖ := (hnorm e₀).symm
    _ ≤ (witnessScaleLayer1 c).weightOpNorm * ‖e₀‖ := (witnessScaleLayer1 c).le_weightOpNorm e₀
    _ = (witnessScaleLayer1 c).weightOpNorm := by rw [he₀, mul_one]

/-- Non-vacuity witness: there exists a positive-dimension depth-2 network (`ℝ² → ℝ³ → ℝ¹`) with
strictly positive `weightNormProd`. -/
theorem exists_ann_weightNormProd_pos :
    ∃ Φ : ANN, Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧
      0 < Φ.weightNormProd := by
  refine ⟨ANN.mk 2 1 (ANNChain.cons witnessEmbedLayer (ANNChain.single witnessProjLayer)),
    rfl, rfl, rfl, by simp, ?_⟩
  simp [witnessEmbedLayer_weightOpNorm, witnessProjLayer_weightOpNorm]

/-- Strict Frobenius gap witness: the `2 × 2` identity layer `W = I_2` satisfies
`weightOpNorm = 1 < √2 = frobeniusNorm`. -/
theorem exists_weightOpNorm_lt_frobeniusNorm :
    ∃ L : AffineLayer 2 2,
      L.weightOpNorm = 1 ∧ L.frobeniusNorm = Real.sqrt 2 ∧
      L.weightOpNorm < L.frobeniusNorm := by
  refine ⟨witnessIdLayer2, witnessIdLayer2_weightOpNorm, ?_, ?_⟩
  · rw [AffineLayer.frobeniusNorm_def]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, witnessIdLayer2.weight i j ^ 2) = 2 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [witnessIdLayer2, Matrix.one_apply]
    rw [hsum]
  · rw [witnessIdLayer2_weightOpNorm, AffineLayer.frobeniusNorm_def]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, witnessIdLayer2.weight i j ^ 2) = 2 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [witnessIdLayer2, Matrix.one_apply]
    rw [hsum]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Sharpness witness for a 2-layer `Real.tanh`-activated network (`1 → 1 → 1`) with
`W₁ = (2)`, `b₁ = (0)`, `W₂ = (3)`, `b₂ = (0)`: `Φ.weightNormProd = 6`,
1. at `x = 0` the Fréchet derivative operator norm attains `Φ.weightNormProd = 6`, and
2. no constant `C < 6 = Φ.weightNormProd` can be a global Lipschitz constant for
   `Φ.realizeEuclidScalar Real.tanh hin hout`. -/
theorem exists_ann_tanh_lipschitz_sharp :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.HasPosDims ∧ Φ.weightNormProd = 6 ∧
      ‖fderiv ℝ (Φ.realizeEuclidScalar Real.tanh hin hout) 0‖ = Φ.weightNormProd ∧
      ∀ C : ℝ,
        (∀ x y : EuclideanSpace ℝ (Fin 1),
          |Φ.realizeEuclidScalar Real.tanh hin hout x -
            Φ.realizeEuclidScalar Real.tanh hin hout y| ≤ C * ‖x - y‖) →
        Φ.weightNormProd ≤ C := by
  let Φ : ANN :=
    ANN.mk 1 1 (ANNChain.cons (witnessScaleLayer1 2) (ANNChain.single (witnessScaleLayer1 3)))
  have hprod : Φ.weightNormProd = 6 := by
    simp only [Φ, ANN.weightNormProd_mk, ANNChain.weightNormProd_cons,
      ANNChain.weightNormProd_single]
    rw [witnessScaleLayer1_weightOpNorm (by norm_num),
      witnessScaleLayer1_weightOpNorm (by norm_num)]
    norm_num
  have heval : ∀ x : EuclideanSpace ℝ (Fin 1),
      Φ.realizeEuclidScalar Real.tanh rfl rfl x = 3 * Real.tanh (2 * x 0) := fun x ↦ by
    simp [Φ, witnessScaleLayer1, Matrix.mulVec, dotProduct]
  have ht0_base : HasDerivAt (fun s : ℝ ↦ 3 * Real.tanh (2 * s)) 6 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have ht_out : HasDerivAt Real.tanh 1 (2 * 0) := by
      simpa using Real.hasDerivAt_tanh 0
    have ht := (ht_out.comp (0 : ℝ) hlin).const_mul 3
    simpa using ht.congr_deriv (by norm_num)
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (6 : ℝ) • PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfderiv0 : HasFDerivAt (Φ.realizeEuclidScalar Real.tanh rfl rfl) p0 0 := by
    rw [show Φ.realizeEuclidScalar Real.tanh rfl rfl =
      (fun s : ℝ ↦ 3 * Real.tanh (2 * s)) ∘ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) from
      funext heval]
    have ht0 : HasDerivAt (fun s : ℝ ↦ 3 * Real.tanh (2 * s)) 6
        (((0 : EuclideanSpace ℝ (Fin 1)).ofLp) 0) := by
      simpa using ht0_base
    simpa [p0] using HasDerivAt.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) ht0
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : EuclideanSpace ℝ (Fin 1)) (0 : Fin 1))
  have hnorm0 : ‖fderiv ℝ (Φ.realizeEuclidScalar Real.tanh rfl rfl) 0‖ = Φ.weightNormProd := by
    rw [hfderiv0.fderiv, hprod]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
        simp only [p0, smul_apply, PiLp.proj_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        have h6 : |(6 : ℝ)| = 6 := by norm_num
        rw [h6]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v (0 : Fin 1)) (by norm_num)) ?_
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    calc (6 : ℝ) = ‖p0 e₀‖ := by simp [p0, e₀]
      _ ≤ ‖p0‖ * ‖e₀‖ := p0.le_opNorm e₀
      _ = ‖p0‖ := by rw [he₀, mul_one]
  refine ⟨Φ, rfl, rfl, rfl, by simp [Φ], hprod, hnorm0, fun C hlip ↦ ?_⟩
  rw [hprod]
  have htanh_lip : ∀ t : ℝ, |3 * Real.tanh (2 * t)| ≤ C * |t| := fun t ↦ by
    have h := hlip (EuclideanSpace.single 0 t) 0
    rw [heval, heval, show ‖EuclideanSpace.single (0 : Fin 1) t - (0 : EuclideanSpace ℝ (Fin 1))‖ =
      |t| by simp [Real.norm_eq_abs]] at h
    simpa using h
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ ‖t⁻¹ • (3 * Real.tanh (2 * (0 + t)) - 3 * Real.tanh (2 * 0))‖)
      (nhdsWithin 0 {0}ᶜ) (nhds 6) := by
    have h6 : ‖(6 : ℝ)‖ = 6 := by norm_num
    simpa only [h6] using ht0_base.tendsto_slope_zero.norm
  refine le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≠ 0) ↦ ?_)
  rw [zero_add, mul_zero, Real.tanh_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr ht)).mpr ((htanh_lip t).trans_eq (mul_comm C |t|))

end Witnesses

end NeuralNetwork
