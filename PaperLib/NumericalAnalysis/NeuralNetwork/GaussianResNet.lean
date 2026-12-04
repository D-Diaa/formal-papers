/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Pre-Activation Residual Networks, Asymmetric ReLU, and Gaussian Weight Initialization

Develops the reusable mathematical infrastructure for pre-activation residual neural networks
(ResNets) with general scalar activations, asymmetric piecewise-linear ReLU activations,
continuous-time rescaled depth trajectories, single- and multi-input diffusion dispersion matrices
via continuous functional calculus square roots, and Gaussian random-matrix linear factorizations:

1. **Piecewise-linear asymmetric ReLU** (`Real.piecewiseLinearRelu`): definition, algebraic
   identities, sharp global Lipschitz constant `max |α| |β|`, linear growth bound, continuity, and
   one-sided derivatives off zero.
2. **Pre-activation ResNet recursion and dispersion coefficients** (`NeuralNetwork`): layer map
   `preActResNetLayer`, discrete recursion `preActResNetSeq`, continuous-time step interpolation
   `preActResNetCont`, measurability in weights and inputs, single-input dispersion columns
   `resNetDispersionCols` (global and local Lipschitz regularity, Frobenius norm-squared sum, and
   `ProbabilityTheory.matrixColVec` bridge), block projections `blockProj`, and multi-input Gram
   and dispersion matrices (`resNetMultiGramMatrix`, `resNetMultiDispersionCols`) satisfying
   `∑ j, vecMulVec (σ j) (σ j) = n⁻¹ • G`.
3. **Gaussian initialization and independent directional factorizations** (`ProbabilityTheory`):
   i.i.d. centered Gaussian matrices `IsIIDGaussianMatrix`, joint pre-activation ResNet
   initialization `IsPreActResNetInit` with canonical product construction
   `exists_isPreActResNetInit`, multivariate Gaussian law of `Matrix.toEuclideanLin (W ω) x` and
   single-layer outputs, and exact orthogonal decomposition `W z = ‖z‖ • Z` with `Z` multivariate
   Gaussian and independent of any independent random input `z`.

## Main declarations

* `Real.piecewiseLinearRelu`: asymmetric ReLU activation with algebraic specializations, Lipschitz
  constant `max |α| |β|`, linear growth envelope, continuity, and one-sided derivatives.
* `NeuralNetwork.preActResNetLayer`, `NeuralNetwork.preActResNetSeq`,
  `NeuralNetwork.preActResNetCont`: pre-activation ResNet discrete dynamics, continuous-time
  interpolation, and joint measurability in weights and states.
* `NeuralNetwork.resNetDispersionCols`, `NeuralNetwork.blockProj`,
  `NeuralNetwork.resNetMultiGramMatrix`, `NeuralNetwork.resNetMultiDispersionCols`: single- and
  multi-input limiting dispersion columns, Lipschitz regularity, positive semidefiniteness,
  and outer-product identity `∑ j, vecMulVec (σ j) (σ j) = n⁻¹ • G`.
* `ProbabilityTheory.IsIIDGaussianMatrix`, `ProbabilityTheory.IsPreActResNetInit`,
  `ProbabilityTheory.exists_isPreActResNetInit`,
  `ProbabilityTheory.hasLaw_toEuclideanLin_of_isIIDGaussianMatrix`,
  `ProbabilityTheory.exists_indep_gaussian_factor_comp_of_isIIDGaussianMatrix`,
  `ProbabilityTheory.exists_indep_gaussian_factor_of_isIIDGaussianMatrix`,
  `ProbabilityTheory.indepFun_init_layer_preActResNetSeq`: Gaussian matrix ensembles, canonical
  ResNet initialization, Gaussian image laws, and independent directional factorization.
-/

public section

open scoped InnerProductSpace Kronecker MatrixOrder NNReal Topology

/-! ### 1. Piecewise-Linear Asymmetric ReLU Activation -/

namespace Real

/-- Piecewise-linear asymmetric rectified linear activation `z ↦ α * relu z + β * relu (-z)`. -/
def piecewiseLinearRelu (α β z : ℝ) : ℝ :=
  α * Real.relu z + β * Real.relu (-z)

/-- Definitional unfolding of `Real.piecewiseLinearRelu`. -/
theorem piecewiseLinearRelu_def (α β : ℝ) :
    piecewiseLinearRelu α β = fun z ↦ α * Real.relu z + β * Real.relu (-z) := by
  rfl

/-- Evaluation of `Real.piecewiseLinearRelu`. -/
@[simp]
theorem piecewiseLinearRelu_apply (α β z : ℝ) :
    piecewiseLinearRelu α β z = α * Real.relu z + β * Real.relu (-z) := by
  rfl

/-- `Real.piecewiseLinearRelu` vanishes at the origin for all slopes `α, β`. -/
theorem piecewiseLinearRelu_zero (α β : ℝ) : piecewiseLinearRelu α β 0 = 0 := by
  simp

/-- At `(α, β) = (1, 0)`, `Real.piecewiseLinearRelu` reduces to `Real.relu`. -/
theorem piecewiseLinearRelu_one_zero : piecewiseLinearRelu 1 0 = Real.relu := by
  ext z
  simp

/-- At `(α, β) = (1, -1)`, `Real.piecewiseLinearRelu` reduces to the identity map. -/
theorem piecewiseLinearRelu_one_neg_one : piecewiseLinearRelu 1 (-1) = id := by
  ext z
  rw [piecewiseLinearRelu_apply, one_mul, neg_one_mul, ← sub_eq_add_neg, Real.relu_sub_relu_neg]
  rfl

/-- Evaluation of `Real.piecewiseLinearRelu` on nonnegative inputs. -/
theorem piecewiseLinearRelu_of_nonneg {α β z : ℝ} (hz : 0 ≤ z) :
    piecewiseLinearRelu α β z = α * z := by
  rw [piecewiseLinearRelu_apply, Real.relu_of_nonneg hz, Real.relu_of_nonpos (neg_nonpos.mpr hz),
    mul_zero, add_zero]

/-- Evaluation of `Real.piecewiseLinearRelu` on nonpositive inputs. -/
theorem piecewiseLinearRelu_of_nonpos {α β z : ℝ} (hz : z ≤ 0) :
    piecewiseLinearRelu α β z = -β * z := by
  rw [piecewiseLinearRelu_apply, Real.relu_of_nonpos hz, Real.relu_of_nonneg (neg_nonneg.mpr hz),
    mul_zero, zero_add]
  ring

/-- `Real.piecewiseLinearRelu α β` is globally Lipschitz with sharp constant `max |α| |β|`. -/
theorem lipschitzWith_piecewiseLinearRelu (α β : ℝ) :
    LipschitzWith (Real.toNNReal (max |α| |β|)) (piecewiseLinearRelu α β) := by
  have hmax : 0 ≤ max |α| |β| := le_max_of_le_left (abs_nonneg α)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hmax]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [piecewiseLinearRelu_of_nonneg hx, piecewiseLinearRelu_of_nonneg hy, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left |α| |β|) (abs_nonneg _)
  · rw [piecewiseLinearRelu_of_nonneg hx, piecewiseLinearRelu_of_nonpos hy,
      show α * x - -β * y = α * x + β * y by ring,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    calc
      |α * x + β * y| ≤ |α * x| + |β * y| := abs_add_le _ _
      _ = |α| * x + |β| * (-y) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonpos hy, mul_neg]
      _ ≤ max |α| |β| * x + max |α| |β| * (-y) := by
        gcongr
        · exact le_max_left _ _
        · exact neg_nonneg.mpr hy
        · exact le_max_right _ _
      _ = max |α| |β| * (x - y) := by ring
  · rw [piecewiseLinearRelu_of_nonpos hx, piecewiseLinearRelu_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), neg_sub]
    calc
      |-β * x - α * y| = |(-β) * x + (-α) * y| := by ring_nf
      _ ≤ |(-β) * x| + |(-α) * y| := abs_add_le _ _
      _ = |β| * (-x) + |α| * y := by
        rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonpos hx, abs_of_nonneg hy, mul_neg]
      _ ≤ max |α| |β| * (-x) + max |α| |β| * y := by
        gcongr
        · exact neg_nonneg.mpr hx
        · exact le_max_right _ _
        · exact le_max_left _ _
      _ = max |α| |β| * (y - x) := by ring
  · rw [piecewiseLinearRelu_of_nonpos hx, piecewiseLinearRelu_of_nonpos hy, ← mul_sub, abs_mul,
      abs_neg]
    exact mul_le_mul_of_nonneg_right (le_max_right |α| |β|) (abs_nonneg _)

/-- Global linear envelope `|piecewiseLinearRelu α β z| ≤ max |α| |β| * |z|`. -/
theorem abs_piecewiseLinearRelu_le (α β z : ℝ) :
    |piecewiseLinearRelu α β z| ≤ max |α| |β| * |z| := by
  have h := (lipschitzWith_piecewiseLinearRelu α β).dist_le_mul z 0
  rwa [piecewiseLinearRelu_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    Real.coe_toNNReal _ (le_max_of_le_left (abs_nonneg α))] at h

/-- `Real.piecewiseLinearRelu α β` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_piecewiseLinearRelu (α β : ℝ) : Continuous (piecewiseLinearRelu α β) :=
  (lipschitzWith_piecewiseLinearRelu α β).continuous

/-- On `(0, +∞)`, `Real.piecewiseLinearRelu α β` has derivative `α`. -/
theorem hasDerivAt_piecewiseLinearRelu_pos {α β z : ℝ} (hz : 0 < z) :
    HasDerivAt (piecewiseLinearRelu α β) α z := by
  have hev : piecewiseLinearRelu α β =ᶠ[𝓝 z] fun t ↦ α * t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hz) fun _ ht ↦ piecewiseLinearRelu_of_nonneg ht.le
  simpa using ((hasDerivAt_id z).const_mul α).congr_of_eventuallyEq hev

/-- On `(-∞, 0)`, `Real.piecewiseLinearRelu α β` has derivative `-β`. -/
theorem hasDerivAt_piecewiseLinearRelu_neg {α β z : ℝ} (hz : z < 0) :
    HasDerivAt (piecewiseLinearRelu α β) (-β) z := by
  have hev : piecewiseLinearRelu α β =ᶠ[𝓝 z] fun t ↦ -β * t :=
    Filter.eventually_of_mem (Iio_mem_nhds hz) fun _ ht ↦ piecewiseLinearRelu_of_nonpos ht.le
  simpa using ((hasDerivAt_id z).const_mul (-β)).congr_of_eventuallyEq hev

end Real

/-! ### 2. Pre-Activation ResNet Dynamics and Limiting Dispersion Coefficients -/

namespace NeuralNetwork

section ResNetDynamics

private lemma measurable_toEuclideanLin_prod {m k : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      Matrix.toEuclideanLin p.1 p.2) := by
  have hcoord : ∀ i : Fin m, Measurable
      (fun p : Matrix (Fin m) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
        Matrix.mulVec p.1 p.2.ofLp i) := by
    intro i
    simp_rw [Matrix.mulVec, dotProduct]
    refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
    · exact (Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst
    · exact (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
  exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (Measurable.of_eval hcoord)

private lemma measurable_toEuclideanLin_left {m k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (fun A : Matrix (Fin m) (Fin k) ℝ ↦ Matrix.toEuclideanLin A x) := by
  have hcoord : ∀ i : Fin m, Measurable
      (fun A : Matrix (Fin m) (Fin k) ℝ ↦ Matrix.mulVec A x.ofLp i) := by
    intro i
    simp_rw [Matrix.mulVec, dotProduct]
    refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (Matrix.measurable_apply (i := i) (j := j)).mul_const (x j)
  exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (Measurable.of_eval hcoord)

private lemma measurable_toEuclideanLin_comp {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {W : α → Matrix (Fin m) (Fin k) ℝ} {z : α → EuclideanSpace ℝ (Fin k)}
    (hW : Measurable W) (hz : Measurable z) :
    Measurable (fun a ↦ Matrix.toEuclideanLin (W a) (z a)) := by
  have hcoord : ∀ i : Fin m, Measurable (fun a ↦ Matrix.mulVec (W a) (z a).ofLp i) := by
    intro i
    simp_rw [Matrix.mulVec, dotProduct]
    refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
    · exact (Matrix.measurable_apply (i := i) (j := j)).comp hW
    · exact (EuclideanSpace.proj j).continuous.measurable.comp hz
  exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (Measurable.of_eval hcoord)

private lemma measurable_compMap {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (EuclideanSpace.compMap φ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [show (EuclideanSpace.compMap φ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ WithLp.toLp 2 fun i ↦ φ (y i) from
    funext fun y ↦ EuclideanSpace.compMap_def φ y]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ hφ.comp (EuclideanSpace.proj i).continuous.measurable)

/-- Single pre-activation residual layer `y ↦ y + c • W (φ ∘ y)`. -/
noncomputable def preActResNetLayer {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y + c • Matrix.toEuclideanLin W (EuclideanSpace.compMap φ y)

/-- Definitional unfolding of `NeuralNetwork.preActResNetLayer` as a map in `y`. -/
theorem preActResNetLayer_def {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    preActResNetLayer φ c W =
      fun y ↦ y + c • Matrix.toEuclideanLin W (EuclideanSpace.compMap φ y) := by
  rfl

/-- Pointwise evaluation of `NeuralNetwork.preActResNetLayer`. -/
@[simp]
theorem preActResNetLayer_apply {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    preActResNetLayer φ c W y = y + c • Matrix.toEuclideanLin W (EuclideanSpace.compMap φ y) := by
  rfl

/-- Joint measurability of `NeuralNetwork.preActResNetLayer` in `(W, y)`. -/
theorem measurable_preActResNetLayer_prod {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) (c : ℝ) :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      preActResNetLayer φ c p.1 p.2) := by
  simp_rw [preActResNetLayer_apply]
  have hlin : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      Matrix.toEuclideanLin p.1 (EuclideanSpace.compMap φ p.2)) :=
    measurable_toEuclideanLin_prod.comp
      (measurable_fst.prodMk ((measurable_compMap hφ).comp measurable_snd))
  exact measurable_snd.add (hlin.const_smul c)

/-- Measurability of `NeuralNetwork.preActResNetLayer φ c W` in the state `y`. -/
theorem measurable_preActResNetLayer {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) (c : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Measurable (preActResNetLayer φ c W) :=
  (measurable_preActResNetLayer_prod hφ c).comp (measurable_const.prodMk measurable_id)

/-- Discrete-time pre-activation ResNet trajectory `y₀, y₁, ...` driven by weights `W (l + 1)`. -/
noncomputable def preActResNetSeq {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => y₀
  | l + 1 => preActResNetLayer φ c (W (l + 1)) (preActResNetSeq φ c W y₀ l)

/-- Definitional recursion formula for `NeuralNetwork.preActResNetSeq`. -/
theorem preActResNetSeq_def {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    preActResNetSeq φ c W y₀ l =
      Nat.rec y₀ (fun k acc ↦ preActResNetLayer φ c (W (k + 1)) acc) l := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (preActResNetLayer φ c (W (l + 1))) ih

/-- Initial step of `NeuralNetwork.preActResNetSeq`. -/
@[simp]
theorem preActResNetSeq_zero {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    preActResNetSeq φ c W y₀ 0 = y₀ := by
  rfl

/-- Successor step of `NeuralNetwork.preActResNetSeq`. -/
@[simp]
theorem preActResNetSeq_succ {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    preActResNetSeq φ c W y₀ (l + 1) =
      preActResNetLayer φ c (W (l + 1)) (preActResNetSeq φ c W y₀ l) := by
  rfl

/-- Joint measurability of `NeuralNetwork.preActResNetSeq` in `(W, y₀)` at step `l`. -/
theorem measurable_preActResNetSeq {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) (c : ℝ) (l : ℕ) :
    Measurable (fun p : (ℕ → Matrix (Fin n) (Fin n) ℝ) × EuclideanSpace ℝ (Fin n) ↦
      preActResNetSeq φ c p.1 p.2 l) := by
  induction l with
  | zero => simpa using measurable_snd
  | succ l ih =>
    simp only [preActResNetSeq_succ]
    exact (measurable_preActResNetLayer_prod hφ c).comp
      (((measurable_pi_apply (l + 1)).comp measurable_fst).prodMk ih)

/-- Continuous-time piecewise-constant pre-activation ResNet process at depth `L` and time `t`. -/
noncomputable def preActResNetCont {d n : ℕ} (φ : ℝ → ℝ) (L : ℕ)
    (W_in : Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin n) :=
  preActResNetSeq φ (Real.sqrt L)⁻¹ W (Matrix.toEuclideanLin W_in x) ⌊(t : ℝ) * (L : ℝ)⌋₊

/-- Definitional unfolding of `NeuralNetwork.preActResNetCont`. -/
theorem preActResNetCont_def {d n : ℕ} (φ : ℝ → ℝ) (L : ℕ)
    (W_in : Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    preActResNetCont φ L W_in W x = fun t : ℝ≥0 ↦
      preActResNetSeq φ (Real.sqrt L)⁻¹ W (Matrix.toEuclideanLin W_in x) ⌊(t : ℝ) * (L : ℝ)⌋₊ := by
  rfl

/-- Evaluation of `NeuralNetwork.preActResNetCont` at time `t`. -/
@[simp]
theorem preActResNetCont_apply {d n : ℕ} (φ : ℝ → ℝ) (L : ℕ)
    (W_in : Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    preActResNetCont φ L W_in W x t =
      preActResNetSeq φ (Real.sqrt L)⁻¹ W (Matrix.toEuclideanLin W_in x) ⌊(t : ℝ) * (L : ℝ)⌋₊ := by
  rfl

/-- At `t = 0`, `NeuralNetwork.preActResNetCont` equals the embedded input `W_in x`. -/
theorem preActResNetCont_zero {d n : ℕ} (φ : ℝ → ℝ) (L : ℕ)
    (W_in : Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    preActResNetCont φ L W_in W x 0 = Matrix.toEuclideanLin W_in x := by
  simp

/-- Joint measurability of `NeuralNetwork.preActResNetCont` in `(W_in, W)` for fixed `x, t`. -/
theorem measurable_preActResNetCont {d n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (ℕ → Matrix (Fin n) (Fin n) ℝ) ↦
      preActResNetCont φ L p.1 p.2 x t) := by
  rw [show (fun p : Matrix (Fin n) (Fin d) ℝ × (ℕ → Matrix (Fin n) (Fin n) ℝ) ↦
      preActResNetCont φ L p.1 p.2 x t) =
      fun p ↦ preActResNetSeq φ (Real.sqrt L)⁻¹ p.2 (Matrix.toEuclideanLin p.1 x)
        ⌊(t : ℝ) * (L : ℝ)⌋₊ from
    funext fun p ↦ preActResNetCont_apply φ L p.1 p.2 x t]
  have hin : Measurable (fun A : Matrix (Fin n) (Fin d) ℝ ↦ Matrix.toEuclideanLin A x) :=
    measurable_toEuclideanLin_left x
  exact (measurable_preActResNetSeq hφ (Real.sqrt L)⁻¹ ⌊(t : ℝ) * (L : ℝ)⌋₊).comp
    (measurable_snd.prodMk (hin.comp measurable_fst))

end ResNetDynamics

section SingleInputDispersion

/-- The `j`-th diffusion dispersion column `n⁻¹/² ‖compMap φ y‖ e_j` of the single-input
pre-activation ResNet SDE limit. -/
noncomputable def resNetDispersionCols (n : ℕ) (φ : ℝ → ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((Real.sqrt n)⁻¹ * ‖EuclideanSpace.compMap φ y‖) • EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `NeuralNetwork.resNetDispersionCols` as a vector field. -/
theorem resNetDispersionCols_def (n : ℕ) (φ : ℝ → ℝ) (j : Fin n) :
    resNetDispersionCols n φ j = fun y ↦
      ((Real.sqrt n)⁻¹ * ‖EuclideanSpace.compMap φ y‖) • EuclideanSpace.single j (1 : ℝ) := by
  rfl

/-- Pointwise evaluation of `NeuralNetwork.resNetDispersionCols`. -/
@[simp]
theorem resNetDispersionCols_apply (n : ℕ) (φ : ℝ → ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    resNetDispersionCols n φ j y =
      ((Real.sqrt n)⁻¹ * ‖EuclideanSpace.compMap φ y‖) • EuclideanSpace.single j (1 : ℝ) := by
  rfl

/-- Squared Euclidean norm of a single column of `NeuralNetwork.resNetDispersionCols`. -/
theorem norm_sq_resNetDispersionCols (n : ℕ) (φ : ℝ → ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖resNetDispersionCols n φ j y‖ ^ 2 = (n : ℝ)⁻¹ * ‖EuclideanSpace.compMap φ y‖ ^ 2 := by
  rw [resNetDispersionCols_apply, norm_smul, (EuclideanSpace.orthonormal_single).norm_eq_one j,
    mul_one, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For `0 < n`, the sum of squared Euclidean norms of `NeuralNetwork.resNetDispersionCols`
equals `‖EuclideanSpace.compMap φ y‖ ^ 2`. -/
theorem sum_norm_sq_resNetDispersionCols {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ‖resNetDispersionCols n φ j y‖ ^ 2 = ‖EuclideanSpace.compMap φ y‖ ^ 2 := by
  simp_rw [norm_sq_resNetDispersionCols]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Global Lipschitz regularity of `NeuralNetwork.resNetDispersionCols` when `φ` is `K`-Lipschitz.
-/
theorem lipschitzWith_resNetDispersionCols {n : ℕ} {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) (j : Fin n) :
    LipschitzWith ((Real.sqrt n)⁻¹.toNNReal * K) (resNetDispersionCols n φ j) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, resNetDispersionCols_apply, resNetDispersionCols_apply,
    ← sub_smul, norm_smul, (EuclideanSpace.orthonormal_single).norm_eq_one j, mul_one, ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), NNReal.coe_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact (abs_norm_sub_norm_le _ _).trans ((EuclideanSpace.lipschitzWith_compMap hφ).norm_sub_le x y)

private lemma locallyLipschitz_compMap {n : ℕ} {φ : ℝ → ℝ} (hφ : LocallyLipschitz φ) :
    LocallyLipschitz
      (EuclideanSpace.compMap φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  intro x
  choose K t ht hlip using fun i : Fin n ↦ hφ (x i)
  refine ⟨Finset.univ.sup K, ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ⁻¹' t i, ?_, ?_⟩
  · exact Filter.iInter_mem.mpr fun i ↦
      (EuclideanSpace.proj i).continuous.continuousAt.preimage_mem_nhds (ht i)
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    simp only [Set.mem_iInter, Set.mem_preimage] at hy hz
    rw [dist_eq_norm, dist_eq_norm]
    set M : ℝ≥0 := Finset.univ.sup K
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg M.coe_nonneg (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, EuclideanSpace.compMap_apply]
    have hi : |φ (y i) - φ (z i)| ≤ (M : ℝ) * |y i - z i| := by
      have hKi := (hlip i).dist_le_mul (y i) (hy i) (z i) (hz i)
      rw [Real.dist_eq, Real.dist_eq] at hKi
      refine hKi.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
    rw [← mul_pow]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg M.coe_nonneg (abs_nonneg _))).mpr hi

/-- Local Lipschitz regularity of `NeuralNetwork.resNetDispersionCols` when `φ` is locally
Lipschitz. -/
theorem locallyLipschitz_resNetDispersionCols {n : ℕ} {φ : ℝ → ℝ}
    (hφ : LocallyLipschitz φ) (j : Fin n) :
    LocallyLipschitz (resNetDispersionCols n φ j) := by
  intro x
  obtain ⟨K, t, ht, hlip⟩ := locallyLipschitz_compMap (n := n) hφ x
  refine ⟨(Real.sqrt n)⁻¹.toNNReal * K, t, ht, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, resNetDispersionCols_apply, resNetDispersionCols_apply,
    ← sub_smul, norm_smul, (EuclideanSpace.orthonormal_single).norm_eq_one j, mul_one, ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), NNReal.coe_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact (abs_norm_sub_norm_le _ _).trans (by
    simpa only [dist_eq_norm] using hlip.dist_le_mul y hy z hz)

/-- Identification of `NeuralNetwork.resNetDispersionCols` with a scaled identity column via
`ProbabilityTheory.matrixColVec`. -/
theorem resNetDispersionCols_eq_matrixColVec (n : ℕ) (φ : ℝ → ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    resNetDispersionCols n φ j y =
      ProbabilityTheory.matrixColVec
        (((Real.sqrt n)⁻¹ * ‖EuclideanSpace.compMap φ y‖) • (1 : Matrix (Fin n) (Fin n) ℝ)) j := by
  ext i
  simp [resNetDispersionCols_apply, ProbabilityTheory.matrixColVec_apply, PiLp.single_apply,
    Matrix.one_apply, eq_comm]

end SingleInputDispersion

section MultiInputDispersion

/-- Projection onto the `i`-th width-`n` coordinate block of a `k`-input stacked state in
`EuclideanSpace ℝ (Fin k × Fin n)`. -/
def blockProj {k n : ℕ} (x : EuclideanSpace ℝ (Fin k × Fin n)) (i : Fin k) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun a ↦ x (i, a)

/-- Definitional unfolding of `NeuralNetwork.blockProj`. -/
theorem blockProj_def {k n : ℕ} (x : EuclideanSpace ℝ (Fin k × Fin n)) (i : Fin k) :
    blockProj x i = WithLp.toLp 2 fun a ↦ x (i, a) := by
  rfl

/-- Coordinate evaluation of `NeuralNetwork.blockProj`. -/
@[simp]
theorem blockProj_apply {k n : ℕ} (x : EuclideanSpace ℝ (Fin k × Fin n)) (i : Fin k) (a : Fin n) :
    blockProj x i a = x (i, a) := by
  rfl

/-- `NeuralNetwork.blockProj` is norm non-expansive. -/
theorem norm_blockProj_le {k n : ℕ} (x : EuclideanSpace ℝ (Fin k × Fin n)) (i : Fin k) :
    ‖blockProj x i‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.single_le_sum (f := fun j : Fin k ↦ ∑ a : Fin n, ‖x (j, a)‖ ^ 2)
    (fun j _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma continuous_blockProj {k n : ℕ} (i : Fin k) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k × Fin n) ↦ blockProj x i) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin k × Fin n) ↦ blockProj x i) =
      fun x ↦ WithLp.toLp 2 fun a ↦ x (i, a) from funext fun x ↦ blockProj_def x i]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun a ↦ (EuclideanSpace.proj (i, a)).continuous)

private lemma continuous_compMap {n : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (EuclideanSpace.compMap φ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [show (EuclideanSpace.compMap φ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ WithLp.toLp 2 fun i ↦ φ (y i) from
    funext fun y ↦ EuclideanSpace.compMap_def φ y]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ hφ.comp (EuclideanSpace.proj i).continuous)

/-- Multi-input activation Gram Kronecker matrix `(⟨φ(x_i), φ(x_j)⟩)_{i,j} ⊗ I_n`. -/
noncomputable def resNetMultiGramMatrix (k n : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  (Matrix.of fun i j : Fin k ↦
    ⟪EuclideanSpace.compMap φ (blockProj x i), EuclideanSpace.compMap φ (blockProj x j)⟫_ℝ) ⊗ₖ
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `NeuralNetwork.resNetMultiGramMatrix`. -/
theorem resNetMultiGramMatrix_def (k n : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) :
    resNetMultiGramMatrix k n φ x =
      (Matrix.of fun i j : Fin k ↦
        ⟪EuclideanSpace.compMap φ (blockProj x i), EuclideanSpace.compMap φ (blockProj x j)⟫_ℝ) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Entrywise evaluation of `NeuralNetwork.resNetMultiGramMatrix`. -/
@[simp]
theorem resNetMultiGramMatrix_apply (k n : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) (p q : Fin k × Fin n) :
    resNetMultiGramMatrix k n φ x p q =
      if p.2 = q.2 then
        ⟪EuclideanSpace.compMap φ (blockProj x p.1), EuclideanSpace.compMap φ (blockProj x q.1)⟫_ℝ
      else 0 := by
  simp [resNetMultiGramMatrix_def, Matrix.one_apply]

/-- `NeuralNetwork.resNetMultiGramMatrix` is positive semidefinite for every activation `φ` and
stacked input `x`. -/
theorem posSemidef_resNetMultiGramMatrix (k n : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) :
    (resNetMultiGramMatrix k n φ x).PosSemidef := by
  let B : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of fun a i ↦ EuclideanSpace.compMap φ (blockProj x i) a
  have hgram :
      (Matrix.of fun i j : Fin k ↦
        ⟪EuclideanSpace.compMap φ (blockProj x i), EuclideanSpace.compMap φ (blockProj x j)⟫_ℝ) =
        B.conjTranspose * B := by
    ext i j
    simp only [B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockProj_apply,
      EuclideanSpace.compMap_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [resNetMultiGramMatrix_def, hgram]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).kronecker Matrix.PosSemidef.one

/-- `NeuralNetwork.resNetMultiGramMatrix` depends continuously on the stacked state `x` whenever
`φ` is continuous. -/
theorem continuous_resNetMultiGramMatrix (k n : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (resNetMultiGramMatrix k n φ) := by
  refine continuous_matrix fun p q ↦ ?_
  simp_rw [resNetMultiGramMatrix_apply]
  split_ifs
  · exact Continuous.inner
      ((continuous_compMap hφ).comp (continuous_blockProj p.1))
      ((continuous_compMap hφ).comp (continuous_blockProj q.1))
  · exact continuous_const

/-- Diffusion dispersion columns for `k` joint pre-activation ResNet trajectories, defined via the
matrix square root `CFC.sqrt` of `NeuralNetwork.resNetMultiGramMatrix`. -/
noncomputable def resNetMultiDispersionCols (k n : ℕ) (φ : ℝ → ℝ) (j : Fin k × Fin n)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) : EuclideanSpace ℝ (Fin k × Fin n) :=
  WithLp.toLp 2 fun p : Fin k × Fin n ↦
    (Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) p j

/-- Definitional unfolding of `NeuralNetwork.resNetMultiDispersionCols`. -/
theorem resNetMultiDispersionCols_def (k n : ℕ) (φ : ℝ → ℝ) (j : Fin k × Fin n)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) :
    resNetMultiDispersionCols k n φ j x =
      WithLp.toLp 2 fun p : Fin k × Fin n ↦
        (Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) p j := by
  rfl

/-- Coordinate evaluation of `NeuralNetwork.resNetMultiDispersionCols`. -/
@[simp]
theorem resNetMultiDispersionCols_apply (k n : ℕ) (φ : ℝ → ℝ) (j : Fin k × Fin n)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) (p : Fin k × Fin n) :
    resNetMultiDispersionCols k n φ j x p =
      (Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) p j := by
  rfl

/-- The sum of outer products of the columns `NeuralNetwork.resNetMultiDispersionCols` recovers the
scaled Gram matrix `n⁻¹ • resNetMultiGramMatrix k n φ x`. -/
theorem sum_resNetMultiDispersionCols_mul_transpose (k n : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) :
    (∑ j : Fin k × Fin n,
      Matrix.vecMulVec (resNetMultiDispersionCols k n φ j x)
        (resNetMultiDispersionCols k n φ j x)) =
      (n : ℝ)⁻¹ • resNetMultiGramMatrix k n φ x := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, resNetMultiDispersionCols_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hterm (j : Fin k × Fin n) :
      ((Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) p j) *
          ((Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) q j) =
        (n : ℝ)⁻¹ * (CFC.sqrt (resNetMultiGramMatrix k n φ x) p j *
          Matrix.transpose (CFC.sqrt (resNetMultiGramMatrix k n φ x)) j q) := by
    rw [Matrix.transpose_apply]
    calc
      ((Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) p j) *
            ((Real.sqrt n)⁻¹ * CFC.sqrt (resNetMultiGramMatrix k n φ x) q j) =
          ((Real.sqrt n)⁻¹) ^ 2 * (CFC.sqrt (resNetMultiGramMatrix k n φ x) p j *
            CFC.sqrt (resNetMultiGramMatrix k n φ x) q j) := by ring
      _ = (n : ℝ)⁻¹ * (CFC.sqrt (resNetMultiGramMatrix k n φ x) p j *
            CFC.sqrt (resNetMultiGramMatrix k n φ x) q j) := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hterm, ← Finset.mul_sum, ← Matrix.mul_apply,
    (posSemidef_resNetMultiGramMatrix k n φ x).sqrt_mul_transpose_sqrt]

/-- Reindexing bridge expressing `NeuralNetwork.resNetMultiDispersionCols` via
`ProbabilityTheory.matrixColVec`. -/
theorem resNetMultiDispersionCols_eq_matrixColVec (k n : ℕ) (φ : ℝ → ℝ) (j : Fin k × Fin n)
    (x : EuclideanSpace ℝ (Fin k × Fin n)) :
    resNetMultiDispersionCols k n φ j x =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm
        (ProbabilityTheory.matrixColVec
          ((Real.sqrt n)⁻¹ •
            (CFC.sqrt (resNetMultiGramMatrix k n φ x)).reindex finProdFinEquiv finProdFinEquiv)
          (finProdFinEquiv j)) := by
  ext p
  simp [resNetMultiDispersionCols_apply, ProbabilityTheory.matrixColVec_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]

end MultiInputDispersion

end NeuralNetwork

/-! ### 3. Gaussian Matrix Ensembles and Independent Directional Factorizations -/

namespace ProbabilityTheory

open MeasureTheory

/-- A random `m × k` real matrix `W` has i.i.d. centered Gaussian entries of variance `v` under
`P`. -/
def IsIIDGaussianMatrix {Ω : Type*} {m k : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin m) (Fin k) ℝ) (v : ℝ≥0) : Prop :=
  (∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 v) P) ∧
    iIndepFun (fun (p : Fin m × Fin k) ω ↦ W ω p.1 p.2) P

/-- Definitional unfolding of `ProbabilityTheory.IsIIDGaussianMatrix`. -/
theorem isIIDGaussianMatrix_def {Ω : Type*} {m k : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin m) (Fin k) ℝ) (v : ℝ≥0) :
    IsIIDGaussianMatrix P W v =
      ((∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 v) P) ∧
        iIndepFun (fun (p : Fin m × Fin k) ω ↦ W ω p.1 p.2) P) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsIIDGaussianMatrix`. -/
@[simp]
theorem isIIDGaussianMatrix_iff {Ω : Type*} {m k : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin m) (Fin k) ℝ) (v : ℝ≥0) :
    IsIIDGaussianMatrix P W v ↔
      (∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 v) P) ∧
        iIndepFun (fun (p : Fin m × Fin k) ω ↦ W ω p.1 p.2) P := by
  rfl

/-- Joint i.i.d. Gaussian initialization of a depth-`L`, width-`n`, input-dimension-`d`
pre-activation ResNet: `W_in` has entry variance `d⁻¹`, each `W l` (`1 ≤ l ≤ L`) has entry
variance `n⁻¹`, and all entries across `W_in` and `W 1, ..., W L` are jointly independent. -/
def IsPreActResNetInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L n d : ℕ)
    (W_in : Ω → Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i j, HasLaw (fun ω ↦ W_in ω i j) (gaussianReal 0 (d : ℝ≥0)⁻¹) P) ∧
    (∀ l, 1 ≤ l → l ≤ L → ∀ i j,
      HasLaw (fun ω ↦ W l ω i j) (gaussianReal 0 (n : ℝ≥0)⁻¹) P) ∧
    iIndepFun
      (fun (idx : (Fin n × Fin d) ⊕ (Fin L × Fin n × Fin n)) ω ↦
        Sum.elim (fun p ↦ W_in ω p.1 p.2) (fun q ↦ W (q.1.1 + 1) ω q.2.1 q.2.2) idx)
      P

/-- Definitional unfolding of `ProbabilityTheory.IsPreActResNetInit`. -/
theorem isPreActResNetInit_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L n d : ℕ)
    (W_in : Ω → Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) :
    IsPreActResNetInit P L n d W_in W =
      (IsProbabilityMeasure P ∧
        (∀ i j, HasLaw (fun ω ↦ W_in ω i j) (gaussianReal 0 (d : ℝ≥0)⁻¹) P) ∧
        (∀ l, 1 ≤ l → l ≤ L → ∀ i j,
          HasLaw (fun ω ↦ W l ω i j) (gaussianReal 0 (n : ℝ≥0)⁻¹) P) ∧
        iIndepFun
          (fun (idx : (Fin n × Fin d) ⊕ (Fin L × Fin n × Fin n)) ω ↦
            Sum.elim (fun p ↦ W_in ω p.1 p.2) (fun q ↦ W (q.1.1 + 1) ω q.2.1 q.2.2) idx)
          P) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsPreActResNetInit`. -/
@[simp]
theorem isPreActResNetInit_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L n d : ℕ)
    (W_in : Ω → Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) :
    IsPreActResNetInit P L n d W_in W ↔
      IsProbabilityMeasure P ∧
        (∀ i j, HasLaw (fun ω ↦ W_in ω i j) (gaussianReal 0 (d : ℝ≥0)⁻¹) P) ∧
        (∀ l, 1 ≤ l → l ≤ L → ∀ i j,
          HasLaw (fun ω ↦ W l ω i j) (gaussianReal 0 (n : ℝ≥0)⁻¹) P) ∧
        iIndepFun
          (fun (idx : (Fin n × Fin d) ⊕ (Fin L × Fin n × Fin n)) ω ↦
            Sum.elim (fun p ↦ W_in ω p.1 p.2) (fun q ↦ W (q.1.1 + 1) ω q.2.1 q.2.2) idx)
          P := by
  rfl

/-- Under `ProbabilityTheory.IsPreActResNetInit`, the input matrix `W_in` is i.i.d. centered
Gaussian with entry variance `d⁻¹`. -/
theorem isIIDGaussianMatrix_init_in {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n d : ℕ} {W_in : Ω → Matrix (Fin n) (Fin d) ℝ} {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsPreActResNetInit P L n d W_in W) :
    IsIIDGaussianMatrix P W_in (d : ℝ≥0)⁻¹ := by
  rw [isPreActResNetInit_iff] at h
  refine ⟨h.2.1, ?_⟩
  exact h.2.2.2.precomp Sum.inl_injective

/-- Under `ProbabilityTheory.IsPreActResNetInit`, each hidden layer weight matrix `W l`
(`1 ≤ l ≤ L`) is i.i.d. centered Gaussian with entry variance `n⁻¹`. -/
theorem isIIDGaussianMatrix_init_layer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n d : ℕ} {W_in : Ω → Matrix (Fin n) (Fin d) ℝ} {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsPreActResNetInit P L n d W_in W) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ L) :
    IsIIDGaussianMatrix P (W l) (n : ℝ≥0)⁻¹ := by
  rw [isPreActResNetInit_iff] at h
  refine ⟨h.2.2.1 l hl1 hlL, ?_⟩
  let l₀ : Fin L := ⟨l - 1, by omega⟩
  have hl₀ : l₀.1 + 1 = l := by simp [l₀]; omega
  have hinj : Function.Injective
      (fun p : Fin n × Fin n ↦ Sum.inr (l₀, p) :
        Fin n × Fin n → (Fin n × Fin d) ⊕ (Fin L × Fin n × Fin n)) := by
    intro p₁ p₂ hp
    simpa using hp
  have hind := h.2.2.2.precomp hinj
  simpa [hl₀] using hind

/-- Canonical product-measure existence of a pre-activation ResNet initialization
`ProbabilityTheory.IsPreActResNetInit` for arbitrary depth `L`, width `n`, and input dimension
`d`. -/
theorem exists_isPreActResNetInit (L n d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W_in : Ω → Matrix (Fin n) (Fin d) ℝ) (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ),
      IsPreActResNetInit P L n d W_in W := by
  let I := (Fin n × Fin d) ⊕ (Fin L × Fin n × Fin n)
  let μ : I → Measure ℝ :=
    Sum.elim (fun _ ↦ gaussianReal 0 (d : ℝ≥0)⁻¹) (fun _ ↦ gaussianReal 0 (n : ℝ≥0)⁻¹)
  have hμ : ∀ idx : I, IsProbabilityMeasure (μ idx) := by
    rintro (⟨i, j⟩ | ⟨l, i, j⟩) <;> dsimp [μ] <;> infer_instance
  let P : Measure (I → ℝ) := Measure.pi μ
  let W_in : (I → ℝ) → Matrix (Fin n) (Fin d) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (Sum.inl (i, j))
  let W : ℕ → (I → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun l ω ↦
    if hl : 1 ≤ l ∧ l ≤ L then
      Matrix.of fun i j ↦ ω (Sum.inr (⟨l - 1, by omega⟩, i, j))
    else 0
  refine ⟨I → ℝ, inferInstance, P, W_in, W, ?_⟩
  rw [isPreActResNetInit_iff]
  refine ⟨inferInstance, fun i j ↦ ?_, fun l hl1 hlL i j ↦ ?_, ?_⟩
  · exact (measurePreserving_eval μ (Sum.inl (i, j))).hasLaw
  · have heq : (fun ω : I → ℝ ↦ W l ω i j) = fun ω ↦ ω (Sum.inr (⟨l - 1, by omega⟩, i, j)) := by
      ext ω
      simp [W, hl1, hlL]
    rw [heq]
    exact (measurePreserving_eval μ (Sum.inr (⟨l - 1, by omega⟩, i, j))).hasLaw
  · have hfn : (fun (idx : I) (ω : I → ℝ) ↦
        Sum.elim (fun p ↦ W_in ω p.1 p.2) (fun q ↦ W (q.1.1 + 1) ω q.2.1 q.2.2) idx) =
        fun idx ω ↦ ω idx := by
      ext idx ω
      rcases idx with ⟨i, j⟩ | ⟨l, i, j⟩
      · rfl
      · simp [W]
    rw [hfn]
    exact iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id

/-- An `m × k` standard i.i.d. Gaussian matrix (`v = 1`), flattened to `EuclideanSpace ℝ
(Fin m × Fin k)`, has the standard multivariate Gaussian distribution. -/
theorem hasLaw_vec_of_isIIDGaussianMatrix_one {Ω : Type*} {m k : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) {W : Ω → Matrix (Fin m) (Fin k) ℝ} (hW : IsIIDGaussianMatrix P W 1) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun p : Fin m × Fin k ↦ W ω p.1 p.2)
      (multivariateGaussian 0 (1 : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ)) P := by
  rw [isIIDGaussianMatrix_iff] at hW
  have hae : ∀ p : Fin m × Fin k, AEMeasurable (fun ω ↦ W ω p.1 p.2) P :=
    fun p ↦ (hW.1 p.1 p.2).aemeasurable
  have hae_pi : AEMeasurable (fun (ω : Ω) (p : Fin m × Fin k) ↦ W ω p.1 p.2) P :=
    AEMeasurable.of_eval hae
  have htoLp :
      Measurable (WithLp.toLp 2 : (Fin m × Fin k → ℝ) → EuclideanSpace ℝ (Fin m × Fin k)) := by
    rw [← MeasurableEquiv.coe_toLp 2 (Fin m × Fin k → ℝ)]
    exact (MeasurableEquiv.toLp 2 (Fin m × Fin k → ℝ)).measurable
  refine ⟨htoLp.comp_aemeasurable hae_pi, ?_⟩
  rw [show (fun ω ↦ WithLp.toLp 2 fun p : Fin m × Fin k ↦ W ω p.1 p.2) =
      (WithLp.toLp 2) ∘ fun (ω : Ω) (p : Fin m × Fin k) ↦ W ω p.1 p.2 from rfl,
    ← AEMeasurable.map_map_of_aemeasurable htoLp.aemeasurable hae_pi,
    hW.2.map_fun_eq_pi_map hae]
  have hmap : (fun p : Fin m × Fin k ↦ P.map (fun ω ↦ W ω p.1 p.2)) =
      fun _ ↦ gaussianReal 0 1 := by
    ext1 p
    exact (hW.1 p.1 p.2).map_eq
  rw [hmap, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp

/-- The image of a deterministic vector `x : EuclideanSpace ℝ (Fin k)` under an i.i.d. centered
Gaussian matrix `W` with entry variance `v` is multivariate Gaussian
`N(0, (v * ‖x‖ ^ 2) • I_m)`. -/
theorem hasLaw_toEuclideanLin_of_isIIDGaussianMatrix {Ω : Type*} {m k : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → Matrix (Fin m) (Fin k) ℝ} {v : ℝ≥0}
    (hW : IsIIDGaussianMatrix P W v) (x : EuclideanSpace ℝ (Fin k)) :
    HasLaw (fun ω ↦ Matrix.toEuclideanLin (W ω) x)
      (multivariateGaussian 0 (((v : ℝ) * ‖x‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) P := by
  rw [isIIDGaussianMatrix_iff] at hW
  have hae_entry : ∀ p : Fin m × Fin k, AEMeasurable (fun ω ↦ W ω p.1 p.2) P :=
    fun p ↦ (hW.1 p.1 p.2).aemeasurable
  have hae_Y : AEMeasurable (fun ω ↦ Matrix.toEuclideanLin (W ω) x) P := by
    have hmulVec : (fun ω ↦ (W ω).mulVec x.ofLp) =
        fun (ω : Ω) (i : Fin m) ↦ ∑ j : Fin k, W ω i j * x j := rfl
    have hpi : AEMeasurable (fun ω ↦ (W ω).mulVec x.ofLp) P := by
      rw [hmulVec]
      exact AEMeasurable.of_eval fun i ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (hae_entry (i, j)).mul_const (x j)
    exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp_aemeasurable hpi
  refine ⟨hae_Y, ?_⟩
  have hS : (((v : ℝ) * ‖x‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg v.coe_nonneg (sq_nonneg _))
  have hprob : IsProbabilityMeasure (P.map fun ω ↦ Matrix.toEuclideanLin (W ω) x) :=
    (Measure.isProbabilityMeasure_map_iff hae_Y).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_multivariateGaussian hS t, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hquad : dotProduct t.ofLp
      (Matrix.mulVec (((v : ℝ) * ‖x‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) t.ofLp) =
      (v : ℝ) * ‖x‖ ^ 2 * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    simp_rw [← sq, ← EuclideanSpace.real_norm_sq_eq]
  rw [hquad, charFun_apply, integral_map hae_Y
    (Measurable.aestronglyMeasurable (by fun_prop))]
  let Z : Ω → (Fin m × Fin k) → ℝ := fun ω p ↦ W ω p.1 p.2
  have hae_Z : AEMeasurable Z P := AEMeasurable.of_eval hae_entry
  let g : ((Fin m × Fin k) → ℝ) → ℂ := fun z ↦
    ∏ p : Fin m × Fin k, Complex.exp (((t p.1 * x p.2 * z p : ℝ) : ℂ) * Complex.I)
  have hg_meas : Continuous g := continuous_finsetProd Finset.univ fun p _ ↦
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_apply p).const_mul _)).mul continuous_const)
  have hinner_eq (ω : Ω) :
      Complex.exp (((⟪Matrix.toEuclideanLin (W ω) x, t⟫_ℝ : ℝ) : ℂ) * Complex.I) = g (Z ω) := by
    have hdot : ⟪Matrix.toEuclideanLin (W ω) x, t⟫_ℝ =
        ∑ p : Fin m × Fin k, t p.1 * x p.2 * Z ω p := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Z]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hinner_eq]
  rw [← integral_map hae_Z hg_meas.aestronglyMeasurable, hW.2.map_fun_eq_pi_map hae_entry]
  have hpi_eq : (fun p : Fin m × Fin k ↦ P.map (fun ω ↦ W ω p.1 p.2)) =
      fun _ ↦ gaussianReal 0 v := by
    ext1 p
    exact (hW.1 p.1 p.2).map_eq
  rw [hpi_eq]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod
    (fun (p : Fin m × Fin k) (r : ℝ) ↦
      Complex.exp (((t p.1 * x p.2 * r : ℝ) : ℂ) * Complex.I))
    (μ := fun _ : Fin m × Fin k ↦ gaussianReal 0 v)
  dsimp only [g]
  rw [hprod]
  have hchar (p : Fin m × Fin k) :
      (∫ r : ℝ, Complex.exp (((t p.1 * x p.2 * r : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 v) =
        Complex.exp (-((v : ℝ) : ℂ) * ((t p.1 * x p.2 : ℝ) : ℂ) ^ 2 / 2) := by
    have hint : (fun r : ℝ ↦ Complex.exp (((t p.1 * x p.2 * r : ℝ) : ℂ) * Complex.I)) =
        fun r : ℝ ↦ Complex.exp (((t p.1 * x p.2 : ℝ) : ℂ) * (r : ℂ) * Complex.I) := by
      ext1 r
      rw [Complex.ofReal_mul]
    rw [hint, ← MeasureTheory.charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    ring
  simp_rw [hchar, ← Complex.exp_sum]
  congr 1
  have hsum_sq : ∑ p : Fin m × Fin k, (t p.1 * x p.2) ^ 2 = ‖x‖ ^ 2 * ‖t‖ ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [mul_assoc (v : ℝ) (‖x‖ ^ 2) (‖t‖ ^ 2), ← hsum_sq]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- For any deterministic state `y : EuclideanSpace ℝ (Fin n)`, a single pre-activation ResNet
layer driven by an i.i.d. centered Gaussian matrix `W` with entry variance `v` has multivariate
Gaussian law `N(y, (c ^ 2 * v * ‖compMap φ y‖ ^ 2) • I_n)`. -/
theorem hasLaw_preActResNetLayer_of_isIIDGaussianMatrix {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : ℝ → ℝ) (c : ℝ)
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {v : ℝ≥0} (hW : IsIIDGaussianMatrix P W v)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ NeuralNetwork.preActResNetLayer φ c (W ω) y)
      (multivariateGaussian y
        ((c ^ 2 * (v : ℝ) * ‖EuclideanSpace.compMap φ y‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      P := by
  have hlin := hasLaw_toEuclideanLin_of_isIIDGaussianMatrix P hW (EuclideanSpace.compMap φ y)
  have hS : (((v : ℝ) * ‖EuclideanSpace.compMap φ y‖ ^ 2) •
      (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg v.coe_nonneg (sq_nonneg _))
  have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) hS y c
  simp only [smul_zero, add_zero, smul_smul] at haff
  have hmap_eq : (fun ω ↦ NeuralNetwork.preActResNetLayer φ c (W ω) y) =
      (fun z ↦ y + c • z) ∘
        (fun ω ↦ Matrix.toEuclideanLin (W ω) (EuclideanSpace.compMap φ y)) := by
    ext1 ω
    simp [NeuralNetwork.preActResNetLayer_apply]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ y + c • z) := by fun_prop
  refine ⟨hcont.measurable.comp_aemeasurable hlin.aemeasurable, ?_⟩
  rw [hmap_eq, ← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable
    hlin.aemeasurable, hlin.map_eq, haff]
  congr 2
  ring

private noncomputable def unitDirFin {k : ℕ} [NeZero k] (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  if y = 0 then EuclideanSpace.single (0 : Fin k) (1 : ℝ) else ‖y‖⁻¹ • y

private lemma norm_unitDirFin {k : ℕ} [NeZero k] (y : EuclideanSpace ℝ (Fin k)) :
    ‖unitDirFin y‖ = 1 := by
  dsimp only [unitDirFin]
  split_ifs with hy
  · exact (EuclideanSpace.orthonormal_single).norm_eq_one 0
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private lemma measurable_unitDirFin {k : ℕ} [NeZero k] :
    Measurable (unitDirFin (k := k)) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_norm.measurable.inv.smul measurable_id)

private lemma joint_map_indep_gaussian_factor {Ω α : Type*} {m k : ℕ} [NeZero k]
    [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : Ω → Matrix (Fin m) (Fin k) ℝ} {v : ℝ≥0} {z : Ω → α}
    (g : α → EuclideanSpace ℝ (Fin k))
    (hW : IsIIDGaussianMatrix P W v) (hW_meas : Measurable W) (hz_meas : Measurable z)
    (hg_meas : Measurable g) (hWz : IndepFun W z P) :
    P.map (fun ω ↦ (Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω))), z ω)) =
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))).prod (P.map z) := by
  let μ : Measure (EuclideanSpace ℝ (Fin m)) :=
    multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
  have hlin_meas : Measurable (fun p : Matrix (Fin m) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      Matrix.toEuclideanLin p.1 p.2) :=
    NeuralNetwork.measurable_toEuclideanLin_prod
  let F : Matrix (Fin m) (Fin k) ℝ × α → EuclideanSpace ℝ (Fin m) × α :=
    fun p ↦ (Matrix.toEuclideanLin p.1 (unitDirFin (g p.2)), p.2)
  have hF_meas : Measurable F :=
    (hlin_meas.comp
      (measurable_fst.prodMk ((measurable_unitDirFin.comp hg_meas).comp measurable_snd))).prodMk
      measurable_snd
  have hprod_map : P.map (fun ω ↦ (W ω, z ω)) = (P.map W).prod (P.map z) :=
    hWz.map_prod_eq_prod_map_map hW_meas.aemeasurable hz_meas.aemeasurable
  have hprobW : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hprobz : IsProbabilityMeasure (P.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz_meas.aemeasurable).mpr inferInstance
  have hcomp : (fun ω ↦ (Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω))), z ω)) =
      F ∘ (fun ω ↦ (W ω, z ω)) := rfl
  rw [hcomp, ← Measure.map_map hF_meas (hW_meas.prodMk hz_meas), hprod_map]
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hF_meas (hA.prod hB), Measure.prod_apply_symm (hF_meas (hA.prod hB))]
  have hint_eq : (fun y : α ↦ (P.map W) ((fun M ↦ (M, y)) ⁻¹' (F ⁻¹' (A ×ˢ B)))) =
      B.indicator (fun _ ↦ μ A) := by
    ext1 y
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      have hpre : (fun M : Matrix (Fin m) (Fin k) ℝ ↦ (M, y)) ⁻¹' (F ⁻¹' (A ×ˢ B)) =
          (fun M ↦ Matrix.toEuclideanLin M (unitDirFin (g y))) ⁻¹' A := by
        ext M
        simp [F, hy]
      have hlaw_y := hasLaw_toEuclideanLin_of_isIIDGaussianMatrix P hW (unitDirFin (g y))
      rw [norm_unitDirFin (g y), one_pow, mul_one] at hlaw_y
      have hm_y : Measurable (fun M : Matrix (Fin m) (Fin k) ℝ ↦
          Matrix.toEuclideanLin M (unitDirFin (g y))) :=
        NeuralNetwork.measurable_toEuclideanLin_left (unitDirFin (g y))
      rw [hpre, Measure.map_apply hW_meas (hA.preimage hm_y), ← Set.preimage_comp,
        ← Measure.map_apply (hm_y.comp hW_meas) hA]
      exact congrArg (· A) hlaw_y.map_eq
    · simp only [Set.indicator_of_notMem hy]
      have hpre : (fun M : Matrix (Fin m) (Fin k) ℝ ↦ (M, y)) ⁻¹' (F ⁻¹' (A ×ˢ B)) = ∅ := by
        ext M
        simp [F, hy]
      rw [hpre, measure_empty]
  rw [hint_eq, lintegral_indicator hB, setLIntegral_const, mul_comm]

/-- Given an i.i.d. centered Gaussian `m × k` matrix `W` (`k > 0`) independent of a random
variable `z : Ω → α` and a measurable map `g : α → EuclideanSpace ℝ (Fin k)`, the linear image
`W (g z)` factors as `‖g z‖ • Z`, where `Z` is measurable, multivariate Gaussian
`N(0, v • I_m)`, and independent of `z`. -/
theorem exists_indep_gaussian_factor_comp_of_isIIDGaussianMatrix
    {Ω α : Type*} {m k : ℕ} [NeZero k] [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → Matrix (Fin m) (Fin k) ℝ} {v : ℝ≥0}
    {z : Ω → α} (g : α → EuclideanSpace ℝ (Fin k)) (hW : IsIIDGaussianMatrix P W v)
    (hW_meas : Measurable W) (hz_meas : Measurable z) (hg_meas : Measurable g)
    (hWz : IndepFun W z P) :
    ∃ Z : Ω → EuclideanSpace ℝ (Fin m),
      Measurable Z ∧
        HasLaw Z (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))) P ∧
        IndepFun Z z P ∧
        ∀ ω, Matrix.toEuclideanLin (W ω) (g (z ω)) = ‖g (z ω)‖ • Z ω := by
  have hZ_meas :
      Measurable (fun ω ↦ Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω)))) :=
    NeuralNetwork.measurable_toEuclideanLin_comp hW_meas
      (measurable_unitDirFin.comp (hg_meas.comp hz_meas))
  have hjoint := joint_map_indep_gaussian_factor P g hW hW_meas hz_meas hg_meas hWz
  have hprobz : IsProbabilityMeasure (P.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz_meas.aemeasurable).mpr inferInstance
  have hZ_law :
      P.map (fun ω ↦ Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω)))) =
        multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    have hfst : (fun ω ↦ Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω)))) =
        Prod.fst ∘ (fun ω ↦ (Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω))), z ω)) := rfl
    rw [hfst, ← Measure.map_map measurable_fst (hZ_meas.prodMk hz_meas), hjoint,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hZz_indep :
      IndepFun (fun ω ↦ Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω)))) z P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hZ_meas.aemeasurable
      hz_meas.aemeasurable).mpr ?_
    rw [hjoint, hZ_law]
  refine ⟨fun ω ↦ Matrix.toEuclideanLin (W ω) (unitDirFin (g (z ω))),
    hZ_meas, ⟨hZ_meas.aemeasurable, hZ_law⟩, hZz_indep, fun ω ↦ ?_⟩
  dsimp only [unitDirFin]
  split_ifs with h0
  · rw [h0, norm_zero, zero_smul, map_zero]
  · rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]

/-- Given an i.i.d. centered Gaussian `m × k` matrix `W` (`k > 0`) independent of a random vector
`z : Ω → EuclideanSpace ℝ (Fin k)`, the linear image `W z` factors as `‖z‖ • Z`, where `Z` is
measurable, multivariate Gaussian `N(0, v • I_m)`, and independent of `z`. -/
theorem exists_indep_gaussian_factor_of_isIIDGaussianMatrix
    {Ω : Type*} {m k : ℕ} [NeZero k] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : Ω → Matrix (Fin m) (Fin k) ℝ} {v : ℝ≥0}
    {z : Ω → EuclideanSpace ℝ (Fin k)} (hW : IsIIDGaussianMatrix P W v)
    (hW_meas : Measurable W) (hz_meas : Measurable z) (hWz : IndepFun W z P) :
    ∃ Z : Ω → EuclideanSpace ℝ (Fin m),
      Measurable Z ∧
        HasLaw Z (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))) P ∧
        IndepFun Z z P ∧
        ∀ ω, Matrix.toEuclideanLin (W ω) (z ω) = ‖z ω‖ • Z ω :=
  exists_indep_gaussian_factor_comp_of_isIIDGaussianMatrix P id hW hW_meas hz_meas measurable_id hWz

private noncomputable def initPrefixSeq {d n : ℕ} (φ : ℝ → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    ℕ → (Fin n × Fin d → ℝ) × (Fin l × Fin n × Fin n → ℝ) → EuclideanSpace ℝ (Fin n)
  | 0, p => Matrix.toEuclideanLin (Matrix.of fun i j ↦ p.1 (i, j)) x
  | k + 1, p =>
    if hk : k < l then
      NeuralNetwork.preActResNetLayer φ c
        (Matrix.of fun i j ↦ p.2 (⟨k, hk⟩, i, j))
        (initPrefixSeq φ c x l k p)
    else 0

private lemma measurable_initPrefixSeq {d n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l k : ℕ) :
    Measurable (initPrefixSeq (d := d) (n := n) φ c x l k) := by
  induction k with
  | zero =>
    change Measurable (fun p : (Fin n × Fin d → ℝ) × (Fin l × Fin n × Fin n → ℝ) ↦
      Matrix.toEuclideanLin (Matrix.of fun i j ↦ p.1 (i, j)) x)
    have hM : Measurable (fun p : Fin n × Fin d → ℝ ↦ Matrix.of fun i j ↦ p (i, j)) :=
      Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
    exact (NeuralNetwork.measurable_toEuclideanLin_left x).comp
      (hM.comp measurable_fst)
  | succ k ih =>
    by_cases hk : k < l
    · have hfn : initPrefixSeq (d := d) (n := n) φ c x l (k + 1) =
          fun p ↦ NeuralNetwork.preActResNetLayer φ c
            (Matrix.of fun i j ↦ p.2 (⟨k, hk⟩, i, j))
            (initPrefixSeq φ c x l k p) := by
        ext1 p
        simp [initPrefixSeq, hk]
      rw [hfn]
      have hM : Measurable (fun p : Fin l × Fin n × Fin n → ℝ ↦
          Matrix.of fun i j ↦ p (⟨k, hk⟩, i, j)) :=
        Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply ((⟨k, hk⟩ : Fin l), i, j)
      exact (NeuralNetwork.measurable_preActResNetLayer_prod hφ c).comp
        ((hM.comp measurable_snd).prodMk ih)
    · have hfn : initPrefixSeq (d := d) (n := n) φ c x l (k + 1) = 0 := by
        ext1 p
        simp [initPrefixSeq, hk]
      rw [hfn]
      exact measurable_const

private lemma initPrefixSeq_eq_preActResNetSeq {Ω : Type*} {d n l : ℕ} (φ : ℝ → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (W_in : Ω → Matrix (Fin n) (Fin d) ℝ)
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) {k : ℕ} (hk : k ≤ l) :
    initPrefixSeq (d := d) (n := n) φ c x l k
      (fun p ↦ W_in ω p.1 p.2, fun q ↦ W (q.1.1 + 1) ω q.2.1 q.2.2) =
      NeuralNetwork.preActResNetSeq φ c (fun r ↦ W r ω) (Matrix.toEuclideanLin (W_in ω) x) k := by
  induction k with
  | zero =>
    simp [initPrefixSeq]
    rfl
  | succ k ih =>
    have hk_lt : k < l := Nat.lt_of_succ_le hk
    have hk_le : k ≤ l := Nat.le_of_lt hk_lt
    simp only [initPrefixSeq, hk_lt, ↓reduceDIte, NeuralNetwork.preActResNetSeq_succ]
    rw [ih hk_le]
    rfl

/-- Under `ProbabilityTheory.IsPreActResNetInit`, for any `l < L`, the layer matrix `W (l + 1)`
is independent of the time-`l` pre-activation ResNet state. -/
theorem indepFun_init_layer_preActResNetSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n d : ℕ} {W_in : Ω → Matrix (Fin n) (Fin d) ℝ} {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hinit : IsPreActResNetInit P L n d W_in W)
    (hW_in_meas : Measurable W_in) (hW_meas : ∀ k, Measurable (W k))
    {φ : ℝ → ℝ} (hφ : Measurable φ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {l : ℕ} (hl : l < L) :
    IndepFun (W (l + 1))
      (fun ω ↦ NeuralNetwork.preActResNetSeq φ c (fun k ↦ W k ω)
        (Matrix.toEuclideanLin (W_in ω) x) l)
      P := by
  rw [isPreActResNetInit_iff] at hinit
  let I := (Fin n × Fin d) ⊕ (Fin L × Fin n × Fin n)
  let idxFn : I → Ω → ℝ := fun idx ω ↦
    Sum.elim (fun p ↦ W_in ω p.1 p.2) (fun q ↦ W (q.1.1 + 1) ω q.2.1 q.2.2) idx
  let S : Finset I := Finset.image (fun p : Fin n × Fin n ↦ Sum.inr (⟨l, hl⟩, p)) Finset.univ
  let T : Finset I := Finset.image Sum.inl Finset.univ ∪
    Finset.image (fun q : Fin l × Fin n × Fin n ↦
      Sum.inr (⟨q.1.1, Nat.lt_trans q.1.2 hl⟩, q.2)) Finset.univ
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a haS haT
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at haS
    obtain ⟨p, rfl⟩ := haS
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      reduceCtorEq, exists_false, false_or] at haT
    obtain ⟨q, hq⟩ := haT
    have hq_val : q.1.1 = l := congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj hq))
    exact Nat.ne_of_lt q.1.isLt hq_val
  have hmeas_idx : ∀ idx : I, Measurable (idxFn idx) := by
    rintro (⟨i, j⟩ | ⟨k, i, j⟩)
    · exact Matrix.measurable_apply.comp hW_in_meas
    · exact Matrix.measurable_apply.comp (hW_meas (k.1 + 1))
  have hindep_ST : IndepFun (fun ω (s : S) ↦ idxFn s.1 ω) (fun ω (t : T) ↦ idxFn t.1 ω) P :=
    hinit.2.2.2.indepFun_finset S T hdisj hmeas_idx
  let fS : (S → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun v ↦
    Matrix.of fun i j ↦
      v ⟨Sum.inr (⟨l, hl⟩, i, j),
        Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  have hfS : Measurable fS := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply _
  let extractT : (T → ℝ) → (Fin n × Fin d → ℝ) × (Fin l × Fin n × Fin n → ℝ) := fun v ↦
    (fun p ↦ v ⟨Sum.inl p, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩,
     fun q ↦ v ⟨Sum.inr (⟨q.1.1, Nat.lt_trans q.1.2 hl⟩, q.2), Finset.mem_union_right _
       (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)⟩)
  have hextractT : Measurable extractT :=
    Measurable.prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  let fT : (T → ℝ) → EuclideanSpace ℝ (Fin n) :=
    (initPrefixSeq φ c x l l) ∘ extractT
  have hfT : Measurable fT := (measurable_initPrefixSeq hφ c x l l).comp hextractT
  have hindep_comp := hindep_ST.comp hfS hfT
  have hLHS : fS ∘ (fun ω (s : S) ↦ idxFn s.1 ω) = W (l + 1) := by
    ext1 ω
    ext i j
    simp [fS, idxFn]
  have hRHS : fT ∘ (fun ω (t : T) ↦ idxFn t.1 ω) =
      fun ω ↦ NeuralNetwork.preActResNetSeq φ c (fun k ↦ W k ω)
        (Matrix.toEuclideanLin (W_in ω) x) l := by
    ext1 ω
    exact initPrefixSeq_eq_preActResNetSeq φ c x W_in W ω le_rfl
  rwa [hLHS, hRHS] at hindep_comp

end ProbabilityTheory
