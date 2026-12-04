/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-Activation Feedforward Neural Networks and Gaussian Activations

This module extends the feedforward artificial neural network (ANN) calculus with
Gaussian radial-basis activations, coordinatewise heterogeneous activations (allowing distinct
activation functions per layer and per neuron), and spatially weighted dual-branch
multi-activation layers and networks:

1. **Gaussian activation** `gaussianActivation γ x = Real.exp (-(x ^ 2) / γ)`:
   value at `0`, positivity, evenness, unit upper bound for `γ ≥ 0`, strict bound `< 1` for
   `γ > 0` and `x ≠ 0`, degenerate parameter behavior at `γ = 0`, arbitrary-order smoothness
   `ContDiff ℝ k` for every `γ : ℝ`, and decay to `0` at `+∞` for `γ > 0`.
2. **Coordinatewise heterogeneous activations**:
   - `coordwiseAct σ x = fun i ↦ σ i (x i)` bridging to `multidimAct` when `σ` is constant,
     with continuity and `ContDiff ℝ k` regularity.
   - `ANNChain.realizeCoordwise` and `ANN.realizeCoordwise` applying activation `σ l j` at depth
     `l` and neuron `j`, reducing to `ANNChain.realize` / `ANN.realize` for constant activations,
     with `ContDiff ℝ k` regularity.
3. **Spatially weighted dual-branch multi-activation layers and networks**:
   - `MultiActLayer inDim outDim` combining an affine branch `branch₁ : AffineLayer inDim outDim`
     and a second linear weight matrix `weight₂ : Matrix (Fin outDim) (Fin inDim) ℝ`, with
     parameter count `outDim * (2 * inDim + 1)`, evaluation
     `j ↦ w₁ * σ₁ (L.branch₁.eval x j) + w₂ * σ₂ (L.weight₂.mulVec x j)`, embedding
     `ofAffineLayer`, and exact single-branch reduction at `(w₁, w₂) = (1, 0)`.
   - `MultiActChain` and bundled `MultiActNet` with `length`, `dims`, `dimAt`, `paramCount`,
     `HasPosDims`, conversions `toANN` / `ofANN`, constant-weight realization `realize`,
     spatially weighted realizations `realizeWithWeights` and `realizeEuclidScalarWithWeights`,
     exact reductions to `ANN.realize σ₁` and `ANN.realizeEuclidScalar σ₁`, and `ContDiff` /
     `ContDiffOn` regularity (including `Real.tanh` + `gaussianActivation γ` specializations).

## Main definitions

- `NeuralNetwork.gaussianActivation`: Gaussian radial-basis activation `x ↦ exp (-(x ^ 2) / γ)`.
- `NeuralNetwork.coordwiseAct`: coordinatewise heterogeneous activation `x ↦ (σ i (x i))_i`.
- `NeuralNetwork.ANNChain.realizeCoordwise`, `NeuralNetwork.ANN.realizeCoordwise`:
  heterogeneous layer- and neuron-indexed network realizations.
- `NeuralNetwork.MultiActLayer`: dual-branch multi-activation layer with `paramCount`, `eval`, and
  `ofAffineLayer`.
- `NeuralNetwork.MultiActChain`, `NeuralNetwork.MultiActNet`: dual-branch multi-activation chains
  and bundled networks with `length`, `dims`, `dimAt`, `paramCount`, `HasPosDims`, `toANN`,
  `ofANN`, `realize`, `realizeWithWeights`, and `realizeEuclidScalarWithWeights`.

## Main results

- `NeuralNetwork.gaussianActivation_pos`, `NeuralNetwork.gaussianActivation_neg_arg`,
  `NeuralNetwork.gaussianActivation_le_one`, `NeuralNetwork.gaussianActivation_lt_one`,
  `NeuralNetwork.contDiff_gaussianActivation`, `NeuralNetwork.tendsto_gaussianActivation_atTop`:
  positivity, symmetry, unit bounds, smoothness, and decay of `gaussianActivation`.
- `NeuralNetwork.coordwiseAct_const`, `NeuralNetwork.continuous_coordwiseAct`,
  `NeuralNetwork.contDiff_coordwiseAct`, `NeuralNetwork.ANNChain.realizeCoordwise_const`,
  `NeuralNetwork.ANNChain.contDiff_realizeCoordwise`, `NeuralNetwork.ANN.realizeCoordwise_const`,
  `NeuralNetwork.ANN.contDiff_realizeCoordwise`: homogeneous reduction and regularity for
  coordinatewise heterogeneous activations.
- `NeuralNetwork.MultiActLayer.eval_one_zero`, `NeuralNetwork.MultiActChain.realize_one_zero`,
  `NeuralNetwork.MultiActNet.realize_one_zero`,
  `NeuralNetwork.MultiActNet.realizeWithWeights_one_zero`,
  `NeuralNetwork.MultiActNet.realizeEuclidScalarWithWeights_one_zero`: exact reduction of
  dual-branch layers and networks at weights `(1, 0)` to single-branch networks.
- `NeuralNetwork.MultiActLayer.contDiff_eval`, `NeuralNetwork.MultiActChain.contDiff_realize`,
  `NeuralNetwork.MultiActNet.contDiff_realize`,
  `NeuralNetwork.MultiActNet.contDiffOn_realizeWithWeights`,
  `NeuralNetwork.MultiActNet.contDiff_realizeWithWeights`,
  `NeuralNetwork.MultiActNet.contDiffOn_realizeEuclidScalarWithWeights`,
  `NeuralNetwork.MultiActNet.contDiffOn_realizeWithWeights_tanh_gaussian`,
  `NeuralNetwork.MultiActNet.contDiffOn_realizeEuclidScalarWithWeights_tanh_gaussian`:
  higher-order smoothness of constant-weight and spatially weighted realizations.
- `NeuralNetwork.exists_multiActNet_weight_separation`: depth-2 branch separation example.

## References

- Holger Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.
- Allan Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8
  (1999), 143–195, doi:10.1017/s0962492900002919.
- Ameya D. Jagtap, Kenji Kawaguchi, and George Em Karniadakis, *Adaptive activation functions
  accelerate convergence in deep and physics-informed neural networks*, J. Comput. Phys. 404
  (2020), 109136, doi:10.1016/j.jcp.2019.109136.
- M. Raissi, P. Perdikaris, and G. E. Karniadakis, *Physics-informed neural networks: A deep
  learning framework for solving forward and inverse problems involving nonlinear partial
  differential equations*, J. Comput. Phys. 378 (2019), 686–707, doi:10.1016/j.jcp.2018.10.045.
-/

public section

namespace NeuralNetwork

/-! ### Gaussian Activation Function -/

section GaussianActivation

/-- Gaussian radial-basis activation function `x ↦ exp (-(x ^ 2) / γ)` with variance-scale
parameter `γ : ℝ`. At the degenerate parameter `γ = 0`, real division totalizes `-(x ^ 2) / 0`
to `0`, so `gaussianActivation 0 x = 1`. -/
@[expose] noncomputable def gaussianActivation (γ x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / γ)

/-- Definitional expansion of `NeuralNetwork.gaussianActivation`. -/
lemma gaussianActivation_def (γ x : ℝ) :
    gaussianActivation γ x = Real.exp (-(x ^ 2) / γ) := rfl

/-- Evaluating `gaussianActivation γ` at `0` always yields `1`. -/
@[simp, grind =]
lemma gaussianActivation_zero (γ : ℝ) : gaussianActivation γ 0 = 1 := by
  simp [gaussianActivation_def]

/-- Degenerate totalized-division behavior at `γ = 0`: `gaussianActivation 0 x = 1`. -/
@[simp, grind =]
lemma gaussianActivation_zero_param (x : ℝ) : gaussianActivation 0 x = 1 := by
  simp [gaussianActivation_def]

/-- `gaussianActivation γ x` is strictly positive for all `γ, x : ℝ`. -/
theorem gaussianActivation_pos (γ x : ℝ) : 0 < gaussianActivation γ x :=
  Real.exp_pos _

/-- `gaussianActivation γ` is an even function of `x`. -/
@[simp, grind =]
theorem gaussianActivation_neg_arg (γ x : ℝ) :
    gaussianActivation γ (-x) = gaussianActivation γ x := by
  simp [gaussianActivation_def]

/-- For every nonnegative scale parameter `γ ≥ 0`, `gaussianActivation γ x ≤ 1`. -/
theorem gaussianActivation_le_one {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    gaussianActivation γ x ≤ 1 := by
  rw [gaussianActivation_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hγ

/-- For strictly positive scale parameter `γ > 0` and nonzero `x ≠ 0`,
`gaussianActivation γ x < 1`. -/
theorem gaussianActivation_lt_one {γ x : ℝ} (hγ : 0 < γ) (hx : x ≠ 0) :
    gaussianActivation γ x < 1 := by
  rw [gaussianActivation_def, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hx)) hγ

/-- `gaussianActivation γ` is `ContDiff ℝ k` for every `γ : ℝ` and every regularity order
`k : WithTop ℕ∞`. -/
theorem contDiff_gaussianActivation (γ : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (gaussianActivation γ) :=
  (((contDiff_id.pow 2).neg).div_const γ).exp

/-- For `γ > 0`, `gaussianActivation γ x` decays to `0` as `x → +∞`. -/
theorem tendsto_gaussianActivation_atTop {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (gaussianActivation γ) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / γ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hγ hsq
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -(x ^ 2) / γ) Filter.atTop Filter.atBot := by
    have hneg' := Filter.tendsto_neg_atTop_atBot.comp hdiv
    refine hneg'.congr fun x ↦ ?_
    simp [neg_div]
  exact Real.tendsto_exp_atBot.comp hneg

end GaussianActivation

/-! ### Coordinatewise Heterogeneous Activations -/

section CoordwiseActivation

/-- Coordinatewise heterogeneous activation on `Fin d → ℝ`, applying scalar activation `σ i` to
coordinate `i`. -/
@[expose] def coordwiseAct {d : ℕ} (σ : Fin d → ℝ → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ σ i (x i)

/-- Definitional expansion of `NeuralNetwork.coordwiseAct`. -/
lemma coordwiseAct_def {d : ℕ} (σ : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    coordwiseAct σ x = fun i ↦ σ i (x i) := rfl

@[simp, grind =]
lemma coordwiseAct_apply {d : ℕ} (σ : Fin d → ℝ → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    coordwiseAct σ x i = σ i (x i) := rfl

/-- When all coordinate activations equal a single function `a : ℝ → ℝ`, `coordwiseAct` reduces
to `multidimAct a`. -/
theorem coordwiseAct_const {d : ℕ} (a : ℝ → ℝ) (x : Fin d → ℝ) :
    coordwiseAct (fun _ : Fin d ↦ a) x = multidimAct a x := rfl

/-- If every coordinate activation `σ i` is continuous, then `coordwiseAct σ` is continuous. -/
theorem continuous_coordwiseAct {d : ℕ} {σ : Fin d → ℝ → ℝ}
    (hσ : ∀ i : Fin d, Continuous (σ i)) : Continuous (coordwiseAct σ) :=
  continuous_pi fun i ↦ (hσ i).comp (continuous_apply i)

/-- If every coordinate activation `σ i` is `ContDiff ℝ k`, then `coordwiseAct σ` is
`ContDiff ℝ k`. -/
theorem contDiff_coordwiseAct {k : WithTop ℕ∞} {d : ℕ} {σ : Fin d → ℝ → ℝ}
    (hσ : ∀ i : Fin d, ContDiff ℝ k (σ i)) : ContDiff ℝ k (coordwiseAct σ) :=
  contDiff_pi.mpr fun i ↦ (hσ i).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

namespace ANNChain

/-- Realization of an `ANNChain` with layer- and neuron-indexed heterogeneous activations
`σ : ℕ → ℕ → ℝ → ℝ`: after the `l`-th hidden affine layer (starting at depth `l = 0`), neuron `j`
is activated by `σ l j`. The final affine output layer is left unactivated. -/
@[expose] def realizeCoordwise {m n : ℕ} :
    ANNChain m n → (ℕ → ℕ → ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, _, x => L.eval x
  | cons head tail, σ, x =>
    tail.realizeCoordwise (fun l ↦ σ (l + 1))
      (coordwiseAct (fun j ↦ σ 0 j.val) (head.eval x))

@[simp, grind =]
lemma realizeCoordwise_single {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℕ → ℝ → ℝ)
    (x : Fin m → ℝ) : (single L).realizeCoordwise σ x = L.eval x := rfl

@[simp, grind =]
lemma realizeCoordwise_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (cons head tail).realizeCoordwise σ x =
      tail.realizeCoordwise (fun l ↦ σ (l + 1))
        (coordwiseAct (fun j ↦ σ 0 j.val) (head.eval x)) := rfl

/-- If every hidden layer and neuron uses the same activation `a : ℝ → ℝ`, then
`c.realizeCoordwise` coincides with `c.realize a`. -/
theorem realizeCoordwise_const {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    c.realizeCoordwise (fun _ _ ↦ a) x = c.realize a x := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simpa [realizeCoordwise_cons, coordwiseAct_const] using
      ih (multidimAct a (head.eval x))

/-- If every activation `σ l j` is `ContDiff ℝ k`, then `c.realizeCoordwise σ` is
`ContDiff ℝ k`. -/
theorem contDiff_realizeCoordwise {m n : ℕ} (c : ANNChain m n) {k : WithTop ℕ∞}
    {σ : ℕ → ℕ → ℝ → ℝ} (hσ : ∀ l j, ContDiff ℝ k (σ l j)) :
    ContDiff ℝ k (c.realizeCoordwise σ) := by
  induction c generalizing σ with
  | single L => exact L.contDiff_eval
  | @cons m' k' n' head tail ih =>
    have htail : ContDiff ℝ k (tail.realizeCoordwise (fun l ↦ σ (l + 1))) :=
      ih fun l j ↦ hσ (l + 1) j
    have hact : ContDiff ℝ k (coordwiseAct (fun j : Fin k' ↦ σ 0 j.val)) :=
      contDiff_coordwiseAct fun j ↦ hσ 0 j.val
    exact htail.comp (hact.comp head.contDiff_eval)

end ANNChain

namespace ANN

/-- Realization of a bundled `ANN` with layer- and neuron-indexed activations
`σ : ℕ → ℕ → ℝ → ℝ`. -/
@[expose] def realizeCoordwise (Φ : ANN) (σ : ℕ → ℕ → ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Fin Φ.outDim → ℝ :=
  Φ.chain.realizeCoordwise σ x

/-- Definitional expansion of `NeuralNetwork.ANN.realizeCoordwise`. -/
lemma realizeCoordwise_def (Φ : ANN) (σ : ℕ → ℕ → ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeCoordwise σ x = Φ.chain.realizeCoordwise σ x := rfl

@[simp, grind =]
lemma realizeCoordwise_mk (m n : ℕ) (c : ANNChain m n) (σ : ℕ → ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (ANN.mk m n c).realizeCoordwise σ x = c.realizeCoordwise σ x := rfl

@[simp, grind =]
lemma realizeCoordwise_single {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℕ → ℝ → ℝ)
    (x : Fin m → ℝ) : (single L).realizeCoordwise σ x = L.eval x := rfl

/-- Constant-activation bridge: `Φ.realizeCoordwise (fun _ _ ↦ a) x = Φ.realize a x`. -/
theorem realizeCoordwise_const (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeCoordwise (fun _ _ ↦ a) x = Φ.realize a x :=
  Φ.chain.realizeCoordwise_const a x

/-- If every activation `σ l j` is `ContDiff ℝ k`, then `Φ.realizeCoordwise σ` is
`ContDiff ℝ k`. -/
theorem contDiff_realizeCoordwise (Φ : ANN) {k : WithTop ℕ∞} {σ : ℕ → ℕ → ℝ → ℝ}
    (hσ : ∀ l j, ContDiff ℝ k (σ l j)) : ContDiff ℝ k (Φ.realizeCoordwise σ) :=
  Φ.chain.contDiff_realizeCoordwise hσ

end ANN

end CoordwiseActivation

/-! ### Spatially Weighted Dual-Branch Multi-Activation Layers and Networks -/

section MultiActLayer

/-- A dual-branch multi-activation hidden layer mapping `ℝ^inDim` to `ℝ^outDim` via an affine
first branch `branch₁` (weight + bias) and a linear second branch `weight₂`. -/
@[ext]
structure MultiActLayer (inDim outDim : ℕ) where
  /-- Primary affine branch `(W₁, b₁)` mapping `x ↦ W₁ *ᵥ x + b₁`. -/
  branch₁ : AffineLayer inDim outDim
  /-- Secondary linear weight matrix `W₂ ∈ ℝ^{outDim × inDim}`. -/
  weight₂ : Matrix (Fin outDim) (Fin inDim) ℝ

namespace MultiActLayer

/-- Number of scalar parameters `outDim * (2 * inDim + 1)` stored in a
`MultiActLayer inDim outDim` (`outDim * inDim` for `branch₁.weight`, `outDim` for
`branch₁.bias`, and `outDim * inDim` for `weight₂`). -/
@[expose] def paramCount {m n : ℕ} : MultiActLayer m n → ℕ
  | _ => n * (2 * m + 1)

@[simp, grind =]
lemma paramCount_eq {m n : ℕ} (L : MultiActLayer m n) : L.paramCount = n * (2 * m + 1) := rfl

/-- Weighted dual-branch evaluation of a `MultiActLayer`:
`j ↦ w₁ * σ₁ (L.branch₁.eval x j) + w₂ * σ₂ (L.weight₂.mulVec x j)`. -/
@[expose] def eval {m n : ℕ} (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ) (L : MultiActLayer m n)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ w₁ * σ₁ (L.branch₁.eval x j) + w₂ * σ₂ (L.weight₂.mulVec x j)

/-- Definitional expansion of `NeuralNetwork.MultiActLayer.eval`. -/
lemma eval_def {m n : ℕ} (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ) (L : MultiActLayer m n) (x : Fin m → ℝ) :
    L.eval σ₁ σ₂ w₁ w₂ x =
      fun j ↦ w₁ * σ₁ (L.branch₁.eval x j) + w₂ * σ₂ (L.weight₂.mulVec x j) := rfl

@[simp, grind =]
lemma eval_apply {m n : ℕ} (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ) (L : MultiActLayer m n)
    (x : Fin m → ℝ) (j : Fin n) :
    L.eval σ₁ σ₂ w₁ w₂ x j =
      w₁ * σ₁ (L.branch₁.eval x j) + w₂ * σ₂ (L.weight₂.mulVec x j) := rfl

/-- Embed an `AffineLayer` into `MultiActLayer` by setting the secondary weight matrix to `0`. -/
@[expose] def ofAffineLayer {m n : ℕ} (L : AffineLayer m n) : MultiActLayer m n where
  branch₁ := L
  weight₂ := 0

@[simp, grind =]
lemma branch₁_ofAffineLayer {m n : ℕ} (L : AffineLayer m n) :
    (ofAffineLayer L).branch₁ = L := rfl

@[simp, grind =]
lemma weight₂_ofAffineLayer {m n : ℕ} (L : AffineLayer m n) :
    (ofAffineLayer L).weight₂ = 0 := rfl

/-- Setting `(w₁, w₂) = (1, 0)` reduces any `MultiActLayer.eval` to standard single-activation
evaluation `multidimAct σ₁ (L.branch₁.eval x)`. -/
@[simp, grind =]
theorem eval_one_zero {m n : ℕ} (σ₁ σ₂ : ℝ → ℝ) (L : MultiActLayer m n) (x : Fin m → ℝ) :
    L.eval σ₁ σ₂ 1 0 x = multidimAct σ₁ (L.branch₁.eval x) := by
  ext j
  simp [eval_apply, multidimAct_apply]

/-- Evaluating an embedded `AffineLayer` at weights `(1, 0)` coincides with
`multidimAct σ₁ (L.eval x)`. -/
theorem eval_ofAffineLayer_one_zero {m n : ℕ} (σ₁ σ₂ : ℝ → ℝ) (L : AffineLayer m n)
    (x : Fin m → ℝ) :
    (ofAffineLayer L).eval σ₁ σ₂ 1 0 x = multidimAct σ₁ (L.eval x) := by
  simp [eval_one_zero]

/-- If `σ₁` and `σ₂` are `ContDiff ℝ k`, then `L.eval σ₁ σ₂` is jointly `ContDiff ℝ k` in the
scalar weights `(w₁, w₂)` and state vector `x`. -/
theorem contDiff_eval_joint {m n : ℕ} (L : MultiActLayer m n) {k : WithTop ℕ∞}
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂) :
    ContDiff ℝ k (fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ L.eval σ₁ σ₂ p.1.1 p.1.2 p.2) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  have hw₁ : ContDiff ℝ k (fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hw₂ : ContDiff ℝ k (fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hb₁ : ContDiff ℝ k (fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ L.branch₁.eval p.2 j) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp L.branch₁.contDiff_eval).comp contDiff_snd
  have hb₂ : ContDiff ℝ k (fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ L.weight₂.mulVec p.2 j) := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun i _ ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_snd)
  exact (hw₁.mul (hσ₁.comp hb₁)).add (hw₂.mul (hσ₂.comp hb₂))

/-- If `σ₁` and `σ₂` are `ContDiff ℝ k`, then `L.eval σ₁ σ₂ w₁ w₂` is `ContDiff ℝ k` for any
fixed weights `w₁, w₂ : ℝ`. -/
theorem contDiff_eval {m n : ℕ} (L : MultiActLayer m n) {k : WithTop ℕ∞}
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂) (w₁ w₂ : ℝ) :
    ContDiff ℝ k (L.eval σ₁ σ₂ w₁ w₂) :=
  (L.contDiff_eval_joint hσ₁ hσ₂).comp ((contDiff_const (c := (w₁, w₂))).prodMk contDiff_id)

end MultiActLayer

end MultiActLayer

section MultiActChain

/-- A nonempty chain of dimension-compatible layers whose hidden layers are dual-branch
`MultiActLayer`s and whose final output layer is an `AffineLayer`. -/
inductive MultiActChain : ℕ → ℕ → Type
  /-- A single-layer network consisting of one affine output transformation. -/
  | single {m n : ℕ} (layer : AffineLayer m n) : MultiActChain m n
  /-- Prepending a dual-branch hidden layer `head : ℝ^m → ℝ^k` before a chain
  `tail : ℝ^k → ℝ^n`. -/
  | cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n) : MultiActChain m n

namespace MultiActChain

/-- Number of layers (depth `L ≥ 1`) in a `MultiActChain`. -/
@[expose] def length : {m n : ℕ} → MultiActChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

@[simp, grind =]
lemma length_single {m n : ℕ} (L : AffineLayer m n) : (single L).length = 1 := rfl

@[simp, grind =]
lemma length_cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n) :
    (cons head tail).length = tail.length + 1 := rfl

lemma one_le_length {m n : ℕ} (c : MultiActChain m n) : 1 ≤ c.length := by
  cases c with
  | single _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of a `MultiActChain`. -/
@[expose] def dims : {m n : ℕ} → MultiActChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

@[simp, grind =]
lemma dims_single {m n : ℕ} (L : AffineLayer m n) : (single L).dims = [m, n] := rfl

@[simp, grind =]
lemma dims_cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n) :
    (cons head tail).dims = m :: tail.dims := rfl

@[simp, grind =]
lemma length_dims {m n : ℕ} (c : MultiActChain m n) : c.dims.length = c.length + 1 := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

/-- Dimension `l_k` at level `k` of a `MultiActChain`, returning `0` when `k > c.length`. -/
@[expose] def dimAt {m n : ℕ} (c : MultiActChain m n) (k : ℕ) : ℕ :=
  go k c
where
  /-- Recursive helper computing the dimension at level `k` of a dual-branch layer chain. -/
  go : ℕ → {m n : ℕ} → MultiActChain m n → ℕ
    | 0, m, _, _ => m
    | k + 1, _, n, single _ => if k = 0 then n else 0
    | k + 1, _, _, cons _ tail => go k tail

@[simp, grind =]
lemma dimAt_zero {m n : ℕ} (c : MultiActChain m n) : c.dimAt 0 = m := rfl

@[simp, grind =]
lemma dimAt_single_one {m n : ℕ} (L : AffineLayer m n) : (single L).dimAt 1 = n := rfl

@[simp, grind =]
lemma dimAt_cons_succ {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n)
    (i : ℕ) : (cons head tail).dimAt (i + 1) = tail.dimAt i := rfl

@[simp, grind =]
lemma dimAt_length {m n : ℕ} (c : MultiActChain m n) : c.dimAt c.length = n := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simpa using ih

lemma dimAt_eq_getD {m n : ℕ} (c : MultiActChain m n) (k : ℕ) :
    c.dimAt k = c.dims.getD k 0 := by
  induction c generalizing k with
  | single _ =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  | cons _ tail ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

/-- Total scalar parameter count of a `MultiActChain`: each hidden `MultiActLayer m k`
contributes `k * (2 * m + 1)` and the final `AffineLayer m n` contributes `n * (m + 1)`. -/
@[expose] def paramCount : {m n : ℕ} → MultiActChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =]
lemma paramCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl

@[simp, grind =]
lemma paramCount_cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n) :
    (cons head tail).paramCount = k * (2 * m + 1) + tail.paramCount := rfl

/-- Predicate asserting that every layer dimension in `c.dims` is strictly positive. -/
@[expose] def HasPosDims {m n : ℕ} (c : MultiActChain m n) : Prop :=
  ∀ d ∈ c.dims, 0 < d

lemma hasPosDims_def {m n : ℕ} (c : MultiActChain m n) :
    c.HasPosDims ↔ ∀ d ∈ c.dims, 0 < d := Iff.rfl

@[simp, grind =]
lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := by
  simp [HasPosDims]

@[simp, grind =]
lemma hasPosDims_cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n) :
    (cons head tail).HasPosDims ↔ 0 < m ∧ tail.HasPosDims := by
  simp [HasPosDims]

/-- Project a `MultiActChain` to its primary-branch `ANNChain` by retaining `branch₁` at every
hidden layer. -/
@[expose] def toANNChain : {m n : ℕ} → MultiActChain m n → ANNChain m n
  | _, _, single L => ANNChain.single L
  | _, _, cons head tail => ANNChain.cons head.branch₁ tail.toANNChain

@[simp, grind =]
lemma toANNChain_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).toANNChain = ANNChain.single L := rfl

@[simp, grind =]
lemma toANNChain_cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n) :
    (cons head tail).toANNChain = ANNChain.cons head.branch₁ tail.toANNChain := rfl

@[simp, grind =]
lemma length_toANNChain {m n : ℕ} (c : MultiActChain m n) :
    c.toANNChain.length = c.length := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

@[simp, grind =]
lemma dims_toANNChain {m n : ℕ} (c : MultiActChain m n) :
    c.toANNChain.dims = c.dims := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

@[simp, grind =]
lemma dimAt_toANNChain {m n : ℕ} (c : MultiActChain m n) (k : ℕ) :
    c.toANNChain.dimAt k = c.dimAt k := by
  rw [ANNChain.dimAt_eq_getD, dimAt_eq_getD, dims_toANNChain]

@[simp, grind =]
lemma hasPosDims_toANNChain {m n : ℕ} (c : MultiActChain m n) :
    c.toANNChain.HasPosDims ↔ c.HasPosDims := by
  rw [ANNChain.hasPosDims_def, hasPosDims_def, dims_toANNChain]

/-- Lift a standard `ANNChain` to a `MultiActChain` with zero secondary branch weights. -/
@[expose] def ofANNChain : {m n : ℕ} → ANNChain m n → MultiActChain m n
  | _, _, ANNChain.single L => single L
  | _, _, ANNChain.cons head tail => cons (MultiActLayer.ofAffineLayer head) (ofANNChain tail)

@[simp, grind =]
lemma ofANNChain_single {m n : ℕ} (L : AffineLayer m n) :
    ofANNChain (ANNChain.single L) = single L := rfl

@[simp, grind =]
lemma ofANNChain_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    ofANNChain (ANNChain.cons head tail) =
      cons (MultiActLayer.ofAffineLayer head) (ofANNChain tail) := rfl

@[simp, grind =]
lemma toANNChain_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).toANNChain = c := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

@[simp, grind =]
lemma length_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).length = c.length := by
  rw [← length_toANNChain, toANNChain_ofANNChain]

@[simp, grind =]
lemma dims_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).dims = c.dims := by
  rw [← dims_toANNChain, toANNChain_ofANNChain]

@[simp, grind =]
lemma hasPosDims_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).HasPosDims ↔ c.HasPosDims := by
  rw [← hasPosDims_toANNChain, toANNChain_ofANNChain]

/-- Constant-weight realization of a `MultiActChain` with dual activations `σ₁, σ₂` and branch
weights `w₁, w₂ : ℝ`. -/
@[expose] def realize {m n : ℕ} :
    MultiActChain m n → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, _, _, _, _, x => L.eval x
  | cons head tail, σ₁, σ₂, w₁, w₂, x =>
    tail.realize σ₁ σ₂ w₁ w₂ (head.eval σ₁ σ₂ w₁ w₂ x)

@[simp, grind =]
lemma realize_single {m n : ℕ} (L : AffineLayer m n) (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ)
    (x : Fin m → ℝ) : (single L).realize σ₁ σ₂ w₁ w₂ x = L.eval x := rfl

@[simp, grind =]
lemma realize_cons {m k n : ℕ} (head : MultiActLayer m k) (tail : MultiActChain k n)
    (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ) (x : Fin m → ℝ) :
    (cons head tail).realize σ₁ σ₂ w₁ w₂ x =
      tail.realize σ₁ σ₂ w₁ w₂ (head.eval σ₁ σ₂ w₁ w₂ x) := rfl

/-- At weights `(1, 0)`, `c.realize σ₁ σ₂ 1 0` reduces identically to `c.toANNChain.realize σ₁`. -/
@[simp, grind =]
theorem realize_one_zero {m n : ℕ} (c : MultiActChain m n) (σ₁ σ₂ : ℝ → ℝ) (x : Fin m → ℝ) :
    c.realize σ₁ σ₂ 1 0 x = c.toANNChain.realize σ₁ x := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simp [realize_cons, MultiActLayer.eval_one_zero, ih]

/-- Joint `ContDiff ℝ k` regularity of `c.realize σ₁ σ₂` in `((w₁, w₂), x)`. -/
theorem contDiff_realize_joint {m n : ℕ} (c : MultiActChain m n) {k : WithTop ℕ∞}
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂) :
    ContDiff ℝ k (fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ c.realize σ₁ σ₂ p.1.1 p.1.2 p.2) := by
  induction c with
  | single L =>
    exact L.contDiff_eval.comp contDiff_snd
  | cons head tail ih =>
    have hstep : ContDiff ℝ k
        (fun p : (ℝ × ℝ) × (Fin _ → ℝ) ↦ (p.1, head.eval σ₁ σ₂ p.1.1 p.1.2 p.2)) :=
      contDiff_fst.prodMk (head.contDiff_eval_joint hσ₁ hσ₂)
    exact ih.comp hstep

/-- If `σ₁` and `σ₂` are `ContDiff ℝ k`, then `c.realize σ₁ σ₂ w₁ w₂` is `ContDiff ℝ k` for
every fixed pair of weights `w₁, w₂ : ℝ`. -/
theorem contDiff_realize {m n : ℕ} (c : MultiActChain m n) {k : WithTop ℕ∞}
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂) (w₁ w₂ : ℝ) :
    ContDiff ℝ k (c.realize σ₁ σ₂ w₁ w₂) :=
  (c.contDiff_realize_joint hσ₁ hσ₂).comp ((contDiff_const (c := (w₁, w₂))).prodMk contDiff_id)

end MultiActChain

end MultiActChain

section MultiActNet

/-- A bundled dual-branch multi-activation feedforward network storing its input dimension `inDim`,
output dimension `outDim`, and layer chain `chain : MultiActChain inDim outDim`. -/
@[ext]
structure MultiActNet where
  /-- Input dimension `l₀`. -/
  inDim : ℕ
  /-- Output dimension `l_L`. -/
  outDim : ℕ
  /-- Sequence of dual-branch hidden layers terminated by an affine output layer. -/
  chain : MultiActChain inDim outDim

namespace MultiActNet

/-- Construct a single-layer `MultiActNet` from an `AffineLayer`. -/
@[expose] def single {m n : ℕ} (L : AffineLayer m n) : MultiActNet :=
  ⟨m, n, MultiActChain.single L⟩

@[simp, grind =]
lemma inDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).inDim = m := rfl

@[simp, grind =]
lemma outDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).outDim = n := rfl

@[simp, grind =]
lemma chain_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).chain = MultiActChain.single L := rfl

/-- Number of layers (depth `L ≥ 1`) of a `MultiActNet`. -/
@[expose] def length (Φ : MultiActNet) : ℕ := Φ.chain.length

@[simp, grind =]
lemma length_mk (m n : ℕ) (c : MultiActChain m n) :
    (MultiActNet.mk m n c).length = c.length := rfl

@[simp, grind =]
lemma length_single {m n : ℕ} (L : AffineLayer m n) : (single L).length = 1 := rfl

/-- Every `MultiActNet` has positive depth (`1 ≤ Φ.length`). -/
theorem one_le_length (Φ : MultiActNet) : 1 ≤ Φ.length := Φ.chain.one_le_length

/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of a `MultiActNet`. -/
@[expose] def dims (Φ : MultiActNet) : List ℕ := Φ.chain.dims

@[simp, grind =]
lemma dims_mk (m n : ℕ) (c : MultiActChain m n) : (MultiActNet.mk m n c).dims = c.dims := rfl

@[simp, grind =]
lemma dims_single {m n : ℕ} (L : AffineLayer m n) : (single L).dims = [m, n] := rfl

@[simp, grind =]
lemma length_dims (Φ : MultiActNet) : Φ.dims.length = Φ.length + 1 := Φ.chain.length_dims

/-- Dimension `l_k` at level `k` of a `MultiActNet`, returning `0` when `k > Φ.length`. -/
@[expose] def dimAt (Φ : MultiActNet) (k : ℕ) : ℕ := Φ.chain.dimAt k

lemma dimAt_def (Φ : MultiActNet) (k : ℕ) : Φ.dimAt k = Φ.dims.getD k 0 :=
  Φ.chain.dimAt_eq_getD k

@[simp, grind =]
lemma dimAt_mk (m n : ℕ) (c : MultiActChain m n) (k : ℕ) :
    (MultiActNet.mk m n c).dimAt k = c.dimAt k := rfl

@[simp, grind =]
lemma dimAt_zero (Φ : MultiActNet) : Φ.dimAt 0 = Φ.inDim := Φ.chain.dimAt_zero

@[simp, grind =]
lemma dimAt_length (Φ : MultiActNet) : Φ.dimAt Φ.length = Φ.outDim := Φ.chain.dimAt_length

/-- Total scalar parameter count of a `MultiActNet`. -/
@[expose] def paramCount (Φ : MultiActNet) : ℕ := Φ.chain.paramCount

@[simp, grind =]
lemma paramCount_mk (m n : ℕ) (c : MultiActChain m n) :
    (MultiActNet.mk m n c).paramCount = c.paramCount := rfl

@[simp, grind =]
lemma paramCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl

/-- Predicate asserting that every layer dimension in `Φ.dims` is strictly positive. -/
@[expose] def HasPosDims (Φ : MultiActNet) : Prop := Φ.chain.HasPosDims

lemma hasPosDims_def (Φ : MultiActNet) : Φ.HasPosDims ↔ ∀ d ∈ Φ.dims, 0 < d := Iff.rfl

@[simp, grind =]
lemma hasPosDims_mk (m n : ℕ) (c : MultiActChain m n) :
    (MultiActNet.mk m n c).HasPosDims ↔ c.HasPosDims := Iff.rfl

@[simp, grind =]
lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := MultiActChain.hasPosDims_single L

/-- Project a `MultiActNet` to its primary-branch `ANN`. -/
@[expose] def toANN (Φ : MultiActNet) : ANN :=
  ⟨Φ.inDim, Φ.outDim, Φ.chain.toANNChain⟩

@[simp, grind =]
lemma inDim_toANN (Φ : MultiActNet) : Φ.toANN.inDim = Φ.inDim := rfl

@[simp, grind =]
lemma outDim_toANN (Φ : MultiActNet) : Φ.toANN.outDim = Φ.outDim := rfl

@[simp, grind =]
lemma chain_toANN (Φ : MultiActNet) : Φ.toANN.chain = Φ.chain.toANNChain := rfl

@[simp, grind =]
lemma length_toANN (Φ : MultiActNet) : Φ.toANN.length = Φ.length :=
  Φ.chain.length_toANNChain

@[simp, grind =]
lemma dims_toANN (Φ : MultiActNet) : Φ.toANN.dims = Φ.dims :=
  Φ.chain.dims_toANNChain

@[simp, grind =]
lemma dimAt_toANN (Φ : MultiActNet) (k : ℕ) : Φ.toANN.dimAt k = Φ.dimAt k :=
  Φ.chain.dimAt_toANNChain k

@[simp, grind =]
lemma hasPosDims_toANN (Φ : MultiActNet) : Φ.toANN.HasPosDims ↔ Φ.HasPosDims :=
  Φ.chain.hasPosDims_toANNChain

/-- Lift a standard `ANN` into a `MultiActNet` with zero secondary branch weights. -/
@[expose] def ofANN (Φ : ANN) : MultiActNet :=
  ⟨Φ.inDim, Φ.outDim, MultiActChain.ofANNChain Φ.chain⟩

@[simp, grind =]
lemma inDim_ofANN (Φ : ANN) : (ofANN Φ).inDim = Φ.inDim := rfl

@[simp, grind =]
lemma outDim_ofANN (Φ : ANN) : (ofANN Φ).outDim = Φ.outDim := rfl

@[simp, grind =]
lemma toANN_ofANN (Φ : ANN) : (ofANN Φ).toANN = Φ := by
  rcases Φ with ⟨m, n, c⟩
  simp [toANN, ofANN]

@[simp, grind =]
lemma length_ofANN (Φ : ANN) : (ofANN Φ).length = Φ.length :=
  MultiActChain.length_ofANNChain Φ.chain

@[simp, grind =]
lemma dims_ofANN (Φ : ANN) : (ofANN Φ).dims = Φ.dims :=
  MultiActChain.dims_ofANNChain Φ.chain

@[simp, grind =]
lemma hasPosDims_ofANN (Φ : ANN) : (ofANN Φ).HasPosDims ↔ Φ.HasPosDims :=
  MultiActChain.hasPosDims_ofANNChain Φ.chain

/-! #### Constant-Weight and Spatially Weighted Realizations -/

/-- Constant-weight realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of a `MultiActNet`. -/
@[expose] def realize (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ) (x : Fin Φ.inDim → ℝ) :
    Fin Φ.outDim → ℝ :=
  Φ.chain.realize σ₁ σ₂ w₁ w₂ x

/-- Definitional expansion of `NeuralNetwork.MultiActNet.realize`. -/
lemma realize_def (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realize σ₁ σ₂ w₁ w₂ x = Φ.chain.realize σ₁ σ₂ w₁ w₂ x := rfl

@[simp, grind =]
lemma realize_mk (m n : ℕ) (c : MultiActChain m n) (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ)
    (x : Fin m → ℝ) : (MultiActNet.mk m n c).realize σ₁ σ₂ w₁ w₂ x = c.realize σ₁ σ₂ w₁ w₂ x :=
  rfl

@[simp, grind =]
lemma realize_single {m n : ℕ} (L : AffineLayer m n) (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ)
    (x : Fin m → ℝ) : (single L).realize σ₁ σ₂ w₁ w₂ x = L.eval x := rfl

/-- Constant-weight reduction: at `(w₁, w₂) = (1, 0)`, `Φ.realize σ₁ σ₂ 1 0` equals
`Φ.toANN.realize σ₁`. -/
@[simp, grind =]
theorem realize_one_zero (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realize σ₁ σ₂ 1 0 x = Φ.toANN.realize σ₁ x :=
  Φ.chain.realize_one_zero σ₁ σ₂ x

/-- Constant-weight reduction for a lifted `ANN` at `(w₁, w₂) = (1, 0)`. -/
@[simp, grind =]
theorem realize_ofANN_one_zero (Φ : ANN) (σ₁ σ₂ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (ofANN Φ).realize σ₁ σ₂ 1 0 x = Φ.realize σ₁ x := by
  have h := MultiActChain.realize_one_zero (MultiActChain.ofANNChain Φ.chain) σ₁ σ₂ x
  rwa [MultiActChain.toANNChain_ofANNChain] at h

/-- Spatially weighted realization of a `MultiActNet`, evaluating the branch weights `ω₁ x` and
`ω₂ x` at the input coordinate `x : Fin Φ.inDim → ℝ`. -/
@[expose] def realizeWithWeights (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ)
    (ω₁ ω₂ : (Fin Φ.inDim → ℝ) → ℝ) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  Φ.realize σ₁ σ₂ (ω₁ x) (ω₂ x) x

/-- Definitional expansion of `NeuralNetwork.MultiActNet.realizeWithWeights`. -/
lemma realizeWithWeights_def (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ)
    (ω₁ ω₂ : (Fin Φ.inDim → ℝ) → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeWithWeights σ₁ σ₂ ω₁ ω₂ x = Φ.realize σ₁ σ₂ (ω₁ x) (ω₂ x) x := rfl

lemma realizeWithWeights_const (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) (w₁ w₂ : ℝ)
    (x : Fin Φ.inDim → ℝ) :
    Φ.realizeWithWeights σ₁ σ₂ (fun _ ↦ w₁) (fun _ ↦ w₂) x = Φ.realize σ₁ σ₂ w₁ w₂ x := rfl

/-- Spatially weighted reduction: when `ω₁ ≡ 1` and `ω₂ ≡ 0`, `realizeWithWeights` reduces to
`Φ.toANN.realize σ₁`. -/
@[simp, grind =]
theorem realizeWithWeights_one_zero (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeWithWeights σ₁ σ₂ (fun _ ↦ 1) (fun _ ↦ 0) x = Φ.toANN.realize σ₁ x :=
  Φ.realize_one_zero σ₁ σ₂ x

/-- Spatially weighted reduction for a lifted `ANN` at `ω₁ ≡ 1, ω₂ ≡ 0`. -/
theorem realizeWithWeights_ofANN_one_zero (Φ : ANN) (σ₁ σ₂ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (ofANN Φ).realizeWithWeights σ₁ σ₂ (fun _ ↦ 1) (fun _ ↦ 0) x = Φ.realize σ₁ x :=
  realize_ofANN_one_zero Φ σ₁ σ₂ x

/-- Scalar realization `EuclideanSpace ℝ (Fin d) → ℝ` of a `MultiActNet` with `Φ.inDim = d` and
`Φ.outDim = 1` under spatially varying branch weights `ω₁, ω₂ : EuclideanSpace ℝ (Fin d) → ℝ`. -/
@[expose] def realizeEuclidScalarWithWeights (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  castVec hout.symm (Φ.realize σ₁ σ₂ (ω₁ x) (ω₂ x) (castVec hin x.ofLp)) 0

/-- Definitional expansion of `NeuralNetwork.MultiActNet.realizeEuclidScalarWithWeights`. -/
lemma realizeEuclidScalarWithWeights_def (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalarWithWeights σ₁ σ₂ hin hout ω₁ ω₂ x =
      castVec hout.symm (Φ.realize σ₁ σ₂ (ω₁ x) (ω₂ x) (castVec hin x.ofLp)) 0 := rfl

/-- Euclidean scalar reduction: when `ω₁ ≡ 1` and `ω₂ ≡ 0`,
`Φ.realizeEuclidScalarWithWeights` reduces to `Φ.toANN.realizeEuclidScalar σ₁`. -/
@[simp, grind =]
theorem realizeEuclidScalarWithWeights_one_zero (Φ : MultiActNet) (σ₁ σ₂ : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalarWithWeights σ₁ σ₂ hin hout (fun _ ↦ 1) (fun _ ↦ 0) x =
      Φ.toANN.realizeEuclidScalar σ₁ hin hout x := by
  rcases Φ with ⟨m, n, c⟩
  simp [realizeEuclidScalarWithWeights_def, toANN, ANN.realizeEuclidScalar_apply,
    ANN.realizeAt_apply]

/-- Euclidean scalar reduction for a lifted `ANN` at `ω₁ ≡ 1, ω₂ ≡ 0`. -/
@[simp, grind =]
theorem realizeEuclidScalarWithWeights_ofANN_one_zero (Φ : ANN) (σ₁ σ₂ : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    (ofANN Φ).realizeEuclidScalarWithWeights σ₁ σ₂ hin hout (fun _ ↦ 1) (fun _ ↦ 0) x =
      Φ.realizeEuclidScalar σ₁ hin hout x := by
  have h := realizeEuclidScalarWithWeights_one_zero (ofANN Φ) σ₁ σ₂ hin hout x
  simpa [toANN_ofANN] using h

/-! #### Regularity (`ContDiff` and `ContDiffOn`) of Spatially Weighted Realizations -/

/-- If `σ₁, σ₂` are `ContDiff ℝ k`, then the constant-weight realization `Φ.realize σ₁ σ₂ w₁ w₂`
is `ContDiff ℝ k`. -/
theorem contDiff_realize (Φ : MultiActNet) {k : WithTop ℕ∞} {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂) (w₁ w₂ : ℝ) :
    ContDiff ℝ k (Φ.realize σ₁ σ₂ w₁ w₂) :=
  Φ.chain.contDiff_realize hσ₁ hσ₂ w₁ w₂

/-- If `σ₁, σ₂` are `ContDiff ℝ k` on `ℝ` and the spatial weights `ω₁, ω₂` are `ContDiffOn ℝ k`
on `s : Set (Fin Φ.inDim → ℝ)`, then `Φ.realizeWithWeights σ₁ σ₂ ω₁ ω₂` is `ContDiffOn ℝ k` on
`s`. -/
theorem contDiffOn_realizeWithWeights (Φ : MultiActNet) {k : WithTop ℕ∞} {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂)
    {ω₁ ω₂ : (Fin Φ.inDim → ℝ) → ℝ} {s : Set (Fin Φ.inDim → ℝ)}
    (hω₁ : ContDiffOn ℝ k ω₁ s) (hω₂ : ContDiffOn ℝ k ω₂ s) :
    ContDiffOn ℝ k (Φ.realizeWithWeights σ₁ σ₂ ω₁ ω₂) s := by
  have hjoint := Φ.chain.contDiff_realize_joint hσ₁ hσ₂
  have harg : ContDiffOn ℝ k (fun x : Fin Φ.inDim → ℝ ↦ ((ω₁ x, ω₂ x), x)) s :=
    (hω₁.prodMk hω₂).prodMk contDiffOn_id
  exact hjoint.comp_contDiffOn harg

/-- Global `ContDiff ℝ k` regularity of `Φ.realizeWithWeights` when `σ₁, σ₂, ω₁, ω₂` are
`ContDiff ℝ k`. -/
theorem contDiff_realizeWithWeights (Φ : MultiActNet) {k : WithTop ℕ∞} {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂)
    {ω₁ ω₂ : (Fin Φ.inDim → ℝ) → ℝ}
    (hω₁ : ContDiff ℝ k ω₁) (hω₂ : ContDiff ℝ k ω₂) :
    ContDiff ℝ k (Φ.realizeWithWeights σ₁ σ₂ ω₁ ω₂) := by
  rw [← contDiffOn_univ]
  exact Φ.contDiffOn_realizeWithWeights hσ₁ hσ₂ hω₁.contDiffOn hω₂.contDiffOn

/-- If `σ₁, σ₂` are `ContDiff ℝ k` on `ℝ` and the Euclidean spatial weights `ω₁, ω₂` are
`ContDiffOn ℝ k` on `s : Set (EuclideanSpace ℝ (Fin d))`, then
`Φ.realizeEuclidScalarWithWeights σ₁ σ₂ hin hout ω₁ ω₂` is `ContDiffOn ℝ k` on `s`. -/
theorem contDiffOn_realizeEuclidScalarWithWeights (Φ : MultiActNet) {k : WithTop ℕ∞}
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : ContDiff ℝ k σ₁) (hσ₂ : ContDiff ℝ k σ₂)
    {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hω₁ : ContDiffOn ℝ k ω₁ s) (hω₂ : ContDiffOn ℝ k ω₂ s) :
    ContDiffOn ℝ k (Φ.realizeEuclidScalarWithWeights σ₁ σ₂ hin hout ω₁ ω₂) s := by
  have hjoint := Φ.chain.contDiff_realize_joint hσ₁ hσ₂
  have hx : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ castVec hin x.ofLp) :=
    (contDiff_castVec hin).comp (PiLp.contDiff_ofLp (p := 2))
  have harg : ContDiffOn ℝ k
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((ω₁ x, ω₂ x), castVec hin x.ofLp)) s :=
    (hω₁.prodMk hω₂).prodMk hx.contDiffOn
  have hpost : ContDiff ℝ k (fun y : Fin Φ.outDim → ℝ ↦ castVec hout.symm y 0) :=
    (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (contDiff_castVec hout.symm)
  exact (hpost.comp hjoint).comp_contDiffOn harg

/-- Specialization of `contDiffOn_realizeWithWeights` to the smooth pair
`(Real.tanh, gaussianActivation γ)`. -/
theorem contDiffOn_realizeWithWeights_tanh_gaussian (Φ : MultiActNet) (γ : ℝ) {k : WithTop ℕ∞}
    {ω₁ ω₂ : (Fin Φ.inDim → ℝ) → ℝ} {s : Set (Fin Φ.inDim → ℝ)}
    (hω₁ : ContDiffOn ℝ k ω₁ s) (hω₂ : ContDiffOn ℝ k ω₂ s) :
    ContDiffOn ℝ k (Φ.realizeWithWeights Real.tanh (gaussianActivation γ) ω₁ ω₂) s :=
  Φ.contDiffOn_realizeWithWeights contDiff_tanh (contDiff_gaussianActivation γ k) hω₁ hω₂

/-- Specialization of `contDiffOn_realizeEuclidScalarWithWeights` to the smooth pair
`(Real.tanh, gaussianActivation γ)`. -/
theorem contDiffOn_realizeEuclidScalarWithWeights_tanh_gaussian (Φ : MultiActNet) (γ : ℝ)
    {k : WithTop ℕ∞} {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hω₁ : ContDiffOn ℝ k ω₁ s) (hω₂ : ContDiffOn ℝ k ω₂ s) :
    ContDiffOn ℝ k
      (Φ.realizeEuclidScalarWithWeights Real.tanh (gaussianActivation γ) hin hout ω₁ ω₂) s :=
  Φ.contDiffOn_realizeEuclidScalarWithWeights contDiff_tanh (contDiff_gaussianActivation γ k)
    hin hout hω₁ hω₂

end MultiActNet

end MultiActNet

/-! ### Branch Separation Example -/

section BranchSeparation

private def witnessHead : MultiActLayer 1 1 where
  branch₁ := ⟨0, 0⟩
  weight₂ := Matrix.of fun _ _ ↦ 1

private def witnessTail : AffineLayer 1 1 where
  weight := Matrix.of fun _ _ ↦ 1
  bias := 0

private def witnessMultiActNet : MultiActNet :=
  ⟨1, 1, MultiActChain.cons witnessHead (MultiActChain.single witnessTail)⟩

/-- There exists a depth-2 `MultiActNet` (`ℝ¹ → ℝ¹ → ℝ¹`) with strictly positive dimensions
whose realizations with `(Real.tanh, gaussianActivation 1)` separate the branch weights
`(1, 0)` and `(0, 1)` at `x = (1)`, alongside `0 < gaussianActivation 1 1 < 1` and
`gaussianActivation 0 1 = 1`. -/
theorem exists_multiActNet_weight_separation :
    ∃ (Φ : MultiActNet) (x : Fin Φ.inDim → ℝ),
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧
      Φ.realize Real.tanh (gaussianActivation 1) 1 0 x ≠
        Φ.realize Real.tanh (gaussianActivation 1) 0 1 x ∧
      0 < gaussianActivation 1 1 ∧ gaussianActivation 1 1 < 1 ∧
      gaussianActivation 0 1 = 1 := by
  refine ⟨witnessMultiActNet, fun _ ↦ 1, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessMultiActNet, MultiActNet.HasPosDims]
  · intro heq
    have h0 := congrFun heq ⟨0, by simp [witnessMultiActNet]⟩
    have hval1 :
        witnessMultiActNet.realize Real.tanh (gaussianActivation 1) 1 0 (fun _ ↦ 1)
          ⟨0, by simp [witnessMultiActNet]⟩ = 0 := by
      simp [witnessMultiActNet, witnessHead, witnessTail, MultiActNet.realize,
        Matrix.mulVec, dotProduct]
    have hval2 :
        witnessMultiActNet.realize Real.tanh (gaussianActivation 1) 0 1 (fun _ ↦ 1)
          ⟨0, by simp [witnessMultiActNet]⟩ = gaussianActivation 1 1 := by
      simp [witnessMultiActNet, witnessHead, witnessTail, MultiActNet.realize,
        Matrix.mulVec, dotProduct]
    rw [hval1, hval2] at h0
    exact (gaussianActivation_pos 1 1).ne h0
  · exact gaussianActivation_pos 1 1
  · exact gaussianActivation_lt_one (by norm_num) (by norm_num)
  · exact gaussianActivation_zero_param 1

end BranchSeparation

end NeuralNetwork
